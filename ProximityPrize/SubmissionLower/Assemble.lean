import ProximityPrize.SubmissionLower.Transverse
import ProximityPrize.SubmissionLower.HigherCurve
import ProximityPrize.SubmissionLower.Singular

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

namespace Koala6977.HigherDetect

open MvPolynomial Koala6977.Shadow
noncomputable section

variable {K : Type*} [Field K]
local notation "R" => MvPolynomial (Fin 4) K

/-- Alternatives for the contribution of one prime in the degree window. -/
def PrimeCases (P : Ideal R) [P.IsPrime] : Prop :=
  (Algebra.FormallySmooth K (IsLocalRing.ResidueField (Localization.AtPrime P)) ∧
    ∃ F G : R, F ∈ P ∧ G ∈ P ∧ ∃ j l : Fin 4,
      pderiv j F * pderiv l G - pderiv l F * pderiv j G ∉ P) ∨
  (∃ F : R, F ∈ P ∧ (∀ y : R, y ∈ P → y.totalDegree ≤ 32160 → F ∣ y) ∧
    ∃ j : Fin 4, pderiv j F ∉ P) ∨
  (∀ y : R, y ∈ P → y.totalDegree ≤ 32160 → y = 0)

private def PairCase (P : Ideal R) [P.IsPrime] (F G : R) : Prop :=
  (Algebra.FormallySmooth K (IsLocalRing.ResidueField (Localization.AtPrime P)) ∧
    F ∈ P ∧ G ∈ P) ∨
  (F ∈ P ∧ ∀ y : R, y ∈ P → y.totalDegree ≤ 32160 → F ∣ y) ∨
  (∀ y : R, y ∈ P → y.totalDegree ≤ 32160 → y = 0)

/-- For a common factor, complete its nonzero gradient with a coordinate
vector. If the prime has no nonzero elements in the window, use two coordinates. -/
private theorem pair_of_cases (P : Ideal R) [P.IsPrime] (h : PrimeCases P) :
    ∃ F G : R, PairCase P F G ∧ ∃ j l : Fin 4,
      pderiv j F * pderiv l G - pderiv l F * pderiv j G ∉ P := by
  rcases h with ⟨hs, F, G, hf, hg, hm⟩ | ⟨F, hf, hall, j, hj⟩ | hz
  · exact ⟨F, G, Or.inl ⟨hs, hf, hg⟩, hm⟩
  · obtain ⟨l, hl⟩ := exists_ne j
    refine ⟨F, MvPolynomial.X l, Or.inr (Or.inl ⟨hf, hall⟩), j, l, ?_⟩
    rwa [pderiv_X_self, pderiv_X_of_ne hl, mul_one, mul_zero, sub_zero]
  · refine ⟨MvPolynomial.X 0, MvPolynomial.X 1, Or.inr (Or.inr hz), 0, 1, ?_⟩
    rw [pderiv_X_self, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 1),
      one_mul, zero_mul, sub_zero]
    exact P.one_notMem

/-- The simultaneous determinant test keeps the chosen common factor in
each singular case, even though the auxiliary coordinate need not lie in P. -/
private theorem choose_pair [Infinite K] {ι : Type*} (T : Finset ι)
    (pr : ι → Ideal R) [∀ i, (pr i).IsPrime] (h : ∀ i ∈ T, PrimeCases (pr i)) :
    ∃ a b : Fin 4 → K, ∀ i ∈ T, ∃ F G : R, PairCase (pr i) F G ∧
      dir a F * dir b G - dir a G * dir b F ∉ pr i := by
  classical
  let L (i : T) := IsLocalRing.ResidueField (Localization.AtPrime (pr i.val))
  let ev (i : T) : R →+* L i := evalAtPrime (pr i.val)
  let alg (i : T) : Algebra K (L i) := ((ev i).comp (algebraMap K R)).toAlgebra
  have hev (i : T) (c : K) (f : R) : ev i (c • f) = algebraMap K (L i) c * ev i f := by
    rw [Algebra.smul_def, map_mul]
    rfl
  choose f g hfg using fun i : T => pair_of_cases (pr i.val) (h i i.property)
  let u (i : T) (j : Fin 4) := ev i (pderiv j (f i))
  let v (i : T) (j : Fin 4) := ev i (pderiv j (g i))
  have minors (i : T) (_ : i ∈ Finset.univ) :
      ∃ j l, u i j * v i l - u i l * v i j ≠ 0 := by
    obtain ⟨j, l, hne⟩ := (hfg i).2
    refine ⟨j, l, ?_⟩
    unfold u v
    rw [← map_mul, ← map_mul, ← map_sub]
    exact fun he => hne ((evalAtPrime_zero (pr i.val) _).mp he)
  obtain ⟨x, hx⟩ := exists_directions K L Finset.univ u v minors
  refine ⟨fun j => x ^ j.val, fun j => x ^ (4 * j.val), ?_⟩
  intro j hj
  let i : T := ⟨j, hj⟩
  refine ⟨f i, g i, (hfg i).1, fun hbad => hx i (Finset.mem_univ i) ?_⟩
  rw [← det_eq_sum]
  have he := (evalAtPrime_zero (pr i.val) _).mpr hbad
  change ev i _ = 0 at he
  simp only [dir, map_sub, map_mul, map_sum, hev, map_pow] at he
  exact he

variable {p : ℕ} [CharP K p]

private theorem detect_pair {P : Ideal R} [P.IsPrime] (hheight : P.height = 2)
    {F G : R} {a b : Fin 4 → K} (hc : PairCase P F G)
    (hd : dir a F * dir b G - dir a G * dir b F ∉ P)
    {j : ℕ} (hp : j+1 < p) {x : R} (hdeg : x.totalDegree ≤ 32160)
    (hx : Sym P (j+1) x) (ha : Sym P (j+1) (dir a x)) (hb : Sym P (j+1) (dir b x)) :
    Sym P (j+2) x := by
  rcases hc with ⟨hs, hf, hg⟩ | ⟨hf, hall⟩ | hz
  · have ht : DetectFirst P a b := by
      intro y hy hya hyb l
      exact derivative_of_square P (pderiv l) hy
        (mem_square_of_directions P hheight a b hf hg hd y hy hya hyb)
    exact detect_smooth hs ht hp hx ha hb
  · by_cases hda : dir a F ∈ P
    · have hdb : dir b F ∉ P := fun hdb =>
        hd (P.sub_mem (P.mul_mem_right _ hda) (P.mul_mem_left _ hdb))
      exact detect_singular hf hdb hall hp hdeg hx hb
    · exact detect_singular hf hda hall hp hdeg hx ha
  · rw [hz x (sym_mem hx) hdeg]
    simp [Sym]

/-- Curvature for mixed families of smooth primes, primes with one
low-degree factor, and primes avoiding the nonzero degree window. -/
theorem curved_of_cases [Infinite K] {ι : Type*} (T : Finset ι)
    (pr : ι → Ideal R) [∀ i, (pr i).IsPrime]
    (J : Finset (Fin 4 →₀ ℕ)) (hJ : ∀ x ∈ J, ∀ y, y ≤ x → y ∈ J)
    (hdeg : ∀ x : R, x.support ⊆ J → x.totalDegree ≤ 32160)
    (V : ℕ → Submodule K R) [∀ i, FiniteDimensional K (V i)]
    (hv : ∀ f r, f ∈ V r ↔ f.support ⊆ J ∧ ∀ i ∈ T, Sym (pr i) r f)
    (hheight : ∀ i ∈ T, (pr i).height = 2)
    (hcases : ∀ i ∈ T, PrimeCases (pr i)) (hp : 32160 < p) :
    Curved (fun r => (Module.finrank K (V r) : ℤ)) 0 12000 := by
  obtain ⟨a, b, hab⟩ := choose_pair T pr hcases
  apply curved_of_detect (a := a) (b := b) T pr J hJ V hv
  intro i hi j hj x hxJ hx ha hb
  obtain ⟨F, G, hc, hd⟩ := hab i hi
  exact detect_pair (hheight i hi) hc hd (p := p) (by omega) (hdeg x hxJ) hx ha hb

/-- The same criterion when primality is only known on the indexing finset. -/
theorem curved_of_cases_on [Infinite K] {ι : Type*} (T : Finset ι)
    (pr : ι → Ideal R) (hP : ∀ i ∈ T, (pr i).IsPrime)
    (J : Finset (Fin 4 →₀ ℕ)) (hJ : ∀ x ∈ J, ∀ y, y ≤ x → y ∈ J)
    (hdeg : ∀ x : R, x.support ⊆ J → x.totalDegree ≤ 32160)
    (V : ℕ → Submodule K R) [∀ i, FiniteDimensional K (V i)]
    (hv : ∀ f r, f ∈ V r ↔ f.support ⊆ J ∧
      ∀ i (hi : i ∈ T), @Sym K _ 4 (pr i) (hP i hi) r f)
    (hheight : ∀ i ∈ T, (pr i).height = 2)
    (hcases : ∀ i (hi : i ∈ T), @PrimeCases K _ (pr i) (hP i hi)) (hp : 32160 < p) :
    Curved (fun r => (Module.finrank K (V r) : ℤ)) 0 12000 := by
  classical
  let q : T → Ideal R := fun i => pr i.val
  have hq (i : T) : (q i).IsPrime := hP i i.property
  apply curved_of_cases Finset.univ q J hJ hdeg V _
    (fun i _ => hheight i i.property) (fun i _ => hcases i i.property) hp
  intro f r
  rw [hv]
  exact and_congr_right fun _ =>
    ⟨fun h i _ => h i i.property, fun h i hi => h ⟨i, hi⟩ (Finset.mem_univ _)⟩

end
end Koala6977.HigherDetect
