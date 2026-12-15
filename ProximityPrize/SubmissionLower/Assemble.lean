import ProximityPrize.SubmissionLower.HigherDetect
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import ProximityPrize.SubmissionLower.ShadowBridge
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import ProximityPrize.SubmissionLower.Transverse

section Packed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000

namespace Koala6977.HigherDetect

open MvPolynomial
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}
local notation "R" => MvPolynomial (Fin n) K
variable {P : Ideal (MvPolynomial (Fin n) K)} [P.IsPrime]
  {a : Fin n → K} {F g x : MvPolynomial (Fin n) K} {r p : ℕ}

private theorem singular_dir_sym (a : Fin n → K) (hx : Sym P (r+1) x) :
    Sym P r (dir a x) := by
  unfold Sym dir
  simp only [MvPolynomial.smul_eq_C_mul, map_sum, map_mul]
  refine Ideal.sum_mem _ fun i _ => ?_
  exact Ideal.mul_mem_left _ _ (pderiv_sym i hx)

private theorem singular_dir_pow_mul (a : Fin n → K) (F g : R) (r : ℕ) :
    dir a (F ^ (r+1) * g) =
      F ^ r * (((r+1 : ℕ) : R) * dir a F * g + F * dir a g) := by
  simp only [dir, MvPolynomial.smul_eq_C_mul, pderiv_mul, pderiv_pow,
    Nat.add_sub_cancel, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

variable [CharP K p]

private theorem singular_remove_dir
    (hF : F ∈ P) (hd : dir a F ∉ P) (hp : r+1 < p)
    (h : ((r+1 : ℕ) : R) * dir a F * g + F * dir a g ∈ P) : g ∈ P := by
  have hne : ((r+1 : ℕ) : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact fun hdiv => (not_le_of_gt hp) (Nat.le_of_dvd (Nat.succ_pos _) hdiv)
  have hu : IsUnit ((r+1 : ℕ) : R) := by
    rw [← map_natCast (C : K →+* R)]
    exact (isUnit_iff_ne_zero.mpr hne).map C
  have hnot : ((r+1 : ℕ) : R) ∉ P :=
    fun hh => (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P hh hu)
  have hmul := P.sub_mem h (P.mul_mem_right (dir a g) hF)
  rw [add_sub_cancel_right] at hmul
  exact ((inferInstance : P.IsPrime).mem_or_mem hmul).resolve_left
    fun hbad => hd (((inferInstance : P.IsPrime).mem_or_mem hbad).resolve_left hnot)

/-- A factor with nonvanishing transverse derivative accounts for exactly one
unit of symbolic order per copy, for exponents strictly below the characteristic. -/
theorem singular_cancel_pow
    (hF : F ∈ P) (hd : dir a F ∉ P) (hp : r < p)
    (hx : Sym P (r+1) (F ^ r * g)) : g ∈ P := by
  induction r generalizing g with
  | zero =>
    rw [pow_zero, one_mul] at hx
    exact sym_one.mp hx
  | succ r ih =>
    have h := singular_dir_sym a hx
    rw [singular_dir_pow_mul] at h
    exact singular_remove_dir hF hd hp (ih (by omega) h)

/-- In the degree range where every polynomial in the prime has a common
factor, every symbolic order can be extracted as an ordinary power of it. -/
theorem singular_dvd_pow {D : ℕ}
    (hF : F ∈ P) (hd : dir a F ∉ P)
    (hall : ∀ y : R, y ∈ P → y.totalDegree ≤ D → F ∣ y)
    (hp : r < p) (hdeg : x.totalDegree ≤ D) (hx : Sym P r x) : F ^ r ∣ x := by
  by_cases h0 : x = 0
  · rw [h0]; exact dvd_zero _
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev : Sym P r x := Ideal.pow_le_pow_right (Nat.le_succ r) hx
    obtain ⟨g, hg⟩ := ih (by omega) hprev
    have hdg : g.totalDegree ≤ D := by
      have hdvd : g ∣ x := ⟨F ^ r, hg.trans (mul_comm _ _)⟩
      exact (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd h0).trans hdeg
    rw [hg] at hx ⊢
    have hmem := singular_cancel_pow hF hd (p := p) (by omega : r < p) hx
    rw [pow_succ]
    exact mul_dvd_mul_left _ (hall g hmem hdg)

/-- A single transverse direction suffices under the bounded-degree common
factor hypothesis. This proof uses no smoothness or residue-field lifting. -/
theorem detect_singular {D j : ℕ}
    (hF : F ∈ P) (hd : dir a F ∉ P)
    (hall : ∀ y : R, y ∈ P → y.totalDegree ≤ D → F ∣ y)
    (hp : j+1 < p) (hdeg : x.totalDegree ≤ D)
    (hx : Sym P (j+1) x) (hdir : Sym P (j+1) (dir a x)) :
    Sym P (j+2) x := by
  obtain ⟨g, hg⟩ := singular_dvd_pow hF hd hall hp hdeg hx
  rw [hg, singular_dir_pow_mul] at hdir
  have hgmem : g ∈ P :=
    singular_remove_dir hF hd hp (singular_cancel_pow hF hd (p := p) (by omega : j < p) hdir)
  rw [hg]
  refine sym_iff.mpr ⟨1, P.primeCompl.one_mem, ?_⟩
  rw [one_mul, show j + 2 = j + 1 + 1 from rfl, pow_succ P]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hF (j+1)) hgmem

end
end Koala6977.HigherDetect
end Packed

section Packed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000

namespace Koala6977.HigherDetect

open MvPolynomial
noncomputable section

/-- Residue-field lifting argument adapted from Jet4_Subcase2bRoute.local_mem_pow_of_hasse_gen.
The Taylor map and its coefficient convention agree definitionally. -/
private theorem local_mem_pow_of_hasse_gen {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    {n : ℕ} (loc : MvPolynomial (Fin n) k →ₐ[k] A) (F : MvPolynomial (Fin n) k) (d : ℕ)
    (h : ∀ α : Fin n →₀ ℕ, (α.sum fun _ v => v) < d → loc (H α F) ∈ IsLocalRing.maximalIdeal A) :
    loc F ∈ IsLocalRing.maximalIdeal A ^ d := by
  classical
  by_cases hd : d = 0
  · simp [hd, Ideal.one_eq_top]
  let m := IsLocalRing.maximalIdeal A
  have hm : m ^ d ≤ m := Ideal.pow_le_self hd
  let ρ : (A ⧸ m ^ d) →ₐ[k] IsLocalRing.ResidueField A := Ideal.Quotient.factorₐ k hm
  have hρ : Function.Surjective ρ := Ideal.Quotient.factor_surjective hm
  have hJ : RingHom.ker ρ.toRingHom ^ d = ⊥ := by
    change (RingHom.ker (Ideal.Quotient.factor hm)) ^ d = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
  let φ := (Ideal.Quotient.mkₐ k (m ^ d)).comp loc
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  let J := RingHom.ker ρ.toRingHom
  have hnil : IsNilpotent J := ⟨d, hJ⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k (IsLocalRing.ResidueField A)) ρ hρ hnil
  have hs (x : IsLocalRing.ResidueField A) : ρ (s x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k _) ρ hρ hnil x
  let r := ρ.comp φ
  let t (i : Fin n) : A ⧸ m ^ d := φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))
  have ht (i : Fin n) : t i ∈ J := by
    change ρ (φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))) = 0
    rw [map_sub, hs]
    exact sub_self (r (MvPolynomial.X i))
  let ev : MvPolynomial (Fin n) (MvPolynomial (Fin n) k) →+* A ⧸ m ^ d :=
    MvPolynomial.eval₂Hom (s.toRingHom.comp r.toRingHom) t
  have heval : ev.comp (shift (n := n) (K := k)).toRingHom = φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ev (shift (n := n) (K := k) (MvPolynomial.C c)) = φ (MvPolynomial.C c)
      have htc : shift (n := n) (K := k) (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
        simp [shift]
      rw [htc]
      simp only [ev, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, r.commutes, s.commutes, φ.commutes]
    · intro i; simp [ev, shift, t]
  have hzero : ev (shift (n := n) (K := k) F) = 0 := by
    conv_lhs => rw [MvPolynomial.as_sum (shift (n := n) (K := k) F), map_sum]
    apply Finset.sum_eq_zero
    intro α _
    have he : ev (MvPolynomial.monomial α ((shift (n := n) (K := k) F).coeff α)) =
        s (r ((shift (n := n) (K := k) F).coeff α)) * (α.prod fun i c => t i ^ c) :=
      MvPolynomial.eval₂Hom_monomial _ _ _ _
    rw [he]
    by_cases hα : (α.sum fun _ v => v) < d
    · have hr : r (H α F) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h α hα)
      change s (r (H α F)) * _ = 0
      rw [hr, map_zero, zero_mul]
    · have hprod0 : (α.prod fun i c => t i ^ c) = 0 := by
        apply Ideal.mem_bot.mp
        rw [← hJ]
        apply Ideal.pow_le_pow_right (le_of_not_gt hα)
        have hp := Ideal.prod_mem_prod (s := α.support)
          (I := fun i => J ^ α i) (x := fun i => t i ^ α i)
          (fun i _ => Ideal.pow_mem_pow (ht i) (α i))
        rwa [Finset.prod_pow_eq_pow_sum] at hp
      rw [hprod0, mul_zero]
  exact (RingHom.congr_fun heval F).symm.trans hzero

variable {K : Type*} [Field K] {n : ℕ} {P : Ideal (MvPolynomial (Fin n) K)}
  [P.IsPrime] {f : MvPolynomial (Fin n) K} {r p : ℕ} [CharP K p]
  {a b : Fin n → K}

theorem detect_smooth
    (hs : Algebra.FormallySmooth K (IsLocalRing.ResidueField (Localization.AtPrime P)))
    (hd : DetectFirst P a b) (hp : r+1 < p)
    (hf : Sym P (r+1) f) (ha : Sym P (r+1) (dir a f)) (hb : Sym P (r+1) (dir b f)) :
    Sym P (r+2) f := by
  let L := Localization.AtPrime P
  let loc := IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) L
  apply detect hd hp hf ha hb
  intro h
  have : Algebra.FormallySmooth K (IsLocalRing.ResidueField L) := hs
  apply local_mem_pow_of_hasse_gen loc f (r+2)
  intro α hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hα
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L P _).mpr (h α hα)

def direction (v : Fin n → K) :
    MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K where
  toFun := dir v
  map_add' x y := by simp [dir, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [dir, Derivation.map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem dir_comm (a b : Fin n → K) (x : MvPolynomial (Fin n) K) :
    dir a (dir b x) = dir b (dir a x) := by
  change (direction a) (∑ i, b i • pderiv i x) = ∑ i, b i • pderiv i (dir a x)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg (b i • ·) (dir_pderiv a i)

theorem dir_sym (v : Fin n → K) (hf : Sym P (r+1) f) : Sym P r (dir v f) := by
  unfold Sym dir
  rw [map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul]
  exact Ideal.mul_mem_left _ _ (pderiv_sym i hf)

theorem dir_support (v : Fin n → K) {J : Finset (Fin n →₀ ℕ)}
    (hJ : ∀ x ∈ J, ∀ y, y ≤ x → y ∈ J) (hf : f.support ⊆ J) :
    (dir v f).support ⊆ J := by
  intro e he
  by_contra h
  apply (MvPolynomial.mem_support_iff.mp he)
  unfold dir
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : f.coeff (e + Finsupp.single i 1) = 0 := by
    by_contra hne
    exact h (hJ _ (hf (MvPolynomial.mem_support_iff.mpr hne)) _ le_self_add)
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_pderiv, h0, zero_mul, smul_zero]

/-- Curvature for simultaneous symbolic vanishing in a downward-closed monomial window. -/
theorem curved_of_detect {ι : Type*} (T : Finset ι)
    (pr : ι → Ideal (MvPolynomial (Fin n) K)) [∀ i, (pr i).IsPrime]
    (J : Finset (Fin n →₀ ℕ)) (hJ : ∀ x ∈ J, ∀ y, y ≤ x → y ∈ J)
    (V : ℕ → Submodule K (MvPolynomial (Fin n) K)) [∀ i, FiniteDimensional K (V i)]
    (hv : ∀ f r, f ∈ V r ↔ f.support ⊆ J ∧ ∀ i ∈ T, Sym (pr i) r f)
    (detectPoint : ∀ i ∈ T, ∀ k < 12000, ∀ x : MvPolynomial (Fin n) K,
      x.support ⊆ J → Sym (pr i) (k+1) x → Sym (pr i) (k+1) (dir a x) →
      Sym (pr i) (k+1) (dir b x) → Sym (pr i) (k+2) x) :
    Koala6977.Shadow.Curved (fun r => (Module.finrank K (V r) : ℤ)) 0 12000 := by
  have ant : Antitone V := by
    intro i j hij x hx
    obtain ⟨hxJ, hxT⟩ := (hv x j).mp hx
    exact (hv x i).mpr ⟨hxJ, fun t ht => Ideal.pow_le_pow_right hij (hxT t ht)⟩
  have drop (v : Fin n → K) (k : ℕ) (x : MvPolynomial (Fin n) K) (hx : x ∈ V (k+1)) :
      direction v x ∈ V k := by
    obtain ⟨hxJ, hxT⟩ := (hv x (k+1)).mp hx
    exact (hv _ k).mpr ⟨dir_support v hJ hxJ, fun t ht => dir_sym v (hxT t ht)⟩
  apply Koala6977.Shadow.curved_of_shadow V (direction a) (direction b)
    ant (drop a) (drop b) (dir_comm a b)
  intro k hk x hx ha hb
  obtain ⟨hxJ, hxT⟩ := (hv x (k+1)).mp hx
  refine (hv x (k+2)).mpr ⟨hxJ, ?_⟩
  intro t ht
  exact detectPoint t ht k hk x hxJ
    (hxT t ht) (((hv _ _).mp ha).2 t ht) (((hv _ _).mp hb).2 t ht)

/-- Smooth-prime specialization of curved_of_detect. -/
theorem curved_symbolic {ι : Type*} (T : Finset ι)
    (pr : ι → Ideal (MvPolynomial (Fin n) K)) [∀ i, (pr i).IsPrime]
    (J : Finset (Fin n →₀ ℕ)) (hJ : ∀ x ∈ J, ∀ y, y ≤ x → y ∈ J)
    (V : ℕ → Submodule K (MvPolynomial (Fin n) K)) [∀ i, FiniteDimensional K (V i)]
    (hv : ∀ f r, f ∈ V r ↔ f.support ⊆ J ∧ ∀ i ∈ T, Sym (pr i) r f)
    (hs : ∀ i ∈ T, Algebra.FormallySmooth K (IsLocalRing.ResidueField (Localization.AtPrime (pr i))))
    (hd : ∀ i ∈ T, DetectFirst (pr i) a b)
    (hp : 12000 < p) :
    Koala6977.Shadow.Curved (fun r => (Module.finrank K (V r) : ℤ)) 0 12000 := by
  apply curved_of_detect (a := a) (b := b) T pr J hJ V hv
  intro t ht k hk x _ hx ha hb
  exact detect_smooth (hs t ht) (hd t ht) (p := p) (by omega) hx ha hb

#print axioms curved_of_detect
#print axioms curved_symbolic

end
end Koala6977.HigherDetect
end Packed

section Packed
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
    refine ⟨F, X l, Or.inr (Or.inl ⟨hf, hall⟩), j, l, ?_⟩
    rwa [pderiv_X_self, pderiv_X_of_ne hl, mul_one, mul_zero, sub_zero]
  · refine ⟨X 0, X 1, Or.inr (Or.inr hz), 0, 1, ?_⟩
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
end Packed
