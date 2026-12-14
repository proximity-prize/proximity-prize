import ProximityPrize.SubmissionLower.HigherDetect
import ProximityPrize.SubmissionLower.ShadowBridge
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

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
