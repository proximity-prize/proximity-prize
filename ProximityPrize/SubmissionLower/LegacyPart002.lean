-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart001

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
private def quotientMul (I : Ideal R) (g : R) :
    (R ⧸ I.colon {g}) →ₗ[R] (R ⧸ I) :=
  Submodule.liftQ (I.colon {g})
    ((Ideal.Quotient.mkₐ R I).toLinearMap.comp (LinearMap.mulLeft R g))
    (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      have hx' := Submodule.mem_colon_singleton.mp hx
      simpa [smul_eq_mul, mul_comm] using hx')
private theorem quotientMul_mk (I : Ideal R) (g x : R) :
    quotientMul I g (Ideal.Quotient.mk (I.colon {g}) x) = Ideal.Quotient.mk I (g * x) :=
  rfl
private theorem quotientMul_injective (I : Ideal R) (g : R) :
    Function.Injective (quotientMul I g) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [LinearMap.mem_ker, quotientMul_mk, Ideal.Quotient.eq_zero_iff_mem] at hy
  rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  exact hy
private theorem quotientMul_exact (I : Ideal R) (g : R) :
    Function.Exact (quotientMul I g)
      (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {g})) := by
  rw [LinearMap.exact_iff]
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker] at hy
    change Ideal.Quotient.mk (I ⊔ Ideal.span {g}) x = 0 at hy
    rw [Ideal.Quotient.eq_zero_iff_mem] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    refine ⟨Ideal.Quotient.mk (I.colon {g}) c, ?_⟩
    rw [quotientMul_mk, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, mul_comm]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker, quotientMul_mk]
    change Ideal.Quotient.mk (I ⊔ Ideal.span {g}) (g * x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self g))
variable [Finite σ]
private theorem hilbert_step_any (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial σ k) (N : ℕ) (hN : g.totalDegree ≤ N) :
    affineHilbertFunction (I ⊔ Ideal.span {g}) N +
      affineHilbertFunction (I.colon {g}) (N - g.totalDegree) ≤
    affineHilbertFunction I N := by
  let J := I ⊔ Ideal.span {g}
  let A := I.colon {g}
  let q := Ideal.Quotient.factorₐ k (show I ≤ J from le_sup_left)
  let cut : quotientDegreeLE I N →ₗ[k] quotientDegreeLE J N :=
    (q.toLinearMap.domRestrict _).codRestrict _ fun y => by
      obtain ⟨p, hp, hpy⟩ := mem_quotientDegreeLE.mp y.property
      change q y.val ∈ _
      rw [← hpy]
      exact mk_mem_quotientDegreeLE hp
  have hcut : Function.Surjective cut := by
    intro y
    obtain ⟨p, hp, hpy⟩ := mem_quotientDegreeLE.mp y.property
    exact ⟨⟨Ideal.Quotient.mk I p, mk_mem_quotientDegreeLE hp⟩, Subtype.ext hpy⟩
  let mul := (quotientMul I g).restrictScalars k
  let emb : quotientDegreeLE A (N - g.totalDegree) →ₗ[k] quotientDegreeLE I N :=
    (mul.domRestrict _).codRestrict _ fun y => by
      obtain ⟨p, hp, hpy⟩ := mem_quotientDegreeLE.mp y.property
      change quotientMul I g y.val ∈ _
      rw [← hpy, quotientMul_mk, mul_comm]
      exact mk_mem_quotientDegreeLE ((MvPolynomial.totalDegree_mul p g).trans (by omega))
  have hemb (y : quotientDegreeLE A (N - g.totalDegree)) : emb y ∈ LinearMap.ker cut := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change q (quotientMul I g y.val) = 0
    have hex := LinearMap.exact_iff.mp (quotientMul_exact I g)
    have hm : quotientMul I g y.val ∈ LinearMap.range (quotientMul I g) :=
      LinearMap.mem_range_self _ _
    rw [← hex] at hm
    exact hm
  have hinj : Function.Injective (emb.codRestrict (LinearMap.ker cut) hemb) := by
    intro x y he
    exact Subtype.ext (quotientMul_injective I g (congrArg (fun z => z.val.val) he))
  have hker := LinearMap.finrank_le_finrank_of_injective hinj
  have hrank := cut.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hcut, finrank_top] at hrank
  change affineHilbertFunction J N + affineHilbertFunction A (N - g.totalDegree) ≤ _
  unfold affineHilbertFunction
  omega
theorem hp_step (d : ℕ) (I : Ideal (MvPolynomial σ k))
    (g : MvPolynomial σ k) (hI : (affineHilbertPolynomial I).natDegree ≤ d) :
    (affineHilbertPolynomial (I ⊔ Ideal.span {g})).coeff d +
      (affineHilbertPolynomial (I.colon {g})).coeff d ≤
    (affineHilbertPolynomial I).coeff d := by
  let J := I ⊔ Ideal.span {g}
  let A := I.colon {g}
  let b := g.totalDegree
  let S := affineHilbertPolynomial J + Polynomial.taylor (-(b : ℚ)) (affineHilbertPolynomial A)
  have hA : (affineHilbertPolynomial A).natDegree ≤ d :=
    (natDegree_affineHilbertPolynomial_le_of_le Ideal.le_colon).trans hI
  have hJ : (affineHilbertPolynomial J).natDegree ≤ d :=
    (natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans hI
  have hS : S.natDegree ≤ d :=
    Polynomial.natDegree_add_le_of_degree_le hJ (by rwa [Polynomial.natDegree_taylor])
  have hc : S.coeff d ≤ (affineHilbertPolynomial I).coeff d := by
    refine Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hS hI ?_
    obtain ⟨N₀, h₀⟩ := exists_eval_affineHilbertPolynomial A
    filter_upwards [eventually_eval_affineHilbertPolynomial J,
      eventually_eval_affineHilbertPolynomial I,
      eventually_ge_atTop (N₀ + b)] with N h₁ h₂ hN
    have hb : b ≤ N := by omega
    simp only [S, Polynomial.eval_add, Polynomial.taylor_eval, h₁, h₂, ← sub_eq_add_neg,
      ← Nat.cast_sub hb, h₀ (N - b) (by omega : N₀ ≤ N - b)]
    exact_mod_cast hilbert_step_any I g N hb
  simpa only [S, Polynomial.coeff_add, Polynomial.coeff_taylor_of_natDegree_le _ hA] using hc
theorem hp_nonneg (d : ℕ) (P : Ideal (MvPolynomial σ k))
    (hP : (affineHilbertPolynomial P).natDegree ≤ d) :
    0 ≤ (affineHilbertPolynomial P).coeff d :=
  Polynomial.coeff_nonneg_of_natDegree_le_of_eventually_eval_natCast_nonneg
    hP (eventually_eval_affineHilbertPolynomial_nonneg P)
theorem local_step (I A : Ideal R) (g : R) (x : σ → k) (N t : ℕ)
    (ha : A ≤ I.colon {g}) (hg : g ∈ thick x t) :
    localSize I x (N+t) ≤ localSize (I ⊔ Ideal.span {g}) x (N+t) + localSize A x N := by
  let L := I ⊔ thick x (N+t+1)
  let B := A ⊔ thick x (N+1)
  have hB : B ≤ L.colon {g} := by
    apply sup_le
    · intro y hy
      exact Submodule.mem_colon_singleton.mpr
        (Ideal.mem_sup_left (Submodule.mem_colon_singleton.mp (ha hy)))
    · intro y hy
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      apply Ideal.mem_sup_right
      rw [show N+t+1 = N+1+t by omega]
      exact thick_mul hy hg
  let q := (Ideal.Quotient.factorₐ k (show L ≤ L ⊔ Ideal.span {g} from le_sup_left)).toLinearMap
  let v := (quotientMul L g).restrictScalars k
  have he : LinearMap.ker q ≤ LinearMap.range v := by
    intro y hy
    have hex := LinearMap.exact_iff.mp (quotientMul_exact L g)
    exact (show y ∈ LinearMap.range (quotientMul L g) by rw [←hex]; exact hy)
  have hb : Function.Surjective (Ideal.Quotient.factorₐ k hB).toLinearMap :=
    Ideal.Quotient.factor_surjective hB
  let _ : Module.Finite k (R ⧸ B) := thick_finite A x N
  let _ : Module.Finite k (R ⧸ L) := thick_finite I x (N+t)
  let _ : Module.Finite k (R ⧸ L.colon {g}) := Module.Finite.of_surjective _ hb
  have hker := (Submodule.finrank_mono he).trans
    (v.finrank_range_le.trans (LinearMap.finrank_le_finrank_of_surjective hb))
  have hr := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective (show L ≤ L ⊔ Ideal.span {g} from le_sup_left)),finrank_top] at hr
  have hl : L ⊔ Ideal.span {g} = I ⊔ Ideal.span {g} ⊔ thick x (N+t+1) := sup_right_comm _ _ _
  unfold localSize
  rw [← hl]
  exact hr.ge.trans (Nat.add_le_add_left hker _)
theorem volume_step (I A : Ideal R) (g : R) (T : Finset (σ → k)) (N t : ℕ)
    (ha : A ≤ I.colon {g}) (hg : ∀ x ∈ T, g ∈ thick x t) :
    volume I T (N+t) ≤ volume (I ⊔ Ideal.span {g}) T (N+t) + volume A T N := by
  rw [volume,volume,volume,←sum_add_distrib]
  exact sum_le_sum fun x hx => local_step I A g x N t ha (hg x hx)
theorem volume_subadd (I : Ideal R) (g : R) (T : Finset (σ → k)) (N : ℕ) :
    volume I T N ≤ volume (I ⊔ Ideal.span {g}) T N + volume (I.colon {g}) T N :=
  volume_step I _ g T N 0 le_rfl (fun _ _ => in_thick.mpr fun _ h => by omega)
end Koala73.Geometry
end
end
