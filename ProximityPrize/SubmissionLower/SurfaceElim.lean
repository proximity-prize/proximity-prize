import ProximityPrize.SubmissionLower.SurfaceTrace
import Mathlib.RingTheory.Polynomial.Resultant.Basic
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
-- Last-coordinate chart and elimination identity adapted from Atlas71.Last.
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
def roll (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin (n+1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  (renameEquiv k (finRotate (n+1))).trans (finSuccEquiv k n)
theorem roll_eq (f : A) : roll k n f = finSuccEquiv k n (rename (finRotate (n+1)) f) := rfl
theorem shift_rotate (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
theorem roll_degree (f : A) : (roll k n f).natDegree = degreeOf (Fin.last n) f := by
  rw [roll_eq,natDegree_finSuccEquiv,←finRotate_last,degreeOf_rename_of_injective
    (finRotate (n+1)).injective]
theorem roll_rename (f : B) : roll k n (rename Fin.castSucc f) = Polynomial.C f := by
  let h : B →ₐ[k] Polynomial B := (roll k n).toAlgHom.comp (rename Fin.castSucc)
  let h' : B →ₐ[k] Polynomial B := Polynomial.CAlgHom
  have he : h = h' := by
    ext i : 1
    change roll k n (rename Fin.castSucc (MvPolynomial.X i)) = Polynomial.C (MvPolynomial.X i)
    rw [roll_eq,rename_X,rename_X,shift_rotate,finSuccEquiv_X_succ]
  exact AlgHom.congr_fun he f
theorem roll_support {d : Fin n →₀ ℕ}
    (h : d ∈ ((roll k n F).coeff i).support) :
    ∃ m ∈ F.support, ∀ j : Fin n, d j = m j.castSucc := by
  rw [roll_eq,mem_support_coeff_finSuccEquiv,support_rename_of_injective
    (finRotate (n+1)).injective] at h
  obtain ⟨m,hm,he⟩ := mem_image.mp h
  refine ⟨m,hm,fun j => ?_⟩
  have hv := Finsupp.mapDomain_apply_of_injective (finRotate (n+1)).injective m j.castSucc
  rw [he,shift_rotate,Finsupp.cons_succ] at hv
  exact hv
theorem eliminate (hf : F ∈ P) (hg : 0 < degreeOf (Fin.last n) F) {G : A} (h : G ∈ P) :
    (roll k n F).resultant (roll k n G) (roll k n F).natDegree (roll k n G).natDegree ∈
      P.comap (rename Fin.castSucc : B →ₐ[k] A) := by
  have hn : (roll k n F).natDegree ≠ 0 := by rw [roll_degree];exact hg.ne'
  obtain ⟨p,q,_,_,he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (roll k n F) (roll k n G)
    le_rfl le_rfl (.inl hn)
  rw [←roll_rename] at he
  have he' := congrArg (roll k n).symm he
  rw [map_add,map_mul,map_mul,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply] at he'
  rw [Ideal.mem_comap,←he']
  exact P.add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_right _ _ h)
open Koala73.Geometry
theorem exact_elim (hf : Prime F) (hg : 0 < degreeOf (Fin.last n) F) {G : A}
    (hh : G ∉ Ideal.span {F}) :
    (roll k n F).resultant (roll k n G) ≠ 0 := by
  let ρ := algebraMap B (FractionRing B)
  have inj : Function.Injective ρ := IsFractionRing.injective _ _
  have hr : Irreducible (roll k n F) := (MulEquiv.irreducible_iff (roll k n).toMulEquiv).mpr hf.irreducible
  have hm := hr.isPrimitive (by rw [roll_degree];exact hg.ne')
  have h₁ : Irreducible (Polynomial.map ρ (roll k n F)) :=
    hm.irreducible_iff_irreducible_map_fraction_map.mp hr
  have h₂ : IsCoprime (Polynomial.map ρ (roll k n F)) (Polynomial.map ρ (roll k n G)) := by
    apply h₁.coprime_iff_not_dvd.mpr
    intro h
    have hv := hm.dvd_of_fraction_map_dvd_fraction_map h
    apply hh
    rw [Ideal.mem_span_singleton]
    simpa using map_dvd (roll k n).symm hv
  have he := Polynomial.resultant_ne_zero _ _ h₂
  rw [Polynomial.natDegree_map_eq_of_injective inj,Polynomial.natDegree_map_eq_of_injective inj,
    Polynomial.resultant_map_map] at he
  exact fun h => he (by rw [h,map_zero])

theorem price {a b : ℕ} {w : Fin n → ℕ} {p q : Polynomial B}
    (hp : ∀ i,WeightCap w a (p.coeff i)) (hq : ∀ i,WeightCap w b (q.coeff i)) :
    WeightCap w (p.natDegree*b+q.natDegree*a) (p.resultant q) := by
  let d := p.natDegree
  let e := q.natDegree
  let t : Fin (d+e) → ℕ := Fin.addCases (fun _ : Fin d => b) (fun _ : Fin e => a)
  have hb : p.natDegree*b+q.natDegree*a = ∑ j,t j := by
    rw [Fin.sum_univ_add t]
    simp [t,d,e]
  rw [hb,Polynomial.resultant,Matrix.det_apply]
  apply WeightCap.sum
  intro σ _
  have hu : WeightCap w (∑ j,t j) (∏ j, p.sylvester q d e (σ j) j) := by
    apply WeightCap.prod (g:=t)
    intro j _
    induction j using Fin.addCases with
    | left l =>
      simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,t]
      split
      · exact hq _
      exact WeightCap.zero
    | right l =>
      simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,t]
      split
      · exact hp _
      exact WeightCap.zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh|hh
  · simpa [hh] using hu
  simpa [hh] using hu.neg

theorem roll_cap {a : ℕ} {w : Fin (n+1) → ℕ} (h : WeightCap w a F) (j : ℕ) :
    WeightCap (fun m : Fin n => w m.castSucc) a ((roll k n F).coeff j) := by
  intro d hd
  obtain ⟨m,hm,he⟩ := roll_support hd
  refine le_trans ?_ (h m hm)
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,Fin.sum_univ_castSucc]
  simp only [he]
  exact Nat.le_add_right ..

theorem order_cap {a : ℕ} {w : Fin (n+1) → ℕ} (h : WeightCap w a F) :
    (roll k n F).natDegree * w (Fin.last n) ≤ a := by
  rw [roll_degree]
  by_cases ht : w (Fin.last n) = 0
  · simp [ht]
  rw [←Nat.le_div_iff_mul_le (by omega)]
  apply degreeOf_le_iff.mpr
  intro m hm
  rw [Nat.le_div_iff_mul_le (by omega)]
  refine le_trans ?_ (h m hm)
  rw [Finsupp.weight_eq_sum,Fin.sum_univ_castSucc]
  exact Nat.le_add_left ..
end Aster71.Shadow
end
end
