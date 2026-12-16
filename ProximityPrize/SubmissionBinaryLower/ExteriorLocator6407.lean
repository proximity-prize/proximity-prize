import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorRootCount6407
import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6401Params
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem choose_two_even_of_four (n : ℕ) (h : 4∣n) : 2∣n.choose 2 := by
  obtain ⟨u,rfl⟩ := h
  rw [Nat.choose_two_right]
  have e : (4*u)*(4*u-1)=2*(2*(u*(4*u-1))) := by ring
  rw [e,Nat.mul_div_cancel_left _ (by decide)]
  exact dvd_mul_right _ _

theorem locator_structure :
    Ndom.derivative=C (Ndom.coeff 1) ∧ Ndom.coeff 1≠0 ∧
      hasseDeriv 2 Ndom=C (Ndom.coeff 2) := by
  obtain ⟨hlin,hnz⟩ := subDomPoly_linearized_and_coeff1 21 le_rfl
  rw [subDomPoly_21] at hlin hnz
  refine ⟨?_,hnz,?_⟩
  · apply Polynomial.ext
    intro i
    by_cases zero : i=0
    · subst i
      simp [coeff_derivative]
    have bound : Ndom.coeff (i+1)*((i:K)+1)=0 := by
      by_cases h : Ndom.coeff (i+1)=0
      · simp [h]
      obtain ⟨d,e⟩ := hlin (i+1) h
      have dp : 1≤ d := by
        by_contra! q
        have dz : d=0 := by omega
        simp [dz] at e
        omega
      have dd : 2∣i+1 := by
        rw [e]
        simpa only [pow_one] using (pow_dvd_pow (2:ℕ) dp)
      have x : ((i+1:ℕ):K)=0 := (CharP.cast_eq_zero_iff K 2 _).mpr dd
      simpa only [Nat.cast_add,Nat.cast_one,mul_zero] using congrArg (Ndom.coeff (i+1) * ·) x
    simpa [coeff_derivative,coeff_C,zero] using bound
  · apply Polynomial.ext
    intro i
    by_cases zero : i=0
    · subst i
      simp [hasseDeriv_coeff]
    have bound : ((Nat.choose (i+2) 2:ℕ):K)*Ndom.coeff (i+2)=0 := by
      by_cases h : Ndom.coeff (i+2)=0
      · simp [h]
      obtain ⟨d,e⟩ := hlin (i+2) h
      have dp : 2≤ d := by
        by_contra! q
        interval_cases d <;> norm_num at e <;> omega
      have dd : 4∣i+2 := by
        rw [e]
        exact pow_dvd_pow (2:ℕ) dp
      rw [(CharP.cast_eq_zero_iff K 2 _).mpr (choose_two_even_of_four _ dd),zero_mul]
    simpa [hasseDeriv_coeff,coeff_C,zero] using bound

theorem locator_operator_coefficient :
    ∃ κ : K[X],κ.natDegree≤0 ∧ hasseDeriv 2 Ndom=κ*Ndom.derivative := by
  obtain ⟨d,nd,h⟩ := locator_structure
  refine ⟨C (Ndom.coeff 2 / Ndom.coeff 1),(natDegree_C _).le,?_⟩
  rw [d,h,←C_mul,div_mul_cancel₀ _ nd]

theorem locator_degree : Ndom.natDegree=2097152 := by
  unfold Ndom
  rw [natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (BinaryIRSProfile.domain i))]
  simp [BinaryIRSProfile.card_index]

theorem locator_root (i : I) : Ndom.eval (BinaryIRSProfile.domain i)=0 := by
  unfold Ndom
  simp only [eval_prod,eval_sub,eval_X,eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
