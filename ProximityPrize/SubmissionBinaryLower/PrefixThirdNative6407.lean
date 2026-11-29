import ProximityPrize.SubmissionBinaryLower.PrefixExactOrder6407
import Mathlib.Algebra.Polynomial.Expand
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6407Table4Common B6401ContactKerD B6401KerDOrders
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- The two odd coefficient positions share the same native kernel-D
coefficient. At order three this is the top coefficient of the nonzero
slope-free fibre. -/
theorem native_pure_third_coefficient (D : KerD45Data) (i : I) :
    ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff 4).coeff 1 =
      ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff 5).coeff 0 := by
  rw [D.shiftBi_f1_eq,D.shiftBi_f0_eq,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
  norm_num
  have one (p : K[X]) : (X*p).coeff 1=p.coeff 0 := by
    simpa only [Nat.zero_add] using (coeff_X_mul p 0)
  have even (p : K[X]) : (p.comp (X^2)).coeff 1=0 := by
    rw [←expand_eq_comp_X_pow,coeff_expand (by decide : 0<2)]
    simp
  exact even _

theorem native_third_orders (D : KerD45Data) (i : I) (three : D.k i=3)
    (nz : ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff 5).coeff 0≠0) :
    let f := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0
    let h := shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1
    OrdinaryOrder h 5 ∧ ¬OrdinaryOrder h 6 ∧ OrdinaryOrder (corrected f h) 7 := by
  refine ⟨?_,?_,?_⟩
  · intro u v b
    exact (D.local_biMult_f0_f1 i).2 u v (by rw [three]; exact b)
  · intro ord
    exact nz ((native_pure_third_coefficient D i).symm.trans (ord 1 4 (by decide)))
  · simpa only [three,show (2*3+1:ℕ)=7 by decide] using corrected_order_of_native_at D i

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
