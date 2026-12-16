import ProximityPrize.SubmissionBinaryLower.FourthJetHead49
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

def frac (j:ℕ) (u:ℝ):ℝ:=min ((j+1:ℕ):ℝ) u-min (j:ℝ) u
theorem frac_nn (j:ℕ) (u:ℝ) : 0≤ frac j u:=by
  unfold frac
  exact sub_nonneg.mpr (min_le_min (by norm_num) le_rfl)
theorem frac_eq {j:ℕ} {u:ℝ} (low:u≤ j) : frac j u=0:=by
  unfold frac
  rw [min_eq_right low,min_eq_right (low.trans (by norm_num)),sub_self]

namespace Curve.Sect
variable {g:Curve L} {B:ℕ} (s:g.Sect B)

def fee (s:g.Sect B) (n:ℕ) (z:ℝ) : ℝ := ∑j∈Finset.range n,(s.m j:ℝ)*frac j z
theorem fee_step (j:ℕ) (z:ℝ):
    s.fee (j+1) z=s.fee j z+s.m j*frac j z:=Finset.sum_range_succ _ _
theorem fee_eq {z:ℝ} {j:ℕ} (le:(j:ℝ)≤ z):s.fee j z=s.M j:=by
  induction j with
  | zero=>simp[fee]
  | succ j ih=>
    have h:(j:ℝ)≤ z:=le_trans (by norm_num) le
    rw [s.fee_step,ih h,frac,min_eq_left le,min_eq_left h,←s.step,Nat.cast_succ,Nat.cast_add];ring

theorem affine (z:ℝ) (zn:0≤ z) {a b:ℝ} (bn:0≤ b) (bound:∀j:ℕ,(s.M j:ℝ)≤ a+b*j)
    (n:ℕ) : s.fee n z ≤ a+b*min (n:ℝ) z := by
  induction n with
  | zero=>
    simp only [fee,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,min_eq_left zn,mul_zero,add_zero]
    have h:=bound 0
    simp only [zero,Nat.cast_zero,mul_zero,add_zero] at h
    exact h
  | succ n ih=>
    rcases le_total z (n:ℝ) with lo|hi
    · have h:z≤((n+1:ℕ):ℝ):=lo.trans (by norm_num)
      rw [s.fee_step,frac_eq lo,mul_zero,add_zero,min_eq_right h]
      rwa [min_eq_right lo] at ih
    rcases le_total ((n+1:ℕ):ℝ) z with be|mid
    · rw [s.fee_eq be,min_eq_left be]
      exact bound _
    rw [s.fee_step,s.fee_eq hi,frac,min_eq_left hi,min_eq_right mid]
    have first:=bound n
    have second:=bound (n+1)
    rw [←s.step,Nat.cast_add,Nat.cast_succ] at second
    have i:=mul_le_mul_of_nonneg_right first (sub_nonneg.mpr mid)
    have k:=mul_le_mul_of_nonneg_right second (sub_nonneg.mpr hi)
    rw [Nat.cast_succ] at i
    linarith

theorem fee_le {z:ℝ} (zn:0≤ z) {a b:ℝ} (bn:0≤ b) (bound:∀j:ℕ,(s.M j:ℝ)≤ a+b*j):
    s.fee B z≤ a+b*z:=
  (s.affine z zn bn bound B).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_right _ _) bn))

theorem fee_zero : s.fee B 0=0:=by
  exact Finset.sum_eq_zero (fun j _=>by rw [frac_eq (show (0:ℝ)≤ j by positivity),mul_zero])

theorem small (hp:g.Prim) {z:ℝ} (zn:0≤ z) : s.fee B z≤1+4*z:=
  s.fee_le zn (by norm_num) (fun j=>by rw [add_comm];exact_mod_cast s.growth hp j)

theorem fee_r {z:ℝ} (zn:0≤ z) : s.fee B z≤ s.r:=by
  simpa using s.fee_le zn (a:=s.r) (b:=0) le_rfl (fun j=>by simpa using s.leR j)
theorem fee_a {z:ℝ} (zn:0≤ z) : s.fee B z≤ a g B+4*z:=
  s.fee_le zn (by norm_num) (fun j=>by exact_mod_cast s.ca j)
theorem fee_b {z:ℝ} (zn:0≤ z) : s.fee B z≤ b g B+2*z:=
  s.fee_le zn (by norm_num) (fun j=>by exact_mod_cast s.cb j)
theorem fee_e {z:ℝ} (zn:0≤ z) : s.fee B z≤ s.e+1+3*z:=
  s.fee_le zn (by norm_num) (fun j=>by rw [add_right_comm];exact_mod_cast s.ce j)
theorem fee_d {z:ℝ} (zn:0≤ z) : s.fee B z≤ s.d+1+1*z:=
  s.fee_le zn (by norm_num) (fun j=>by rw [add_right_comm,one_mul];exact_mod_cast s.cd j)
end Curve.Sect
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
