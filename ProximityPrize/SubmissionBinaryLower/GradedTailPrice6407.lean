import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedTailPrice
open scoped BigOperators
set_option maxHeartbeats 1200000
private theorem affine_sum (n:ℕ) (A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw [Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
theorem sum6 (n A B C D:ℕ) (hB: ∀ j< n,B*j≤ A) (hD: ∀ j< n,D*j≤ C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have eq:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jn:=Finset.mem_range.mp hj
  rw [Nat.cast_mul,Nat.cast_sub (hB j jn),Nat.cast_sub (hD j jn),Nat.cast_mul,Nat.cast_mul]
 rw [eq,affine_sum]
end ProximityPrize.SubmissionBinaryLower.B6407GradedTailPrice
