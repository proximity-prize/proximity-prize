import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000

namespace Koala29.Harmonic
open Finset
def weight(k m:ℕ):=if k≤1 then 0 else m/k

def cost(m:ℕ):= ∑k∈range 132163,weight k m

/-- A block of length d starting at k costs at most a millionths of m. -/
private theorem block{k d a:ℕ}(hk:2≤k)(ha:1000000*d≤a*k)(m:ℕ):
  1000000*(∑i∈range d,weight (k+i) m)≤a*m:=by
 have hb:(∑i∈range d,weight (k+i) m)≤ ∑_i∈range d,m/k:=by
  apply sum_le_sum
  intro i _
  rw[weight,ite_eq_right (by omega)]
  exact Nat.div_le_div_left (Nat.le_add_right _ _) (by omega)
 rw[sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at hb
 calc
  _≤1000000*(d*(m/k)):=Nat.mul_le_mul_left _ hb
  _=1000000*d*(m/k):=(Nat.mul_assoc ..).symm
  _≤a*k*(m/k):=Nat.mul_le_mul_right _ ha
  _≤a*m:=by rw[Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_div_le m k)

/-- Charge whole blocks against a remaining budget r in millionths. -/
private def scan:ℕ→ℕ→ℕ→Bool
 | 0,k,_=>decide (132163≤k)
 | n+1,k,r=>
  let d:=max 1 (k/12)
  let a:=(1000000*d+k-1)/k
  decide (1000000*d≤a*k∧a≤r) && scan n (k+d) (r-a)

private theorem scan_bound(m n:ℕ){k r:ℕ}(hk:2≤k)(h:scan n k r=true):
  1000000*cost m≤1000000*(∑i∈range k,weight i m)+r*m:=by
 induction n generalizing k r with
 | zero=>
  have hle:132163≤k:=of_decide_eq_true h
  exact(Nat.mul_le_mul_left _ (sum_le_sum_of_subset (range_mono hle))).trans
   (Nat.le_add_right _ _)
 | succ n ih=>
  let d:=max 1 (k/12)
  let a:=(1000000*d+k-1)/k
  change (decide (1000000*d≤a*k∧a≤r) && scan n (k+d) (r-a))=true at h
  rw[Bool.and_eq_true,decide_eq_true_eq] at h
  apply(ih (hk.trans (Nat.le_add_right k d)) h.2).trans
  rw[sum_range_add,Nat.mul_add,Nat.add_assoc]
  apply Nat.add_le_add_left
  apply(Nat.add_le_add_right (block hk h.1.1 m) ((r-a)*m)).trans
  rw[←Nat.add_mul,Nat.add_sub_of_le h.1.2]

private theorem checked:scan 133 2 11748150=true:=by decide+kernel

theorem cost_millionths(m:ℕ):1000000*cost m≤11748150*m:=by
 have h:=scan_bound m 133 (le_refl 2) checked
 have hz:(∑i∈range 2,weight i m)=0:=by
  apply sum_eq_zero
  intro i hi
  rw[weight,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
 rwa[hz,Nat.mul_zero,Nat.zero_add] at h

/- The finite-sum estimate is uniform in m. Keep the bound in the calling interface. -/
set_option linter.unusedVariables false in
theorem cost_le{m:ℕ}(hm:m≤132162):cost m≤12*m:=by
 apply Nat.le_of_mul_le_mul_left (c:=1000000) _ (by decide)
 rw[←Nat.mul_assoc]
 exact(cost_millionths m).trans (Nat.mul_le_mul_right _ (by decide))

end Koala29.Harmonic
