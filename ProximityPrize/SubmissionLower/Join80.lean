import ProximityPrize.SubmissionLower.Remaining6980
import ProximityPrize.SubmissionLower.Port79_01

/-! Conditional interface only. It accounts for the height fees and the verified
terminal interval. Three counting bounds for the 179633 family are required. -/
set_option autoImplicit false
namespace Koala6980.Join80
open ProximityPrize.Benchmark
open Koala6979.Part01 (WindowBound)
open Rise07 (Paid fee markRoom)

theorem claim_of_counts {a b : ℕ} {x y z : ℕ}
    (low : WindowBound 1 a x) (mid : WindowBound (↑(a+1 : ℕ)) b y)
    (upper : WindowBound (↑(b+1 : ℕ)) 33599 z)
    (payL : x + fee 1 ≤ markRoom) (payM : y + fee (a+1) ≤ markRoom)
    (payU : z + fee (b+1) ≤ markRoom) : ProtocolClaim 6980 305 969 := by
  have L := Paid.of_window (a := 1) (b := a) (x := x) low
  have M := Paid.of_window (a := a+1) (b := b) (x := y) mid
  have U := Paid.of_window (a := b+1) (b := 33599) (x := z) upper
  rw [Nat.cast_add,Nat.cast_one] at M U
  refine Rise07.claim_of_paid Join01.scalar_list_bound
    (Paid.join (Paid.join (Paid.join L M) U)
      (Paid.of_window (a := 33600) terminal_window)) ?_
  exact max_le (max_le (max_le payL payM) payU) (by decide +kernel)

theorem claim_of_three (low : WindowBound 1 2428 266104228462741979)
    (middle : WindowBound 2429 2733 227753372055987163)
    (upper : WindowBound 2734 33599 233315452194112082) : ProtocolClaim 6980 305 969 :=
  claim_of_counts (a := 2428) (b := 2733) low middle upper (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

#print axioms claim_of_counts
#print axioms claim_of_three
end Koala6980.Join80
