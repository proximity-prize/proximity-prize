import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Room80
namespace Koala6980.Filtration
open Finset
set_option autoImplicit false
def batches (D : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1,k => D (k+1) + batches D n (k+1)

theorem blocks (D f : ℕ → ℕ) (J N d : ℕ)
    (bd : ∀ k ≤ J, ∀ w, w+d*k < N → f w ≤ D (k+1))
    (last : D (J+1) = 0) :
    ∑ w ∈ range N, f w ≤ d * batches D J 0 := by
  suffices go : ∀ n k, k+n = J →
      ∑ w ∈ range (N-d*k), f w ≤ d * batches D n k by simpa using go J 0 (by omega)
  intro n
  induction n with
  | zero =>
    intro k h
    have eq : k = J := by omega
    subst k
    have z : ∑ w ∈ range (N-d*J), f w = 0 := sum_eq_zero fun w hw => by
      have := mem_range.mp hw
      exact Nat.eq_zero_of_le_zero ((bd J le_rfl w (by omega)).trans last.le)
    rw [z];exact Nat.zero_le _
  | succ n ih =>
    intro k h
    let x := N-d*(k+1)
    let y := N-d*k
    have eq : x+(y-x) = y := by unfold x y;rw [Nat.mul_succ];omega
    have len : y-x ≤ d := by unfold x y;rw [Nat.mul_succ];omega
    have ss : ∑ i ∈ range (y-x), f (x+i) ≤ d*D (k+1) := by
      apply le_trans _ (Nat.mul_le_mul_right _ len)
      calc _ ≤ ∑ _i ∈ range (y-x), D (k+1) := by
              apply sum_le_sum; intro i m
              have := mem_range.mp m
              apply bd k (by omega)
              unfold y at *; omega
           _ = _ := by simp
    change ∑ w ∈ range y, f w ≤ _
    rw [←eq,sum_range_add,batches,mul_add,add_comm (d*D _)]
    exact Nat.add_le_add (ih (k+1) (by omega)) ss
end Koala6980.Filtration
