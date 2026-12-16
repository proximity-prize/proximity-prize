import ProximityPrize.SubmissionLower.AxisBill89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}

open HelperWindowGrouping (sumCount sumCount_eq)
open Mix86 (tail tail_le)

theorem count_yes (u n k:ℕ) :
    (∑ i∈range k, if i+1≤n then (u:ℕ) else 0) ≤ n*u := by
  have cut:(∑ i∈range (min n k), if i+1≤n then (u:ℕ) else 0)=
      (∑ i∈range k, if i+1≤n then (u:ℕ) else 0):=by
    apply sum_subset (range_mono (min_le_right ..))
    intro i hi skip
    simp only [mem_range] at hi skip
    rw [if_neg (by omega)]
  rw [←cut]
  calc
    _ ≤ ∑ _i∈range (min n k), (u:ℕ) := sum_le_sum fun _ _=>by split <;>omega
    _ = min n k *u := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (min_le_left ..)

theorem twinBound : ∑ k∈range 1026,twin (k+1) ≤ budget := by
  have est : sumCount (fun i=>(i/2+28)*(4146-i)) 901 ≤ budget := by decide +kernel
  rw [sumCount_eq] at est
  simp only [twin]
  rw [sum_comm]
  exact (sum_le_sum fun i _=>count_yes (4146-i) (i/2+28) 1026).trans est

end Research6966.AxisWitness89
end

