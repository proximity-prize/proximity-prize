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

private def lowFast (i:ℕ) : ℕ :=
  let t:=i+1-68
  Mix86.tail (4105-7*t) (901-t) 0 0 0 0

private theorem lowOne (i:ℕ) : low (i+1) ≤ lowFast i := by
  let t:=i+1-68
  have est:=Mix86.tail_le (4105-7*t) (901-t) 0 0 0 0 le_rfl
  simp only [zero_mul,Nat.sub_zero] at est
  exact est

theorem lowBound : ∑ k∈range 1021, low (k+1) ≤ budget := by
  have est : sumCount lowFast 1021 ≤ budget := by decide +kernel
  rw [sumCount_eq] at est
  exact (sum_le_sum (fun k _=>lowOne k)).trans est

private theorem count_yes (n k:ℕ) :
    (∑ i∈range k, if i+1≤n then (4105:ℕ) else 0) ≤ n*4105 := by
  have cut:(∑ i∈range (min n k), if i+1≤n then (4105:ℕ) else 0)=
      (∑ i∈range k, if i+1≤n then (4105:ℕ) else 0):=by
    apply sum_subset (range_mono (min_le_right ..))
    intro i hi skip
    simp only [mem_range] at hi skip
    rw [if_neg (by omega)]
  rw [←cut]
  calc
    _ ≤ ∑ _i∈range (min n k), (4105:ℕ) := sum_le_sum fun _ _=>by split <;>omega
    _ = min n k *4105 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (min_le_left ..)

theorem twinBound : ∑ k∈range 1021,twin (k+1) ≤ budget := by
  have est : sumCount (fun i=>(i/2+26)*4105) 901 ≤ budget := by decide +kernel
  rw [sumCount_eq] at est
  simp only [twin]
  rw [sum_comm]
  exact (sum_le_sum fun i _=>count_yes (i/2+26) 1021).trans est

end Research6966.AxisWitness89
end

