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

def lowFast (c r a l i:ℕ) : ℕ :=
  let t:=i+1-r
  (431001-a*t)*(60001-l*t)*Mix86.tail (4146-c*t) (901-t) 0 0 0 0

private theorem lowOne (c r a l i:ℕ) : low c r a l (i+1) ≤ lowFast c r a l i := by
  let t:=i+1-r
  have est:=Mix86.tail_le (4146-c*t) (901-t) 0 0 0 0 le_rfl
  simp only [zero_mul,Nat.sub_zero] at est
  exact Nat.mul_le_mul_left _ est

theorem lowBound (c r a l:ℕ) (est:sumCount (lowFast c r a l) 1039 ≤ area*budget) :
    ∑ k∈range 1039, low c r a l (k+1) ≤ area*budget := by
  rw [sumCount_eq] at est
  exact (sum_le_sum (fun k _=>lowOne c r a l k)).trans est

theorem lowMenu (d:ℕ) (flat:d≤160) :
    ∃ r l:ℕ,60000+900*d<(r+1)*2865 ∧ l≤d ∧
        sumCount (lowFast 6 r 0 l) 1039≤area*budget := by
  by_cases h1:d≤9
  · exact ⟨23,0,by omega,by omega,by decide +kernel⟩
  by_cases h2:d≤24
  · exact ⟨28,9,by omega,by omega,by decide +kernel⟩
  by_cases h3:d≤49
  · exact ⟨36,24,by omega,by omega,by decide +kernel⟩
  by_cases h4:d≤94
  · exact ⟨50,49,by omega,by omega,by decide +kernel⟩
  exact ⟨71,94,by omega,by omega,by decide +kernel⟩

private theorem count_yes (n k:ℕ) :
    (∑ i∈range k, if i+1≤n then (4146:ℕ) else 0) ≤ n*4146 := by
  have cut:(∑ i∈range (min n k), if i+1≤n then (4146:ℕ) else 0)=
      (∑ i∈range k, if i+1≤n then (4146:ℕ) else 0):=by
    apply sum_subset (range_mono (min_le_right ..))
    intro i hi skip
    simp only [mem_range] at hi skip
    rw [if_neg (by omega)]
  rw [←cut]
  calc
    _ ≤ ∑ _i∈range (min n k), (4146:ℕ) := sum_le_sum fun _ _=>by split <;>omega
    _ = min n k *4146 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (min_le_left ..)

theorem twinBound : ∑ k∈range 1039,twin (k+1) ≤ budget := by
  have est : sumCount (fun i=>(i/2+22)*4146) 901 ≤ budget := by decide +kernel
  rw [sumCount_eq] at est
  simp only [twin]
  rw [sum_comm]
  exact (sum_le_sum fun i _=>count_yes (i/2+22) 1039).trans est

end Research6966.AxisWitness89
end

