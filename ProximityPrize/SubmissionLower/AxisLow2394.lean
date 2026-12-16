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

theorem lowBound (c r a l:ℕ) (est:sumCount (lowFast c r a l) 1026 ≤ area*budget) :
    ∑ k∈range 1026, low c r a l (k+1) ≤ area*budget := by
  rw [sumCount_eq] at est
  exact (sum_le_sum (fun k _=>lowOne c r a l k)).trans est

theorem lowMenu7 (d:ℕ) (flat:d≤160) :
    ∃ r l:ℕ,60000+900*d<(r+1)*2100 ∧ l≤d ∧
        sumCount (lowFast 7 r 0 l) 1026≤area*budget := by
  by_cases h49:d≤49
  · exact ⟨49,0,by omega,by omega,by decide +kernel⟩
  by_cases h119:d≤119
  · exact ⟨79,50,by omega,by omega,by decide +kernel⟩
  exact ⟨97,120,by omega,by omega,by decide +kernel⟩
#print axioms lowMenu7

theorem lowMenu6 (d:ℕ) (flat:d≤160) :
    ∃ r l:ℕ,60000+900*d<(r+1)*2100 ∧ l≤d ∧
        sumCount (lowFast 6 r 100 l) 1026≤area*budget := by
  by_cases h10:d≤10
  · exact ⟨32,0,by omega,by omega,by decide +kernel⟩
  by_cases h28:d≤28
  · exact ⟨40,11,by omega,by omega,by decide +kernel⟩
  by_cases h59:d≤59
  · exact ⟨53,29,by omega,by omega,by decide +kernel⟩
  by_cases h112:d≤112
  · exact ⟨76,60,by omega,by omega,by decide +kernel⟩
  exact ⟨97,113,by omega,by omega,by decide +kernel⟩
#print axioms lowMenu6

theorem lowMenu6d (d:ℕ) (flat:d≤160) (large:61≤d) :
    ∃ r l:ℕ,60000+900*d<(r+1)*2100 ∧ l≤d ∧
        sumCount (lowFast 6 r 0 l) 1026≤area*budget := by
  by_cases h96:d≤96
  · exact ⟨69,61,by omega,by omega,by decide +kernel⟩
  exact ⟨97,97,by omega,by omega,by decide +kernel⟩
#print axioms lowMenu6d

end Research6966.AxisWitness89
end
