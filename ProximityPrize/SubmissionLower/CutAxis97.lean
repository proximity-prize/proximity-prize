import ProximityPrize.SubmissionLower.Proof04

namespace Koala6979.Proof04
open Part23 MvPolynomial
variable [c:ContactRegime87]
def capAt97 (i:ℕ):Caps 3 := ![capTotal97 i,capIndex97 i,0]
def twistCap97:Caps 3 := capAt97 c.tier
theorem twist_box97 {k:Type*} [Field k] {u:Jets k 3}
    (ht:u.totalDegree ≤ capTotal97 c.tier)
    (hj:weightedTotalDegree Fin.val u ≤ capIndex97 c.tier) :
    up (up u) ∈ five.box k twistCap97:=by
  rw [five.mem_box,deg_five]
  intro i
  fin_cases i
  · change weightedTotalDegree (1:Fin 4 → ℕ) (up u) ≤ capTotal97 c.tier
    rw [wt_up,show (1:Fin 4 → ℕ) ∘ Fin.castSucc = 1 from rfl,weightedTotalDegree_one]
    exact ht
  · exact (wt_up u Fin.val).le.trans hj
  · exact le_rfl
end Koala6979.Proof04
