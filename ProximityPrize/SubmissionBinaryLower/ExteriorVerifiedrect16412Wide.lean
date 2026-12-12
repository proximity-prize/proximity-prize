import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412Wide
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000
theorem rect1_6412Wide (tag : Bool) (a : ProfileWide) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorShapes6412Wide.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
      ((a.wf-5242874:ℤ):ℚ) s2e r) :
    let p:=selectedPlan12Wide tag
    let W:=planWidth12Wide tag a.counts+1456*r
    1048575*((p.J:ℤ)+p.s-5)+a.tau*(p.s-1)≤W-a.wf := by
  have le : (0:ℤ) < (471276424) + (-2912) * (a.tau) + (-2020) * (a.n0) + (-2020) * (a.n1) + (-1026) * (a.e2) + (-1) * ((a.wf-5242874)) + (1456) * (r) := by
    exact_mod_cast (ExteriorShapes6412Wide.rect1 x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1 ((a.wf-5242874:ℤ):ℚ) s2e r rows)
  norm_num [selectedPlan12Wide,plan6412Wide,planWidth12Wide,ProfileWide.counts,Plan.base,classMiss,Fin.sum_univ_succ]
  linarith only [le]
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
