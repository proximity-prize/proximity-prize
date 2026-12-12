import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000
theorem rect1_6412 (tag : Bool) (a : Profile) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorShapes6412.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
      ((a.wf-5242874:ℤ):ℚ) s2e r) :
    let p:=selectedPlan12 tag
    let W:=planWidth12 tag a.counts+1024*r
    1048575*((p.J:ℤ)+p.s-5)+a.tau*(p.s-1)≤W-a.wf := by
  have le : (0:ℤ) < (1034747130) + (-3949) * (a.tau) + (-2940) * (a.n0) + (-2940) * (a.n1) + (-2540) * (a.e2) + (-1) * ((a.wf-5242874)) + (1024) * (r) := by
    exact_mod_cast (ExteriorShapes6412.rect1 x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1 ((a.wf-5242874:ℤ):ℚ) s2e r rows)
  norm_num [selectedPlan12,plan6412,planWidth12,Profile.counts,Plan.base,classMiss,Fin.sum_univ_succ]
  linarith only [le]
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
