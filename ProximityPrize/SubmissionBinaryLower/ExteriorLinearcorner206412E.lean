import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(6140*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1260+a.e2*550+1260*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((6140:ℤ)*1481386+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1260+(a.e2*550+(a.n3*0+0))))))+1260*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 2 10 a.counts = ((a.n0)*24567335524936160+((a.n1-a.e1)*60788600406255140+(a.e1*60788600406255140+((2097152-a.n0-a.n1-a.n3-a.e2)*138271912775448395+(a.e2*112425909848009480+(a.n3*172661329267210589+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1060000000 2 0 tau 1 =
      (W+1)*61406952189945951+(-685731702403199879849279050)+tau*(-5791512789288745600) := by
  change (W+1)*((1060000000+1)*57932251-2*616963993150-0*5463894400)-(1060000000+1)*646932926440139650+2*8600135140537795430300+0*112868691715661306400-tau*((1060000000+1)*5463894400-2*107640087574400-0*8743598934400) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 1059999990 2 0 tau 2 =
      (W+2)*61374199618541544+(-685205067228908339297766944)+tau*(-5786085785555414400) := by
  change (W+2)*((1059999990+1)*57901352-2*616490173144-0*5458774400)-(1059999990+1)*646436090705729552+2*8591550620084735333544+0*112737169214739868000-tau*((1059999990+1)*5458774400-2*107514657808000-0*8732676265600) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 10 0 = 5419599253007280 := by
  change exteriorDelta6412 false 2 10 0 = 5419599253007280
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6140*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1260+a.e2*550+1260*a.n3)-1)) (sEq : src = (W+1)*61406952189945951+(-685731702403199879849279050)+a.tau*(-5791512789288745600)) (cEq : cof = ((W-a.wf)+2)*61374199618541544+(-685205067228908339297766944)+a.tau*(-5786085785555414400))
      (dEq : db = ((a.n0)*24567335524936160+((a.n1-a.e1)*60788600406255140+(a.e1*60788600406255140+((2097152-a.n0-a.n1-a.n3-a.e2)*138271912775448395+(a.e2*112425909848009480+(a.n3*172661329267210589+0))))))) (eEq : ex = 5419599253007280) :
      (-15905147961574524608434) + (-5427003733331200) * (a.tau) + (144872674561918830) * (a.n0) + (72430144799280870) * (a.n1) + (-68778832983524388) * (a.n3) + (5183354460619890) * (a.e2) + (61374199618541544) * ((a.wf-5242874)) + (5419599253007280) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 2 (cornerHeight 2 0) (cornerSpectral 2 0) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 1060000000 2 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 1059999990 2 0 a.tau 2 -
       2*debtFormula12 tag 2 10 a.counts + exteriorDelta6412 tag 2 10 0*r := by
  have tm : ((2:ℕ):ℤ) * ((selectedPlan12 tag).seed:ℤ) = 1060000000 := by
    change (2:ℤ)*530000000=1060000000
    decide +kernel
  have th : (1060000000:ℤ) - (10:ℕ) = 1059999990 := by decide +kernel
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 2 0 = 10 by decide,show cornerSpectral 2 0 = 0 by decide,tm,th,show (2:ℤ) * ((530000000:ℕ):ℤ) = 1060000000 by decide +kernel, show (2:ℤ)*530000000 = 1060000000 by decide +kernel,show ((2:ℕ):ℤ) = 2 by rfl,show ((0:ℕ):ℤ) = 0 by rfl]
theorem corner20_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-15905147961574524608434) + (-5427003733331200) * (a.tau) + (144872674561918830) * (a.n0) + (72430144799280870) * (a.n1) + (-68778832983524388) * (a.n3) + (5183354460619890) * (a.e2) + (61374199618541544) * ((a.wf-5242874)) + (5419599253007280) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 0) (cornerSpectral 2 0) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
