import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(4735*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1202+a.e2*434+1202*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((4735:ℤ)*1481386+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1202+(a.e2*434+(a.n3*0+0))))))+1202*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 2 80 a.counts = ((a.n0)*25683357214240263+((a.n1-a.e1)*84623686812138885+(a.e1*84623686812138885+((2097152-a.n0-a.n1-a.n3-a.e2)*217191464098037598+(a.e2*166729242989296459+(a.n3*276163333158484376+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 2156000000 2 0 tau 1 =
      (W+1)*108828496878974785+(-1012966838040458631462525250)+tau*(-16137143766750073961) := by
  change (W+1)*((2156000000+1)*50477455-2*448075751335-0*7484871491)-(2156000000+1)*469840941270276790+2*5115904049534523875770+0*125396616295518685526-tau*((2156000000+1)*7484871491-2*119587665398765-0*13302490226565) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 2155999920 2 0 tau 2 =
      (W+2)*108767230859734074+(-1012111453515978673171039902)+tau*(-16123527310125586375) := by
  change (W+2)*((2155999920+1)*50449040-2*447697395883-0*7478556033)-(2155999920+1)*469444207277906762+2*5110144547965373162950+0*125255523048888107106-tau*((2155999920+1)*7478556033-2*119453108243509-0*13287526799041) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 80 0 = 6800435037247584 := by
  change exteriorDelta6412 false 2 80 0 = 6800435037247584
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(4735*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1202+a.e2*434+1202*a.n3)-1)) (sEq : src = (W+1)*108828496878974785+(-1012966838040458631462525250)+a.tau*(-16137143766750073961)) (cEq : cof = ((W-a.wf)+2)*108767230859734074+(-1012111453515978673171039902)+a.tau*(-16123527310125586375))
      (dEq : db = ((a.n0)*25683357214240263+((a.n1-a.e1)*84623686812138885+(a.e1*84623686812138885+((2097152-a.n0-a.n1-a.n3-a.e2)*217191464098037598+(a.e2*166729242989296459+(a.n3*276163333158484376+0))))))) (eEq : ex = 6800435037247584) :
      (-27738703550975598205830) + (-13616456624487586) * (a.tau) + (235732703512925426) * (a.n0) + (117852044317128182) * (a.n1) + (-117943738120893556) * (a.n3) + (6819836663750182) * (a.e2) + (108767230859734074) * ((a.wf-5242874)) + (6800435037247584) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 2 (cornerHeight 2 1) (cornerSpectral 2 1) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 2156000000 2 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 2155999920 2 0 a.tau 2 -
       2*debtFormula12 tag 2 80 a.counts + exteriorDelta6412 tag 2 80 0*r := by
  have tm : ((2:ℕ):ℤ) * ((selectedPlan12 tag).seed:ℤ) = 2156000000 := by
    change (2:ℤ)*1078000000=2156000000
    decide +kernel
  have th : (2156000000:ℤ) - (80:ℕ) = 2155999920 := by decide +kernel
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 2 1 = 80 by decide,show cornerSpectral 2 1 = 0 by decide,tm,th,show (2:ℤ) * ((1078000000:ℕ):ℤ) = 2156000000 by decide +kernel, show (2:ℤ)*1078000000 = 2156000000 by decide +kernel,show ((2:ℕ):ℤ) = 2 by rfl,show ((0:ℕ):ℤ) = 0 by rfl]
theorem corner21_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-27738703550975598205830) + (-13616456624487586) * (a.tau) + (235732703512925426) * (a.n0) + (117852044317128182) * (a.n1) + (-117943738120893556) * (a.n3) + (6819836663750182) * (a.e2) + (108767230859734074) * ((a.wf-5242874)) + (6800435037247584) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 1) (cornerSpectral 2 1) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
