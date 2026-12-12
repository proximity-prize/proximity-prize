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
    debtFormula12 tag 2 10 a.counts = ((a.n0)*25679348509251233+((a.n1-a.e1)*84619680020807335+(a.e1*84619680020807335+((2097152-a.n0-a.n1-a.n3-a.e2)*217182682757106648+(a.e2*166721918652637659+(a.n3*276156672083870826+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 2156000000 2 0 tau 1 =
      (W+1)*108828496878974785+(-1012966838040458631462525250)+tau*(-16137143766750073961) := by
  change (W+1)*((2156000000+1)*50477455-2*448075751335-0*7484871491)-(2156000000+1)*469840941270276790+2*5115904049534523875770+0*125396616295518685526-tau*((2156000000+1)*7484871491-2*119587665398765-0*13302490226565) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 2155999990 2 0 tau 2 =
      (W+2)*108767234391166874+(-1012111486377073182624513242)+tau*(-16123527833624508685) := by
  change (W+2)*((2155999990+1)*50449040-2*447697395883-0*7478556033)-(2155999990+1)*469444207277906762+2*5110144547965373162950+0*125255523048888107106-tau*((2155999990+1)*7478556033-2*119453108243509-0*13287526799041) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 10 0 = 6805932325674144 := by
  change exteriorDelta6412 false 2 10 0 = 6805932325674144
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(4735*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1202+a.e2*434+1202*a.n3)-1)) (sEq : src = (W+1)*108828496878974785+(-1012966838040458631462525250)+a.tau*(-16137143766750073961)) (cEq : cof = ((W-a.wf)+2)*108767234391166874+(-1012111486377073182624513242)+a.tau*(-16123527833624508685))
      (dEq : db = ((a.n0)*25679348509251233+((a.n1-a.e1)*84619680020807335+(a.e1*84619680020807335+((2097152-a.n0-a.n1-a.n3-a.e2)*217182682757106648+(a.e2*166721918652637659+(a.n3*276156672083870826+0))))))) (eEq : ex = 6805932325674144) :
      (-27736337736378763747690) + (-13615933125565276) * (a.tau) + (235731647805492786) * (a.n0) + (117850984782380582) * (a.n1) + (-117947978653528356) * (a.n3) + (6822346935986682) * (a.e2) + (108767234391166874) * ((a.wf-5242874)) + (6805932325674144) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 2 (cornerHeight 2 0) (cornerSpectral 2 0) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 2156000000 2 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 2155999990 2 0 a.tau 2 -
       2*debtFormula12 tag 2 10 a.counts + exteriorDelta6412 tag 2 10 0*r := by
  have tm : ((2:ℕ):ℤ) * ((selectedPlan12 tag).seed:ℤ) = 2156000000 := by
    change (2:ℤ)*1078000000=2156000000
    decide +kernel
  have th : (2156000000:ℤ) - (10:ℕ) = 2155999990 := by decide +kernel
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 2 0 = 10 by decide,show cornerSpectral 2 0 = 0 by decide,tm,th,show (2:ℤ) * ((1078000000:ℕ):ℤ) = 2156000000 by decide +kernel, show (2:ℤ)*1078000000 = 2156000000 by decide +kernel,show ((2:ℕ):ℤ) = 2 by rfl,show ((0:ℕ):ℤ) = 0 by rfl]
theorem corner20_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-27736337736378763747690) + (-13615933125565276) * (a.tau) + (235731647805492786) * (a.n0) + (117850984782380582) * (a.n1) + (-117947978653528356) * (a.n3) + (6822346935986682) * (a.e2) + (108767234391166874) * ((a.wf-5242874)) + (6805932325674144) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 0) (cornerSpectral 2 0) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
