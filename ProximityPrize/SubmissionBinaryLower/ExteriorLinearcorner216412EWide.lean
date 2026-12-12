import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412Wide
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:ProfileWide) : planWidth12Wide tag a.counts = (2*(4147*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1010+a.e2*497+1010*a.n3)-1) := by
  simp only [planWidth12Wide,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((4147:ℤ)*1481386+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1010+(a.e2*497+(a.n3*0+0))))))+1010*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:ProfileWide) :
    debtFormula12Wide tag 2 80 a.counts = ((a.n0)*11762595297217011+((a.n1-a.e1)*36775566843621242+(a.e1*36775566843621242+((2097152-a.n0-a.n1-a.n3-a.e2)*92287968656940368+(a.e2*75009992197468613+(a.n3*117057712706039359+0)))))) := by
  simp only [debtFormula12Wide,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormulaWide (sourceMoments12Wide tag) W 1256000000 2 0 tau 1 =
      (W+1)*45360824170336950+(-364043604780531550987492428)+tau*(-5176947821981427856) := by
  change (W+1)*((1256000000+1)*36115746-2*276420889398-0*4121864656)-(1256000000+1)*289847981506951188+2*2730141023561323729380+0*59868420695129940712-tau*((1256000000+1)*4121864656-2*57095038218400-0*6004525807280) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormulaWide (cofactorMoments12Wide tag) W 1255999920 2 0 tau 2 =
      (W+2)*45330620055519548+(-363682370747117882900911380)+tau*(-5171618710461998704) := by
  change (W+2)*((1255999920+1)*36091700-2*276146618076-0*4117621872)-(1255999920+1)*289560387508547876+2*2726544173818089903208+0*59787366613182665912-tau*((1255999920+1)*4117621872-2*57017738936704-0*5996286320752) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412Wide tag 2 80 0 = 2660209048592368 := by
  change exteriorDelta6412Wide false 2 80 0 = 2660209048592368
  decide +kernel
private theorem assembled (a:ProfileWide) (r W src cof db ex:ℤ)
      (wEq : W = (2*(4147*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1010+a.e2*497+1010*a.n3)-1)) (sEq : src = (W+1)*45360824170336950+(-364043604780531550987492428)+a.tau*(-5176947821981427856)) (cEq : cof = ((W-a.wf)+2)*45330620055519548+(-363682370747117882900911380)+a.tau*(-5171618710461998704))
      (dEq : db = ((a.n0)*11762595297217011+((a.n1-a.e1)*36775566843621242+(a.e1*36775566843621242+((2097152-a.n0-a.n1-a.n3-a.e2)*92287968656940368+(a.e2*75009992197468613+(a.n3*117057712706039359+0))))))) (eEq : ex = 2660209048592368) :
      (-11596708753961151820868) + (-5329111519429152) * (a.tau) + (100038434788294674) * (a.n0) + (50012491695486212) * (a.n1) + (-49539488098197982) * (a.n3) + (3566531116289058) * (a.e2) + (45330620055519548) * ((a.wf-5242874)) + (2660209048592368) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:ProfileWide) (tag:Bool) (r:ℤ) :
    exteriorRaw6412Wide tag 2 (cornerHeightWide 2 1) (cornerSpectralWide 2 1) a r = momentFormulaWide (sourceMoments12Wide tag) (planWidth12Wide tag a.counts) 1256000000 2 0 a.tau 1 -
     momentFormulaWide (cofactorMoments12Wide tag) (planWidth12Wide tag a.counts-a.wf) 1255999920 2 0 a.tau 2 -
       2*debtFormula12Wide tag 2 80 a.counts + exteriorDelta6412Wide tag 2 80 0*r := by
  have tm : ((2:ℕ):ℤ) * ((selectedPlan12Wide tag).seed:ℤ) = 1256000000 := by
    change (2:ℤ)*628000000=1256000000
    decide +kernel
  have th : (1256000000:ℤ) - (80:ℕ) = 1255999920 := by decide +kernel
  simp only [exteriorRaw6412Wide,rawMargin12Wide,show cornerHeightWide 2 1 = 80 by decide,show cornerSpectralWide 2 1 = 0 by decide,tm,th,show (2:ℤ) * ((628000000:ℕ):ℤ) = 1256000000 by decide +kernel, show (2:ℤ)*628000000 = 1256000000 by decide +kernel,show ((2:ℕ):ℤ) = 2 by rfl,show ((0:ℕ):ℤ) = 0 by rfl]
theorem corner21_6412eqWide (tag:Bool) (a:ProfileWide) (r:ℤ) :
    (-11596708753961151820868) + (-5329111519429152) * (a.tau) + (100038434788294674) * (a.n0) + (50012491695486212) * (a.n1) + (-49539488098197982) * (a.n3) + (3566531116289058) * (a.e2) + (45330620055519548) * ((a.wf-5242874)) + (2660209048592368) * (r) = exteriorRaw6412Wide tag 2 (cornerHeightWide 2 1) (cornerSpectralWide 2 1) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12Wide tag a.counts) a.tau)
    (cofactor tag (planWidth12Wide tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
