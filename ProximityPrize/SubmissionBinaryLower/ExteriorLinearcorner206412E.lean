import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(6000*1481546+(2097152-a.n0-a.n1-a.n3-a.e2)*1510+a.e2*350+1510*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((6000:ℤ)*1481546+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1510+(a.e2*350+(a.n3*0+0))))))+1510*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 2 10 a.counts = ((a.n0)*24931289183950475+((a.n1-a.e1)*74028179178787400+(a.e1*74028179178787400+((2097152-a.n0-a.n1-a.n3-a.e2)*186119923234016460+(a.e2*135559885499892545+(a.n3*234464298949632569+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1240000000 2 0 tau 1 =
      (W+1)*87443729001577326+(-999408047797706495837238300)+tau*(-12741271820662642225) := by
  change (W+1)*((1240000000+1)*70520376-2*768654471525-0*10275547775)-(1240000000+1)*805991723219211150+2*10844900053526690986425+0*213610747023690267275-tau*((1240000000+1)*10275547775-2*203715306452775-0*20296778669025) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 1239999990 2 0 tau 2 =
      (W+2)*87402004622641419+(-998702056357074945500982819)+tau*(-12731598569710561525) := by
  change (W+2)*((1239999990+1)*70486727-2*768111489019-0*10267746525)-(1239999990+1)*805422365439673927+2*10834769659717510975919+0*213400123366851188625-tau*((1239999990+1)*10267746525-2*203514439859875-0*20276235374725) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 10 0 = 4235769900067840 := by
  change exteriorDelta6412 false 2 10 0 = 4235769900067840
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6000*1481546+(2097152-a.n0-a.n1-a.n3-a.e2)*1510+a.e2*350+1510*a.n3)-1)) (sEq : src = (W+1)*87443729001577326+(-999408047797706495837238300)+a.tau*(-12741271820662642225)) (cEq : cof = ((W-a.wf)+2)*87402004622641419+(-998702056357074945500982819)+a.tau*(-12731598569710561525))
      (dEq : db = ((a.n0)*24931289183950475+((a.n1-a.e1)*74028179178787400+(a.e1*74028179178787400+((2097152-a.n0-a.n1-a.n3-a.e2)*186119923234016460+(a.e2*135559885499892545+(a.n3*234464298949632569+0))))))) (eEq : ex = 4235769900067840) :
      (-22341186872759744149254) + (-9673250952080700) * (a.tau) + (196369643713692830) * (a.n0) + (98175863724018980) * (a.n1) + (-96688751431232218) * (a.n3) + (4319516336943590) * (a.e2) + (87402004622641419) * ((a.wf-5242874)) + (4235769900067840) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 2 (cornerHeight 2 0) (cornerSpectral 2 0) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 1240000000 2 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 1239999990 2 0 a.tau 2 -
       2*debtFormula12 tag 2 10 a.counts + exteriorDelta6412 tag 2 10 0*r := by
  have tm : ((2:ℕ):ℤ) * ((selectedPlan12 tag).seed:ℤ) = 1240000000 := by
    change (2:ℤ)*620000000=1240000000
    decide +kernel
  have th : (1240000000:ℤ) - (10:ℕ) = 1239999990 := by decide +kernel
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 2 0 = 10 by decide,show cornerSpectral 2 0 = 0 by decide,tm,th,show (2:ℤ) * ((620000000:ℕ):ℤ) = 1240000000 by decide +kernel, show (2:ℤ)*620000000 = 1240000000 by decide +kernel,show ((2:ℕ):ℤ) = 2 by rfl,show ((0:ℕ):ℤ) = 0 by rfl]
theorem corner20_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-22341186872759744149254) + (-9673250952080700) * (a.tau) + (196369643713692830) * (a.n0) + (98175863724018980) * (a.n1) + (-96688751431232218) * (a.n3) + (4319516336943590) * (a.e2) + (87402004622641419) * ((a.wf-5242874)) + (4235769900067840) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 0) (cornerSpectral 2 0) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
