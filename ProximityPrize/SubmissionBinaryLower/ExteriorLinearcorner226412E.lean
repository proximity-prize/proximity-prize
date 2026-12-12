import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(6000*1481627+(2097152-a.n0-a.n1-a.n3-a.e2)*1500+a.e2*300+1500*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((6000:ℤ)*1481627+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1500+(a.e2*300+(a.n3*0+0))))))+1500*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 2 80 a.counts = ((a.n0)*24938686356453475+((a.n1-a.e1)*74035573579659650+(a.e1*74035573579659650+((2097152-a.n0-a.n1-a.n3-a.e2)*185718287102627750+(a.e2*133745924574770800+(a.n3*234045470246642679+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1240000000 2 70 tau 1 =
      (W+1)*87443009713233076+(-999393095045414837518529050)+tau*(-12739851046155810475) := by
  change (W+1)*((1240000000+1)*70520376-2*768654471525-70*10275547775)-(1240000000+1)*805991723219211150+2*10844900053526690986425+70*213610747023690267275-tau*((1240000000+1)*10275547775-2*203715306452775-70*20296778669025) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 1239999920 2 70 tau 2 =
      (W+2)*87401280946313779+(-998687061968873685140604179)+tau*(-12730178514492074025) := by
  change (W+2)*((1239999920+1)*70486727-2*768111489019-70*10267746525)-(1239999920+1)*805422365439673927+2*10834769659717510975919+70*213400123366851188625-tau*((1239999920+1)*10267746525-2*203514439859875-70*20276235374725) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 80 70 = 3709479342667776 := by
  change exteriorDelta6412 false 2 80 70 = 3709479342667776
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6000*1481627+(2097152-a.n0-a.n1-a.n3-a.e2)*1500+a.e2*300+1500*a.n3)-1)) (sEq : src = (W+1)*87443009713233076+(-999393095045414837518529050)+a.tau*(-12739851046155810475)) (cEq : cof = ((W-a.wf)+2)*87401280946313779+(-998687061968873685140604179)+a.tau*(-12730178514492074025))
      (dEq : db = ((a.n0)*24938686356453475+((a.n1-a.e1)*74035573579659650+(a.e1*74035573579659650+((2097152-a.n0-a.n1-a.n3-a.e2)*185718287102627750+(a.e2*133745924574770800+(a.n3*234045470246642679+0))))))) (eEq : ex = 3709479342667776) :
      (-22305901030949697753804) + (-9672531663736450) * (a.tau) + (196372900734457550) * (a.n0) + (98179126288045200) * (a.n1) + (-96654366288029858) * (a.n3) + (3795684449401100) * (a.e2) + (87401280946313779) * ((a.wf-5242874)) + (3709479342667776) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 2 (cornerHeight 2 2) (cornerSpectral 2 2) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 1240000000 2 70 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 1239999920 2 70 a.tau 2 -
       2*debtFormula12 tag 2 80 a.counts + exteriorDelta6412 tag 2 80 70*r := by
  have tm : ((2:ℕ):ℤ) * ((selectedPlan12 tag).seed:ℤ) = 1240000000 := by
    change (2:ℤ)*620000000=1240000000
    decide +kernel
  have th : (1240000000:ℤ) - (80:ℕ) = 1239999920 := by decide +kernel
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 2 2 = 80 by decide,show cornerSpectral 2 2 = 70 by decide,tm,th,show (2:ℤ) * ((620000000:ℕ):ℤ) = 1240000000 by decide +kernel, show (2:ℤ)*620000000 = 1240000000 by decide +kernel,show ((2:ℕ):ℤ) = 2 by rfl,show ((70:ℕ):ℤ) = 70 by rfl]
theorem corner22_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-22305901030949697753804) + (-9672531663736450) * (a.tau) + (196372900734457550) * (a.n0) + (98179126288045200) * (a.n1) + (-96654366288029858) * (a.n3) + (3795684449401100) * (a.e2) + (87401280946313779) * ((a.wf-5242874)) + (3709479342667776) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 2) (cornerSpectral 2 2) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
