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
    debtFormula12 tag 1 5 a.counts = ((a.n0)*12465644602027875+((a.n1-a.e1)*37014089619243700+(a.e1*37014089619243700+((2097152-a.n0-a.n1-a.n3-a.e2)*93059961692056638+(a.e2*67779942804607548+(a.n3*117232149569358951+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 620000000 1 0 tau 1 =
      (W+1)*43721864536048851+(-499704024301849109528224725)+tau*(-6370635915469095000) := by
  change (W+1)*((620000000+1)*70520376-1*768654471525-0*10275547775)-(620000000+1)*805991723219211150+1*10844900053526690986425+0*213610747023690267275-tau*((620000000+1)*10275547775-1*203715306452775-0*20296778669025) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 619999995 1 0 tau 2 =
      (W+2)*43701002346564073+(-499351028581248655470328373)+tau*(-6365799289989154025) := by
  change (W+2)*((619999995+1)*70486727-1*768111489019-0*10267746525)-(619999995+1)*805422365439673927+1*10834769659717510975919+0*213400123366851188625-tau*((619999995+1)*10267746525-1*203514439859875-0*20276235374725) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 5 0 = 2117884951742720 := by
  change exteriorDelta6412 false 1 5 0 = 2117884951742720
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6000*1481546+(2097152-a.n0-a.n1-a.n3-a.e2)*1510+a.e2*350+1510*a.n3)-1)) (sEq : src = (W+1)*43721864536048851+(-499704024301849109528224725)+a.tau*(-6370635915469095000)) (cEq : cof = ((W-a.wf)+2)*43701002346564073+(-499351028581248655470328373)+a.tau*(-6365799289989154025))
      (dEq : db = ((a.n0)*12465644602027875+((a.n1-a.e1)*37014089619243700+(a.e1*37014089619243700+((2097152-a.n0-a.n1-a.n3-a.e2)*93059961692056638+(a.e2*67779942804607548+(a.n3*117232149569358951+0))))))) (eEq : ex = 2117884951742720) :
      (-11170593445386600515455) + (-4836625479940975) * (a.tau) + (98184821936027966) * (a.n0) + (49087931901596316) * (a.n1) + (-48344375754604626) * (a.n3) + (2159758170213220) * (a.e2) + (43701002346564073) * ((a.wf-5242874)) + (2117884951742720) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 1 (cornerHeight 1 0) (cornerSpectral 1 0) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 620000000 1 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 619999995 1 0 a.tau 2 -
       2*debtFormula12 tag 1 5 a.counts + exteriorDelta6412 tag 1 5 0*r := by
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 1 0 = 5 by decide,show cornerSpectral 1 0 = 0 by decide,show (selectedPlan12 tag).seed=620000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner10_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-11170593445386600515455) + (-4836625479940975) * (a.tau) + (98184821936027966) * (a.n0) + (49087931901596316) * (a.n1) + (-48344375754604626) * (a.n3) + (2159758170213220) * (a.e2) + (43701002346564073) * ((a.wf-5242874)) + (2117884951742720) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 0) (cornerSpectral 1 0) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
