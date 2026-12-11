import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(6000*1481948+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+1470*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((6000:ℤ)*1481948+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1470+(a.e2*0+(a.n3*0+0))))))+1470*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 1 5 a.counts = ((a.n0)*20105649102027875+((a.n1-a.e1)*59700089619243700+(a.e1*59700089619243700+((2097152-a.n0-a.n1-a.n3-a.e2)*148868392388225378+(a.e2*99286631231263323+(a.n3*187695464523647731+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1000000000 1 0 tau 1 =
      (W+1)*70835641138151251+(-812563925167569497122550725)+tau*(-10275343247925273000) := by
  change (W+1)*((1000000000+1)*70836416-1*774932685165-0*10275547775)-(1000000000+1)*812574900462674150+1*10976107679553340123425+0*214472721624343917275-tau*((1000000000+1)*10275547775-1*204537350274775-0*20296778669025) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 999999995 1 0 tau 2 =
      (W+2)*70801912330097633+(-811991416249547516206640933)+tau*(-10267542148069432025) := by
  change (W+2)*((999999995+1)*70802687-1*774386691619-0*10267746525)-(999999995+1)*812002385382184887+1*10965884627829264619519+0*214261443551847338625-tau*((999999995+1)*10267746525-1*204335859581875-0*20276235374725) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 5 0 = 1948855785516032 := by
  change exteriorDelta6412 false 1 5 0 = 1948855785516032
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6000*1481948+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+1470*a.n3)-1)) (sEq : src = (W+1)*70835641138151251+(-812563925167569497122550725)+a.tau*(-10275343247925273000)) (cEq : cof = ((W-a.wf)+2)*70801912330097633+(-811991416249547516206640933)+a.tau*(-10267542148069432025))
      (dEq : db = ((a.n0)*20105649102027875+((a.n1-a.e1)*59700089619243700+(a.e1*59700089619243700+((2097152-a.n0-a.n1-a.n3-a.e2)*148868392388225378+(a.e2*99286631231263323+(a.n3*187695464523647731+0))))))) (eEq : ex = 1948855785516032) :
      (-17931455970583527917255) + (-7801099855840975) * (a.tau) + (158362790894758086) * (a.n0) + (79173909860326436) * (a.n1) + (-77654144270844706) * (a.n3) + (826636287190) * (a.e2) + (70801912330097633) * ((a.wf-5242874)) + (1948855785516032) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 1 (cornerHeight 1 0) (cornerSpectral 1 0) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 1000000000 1 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 999999995 1 0 a.tau 2 -
       2*debtFormula12 tag 1 5 a.counts + exteriorDelta6412 tag 1 5 0*r := by
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 1 0 = 5 by decide,show cornerSpectral 1 0 = 0 by decide,show (selectedPlan12 tag).seed=1000000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner10_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-17931455970583527917255) + (-7801099855840975) * (a.tau) + (158362790894758086) * (a.n0) + (79173909860326436) * (a.n1) + (-77654144270844706) * (a.n3) + (826636287190) * (a.e2) + (70801912330097633) * ((a.wf-5242874)) + (1948855785516032) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 0) (cornerSpectral 1 0) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
