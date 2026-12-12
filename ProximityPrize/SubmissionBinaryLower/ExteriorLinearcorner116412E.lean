import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(6000*1481707+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+a.e2*200+1470*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((6000:ℤ)*1481707+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1470+(a.e2*200+(a.n3*0+0))))))+1470*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 1 40 a.counts = ((a.n0)*12469343188279375+((a.n1-a.e1)*37017786819679825+(a.e1*37017786819679825+((2097152-a.n0-a.n1-a.n3-a.e2)*92233188731085168+(a.e2*65071378649504238+(a.n3*116376932852484126+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 620000000 1 0 tau 1 =
      (W+1)*43721864536048851+(-499704024301849109528224725)+tau*(-6370635915469095000) := by
  change (W+1)*((620000000+1)*70520376-1*768654471525-0*10275547775)-(620000000+1)*805991723219211150+1*10844900053526690986425+0*213610747023690267275-tau*((620000000+1)*10275547775-1*203715306452775-0*20296778669025) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 619999960 1 0 tau 2 =
      (W+2)*43700999879528628+(-499351000391465865081740928)+tau*(-6365798930618025650) := by
  change (W+2)*((619999960+1)*70486727-1*768111489019-0*10267746525)-(619999960+1)*805422365439673927+1*10834769659717510975919+0*213400123366851188625-tau*((619999960+1)*10267746525-1*203514439859875-0*20276235374725) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 40 0 = 1530512913396736 := by
  change exteriorDelta6412 false 1 40 0 = 1530512913396736
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6000*1481707+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+a.e2*200+1470*a.n3)-1)) (sEq : src = (W+1)*43721864536048851+(-499704024301849109528224725)+a.tau*(-6370635915469095000)) (cEq : cof = ((W-a.wf)+2)*43700999879528628+(-499351000391465865081740928)+a.tau*(-6365798930618025650))
      (dEq : db = ((a.n0)*12469343188279375+((a.n1-a.e1)*37017786819679825+(a.e1*37017786819679825+((2097152-a.n0-a.n1-a.n3-a.e2)*92233188731085168+(a.e2*65071378649504238+(a.n3*116376932852484126+0))))))) (eEq : ex = 1530512913396736) :
      (-11131771963031074172385) + (-4836984851069350) * (a.tau) + (98185600916155966) * (a.n0) + (49088713653355066) * (a.n1) + (-48287488242797916) * (a.n3) + (1327392601795440) * (a.e2) + (43700999879528628) * ((a.wf-5242874)) + (1530512913396736) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 1 (cornerHeight 1 1) (cornerSpectral 1 1) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 620000000 1 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 619999960 1 0 a.tau 2 -
       2*debtFormula12 tag 1 40 a.counts + exteriorDelta6412 tag 1 40 0*r := by
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 1 1 = 40 by decide,show cornerSpectral 1 1 = 0 by decide,show (selectedPlan12 tag).seed=620000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner11_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-11131771963031074172385) + (-4836984851069350) * (a.tau) + (98185600916155966) * (a.n0) + (49088713653355066) * (a.n1) + (-48287488242797916) * (a.n3) + (1327392601795440) * (a.e2) + (43700999879528628) * ((a.wf-5242874)) + (1530512913396736) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 1) (cornerSpectral 1 1) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
