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
    momentFormula (sourceMoments12 tag) W 620000000 1 35 tau 1 =
      (W+1)*43721504891876726+(-499696547925703280368870100)+tau*(-6369925528215679125) := by
  change (W+1)*((620000000+1)*70520376-1*768654471525-35*10275547775)-(620000000+1)*805991723219211150+1*10844900053526690986425+35*213610747023690267275-tau*((620000000+1)*10275547775-1*203715306452775-35*20296778669025) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 619999960 1 35 tau 2 =
      (W+2)*43700640508400253+(-499343531387148025290139053)+tau*(-6365089262379910275) := by
  change (W+2)*((619999960+1)*70486727-1*768111489019-35*10267746525)-(619999960+1)*805422365439673927+1*10834769659717510975919+35*213400123366851188625-tau*((619999960+1)*10267746525-1*203514439859875-35*20276235374725) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 40 35 = 1530233316596736 := by
  change exteriorDelta6412 false 1 40 35 = 1530233316596736
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6000*1481707+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+a.e2*200+1470*a.n3)-1)) (sEq : src = (W+1)*43721504891876726+(-499696547925703280368870100)+a.tau*(-6369925528215679125)) (cEq : cof = ((W-a.wf)+2)*43700640508400253+(-499343531387148025290139053)+a.tau*(-6365089262379910275))
      (dEq : db = ((a.n0)*12469343188279375+((a.n1-a.e1)*37017786819679825+(a.e1*37017786819679825+((2097152-a.n0-a.n1-a.n3-a.e2)*92233188731085168+(a.e2*65071378649504238+(a.n3*116376932852484126+0))))))) (eEq : ex = 1530233316596736) :
      (-11132822608140234241010) + (-4836265835768850) * (a.tau) + (98186403664780966) * (a.n0) + (49089516401980066) * (a.n1) + (-48287488242797916) * (a.n3) + (1328086132920440) * (a.e2) + (43700640508400253) * ((a.wf-5242874)) + (1530233316596736) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 1 (cornerHeight 1 2) (cornerSpectral 1 2) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 620000000 1 35 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 619999960 1 35 a.tau 2 -
       2*debtFormula12 tag 1 40 a.counts + exteriorDelta6412 tag 1 40 35*r := by
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 1 2 = 40 by decide,show cornerSpectral 1 2 = 35 by decide,show (selectedPlan12 tag).seed=620000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner12_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-11132822608140234241010) + (-4836265835768850) * (a.tau) + (98186403664780966) * (a.n0) + (49089516401980066) * (a.n1) + (-48287488242797916) * (a.n3) + (1328086132920440) * (a.e2) + (43700640508400253) * ((a.wf-5242874)) + (1530233316596736) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 2) (cornerSpectral 1 2) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
