import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(6090*1481627+(2097152-a.n0-a.n1-a.n3-a.e2)*1380+a.e2*300+1380*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((6090:ℤ)*1481627+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1380+(a.e2*300+(a.n3*0+0))))))+1380*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 2 80 a.counts = ((a.n0)*26851833909002510+((a.n1-a.e1)*73182297437533040+(a.e1*73182297437533040+((2097152-a.n0-a.n1-a.n3-a.e2)*175071889211793955+(a.e2*129673000823967685+(a.n3*219822103010135839+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1240000000 2 70 tau 1 =
      (W+1)*80678194240044516+(-916579674767618624080908900)+tau*(-9644969624141386800) := by
  change (W+1)*((1240000000+1)*65064636-2*704959068060-70*7779241200)-(1240000000+1)*739202337690932700+2*9939415838514559472400+70*162083952331892729700-tau*((1240000000+1)*7779241200-2*154575469885200-70*14004581401200) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 1239999920 2 70 tau 2 =
      (W+2)*80637928959786519+(-915910840897450471400038119)+tau*(-9636935218427473200) := by
  change (W+2)*((1239999920+1)*65032167-2*704444694144-70*7772761200)-(1239999920+1)*738662978152915167+2*9929899717517508529344+70*161912262200379751500-tau*((1239999920+1)*7772761200-2*154411733238000-70*13989029398800) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 80 70 = 4006187904929920 := by
  change exteriorDelta6412 false 2 80 70 = 4006187904929920
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6090*1481627+(2097152-a.n0-a.n1-a.n3-a.e2)*1380+a.e2*300+1380*a.n3)-1)) (sEq : src = (W+1)*80678194240044516+(-916579674767618624080908900)+a.tau*(-9644969624141386800)) (cEq : cof = ((W-a.wf)+2)*80637928959786519+(-915910840897450471400038119)+a.tau*(-9636935218427473200))
      (dEq : db = ((a.n0)*26851833909002510+((a.n1-a.e1)*73182297437533040+(a.e1*73182297437533040+((2097152-a.n0-a.n1-a.n3-a.e2)*175071889211793955+(a.e2*129673000823967685+(a.n3*219822103010135839+0))))))) (eEq : ex = 4006187904929920) :
      (-20667135447875244303154) + (-8034405713913600) * (a.tau) + (185307937093511170) * (a.n0) + (92647010036450110) * (a.n1) + (-89500427596683768) * (a.n3) + (3824771418379020) * (a.e2) + (80637928959786519) * ((a.wf-5242874)) + (4006187904929920) * (r) = src-cof-2*db+ex*r := by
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
    (-20667135447875244303154) + (-8034405713913600) * (a.tau) + (185307937093511170) * (a.n0) + (92647010036450110) * (a.n1) + (-89500427596683768) * (a.n3) + (3824771418379020) * (a.e2) + (80637928959786519) * ((a.wf-5242874)) + (4006187904929920) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 2) (cornerSpectral 2 2) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
