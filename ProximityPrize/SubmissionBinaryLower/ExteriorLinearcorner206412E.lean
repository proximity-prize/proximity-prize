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
    debtFormula12 tag 2 10 a.counts = ((a.n0)*26844705261595160+((a.n1-a.e1)*73175171405585390+(a.e1*73175171405585390+((2097152-a.n0-a.n1-a.n3-a.e2)*175057857327805175+(a.e2*129663148312579805+(a.n3*219810894769622299+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1240000000 2 0 tau 1 =
      (W+1)*80678738786928516+(-916591020644281856571987900)+tau*(-9645949944839470800) := by
  change (W+1)*((1240000000+1)*65064636-2*704959068060-0*7779241200)-(1240000000+1)*739202337690932700+2*9939415838514559472400+0*162083952331892729700-tau*((1240000000+1)*7779241200-2*154575469885200-0*14004581401200) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 1239999990 2 0 tau 2 =
      (W+2)*80638477605322209+(-915922226462212968686704809)+tau*(-9637914994578673200) := by
  change (W+2)*((1239999990+1)*65032167-2*704444694144-0*7772761200)-(1239999990+1)*738662978152915167+2*9929899717517508529344+0*161912262200379751500-tau*((1239999990+1)*7772761200-2*154411733238000-0*13989029398800) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 10 0 = 4012885534940320 := by
  change exteriorDelta6412 false 2 10 0 = 4012885534940320
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6090*1481627+(2097152-a.n0-a.n1-a.n3-a.e2)*1380+a.e2*300+1380*a.n3)-1)) (sEq : src = (W+1)*80678738786928516+(-916591020644281856571987900)+a.tau*(-9645949944839470800)) (cEq : cof = ((W-a.wf)+2)*80638477605322209+(-915922226462212968686704809)+a.tau*(-9637914994578673200))
      (dEq : db = ((a.n0)*26844705261595160+((a.n1-a.e1)*73175171405585390+(a.e1*73175171405585390+((2097152-a.n0-a.n1-a.n3-a.e2)*175057857327805175+(a.e2*129663148312579805+(a.n3*219810894769622299+0))))))) (eEq : ex = 4012885534940320) :
      (-20663405607660082451174) + (-8034950260797600) * (a.tau) + (185305442899012710) * (a.n0) + (92644510611032250) * (a.n1) + (-89506074883634248) * (a.n3) + (3825265760827620) * (a.e2) + (80638477605322209) * ((a.wf-5242874)) + (4012885534940320) * (r) = src-cof-2*db+ex*r := by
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
    (-20663405607660082451174) + (-8034950260797600) * (a.tau) + (185305442899012710) * (a.n0) + (92644510611032250) * (a.n1) + (-89506074883634248) * (a.n3) + (3825265760827620) * (a.e2) + (80638477605322209) * ((a.wf-5242874)) + (4012885534940320) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 0) (cornerSpectral 2 0) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
