import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(5710*1481466+(2097152-a.n0-a.n1-a.n3-a.e2)*1440+a.e2*370+1440*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((5710:ℤ)*1481466+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1440+(a.e2*370+(a.n3*0+0))))))+1440*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 2 80 a.counts = ((a.n0)*23464163753832040+((a.n1-a.e1)*68782257752164460+(a.e1*68782257752164460+((2097152-a.n0-a.n1-a.n3-a.e2)*172673171200907525+(a.e2*126949700365649060+(a.n3*217192728919797879+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1280000000 2 70 tau 1 =
      (W+1)*80430993889133311+(-872024380654487760474698300)+tau*(-10808943803348817600) := by
  change (W+1)*((1280000000+1)*62838191-2*649731188440-70*8445590400)-(1280000000+1)*681291764683526150+2*8702896069961967764300+70*166757565393603904275-tau*((1280000000+1)*8445590400-2*159032581197400-70*15626456205400) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 1279999920 2 70 tau 2 =
      (W+2)*80390313194944464+(-871372591118649217475074614)+tau*(-10800183043880681400) := by
  change (W+2)*((1279999920+1)*62806412-2*649245585494-70*8438745400)-(1279999920+1)*680782573664610612+2*8694304379937753091644+70*166582592416726778625-tau*((1279999920+1)*8438745400-2*158865713780000-70*15609571869600) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 80 70 = 4370953368267520 := by
  change exteriorDelta6412 false 2 80 70 = 4370953368267520
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(5710*1481466+(2097152-a.n0-a.n1-a.n3-a.e2)*1440+a.e2*370+1440*a.n3)-1)) (sEq : src = (W+1)*80430993889133311+(-872024380654487760474698300)+a.tau*(-10808943803348817600)) (cEq : cof = ((W-a.wf)+2)*80390313194944464+(-871372591118649217475074614)+a.tau*(-10800183043880681400))
      (dEq : db = ((a.n0)*23464163753832040+((a.n1-a.e1)*68782257752164460+(a.e1*68782257752164460+((2097152-a.n0-a.n1-a.n3-a.e2)*172673171200907525+(a.e2*126949700365649060+(a.n3*217192728919797879+0))))))) (eEq : ex = 4370953368267520) :
      (-20604054657101282176654) + (-8760759468136200) * (a.tau) + (181257615630271610) * (a.n0) + (90621427633606770) * (a.n1) + (-89039115437780708) * (a.n3) + (4390256106384350) * (a.e2) + (80390313194944464) * ((a.wf-5242874)) + (4370953368267520) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 2 (cornerHeight 2 2) (cornerSpectral 2 2) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 1280000000 2 70 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 1279999920 2 70 a.tau 2 -
       2*debtFormula12 tag 2 80 a.counts + exteriorDelta6412 tag 2 80 70*r := by
  have tm : ((2:ℕ):ℤ) * ((selectedPlan12 tag).seed:ℤ) = 1280000000 := by
    change (2:ℤ)*640000000=1280000000
    decide +kernel
  have th : (1280000000:ℤ) - (80:ℕ) = 1279999920 := by decide +kernel
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 2 2 = 80 by decide,show cornerSpectral 2 2 = 70 by decide,tm,th,show (2:ℤ) * ((640000000:ℕ):ℤ) = 1280000000 by decide +kernel, show (2:ℤ)*640000000 = 1280000000 by decide +kernel,show ((2:ℕ):ℤ) = 2 by rfl,show ((70:ℕ):ℤ) = 70 by rfl]
theorem corner22_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-20604054657101282176654) + (-8760759468136200) * (a.tau) + (181257615630271610) * (a.n0) + (90621427633606770) * (a.n1) + (-89039115437780708) * (a.n3) + (4390256106384350) * (a.e2) + (80390313194944464) * ((a.wf-5242874)) + (4370953368267520) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 2) (cornerSpectral 2 2) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
