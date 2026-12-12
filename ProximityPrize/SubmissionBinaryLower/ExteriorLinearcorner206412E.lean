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
    debtFormula12 tag 2 10 a.counts = ((a.n0)*23457863688837390+((a.n1-a.e1)*68775960165529610+(a.e1*68775960165529610+((2097152-a.n0-a.n1-a.n3-a.e2)*172659854835707345+(a.e2*126940046926855180+(a.n3*217182332324940839+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1280000000 2 0 tau 1 =
      (W+1)*80431585080461311+(-872036053684065312747997550)+tau*(-10810037655283195600) := by
  change (W+1)*((1280000000+1)*62838191-2*649731188440-0*8445590400)-(1280000000+1)*681291764683526150+2*8702896069961967764300+0*166757565393603904275-tau*((1280000000+1)*8445590400-2*159032581197400-0*15626456205400) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 1279999990 2 0 tau 2 =
      (W+2)*80390908303571304+(-871384299554898544872321204)+tau*(-10801276304623731400) := by
  change (W+2)*((1279999990+1)*62806412-2*649245585494-0*8438745400)-(1279999990+1)*680782573664610612+2*8694304379937753091644+0*166582592416726778625-tau*((1279999990+1)*8438745400-2*158865713780000-0*15609571869600) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 10 0 = 4378003737041920 := by
  change exteriorDelta6412 false 2 10 0 = 4378003737041920
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(5710*1481466+(2097152-a.n0-a.n1-a.n3-a.e2)*1440+a.e2*370+1440*a.n3)-1)) (sEq : src = (W+1)*80431585080461311+(-872036053684065312747997550)+a.tau*(-10810037655283195600)) (cEq : cof = ((W-a.wf)+2)*80390908303571304+(-871384299554898544872321204)+a.tau*(-10801276304623731400))
      (dEq : db = ((a.n0)*23457863688837390+((a.n1-a.e1)*68775960165529610+(a.e1*68775960165529610+((2097152-a.n0-a.n1-a.n3-a.e2)*172659854835707345+(a.e2*126940046926855180+(a.n3*217182332324940839+0))))))) (eEq : ex = 4378003737041920) :
      (-20599608915703418146474) + (-8761350659464200) * (a.tau) + (181254864850519750) * (a.n0) + (90618671897135310) * (a.n1) + (-89044954978466988) * (a.n3) + (4391313273089350) * (a.e2) + (80390908303571304) * ((a.wf-5242874)) + (4378003737041920) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 2 (cornerHeight 2 0) (cornerSpectral 2 0) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 1280000000 2 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 1279999990 2 0 a.tau 2 -
       2*debtFormula12 tag 2 10 a.counts + exteriorDelta6412 tag 2 10 0*r := by
  have tm : ((2:ℕ):ℤ) * ((selectedPlan12 tag).seed:ℤ) = 1280000000 := by
    change (2:ℤ)*640000000=1280000000
    decide +kernel
  have th : (1280000000:ℤ) - (10:ℕ) = 1279999990 := by decide +kernel
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 2 0 = 10 by decide,show cornerSpectral 2 0 = 0 by decide,tm,th,show (2:ℤ) * ((640000000:ℕ):ℤ) = 1280000000 by decide +kernel, show (2:ℤ)*640000000 = 1280000000 by decide +kernel,show ((2:ℕ):ℤ) = 2 by rfl,show ((0:ℕ):ℤ) = 0 by rfl]
theorem corner20_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-20599608915703418146474) + (-8761350659464200) * (a.tau) + (181254864850519750) * (a.n0) + (90618671897135310) * (a.n1) + (-89044954978466988) * (a.n3) + (4391313273089350) * (a.e2) + (80390908303571304) * ((a.wf-5242874)) + (4378003737041920) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 0) (cornerSpectral 2 0) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
