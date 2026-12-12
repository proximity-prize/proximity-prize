import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(4735*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1202+a.e2*434+1202*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((4735:ℤ)*1481386+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1202+(a.e2*434+(a.n3*0+0))))))+1202*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 1 40 a.counts = ((a.n0)*12841678613075357+((a.n1-a.e1)*42311843425693650+(a.e1*42311843425693650+((2097152-a.n0-a.n1-a.n3-a.e2)*108595732099385850+(a.e2*83364621533312847+(a.n3*138081666643286139+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1078000000 1 0 tau 1 =
      (W+1)*54414248464726120+(-506483419255149786366401020)+tau*(-8068571887117472726) := by
  change (W+1)*((1078000000+1)*50477455-1*448075751335-0*7484871491)-(1078000000+1)*469840941270276790+1*5115904049534523875770+0*125396616295518685526-tau*((1078000000+1)*7484871491-1*119587665398765-0*13302490226565) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 1077999960 1 0 tau 2 =
      (W+2)*54383615455091557+(-506055726992711440224473332)+tau*(-8061763658802071204) := by
  change (W+2)*((1077999960+1)*50449040-1*447697395883-0*7478556033)-(1077999960+1)*469444207277906762+1*5110144547965373162950+0*125255523048888107106-tau*((1077999960+1)*7478556033-1*119453108243509-0*13287526799041) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 40 0 = 3400217520202656 := by
  change exteriorDelta6412 false 1 40 0 = 3400217520202656
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(4735*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1202+a.e2*434+1202*a.n3)-1)) (sEq : src = (W+1)*54414248464726120+(-506483419255149786366401020)+a.tau*(-8068571887117472726)) (cEq : cof = ((W-a.wf)+2)*54383615455091557+(-506055726992711440224473332)+a.tau*(-8061763658802071204))
      (dEq : db = ((a.n0)*12841678613075357+((a.n1-a.e1)*42311843425693650+(a.e1*42311843425693650+((2097152-a.n0-a.n1-a.n3-a.e2)*108595732099385850+(a.e2*83364621533312847+(a.n3*138081666643286139+0))))))) (eEq : ex = 3400217520202656) :
      (-13869351781919577470663) + (-6808228315401522) * (a.tau) + (117866351811131534) * (a.n0) + (58926022185894948) * (a.n1) + (-58971869087800578) * (a.n3) + (3409918333457238) * (a.e2) + (54383615455091557) * ((a.wf-5242874)) + (3400217520202656) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 1 (cornerHeight 1 1) (cornerSpectral 1 1) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 1078000000 1 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 1077999960 1 0 a.tau 2 -
       2*debtFormula12 tag 1 40 a.counts + exteriorDelta6412 tag 1 40 0*r := by
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 1 1 = 40 by decide,show cornerSpectral 1 1 = 0 by decide,show (selectedPlan12 tag).seed=1078000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner11_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-13869351781919577470663) + (-6808228315401522) * (a.tau) + (117866351811131534) * (a.n0) + (58926022185894948) * (a.n1) + (-58971869087800578) * (a.n3) + (3409918333457238) * (a.e2) + (54383615455091557) * ((a.wf-5242874)) + (3400217520202656) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 1) (cornerSpectral 1 1) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
