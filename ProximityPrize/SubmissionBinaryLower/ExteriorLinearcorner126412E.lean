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
    debtFormula12 tag 1 40 a.counts = ((a.n0)*20109347688279375+((a.n1-a.e1)*59703786819679825+(a.e1*59703786819679825+((2097152-a.n0-a.n1-a.n3-a.e2)*148876132592002768+(a.e2*99290327046160538+(a.n3*187701493792484126+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1000000000 1 35 tau 1 =
      (W+1)*70835281493979126+(-812556418622312645085446100)+tau*(-10274632860671857125) := by
  change (W+1)*((1000000000+1)*70836416-1*774932685165-35*10275547775)-(1000000000+1)*812574900462674150+1*10976107679553340123425+35*214472721624343917275-tau*((1000000000+1)*10275547775-1*204537350274775-35*20296778669025) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 999999960 1 35 tau 2 =
      (W+2)*70801550480875213+(-811983888678939713173318013)+tau*(-10266832120460188275) := by
  change (W+2)*((999999960+1)*70802687-1*774386691619-35*10267746525)-(999999960+1)*812002385382184887+1*10965884627829264619519+35*214261443551847338625-tau*((999999960+1)*10267746525-1*204335859581875-35*20276235374725) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 40 35 = 1946608355418112 := by
  change exteriorDelta6412 false 1 40 35 = 1946608355418112
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6000*1481948+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+1470*a.n3)-1)) (sEq : src = (W+1)*70835281493979126+(-812556418622312645085446100)+a.tau*(-10274632860671857125)) (cEq : cof = ((W-a.wf)+2)*70801550480875213+(-811983888678939713173318013)+a.tau*(-10266832120460188275))
      (dEq : db = ((a.n0)*20109347688279375+((a.n1-a.e1)*59703786819679825+(a.e1*59703786819679825+((2097152-a.n0-a.n1-a.n3-a.e2)*148876132592002768+(a.e2*99290327046160538+(a.n3*187701493792484126+0))))))) (eEq : ex = 1946608355418112) :
      (-17934034462851643085170) + (-7800740211668850) * (a.tau) + (158364391281942566) * (a.n0) + (79175513019141666) * (a.n1) + (-77650722400962716) * (a.n3) + (2432566180240) * (a.e2) + (70801550480875213) * ((a.wf-5242874)) + (1946608355418112) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 1 (cornerHeight 1 2) (cornerSpectral 1 2) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 1000000000 1 35 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 999999960 1 35 a.tau 2 -
       2*debtFormula12 tag 1 40 a.counts + exteriorDelta6412 tag 1 40 35*r := by
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 1 2 = 40 by decide,show cornerSpectral 1 2 = 35 by decide,show (selectedPlan12 tag).seed=1000000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner12_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-17934034462851643085170) + (-7800740211668850) * (a.tau) + (158364391281942566) * (a.n0) + (79175513019141666) * (a.n1) + (-77650722400962716) * (a.n3) + (2432566180240) * (a.e2) + (70801550480875213) * ((a.wf-5242874)) + (1946608355418112) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 2) (cornerSpectral 1 2) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
