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
    debtFormula12 tag 1 40 a.counts = ((a.n0)*13425916965325450+((a.n1-a.e1)*36591148748272570+(a.e1*36591148748272570+((2097152-a.n0-a.n1-a.n3-a.e2)*87535944676484893+(a.e2*64836500464267423+(a.n3*109911051593701901+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 620000000 1 0 tau 1 =
      (W+1)*40339369425996576+(-458295510691742097131460300)+tau*(-4822974976309356000) := by
  change (W+1)*((620000000+1)*65064636-1*704959068060-0*7779241200)-(620000000+1)*739202337690932700+1*9939415838514559472400+0*162083952331892729700-tau*((620000000+1)*7779241200-1*154575469885200-0*14004581401200) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 619999960 1 0 tau 2 =
      (W+2)*40319236559051343+(-457961087747233738067779143)+tau*(-4818957229129075200) := by
  change (W+2)*((619999960+1)*65032167-1*704444694144-0*7772761200)-(619999960+1)*738662978152915167+1*9929899717517508529344+0*161912262200379751500-tau*((619999960+1)*7772761200-1*154411733238000-0*13989029398800) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 40 0 = 2003511266084160 := by
  change exteriorDelta6412 false 1 40 0 = 2003511266084160
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6090*1481627+(2097152-a.n0-a.n1-a.n3-a.e2)*1380+a.e2*300+1380*a.n3)-1)) (sEq : src = (W+1)*40339369425996576+(-458295510691742097131460300)+a.tau*(-4822974976309356000)) (cEq : cof = ((W-a.wf)+2)*40319236559051343+(-457961087747233738067779143)+a.tau*(-4818957229129075200))
      (dEq : db = ((a.n0)*13425916965325450+((a.n1-a.e1)*36591148748272570+(a.e1*36591148748272570+((2097152-a.n0-a.n1-a.n3-a.e2)*87535944676484893+(a.e2*64836500464267423+(a.n3*109911051593701901+0))))))) (eEq : ex = 2003511266084160) :
      (-10332744948849900365650) + (-4017747180280800) * (a.tau) + (92653342653475806) * (a.n0) + (46322879087581566) * (a.n1) + (-44750213834434016) * (a.n3) + (1911895822731660) * (a.e2) + (40319236559051343) * ((a.wf-5242874)) + (2003511266084160) * (r) = src-cof-2*db+ex*r := by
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
    (-10332744948849900365650) + (-4017747180280800) * (a.tau) + (92653342653475806) * (a.n0) + (46322879087581566) * (a.n1) + (-44750213834434016) * (a.n3) + (1911895822731660) * (a.e2) + (40319236559051343) * ((a.wf-5242874)) + (2003511266084160) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 1) (cornerSpectral 1 1) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
