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
    momentFormula (sourceMoments12 tag) W 620000000 1 35 tau 1 =
      (W+1)*40339097152554576+(-458289837753410480885920800)+tau*(-4822484815960314000) := by
  change (W+1)*((620000000+1)*65064636-1*704959068060-35*7779241200)-(620000000+1)*739202337690932700+1*9939415838514559472400+35*162083952331892729700-tau*((620000000+1)*7779241200-1*154575469885200-35*14004581401200) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 619999960 1 35 tau 2 =
      (W+2)*40318964512409343+(-457955420818056724776476643)+tau*(-4818467613100117200) := by
  change (W+2)*((619999960+1)*65032167-1*704444694144-35*7772761200)-(619999960+1)*738662978152915167+1*9929899717517508529344+35*161912262200379751500-tau*((619999960+1)*7772761200-1*154411733238000-35*13989029398800) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 40 35 = 2003093954084160 := by
  change exteriorDelta6412 false 1 40 35 = 2003093954084160
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6090*1481627+(2097152-a.n0-a.n1-a.n3-a.e2)*1380+a.e2*300+1380*a.n3)-1)) (sEq : src = (W+1)*40339097152554576+(-458289837753410480885920800)+a.tau*(-4822484815960314000)) (cEq : cof = ((W-a.wf)+2)*40318964512409343+(-457955420818056724776476643)+a.tau*(-4818467613100117200))
      (dEq : db = ((a.n0)*13425916965325450+((a.n1-a.e1)*36591148748272570+(a.e1*36591148748272570+((2097152-a.n0-a.n1-a.n3-a.e2)*87535944676484893+(a.e2*64836500464267423+(a.n3*109911051593701901+0))))))) (eEq : ex = 2003093954084160) :
      (-10333567732268012594650) + (-4017202860196800) * (a.tau) + (92653968621475806) * (a.n0) + (46323505055581566) * (a.n1) + (-44750213834434016) * (a.n3) + (1912385710731660) * (a.e2) + (40318964512409343) * ((a.wf-5242874)) + (2003093954084160) * (r) = src-cof-2*db+ex*r := by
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
    (-10333567732268012594650) + (-4017202860196800) * (a.tau) + (92653968621475806) * (a.n0) + (46323505055581566) * (a.n1) + (-44750213834434016) * (a.n3) + (1912385710731660) * (a.e2) + (40318964512409343) * ((a.wf-5242874)) + (2003093954084160) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 2) (cornerSpectral 1 2) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
