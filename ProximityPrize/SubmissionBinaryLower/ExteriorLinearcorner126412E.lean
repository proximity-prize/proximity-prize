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
    debtFormula12 tag 1 40 a.counts = ((a.n0)*11732081886079000+((a.n1-a.e1)*34391128902947780+(a.e1*34391128902947780+((2097152-a.n0-a.n1-a.n3-a.e2)*86336585667899063+(a.e2*63474850232410498+(a.n3*108596364544736291+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 640000000 1 35 tau 1 =
      (W+1)*40215496975985751+(-436012190667889762579112225)+tau*(-5404471905897204000) := by
  change (W+1)*((640000000+1)*62838191-1*649731188440-35*8445590400)-(640000000+1)*681291764683526150+1*8702896069961967764300+35*166757565393603904275-tau*((640000000+1)*8445590400-1*159032581197400-35*15626456205400) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 639999960 1 35 tau 2 =
      (W+2)*40195156628875438+(-435686295899715895569842613)+tau*(-5400091526159713400) := by
  change (W+2)*((639999960+1)*62806412-1*649245585494-35*8438745400)-(639999960+1)*680782573664610612+1*8694304379937753091644+35*166582592416726778625-tau*((639999960+1)*8438745400-1*158865713780000-35*15609571869600) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 40 35 = 2185476685844960 := by
  change exteriorDelta6412 false 1 40 35 = 2185476685844960
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(5710*1481466+(2097152-a.n0-a.n1-a.n3-a.e2)*1440+a.e2*370+1440*a.n3)-1)) (sEq : src = (W+1)*40215496975985751+(-436012190667889762579112225)+a.tau*(-5404471905897204000)) (cEq : cof = ((W-a.wf)+2)*40195156628875438+(-435686295899715895569842613)+a.tau*(-5400091526159713400))
      (dEq : db = ((a.n0)*11732081886079000+((a.n1-a.e1)*34391128902947780+(a.e1*34391128902947780+((2097152-a.n0-a.n1-a.n3-a.e2)*86336585667899063+(a.e2*63474850232410498+(a.n3*108596364544736291+0))))))) (eEq : ex = 2185476685844960) :
      (-10302027336595866096150) + (-4380379737490600) * (a.tau) + (90628807885938686) * (a.n0) + (45310713852201126) * (a.n1) + (-44519557753674456) * (a.n3) + (2195128054907310) * (a.e2) + (40195156628875438) * ((a.wf-5242874)) + (2185476685844960) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 1 (cornerHeight 1 2) (cornerSpectral 1 2) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 640000000 1 35 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 639999960 1 35 a.tau 2 -
       2*debtFormula12 tag 1 40 a.counts + exteriorDelta6412 tag 1 40 35*r := by
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 1 2 = 40 by decide,show cornerSpectral 1 2 = 35 by decide,show (selectedPlan12 tag).seed=640000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner12_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-10302027336595866096150) + (-4380379737490600) * (a.tau) + (90628807885938686) * (a.n0) + (45310713852201126) * (a.n1) + (-44519557753674456) * (a.n3) + (2195128054907310) * (a.e2) + (40195156628875438) * ((a.wf-5242874)) + (2185476685844960) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 2) (cornerSpectral 1 2) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
