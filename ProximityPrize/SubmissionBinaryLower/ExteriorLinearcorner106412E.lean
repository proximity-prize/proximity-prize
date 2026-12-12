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
    debtFormula12 tag 1 5 a.counts = ((a.n0)*11728931853581675+((a.n1-a.e1)*34387980109630355+(a.e1*34387980109630355+((2097152-a.n0-a.n1-a.n3-a.e2)*86329927485298973+(a.e2*63470023513013558+(a.n3*108591166247307771+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 640000000 1 0 tau 1 =
      (W+1)*40215792571649751+(-436018027182678538715761850)+tau*(-5405018831864393000) := by
  change (W+1)*((640000000+1)*62838191-1*649731188440-0*8445590400)-(640000000+1)*681291764683526150+1*8702896069961967764300+0*166757565393603904275-tau*((640000000+1)*8445590400-1*159032581197400-0*15626456205400) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 639999995 1 0 tau 2 =
      (W+2)*40195454183188858+(-435692150117840559268465908)+tau*(-5400638156531238400) := by
  change (W+2)*((639999995+1)*62806412-1*649245585494-0*8438745400)-(639999995+1)*680782573664610612+1*8694304379937753091644+0*166582592416726778625-tau*((639999995+1)*8438745400-1*158865713780000-0*15609571869600) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 5 0 = 2189001870232160 := by
  change exteriorDelta6412 false 1 5 0 = 2189001870232160
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(5710*1481466+(2097152-a.n0-a.n1-a.n3-a.e2)*1440+a.e2*370+1440*a.n3)-1)) (sEq : src = (W+1)*40215792571649751+(-436018027182678538715761850)+a.tau*(-5405018831864393000)) (cEq : cof = ((W-a.wf)+2)*40195454183188858+(-435692150117840559268465908)+a.tau*(-5400638156531238400))
      (dEq : db = ((a.n0)*11728931853581675+((a.n1-a.e1)*34387980109630355+(a.e1*34387980109630355+((2097152-a.n0-a.n1-a.n3-a.e2)*86329927485298973+(a.e2*63470023513013558+(a.n3*108591166247307771+0))))))) (eEq : ex = 2189001870232160) :
      (-10299804465896934081060) + (-4380675333154600) * (a.tau) + (90627432496062756) * (a.n0) + (45309335983965396) * (a.n1) + (-44522477524017596) * (a.n3) + (2195656638259810) * (a.e2) + (40195454183188858) * ((a.wf-5242874)) + (2189001870232160) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 1 (cornerHeight 1 0) (cornerSpectral 1 0) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 640000000 1 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 639999995 1 0 a.tau 2 -
       2*debtFormula12 tag 1 5 a.counts + exteriorDelta6412 tag 1 5 0*r := by
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 1 0 = 5 by decide,show cornerSpectral 1 0 = 0 by decide,show (selectedPlan12 tag).seed=640000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner10_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-10299804465896934081060) + (-4380675333154600) * (a.tau) + (90627432496062756) * (a.n0) + (45309335983965396) * (a.n1) + (-44522477524017596) * (a.n3) + (2195656638259810) * (a.e2) + (40195454183188858) * ((a.wf-5242874)) + (2189001870232160) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 0) (cornerSpectral 1 0) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
