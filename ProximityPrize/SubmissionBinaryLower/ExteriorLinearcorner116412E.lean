import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(6000*1481627+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+a.e2*250+1470*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((6000:ℤ)*1481627+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1470+(a.e2*250+(a.n3*0+0))))))+1470*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 1 40 a.counts = ((a.n0)*14077765188279375+((a.n1-a.e1)*41793786819679825+(a.e1*41793786819679825+((2097152-a.n0-a.n1-a.n3-a.e2)*104184718824158668+(a.e2*74479708508896413+(a.n3*131392629892484126+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 700000000 1 0 tau 1 =
      (W+1)*49501758195325726+(-567061245568544279996581600)+tau*(-7192679223691706250) := by
  change (W+1)*((700000000+1)*70717901-1*772575392175-0*10275547775)-(700000000+1)*810103102199722400+1*10926781364502203140800+0*214149481149098798525-tau*((700000000+1)*10275547775-1*204229083841525-0*20296778669025) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 699999960 1 0 tau 2 =
      (W+2)*49478166612787603+(-566661292160607176700530528)+tau*(-7187218139230699400) := by
  change (W+2)*((699999960+1)*70684202-1*772030528519-0*10267746525)-(699999960+1)*809531771893521402+1*10916593118700852134794+0*213938448482473782375-tau*((699999960+1)*10267746525-1*204027827186125-0*20276235374725) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 40 0 = 2094715262310400 := by
  change exteriorDelta6412 false 1 40 0 = 2094715262310400
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6000*1481627+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+a.e2*250+1470*a.n3)-1)) (sEq : src = (W+1)*49501758195325726+(-567061245568544279996581600)+a.tau*(-7192679223691706250)) (cEq : cof = ((W-a.wf)+2)*49478166612787603+(-566661292160607176700530528)+a.tau*(-7187218139230699400))
      (dEq : db = ((a.n0)*14077765188279375+((a.n1-a.e1)*41793786819679825+(a.e1*41793786819679825+((2097152-a.n0-a.n1-a.n3-a.e2)*104184718824158668+(a.e2*74479708508896413+(a.n3*131392629892484126+0))))))) (eEq : ex = 2094715262310400) :
      (-12624043643133128376485) + (-5461084461006850) * (a.tau) + (110854654609676966) * (a.n0) + (55422611346876066) * (a.n1) + (-54415822136650916) * (a.n3) + (1846559237504390) * (a.e2) + (49478166612787603) * ((a.wf-5242874)) + (2094715262310400) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 1 (cornerHeight 1 1) (cornerSpectral 1 1) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 700000000 1 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 699999960 1 0 a.tau 2 -
       2*debtFormula12 tag 1 40 a.counts + exteriorDelta6412 tag 1 40 0*r := by
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 1 1 = 40 by decide,show cornerSpectral 1 1 = 0 by decide,show (selectedPlan12 tag).seed=700000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner11_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-12624043643133128376485) + (-5461084461006850) * (a.tau) + (110854654609676966) * (a.n0) + (55422611346876066) * (a.n1) + (-54415822136650916) * (a.n3) + (1846559237504390) * (a.e2) + (49478166612787603) * ((a.wf-5242874)) + (2094715262310400) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 1) (cornerSpectral 1 1) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
