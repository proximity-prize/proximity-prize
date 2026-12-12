import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412Wide
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:ProfileWide) : planWidth12Wide tag a.counts = (2*(4147*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1010+a.e2*497+1010*a.n3)-1) := by
  simp only [planWidth12Wide,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((4147:ℤ)*1481386+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1010+(a.e2*497+(a.n3*0+0))))))+1010*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:ProfileWide) :
    debtFormula12Wide tag 1 5 a.counts = ((a.n0)*5880015714272492+((a.n1-a.e1)*18386502194455226+(a.e1*18386502194455226+((2097152-a.n0-a.n1-a.n3-a.e2)*46141277889884075+(a.e2*37502268881972012+(a.n3*58526769086022169+0)))))) := by
  simp only [debtFormula12Wide,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormulaWide (sourceMoments12Wide tag) W 628000000 1 0 tau 1 =
      (W+1)*22680412103226348+(-182021802535189766247221808)+tau*(-2588473913051646256) := by
  change (W+1)*((628000000+1)*36115746-1*276420889398-0*4121864656)-(628000000+1)*289847981506951188+1*2730141023561323729380+0*59868420695129940712-tau*((628000000+1)*4121864656-1*57095038218400-0*6004525807280) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormulaWide (cofactorMoments12Wide tag) W 627999995 1 0 tau 2 =
      (W+2)*22665311309015124+(-181841195652952698003905288)+tau*(-2585809501406575808) := by
  change (W+2)*((627999995+1)*36091700-1*276146618076-0*4117621872)-(627999995+1)*289560387508547876+1*2726544173818089903208+0*59787366613182665912-tau*((627999995+1)*4117621872-1*57017738936704-0*5996286320752) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412Wide tag 1 5 0 = 1331618549861600 := by
  change exteriorDelta6412Wide false 1 5 0 = 1331618549861600
  decide +kernel
private theorem assembled (a:ProfileWide) (r W src cof db ex:ℤ)
      (wEq : W = (2*(4147*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1010+a.e2*497+1010*a.n3)-1)) (sEq : src = (W+1)*22680412103226348+(-182021802535189766247221808)+a.tau*(-2588473913051646256)) (cEq : cof = ((W-a.wf)+2)*22665311309015124+(-181841195652952698003905288)+a.tau*(-2585809501406575808))
      (dEq : db = ((a.n0)*5880015714272492+((a.n1-a.e1)*18386502194455226+(a.e1*18386502194455226+((2097152-a.n0-a.n1-a.n3-a.e2)*46141277889884075+(a.e2*37502268881972012+(a.n3*58526769086022169+0))))))) (eEq : ex = 1331618549861600) :
      (-5797733201821358644692) + (-2664411645070448) * (a.tau) + (50018920044550686) * (a.n0) + (25005947084185218) * (a.n1) + (-24770982392276188) * (a.n3) + (1784603155108302) * (a.e2) + (22665311309015124) * ((a.wf-5242874)) + (1331618549861600) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:ProfileWide) (tag:Bool) (r:ℤ) :
    exteriorRaw6412Wide tag 1 (cornerHeightWide 1 0) (cornerSpectralWide 1 0) a r = momentFormulaWide (sourceMoments12Wide tag) (planWidth12Wide tag a.counts) 628000000 1 0 a.tau 1 -
     momentFormulaWide (cofactorMoments12Wide tag) (planWidth12Wide tag a.counts-a.wf) 627999995 1 0 a.tau 2 -
       2*debtFormula12Wide tag 1 5 a.counts + exteriorDelta6412Wide tag 1 5 0*r := by
  simp only [exteriorRaw6412Wide,rawMargin12Wide,show cornerHeightWide 1 0 = 5 by decide,show cornerSpectralWide 1 0 = 0 by decide,show (selectedPlan12Wide tag).seed=628000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner10_6412eqWide (tag:Bool) (a:ProfileWide) (r:ℤ) :
    (-5797733201821358644692) + (-2664411645070448) * (a.tau) + (50018920044550686) * (a.n0) + (25005947084185218) * (a.n1) + (-24770982392276188) * (a.n3) + (1784603155108302) * (a.e2) + (22665311309015124) * ((a.wf-5242874)) + (1331618549861600) * (r) = exteriorRaw6412Wide tag 1 (cornerHeightWide 1 0) (cornerSpectralWide 1 0) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12Wide tag a.counts) a.tau)
    (cofactor tag (planWidth12Wide tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
