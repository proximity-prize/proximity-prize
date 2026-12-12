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
    debtFormula12Wide tag 1 40 a.counts = ((a.n0)*5881297653289942+((a.n1-a.e1)*18387783436449531+(a.e1*18387783436449531+((2097152-a.n0-a.n1-a.n3-a.e2)*46143984365206885+(a.e2*37504996128592747+(a.n3*58528856399617634+0)))))) := by
  simp only [debtFormula12Wide,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormulaWide (sourceMoments12Wide tag) W 628000000 1 35 tau 1 =
      (W+1)*22680267837963388+(-182019707140465436699296888)+tau*(-2588263754648391456) := by
  change (W+1)*((628000000+1)*36115746-1*276420889398-35*4121864656)-(628000000+1)*289847981506951188+1*2730141023561323729380+35*59868420695129940712-tau*((628000000+1)*4121864656-1*57095038218400-35*6004525807280) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormulaWide (cofactorMoments12Wide tag) W 627999960 1 35 tau 2 =
      (W+2)*22665165929040104+(-181839092960507673811422708)+tau*(-2585599487268583968) := by
  change (W+2)*((627999960+1)*36091700-1*276146618076-35*4117621872)-(627999960+1)*289560387508547876+1*2726544173818089903208+35*59787366613182665912-tau*((627999960+1)*4117621872-1*57017738936704-35*5996286320752) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412Wide tag 1 40 35 = 1329888313084240 := by
  change exteriorDelta6412Wide false 1 40 35 = 1329888313084240
  decide +kernel
private theorem assembled (a:ProfileWide) (r W src cof db ex:ℤ)
      (wEq : W = (2*(4147*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1010+a.e2*497+1010*a.n3)-1)) (sEq : src = (W+1)*22680267837963388+(-182019707140465436699296888)+a.tau*(-2588263754648391456)) (cEq : cof = ((W-a.wf)+2)*22665165929040104+(-181839092960507673811422708)+a.tau*(-2585599487268583968))
      (dEq : db = ((a.n0)*5881297653289942+((a.n1-a.e1)*18387783436449531+(a.e1*18387783436449531+((2097152-a.n0-a.n1-a.n3-a.e2)*46143984365206885+(a.e2*37504996128592747+(a.n3*58528856399617634+0))))))) (eEq : ex = 1329888313084240) :
      (-5798726677412914669612) + (-2664267379807488) * (a.tau) + (50019517398800206) * (a.n0) + (25006545832481028) * (a.n1) + (-24769744068821498) * (a.n3) + (1783417917938892) * (a.e2) + (22665165929040104) * ((a.wf-5242874)) + (1329888313084240) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:ProfileWide) (tag:Bool) (r:ℤ) :
    exteriorRaw6412Wide tag 1 (cornerHeightWide 1 2) (cornerSpectralWide 1 2) a r = momentFormulaWide (sourceMoments12Wide tag) (planWidth12Wide tag a.counts) 628000000 1 35 a.tau 1 -
     momentFormulaWide (cofactorMoments12Wide tag) (planWidth12Wide tag a.counts-a.wf) 627999960 1 35 a.tau 2 -
       2*debtFormula12Wide tag 1 40 a.counts + exteriorDelta6412Wide tag 1 40 35*r := by
  simp only [exteriorRaw6412Wide,rawMargin12Wide,show cornerHeightWide 1 2 = 40 by decide,show cornerSpectralWide 1 2 = 35 by decide,show (selectedPlan12Wide tag).seed=628000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner12_6412eqWide (tag:Bool) (a:ProfileWide) (r:ℤ) :
    (-5798726677412914669612) + (-2664267379807488) * (a.tau) + (50019517398800206) * (a.n0) + (25006545832481028) * (a.n1) + (-24769744068821498) * (a.n3) + (1783417917938892) * (a.e2) + (22665165929040104) * ((a.wf-5242874)) + (1329888313084240) * (r) = exteriorRaw6412Wide tag 1 (cornerHeightWide 1 2) (cornerSpectralWide 1 2) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12Wide tag a.counts) a.tau)
    (cofactor tag (planWidth12Wide tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
