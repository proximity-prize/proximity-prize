import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(6000*1481867+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+a.e2*200+1470*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((6000:ℤ)*1481867+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1470+(a.e2*200+(a.n3*0+0))))))+1470*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 2 10 a.counts = ((a.n0)*28148133183950475+((a.n1-a.e1)*83580179178787400+(a.e1*83580179178787400+((2097152-a.n0-a.n1-a.n3-a.e2)*208353969285588200+(a.e2*146924911566153520+(a.n3*262773201059599249+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1400000000 2 0 tau 1 =
      (W+1)*99003516319933551+(-1134122490326985457793440800)+tau*(-14385358437107864725) := by
  change (W+1)*((1400000000+1)*70717901-2*772575392175-0*10275547775)-(1400000000+1)*810103102199722400+2*10926781364502203140800+0*214149481149098798525-tau*((1400000000+1)*10275547775-2*204229083841525-0*20296778669025) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 1399999990 2 0 tau 2 =
      (W+2)*98956338102785144+(-1133322640178906614054037794)+tau*(-14374436986935909025) := by
  change (W+2)*((1399999990+1)*70684202-2*772030528519-0*10267746525)-(1399999990+1)*809531771893521402+2*10916593118700852134794+0*213938448482473782375-tau*((1399999990+1)*10267746525-2*204027827186125-0*20276235374725) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 10 0 = 2727896283250688 := by
  change exteriorDelta6412 false 2 10 0 = 2727896283250688
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6000*1481867+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+a.e2*200+1470*a.n3)-1)) (sEq : src = (W+1)*99003516319933551+(-1134122490326985457793440800)+a.tau*(-14385358437107864725)) (cEq : cof = ((W-a.wf)+2)*98956338102785144+(-1133322640178906614054037794)+a.tau*(-14374436986935909025))
      (dEq : db = ((a.n0)*28148133183950475+((a.n1-a.e1)*83580179178787400+(a.e1*83580179178787400+((2097152-a.n0-a.n1-a.n3-a.e2)*208353969285588200+(a.e2*146924911566153520+(a.n3*262773201059599249+0))))))) (eEq : ex = 2727896283250688) :
      (-25109120517903633928934) + (-10921450171955700) * (a.tau) + (221707713786958870) * (a.n0) + (110843621797285020) * (a.n1) + (-108838463548022098) * (a.n3) + (3025443881915580) * (a.e2) + (98956338102785144) * ((a.wf-5242874)) + (2727896283250688) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 2 (cornerHeight 2 0) (cornerSpectral 2 0) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 1400000000 2 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 1399999990 2 0 a.tau 2 -
       2*debtFormula12 tag 2 10 a.counts + exteriorDelta6412 tag 2 10 0*r := by
  have tm : ((2:ℕ):ℤ) * ((selectedPlan12 tag).seed:ℤ) = 1400000000 := by
    change (2:ℤ)*700000000=1400000000
    decide +kernel
  have th : (1400000000:ℤ) - (10:ℕ) = 1399999990 := by decide +kernel
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 2 0 = 10 by decide,show cornerSpectral 2 0 = 0 by decide,tm,th,show (2:ℤ) * ((700000000:ℕ):ℤ) = 1400000000 by decide +kernel, show (2:ℤ)*700000000 = 1400000000 by decide +kernel,show ((2:ℕ):ℤ) = 2 by rfl,show ((0:ℕ):ℤ) = 0 by rfl]
theorem corner20_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-25109120517903633928934) + (-10921450171955700) * (a.tau) + (221707713786958870) * (a.n0) + (110843621797285020) * (a.n1) + (-108838463548022098) * (a.n3) + (3025443881915580) * (a.e2) + (98956338102785144) * ((a.wf-5242874)) + (2727896283250688) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 0) (cornerSpectral 2 0) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
