import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(6000*1481707+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+a.e2*200+1470*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((6000:ℤ)*1481707+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1470+(a.e2*200+(a.n3*0+0))))))+1470*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 2 80 a.counts = ((a.n0)*28155530356453475+((a.n1-a.e1)*83587573579659650+(a.e1*83587573579659650+((2097152-a.n0-a.n1-a.n3-a.e2)*208369437499492980+(a.e2*146934204753661950+(a.n3*262785259597272039+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1400000000 2 70 tau 1 =
      (W+1)*99002797031589301+(-1134107499863305020877544050)+tau*(-14383937662601032975) := by
  change (W+1)*((1400000000+1)*70717901-2*772575392175-70*10275547775)-(1400000000+1)*810103102199722400+2*10926781364502203140800+70*214149481149098798525-tau*((1400000000+1)*10275547775-2*204229083841525-70*20296778669025) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 1399999920 2 70 tau 2 =
      (W+2)*98955614412634254+(-1133307607820288808342773404)+tau*(-14373016931717421525) := by
  change (W+2)*((1399999920+1)*70684202-2*772030528519-70*10267746525)-(1399999920+1)*809531771893521402+2*10916593118700852134794+70*213938448482473782375-tau*((1399999920+1)*10267746525-2*204027827186125-70*20276235374725) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 80 70 = 4188871328024576 := by
  change exteriorDelta6412 false 2 80 70 = 4188871328024576
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6000*1481707+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+a.e2*200+1470*a.n3)-1)) (sEq : src = (W+1)*99002797031589301+(-1134107499863305020877544050)+a.tau*(-14383937662601032975)) (cEq : cof = ((W-a.wf)+2)*98955614412634254+(-1133307607820288808342773404)+a.tau*(-14373016931717421525))
      (dEq : db = ((a.n0)*28155530356453475+((a.n1-a.e1)*83587573579659650+(a.e1*83587573579659650+((2097152-a.n0-a.n1-a.n3-a.e2)*208369437499492980+(a.e2*146934204753661950+(a.n3*262785259597272039+0))))))) (eEq : ex = 4188871328024576) :
      (-25204864089329751973464) + (-10920730883611450) * (a.tau) + (221710914558240830) * (a.n0) + (110846828111828480) * (a.n1) + (-108831644195558118) * (a.n3) + (3026613345842680) * (a.e2) + (98955614412634254) * ((a.wf-5242874)) + (4188871328024576) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 2 (cornerHeight 2 2) (cornerSpectral 2 2) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 1400000000 2 70 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 1399999920 2 70 a.tau 2 -
       2*debtFormula12 tag 2 80 a.counts + exteriorDelta6412 tag 2 80 70*r := by
  have tm : ((2:ℕ):ℤ) * ((selectedPlan12 tag).seed:ℤ) = 1400000000 := by
    change (2:ℤ)*700000000=1400000000
    decide +kernel
  have th : (1400000000:ℤ) - (80:ℕ) = 1399999920 := by decide +kernel
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 2 2 = 80 by decide,show cornerSpectral 2 2 = 70 by decide,tm,th,show (2:ℤ) * ((700000000:ℕ):ℤ) = 1400000000 by decide +kernel, show (2:ℤ)*700000000 = 1400000000 by decide +kernel,show ((2:ℕ):ℤ) = 2 by rfl,show ((70:ℕ):ℤ) = 70 by rfl]
theorem corner22_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-25204864089329751973464) + (-10920730883611450) * (a.tau) + (221710914558240830) * (a.n0) + (110846828111828480) * (a.n1) + (-108831644195558118) * (a.n3) + (3026613345842680) * (a.e2) + (98955614412634254) * ((a.wf-5242874)) + (4188871328024576) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 2) (cornerSpectral 2 2) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
