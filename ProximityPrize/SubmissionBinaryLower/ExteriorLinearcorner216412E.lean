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
    debtFormula12 tag 2 80 a.counts = ((a.n0)*40218695356453475+((a.n1-a.e1)*119407573579659650+(a.e1*119407573579659650+((2097152-a.n0-a.n1-a.n3-a.e2)*297752265035137080+(a.e2*198580653993034250+(a.n3*375402987397272039+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 2000000000 2 0 tau 1 =
      (W+1)*141671282205466086+(-1625127849522564093782427300)+tau*(-20550686485574998225) := by
  change (W+1)*((2000000000+1)*70836416-2*774932685165-0*10275547775)-(2000000000+1)*812574900462674150+2*10976107679553340123425+0*214472721624343917275-tau*((2000000000+1)*10275547775-2*204537350274775-0*20296778669025) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 1999999920 2 0 tau 2 =
      (W+2)*141603819633204489+(-1623982774846925670278154889)+tau*(-20535083567128860775) := by
  change (W+2)*((1999999920+1)*70802687-2*774386691619-0*10267746525)-(1999999920+1)*812002385382184887+2*10965884627829264619519+0*214261443551847338625-tau*((1999999920+1)*10267746525-2*204335859581875-0*20276235374725) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 80 0 = 3893775902486528 := by
  change exteriorDelta6412 false 2 80 0 = 3893775902486528
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6000*1481948+(2097152-a.n0-a.n1-a.n3-a.e2)*1470+1470*a.n3)-1)) (sEq : src = (W+1)*141671282205466086+(-1625127849522564093782427300)+a.tau*(-20550686485574998225)) (cEq : cof = ((W-a.wf)+2)*141603819633204489+(-1623982774846925670278154889)+a.tau*(-20535083567128860775))
      (dEq : db = ((a.n0)*40218695356453475+((a.n1-a.e1)*119407573579659650+(a.e1*119407573579659650+((2097152-a.n0-a.n1-a.n3-a.e2)*297752265035137080+(a.e2*198580653993034250+(a.n3*375402987397272039+0))))))) (eEq : ex = 3893775902486528) :
      (-35866011847366714208474) + (-15602918446137450) * (a.tau) + (316727176908272030) * (a.n0) + (158349420461859680) * (a.n1) + (-155301444724269918) * (a.n3) + (3259635110480) * (a.e2) + (141603819633204489) * ((a.wf-5242874)) + (3893775902486528) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 2 (cornerHeight 2 1) (cornerSpectral 2 1) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 2000000000 2 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 1999999920 2 0 a.tau 2 -
       2*debtFormula12 tag 2 80 a.counts + exteriorDelta6412 tag 2 80 0*r := by
  have tm : ((2:ℕ):ℤ) * ((selectedPlan12 tag).seed:ℤ) = 2000000000 := by
    change (2:ℤ)*1000000000=2000000000
    decide +kernel
  have th : (2000000000:ℤ) - (80:ℕ) = 1999999920 := by decide +kernel
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 2 1 = 80 by decide,show cornerSpectral 2 1 = 0 by decide,tm,th,show (2:ℤ) * ((1000000000:ℕ):ℤ) = 2000000000 by decide +kernel, show (2:ℤ)*1000000000 = 2000000000 by decide +kernel,show ((2:ℕ):ℤ) = 2 by rfl,show ((0:ℕ):ℤ) = 0 by rfl]
theorem corner21_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-35866011847366714208474) + (-15602918446137450) * (a.tau) + (316727176908272030) * (a.n0) + (158349420461859680) * (a.n1) + (-155301444724269918) * (a.n3) + (3259635110480) * (a.e2) + (141603819633204489) * ((a.wf-5242874)) + (3893775902486528) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 1) (cornerSpectral 2 1) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
