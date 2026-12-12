import ProximityPrize.SubmissionBinaryLower.ExteriorPlanDefs6412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 1100000
private theorem width (tag:Bool) (a:Profile) : planWidth12 tag a.counts = (2*(6140*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1260+a.e2*550+1260*a.n3)-1) := by
  simp only [planWidth12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (2*((6140:ℤ)*1481386+(a.n0*0+((a.n1-a.e1)*0+(a.e1*0+((2097152-a.n0-a.n1-a.n3-a.e2)*1260+(a.e2*550+(a.n3*0+0))))))+1260*a.n3)-1) = _
  ring
private theorem debt (tag:Bool) (a:Profile) :
    debtFormula12 tag 2 80 a.counts = ((a.n0)*24573962337683260+((a.n1-a.e1)*60795224827000040+(a.e1*60795224827000040+((2097152-a.n0-a.n1-a.n3-a.e2)*138284093630057325+(a.e2*112437487965298610+(a.n3*172671316983921379+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 1060000000 2 70 tau 1 =
      (W+1)*61406569717337951+(-685723801594779783557831050)+tau*(-5790900737363337600) := by
  change (W+1)*((1060000000+1)*57932251-2*616963993150-70*5463894400)-(1060000000+1)*646932926440139650+2*8600135140537795430300+70*112868691715661306400-tau*((1060000000+1)*5463894400-2*107640087574400-70*8743598934400) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 1059999920 2 70 tau 2 =
      (W+2)*61373813451238904+(-685197130376536958105938304)+tau*(-5785474116102614400) := by
  change (W+2)*((1059999920+1)*57901352-2*616490173144-70*5458774400)-(1059999920+1)*646436090705729552+2*8591550620084735333544+70*112737169214739868000-tau*((1059999920+1)*5458774400-2*107514657808000-70*8732676265600) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 2 80 70 = 5410452293708880 := by
  change exteriorDelta6412 false 2 80 70 = 5410452293708880
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6140*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1260+a.e2*550+1260*a.n3)-1)) (sEq : src = (W+1)*61406569717337951+(-685723801594779783557831050)+a.tau*(-5790900737363337600)) (cEq : cof = ((W-a.wf)+2)*61373813451238904+(-685197130376536958105938304)+a.tau*(-5785474116102614400))
      (dEq : db = ((a.n0)*24573962337683260+((a.n1-a.e1)*60795224827000040+(a.e1*60795224827000040+((2097152-a.n0-a.n1-a.n3-a.e2)*138284093630057325+(a.e2*112437487965298610+(a.n3*172671316983921379+0))))))) (eEq : ex = 5410452293708880) :
      (-15907569196570771731714) + (-5426621260723200) * (a.tau) + (144874472015149690) * (a.n0) + (72431947036516130) * (a.n1) + (-68774446707728108) * (a.n3) + (5179313468870690) * (a.e2) + (61373813451238904) * ((a.wf-5242874)) + (5410452293708880) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 2 (cornerHeight 2 2) (cornerSpectral 2 2) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 1060000000 2 70 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 1059999920 2 70 a.tau 2 -
       2*debtFormula12 tag 2 80 a.counts + exteriorDelta6412 tag 2 80 70*r := by
  have tm : ((2:ℕ):ℤ) * ((selectedPlan12 tag).seed:ℤ) = 1060000000 := by
    change (2:ℤ)*530000000=1060000000
    decide +kernel
  have th : (1060000000:ℤ) - (80:ℕ) = 1059999920 := by decide +kernel
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 2 2 = 80 by decide,show cornerSpectral 2 2 = 70 by decide,tm,th,show (2:ℤ) * ((530000000:ℕ):ℤ) = 1060000000 by decide +kernel, show (2:ℤ)*530000000 = 1060000000 by decide +kernel,show ((2:ℕ):ℤ) = 2 by rfl,show ((70:ℕ):ℤ) = 70 by rfl]
theorem corner22_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-15907569196570771731714) + (-5426621260723200) * (a.tau) + (144874472015149690) * (a.n0) + (72431947036516130) * (a.n1) + (-68774446707728108) * (a.n3) + (5179313468870690) * (a.e2) + (61373813451238904) * ((a.wf-5242874)) + (5410452293708880) * (r) = exteriorRaw6412 tag 2 (cornerHeight 2 2) (cornerSpectral 2 2) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
