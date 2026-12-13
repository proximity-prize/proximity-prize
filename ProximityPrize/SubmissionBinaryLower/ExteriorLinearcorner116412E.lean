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
    debtFormula12 tag 1 40 a.counts = ((a.n0)*12286981180429700+((a.n1-a.e1)*30397612442173820+(a.e1*30397612442173820+((2097152-a.n0-a.n1-a.n3-a.e2)*69142046880251363+(a.e2*56218744035680348+(a.n3*86335658573405291+0)))))) := by
  simp only [debtFormula12,Fin.sum_univ_succ,Fin.sum_univ_zero]
  rfl
private theorem source (tag:Bool) (W tau:ℤ) :
    momentFormula (sourceMoments12 tag) W 530000000 1 0 tau 1 =
      (W+1)*30703476123939101+(-342865851525066403144709350)+tau*(-2895756397376320000) := by
  change (W+1)*((530000000+1)*57932251-1*616963993150-0*5463894400)-(530000000+1)*646932926440139650+1*8600135140537795430300+0*112868691715661306400-tau*((530000000+1)*5463894400-1*107640087574400-0*8743598934400) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 529999960 1 0 tau 2 =
      (W+2)*30687097811674128+(-342602511312409040301213928)+tau*(-2893042704449990400) := by
  change (W+2)*((529999960+1)*57901352-1*616490173144-0*5458774400)-(529999960+1)*646436090705729552+1*8591550620084735333544+0*112737169214739868000-tau*((529999960+1)*5458774400-1*107514657808000-0*8732676265600) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 40 0 = 2705797797412820 := by
  change exteriorDelta6412 false 1 40 0 = 2705797797412820
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6140*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1260+a.e2*550+1260*a.n3)-1)) (sEq : src = (W+1)*30703476123939101+(-342865851525066403144709350)+a.tau*(-2895756397376320000)) (cEq : cof = ((W-a.wf)+2)*30687097811674128+(-342602511312409040301213928)+a.tau*(-2893042704449990400))
      (dEq : db = ((a.n0)*12286981180429700+((a.n1-a.e1)*30397612442173820+(a.e1*30397612442173820+((2097152-a.n0-a.n1-a.n3-a.e2)*69142046880251363+(a.e2*56218744035680348+(a.n3*86335658573405291+0))))))) (eEq : ex = 2705797797412820) :
      (-7953179262419277606270) + (-2713692926329600) * (a.tau) + (72436784491911366) * (a.n0) + (36215521968423126) * (a.n1) + (-34387223386307856) * (a.n3) + (2589402272880370) * (a.e2) + (30687097811674128) * ((a.wf-5242874)) + (2705797797412820) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 1 (cornerHeight 1 1) (cornerSpectral 1 1) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 530000000 1 0 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 529999960 1 0 a.tau 2 -
       2*debtFormula12 tag 1 40 a.counts + exteriorDelta6412 tag 1 40 0*r := by
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 1 1 = 40 by decide,show cornerSpectral 1 1 = 0 by decide,show (selectedPlan12 tag).seed=530000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner11_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-7953179262419277606270) + (-2713692926329600) * (a.tau) + (72436784491911366) * (a.n0) + (36215521968423126) * (a.n1) + (-34387223386307856) * (a.n3) + (2589402272880370) * (a.e2) + (30687097811674128) * ((a.wf-5242874)) + (2705797797412820) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 1) (cornerSpectral 1 1) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
