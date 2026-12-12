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
    momentFormula (sourceMoments12 tag) W 530000000 1 35 tau 1 =
      (W+1)*30703284887635101+(-342861901120856354998985350)+tau*(-2895450371413616000) := by
  change (W+1)*((530000000+1)*57932251-1*616963993150-35*5463894400)-(530000000+1)*646932926440139650+1*8600135140537795430300+35*112868691715661306400-tau*((530000000+1)*5463894400-1*107640087574400-35*8743598934400) = _
  ring
private theorem cofactor (tag:Bool) (W tau:ℤ) :
    momentFormula (cofactorMoments12 tag) W 529999960 1 35 tau 2 =
      (W+2)*30686906754570128+(-342598565511486524405833928)+tau*(-2892737060780694400) := by
  change (W+2)*((529999960+1)*57901352-1*616490173144-35*5458774400)-(529999960+1)*646436090705729552+1*8591550620084735333544+35*112737169214739868000-tau*((529999960+1)*5458774400-1*107514657808000-35*8732676265600) = _
  ring
private theorem extra (tag:Bool) : exteriorDelta6412 tag 1 40 35 = 2705226149412820 := by
  change exteriorDelta6412 false 1 40 35 = 2705226149412820
  decide +kernel
private theorem assembled (a:Profile) (r W src cof db ex:ℤ)
      (wEq : W = (2*(6140*1481386+(2097152-a.n0-a.n1-a.n3-a.e2)*1260+a.e2*550+1260*a.n3)-1)) (sEq : src = (W+1)*30703284887635101+(-342861901120856354998985350)+a.tau*(-2895450371413616000)) (cEq : cof = ((W-a.wf)+2)*30686906754570128+(-342598565511486524405833928)+a.tau*(-2892737060780694400))
      (dEq : db = ((a.n0)*12286981180429700+((a.n1-a.e1)*30397612442173820+(a.e1*30397612442173820+((2097152-a.n0-a.n1-a.n3-a.e2)*69142046880251363+(a.e2*56218744035680348+(a.n3*86335658573405291+0))))))) (eEq : ex = 2705226149412820) :
      (-7953784605786151054270) + (-2713310632921600) * (a.tau) + (72437236075911366) * (a.n0) + (36215973552423126) * (a.n1) + (-34387223386307856) * (a.n3) + (2589656736880370) * (a.e2) + (30686906754570128) * ((a.wf-5242874)) + (2705226149412820) * (r) = src-cof-2*db+ex*r := by
  subst src
  subst cof
  subst db
  subst ex
  subst W
  ring
private theorem expanded (a:Profile) (tag:Bool) (r:ℤ) :
    exteriorRaw6412 tag 1 (cornerHeight 1 2) (cornerSpectral 1 2) a r = momentFormula (sourceMoments12 tag) (planWidth12 tag a.counts) 530000000 1 35 a.tau 1 -
     momentFormula (cofactorMoments12 tag) (planWidth12 tag a.counts-a.wf) 529999960 1 35 a.tau 2 -
       2*debtFormula12 tag 1 40 a.counts + exteriorDelta6412 tag 1 40 35*r := by
  simp only [exteriorRaw6412,rawMargin12,show cornerHeight 1 2 = 40 by decide,show cornerSpectral 1 2 = 35 by decide,show (selectedPlan12 tag).seed=530000000 by rfl,Nat.cast_ofNat,Int.reduceMul,Int.reduceSub,one_mul,Nat.cast_one,Nat.cast_zero] <;> norm_num1
theorem corner12_6412eq (tag:Bool) (a:Profile) (r:ℤ) :
    (-7953784605786151054270) + (-2713310632921600) * (a.tau) + (72437236075911366) * (a.n0) + (36215973552423126) * (a.n1) + (-34387223386307856) * (a.n3) + (2589656736880370) * (a.e2) + (30686906754570128) * ((a.wf-5242874)) + (2705226149412820) * (r) = exteriorRaw6412 tag 1 (cornerHeight 1 2) (cornerSpectral 1 2) a r := by
  exact (assembled a r _ _ _ _ _ (width tag a)
    (source tag (planWidth12 tag a.counts) a.tau)
    (cofactor tag (planWidth12 tag a.counts-a.wf) a.tau)
    (debt tag a) (extra tag)).trans (expanded a tag r).symm
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
