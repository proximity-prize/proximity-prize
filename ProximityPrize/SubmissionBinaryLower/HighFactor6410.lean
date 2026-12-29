import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ujV
open Polynomial udk
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
theorem uCcp {I:Type*} (x:I↪K) (y:I-> K) (high:Finset I)
  (a c M κ:K[X]) (hκ:hasseDeriv 2 M=κ*M.derivative) (kd:κ.natDegree<=0)
  (cube: ∀ i∈high,(X-C (x i))^3∣a*(C (y i))^4+c)
  (dom: ∀ i∈high,M.eval (x i)=0)
  (degree:2*a.natDegree+M.natDegree+c.natDegree<4*high.card):
  op a κ (M*c)=0:=by
 let x': ↥high ↪ K:=⟨fun i=> x i.val,x.injective.comp Subtype.val_injective⟩
 apply uCco x' (fun i=> y i.val) a c M κ hκ kd
  (fun i=> cube i.val i.property) (fun i=> dom i.val i.property)
 simpa only [Fintype.card_coe] using degree
theorem u0w (g a κ J:K[X]):
  op (g*a) κ (g*J)=g^3*op a κ J:=by
 unfold op
 simp only[unR,derivative_mul]
 have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 linear_combination two*(g^2*a^2*g.derivative*J.derivative+
  (g^2*a^2*hasseDeriv 2 g+g*a^2*g.derivative^2+
   2*g^2*a*a.derivative*g.derivative+κ*g^2*a^2*g.derivative)*J)
end ProximityPrize.SubmissionBinaryLower.ujV
namespace ProximityPrize.SubmissionBinaryLower.uea
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
section
private theorem uBiF {F:Type*} [Field F] (j:K→+*F) (inj:Function.Injective j)
  (R:F[X]) (rn:R≠0) (inside:I->ℕ) (outside:Finset F) (r:F->ℕ)
  (apart: ∀ x∈outside,∀ i:I,j (BinaryIRSProfile.domain i)≠x)
  (original: ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(inside i)∣R)
  (exterior: ∀ x∈outside,(X-C x)^(r x)∣R):
  (∑ i,inside i)+(∑ x∈outside,r x)<= R.natDegree:=by
 classical
 let Nodes:=I ⊕ (↥outside)
 let point:Nodes-> F:=Sum.elim (fun i=> j (BinaryIRSProfile.domain i)) Subtype.val
 let ord:Nodes->ℕ:=Sum.elim inside (fun x=> r x.val)
 have distinct:Function.Injective point:=by
  intro a b e
  rcases a with i|x<;>rcases b with k|y
  ·exact congrArg Sum.inl (BinaryIRSProfile.domain.injective (inj e))
  ·exact (apart y.val y.property i e).elim
  ·exact (apart x.val x.property k e.symm).elim
  ·exact congrArg Sum.inr (Subtype.ext e)
 have dvd (i:Nodes) (_:i∈(Finset.univ:Finset Nodes)):(X-C (point i))^(ord i)∣R:=by
  rcases i with i|x
  ·exact original i
  ·exact exterior x.val x.property
 have b:=ubY.utE Finset.univ point distinct R rn ord dvd
 change (∑ i:Nodes,ord i)<= R.natDegree at b
 rw[Fintype.sum_sum_type] at b
 simp only[Nodes,ord,Sum.elim_inl,Sum.elim_inr,Finset.sum_coe_sort] at b
 exact b
private theorem uBiG {F:Type*} [Field F] (j:K→+*F) (inj:Function.Injective j)
  (R:F[X]) (rn:R≠0) (inside:I->ℕ) (outside:Finset F) (r:ℕ)
  (apart: ∀ x∈outside,∀ i:I,j (BinaryIRSProfile.domain i)≠x)
  (original: ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(inside i)∣R)
  (exterior: ∀ x∈outside,(X-C x)^r∣R):
  (∑ i,inside i)+r*outside.card<= R.natDegree:=by
 have b:=uBiF j inj R rn inside outside (fun _=> r) apart original exterior
 simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm r] using b
noncomputable def fitLoad (D:ubN):ℕ:=
 ∑ i∈D.Az,(2*D.k i-1)
theorem uCCK {D:ubN} (T:Finset L)
  (away: ∀ x∈T,∀ i:I,ι (BinaryIRSProfile.domain i)≠x)
  (roots: ∀ x∈T,((spatialContent D).map ι).eval x=0):
  T.card<= D.W_F-wY+1-fitLoad D:=by
 let f:=D.f1.eval D.P
 let F:=f.map ι
 have fn:F≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.u0K
 have dv:spatialContent D∣f:=by
  have d10:spatialContent D∣EuclideanDomain.gcd (D.gj 1) (D.gj 0):=EuclideanDomain.gcd_dvd_right _ _
  have dj: ∀ j:Fin 3,spatialContent D∣D.gj j:=by
   intro j
   fin_cases j
   ·exact d10.trans (EuclideanDomain.gcd_dvd_right _ _)
   ·exact d10.trans (EuclideanDomain.gcd_dvd_left _ _)
   ·exact uBhm D
  unfold f
  rw[D.umE,<-coe_evalRingHom,map_sum]
  apply Finset.dvd_sum
  intro j _
  simp only[coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X]
  exact dvd_mul_of_dvd_left (dj j) _
 let inside (i:I):=if i∈D.Az then 2*D.k i-1 else 0
 have original (i:I):(X-C (ι (BinaryIRSProfile.domain i)))^(inside i)∣F:=by
  unfold inside
  split_ifs with h
  ·have d:=_root_.map_dvd (Polynomial.mapRingHom ι) (D.uABc i h)
   simpa only [F,f,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C] using d
  ·rw[pow_zero]
   exact one_dvd _
 have extra (x:L) (hx:x∈T):(X-C x)^1∣F:=by
  rw[pow_one]
  exact (dvd_iff_isRoot.mpr (roots x hx)).trans (_root_.map_dvd (mapRingHom ι) dv)
 have q:=uBiG ι ι.injective F fn inside T 1 away original extra
 have sum_eq:(∑ i,inside i)=fitLoad D:=by
  unfold inside fitLoad
  rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
 rw[sum_eq,one_mul,natDegree_map_eq_of_injective ι.injective] at q
 have d:=q.trans D.uAGb
 omega
noncomputable def ueL {D:ubN} (S:ubh D):Finset I:=
 (planeIndices S).filter (fun i=> 2<= D.k i)
end
section
private theorem uDGg (D:ubN) (i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣
   D.gj 2*(C (D.y i))^4+D.gj 1*(C (D.y i))^2+D.gj 0:=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 have f1_at:D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0:=by
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring
 have shift:(D.f1.eval (C y)).comp (C x+X)=(shiftBi x y D.f1).coeff 0:=by
  rw[coeff_zero_eq_eval_zero]
  unfold shiftBi
  rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e:=(Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm
  simpa only [coe_compRingHom,C_comp] using e
 rw[<-f1_at]
 apply uum _ x _
 intro j hj
 rw[shift]
 exact (D.unm i).2 j 0 (by omega)
private theorem uABT (a b c δ R M κ:K[X]) (x y:K)
  (hκ:hasseDeriv 2 M=κ*M.derivative) (flat:δ.derivative=0)
  (dom:M.eval x=0) (lead:(X-C x)∣a) (mid:(X-C x)^2∣b)
  (root:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣op a κ (M*(b*R^2+c*δ^2)) /\
  (R.eval x=δ.eval x*y->(X-C x)^7∣op a κ (M*(b*R^2+c*δ^2))):=by
 let ℓ:=X-C x
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have mid1:ℓ∣b:=(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans mid
 have low:ℓ∣c:=by
  have d:=dvd_sub ((dvd_pow_self ℓ (by decide:(4:ℕ)≠0)).trans root)
   (dvd_add (dvd_mul_of_dvd_left lead ((C y)^4)) (dvd_mul_of_dvd_left mid1 ((C y)^2)))
  rwa [add_sub_cancel_left] at d
 obtain ⟨A,ha⟩: ∃ A,a=ℓ*A:=lead
 obtain ⟨B,hb⟩: ∃ B,b=ℓ*B:=mid1
 obtain ⟨G,hc⟩: ∃ G,c=ℓ*G:=low
 have mb:ℓ∣B:=by
  rw[hb,pow_two] at mid
  exact (mul_dvd_mul_iff_left ln).mp mid
 have rc:ℓ^3∣A*(C y)^4+B*(C y)^2+G:=by
  apply (mul_dvd_mul_iff_left ln).mp
  rw[mul_add,mul_add,<- mul_assoc,<- mul_assoc ℓ B,<- ha,<- hb,<- hc,<- pow_succ']
  exact root
 rw[ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
  ujV.u0w]
 refine ⟨dvd_mul_right _ _,fun on=> ?_⟩
 rw[show (7:ℕ)=3+4 by decide,pow_add]
 exact mul_dvd_mul dvd_rfl (u42 A B G δ R M κ hκ flat x y dom on
  (dvd_iff_isRoot.mp mb) rc)
private theorem uAnV {J:Type*} [Fintype J] [DecidableEq J] (G:Finset J) (k:J->ℕ):
  (∑ i,((if i∈G then 4 else 0)+(if 3<= k i then 3 else 0))) =
   4*G.card+3*(Finset.univ.filter fun i=> 3<=k i).card:=by
 have ge:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
 rw[Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,ge,
  Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul]
 ring
theorem uCcx {D:ubN} (S:ubh D)
  (budget:2*(D.gj 2).natDegree+
   (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree <
    4*(ueL S).card+3*D.n3):
  ∃ κ:K[X],κ.natDegree<=0/\hasseDeriv 2 Ndom=κ*Ndom.derivative /\
   op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0:=by
 obtain ⟨κ,kd,hκ⟩:=u7l
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let G:=ueL S
 let H:=Ndom*(b*S.R^2+c*δ^2)
 let P:=op a κ H
 refine ⟨κ,kd,hκ,?_⟩
 change P=0
 by_contra pn
 let w (i:I):=(if i∈G then 4 else 0)+(if 3<= D.k i then 3 else 0)
 have dv (i:I) (_:i∈(Finset.univ:Finset I)):
   (X-C (BinaryIRSProfile.domain i))^(w i)∣P:=by
  have rb:=uDGg D i
  have md:=ujA.ul2 (D:=D) i
  by_cases three:3<= D.k i
  ·have ad:(X-C (BinaryIRSProfile.domain i))∣a:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1<=2*D.k i-5)).trans (D.utB i)
   have dd:=uABT a b c δ S.R Ndom κ (BinaryIRSProfile.domain i) (D.y i) hκ
    (uif _) (ujw i) ad
    ((pow_dvd_pow _ (by omega:2<=2*D.k i-3)).trans md)
    ((pow_dvd_pow _ (by omega:4<=2*D.k i-1)).trans rb)
   by_cases good:i∈G
   ·simp only[w,if_pos good,if_pos three]
    exact dd.2 (uvu S (Finset.mem_filter.mp good).1)
   ·simp only[w,if_neg good,if_pos three]
    exact dd.1
  by_cases good:i∈G
  ·obtain ⟨on,high⟩:=Finset.mem_filter.mp good
   have bd:(X-C (BinaryIRSProfile.domain i))∣b:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1<=2*D.k i-3)).trans md
   simp only[w,if_pos good,if_neg three]
   exact u42 a b c δ S.R Ndom κ hκ (uif _)
    (BinaryIRSProfile.domain i) (D.y i) (ujw i) (uvu S on)
    (dvd_iff_isRoot.mp bd) ((pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans rb)
  ·simp[w,good,three]
 have low:=utE Finset.univ BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective P pn w dv
 have eq: ∑ i,w i=4*G.card+3*D.n3:=by
  unfold ubN.n3
  exact uAnV G D.k
 rw[eq] at low
 exact (not_le_of_gt ((op_degree a κ H a.natDegree H.natDegree le_rfl kd le_rfl).trans_lt budget)) low
end
end ProximityPrize.SubmissionBinaryLower.uea
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u1T
noncomputable abbrev A:ℕ:=ubx.A
abbrev uhQ:=ubx.uhQ
abbrev un4:= @ubx.un4
end u1T
namespace uBQ0
end uBQ0
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.uAYd
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt uf8 uck ucK ucU
open ucZ BinaryWeightedMultiplicity BCHKSSubstitutionVanish ucT.Weighted
open u1T (A)
open ubx (ufs linePow)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private abbrev m:ℕ:=300
private abbrev s:ℕ:=210
private abbrev W:ℕ:=2*m*A-1
private abbrev minWF:ℕ:=5*wY-1
private abbrev maxWF:ℕ:=5872020
private abbrev delay (q:ℕ):ℕ:=q*max (W/(wY-1)) (s+2*m)
private abbrev B:ℕ:=(W+s*(maxWF-(wY-1)))/wY
private abbrev seedCap (q:ℕ):ℕ:=(s+1)*(1902+q)+delay q
theorem uAXM {w xWt yWt d q T:ℕ} (hw:1< w) (hXY:xWt<= yWt)
  (cap:q*(yWt/(w-1))<= T+1):
  sourceSize w xWt d q T<=sourceSize w yWt d q T:=by
 have capX:=(Nat.mul_le_mul_left q (Nat.div_le_div_right hXY)).trans cap
 rw[<-u25 w xWt d q T hw capX,<-u25 w yWt d q T hw cap]
 apply Int.ofNat_le.mpr
 let lift (e:KerDIdx w xWt d):KerDIdx w yWt d:=by
  refine ⟨e.1,?_⟩
  rcases e with ⟨⟨a,b,c,f⟩,he⟩
  have h:=(uew w xWt d (by omega) a b c f).mp he
  exact (uew w yWt d (by omega) a b c f).mpr ⟨h.1,h.2.1,h.2.2.trans hXY⟩
 let incl (e:Slots w xWt d q T):Slots w yWt d q T:=⟨lift e.1,e.2⟩
 apply Fintype.card_le_of_injective incl
 rintro ⟨e,i⟩ ⟨f,j⟩ h
 have ef:e=f:=Subtype.ext (congrArg (fun z:Slots w yWt d q T=> z.1.val) h)
 subst f
 exact congrArg (Sigma.mk e) (Fin.ext (congrArg (fun z:Slots w yWt d q T=> z.2.val) h))
open ueS
set_option maxRecDepth 8000
private theorem globalCost69_0:udw wY W s=30485927474435 /\ gMoment wY W s=0x255216ed43f79e:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_1:udw wY (W-5242874) (s-1)=29974137331077 /\ gMoment wY (W-5242874) (s-1)=0x247bcb7a18d57c:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_2:udw wY (W-5259525) (s-1)=29972852298688 /\ gMoment wY (W-5259525) (s-1)=0x247b3ef66188b4:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_3:udw wY (W-5278839) (s-1)=29971361750395 /\ gMoment wY (W-5278839) (s-1)=0x247a9bf9b0b6c8:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_4:udw wY (W-5301241) (s-1)=29969634155510 /\ gMoment wY (W-5301241) (s-1)=0x2479df2d6335bc:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_5:udw wY (W-5327227) (s-1)=29967631414490 /\ gMoment wY (W-5327227) (s-1)=0x2479046ae8e138:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_6:udw wY (W-5357367) (s-1)=29965308524690 /\ gMoment wY (W-5357367) (s-1)=0x247806b02378c0:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_7:udw wY (W-5392327) (s-1)=29962614157490 /\ gMoment wY (W-5392327) (s-1)=0x2476e061c6bba0:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_8:udw wY (W-5432877) (s-1)=29959488968990 /\ gMoment wY (W-5432877) (s-1)=0x24758b0464fa54:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_9:udw wY (W-5479911) (s-1)=29955864058610 /\ gMoment wY (W-5479911) (s-1)=0x2473ff1154f760:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_10:udw wY (W-5534465) (s-1)=29951659581830 /\ gMoment wY (W-5534465) (s-1)=0x247233cfe731ac:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_11:udw wY (W-5597743) (s-1)=29946782746370 /\ gMoment wY (W-5597743) (s-1)=0x24701f1d5d88d0:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_12:udw wY (W-5671137) (s-1)=29941126270790 /\ gMoment wY (W-5671137) (s-1)=0x246db541d11dec:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_13:udw wY (W-5756267) (s-1)=29934565301690 /\ gMoment wY (W-5756267) (s-1)=0x246ae899fe1558:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_14:udw wY (W-5855009) (s-1)=29926955255750 /\ gMoment wY (W-5855009) (s-1)=0x2467a95aebd16c:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem unE:rankKerD m s=13905115 /\ localMoment m s=3875864580:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u7i:rankKerD (m-0) (s-1)=13855870 /\ localMoment (m-0) (s-1)=3856280260:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u7j:rankKerD (m-1) (s-1)=13752115 /\ localMoment (m-1) (s-1)=3818674015:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ump:rankKerD (m-2) (s-1)=13648779 /\ localMoment (m-2) (s-1)=3781318332:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umL:rankKerD (m-3) (s-1)=13545862 /\ localMoment (m-3) (s-1)=3744212373:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uCTZ {q k:ℕ} (hq:q=1\/q=2) (hk:k<=3):
  localSize (m-3) (s-1) q (delay q)<=localSize (m-k) (s-1) q (delay q):=by
 rcases hq with rfl | rfl<;>interval_cases k<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2] <;> decide +kernel
private def surplus (q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-minWF) (s-1) q (delay q)
  - (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private theorem scalar {q H:ℕ} (hq:q=1\/q=2) (hH:124*q+1<= H):0< surplus q H:=by
 have start:0< surplus q (124*q+1):=by
  unfold surplus minWF
  change 0<sourceSize wY W s q (124*q+1+delay q)-sourceSize wY (W-5242874) (s-1) q (delay q) - (N:ℤ)*(localSize m s q (124*q+1+delay q)-localSize (m-3) (s-1) q (delay q))
  simp only[sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_1.1,globalCost69_1.2,unE.1,unE.2,umL.1,umL.2]
  rcases hq with rfl | rfl<;>decide +kernel
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have slope_nonneg:0<= slope:=by dsimp only[slope];rw[globalCost69_0.1,unE.1];decide +kernel
 have step:surplus q H=surplus q (124*q+1)+slope*((H:ℤ)-(124*q+1:ℕ)):=by
  unfold surplus slope sourceSize localSize
  push_cast
  ring
 rw[step]
 have h:(0:ℤ)<=(H:ℤ)-(124*q+1:ℕ):=sub_nonneg.mpr (by exact_mod_cast hH)
 exact add_pos_of_pos_of_nonneg start (mul_nonneg slope_nonneg h)
private theorem uCPU {q H WF:ℕ} (hq:q=1\/q=2) (high:124*q+1<= H)
  (wf:minWF<= WF) (k:I->ℕ) (hk: ∀ i,k i<=3):
  (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q) -
   localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H))) <
  sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have hm (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,hm]
 have fcap:q*((W-minWF)/(wY-1))<= delay q+1:=by
  exact (((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W minWF))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _)))).trans (Nat.le_succ _)
 have cf:=uAXM (w:=wY) (xWt:=W-WF) (yWt:=W-minWF) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have cost:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset I))=>
  sub_le_sub_left (uCTZ hq (hk i)) (localSize m s q (H+delay q)))
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at cost
 have bound:=scalar hq high
 change 0<_-_-_ at bound
 linarith only[cf,cost,bound]
theorem uAaa (k:I->ℕ) (S:Finset I):
  (-5*(N:ℤ)<=0-∑ i∈S,charge (k i))/\(0-∑ i∈S,charge (k i)<=(N:ℤ)):=by
 have low (i:I) (_:i∈S):(-1:ℤ)<= charge (k i):=by unfold charge;omega
 have high (i:I) (_:i∈S):charge (k i)<=(5:ℤ):=by unfold charge;omega
 have a:=Finset.sum_le_sum low
 have b:=Finset.sum_le_sum high
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have count:S.card<= N:=card ▸ Finset.card_le_univ S
 simp only[Finset.sum_const,nsmul_eq_mul] at a b
 omega
private theorem uARk {q:ℕ} (hq:q=1\/q=2):
  max (seedCap q:ℚ) (u1T.uhQ q B (seedCap q)) <=
   if q=1 then 0x29a2241af62c0000 else 0x29a2241af62c0000:=by
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] Polynomial.resultant in
private theorem uAlJ {L:Type} [Field L] [CharP L 2]
  (F G:ContactPoly (Polynomial L)) (d q H U D:ℕ)
  (hf:mixed q F<= H) (hg:mixed q G<= H+D) (hu:H<= U) (j a:ℕ):
  (((resultant F G 1 d).coeff j).coeff a).natDegree<=(d+1)*U+D:=by
 let p:=((resultant F G 1 d).coeff j).coeff a
 change p.natDegree<=_
 by_cases zero:p=0
 ·rw[zero,Polynomial.natDegree_zero]
  exact Nat.zero_le _
 have ne:p.coeff p.natDegree≠0:=by
  rw[coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr zero
 have hh:=ubo.uv9 F G q H (H+D) d hf hg a j p.natDegree ne
 simp only[zero_mul,zero_add,one_mul] at hh
 have hb:p.natDegree<=(d+1)*H+D:=by
  rw[Nat.add_mul,one_mul]
  clear * - hh
  omega
 exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
private theorem uApG {q:ℕ} (hq:q=1\/q=2):
  (if q=1 then (0x29a2241af62c0000:ℚ) else 0x29a2241af62c0000)<0x29a5b1999af28000:=by
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] ubx.uhQ Polynomial.resultant in
private theorem uApH {u₀ u₁:I->K} {q:ℕ} (qpos:1<= q)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902)
  (μ σ weight delayCap wfCap:ℕ) (hi:f.WF<= wfCap) (hs:1<=σ)
  (wc:q*(weight/(wY-1))<= delayCap+1) (mc:q*(σ+2*μ)<= delayCap+1)
  (load:(weight:ℤ)<2*(μ:ℤ)*A)
  (budget:let H:=mixed q f.F
   (∑ i,(localSize (mult μ 0 (f.k i)) σ q (H+delayCap) -
    localSize (mult μ 0 (f.k i)-f.k i) (σ-1) q (H+delayCap-H))) <
   sourceSize wY weight σ q (H+delayCap)-sourceSize wY (weight-f.WF) (σ-1) q (H+delayCap-H))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<= wY) (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  let β:=(weight+σ*(wfCap-(wY-1)))/wY
  let cap:=(σ+1)*(1902+q)+delayCap
  (S.card:ℚ)<=max (cap:ℚ) (u1T.uhQ q β cap):=by
 classical
 let H:=mixed q f.F
 let T:=H+delayCap
 have hH:H<=1902+q:=(uADo q f.F).trans (by rw[f.slope,mul_one];omega)
 have ht:H<= T:=Nat.le_add_right _ _
 have tsub:T-H=delayCap:=by omega
 have capW:q*(weight/(wY-1))<= T-H+1:=by rwa [tsub]
 have capM i:q*(σ+2*mult μ 0 (f.k i))<= T-H+1:=by
  simpa only [tsub,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
 have rootLoad:(weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))):=by simpa only [mul_zero,zero_mul,add_zero,sub_zero] using load
 obtain ⟨G,proper,gW,gT,_,each⟩:=uBEs (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
  (by decide:1< wY) hs ht (Nat.zero_le μ)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
  f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
  capW capM budget 0 (-5*(N:ℤ)) (N:ℤ) rootLoad
 let R:=resultant f.F G 1 σ
 have original:=uu4 f.F G wY f.WF weight 1 σ f.fw.le gW (by simpa using f.lower)
 have within:ubm R wY<=weight+σ*(f.WF-(wY-1)):=by
  simpa only [R,Nat.one_mul] using original
 have room:=within.trans
  (Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.sub_le_sub_right hi (wY-1))) weight)
 have rb:R.natDegree<=(weight+σ*(wfCap-(wY-1)))/wY:=by
  have rcoeff:R.coeff R.natDegree≠0:=by
   rw[coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr proper
  have wr:=ukg R wY R.natDegree rcoeff
  apply (Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm]
  exact (Nat.le_add_left _ _).trans (wr.trans room)
 have capR j a:((R.coeff j).coeff a).natDegree<=(σ+1)*(1902+q)+delayCap:=
  uAlJ f.F G σ q H (1902+q) delayCap le_rfl gT hH j a
 have van z (hz:z∈S):triEval R z (P z)=0:=by
  obtain ⟨low,upper⟩:=uAaa f.k (Az z)
  exact (each z (P z) (Az z) (deg z hz) (many z hz)
   (fun i hi=> by simpa only [ubx.udz] using agree z hz i hi)
   (onF z hz) low upper).1
 exact u1T.un4 u₀ u₁ q qpos R _ _ proper rb capR
  S P Az deg van many agree bad
theorem uCNr {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902)
  (lo:5242874<= f.WF) (hi:f.WF<=5872020) (high:124*q+1<= mixed q f.F)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<= wY) (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<0x29a5b1999af28000:=by
 have qpos:1<= q:=by clear * - hq;omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget:=uCPU hq high lo f.k hk
 have wc:q*(W/(wY-1))<= delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<= delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (uApG hq)
 refine le_trans ?_ (uARk hq)
 exact uApH qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad
def bandSurplus (v₀ w₀ q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-w₀) (s-1) q (delay q)-
  ((N:ℤ)-(v₀:ℤ))*(localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q))-
  (v₀:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private def umX (q:ℕ):ℤ:=if q=1 then 50066573 else 100029810
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
private theorem uAmH {q H:ℕ} (v₀ w₀ h₀:ℕ) (r₀:ℤ) (start:0<bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*umX q)
  (hq:q=1\/q=2) (high:(h₀*q+1)<= H):
  0< bandSurplus v₀ w₀ q H+(r₀:ℤ)*umX q:=by
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have nonnegative:0<= slope:=by dsimp only[slope];rw[globalCost69_0.1,unE.1];decide +kernel
 have changeH:bandSurplus v₀ w₀ q H+(r₀:ℤ)*umX q=bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*umX q+slope*((H:ℤ)-((h₀*q+1):ℕ)):=by
  unfold bandSurplus slope sourceSize localSize
  push_cast
  ring
 rw[changeH]
 exact add_pos_of_pos_of_nonneg start
  (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))
private theorem uAh3 {q j:ℕ} (hq:q=1\/q=2) (hj:j<=3):
  localSize (m-2) (s-1) q (delay q)-localSize (m-j) (s-1) q (delay q) <=
   (if j=3 then umX q else 0)
   - (if j=0 then 2*umX q else 0)-(if j=1 then umX q else 0):=by
 rcases hq with rfl|rfl<;>interval_cases j<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2] <;> decide +kernel
private theorem uw2 {q H WF:ℕ} (r₀:ℤ) (w₀:ℕ)
  (start:0<bandSurplus 0 w₀ q (40*q+1)+(r₀:ℤ)*umX q)
  (hq:q=1\/q=2) (high:40*q+1<= H) (wf:w₀<= WF) (k:I->ℕ) (hk:∀ i,k i<=3)
  (short:r₀+((Finset.univ.filter fun i=> k i=3).card:ℤ)<=
   2*((Finset.univ.filter fun i=> k i=0).card:ℤ)+(Finset.univ.filter fun i=> k i=1).card):
  (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q)-
   localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H)))<
   sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have mi (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,mi]
 let a:=localSize m s q (H+delay q)-localSize (m-2) (s-1) q (delay q)
 let c:=umX q
 have cp:0<=c:=by rcases hq with rfl|rfl<;>decide +kernel
 have site (i:I):
   localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)<=
    a+(if k i=3 then c else 0)-(if k i=0 then 2*c else 0)-(if k i=1 then c else 0):=by
  have hh:=uAh3 hq (hk i)
  dsimp only[a,c]
  linarith only[hh]
 have total:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i (_:i∈(Finset.univ:Finset I))=> site i)
 conv_rhs at total =>
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   <-Finset.sum_filter,<-Finset.sum_filter,<-Finset.sum_filter]
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at total
 have rpay:=mul_le_mul_of_nonneg_right short cp
 have bound:(∑ i:I,(localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q))) <=
   (N:ℤ)*a-(r₀:ℤ)*c:=by
  linarith only[total,rpay]
 have fcap:q*((W-w₀)/(wY-1))<= delay q+1:=
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W w₀))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
 have cofactor:=uAXM (w:=wY) (xWt:=W-WF) (yWt:=W-w₀) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have surplus:=uAmH 0 w₀ 40 r₀ start hq high
 unfold bandSurplus at surplus
 dsimp only[a,c] at bound
 push_cast at surplus
 linarith only[bound,cofactor,surplus]
private theorem band73_0 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5242874 q (40*q+1)+(109755:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_1.1,globalCost69_1.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_1 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5259525 q (40*q+1)+(100098:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_2.1,globalCost69_2.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_2 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5278839 q (40*q+1)+(88897:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_3.1,globalCost69_3.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_3 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5301241 q (40*q+1)+(75904:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_4.1,globalCost69_4.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_4 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5327227 q (40*q+1)+(60834:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_5.1,globalCost69_5.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_5 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5357367 q (40*q+1)+(43354:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_6.1,globalCost69_6.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_6 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5392327 q (40*q+1)+(23079:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_7.1,globalCost69_7.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_7 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5432877 q (40*q+1)+(-438:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_8.1,globalCost69_8.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_8 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5479911 q (40*q+1)+(-27715:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_9.1,globalCost69_9.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_9 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5534465 q (40*q+1)+(-59354:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_10.1,globalCost69_10.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_10 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5597743 q (40*q+1)+(-96051:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_11.1,globalCost69_11.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_11 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5671137 q (40*q+1)+(-138616:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_12.1,globalCost69_12.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_12 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5756267 q (40*q+1)+(-187987:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_13.1,globalCost69_13.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
private theorem band73_13 {q:ℕ} (hq:q=1\/q=2):
  0<bandSurplus 0 5855009 q (40*q+1)+(-245253:ℤ)*umX q:=by
 simp only[bandSurplus,sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_14.1,globalCost69_14.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases hq with rfl | rfl<;>decide +kernel
theorem uCNs {u₀ u₁:I->K} {q:ℕ}
  (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902)
  (lo:5242874<= f.WF) (hi:f.WF<=5872020) (high:(40*q+1)<= mixed q f.F)
  (short:236160+2*(Finset.univ.filter fun i=> f.k i=3).card<= f.WF-5242874+4*(Finset.univ.filter fun i=> f.k i=0).card+
   2*(Finset.univ.filter fun i=> f.k i=1).card)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<= wY) (many: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  S.card<0x29a5b1999af28000:=by
 have qpos:1<= q:=by omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget :
  (∑ i,(localSize (mult m 0 (f.k i)) s q (mixed q f.F+delay q)-
   localSize (mult m 0 (f.k i)-f.k i) (s-1) q (mixed q f.F+delay q-mixed q f.F)))<
   sourceSize wY W s q (mixed q f.F+delay q)-sourceSize wY (W-f.WF) (s-1) q (mixed q f.F+delay q-mixed q f.F):=by
  by_cases h0:f.WF<5259525
  ·exact uw2 (109755) 5242874 (band73_0 hq) hq high (by omega) f.k hk (by omega)
  by_cases h1:f.WF<5278839
  ·exact uw2 (100098) 5259525 (band73_1 hq) hq high (by omega) f.k hk (by omega)
  by_cases h2:f.WF<5301241
  ·exact uw2 (88897) 5278839 (band73_2 hq) hq high (by omega) f.k hk (by omega)
  by_cases h3:f.WF<5327227
  ·exact uw2 (75904) 5301241 (band73_3 hq) hq high (by omega) f.k hk (by omega)
  by_cases h4:f.WF<5357367
  ·exact uw2 (60834) 5327227 (band73_4 hq) hq high (by omega) f.k hk (by omega)
  by_cases h5:f.WF<5392327
  ·exact uw2 (43354) 5357367 (band73_5 hq) hq high (by omega) f.k hk (by omega)
  by_cases h6:f.WF<5432877
  ·exact uw2 (23079) 5392327 (band73_6 hq) hq high (by omega) f.k hk (by omega)
  by_cases h7:f.WF<5479911
  ·exact uw2 (-438) 5432877 (band73_7 hq) hq high (by omega) f.k hk (by omega)
  by_cases h8:f.WF<5534465
  ·exact uw2 (-27715) 5479911 (band73_8 hq) hq high (by omega) f.k hk (by omega)
  by_cases h9:f.WF<5597743
  ·exact uw2 (-59354) 5534465 (band73_9 hq) hq high (by omega) f.k hk (by omega)
  by_cases h10:f.WF<5671137
  ·exact uw2 (-96051) 5597743 (band73_10 hq) hq high (by omega) f.k hk (by omega)
  by_cases h11:f.WF<5756267
  ·exact uw2 (-138616) 5671137 (band73_11 hq) hq high (by omega) f.k hk (by omega)
  by_cases h12:f.WF<5855009
  ·exact uw2 (-187987) 5756267 (band73_12 hq) hq high (by omega) f.k hk (by omega)
  exact uw2 (-245253) 5855009 (band73_13 hq) hq high (by omega) f.k hk (by omega)
 have wc:q*(W/(wY-1))<= delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<= delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (uApG hq)
 refine le_trans ?_ (uARk hq)
 exact uApH qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad
end ProximityPrize.SubmissionBinaryLower.uAYd
end
