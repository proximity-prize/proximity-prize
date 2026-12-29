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
theorem uCcp {I:Type*} (x:I↪K) (y:I->K) (high:Finset I)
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
 (∑ i,inside i)+(∑ x∈outside,r x)<=R.natDegree:=by
 classical
 let Nodes:=I ⊕ (↥outside)
 let point:Nodes->F:=Sum.elim (fun i=> j (BinaryIRSProfile.domain i)) Subtype.val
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
 change (∑ i:Nodes,ord i)<=R.natDegree at b
 rw[Fintype.sum_sum_type] at b
 simp only[Nodes,ord,Sum.elim_inl,Sum.elim_inr,Finset.sum_coe_sort] at b
 exact b
private theorem uBiG {F:Type*} [Field F] (j:K→+*F) (inj:Function.Injective j)
 (R:F[X]) (rn:R≠0) (inside:I->ℕ) (outside:Finset F) (r:ℕ)
 (apart: ∀ x∈outside,∀ i:I,j (BinaryIRSProfile.domain i)≠x)
 (original: ∀ i,(X-C (j (BinaryIRSProfile.domain i)))^(inside i)∣R)
 (exterior: ∀ x∈outside,(X-C x)^r∣R):
 (∑ i,inside i)+r*outside.card<=R.natDegree:=by
 have b:=uBiF j inj R rn inside outside (fun _=> r) apart original exterior
 simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm r] using b
noncomputable def fitLoad (D:ubN):ℕ:=
 ∑ i∈D.Az,(2*D.k i-1)
theorem uCCK {D:ubN} (T:Finset L)
 (away: ∀ x∈T,∀ i:I,ι (BinaryIRSProfile.domain i)≠x)
 (roots: ∀ x∈T,((spatialContent D).map ι).eval x=0):
 T.card<=D.W_F-wY+1-fitLoad D:=by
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
 (planeIndices S).filter (fun i=> 2<=D.k i)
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
 (X-C x)^3∣op a κ (M*(b*R^2+c*δ^2))/\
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
 (∑ i,((if i∈G then 4 else 0)+(if 3<=k i then 3 else 0)))=
  4*G.card+3*(Finset.univ.filter fun i=> 3<=k i).card:=by
 have ge:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
 rw[Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,ge,
  Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul]
 ring
theorem uCcx {D:ubN} (S:ubh D)
 (budget:2*(D.gj 2).natDegree+
  (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree <
   4*(ueL S).card+3*D.n3):
 ∃ κ:K[X],κ.natDegree<=0/\hasseDeriv 2 Ndom=κ*Ndom.derivative/\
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
 let w (i:I):=(if i∈G then 4 else 0)+(if 3<=D.k i then 3 else 0)
 have dv (i:I) (_:i∈(Finset.univ:Finset I)):
  (X-C (BinaryIRSProfile.domain i))^(w i)∣P:=by
  have rb:=uDGg D i
  have md:=ujA.ul2 (D:=D) i
  by_cases three:3<=D.k i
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
abbrev un4:=@ubx.un4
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
theorem uAXM {w xWt yWt d q T:ℕ} (hw:1< w) (hXY:xWt<=yWt)
 (cap:q*(yWt/(w-1))<=T+1):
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
private theorem globalCost69_0:udw wY W s=30482182868285/\gMoment wY W s=0x25507b175257d0:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem globalCost69_1:udw wY (W-5242874) (s-1)=29970433139990/\gMoment wY (W-5242874) (s-1)=0x247a367352da44:=by
 rw[fmE_eq,fmG_eq];decide +kernel
private theorem unE:rankKerD m s=13905115/\localMoment m s=3875864580:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u7i:rankKerD (m-0) (s-1)=13855870/\localMoment (m-0) (s-1)=3856280260:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem u7j:rankKerD (m-1) (s-1)=13752115/\localMoment (m-1) (s-1)=3818674015:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem ump:rankKerD (m-2) (s-1)=13648779/\localMoment (m-2) (s-1)=3781318332:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem umL:rankKerD (m-3) (s-1)=13545862/\localMoment (m-3) (s-1)=3744212373:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uCTZ {q k:ℕ} (hq:q=1\/q=2) (hk:k<=3):
 localSize (m-3) (s-1) q (delay q)<=localSize (m-k) (s-1) q (delay q):=by
 rcases hq with rfl | rfl<;>interval_cases k<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2] <;> decide +kernel
private def surplus (q H:ℕ):ℤ:=
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-minWF) (s-1) q (delay q)
  - (N:ℤ)*(localSize m s q (H+delay q)-localSize (m-3) (s-1) q (delay q))
private theorem scalar {q H:ℕ} (hq:q=1\/q=2) (hH:124*q+1<=H):0< surplus q H:=by
 have start:0< surplus q (124*q+1):=by
  unfold surplus minWF
  change 0<sourceSize wY W s q (124*q+1+delay q)-sourceSize wY (W-5242874) (s-1) q (delay q)-(N:ℤ)*(localSize m s q (124*q+1+delay q)-localSize (m-3) (s-1) q (delay q))
  simp only[sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,globalCost69_1.1,globalCost69_1.2,unE.1,unE.2,umL.1,umL.2]
  rcases hq with rfl | rfl<;>decide +kernel
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have slope_nonneg:0<=slope:=by dsimp only[slope];rw[globalCost69_0.1,unE.1];decide +kernel
 have step:surplus q H=surplus q (124*q+1)+slope*((H:ℤ)-(124*q+1:ℕ)):=by
  unfold surplus slope sourceSize localSize
  push_cast
  ring
 rw[step]
 have h:(0:ℤ)<=(H:ℤ)-(124*q+1:ℕ):=sub_nonneg.mpr (by exact_mod_cast hH)
 exact add_pos_of_pos_of_nonneg start (mul_nonneg slope_nonneg h)
private theorem uCPU {q H WF:ℕ} (hq:q=1\/q=2) (high:124*q+1<=H)
 (wf:minWF<=WF) (k:I->ℕ) (hk: ∀ i,k i<=3):
 (∑ i,(localSize (mult m 0 (k i)) s q (H+delay q) -
  localSize (mult m 0 (k i)-k i) (s-1) q (H+delay q-H))) <
 sourceSize wY W s q (H+delay q)-sourceSize wY (W-WF) (s-1) q (H+delay q-H):=by
 have ht:H+delay q-H=delay q:=by omega
 have hm (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[ht,hm]
 have fcap:q*((W-minWF)/(wY-1))<=delay q+1:=by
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
 have low (i:I) (_:i∈S):(-1:ℤ)<=charge (k i):=by unfold charge;omega
 have high (i:I) (_:i∈S):charge (k i)<=(5:ℤ):=by unfold charge;omega
 have a:=Finset.sum_le_sum low
 have b:=Finset.sum_le_sum high
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have count:S.card<=N:=card ▸ Finset.card_le_univ S
 simp only[Finset.sum_const,nsmul_eq_mul] at a b
 omega
private theorem uARk {q:ℕ} (hq:q=1\/q=2):
 max (seedCap q:ℚ) (u1T.uhQ q B (seedCap q))<=
  if q=1 then 0x29a2241af62c0000 else 0x29a2241af62c0000:=by
 rcases hq with rfl | rfl<;>decide +kernel
attribute [local irreducible] Polynomial.resultant in
private theorem uAlJ {L:Type} [Field L] [CharP L 2]
 (F G:ContactPoly (Polynomial L)) (d q H U D:ℕ)
 (hf:mixed q F<=H) (hg:mixed q G<=H+D) (hu:H<=U) (j a:ℕ):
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
private theorem uApH {u₀ u₁:I->K} {q:ℕ} (qpos:1<=q)
 (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902)
 (μ σ weight delayCap wfCap:ℕ) (hi:f.WF<=wfCap) (hs:1<=σ)
 (wc:q*(weight/(wY-1))<=delayCap+1) (mc:q*(σ+2*μ)<=delayCap+1)
 (load:(weight:ℤ)<2*(μ:ℤ)*A)
 (budget:let H:=mixed q f.F
  (∑ i,(localSize (mult μ 0 (f.k i)) σ q (H+delayCap) -
   localSize (mult μ 0 (f.k i)-f.k i) (σ-1) q (H+delayCap-H))) <
  sourceSize wY weight σ q (H+delayCap)-sourceSize wY (weight-f.WF) (σ-1) q (H+delayCap-H))
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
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
 have ht:H<=T:=Nat.le_add_right _ _
 have tsub:T-H=delayCap:=by omega
 have capW:q*(weight/(wY-1))<=T-H+1:=by rwa [tsub]
 have capM i:q*(σ+2*mult μ 0 (f.k i))<=T-H+1:=by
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
 (lo:5242874<=f.WF) (hi:f.WF<=5872020) (high:124*q+1<=mixed q f.F)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
 (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
 (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
 S.card<0x29a5b1999af28000:=by
 have qpos:1<=q:=by clear * - hq;omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget:=uCPU hq high lo f.k hk
 have wc:q*(W/(wY-1))<=delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<=delay q+1:=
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
private def umX (q:ℕ):ℤ:=if q=1 then 49858906 else 99614895
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
private theorem uAmH {q H:ℕ} (v₀ w₀ h₀:ℕ) (r₀:ℤ) (start:0<bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*umX q)
 (hq:q=1\/q=2) (high:(h₀*q+1)<=H):
 0< bandSurplus v₀ w₀ q H+(r₀:ℤ)*umX q:=by
 let slope:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have nonnegative:0<=slope:=by dsimp only[slope];rw[globalCost69_0.1,unE.1];decide +kernel
 have changeH:bandSurplus v₀ w₀ q H+(r₀:ℤ)*umX q=bandSurplus v₀ w₀ q ((h₀*q+1))+(r₀:ℤ)*umX q+slope*((H:ℤ)-((h₀*q+1):ℕ)):=by
  unfold bandSurplus slope sourceSize localSize
  push_cast
  ring
 rw[changeH]
 exact add_pos_of_pos_of_nonneg start
  (mul_nonneg nonnegative (sub_nonneg.mpr (by exact_mod_cast high)))
private theorem uAh3 {q j:ℕ} (hq:q=1\/q=2) (hj:j<=3):
 localSize (m-2) (s-1) q (delay q)-localSize (m-j) (s-1) q (delay q)<=
  (if j=3 then umX q else 0)
  - (if j=0 then 2*umX q else 0)-(if j=1 then umX q else 0):=by
 rcases hq with rfl|rfl<;>interval_cases j<;>
  simp only[localSize,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2] <;> decide +kernel
private theorem uw2 {q H WF:ℕ} (r₀:ℤ) (w₀:ℕ)
 (start:0<bandSurplus 0 w₀ q (40*q+1)+(r₀:ℤ)*umX q)
 (hq:q=1\/q=2) (high:40*q+1<=H) (wf:w₀<=WF) (k:I->ℕ) (hk:∀ i,k i<=3)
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
 have bound:(∑ i:I,(localSize m s q (H+delay q)-localSize (m-k i) (s-1) q (delay q)))<=
  (N:ℤ)*a-(r₀:ℤ)*c:=by
  linarith only[total,rpay]
 have fcap:q*((W-w₀)/(wY-1))<=delay q+1:=
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W w₀))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
 have cofactor:=uAXM (w:=wY) (xWt:=W-WF) (yWt:=W-w₀) (d:=s-1) (q:=q) (T:=delay q)
  (by decide) (Nat.sub_le_sub_left wf W) fcap
 have surplus:=uAmH 0 w₀ 40 r₀ start hq high
 unfold bandSurplus at surplus
 dsimp only[a,c] at bound
 push_cast at surplus
 linarith only[bound,cofactor,surplus]
private def credit (q:ℕ):ℤ:=if q=1 then 0x357a3b936a794e else 0x6ad8078cd7d822
private theorem credit_eq {q:ℕ} (hq:q=1\/q=2):
 sourceSize wY W s q (40*q+1+delay q)-
  (N:ℤ)*(localSize m s q (40*q+1+delay q)-localSize (m-2) (s-1) q (delay q))=credit q:=by
 simp only[sourceSize,localSize,globalCost69_0.1,globalCost69_0.2,unE.1,unE.2,ump.1,ump.2]
 rcases hq with rfl|rfl<;>decide +kernel
private def margin (l q:ℕ) (r:ℤ):ℤ:=
 credit q-((fmE wY (W-l) (s-1):ℤ)*(delay q+1)-(q:ℤ)*fmG wY (W-l) (s-1))+r*umX q
private def Bands (a b:ℕ):Prop:=
 ∀ x:ℕ,a<=x->x<=b->∃ (l:ℕ) (r:ℤ),l<=x/\2*r+(x:ℤ)<=235920+5242874+1/\
  ∀ q:ℕ,q=1\/q=2->0<bandSurplus 0 l q (40*q+1)+r*umX q
private theorem oneB {l h:ℕ} (r:ℤ)
 (ok:2*r+(h:ℤ)<=235920+5242874+1/\0<margin l 1 r/\0<margin l 2 r):Bands l h:=by
 intro x hx xh
 obtain ⟨hr,u,v⟩:=ok
 refine ⟨l,r,hx,by omega,?_⟩
 intro q hq
 simp only[bandSurplus,Nat.cast_zero,sub_zero,zero_mul]
 rw[sub_right_comm,credit_eq hq]
 simp only[sourceSize,fmE_eq,fmG_eq]
 rcases hq with rfl|rfl
 ·exact u
 ·exact v
private theorem joinB {l k h:ℕ} (a:Bands l k) (b:Bands (k+1) h):Bands l h:=by
 intro x hx xh
 exact (le_or_gt x k).elim (a x hx) (fun u=>b x u xh)
private theorem b0:Bands 5242874 5247873:=oneB 115461 (by decide +kernel)
private theorem b1:Bands 5247874 5252873:=oneB 112961 (by decide +kernel)
private theorem b2:Bands 5252874 5257873:=oneB 110461 (by decide +kernel)
private theorem b3:Bands 5257874 5262873:=oneB 107961 (by decide +kernel)
private theorem b4:Bands 5262874 5267873:=oneB 105461 (by decide +kernel)
private theorem b5:Bands 5267874 5272873:=oneB 102961 (by decide +kernel)
private theorem b6:Bands 5272874 5277873:=oneB 100461 (by decide +kernel)
private theorem b7:Bands 5277874 5282873:=oneB 97961 (by decide +kernel)
private theorem b8:Bands 5282874 5287873:=oneB 95461 (by decide +kernel)
private theorem b9:Bands 5287874 5292873:=oneB 92961 (by decide +kernel)
private theorem b10:Bands 5292874 5297873:=oneB 90461 (by decide +kernel)
private theorem b11:Bands 5297874 5302873:=oneB 87961 (by decide +kernel)
private theorem b12:Bands 5302874 5307873:=oneB 85461 (by decide +kernel)
private theorem b13:Bands 5307874 5312873:=oneB 82961 (by decide +kernel)
private theorem b14:Bands 5312874 5317873:=oneB 80461 (by decide +kernel)
private theorem b15:Bands 5317874 5322873:=oneB 77961 (by decide +kernel)
private theorem b16:Bands 5322874 5327873:=oneB 75461 (by decide +kernel)
private theorem b17:Bands 5327874 5332873:=oneB 72961 (by decide +kernel)
private theorem b18:Bands 5332874 5337873:=oneB 70461 (by decide +kernel)
private theorem b19:Bands 5337874 5342873:=oneB 67961 (by decide +kernel)
private theorem b20:Bands 5342874 5347873:=oneB 65461 (by decide +kernel)
private theorem b21:Bands 5347874 5352873:=oneB 62961 (by decide +kernel)
private theorem b22:Bands 5352874 5357873:=oneB 60461 (by decide +kernel)
private theorem b23:Bands 5357874 5362873:=oneB 57961 (by decide +kernel)
private theorem b24:Bands 5362874 5367873:=oneB 55461 (by decide +kernel)
private theorem b25:Bands 5367874 5372873:=oneB 52961 (by decide +kernel)
private theorem b26:Bands 5372874 5377873:=oneB 50461 (by decide +kernel)
private theorem b27:Bands 5377874 5382873:=oneB 47961 (by decide +kernel)
private theorem b28:Bands 5382874 5387873:=oneB 45461 (by decide +kernel)
private theorem b29:Bands 5387874 5392873:=oneB 42961 (by decide +kernel)
private theorem b30:Bands 5392874 5397873:=oneB 40461 (by decide +kernel)
private theorem b31:Bands 5397874 5402873:=oneB 37961 (by decide +kernel)
private theorem b32:Bands 5402874 5407873:=oneB 35461 (by decide +kernel)
private theorem b33:Bands 5407874 5412873:=oneB 32961 (by decide +kernel)
private theorem b34:Bands 5412874 5417873:=oneB 30461 (by decide +kernel)
private theorem b35:Bands 5417874 5422873:=oneB 27961 (by decide +kernel)
private theorem b36:Bands 5422874 5427873:=oneB 25461 (by decide +kernel)
private theorem b37:Bands 5427874 5432873:=oneB 22961 (by decide +kernel)
private theorem b38:Bands 5432874 5437873:=oneB 20461 (by decide +kernel)
private theorem b39:Bands 5437874 5442873:=oneB 17961 (by decide +kernel)
private theorem b40:Bands 5442874 5447873:=oneB 15461 (by decide +kernel)
private theorem b41:Bands 5447874 5452873:=oneB 12961 (by decide +kernel)
private theorem b42:Bands 5452874 5457873:=oneB 10461 (by decide +kernel)
private theorem b43:Bands 5457874 5462873:=oneB 7961 (by decide +kernel)
private theorem b44:Bands 5462874 5467873:=oneB 5461 (by decide +kernel)
private theorem b45:Bands 5467874 5472873:=oneB 2961 (by decide +kernel)
private theorem b46:Bands 5472874 5477873:=oneB 461 (by decide +kernel)
private theorem b47:Bands 5477874 5482873:=oneB (-2039) (by decide +kernel)
private theorem b48:Bands 5482874 5487873:=oneB (-4539) (by decide +kernel)
private theorem b49:Bands 5487874 5492873:=oneB (-7039) (by decide +kernel)
private theorem b50:Bands 5492874 5497873:=oneB (-9539) (by decide +kernel)
private theorem b51:Bands 5497874 5502873:=oneB (-12039) (by decide +kernel)
private theorem b52:Bands 5502874 5507873:=oneB (-14539) (by decide +kernel)
private theorem b53:Bands 5507874 5512873:=oneB (-17039) (by decide +kernel)
private theorem b54:Bands 5512874 5517873:=oneB (-19539) (by decide +kernel)
private theorem b55:Bands 5517874 5522873:=oneB (-22039) (by decide +kernel)
private theorem b56:Bands 5522874 5527873:=oneB (-24539) (by decide +kernel)
private theorem b57:Bands 5527874 5532873:=oneB (-27039) (by decide +kernel)
private theorem b58:Bands 5532874 5537873:=oneB (-29539) (by decide +kernel)
private theorem b59:Bands 5537874 5542873:=oneB (-32039) (by decide +kernel)
private theorem b60:Bands 5542874 5547873:=oneB (-34539) (by decide +kernel)
private theorem b61:Bands 5547874 5552873:=oneB (-37039) (by decide +kernel)
private theorem b62:Bands 5552874 5557873:=oneB (-39539) (by decide +kernel)
private theorem b63:Bands 5557874 5562873:=oneB (-42039) (by decide +kernel)
private theorem b64:Bands 5562874 5567873:=oneB (-44539) (by decide +kernel)
private theorem b65:Bands 5567874 5572873:=oneB (-47039) (by decide +kernel)
private theorem b66:Bands 5572874 5577873:=oneB (-49539) (by decide +kernel)
private theorem b67:Bands 5577874 5582873:=oneB (-52039) (by decide +kernel)
private theorem b68:Bands 5582874 5587873:=oneB (-54539) (by decide +kernel)
private theorem b69:Bands 5587874 5592873:=oneB (-57039) (by decide +kernel)
private theorem b70:Bands 5592874 5597873:=oneB (-59539) (by decide +kernel)
private theorem b71:Bands 5597874 5602873:=oneB (-62039) (by decide +kernel)
private theorem b72:Bands 5602874 5607873:=oneB (-64539) (by decide +kernel)
private theorem b73:Bands 5607874 5612873:=oneB (-67039) (by decide +kernel)
private theorem b74:Bands 5612874 5617873:=oneB (-69539) (by decide +kernel)
private theorem b75:Bands 5617874 5622873:=oneB (-72039) (by decide +kernel)
private theorem b76:Bands 5622874 5627873:=oneB (-74539) (by decide +kernel)
private theorem b77:Bands 5627874 5632873:=oneB (-77039) (by decide +kernel)
private theorem b78:Bands 5632874 5637873:=oneB (-79539) (by decide +kernel)
private theorem b79:Bands 5637874 5642873:=oneB (-82039) (by decide +kernel)
private theorem b80:Bands 5642874 5647873:=oneB (-84539) (by decide +kernel)
private theorem b81:Bands 5647874 5652873:=oneB (-87039) (by decide +kernel)
private theorem b82:Bands 5652874 5657873:=oneB (-89539) (by decide +kernel)
private theorem b83:Bands 5657874 5662873:=oneB (-92039) (by decide +kernel)
private theorem b84:Bands 5662874 5667873:=oneB (-94539) (by decide +kernel)
private theorem b85:Bands 5667874 5672873:=oneB (-97039) (by decide +kernel)
private theorem b86:Bands 5672874 5677873:=oneB (-99539) (by decide +kernel)
private theorem b87:Bands 5677874 5682873:=oneB (-102039) (by decide +kernel)
private theorem b88:Bands 5682874 5687873:=oneB (-104539) (by decide +kernel)
private theorem b89:Bands 5687874 5692873:=oneB (-107039) (by decide +kernel)
private theorem b90:Bands 5692874 5697873:=oneB (-109539) (by decide +kernel)
private theorem b91:Bands 5697874 5702873:=oneB (-112039) (by decide +kernel)
private theorem b92:Bands 5702874 5707873:=oneB (-114539) (by decide +kernel)
private theorem b93:Bands 5707874 5712873:=oneB (-117039) (by decide +kernel)
private theorem b94:Bands 5712874 5717873:=oneB (-119539) (by decide +kernel)
private theorem b95:Bands 5717874 5722873:=oneB (-122039) (by decide +kernel)
private theorem b96:Bands 5722874 5727873:=oneB (-124539) (by decide +kernel)
private theorem b97:Bands 5727874 5732873:=oneB (-127039) (by decide +kernel)
private theorem b98:Bands 5732874 5737873:=oneB (-129539) (by decide +kernel)
private theorem b99:Bands 5737874 5742873:=oneB (-132039) (by decide +kernel)
private theorem b100:Bands 5742874 5747873:=oneB (-134539) (by decide +kernel)
private theorem b101:Bands 5747874 5752873:=oneB (-137039) (by decide +kernel)
private theorem b102:Bands 5752874 5757873:=oneB (-139539) (by decide +kernel)
private theorem b103:Bands 5757874 5762873:=oneB (-142039) (by decide +kernel)
private theorem b104:Bands 5762874 5767873:=oneB (-144539) (by decide +kernel)
private theorem b105:Bands 5767874 5772873:=oneB (-147039) (by decide +kernel)
private theorem b106:Bands 5772874 5777873:=oneB (-149539) (by decide +kernel)
private theorem b107:Bands 5777874 5782873:=oneB (-152039) (by decide +kernel)
private theorem b108:Bands 5782874 5787873:=oneB (-154539) (by decide +kernel)
private theorem b109:Bands 5787874 5792873:=oneB (-157039) (by decide +kernel)
private theorem b110:Bands 5792874 5797873:=oneB (-159539) (by decide +kernel)
private theorem b111:Bands 5797874 5802873:=oneB (-162039) (by decide +kernel)
private theorem b112:Bands 5802874 5807873:=oneB (-164539) (by decide +kernel)
private theorem b113:Bands 5807874 5812873:=oneB (-167039) (by decide +kernel)
private theorem b114:Bands 5812874 5817873:=oneB (-169539) (by decide +kernel)
private theorem b115:Bands 5817874 5822873:=oneB (-172039) (by decide +kernel)
private theorem b116:Bands 5822874 5827873:=oneB (-174539) (by decide +kernel)
private theorem b117:Bands 5827874 5832873:=oneB (-177039) (by decide +kernel)
private theorem b118:Bands 5832874 5837873:=oneB (-179539) (by decide +kernel)
private theorem b119:Bands 5837874 5842873:=oneB (-182039) (by decide +kernel)
private theorem b120:Bands 5842874 5847873:=oneB (-184539) (by decide +kernel)
private theorem b121:Bands 5847874 5852873:=oneB (-187039) (by decide +kernel)
private theorem b122:Bands 5852874 5857873:=oneB (-189539) (by decide +kernel)
private theorem b123:Bands 5857874 5862873:=oneB (-192039) (by decide +kernel)
private theorem b124:Bands 5862874 5867873:=oneB (-194539) (by decide +kernel)
private theorem b125:Bands 5867874 5872020:=oneB (-196613) (by decide +kernel)
private theorem allBands:Bands 5242874 5872020:=
 joinB (joinB (joinB (joinB (joinB (joinB b0 (joinB b1 b2)) (joinB (joinB b3 b4) (joinB b5 b6))) (joinB (joinB (joinB b7 b8) (joinB b9 b10)) (joinB (joinB b11 b12) (joinB b13 b14))))
 (joinB (joinB (joinB (joinB b15 b16) (joinB b17 b18)) (joinB (joinB b19 b20) (joinB b21 b22)))
 (joinB (joinB (joinB b23 b24) (joinB b25 b26)) (joinB (joinB b27 b28) (joinB b29 b30)))))
 (joinB (joinB (joinB (joinB (joinB b31 b32) (joinB b33 b34)) (joinB (joinB b35 b36) (joinB b37 b38)))
 (joinB (joinB (joinB b39 b40) (joinB b41 b42)) (joinB (joinB b43 b44) (joinB b45 b46))))
 (joinB (joinB (joinB (joinB b47 b48) (joinB b49 b50)) (joinB (joinB b51 b52) (joinB b53 b54)))
 (joinB (joinB (joinB b55 b56) (joinB b57 b58)) (joinB (joinB b59 b60) (joinB b61 b62))))))
 (joinB (joinB (joinB (joinB (joinB b63 (joinB b64 b65)) (joinB (joinB b66 b67) (joinB b68 b69))) (joinB (joinB (joinB b70 b71) (joinB b72 b73)) (joinB (joinB b74 b75) (joinB b76 b77))))
 (joinB (joinB (joinB (joinB b78 b79) (joinB b80 b81)) (joinB (joinB b82 b83) (joinB b84 b85)))
 (joinB (joinB (joinB b86 b87) (joinB b88 b89)) (joinB (joinB b90 b91) (joinB b92 b93)))))
 (joinB (joinB (joinB (joinB (joinB b94 b95) (joinB b96 b97)) (joinB (joinB b98 b99) (joinB b100 b101)))
 (joinB (joinB (joinB b102 b103) (joinB b104 b105)) (joinB (joinB b106 b107) (joinB b108 b109))))
 (joinB (joinB (joinB (joinB b110 b111) (joinB b112 b113)) (joinB (joinB b114 b115) (joinB b116 b117)))
 (joinB (joinB (joinB b118 b119) (joinB b120 b121)) (joinB (joinB b122 b123) (joinB b124 b125))))))
theorem uCNs {u₀ u₁:I->K} {q:ℕ}
 (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (seed:wYZ q f.F<=1902)
 (lo:5242874<=f.WF) (hi:f.WF<=5872020) (high:(40*q+1)<=mixed q f.F)
 (short:235920+2*(Finset.univ.filter fun i=> f.k i=3).card<=f.WF-5242874+4*(Finset.univ.filter fun i=> f.k i=0).card+
  2*(Finset.univ.filter fun i=> f.k i=1).card)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
 (agree: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
 (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
 (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
 S.card<0x29a5b1999af28000:=by
 have qpos:1<=q:=by omega
 have hk i:=BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have budget :
  (∑ i,(localSize (mult m 0 (f.k i)) s q (mixed q f.F+delay q)-
   localSize (mult m 0 (f.k i)-f.k i) (s-1) q (mixed q f.F+delay q-mixed q f.F)))<
   sourceSize wY W s q (mixed q f.F+delay q)-sourceSize wY (W-f.WF) (s-1) q (mixed q f.F+delay q-mixed q f.F):=by
  obtain ⟨l,r,wl,hr,start⟩:=allBands f.WF lo hi
  exact uw2 r l (start q hq) hq high wl f.k hk (by omega)
 have wc:q*(W/(wY-1))<=delay q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<=delay q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply (Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (uApG hq)
 refine le_trans ?_ (uARk hq)
 exact uApH qpos f seed m s W (delay q) maxWF hi (by decide) wc mc
  (by decide +kernel) budget S P Az deg many agree onF bad
end ProximityPrize.SubmissionBinaryLower.uAYd
end
