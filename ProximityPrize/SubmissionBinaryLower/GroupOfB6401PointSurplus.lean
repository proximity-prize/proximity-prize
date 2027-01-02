import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
import ProximityPrize.SubmissionBinaryLower.B6401SmallAlg
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 1600000
namespace ProximityPrize.SubmissionBinaryLower
namespace u9M
open Polynomial ubl ubi ubw
open ucq
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
lemma u9F(wY s:ℕ)(g:2<=wY):udw wY 0 s=1:=by
 unfold udw
 rw[Finset.sum_eq_single 0]
 ·rw[Finset.sum_eq_single 0]
  ·simp
  ·intro r f a
   have b:r=1:=by have:=Finset.mem_range.mp f;omega
   subst b;simp only[zero_mul,one_mul,zero_add]
   split_ifs with d e
   ·omega
   ·rfl
   ·rfl
  ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
 ·intro k j a
  apply Finset.sum_eq_zero;intro r _
  have c:0<k*(wY-1)+r*wY:=by
   have:0<k*(wY-1):=Nat.mul_pos (Nat.pos_of_ne_zero a) (by omega)
   omega
  dsimp only
  split_ifs with d e
  ·omega
  ·rfl
  ·rfl
 ·intro h;exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h
lemma bNf(wY s:ℕ)(c:0<wY){d e:ℕ}(h:d<=e):
  udw wY d s<=udw wY e s:=by
 rw[<- u6Q wY d s c,<- u6Q wY e s c]
 apply Finset.card_le_card
 intro⟨k,r,b,a⟩ he
 have f:=(uew wY d s c k r b a).mp he
 exact(uew wY e s c k r b a).mpr ⟨f.1,f.2.1,f.2.2.trans h⟩
lemma fwU(wY W s:ℕ)(d:0<wY):
  yWeightSum wY W s<=(udw wY W s-1)*(W/wY):=by
 unfold yWeightSum
 have c:(0,0,0,0)∈ulV wY W s:=
  (uew wY W s d 0 0 0 0).mpr ⟨by omega,by omega,by simp⟩
 rw[<- Finset.add_sum_erase _ _ c]
 simp only[Nat.mul_zero,Nat.add_zero,zero_add]
 calc
  ∑ e∈(ulV wY W s).erase (0,0,0,0),(2*e.2.2.1+e.2.1)
   <= ∑ _e∈(ulV wY W s).erase (0,0,0,0),(W/wY):=by
    apply Finset.sum_le_sum;intro⟨k,r,b,a⟩ he
    have g:=(uew wY W s d k r b a).mp (Finset.mem_of_mem_erase he)
    have f:(2*b+r)*wY<=W:=by nlinarith [g.2.2]
    exact(Nat.le_div_iff_mul_le d).mpr f
  _=((ulV wY W s).erase (0,0,0,0)).card*(W/wY):=by
    rw[Finset.sum_const,smul_eq_mul]
  _=(udw wY W s-1)*(W/wY):=by
    rw[Finset.card_erase_of_mem c,u6Q wY W s d]
lemma fqV{F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F)(y:ι->Polynomial F){dy wY W_F d D_ZF m s W D_Z':ℕ}
  (xb:2<=wY)(hd:d<=s)(hW:W<W_F)(xt:D_ZF<=D_Z')
  (wi:dy*(W/wY)<=D_Z')
  (hy:∀ i,(y i).natDegree<=dy)
  (f:KerDIdx wY W_F d->Polynomial F)
  (ww:wYZ dy (∑ e:KerDIdx wY W_F d,cC (f e)*ucS e.1)<=D_ZF)
  (wU:(∑ e:KerDIdx wY W_F d,cC (f e)*ucS e.1)≠0)
  (wt:wdeg wY (∑ e:KerDIdx wY W_F d,cC (f e)*ucS e.1)=W_F)
  (k:ι->ℕ)
  (N:∀ i,
   let Fi:= ∑ e:KerDIdx wY W_F d,locC (f e)*udF (C (x i)) (y i) e.1
   k i<=m/\(k i < m->twOrdGE Fi (k i)/\∃ p q,p+q=k i/\acO Fi p q≠0))
  (wg:
   Fintype.card ι*rankKerD m s*(D_Z'+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(D_Z'+1) +
   (∑ i:ι,rankKerD (m-k i) (s-d))*(D_Z'-D_ZF+1)):
  ∃ G:ContactPoly (Polynomial F),
   G≠0/\contactDeriv G=0/\G.natDegree<=s/\wdeg wY G<=W /\
   wYZ dy G<=D_Z' /\
   (∀ I M K,(((G.coeff I).coeff M).coeff K).natDegree<=D_Z') /\
   (¬ ∃ Q':ContactPoly (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
    (∑ e:KerDIdx wY W_F d,cC (f e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q') /\
   (∀ (A:ℕ),W<2*A*m -> ∀ (z:F)(P:Polynomial F),
    P.natDegree<=wY ->
    ∀ (Az:Finset ι),A<=Az.card ->
    (∀ i∈Az,P.eval (x i)=(y i).eval z) ->
    evalContact (ubu (∑ e:KerDIdx wY W_F d,cC (f e)*ucS e.1) z) P=0 ->
    evalContact (ubu G z) P=0) /\
   (∃ (g_coord:KerDIdx wY W s->Polynomial F)
     (v_coord:∀ i:ι,IL (m-k i) (s-d)->Polynomial F),
    G = ∑ e:KerDIdx wY W s,cC (g_coord e)*ucS e.1 /\
    ∀ i:ι,twOrdGE
     ((∑ e:KerDIdx wY W s,locC (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ w:KerDIdx wY W_F d,locC (f w)*udF (C (x i)) (y i) w.1) *
      (∑ b:IL (m-k i) (s-d),locC (v_coord i b)*SI b.1)) m):=by
 classical
 have R:1<=wY:=by omega
 have n:0<wY:=by omega
 let D:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W_F d,cC (f e)*ucS e.1
 let xg:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let v:ContactPoly (Polynomial F) →+* ContactPoly (RatFunc F):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom xg))
 let wr (e:KerDIdx wY W s):ℕ:=D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have wb:∀ e:KerDIdx wY W s,dy*(2*e.1.2.2.1+e.1.2.1)<=dy*(W/wY):=by
  intro⟨⟨I,r,b,a⟩,he⟩
  have O:=(uew wY W s n I r b a).mp he
  have h1:(2*b+r)*wY<=W:=by nlinarith [O.2.2]
  exact Nat.mul_le_mul_left dy ((Nat.le_div_iff_mul_le n).mpr h1)
 let wh:=Σ e:KerDIdx wY W s,Fin (wr e)
 let wP:=(Σ i:ι,IL (m-k i) (s-d))×Fin (D_Z'-D_ZF+1)
 let J:=wh ⊕ wP
 let S:=ι×IL m s×Fin (D_Z'+1)
 let g (u:J->F)(e:KerDIdx wY W s):Polynomial F:=
  ∑ t:Fin (wr e),Polynomial.C (u (Sum.inl ⟨e,t⟩))*(Polynomial.X:Polynomial F)^t.val
 let l (u:J->F)(i:ι)(b:IL (m-k i) (s-d)):Polynomial F:=
  ∑ t:Fin (D_Z'-D_ZF+1),Polynomial.C (u (Sum.inr (⟨i,b⟩,t)))*(Polynomial.X:Polynomial F)^t.val
 let L:(J->F)→ₗ[F] (S->F):=
  {toFun:=fun u j =>
    let(i,o,t):=j
    ((∑ e:KerDIdx wY W s,g u e*ugP m s (C (x i)) (y i) e.1 o) -
     (∑ b:IL (m-k i) (s-d),l u i b*uhA (C (x i)) (y i) f b.1 o)).coeff t.val
   map_add':=by
    intro u1 u2;funext ⟨i,o,t⟩
    have hg:∀ e,g (u1+u2) e=g u1 e+g u2 e:=fun e=>by
     dsimp[g];simp[add_mul,Finset.sum_add_distrib]
    have hv:∀ b,l (u1+u2) i b=l u1 i b+l u2 i b:=fun b=>by
     dsimp[l];simp[add_mul,Finset.sum_add_distrib]
    simp only[hg,hv,add_mul,Finset.sum_add_distrib,coeff_sub,coeff_add,Pi.add_apply];ring
   map_smul':=by
    intro a u;funext ⟨i,o,t⟩
    have hg:∀ e,g (a • u) e=C a*g u e:=fun e=>by
     dsimp[g];simp[Finset.mul_sum,mul_assoc]
    have hv:∀ b,l (a • u) i b=C a*l u i b:=fun b=>by
     dsimp[l];simp[Finset.mul_sum,mul_assoc]
    simp only[hg,hv,mul_assoc,<- Finset.mul_sum,<- mul_sub,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply]}
 have wG:Fintype.card S<Fintype.card J:=by
  have wN:W-W_F=0:=by omega
  rw[wN,u9F wY (s-d) xb] at wg
  have xe:1<=udw wY W s:=by
   have:=bNf wY s n (Nat.zero_le W)
   rwa [u9F wY s xb] at this
  have xc:Fintype.card wh+dy*yWeightSum wY W s=udw wY W s*(D_Z'+1):=by
   have h1:Fintype.card wh = ∑ e:KerDIdx wY W s,(D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1)):=by
    simp only[wh,Fintype.card_sigma,Fintype.card_fin,wr]
   have h2:dy*yWeightSum wY W s = ∑ e:KerDIdx wY W s,dy*(2*e.1.2.2.1+e.1.2.1):=by
    unfold yWeightSum;rw[Finset.mul_sum]
    symm
    exact Finset.sum_attach (ulV wY W s) (fun e=>dy*(2*e.2.2.1+e.2.1))
   rw[h1,h2,<- Finset.sum_add_distrib]
   have wO:∀ e:KerDIdx wY W s,
     (D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1))+dy*(2*e.1.2.2.1+e.1.2.1)=D_Z'+1:=by
    intro e;have:=(wb e).trans wi;omega
   simp_rw[wO,Finset.sum_const,Finset.card_univ,smul_eq_mul,u3u wY W s n]
  have xf:dy*yWeightSum wY W s<=dy*(udw wY W s-1)*(W/wY):=by
   have:=Nat.mul_le_mul_left dy (fwU wY W s n)
   calc
    dy*yWeightSum wY W s<=dy*((udw wY W s-1)*(W/wY)):=this
    _=dy*(udw wY W s-1)*(W/wY):=by ring
  have xd:(udw wY W s-1)*(D_Z'+1) <=
    Fintype.card wh+dy*(udw wY W s-1)*(W/wY):=by
   have h1:(udw wY W s-1)*(D_Z'+1)<=udw wY W s*(D_Z'+1):=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
   omega
  simp only[J,wP,S,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,
   Fintype.card_fin,u3v]
  have hJ:Fintype.card ι*(rankKerD m s*(D_Z'+1))=Fintype.card ι*rankKerD m s*(D_Z'+1):=by ring
  omega
 obtain⟨u,hu_ne,hLu⟩:=cLo L wG
 let G:ContactPoly (Polynomial F):= ∑ e:KerDIdx wY W s,cC (g u e)*ucS e.1
 have wc:∀ e:KerDIdx wY W s,(g u e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D_Z':=by
  intro e
  have xn:=(wb e).trans wi
  have w1:(g u e).natDegree<=D_Z'-dy*(2*e.1.2.2.1+e.1.2.1):=by
   dsimp[g]
   refine(natDegree_sum_le _ _).trans (Finset.sup_le fun t _ => ?_)
   have ht:=t.isLt;dsimp[wr] at ht
   exact(natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega
 have wa:=cLd n f ww
 have H:∀ i:ι,
   twOrdGE ((∑ e:KerDIdx wY W s,locC (g u e)*udF (C (x i)) (y i) e.1) -
    (∑ w:KerDIdx wY W_F d,locC (f w)*udF (C (x i)) (y i) w.1) *
    (∑ b:IL (m-k i) (s-d),locC (l u i b)*SI b.1)) m:=by
  intro i
  have wf:∀ o:IL m s,
    (∑ e:KerDIdx wY W s,g u e*ugP m s (C (x i)) (y i) e.1 o) -
    (∑ b:IL (m-k i) (s-d),l u i b*uhA (C (x i)) (y i) f b.1 o)=0:=by
   intro o
   have wI:(∑ e:KerDIdx wY W s,g u e*ugP m s (C (x i)) (y i) e.1 o).natDegree<=D_Z':=by
    refine(natDegree_sum_le _ _).trans (Finset.sup_le fun e _=>natDegree_mul_le.trans ?_)
    have h1:=wc e
    have h2:=egW R (x i) (y i) (hy i) e o
    omega
   have wJ:(∑ b:IL (m-k i) (s-d),
     l u i b*uhA (C (x i)) (y i) f b.1 o).natDegree<=D_Z':=by
    refine(natDegree_sum_le _ _).trans (Finset.sup_le fun b _=>natDegree_mul_le.trans ?_)
    have hv:(l u i b).natDegree<=D_Z'-D_ZF:=
     (natDegree_sum_le _ _).trans (Finset.sup_le fun t _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp t.isLt))
    have xv:=ft3 R (x i) (y i) (hy i) f wa b.1 o
    omega
   have w1:=(natDegree_sub_le _ _).trans (max_le wI wJ)
   ext t;rw[coeff_zero]
   by_cases ht:t<D_Z'+1
   ·exact congrFun hLu (i,o,⟨t,ht⟩)
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h1:twOrdGE ((∑ e:KerDIdx wY W s,locC (g u e)*udF (C (x i)) (y i) e.1) -
    ∑ o:IL m s,locC (∑ e:KerDIdx wY W s,g u e*ugP m s (C (x i)) (y i) e.1 o) *
     SI o.1) m:=by
   have wq:(∑ e:KerDIdx wY W s,locC (g u e)*udF (C (x i)) (y i) e.1) -
     ∑ o:IL m s,locC (∑ e:KerDIdx wY W s,g u e*ugP m s (C (x i)) (y i) e.1 o) *
      SI o.1 =
     ∑ e:KerDIdx wY W s,locC (g u e) *
      (udF (C (x i)) (y i) e.1 -
       ∑ o:IL m s,locC (ugP m s (C (x i)) (y i) e.1 o)*SI o.1):=by
    simp_rw[locC,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial F))]
    apply Finset.sum_congr rfl;intro e _
    have wK:∀ a b c:LocalPoly (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c =>
     eq_sub_of_add_eq (G:=LocalPoly (Polynomial F)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial F))])
    rw[wK];congr 1
    refine(Finset.sum_congr rfl fun o _ => ?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[wq];apply upx;intro e _
   have O:=(uew wY W s n e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I m s (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 O.1 O.2.1)
  have h2:twOrdGE ((∑ w:KerDIdx wY W_F d,locC (f w)*udF (C (x i)) (y i) w.1) *
    (∑ b:IL (m-k i) (s-d),locC (l u i b)*SI b.1) -
    ∑ o:IL m s,locC (∑ b:IL (m-k i) (s-d),
     l u i b*uhA (C (x i)) (y i) f b.1 o)*SI o.1) m:=by
   have wq:(∑ w:KerDIdx wY W_F d,locC (f w)*udF (C (x i)) (y i) w.1) *
     (∑ b:IL (m-k i) (s-d),locC (l u i b)*SI b.1) -
     ∑ o:IL m s,locC (∑ b:IL (m-k i) (s-d),
      l u i b*uhA (C (x i)) (y i) f b.1 o)*SI o.1 =
     ∑ b:IL (m-k i) (s-d),locC (l u i b) *
      ((∑ w:KerDIdx wY W_F d,locC (f w)*udF (C (x i)) (y i) w.1)*SI b.1 -
       ∑ o:IL m s,locC (uhA (C (x i)) (y i) f b.1 o)*SI o.1):=by
    have xh:(∑ w:KerDIdx wY W_F d,locC (f w)*udF (C (x i)) (y i) w.1) *
      (∑ b:IL (m-k i) (s-d),locC (l u i b)*SI b.1) =
      ∑ b:IL (m-k i) (s-d),
       (∑ w:KerDIdx wY W_F d,locC (f w)*udF (C (x i)) (y i) w.1) *
       (locC (l u i b)*SI b.1):=Finset.mul_sum _ _ _
    have xi:(∑ o:IL m s,locC (∑ b:IL (m-k i) (s-d),
       l u i b*uhA (C (x i)) (y i) f b.1 o)*SI o.1) =
      ∑ b:IL (m-k i) (s-d), ∑ o:IL m s,
       locC (l u i b*uhA (C (x i)) (y i) f b.1 o)*SI o.1:=by
     trans∑o:IL m s, ∑ b:IL (m-k i) (s-d),
       locC (l u i b*uhA (C (x i)) (y i) f b.1 o)*SI o.1
     ·apply Finset.sum_congr rfl;intro o _;unfold locC;simp only[map_sum,Finset.sum_mul]
     ·exact Finset.sum_comm
    rw[xh,xi,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial F))]
    apply Finset.sum_congr rfl;intro b _
    have wK:∀ a b' c:LocalPoly (Polynomial F),a*(b'-c)=a*b'-a*c:=fun a b' c =>
     eq_sub_of_add_eq (G:=LocalPoly (Polynomial F)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial F))])
    rw[wK]
    refine congrArg₂ (· - ·) (by rw[<- mul_assoc,mul_comm _ (locC (l u i b)),mul_assoc]) ?_
    refine(Finset.sum_congr rfl fun o _ => ?_).trans (Finset.mul_sum _ _ _).symm
    unfold locC;simp only[map_mul,mul_assoc]
   rw[wq];apply upx;intro b _
   have hb:=((ujg (m-k i) (s-d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
   simpa using ulc (unY _)
    (cMv n hd (C (x i)) (y i) f b.1 hb)
  have wu:(∑ o:IL m s,locC (∑ e:KerDIdx wY W s,
    g u e*ugP m s (C (x i)) (y i) e.1 o)*SI o.1) =
    ∑ o:IL m s,locC (∑ b:IL (m-k i) (s-d),
     l u i b*uhA (C (x i)) (y i) f b.1 o)*SI o.1:=by
   apply Finset.sum_congr rfl;intro o _;rw[sub_eq_zero.mp (wf o)]
  have wH:=uxQ h1 h2
  rwa [wu,sub_sub_sub_cancel_right] at wH
 have wy:G≠0:=by
  intro wW
  have w3:∀ e:KerDIdx wY W s,g u e=0:=by
   intro⟨⟨I,r,b,a⟩,he⟩
   have hr:=((uew wY W s n I r b a).mp he).1
   rcases(show r=0\/r=1 by omega) with rfl | rfl
   ·have h:=congrArg (fun P:ContactPoly (Polynomial F)=>((P.coeff I).coeff (2*b)).coeff (2*a)) wW
    dsimp only[G] at h;rw[uha n,coeff_zero,coeff_zero,coeff_zero] at h
    simpa [he] using h
   ·have h:=congrArg (fun P:ContactPoly (Polynomial F)=>((P.coeff I).coeff (2*b+1)).coeff (2*a)) wW
    dsimp only[G] at h;rw[uha n,coeff_zero,coeff_zero,coeff_zero] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [h1,h2,h3,h4,he] using h
  have xs:∀ i:ι,∀ b:IL (m-k i) (s-d),l u i b=0:=by
   intro i
   by_cases w4:k i < m
   ·have wz:=H i
    simp only[w3,locC,map_zero,zero_mul,Finset.sum_const_zero,zero_sub] at wz
    have w7:twOrdGE ((∑ w:KerDIdx wY W_F d,locC (f w)*udF (C (x i)) (y i) w.1) *
      (∑ b:IL (m-k i) (s-d),locC (l u i b)*SI b.1)) m:=by
     intro p q xr;have:=wz p q xr
     unfold acO at this ⊢;rw[coeff_sub,coeff_sub,coeff_zero,coeff_zero] at this
     exact(sub_eq_zero.mp this).symm
    have wF:twOrdGE (∑ b:IL (m-k i) (s-d),locC (l u i b)*SI b.1) (m-k i):=by
     by_contra w8
     have wj:=(N i).2 w4
     have wk:=djk wj.1 wj.2 w8
     rw[Nat.add_sub_cancel' (le_of_lt w4)] at wk
     exact wk w7
    exact u4l (m-k i) (s-d) (l u i) wF
   ·intro b;exfalso
    have xn:=(N i).1
    have h0:m-k i=0:=by omega
    have xu:=((ujg (m-k i) (s-d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).2.1
    omega
  apply hu_ne;funext x'
  rcases x' with ⟨e,t⟩ | ⟨⟨i,b⟩,t⟩
  ·have hc:=w3 e;dsimp only[g] at hc
   have ht:=congrArg (fun p:Polynomial F=>p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ wL;have:t'.val≠t.val:=fun h=>wL (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·have hc:=xs i b;dsimp only[l] at hc
   have ht:=congrArg (fun p:Polynomial F=>p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ wL;have:t'.val≠t.val:=fun h=>wL (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
 have Q:contactDeriv G=0/\G.natDegree<=s/\wdeg wY G<=W:=by
  refine(upr R G).mpr ⟨g u,rfl, ?_⟩
  intro c' w0;funext ⟨⟨I,r,b,a⟩,he⟩
  have hr:=((uew wY W s n I r b a).mp he).1
  rcases(show r=0\/r=1 by omega) with rfl | rfl
  ·have h:=congrArg (fun P:ContactPoly (Polynomial F)=>((P.coeff I).coeff (2*b)).coeff (2*a)) w0
   dsimp only[G] at h;rw[uha n,uha n] at h
   simpa [he] using h.symm
  ·have h:=congrArg (fun P:ContactPoly (Polynomial F)=>((P.coeff I).coeff (2*b+1)).coeff (2*a)) w0
   dsimp only[G] at h;rw[uha n,uha n] at h
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simpa [h1,h2,h3,h4,he] using h.symm
 have xa:wYZ dy G<=D_Z':=u9H n (g u) (fun e _=>wc e)
 refine⟨G,wy,Q.1,Q.2.1,Q.2.2,xa,unG xa, ?_, ?_,⟨g u,l u,rfl,H⟩⟩
 ·
  rintro⟨Q',hQ'0⟩
  have wD:v G=v D*Q':=hQ'0
  have wm:=IsFractionRing.injective (Polynomial F) (RatFunc F)
  have we:v G≠0:=by
   intro h0;apply wy
   refine Polynomial.ext fun I=>Polynomial.ext fun M=>Polynomial.ext fun K => ?_
   have h:=congrArg (fun P:ContactPoly (RatFunc F)=>((P.coeff I).coeff M).coeff K) h0
   simp only[v,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact wm (by simp only[coeff_zero,map_zero];exact h)
  have wd:v D≠0:=by
   intro h0;apply wU
   refine Polynomial.ext fun I=>Polynomial.ext fun M=>Polynomial.ext fun K => ?_
   have h:=congrArg (fun P:ContactPoly (RatFunc F)=>((P.coeff I).coeff M).coeff K) h0
   simp only[v,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact wm (by simp only[coeff_zero,map_zero];exact h)
  have wE:Q'≠0:=by intro h0;rw[h0,mul_zero] at wD;exact we wD
  have wX:wdeg wY (v G)<=W:=by
   rw[ug4];intro I M K B
   simp only[v,coe_mapRingHom,coeff_map] at B
   have wp:((G.coeff I).coeff M).coeff K≠0:=fun h0=>B (by rw[h0,map_zero])
   exact(ug4 wY W G).mp Q.2.2 I M K wp
  have wV:W_F<=wdeg wY (v D):=by
   rw[<- wt,ug4];intro I M K B
   have wp:(((v D).coeff I).coeff M).coeff K≠0:=by
    simp only[v,coe_mapRingHom,coeff_map];intro h0;exact B (wm (by rw[map_zero];exact h0))
   exact(ug4 wY (wdeg wY (v D)) (v D)).mp le_rfl I M K wp
  have w5:=wdeg_mul wY wd wE
  rw[<- wD] at w5
  omega
 ·
  intro A' wZ z P hP Az xj wv wB
  by_contra wC
  let E:=evalContact (ubu G z) P
  have U:∀ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i))^(2*m)∣E:=by
   intro i hi
   have wx:=u9B (H i) z
   have w2:=djw (x i) ((y i).eval z) P (wv i hi) wx
   have xk:aEV (x i) ((y i).eval z) P
     (akV ((∑ e:KerDIdx wY W s,locC (g u e)*udF (C (x i)) (y i) e.1) -
      (∑ w:KerDIdx wY W_F d,locC (f w)*udF (C (x i)) (y i) w.1) *
      (∑ b:IL (m-k i) (s-d),locC (l u i b)*SI b.1)) z)=E:=by
    have w9:akV ((∑ e:KerDIdx wY W s,locC (g u e)*udF (C (x i)) (y i) e.1) -
      (∑ w:KerDIdx wY W_F d,locC (f w)*udF (C (x i)) (y i) w.1) *
      (∑ b:IL (m-k i) (s-d),locC (l u i b)*SI b.1)) z =
      akV (∑ e:KerDIdx wY W s,locC (g u e)*udF (C (x i)) (y i) e.1) z -
      akV (∑ w:KerDIdx wY W_F d,locC (f w)*udF (C (x i)) (y i) w.1) z *
      akV (∑ b:IL (m-k i) (s-d),locC (l u i b)*SI b.1) z:=by
     rw[<- usr]
     exact eq_sub_of_add_eq (G:=LocalPoly F)
      (by rw[<- dh1,sub_add_cancel (G:=LocalPoly (Polynomial F))])
    rw[w9,map_sub,map_mul]
    have wT:aEV (x i) ((y i).eval z) P
      (akV (∑ e:KerDIdx wY W s,locC (g u e)*udF (C (x i)) (y i) e.1) z)=E:=by
     dsimp only[E,G]
     rw[show akV (∑ e:KerDIdx wY W s,_) z = ∑ e:KerDIdx wY W s,
        akV (locC (g u e)*udF (C (x i)) (y i) e.1) z
        from by unfold akV;simp[Polynomial.map_sum],
       show ubu (∑ e:KerDIdx wY W s,_) z = ∑ e:KerDIdx wY W s,
        ubu (cC (g u e)*ucS e.1) z
        from by unfold ubu;simp[Polynomial.map_sum],
       map_sum,u4J]
     apply Finset.sum_congr rfl;intro e _
     rw[usr,uwo,uya,map_mul,uwm,
      u4K,
      show ubu (_*_) z=ubu (cC (g u e)) z*ubu (ucS e.1) z
       from by unfold ubu;simp[Polynomial.map_mul],
      utc,utd,upN,u4I]
    have wS:aEV (x i) ((y i).eval z) P
      (akV (∑ w:KerDIdx wY W_F d,locC (f w)*udF (C (x i)) (y i) w.1) z)=0:=by
     rw[show akV (∑ w:KerDIdx wY W_F d,_) z = ∑ w:KerDIdx wY W_F d,
        akV (locC (f w)*udF (C (x i)) (y i) w.1) z
        from by unfold akV;simp[Polynomial.map_sum],map_sum]
     trans evalContact (ubu D z) P
     ·dsimp only[D]
      rw[show ubu (∑ w:KerDIdx wY W_F d,_) z = ∑ w:KerDIdx wY W_F d,
         ubu (cC (f w)*ucS w.1) z
         from by unfold ubu;simp[Polynomial.map_sum],u4J]
      apply Finset.sum_congr rfl;intro w _
      rw[usr,uwo,uya,map_mul,uwm,
       u4K,
       show ubu (_*_) z=ubu (cC (f w)) z*ubu (ucS w.1) z
        from by unfold ubu;simp[Polynomial.map_mul],
       utc,utd,upN,u4I]
     ·exact wB
    rw[wT,wS,zero_mul,sub_zero]
   rwa [xk] at w2
  have V:(∏ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i))^(2*m))∣E:=by
   apply Finset.prod_dvd_of_coprime
   ·intro i _ j _ xl
    apply IsCoprime.pow
    have wM:x i≠x j:=fun h=>xl (x.injective h)
    refine⟨Polynomial.C (x j-x i)⁻¹,-Polynomial.C (x j-x i)⁻¹, ?_⟩
    have w6:x j-x i≠0:=sub_ne_zero.mpr wM.symm
    calc
     Polynomial.C (x j-x i)⁻¹*((Polynomial.X:Polynomial F)-Polynomial.C (x i)) +
       -Polynomial.C (x j-x i)⁻¹*((Polynomial.X:Polynomial F)-Polynomial.C (x j))
      = Polynomial.C (x j-x i)⁻¹*Polynomial.C (x j-x i):=by rw[map_sub];ring
     _=1:=by rw[<- map_mul,inv_mul_cancel₀ w6,map_one]
   ·exact U
  have T:(∏ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i))^(2*m)).natDegree=Az.card*(2*m):=by
   rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))]
   simp[natDegree_pow,natDegree_X_sub_C]
  have wo:Az.card*(2*m)<=E.natDegree:=by
   rw[<- T];exact natDegree_le_of_dvd V wC
  have ws:E.natDegree<=W:=by
   apply uy6 wY W R _ P hP
   rw[ug4];intro I M K B
   have O:ubu G z = ∑ e:KerDIdx wY W s,cC ((g u e).eval z)*ucS e.1:=by
    dsimp only[G];unfold ubu;simp only[Polynomial.map_sum,Polynomial.map_mul]
    apply Finset.sum_congr rfl;intro e _
    change ubu (cC (g u e)) z*ubu (ucS e.1) z=_
    rw[utc,utd]
   rw[O,uha n] at B
   by_cases wQ:M % 2=0/\K % 2=0
   ·simp only[wQ,and_self, ↓reduceIte] at B
    split_ifs at B with xo
    ·have hw:=((uew wY W s n _ _ _ _).mp xo).2.2
     have wn:2*(M/2)=M:=by omega
     have wl:2*(K/2)=K:=by omega
     nlinarith only[hw,wn,wl]
    ·exact absurd rfl B
   ·simp only[wQ, ↓reduceIte] at B
    by_cases wR:M % 2=1/\K % 2=0
    ·simp only[wR,and_self, ↓reduceIte] at B
     split_ifs at B with xp
     ·have hw:=((uew wY W s n _ _ _ _).mp xp).2.2
      have wn:2*(M/2)+1=M:=by omega
      have wl:2*(K/2)=K:=by omega
      nlinarith only[hw,wn,wl]
     ·exact absurd rfl B
    ·simp only[wR, ↓reduceIte] at B
     by_cases wA:M % 2=0/\K % 2=1/\0<I
     ·simp only[wA,and_self, ↓reduceIte] at B
      split_ifs at B with xq
      ·have hw:=((uew wY W s n _ _ _ _).mp xq).2.2
       have wn:2*(M/2)=M:=by omega
       have wl:2*(K/2)+1=K:=by omega
       have xm:(I-1)*(wY-1)+1*wY=I*(wY-1)+1:=by zify [R,wA.2.2];ring
       nlinarith only[hw,wn,wl,xm]
      ·exact absurd rfl B
     ·simp only[wA, ↓reduceIte] at B;exact absurd rfl B
  nlinarith only[wZ,xj,wo,ws]
lemma fqU{F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F)(y:ι->Polynomial F){dy wY W_F d D_ZF m s W D_Z':ℕ}
  (r:2<=wY)(u:d<=s)(o:D_ZF<=D_Z')
  (j:dy*(W/wY)<=D_Z')
  (v:∀ i,(y i).natDegree<=dy)
  (a:KerDIdx wY W_F d->Polynomial F)
  (h:wYZ dy (∑ e:KerDIdx wY W_F d,cC (a e)*ucS e.1)<=D_ZF)
  (l:(∑ e:KerDIdx wY W_F d,cC (a e)*ucS e.1)≠0)
  (n:(∑ e:KerDIdx wY W_F d,cC (a e)*ucS e.1).natDegree=d)
  (g:wdeg wY (∑ e:KerDIdx wY W_F d,cC (a e)*ucS e.1)=W_F)
  (k:ι->ℕ)
  (c:∀ i,
   let t:= ∑ e:KerDIdx wY W_F d,locC (a e)*udF (C (x i)) (y i) e.1
   k i<=m/\(k i < m->twOrdGE t (k i)/\∃ p q,p+q=k i/\acO t p q≠0))
  (f:
   Fintype.card ι*rankKerD m s*(D_Z'+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(D_Z'+1) +
   (∑ i:ι,rankKerD (m-k i) (s-d))*(D_Z'-D_ZF+1)):
  ∃ G:ContactPoly (Polynomial F),
   G≠0/\contactDeriv G=0/\G.natDegree<=s/\wdeg wY G<=W /\
   wYZ dy G<=D_Z' /\
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree<=D_Z') /\
   (¬ ∃ Q':ContactPoly (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
    (∑ e:KerDIdx wY W_F d,cC (a e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q') /\
   (∀ (A:ℕ),W<2*A*m -> ∀ (z:F)(P:Polynomial F),
    P.natDegree<=wY ->
    ∀ (Az:Finset ι),A<=Az.card ->
    (∀ i∈Az,P.eval (x i)=(y i).eval z) ->
    evalContact (ubu (∑ e:KerDIdx wY W_F d,cC (a e)*ucS e.1) z) P=0 ->
    evalContact (ubu G z) P=0) /\
   (∃ (g_coord:KerDIdx wY W s->Polynomial F)
     (v_coord:∀ i:ι,IL (m-k i) (s-d)->Polynomial F),
    G = ∑ e:KerDIdx wY W s,cC (g_coord e)*ucS e.1 /\
    ∀ i:ι,twOrdGE
     ((∑ e:KerDIdx wY W s,locC (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:KerDIdx wY W_F d,locC (a e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:IL (m-k i) (s-d),locC (v_coord i b)*SI b.1)) m):=by
 by_cases w:W_F<=W
 ·exact hJR x y (by omega) u w o j v a h
   l n g k c f
 ·exact fqV x y r u (by omega) o j v a h
   l g k c f
end u9M
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
namespace ProximityPrize.SubmissionBinaryLower
namespace ukB
open Polynomial ubl ubi ubw umb
open NQ ukp
open utP ucq u9M ukA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
private lemma fnG{R:Type*} [CommRing R](h2:(2:R)=0)(x0 y0 b c a:R):
  y0+x0*a+(c+y0+(b+x0)*a)=c+b*a:=by
 linear_combination (y0+x0*a)*h2
private lemma fnE{R:Type*} [CommRing R](h2:(2:R)=0)(x0 a:R):
  x0^2+(a^2+x0^2)=a^2:=by
 linear_combination x0^2*h2
private lemma fnF{R:Type*} [CommRing R](h2:(2:R)=0)(x0 y0 a c b:R):
  y0^2+((c+y0+(a+x0)*b)^2+(a^2+x0^2)*b^2)=c^2:=by
 linear_combination (y0^2+c*y0+(c+y0)*(a+x0)*b+(a^2+a*x0+x0^2)*b^2)*h2
noncomputable def uoz {A:Type*} [CommRing A](x0 y0:A):
  LocalPoly A →+* ContactPoly A:=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C)) cR)
   (cY+cC y0+(cX+cC x0)*cR))
  (cX^2+cC (x0^2))
lemma diL{A:Type*} [CommRing A](x0 y0 c:A):
  uoz x0 y0 (locC c)=cC c:=by
 simp[uoz,locC,cC]
lemma ftl{A:Type*} [CommRing A] [CharP A 2](x0 y0:A)
  (e:ℕ×ℕ×ℕ×ℕ):
  uoz x0 y0 (udF x0 y0 e)=ucS e:=by
 have a:(2:ContactPoly A)=0:=by
  have b:(2:A)=0:=CharTwo.two_eq_zero
  have g:(2:ContactPoly A)=cC (2:A):=by
   unfold cC;simp[show (2:A)=1+1 by norm_num,show (2:ContactPoly A)=1+1 by norm_num]
  rw[g,b];simp[cC]
 have c:uoz x0 y0 adW=cR:=by simp[uoz,adW]
 have f:uoz x0 y0 aee=cY+cC y0+(cX+cC x0)*cR:=by simp[uoz,aee]
 have d:uoz x0 y0 ags=cX^2+cC (x0^2):=by simp[uoz,ags]
 have h:uoz x0 y0 localU =
   (cY+cC y0+(cX+cC x0)*cR)^2+(cX^2+cC (x0^2))*cR^2:=by
  unfold localU;rw[map_add,map_pow,map_mul,map_pow,f,d,c]
 unfold udF ucS
 simp only[map_mul,map_pow,map_add,diL,c,f,d,h]
 have l:cC y0+cC x0*cR+(cY+cC y0+(cX+cC x0)*cR)=cY+cX*cR:=
  fnG a (cC x0) (cC y0) cX cY cR
 have j:cC (x0^2)+(cX^2+cC (x0^2))=cX^2:=by
  have:cC (x0^2)=cC x0^2:=by unfold cC;simp[map_pow]
  rw[this];exact fnE a (cC x0) cX
 have k:cC (y0^2)+((cY+cC y0+(cX+cC x0)*cR)^2+(cX^2+cC (x0^2))*cR^2)=cY^2:=by
  have m:cC (x0^2)=cC x0^2:=by unfold cC;simp[map_pow]
  have n:cC (y0^2)=cC y0^2:=by unfold cC;simp[map_pow]
  rw[m,n];exact fnF a (cC x0) (cC y0) cX cY cR
 rw[l,j,k]
lemma u4m{A:Type*} [CommRing A] [CharP A 2]{wY W d:ℕ}
  (x0 y0:A)(a:KerDIdx wY W d->A)
  (b:(∑ e:KerDIdx wY W d,cC (a e)*ucS e.1)≠0):
  (∑ e:KerDIdx wY W d,locC (a e)*udF x0 y0 e.1)≠0:=by
 intro f
 apply b
 have c:=congrArg (uoz x0 y0) f
 rw[map_sum,map_zero] at c
 convert c using 1
 apply Finset.sum_congr rfl;intro e _
 rw[map_mul,diL,ftl]
noncomputable def exactTwOrd {A:Type*} [CommRing A](L:LocalPoly A):ℕ:=by
 classical
 exact if h:∃ n,∃ p q,p+q=n/\acO L p q≠0 then Nat.find h else 0
lemma dh5{A:Type*} [CommRing A]{L:LocalPoly A}(d:L≠0):
  ∃ n,∃ p q,p+q=n/\acO L p q≠0:=by
 have b:∃ p,L.coeff p≠0:=by
  by_contra a;push Not at a;apply d;rw[Polynomial.ext_iff];intro p;exact a p
 obtain⟨p,b⟩:=b
 have c:∃ q,(L.coeff p).coeff q≠0:=by
  by_contra a;push Not at a;apply b;rw[Polynomial.ext_iff];intro q;exact a q
 obtain⟨q,c⟩:=c
 exact⟨p+q,p,q,rfl,c⟩
lemma u5r{A:Type*} [CommRing A]{L:LocalPoly A}(d:L≠0):
  twOrdGE L (exactTwOrd L):=by
 classical
 have a:=dh5 d
 unfold exactTwOrd;rw[dif_pos a]
 intro p q c
 by_contra b
 exact Nat.find_min a c ⟨p,q,rfl,b⟩
lemma uyc{A:Type*} [CommRing A]{L:LocalPoly A}(b:L≠0):
  ∃ p q,p+q=exactTwOrd L/\acO L p q≠0:=by
 classical
 have a:=dh5 b
 unfold exactTwOrd;rw[dif_pos a]
 exact Nat.find_spec a
lemma u1H{F:Type*} [Field F]{wY W d k:ℕ}
  (x0:F)(y0:Polynomial F)(a:KerDIdx wY W d->Polynomial F)(z:F)
  (h:twOrdGE (∑ e:KerDIdx wY W d,locC (a e)*udF (C x0) y0 e.1) k):
  twOrdGE (∑ e:KerDIdx wY W d,locC ((a e).eval z)*udF x0 (y0.eval z) e.1) k:=by
 have c:=u9B h z
 have b:akV (∑ e:KerDIdx wY W d,locC (a e)*udF (C x0) y0 e.1) z =
   ∑ e:KerDIdx wY W d,locC ((a e).eval z)*udF x0 (y0.eval z) e.1:=by
  unfold akV;simp only[Polynomial.map_sum]
  apply Finset.sum_congr rfl;intro e _
  change akV (locC (a e)*udF (C x0) y0 e.1) z=_
  rw[usr,uwo,uya]
 rwa [b] at c
lemma usp{F:Type*} [Field F]{wY W d:ℕ}
  (a:KerDIdx wY W d->Polynomial F)(z:F):
  ubu (∑ e:KerDIdx wY W d,cC (a e)*ucS e.1) z =
   ∑ e:KerDIdx wY W d,cC ((a e).eval z)*ucS e.1:=by
 unfold ubu;simp only[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 change ubu (cC (a e)*ucS e.1) z=_
 rw[show ubu (cC (a e)*ucS e.1) z =
   ubu (cC (a e)) z*ubu (ucS e.1) z
   from by unfold ubu;simp[Polynomial.map_mul],
  utc,utd]
lemma u3Q{F:Type*} [Field F]{wY W:ℕ}{Fpoly:ContactPoly F}
  (e:wdeg wY Fpoly<=W)(k:ℕ)(c:Fpoly.coeff k≠0):
  wdegBi wY (Fpoly.coeff k)+k*(wY-1)<=W:=by
 have b:(Fpoly.coeff k).support.Nonempty:=Polynomial.support_nonempty.mpr c
 have g:wdegBi wY (Fpoly.coeff k)<=W-k*(wY-1):=by
  rw[uoe];intro j i d
  have:=(ug4 wY W Fpoly).mp e k j i d;omega
 have f:k*(wY-1)<=W:=by
  obtain⟨j,hj⟩:=b
  have a:(Fpoly.coeff k).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have:=(ug4 wY W Fpoly).mp e k j _ (Polynomial.leadingCoeff_ne_zero.mpr a)
  omega
 omega
lemma uACg{F:Type*} [Field F]{wY W:ℕ}{Fpoly:ContactPoly F}
  (b:wdeg wY Fpoly<=W)(k:ℕ):
  wdegBi wY (Fpoly.coeff k)<=W-k*(wY-1):=by
 rw[uoe];intro j i a
 have:=(ug4 wY W Fpoly).mp b k j i a;omega
lemma uvk(f g:BiPoly (Polynomial Fld))(e dg H:ℕ)
  (v:∀ j i,((f.coeff j).coeff i).natDegree<=H)
  (w:∀ j i,((g.coeff j).coeff i).natDegree<=H):
  ∀ a,((Polynomial.resultant f g e dg).coeff a).natDegree<=(e+dg)*H:=by
 have c:∀ (p q:Polynomial (Polynomial Fld))(l m:ℕ),
   (∀ i,(p.coeff i).natDegree<=l)->(∀ i,(q.coeff i).natDegree<=m) ->
   ∀ i,((p*q).coeff i).natDegree<=l+m:=by
  intro p q l m y z i
  rw[Polynomial.coeff_mul]
  refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun o _ => ?_)
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (y o.1) (z o.2))
 have b:∀ (s:Finset (Fin (e+dg)))(u:Fin (e+dg)->Polynomial (Polynomial Fld)),
   (∀ x∈s,∀ i,((u x).coeff i).natDegree<=H) ->
   ∀ i,((∏ x∈s,u x).coeff i).natDegree<=s.card*H:=by
  intro s u t
  classical
  induction s using Finset.induction_on with
  | empty=>intro i;simp[Polynomial.coeff_one];split_ifs<;>simp
  | insert a s ha ih =>
    intro i
    rw[Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul,add_comm (s.card*H) H]
    exact c _ _ H (s.card*H) (t a (Finset.mem_insert_self _ _))
     (ih fun x A=>t x (Finset.mem_insert_of_mem A)) i
 intro a
 rw[Polynomial.resultant,Matrix.det_apply,udi]
 refine(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
 dsimp only[Function.comp_apply]
 rw[Units.smul_def,zsmul_eq_mul]
 have d:∀ p:Polynomial (Polynomial Fld),
   ((((Equiv.Perm.sign σ:ℤ):Polynomial (Polynomial Fld))*p).coeff a).natDegree<=(p.coeff a).natDegree:=by
  intro p
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with n | n
  ·rw[n];simp
  ·have k:(Equiv.Perm.sign σ:ℤ)=-1:=by rw[n];rfl
   have h:((-1:ℤ):Polynomial (Polynomial Fld))*p=-p:=by
    rw[Int.cast_neg,Int.cast_one];ring
   rw[k,h,Polynomial.coeff_neg,Polynomial.natDegree_neg]
 refine(d _).trans ?_
 refine(b Finset.univ (fun j=>Polynomial.sylvester f g e dg (σ j) j) ?_ a).trans (by simp)
 intro j _ i
 simp only[Polynomial.sylvester,Matrix.of_apply]
 refine Fin.addCases (fun r => ?_) (fun r => ?_) j
 ·simp only[Fin.addCases_left];split_ifs
  ·exact w _ i
  ·simp
 ·simp only[Fin.addCases_right];split_ifs
  ·exact v _ i
  ·simp
private lemma fqT{K:Type*} [Field K]
  (b:Polynomial (RatFunc K))(I:b≠0):
  ∃ p:BiPoly K,p.IsPrimitive/\p≠0/\p.natDegree=b.natDegree /\
   Associated (p.map (algebraMap (Polynomial K) (RatFunc K))) b:=by
 classical
 let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have k:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have v:∀ j:ℕ,∃ (n d:Polynomial K),d≠0/\b.coeff j*ι d=ι n:=by
  intro j
  obtain⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial K)) (b.coeff j)
  exact⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩
 choose num den hden_ne hden_eq using v
 let D:Polynomial K:= ∏ j∈Finset.range (b.natDegree+1),den j
 have f:D≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>hden_ne j
 let q:BiPoly K:= ∑ j∈Finset.range (b.natDegree+1),
  Polynomial.monomial j (num j * ∏ l∈(Finset.range (b.natDegree+1)).erase j,den l)
 have a:q.map ι=C (ι D)*b:=by
  ext j
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul]
  by_cases L:j<b.natDegree+1
  ·have m:j∈Finset.range (b.natDegree+1):=Finset.mem_range.mpr L
   dsimp only[q]
   rw[udi,Finset.sum_eq_single j]
   ·rw[Polynomial.coeff_monomial_same,map_mul,map_prod]
    have r:D=den j * ∏ l∈(Finset.range (b.natDegree+1)).erase j,den l:=
     (Finset.mul_prod_erase _ _ m).symm
    rw[r,map_mul,map_prod,<- hden_eq j];ring
   ·intro l _ H;simp[Polynomial.coeff_monomial,H]
   ·intro E;exact absurd m E
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:b.natDegree<j),mul_zero]
   dsimp only[q];rw[udi]
   have G:(∑ x∈Finset.range (b.natDegree+1),
     (Polynomial.monomial x (num x * ∏ l∈(Finset.range (b.natDegree+1)).erase x,den l)).coeff j)=0:=by
    apply Finset.sum_eq_zero;intro x N
    have:=Finset.mem_range.mp N
    simp[Polynomial.coeff_monomial,show x≠j by omega]
   rw[G,map_zero]
 have z:q≠0:=by
  intro G;rw[G,Polynomial.map_zero] at a
  have c:ι D≠0:=fun h=>f (k (by rwa [map_zero]))
  exact(mul_ne_zero (Polynomial.C_ne_zero.mpr c) I) a.symm
 let p:BiPoly K:=q.primPart
 have s:p.IsPrimitive:=q.isPrimitive_primPart
 have w:p≠0:=q.primPart_ne_zero
 have g:q.content≠0:=Polynomial.content_eq_zero_iff.not.mpr z
 have y:q=C q.content*p:=q.eq_C_content_mul_primPart
 have o:p.map ι=C (ι D*(ι q.content)⁻¹)*b:=by
  have e:ι q.content≠0:=fun h=>g (k (by rwa [map_zero]))
  have J:=congrArg (Polynomial.map ι) y
  rw[a,Polynomial.map_mul,Polynomial.map_C] at J
  have B:=congrArg (C (ι q.content)⁻¹ * ·) J
  simp only[<- mul_assoc,<- map_mul,inv_mul_cancel₀ e,map_one,one_mul] at B
  rw[<- B,mul_comm (ι D)]
 have M:IsUnit (C (ι D*(ι q.content)⁻¹):Polynomial (RatFunc K)):=by
  have c:ι D≠0:=fun h=>f (k (by rwa [map_zero]))
  have e:ι q.content≠0:=fun h=>g (k (by rwa [map_zero]))
  exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero c (inv_ne_zero e)))
 obtain⟨u,hu_eq⟩:=M
 have t:Associated (p.map ι) b:=
  ⟨u⁻¹,by rw[o,<- hu_eq,mul_comm (↑u:Polynomial (RatFunc K)) b,mul_assoc,Units.mul_inv,mul_one]⟩
 have A:p.natDegree=b.natDegree:=by
  rw[<- Polynomial.natDegree_map_eq_of_injective k,o]
  exact Polynomial.natDegree_C_mul (by
   have c:ι D≠0:=fun h=>f (k (by rwa [map_zero]))
   have e:ι q.content≠0:=fun h=>g (k (by rwa [map_zero]))
   exact mul_ne_zero c (inv_ne_zero e))
 exact⟨p,s,w,A,t⟩
lemma djj{K:Type*} [Field K]{F:ContactPoly K}
  (e:Irreducible F)(A:1<=F.natDegree):
  let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
  ∀ p:Polynomial (RatFunc K),(∀ k,p∣(F.coeff k).map ι)->IsUnit p:=by
 classical
 intro ι p B
 by_contra t
 have b:p≠0:=by
  intro h0;subst h0
  have f:F=0:=by
   rw[Polynomial.ext_iff];intro k
   have o:=zero_dvd_iff.mp (B k)
   exact(Polynomial.map_eq_zero_iff (IsFractionRing.injective (Polynomial K) (RatFunc K))).mp o
  exact e.ne_zero f
 obtain⟨q,hq_prim,hq_ne,hq_deg,hq_assoc⟩:=fqT p b
 have g:0<q.natDegree:=by
  rw[hq_deg]
  by_contra h0
  have n:p.natDegree=0:=by omega
  have z:=Polynomial.eq_C_of_natDegree_eq_zero n
  have m:p.coeff 0≠0:=fun h=>b (by rw[z,h,map_zero])
  exact t (by rw[z];exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ m))
 have d:∀ k,q∣F.coeff k:=fun k =>
  hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_assoc.dvd.trans (B k))
 choose c hc using d
 let G:ContactPoly K:= ∑ k∈Finset.range (F.natDegree+1),Polynomial.monomial k (c k)
 have a:F=Polynomial.C q*G:=by
  rw[Polynomial.ext_iff];intro k
  rw[Polynomial.coeff_C_mul]
  dsimp only[G];rw[udi]
  by_cases o:k<F.natDegree+1
  ·rw[Finset.sum_eq_single k]
   ·simp[hc k]
   ·intro l _ s;simp[Polynomial.coeff_monomial,s]
   ·intro h;exact absurd (Finset.mem_range.mpr o) h
  ·rw[Finset.sum_eq_zero,mul_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro l D;have:=Finset.mem_range.mp D;simp[Polynomial.coeff_monomial,show l≠k by omega]
 rcases e.isUnit_or_isUnit a with x | w
 ·have v:IsUnit q:=by
   rcases x with ⟨u,E⟩
   have y:=congrArg (fun r:ContactPoly K=>r.coeff 0) u.mul_inv
   rw[E,Polynomial.coeff_C_mul,Polynomial.coeff_one_zero] at y
   exact isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹:ContactPoly K).coeff 0,y⟩
  have h0:=Polynomial.natDegree_eq_zero_of_isUnit v
  omega
 ·have j:=Polynomial.natDegree_eq_zero_of_isUnit w
  have f:F.natDegree=0:=by
   rw[a,Polynomial.natDegree_C_mul hq_ne,j]
  omega
private lemma fvs{K:Type*} [Field K]
  (F:ContactPoly K)(g:Irreducible F)(n:F.natDegree=1)
  (u:1<=(F.coeff 1).natDegree):
  F.coeff 0≠0/\F.coeff 1≠0 /\
  Polynomial.resultant (F.coeff 0) (F.coeff 1) (F.coeff 0).natDegree (F.coeff 1).natDegree≠0:=by
 classical
 let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have e:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have l:F≠0:=g.ne_zero
 have c:F.coeff 1≠0:=by
  rw[<- n,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr l
 have o:=djj g (by omega)
 have f:IsCoprime ((F.coeff 0).map ι) ((F.coeff 1).map ι):=by
  refine EuclideanDomain.isCoprime_of_dvd ?_ ?_
  ·rintro⟨_,h1⟩;exact((Polynomial.map_ne_zero_iff e).mpr c) h1
  ·intro p w _ r s
   apply w
   apply o p
   intro k
   rcases(show k=0\/k=1\/2<=k by omega) with rfl | rfl | v
   ·exact r
   ·exact s
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero];exact dvd_zero p
 have d:F.coeff 0≠0:=by
  intro t
  have h1:IsUnit ((F.coeff 1).map ι):=by
   rcases f with ⟨a,b,m⟩
   rw[t,Polynomial.map_zero,mul_zero,zero_add] at m
   exact isUnit_iff_exists_inv.mpr ⟨b,by rw[mul_comm];exact m⟩
  have q:=Polynomial.natDegree_eq_zero_of_isUnit h1
  rw[Polynomial.natDegree_map_eq_of_injective e] at q
  omega
 refine⟨d,c, ?_⟩
 intro h
 have j:Polynomial.resultant ((F.coeff 0).map ι) ((F.coeff 1).map ι)
   ((F.coeff 0).map ι).natDegree ((F.coeff 1).map ι).natDegree=0:=by
  rw[Polynomial.natDegree_map_eq_of_injective e,Polynomial.natDegree_map_eq_of_injective e,
   Polynomial.resultant_map_map,h,map_zero]
 exact Polynomial.resultant_ne_zero _ _ f j
lemma u06(Fpoly:ContactPoly (Polynomial Fld))
  (l:Irreducible (adY Fpoly))(j:Fpoly.natDegree=1)
  (o:1<=(Fpoly.coeff 1).natDegree):
  let m:=Fpoly.coeff 0
  let n:=Fpoly.coeff 1
  m≠0/\n≠0 /\
  Polynomial.resultant m n m.natDegree n.natDegree≠0:=by
 intro m n
 let f:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have h:Function.Injective f:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have a:Function.Injective (Polynomial.mapRingHom f):=Polynomial.map_injective f h
 have d:Function.Injective (aQ4 (F:=Fld)):=
  Polynomial.map_injective _ a
 have c:(adY Fpoly).natDegree=1:=by
  rw[adY,Polynomial.coe_mapRingHom,Polynomial.natDegree_map_eq_of_injective d,j]
 have b:∀ k,(adY Fpoly).coeff k=(Fpoly.coeff k).map (Polynomial.mapRingHom f):=fun k=>by
  simp only[adY,aQ4,Polynomial.coe_mapRingHom,Polynomial.coeff_map];rfl
 have e:1<=((adY Fpoly).coeff 1).natDegree:=by
  rw[b 1,Polynomial.natDegree_map_eq_of_injective a];exact o
 have⟨hf0_rat,hf1_rat,hres_rat⟩:=fvs (adY Fpoly) l c e
 refine⟨fun p=>hf0_rat (by rw[b 0,show Fpoly.coeff 0=0 from p,Polynomial.map_zero]),
  fun q=>hf1_rat (by rw[b 1,show Fpoly.coeff 1=0 from q,Polynomial.map_zero]),
  fun g=>hres_rat ?_⟩
 rw[b 0,b 1,Polynomial.natDegree_map_eq_of_injective a,
  Polynomial.natDegree_map_eq_of_injective a,Polynomial.resultant_map_map,g,map_zero]
