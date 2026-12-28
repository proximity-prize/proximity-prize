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
theorem u9F (wY s:ℕ) (hwY:2<=wY):udw wY 0 s=1:=by
 unfold udw
 rw[Finset.sum_eq_single 0]
 ·rw[Finset.sum_eq_single 0]
  ·simp
  ·intro r hr hne
   have ak:r=1:=by have:=Finset.mem_range.mp hr;omega
   subst ak;simp only[zero_mul,one_mul,zero_add]
   split_ifs with h1 h2
   ·omega
   ·rfl
   ·rfl
  ·intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
 ·intro k hk hne
  apply Finset.sum_eq_zero;intro r _
  have hpos:0<k*(wY-1)+r*wY:=by
   have:0<k*(wY-1):=Nat.mul_pos (Nat.pos_of_ne_zero hne) (by omega)
   omega
  dsimp only
  split_ifs with h1 h2
  ·omega
  ·rfl
  ·rfl
 ·intro h;exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h
theorem uACd (wY s:ℕ) (ak:0<wY) {W1 W2:ℕ} (h:W1<=W2) :
  udw wY W1 s<=udw wY W2 s:=by
 rw[← u6Q wY W1 s ak,← u6Q wY W2 s ak]
 apply Finset.card_le_card
 intro ⟨k,r,b,a⟩ he
 have hm:=(uew wY W1 s ak k r b a).mp he
 exact (uew wY W2 s ak k r b a).mpr ⟨hm.1,hm.2.1,hm.2.2.trans h⟩
theorem uAna (wY W s:ℕ) (al:0<wY) :
  JR0 wY W s<=(udw wY W s-1)*(W/wY):=by
 unfold JR0
 have ak:(0,0,0,0)∈ulV wY W s:=
  (uew wY W s al 0 0 0 0).mpr ⟨by omega,by omega,by simp⟩
 rw[← Finset.add_sum_erase _ _ ak]
 simp only[Nat.mul_zero,Nat.add_zero,zero_add]
 calc
  ∑ e∈(ulV wY W s).erase (0,0,0,0),(2*e.2.2.1+e.2.1)
   <= ∑ _e∈(ulV wY W s).erase (0,0,0,0),(W/wY):=by
    apply Finset.sum_le_sum;intro ⟨k,r,b,a⟩ he
    have hm:=(uew wY W s al k r b a).mp (Finset.mem_of_mem_erase he)
    have hmul:(2*b+r)*wY<=W:=by nlinarith [hm.2.2]
    exact (Nat.le_div_iff_mul_le al).mpr hmul
  _=((ulV wY W s).erase (0,0,0,0)).card*(W/wY):=by
    rw[Finset.sum_const,smul_eq_mul]
  _=(udw wY W s-1)*(W/wY):=by
    rw[Finset.card_erase_of_mem ak,u6Q wY W s al]
theorem uAeC {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι ->Polynomial F) {dy wY W_F d D_ZF m s W D_Z':ℕ}
  (bo:2<=wY) (hd:d<=s) (hW:W<W_F) (hDZ:D_ZF<=D_Z')
  (aO:dy*(W/wY)<=D_Z')
  (hy:∀ i,(y i).natDegree<=dy)
  (f_coord:Jsx wY W_F d->Polynomial F)
  (aT:wYZ dy (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)<=D_ZF)
  (bl:(∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)≠0)
  (aV:wdeg wY (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)=W_F)
  (k:ι -> ℕ)
  (ao:∀ i,
   let Fi:= ∑ e:Jsx wY W_F d,JQF (f_coord e)*udF (C (x i)) (y i) e.1
   k i<=m/\(k i < m->JsG Fi (k i)/\∃ p q,p+q=k i/\JQK Fi p q≠0))
  (aG :
   Fintype.card ι*Jcl m s*(D_Z'+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(D_Z'+1) +
   (∑ i:ι,Jcl (m-k i) (s-d))*(D_Z' - D_ZF+1)) :
  ∃ G:Jf9 (Polynomial F),
   G≠0/\JfU G=0/\G.natDegree<=s/\wdeg wY G<=W/\
   wYZ dy G<=D_Z'/\
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree<=D_Z')/\
   (¬ ∃ Q':Jf9 (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
    (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q')/\
   (∀ (A:ℕ),W<2*A*m-> ∀ (z:F) (P:Polynomial F),
    P.natDegree<=wY →
    ∀ (Az:Finset ι),A<=Az.card →
    (∀ i∈Az,P.eval (x i)=(y i).eval z) →
    Jsy (ubu (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1) z) P=0 →
    Jsy (ubu G z) P=0)/\
   (∃ (g_coord:Jsx wY W s->Polynomial F)
     (v_coord:∀ i:ι,Jsr (m-k i) (s-d)->Polynomial F),
    G = ∑ e:Jsx wY W s,cC (g_coord e)*ucS e.1/\
    ∀ i:ι,JsG
     ((∑ e:Jsx wY W s,JQF (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (v_coord i b)*udE b.1)) m):=by
 classical
 have aq:1<=wY:=by omega
 have ak:0<wY:=by omega
 let Fpoly:Jf9 (Polynomial F):= ∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1
 let alg:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 let liftC:Jf9 (Polynomial F) →+* Jf9 (RatFunc F):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom alg))
 let cap (e:Jsx wY W s):ℕ:=D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1)
 have aC:∀ e:Jsx wY W s,dy*(2*e.1.2.2.1+e.1.2.1)<=dy*(W/wY):=by
  intro ⟨⟨k',r,b,a⟩,he⟩
  have am:=(uew wY W s ak k' r b a).mp he
  have h1:(2*b+r)*wY<=W:=by nlinarith [am.2.2]
  exact Nat.mul_le_mul_left dy ((Nat.le_div_iff_mul_le ak).mpr h1)
 let I_G:=Σ e:Jsx wY W s,Fin (cap e)
 let I_V:=(Σ i:ι,Jsr (m-k i) (s-d)) × Fin (D_Z' - D_ZF+1)
 let I_all:=I_G ⊕ I_V
 let J_all:=ι × Jsr m s × Fin (D_Z'+1)
 let gPoly (u:I_all->F) (e:Jsx wY W s):Polynomial F:=
  ∑ t:Fin (cap e),Polynomial.C (u (Sum.inl ⟨e,t⟩))*(Polynomial.X:Polynomial F) ^ t.val
 let vPoly (u:I_all->F) (i:ι) (b:Jsr (m-k i) (s-d)):Polynomial F:=
  ∑ t:Fin (D_Z' - D_ZF+1),Polynomial.C (u (Sum.inr (⟨i,b⟩,t)))*(Polynomial.X:Polynomial F) ^ t.val
 let L:(I_all->F) →ₗ[F] (J_all->F):=
  {toFun:=fun u j =>
    let (i,idx,t):=j
    ((∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) -
     (∑ b:Jsr (m-k i) (s-d),vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)).coeff t.val
   map_add':=by
    intro u1 u2;funext ⟨i,idx,t⟩
    have hg:∀ e,gPoly (u1+u2) e=gPoly u1 e+gPoly u2 e:=fun e => by
     dsimp[gPoly];simp[add_mul,Finset.sum_add_distrib]
    have hv:∀ b,vPoly (u1+u2) i b=vPoly u1 i b+vPoly u2 i b:=fun b => by
     dsimp[vPoly];simp[add_mul,Finset.sum_add_distrib]
    simp only[hg,hv,add_mul,Finset.sum_add_distrib,coeff_sub,coeff_add,Pi.add_apply];ring
   map_smul':=by
    intro a u;funext ⟨i,idx,t⟩
    have hg:∀ e,gPoly (a • u) e=C a*gPoly u e:=fun e => by
     dsimp[gPoly];simp[Finset.mul_sum,mul_assoc]
    have hv:∀ b,vPoly (a • u) i b=C a*vPoly u i b:=fun b => by
     dsimp[vPoly];simp[Finset.mul_sum,mul_assoc]
    simp only[hg,hv,mul_assoc,← Finset.mul_sum,← mul_sub,coeff_C_mul,Pi.smul_apply,
     smul_eq_mul,RingHom.id_apply] }
 have aZ:Fintype.card J_all<Fintype.card I_all:=by
  have bj:W-W_F=0:=by omega
  rw[bj,u9F wY (s-d) bo] at aG
  have hv_ge1:1<=udw wY W s:=by
   have:=uACd wY s ak (Nat.zero_le W)
   rwa [u9F wY s bo] at this
  have hIG_eq:Fintype.card I_G+dy*JR0 wY W s=udw wY W s*(D_Z'+1):=by
   have h1:Fintype.card I_G = ∑ e:Jsx wY W s,(D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1)):=by
    simp only[I_G,Fintype.card_sigma,Fintype.card_fin,cap]
   have h2:dy*JR0 wY W s = ∑ e:Jsx wY W s,dy*(2*e.1.2.2.1+e.1.2.1):=by
    unfold JR0;rw[Finset.mul_sum]
    symm
    exact Finset.sum_attach (ulV wY W s) (fun e => dy*(2*e.2.2.1+e.2.1))
   rw[h1,h2,← Finset.sum_add_distrib]
   have ba:∀ e:Jsx wY W s,
     (D_Z'+1-dy*(2*e.1.2.2.1+e.1.2.1))+dy*(2*e.1.2.2.1+e.1.2.1)=D_Z'+1:=by
    intro e;have:=(aC e).trans aO;omega
   simp_rw[ba,Finset.sum_const,Finset.card_univ,smul_eq_mul,u3u wY W s ak]
  have hyw_le:dy*JR0 wY W s<=dy*(udw wY W s-1)*(W/wY):=by
   have:=Nat.mul_le_mul_left dy (uAna wY W s ak)
   calc
    dy*JR0 wY W s<=dy*((udw wY W s-1)*(W/wY)):=this
    _=dy*(udw wY W s-1)*(W/wY):=by ring
  have hIG_ge:(udw wY W s-1)*(D_Z'+1)<=
    Fintype.card I_G+dy*(udw wY W s-1)*(W/wY):=by
   have h1:(udw wY W s-1)*(D_Z'+1)<=udw wY W s*(D_Z'+1):=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
   omega
  simp only[I_all,I_V,J_all,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,
   Fintype.card_fin,u3v]
  have hJ:Fintype.card ι*(Jcl m s*(D_Z'+1))=Fintype.card ι*Jcl m s*(D_Z'+1):=by ring
  omega
 obtain ⟨u,a_,bM⟩:=JXR L aZ
 let G:Jf9 (Polynomial F):= ∑ e:Jsx wY W s,cC (gPoly u e)*ucS e.1
 have aD:∀ e:Jsx wY W s,(gPoly u e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1)<=D_Z':=by
  intro e
  have bJ:=(aC e).trans aO
  have hdeg:(gPoly u e).natDegree<=D_Z' - dy*(2*e.1.2.2.1+e.1.2.1):=by
   dsimp[gPoly]
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _ => ?_)
   have ht:=t.isLt;dsimp[cap] at ht
   exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega
 have aw:=JXU ak f_coord aT
 have al:∀ i:ι,
   JsG ((∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
    (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
    (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1)) m:=by
  intro i
  have aH:∀ idx:Jsr m s,
    (∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) -
    (∑ b:Jsr (m-k i) (s-d),vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)=0:=by
   intro idx
   have b7:(∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx).natDegree<=D_Z':=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => natDegree_mul_le.trans ?_)
    have h1:=aD e
    have h2:=J_1 aq (x i) (y i) (hy i) e idx
    omega
   have hdeg2:(∑ b:Jsr (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx).natDegree<=D_Z':=by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b _ => natDegree_mul_le.trans ?_)
    have hv:(vPoly u i b).natDegree<=D_Z' - D_ZF:=
     (natDegree_sum_le _ _).trans (Finset.sup_le fun t _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp t.isLt))
    have hnf:=yIt aq (x i) (y i) (hy i) f_coord aw b.1 idx
    omega
   have hdeg:=(natDegree_sub_le _ _).trans (max_le b7 hdeg2)
   ext t;rw[coeff_zero]
   by_cases ht:t<D_Z'+1
   ·exact congrFun bM (i,idx,⟨t,ht⟩)
   ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h1:JsG ((∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
    ∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) *
     udE idx.1) m:=by
   have aJ:(∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
     ∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,gPoly u e*ugP m s (C (x i)) (y i) e.1 idx) *
      udE idx.1 =
     ∑ e:Jsx wY W s,JQF (gPoly u e) *
      (udF (C (x i)) (y i) e.1 -
       ∑ idx:Jsr m s,JQF (ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1):=by
    simp_rw[JQF,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,← Finset.sum_sub_distrib (G:=JsD (Polynomial F))]
    apply Finset.sum_congr rfl;intro e _
    have b9:∀ a b c:JsD (Polynomial F),a*(b-c)=a*b-a*c:=fun a b c =>
     eq_sub_of_add_eq (G:=JsD (Polynomial F)) (by rw[← mul_add,sub_add_cancel (G:=JsD (Polynomial F))])
    rw[b9];congr 1
    refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[aJ];apply upx;intro e _
   have am:=(uew wY W s ak e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I m s (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 am.1 am.2.1)
  have h2:JsG ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
    (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) -
    ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1) m:=by
   have aJ:(∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
     (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) -
     ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k i) (s-d),
      vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1 =
     ∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b) *
      ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1)*udE b.1 -
       ∑ idx:Jsr m s,JQF (uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1):=by
    have bI:(∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) =
      ∑ b:Jsr (m-k i) (s-d),
       (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
       (JQF (vPoly u i b)*udE b.1):=Finset.mul_sum _ _ _
    have bK:(∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k i) (s-d),
       vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1) =
      ∑ b:Jsr (m-k i) (s-d),∑ idx:Jsr m s,
       JQF (vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1:=by
     trans ∑ idx:Jsr m s,∑ b:Jsr (m-k i) (s-d),
       JQF (vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1
     ·apply Finset.sum_congr rfl;intro idx _;unfold JQF;simp only[map_sum,Finset.sum_mul]
     ·exact Finset.sum_comm
    rw[bI,bK,← Finset.sum_sub_distrib (G:=JsD (Polynomial F))]
    apply Finset.sum_congr rfl;intro b _
    have b9:∀ a b' c:JsD (Polynomial F),a*(b' - c)=a*b' - a*c:=fun a b' c =>
     eq_sub_of_add_eq (G:=JsD (Polynomial F)) (by rw[← mul_add,sub_add_cancel (G:=JsD (Polynomial F))])
    rw[b9]
    refine congrArg₂ (· - ·) (by rw[← mul_assoc,mul_comm _ (JQF (vPoly u i b)),mul_assoc]) ?_
    refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
    unfold JQF;simp only[map_mul,mul_assoc]
   rw[aJ];apply upx;intro b _
   have hb:=((ujg (m-k i) (s-d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
   simpa using ulc (unY _)
    (JXS ak hd (C (x i)) (y i) f_coord b.1 hb)
  have aR:(∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,
    gPoly u e*ugP m s (C (x i)) (y i) e.1 idx)*udE idx.1) =
    ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k i) (s-d),
     vPoly u i b*uhA (C (x i)) (y i) f_coord b.1 idx)*udE idx.1:=by
   apply Finset.sum_congr rfl;intro idx _;rw[sub_eq_zero.mp (aH idx)]
  have aY:=uxQ h1 h2
  rwa [aR,sub_sub_sub_cancel_right] at aY
 have aX:G≠0:=by
  intro hG0
  have bq:∀ e:Jsx wY W s,gPoly u e=0:=by
   intro ⟨⟨k',r,b,a⟩,he⟩
   have hr:=((uew wY W s ak k' r b a).mp he).1
   rcases (show r=0\/r=1 by omega) with rfl|rfl
   ·have h:=congrArg (fun P:Jf9 (Polynomial F) => ((P.coeff k').coeff (2*b)).coeff (2*a)) hG0
    dsimp only[G] at h;rw[uha ak,coeff_zero,coeff_zero,coeff_zero] at h
    simpa [he] using h
   ·have h:=congrArg (fun P:Jf9 (Polynomial F) => ((P.coeff k').coeff (2*b+1)).coeff (2*a)) hG0
    dsimp only[G] at h;rw[uha ak,coeff_zero,coeff_zero,coeff_zero] at h
    have h1:(2*b+1) % 2=1:=by omega
    have h2:(2*a) % 2=0:=by omega
    have h3:(2*b+1)/2=b:=by omega
    have h4:(2*a)/2=a:=by omega
    simpa [h1,h2,h3,h4,he] using h
  have bG:∀ i:ι,∀ b:Jsr (m-k i) (s-d),vPoly u i b=0:=by
   intro i
   by_cases hkm:k i < m
   ·have aW:=al i
    simp only[bq,JQF,map_zero,zero_mul,Finset.sum_const_zero,zero_sub] at aW
    have hneg:JsG ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1)) m:=by
     intro p q hpq;have:=aW p q hpq
     unfold JQK at this ⊢;rw[coeff_sub,coeff_sub,coeff_zero,coeff_zero] at this
     exact (sub_eq_zero.mp this).symm
    have bf:JsG (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) (m-k i):=by
     by_contra hnot
     have aL:=(ao i).2 hkm
     have aQ:=JXX aL.1 aL.2 hnot
     rw[Nat.add_sub_cancel' (le_of_lt hkm)] at aQ
     exact aQ hneg
    exact u4l (m-k i) (s-d) (vPoly u i) bf
   ·intro b;exfalso
    have bJ:=(ao i).1
    have h0:m-k i=0:=by omega
    have hlt:=((ujg (m-k i) (s-d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).2.1
    omega
  apply a_;funext x'
  rcases x' with ⟨e,t⟩|⟨⟨i,b⟩,t⟩
  ·have hc:=bq e;dsimp only[gPoly] at hc
   have ht:=congrArg (fun p:Polynomial F => p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ hne;have:t'.val≠t.val:=fun h => hne (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
  ·have hc:=bG i b;dsimp only[vPoly] at hc
   have ht:=congrArg (fun p:Polynomial F => p.coeff t.val) hc
   rw[udi,coeff_zero,Finset.sum_eq_single t] at ht
   ·simpa [coeff_C_mul,coeff_X_pow] using ht
   ·intro t' _ hne;have:t'.val≠t.val:=fun h => hne (Fin.ext h)
    simp[coeff_C_mul,coeff_X_pow,this.symm]
   ·intro h;exact absurd (Finset.mem_univ _) h
 have ap:JfU G=0/\G.natDegree<=s/\wdeg wY G<=W:=by
  refine (upr aq G).mpr ⟨gPoly u,rfl,?_⟩
  intro c' hc';funext ⟨⟨k',r,b,a⟩,he⟩
  have hr:=((uew wY W s ak k' r b a).mp he).1
  rcases (show r=0\/r=1 by omega) with rfl|rfl
  ·have h:=congrArg (fun P:Jf9 (Polynomial F) => ((P.coeff k').coeff (2*b)).coeff (2*a)) hc'
   dsimp only[G] at h;rw[uha ak,uha ak] at h
   simpa [he] using h.symm
  ·have h:=congrArg (fun P:Jf9 (Polynomial F) => ((P.coeff k').coeff (2*b+1)).coeff (2*a)) hc'
   dsimp only[G] at h;rw[uha ak,uha ak] at h
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simpa [h1,h2,h3,h4,he] using h.symm
 have bt:wYZ dy G<=D_Z':=u9H ak (gPoly u) (fun e _ => aD e)
 refine ⟨G,aX,ap.1,ap.2.1,ap.2.2,bt,unG bt,?_,?_,⟨gPoly u,vPoly u,rfl,al⟩⟩
 ·
  rintro ⟨Q',hQ'0⟩
  have hQ':liftC G=liftC Fpoly*Q':=hQ'0
  have aP:=IsFractionRing.injective (Polynomial F) (RatFunc F)
  have aF:liftC G≠0:=by
   intro h0;apply aX
   refine Polynomial.ext fun k' => Polynomial.ext fun j' => Polynomial.ext fun i' => ?_
   have h:=congrArg (fun P:Jf9 (RatFunc F) => ((P.coeff k').coeff j').coeff i') h0
   simp only[liftC,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact aP (by simp only[coeff_zero,map_zero];exact h)
  have aI:liftC Fpoly≠0:=by
   intro h0;apply bl
   refine Polynomial.ext fun k' => Polynomial.ext fun j' => Polynomial.ext fun i' => ?_
   have h:=congrArg (fun P:Jf9 (RatFunc F) => ((P.coeff k').coeff j').coeff i') h0
   simp only[liftC,coe_mapRingHom,coeff_map,coeff_zero] at h
   exact aP (by simp only[coeff_zero,map_zero];exact h)
  have hQ'ne:Q'≠0:=by intro h0;rw[h0,mul_zero] at hQ';exact aF hQ'
  have hGw_rat:wdeg wY (liftC G)<=W:=by
   rw[ug4];intro k' j' i' hnz
   simp only[liftC,coe_mapRingHom,coeff_map] at hnz
   have hnz':((G.coeff k').coeff j').coeff i'≠0:=fun h0 => hnz (by rw[h0,map_zero])
   exact (ug4 wY W G).mp ap.2.2 k' j' i' hnz'
  have hFw_rat:W_F<=wdeg wY (liftC Fpoly):=by
   rw[← aV,ug4];intro k' j' i' hnz
   have hnz':(((liftC Fpoly).coeff k').coeff j').coeff i'≠0:=by
    simp only[liftC,coe_mapRingHom,coeff_map];intro h0;exact hnz (aP (by rw[map_zero];exact h0))
   exact (ug4 wY (wdeg wY (liftC Fpoly)) (liftC Fpoly)).mp le_rfl k' j' i' hnz'
  have hmul:=wdeg_mul wY aI hQ'ne
  rw[← hQ'] at hmul
  omega
 ·
  intro A' hWlt z P hP Az hAz hagree hFvan
  by_contra hGvan
  let E:=Jsy (ubu G z) P
  have aA:∀ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i)) ^ (2*m)∣E:=by
   intro i hi
   have aS:=u9B (al i) z
   have bx:=JY1 (x i) ((y i).eval z) P (hagree i hi) aS
   have bH:JQW (x i) ((y i).eval z) P
     (JQN ((∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1)) z)=E:=by
    have hsub:JQN ((∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1)) z =
      JQN (∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) z -
      JQN (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) z *
      JQN (∑ b:Jsr (m-k i) (s-d),JQF (vPoly u i b)*udE b.1) z:=by
     rw[← usr]
     exact eq_sub_of_add_eq (G:=JsD F)
      (by rw[← JY2,sub_add_cancel (G:=JsD (Polynomial F))])
    rw[hsub,map_sub,map_mul]
    have bm:JQW (x i) ((y i).eval z) P
      (JQN (∑ e:Jsx wY W s,JQF (gPoly u e)*udF (C (x i)) (y i) e.1) z)=E:=by
     dsimp only[E,G]
     rw[show JQN (∑ e:Jsx wY W s,_) z = ∑ e:Jsx wY W s,
        JQN (JQF (gPoly u e)*udF (C (x i)) (y i) e.1) z
        from by unfold JQN;simp[Polynomial.map_sum],
       show ubu (∑ e:Jsx wY W s,_) z = ∑ e:Jsx wY W s,
        ubu (cC (gPoly u e)*ucS e.1) z
        from by unfold ubu;simp[Polynomial.map_sum],
       map_sum,u4J]
     apply Finset.sum_congr rfl;intro e _
     rw[usr,uwo,uya,map_mul,uwm,
      u4K,
      show ubu (_*_) z=ubu (cC (gPoly u e)) z*ubu (ucS e.1) z
       from by unfold ubu;simp[Polynomial.map_mul],
      utc,utd,upN,u4I]
    have bA:JQW (x i) ((y i).eval z) P
      (JQN (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) z)=0:=by
     rw[show JQN (∑ e1:Jsx wY W_F d,_) z = ∑ e1:Jsx wY W_F d,
        JQN (JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) z
        from by unfold JQN;simp[Polynomial.map_sum],map_sum]
     trans Jsy (ubu Fpoly z) P
     ·dsimp only[Fpoly]
      rw[show ubu (∑ e1:Jsx wY W_F d,_) z = ∑ e1:Jsx wY W_F d,
         ubu (cC (f_coord e1)*ucS e1.1) z
         from by unfold ubu;simp[Polynomial.map_sum],u4J]
      apply Finset.sum_congr rfl;intro e1 _
      rw[usr,uwo,uya,map_mul,uwm,
       u4K,
       show ubu (_*_) z=ubu (cC (f_coord e1)) z*ubu (ucS e1.1) z
        from by unfold ubu;simp[Polynomial.map_mul],
       utc,utd,upN,u4I]
     ·exact hFvan
    rw[bm,bA,zero_mul,sub_zero]
   rwa [bH] at bx
  have av:(∏ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i)) ^ (2*m))∣E:=by
   apply Finset.prod_dvd_of_coprime
   ·intro i _ j _ hij
    apply IsCoprime.pow
    have be:x i≠x j:=fun h => hij (x.injective h)
    refine ⟨Polynomial.C (x j-x i)⁻¹,-Polynomial.C (x j-x i)⁻¹,?_⟩
    have hne':x j-x i≠0:=sub_ne_zero.mpr be.symm
    calc
     Polynomial.C (x j-x i)⁻¹*((Polynomial.X:Polynomial F)-Polynomial.C (x i)) +
       -Polynomial.C (x j-x i)⁻¹*((Polynomial.X:Polynomial F)-Polynomial.C (x j))
      = Polynomial.C (x j-x i)⁻¹*Polynomial.C (x j-x i):=by rw[map_sub];ring
     _=1:=by rw[← map_mul,inv_mul_cancel₀ hne',map_one]
   ·exact aA
  have aB:(∏ i∈Az,((Polynomial.X:Polynomial F)-Polynomial.C (x i)) ^ (2*m)).natDegree=Az.card*(2*m):=by
   rw[natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
   simp[natDegree_pow,natDegree_X_sub_C]
  have aN:Az.card*(2*m)<=E.natDegree:=by
   rw[← aB];exact natDegree_le_of_dvd av hGvan
  have aU:E.natDegree<=W:=by
   apply uy6 wY W aq _ P hP
   rw[ug4];intro k' j' i' hnz
   have am:ubu G z = ∑ e:Jsx wY W s,cC ((gPoly u e).eval z)*ucS e.1:=by
    dsimp only[G];unfold ubu;simp only[Polynomial.map_sum,Polynomial.map_mul]
    apply Finset.sum_congr rfl;intro e _
    change ubu (cC (gPoly u e)) z*ubu (ucS e.1) z=_
    rw[utc,utd]
   rw[am,uha ak] at hnz
   by_cases h00:j' % 2=0/\i' % 2=0
   ·simp only[h00,and_self,↓reduceIte] at hnz
    split_ifs at hnz with hm1
    ·have hw:=((uew wY W s ak _ _ _ _).mp hm1).2.2
     have aM:2*(j'/2)=j':=by omega
     have aK:2*(i'/2)=i':=by omega
     nlinarith only[hw,aM,aK]
    ·exact absurd rfl hnz
   ·simp only[h00,↓reduceIte] at hnz
    by_cases h10:j' % 2=1/\i' % 2=0
    ·simp only[h10,and_self,↓reduceIte] at hnz
     split_ifs at hnz with hm2
     ·have hw:=((uew wY W s ak _ _ _ _).mp hm2).2.2
      have aM:2*(j'/2)+1=j':=by omega
      have aK:2*(i'/2)=i':=by omega
      nlinarith only[hw,aM,aK]
     ·exact absurd rfl hnz
    ·simp only[h10,↓reduceIte] at hnz
     by_cases h01:j' % 2=0/\i' % 2=1/\0<k'
     ·simp only[h01,and_self,↓reduceIte] at hnz
      split_ifs at hnz with hm3
      ·have hw:=((uew wY W s ak _ _ _ _).mp hm3).2.2
       have aM:2*(j'/2)=j':=by omega
       have aK:2*(i'/2)+1=i':=by omega
       have bL:(k' - 1)*(wY-1)+1*wY=k'*(wY-1)+1:=by zify [aq,h01.2.2];ring
       nlinarith only[hw,aM,aK,bL]
      ·exact absurd rfl hnz
     ·simp only[h01,↓reduceIte] at hnz;exact absurd rfl hnz
  nlinarith only[hWlt,hAz,aN,aU]
theorem uAeB {F ι:Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
  (x:ι ↪ F) (y:ι ->Polynomial F) {dy wY W_F d D_ZF m s W D_Z':ℕ}
  (aA:2<=wY) (hd:d<=s) (aw:D_ZF<=D_Z')
  (ap:dy*(W/wY)<=D_Z')
  (hy:∀ i,(y i).natDegree<=dy)
  (f_coord:Jsx wY W_F d->Polynomial F)
  (ao:wYZ dy (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)<=D_ZF)
  (aq:(∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)≠0)
  (av:(∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1).natDegree=d)
  (am:wdeg wY (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)=W_F)
  (k:ι -> ℕ)
  (ak:∀ i,
   let Fi:= ∑ e:Jsx wY W_F d,JQF (f_coord e)*udF (C (x i)) (y i) e.1
   k i<=m/\(k i < m->JsG Fi (k i)/\∃ p q,p+q=k i/\JQK Fi p q≠0))
  (al :
   Fintype.card ι*Jcl m s*(D_Z'+1) +
    dy*(udw wY W s-udw wY (W-W_F) (s-d))*(W/wY) <
   (udw wY W s-udw wY (W-W_F) (s-d))*(D_Z'+1) +
   (∑ i:ι,Jcl (m-k i) (s-d))*(D_Z' - D_ZF+1)) :
  ∃ G:Jf9 (Polynomial F),
   G≠0/\JfU G=0/\G.natDegree<=s/\wdeg wY G<=W/\
   wYZ dy G<=D_Z'/\
   (∀ k' j' i',(((G.coeff k').coeff j').coeff i').natDegree<=D_Z')/\
   (¬ ∃ Q':Jf9 (RatFunc F),
    G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
    (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1).map
     (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))*Q')/\
   (∀ (A:ℕ),W<2*A*m-> ∀ (z:F) (P:Polynomial F),
    P.natDegree<=wY →
    ∀ (Az:Finset ι),A<=Az.card →
    (∀ i∈Az,P.eval (x i)=(y i).eval z) →
    Jsy (ubu (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1) z) P=0 →
    Jsy (ubu G z) P=0)/\
   (∃ (g_coord:Jsx wY W s->Polynomial F)
     (v_coord:∀ i:ι,Jsr (m-k i) (s-d)->Polynomial F),
    G = ∑ e:Jsx wY W s,cC (g_coord e)*ucS e.1/\
    ∀ i:ι,JsG
     ((∑ e:Jsx wY W s,JQF (g_coord e)*udF (C (x i)) (y i) e.1) -
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C (x i)) (y i) e1.1) *
      (∑ b:Jsr (m-k i) (s-d),JQF (v_coord i b)*udE b.1)) m):=by
 by_cases hW:W_F<=W
 ·exact yQp x y (by omega) hd hW aw ap hy f_coord ao
   aq av am k ak al
 ·exact uAeC x y aA hd (by omega) aw ap hy f_coord ao
   aq am k ak al
end u9M
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
namespace ProximityPrize.SubmissionBinaryLower
namespace ukB
open Polynomial ubl ubi ubw umb
open ucn ukp
open utP ucq u9M ukA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
private lemma a7 {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 y0 xv yv rv:R) :
  y0+x0*rv+(yv+y0+(xv+x0)*rv)=yv+xv*rv:=by
 linear_combination (y0+x0*rv)*h2
private lemma a8 {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 xv:R) :
  x0 ^ 2+(xv ^ 2+x0 ^ 2)=xv ^ 2:=by
 linear_combination x0 ^ 2*h2
private lemma a9 {R:Type*} [CommRing R] (h2:(2:R)=0) (x0 y0 xv yv rv:R) :
  y0 ^ 2+((yv+y0+(xv+x0)*rv) ^ 2+(xv ^ 2+x0 ^ 2)*rv ^ 2)=yv ^ 2:=by
 linear_combination (y0 ^ 2+yv*y0+(yv+y0)*(xv+x0)*rv+(xv ^ 2+xv*x0+x0 ^ 2)*rv ^ 2)*h2
noncomputable def uoz {A:Type*} [CommRing A] (x0 y0:A) :
  JsD A →+* Jf9 A:=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C)) cR)
   (cY+cC y0+(cX+cC x0)*cR))
  (cX ^ 2+cC (x0 ^ 2))
lemma uAFv {A:Type*} [CommRing A] (x0 y0 c:A) :
  uoz x0 y0 (JQF c)=cC c:=by
 simp[uoz,JQF,cC]
lemma uAhY {A:Type*} [CommRing A] [CharP A 2] (x0 y0:A)
  (e:ℕ × ℕ × ℕ × ℕ) :
  uoz x0 y0 (udF x0 y0 e)=ucS e:=by
 have ak:(2:Jf9 A)=0:=by
  have al:(2:A)=0:=CharTwo.two_eq_zero
  have h1:(2:Jf9 A)=cC (2:A):=by
   unfold cC;simp[show (2:A)=1+1 by norm_num,show (2:Jf9 A)=1+1 by norm_num]
  rw[h1,al];simp[cC]
 have hR:uoz x0 y0 JQX=cR:=by simp[uoz,JQX]
 have hW:uoz x0 y0 JQY=cY+cC y0+(cX+cC x0)*cR:=by simp[uoz,JQY]
 have hT:uoz x0 y0 JQZ=cX ^ 2+cC (x0 ^ 2):=by simp[uoz,JQZ]
 have hU:uoz x0 y0 JQT =
   (cY+cC y0+(cX+cC x0)*cR) ^ 2+(cX ^ 2+cC (x0 ^ 2))*cR ^ 2:=by
  unfold JQT;rw[map_add,map_pow,map_mul,map_pow,hW,hT,hR]
 unfold udF ucS
 simp only[map_mul,map_pow,map_add,uAFv,hR,hW,hT,hU]
 have hw:cC y0+cC x0*cR+(cY+cC y0+(cX+cC x0)*cR)=cY+cX*cR:=
  a7 ak (cC x0) (cC y0) cX cY cR
 have ht:cC (x0 ^ 2)+(cX ^ 2+cC (x0 ^ 2))=cX ^ 2:=by
  have:cC (x0 ^ 2)=cC x0 ^ 2:=by unfold cC;simp[map_pow]
  rw[this];exact a8 ak (cC x0) cX
 have hu:cC (y0 ^ 2)+((cY+cC y0+(cX+cC x0)*cR) ^ 2+(cX ^ 2+cC (x0 ^ 2))*cR ^ 2)=cY ^ 2:=by
  have hx:cC (x0 ^ 2)=cC x0 ^ 2:=by unfold cC;simp[map_pow]
  have hy:cC (y0 ^ 2)=cC y0 ^ 2:=by unfold cC;simp[map_pow]
  rw[hx,hy];exact a9 ak (cC x0) (cC y0) cX cY cR
 rw[hw,ht,hu]
theorem u4m {A:Type*} [CommRing A] [CharP A 2] {wY W d:ℕ}
  (x0 y0:A) (f_coord:Jsx wY W d->A)
  (ak:(∑ e:Jsx wY W d,cC (f_coord e)*ucS e.1)≠0) :
  (∑ e:Jsx wY W d,JQF (f_coord e)*udF x0 y0 e.1)≠0:=by
 intro h0
 apply ak
 have h1:=congrArg (uoz x0 y0) h0
 rw[map_sum,map_zero] at h1
 convert h1 using 1
 apply Finset.sum_congr rfl;intro e _
 rw[map_mul,uAFv,uAhY]
noncomputable def exactTwOrd {A:Type*} [CommRing A] (L:JsD A):ℕ:=by
 classical
 exact if h:∃ n,∃ p q,p+q=n/\JQK L p q≠0 then Nat.find h else 0
lemma uAEw {A:Type*} [CommRing A] {L:JsD A} (hL:L≠0) :
  ∃ n,∃ p q,p+q=n/\JQK L p q≠0:=by
 have hp:∃ p,L.coeff p≠0:=by
  by_contra hall;push Not at hall;apply hL;rw[Polynomial.ext_iff];intro p;exact hall p
 obtain ⟨p,hp⟩:=hp
 have hq:∃ q,(L.coeff p).coeff q≠0:=by
  by_contra hall;push Not at hall;apply hp;rw[Polynomial.ext_iff];intro q;exact hall q
 obtain ⟨q,hq⟩:=hq
 exact ⟨p+q,p,q,rfl,hq⟩
theorem u5r {A:Type*} [CommRing A] {L:JsD A} (hL:L≠0) :
  JsG L (exactTwOrd L):=by
 classical
 have hex:=uAEw hL
 unfold exactTwOrd;rw[dif_pos hex]
 intro p q hpq
 by_contra hnz
 exact Nat.find_min hex hpq ⟨p,q,rfl,hnz⟩
theorem uyc {A:Type*} [CommRing A] {L:JsD A} (hL:L≠0) :
  ∃ p q,p+q=exactTwOrd L/\JQK L p q≠0:=by
 classical
 have hex:=uAEw hL
 unfold exactTwOrd;rw[dif_pos hex]
 exact Nat.find_spec hex
lemma u1H {F:Type*} [Field F] {wY W d k:ℕ}
  (x0:F) (y0:Polynomial F) (f_coord:Jsx wY W d->Polynomial F) (z:F)
  (h:JsG (∑ e:Jsx wY W d,JQF (f_coord e)*udF (C x0) y0 e.1) k) :
  JsG (∑ e:Jsx wY W d,JQF ((f_coord e).eval z)*udF x0 (y0.eval z) e.1) k:=by
 have al:=u9B h z
 have ak:JQN (∑ e:Jsx wY W d,JQF (f_coord e)*udF (C x0) y0 e.1) z =
   ∑ e:Jsx wY W d,JQF ((f_coord e).eval z)*udF x0 (y0.eval z) e.1:=by
  unfold JQN;simp only[Polynomial.map_sum]
  apply Finset.sum_congr rfl;intro e _
  change JQN (JQF (f_coord e)*udF (C x0) y0 e.1) z=_
  rw[usr,uwo,uya]
 rwa [ak] at al
lemma usp {F:Type*} [Field F] {wY W d:ℕ}
  (f_coord:Jsx wY W d->Polynomial F) (z:F) :
  ubu (∑ e:Jsx wY W d,cC (f_coord e)*ucS e.1) z =
   ∑ e:Jsx wY W d,cC ((f_coord e).eval z)*ucS e.1:=by
 unfold ubu;simp only[Polynomial.map_sum]
 apply Finset.sum_congr rfl;intro e _
 change ubu (cC (f_coord e)*ucS e.1) z=_
 rw[show ubu (cC (f_coord e)*ucS e.1) z =
   ubu (cC (f_coord e)) z*ubu (ucS e.1) z
   from by unfold ubu;simp[Polynomial.map_mul],
  utc,utd]
lemma u3Q {F:Type*} [Field F] {wY W:ℕ} {Fpoly:Jf9 F}
  (hW:wdeg wY Fpoly<=W) (k:ℕ) (am:Fpoly.coeff k≠0) :
  wdegBi wY (Fpoly.coeff k)+k*(wY-1)<=W:=by
 have al:(Fpoly.coeff k).support.Nonempty:=Polynomial.support_nonempty.mpr am
 have hle:wdegBi wY (Fpoly.coeff k)<=W-k*(wY-1):=by
  rw[uoe];intro j i hnz
  have:=(ug4 wY W Fpoly).mp hW k j i hnz;omega
 have hkw:k*(wY-1)<=W:=by
  obtain ⟨j,hj⟩:=al
  have ak:(Fpoly.coeff k).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have:=(ug4 wY W Fpoly).mp hW k j _ (Polynomial.leadingCoeff_ne_zero.mpr ak)
  omega
 omega
lemma uACg {F:Type*} [Field F] {wY W:ℕ} {Fpoly:Jf9 F}
  (hW:wdeg wY Fpoly<=W) (k:ℕ) :
  wdegBi wY (Fpoly.coeff k)<=W-k*(wY-1):=by
 rw[uoe];intro j i hnz
 have:=(ug4 wY W Fpoly).mp hW k j i hnz;omega
lemma uvk (f g:Jas (Polynomial Fld)) (df dg H:ℕ)
  (hf:∀ j i,((f.coeff j).coeff i).natDegree<=H)
  (hg:∀ j i,((g.coeff j).coeff i).natDegree<=H) :
  ∀ a,((Polynomial.resultant f g df dg).coeff a).natDegree<=(df+dg)*H:=by
 have al:∀ (p q:Polynomial (Polynomial Fld)) (d1 d2:ℕ),
   (∀ i,(p.coeff i).natDegree<=d1)->(∀ i,(q.coeff i).natDegree<=d2) →
   ∀ i,((p*q).coeff i).natDegree<=d1+d2:=by
  intro p q d1 d2 hp hq i
  rw[Polynomial.coeff_mul]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ab _ => ?_)
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp ab.1) (hq ab.2))
 have ak:∀ (s:Finset (Fin (df+dg))) (u:Fin (df+dg)->Polynomial (Polynomial Fld)),
   (∀ x∈s,∀ i,((u x).coeff i).natDegree<=H) →
   ∀ i,((∏ x∈s,u x).coeff i).natDegree<=s.card*H:=by
  intro s u hu
  classical
  induction s using Finset.induction_on with
  | empty => intro i;simp[Polynomial.coeff_one];split_ifs<;>simp
  | insert a s ha ih =>
    intro i
    rw[Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul,add_comm (s.card*H) H]
    exact al _ _ H (s.card*H) (hu a (Finset.mem_insert_self _ _))
     (ih fun x hx => hu x (Finset.mem_insert_of_mem hx)) i
 intro a
 rw[Polynomial.resultant,Matrix.det_apply,udi]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
 dsimp only[Function.comp_apply]
 rw[Units.smul_def,zsmul_eq_mul]
 have am:∀ p:Polynomial (Polynomial Fld),
   ((((Equiv.Perm.sign σ:ℤ):Polynomial (Polynomial Fld))*p).coeff a).natDegree<=(p.coeff a).natDegree:=by
  intro p
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1|h1
  ·rw[h1];simp
  ·have hval:(Equiv.Perm.sign σ:ℤ) = -1:=by rw[h1];rfl
   have hmul:((-1:ℤ):Polynomial (Polynomial Fld))*p = -p:=by
    rw[Int.cast_neg,Int.cast_one];ring
   rw[hval,hmul,Polynomial.coeff_neg,Polynomial.natDegree_neg]
 refine (am _).trans ?_
 refine (ak Finset.univ (fun j => Polynomial.sylvester f g df dg (σ j) j) ?_ a).trans (by simp)
 intro j _ i
 simp only[Polynomial.sylvester,Matrix.of_apply]
 refine Fin.addCases (fun r => ?_) (fun r => ?_) j
 ·simp only[Fin.addCases_left];split_ifs
  ·exact hg _ i
  ·simp
 ·simp only[Fin.addCases_right];split_ifs
  ·exact hf _ i
  ·simp
private lemma ai {K:Type*} [Field K]
  (pK:Polynomial (RatFunc K)) (aG:pK≠0) :
  ∃ p:Jas K,p.IsPrimitive/\p≠0/\p.natDegree=pK.natDegree/\
   Associated (p.map (algebraMap (Polynomial K) (RatFunc K))) pK:=by
 classical
 let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have aA:∀ j:ℕ,∃ (n d:Polynomial K),d≠0/\pK.coeff j*ι d=ι n:=by
  intro j
  obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial K)) (pK.coeff j)
  exact ⟨n,d,nonZeroDivisors.ne_zero d.2,hd⟩
 choose num den hden_ne hden_eq using aA
 let D:Polynomial K:= ∏ j∈Finset.range (pK.natDegree+1),den j
 have al:D≠0:=Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
 let q:Jas K:= ∑ j∈Finset.range (pK.natDegree+1),
  Polynomial.monomial j (num j * ∏ l∈(Finset.range (pK.natDegree+1)).erase j,den l)
 have ak:q.map ι=C (ι D)*pK:=by
  ext j
  rw[Polynomial.coeff_map,Polynomial.coeff_C_mul]
  by_cases hj:j<pK.natDegree+1
  ·have ao:j∈Finset.range (pK.natDegree+1):=Finset.mem_range.mpr hj
   dsimp only[q]
   rw[udi,Finset.sum_eq_single j]
   ·rw[Polynomial.coeff_monomial_same,map_mul,map_prod]
    have aq:D=den j * ∏ l∈(Finset.range (pK.natDegree+1)).erase j,den l:=
     (Finset.mul_prod_erase _ _ ao).symm
    rw[aq,map_mul,map_prod,← hden_eq j];ring
   ·intro l _ hne;simp[Polynomial.coeff_monomial,hne]
   ·intro hnot;exact absurd ao hnot
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:pK.natDegree<j),mul_zero]
   dsimp only[q];rw[udi]
   have h0:(∑ x∈Finset.range (pK.natDegree+1),
     (Polynomial.monomial x (num x * ∏ l∈(Finset.range (pK.natDegree+1)).erase x,den l)).coeff j)=0:=by
    apply Finset.sum_eq_zero;intro x hx
    have:=Finset.mem_range.mp hx
    simp[Polynomial.coeff_monomial,show x≠j by omega]
   rw[h0,map_zero]
 have aC:q≠0:=by
  intro h0;rw[h0,Polynomial.map_zero] at ak
  have hDι:ι D≠0:=fun h => al (hι (by rwa [map_zero]))
  exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hDι) aG) ak.symm
 let p:Jas K:=q.primPart
 have av:p.IsPrimitive:=q.isPrimitive_primPart
 have aB:p≠0:=q.primPart_ne_zero
 have am:q.content≠0:=Polynomial.content_eq_zero_iff.not.mpr aC
 have aD:q=C q.content*p:=q.eq_C_content_mul_primPart
 have ap:p.map ι=C (ι D*(ι q.content)⁻¹)*pK:=by
  have hcι:ι q.content≠0:=fun h => am (hι (by rwa [map_zero]))
  have hm:=congrArg (Polynomial.map ι) aD
  rw[ak,Polynomial.map_mul,Polynomial.map_C] at hm
  have hm':=congrArg (C (ι q.content)⁻¹ * ·) hm
  simp only[← mul_assoc,← map_mul,inv_mul_cancel₀ hcι,map_one,one_mul] at hm'
  rw[← hm',mul_comm (ι D)]
 have hu:IsUnit (C (ι D*(ι q.content)⁻¹):Polynomial (RatFunc K)):=by
  have hDι:ι D≠0:=fun h => al (hι (by rwa [map_zero]))
  have hcι:ι q.content≠0:=fun h => am (hι (by rwa [map_zero]))
  exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero hDι (inv_ne_zero hcι)))
 obtain ⟨u,aF⟩:=hu
 have aw:Associated (p.map ι) pK:=
  ⟨u⁻¹,by rw[ap,← aF,mul_comm (↑u:Polynomial (RatFunc K)) pK,mul_assoc,Units.mul_inv,mul_one]⟩
 have hdeg:p.natDegree=pK.natDegree:=by
  rw[← Polynomial.natDegree_map_eq_of_injective hι,ap]
  exact Polynomial.natDegree_C_mul (by
   have hDι:ι D≠0:=fun h => al (hι (by rwa [map_zero]))
   have hcι:ι q.content≠0:=fun h => am (hι (by rwa [map_zero]))
   exact mul_ne_zero hDι (inv_ne_zero hcι))
 exact ⟨p,av,aB,hdeg,aw⟩
theorem uAGr {K:Type*} [Field K] {F:Jf9 K}
  (av:Irreducible F) (hdeg:1<=F.natDegree) :
  let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
  ∀ p:Polynomial (RatFunc K),(∀ k,p∣(F.coeff k).map ι)->IsUnit p:=by
 classical
 intro ι p hp
 by_contra hnu
 have al:p≠0:=by
  intro h0;subst h0
  have aA:F=0:=by
   rw[Polynomial.ext_iff];intro k
   have hk:=zero_dvd_iff.mp (hp k)
   exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective (Polynomial K) (RatFunc K))).mp hk
  exact av.ne_zero aA
 obtain ⟨q,am,aw,aq,ak⟩:=ai p al
 have hq_pos:0<q.natDegree:=by
  rw[aq]
  by_contra h0
  have aD:p.natDegree=0:=by omega
  have hC:=Polynomial.eq_C_of_natDegree_eq_zero aD
  have aC:p.coeff 0≠0:=fun h => al (by rw[hC,h,map_zero])
  exact hnu (by rw[hC];exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ aC))
 have ap:∀ k,q∣F.coeff k:=fun k =>
  am.dvd_of_fraction_map_dvd_fraction_map (ak.dvd.trans (hp k))
 choose c hc using ap
 let G:Jf9 K:= ∑ k∈Finset.range (F.natDegree+1),Polynomial.monomial k (c k)
 have ao:F=Polynomial.C q*G:=by
  rw[Polynomial.ext_iff];intro k
  rw[Polynomial.coeff_C_mul]
  dsimp only[G];rw[udi]
  by_cases hk:k<F.natDegree+1
  ·rw[Finset.sum_eq_single k]
   ·simp[hc k]
   ·intro l _ hne;simp[Polynomial.coeff_monomial,hne]
   ·intro h;exact absurd (Finset.mem_range.mpr hk) h
  ·rw[Finset.sum_eq_zero,mul_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro l hl;have:=Finset.mem_range.mp hl;simp[Polynomial.coeff_monomial,show l≠k by omega]
 rcases av.isUnit_or_isUnit ao with huq|huG
 ·have aG:IsUnit q:=by
   rcases huq with ⟨u,hu⟩
   have h1:=congrArg (fun r:Jf9 K => r.coeff 0) u.mul_inv
   rw[hu,Polynomial.coeff_C_mul,Polynomial.coeff_one_zero] at h1
   exact isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹:Jf9 K).coeff 0,h1⟩
  have h0:=Polynomial.natDegree_eq_zero_of_isUnit aG
  omega
 ·have aF:=Polynomial.natDegree_eq_zero_of_isUnit huG
  have aA:F.natDegree=0:=by
   rw[ao,Polynomial.natDegree_C_mul aw,aF]
  omega
private theorem aj {K:Type*} [Field K]
  (F:Jf9 K) (am:Irreducible F) (hdeg:F.natDegree=1)
  (hd1:1<=(F.coeff 1).natDegree) :
  F.coeff 0≠0/\F.coeff 1≠0/\
  Polynomial.resultant (F.coeff 0) (F.coeff 1) (F.coeff 0).natDegree (F.coeff 1).natDegree≠0:=by
 classical
 let ι:Polynomial K →+* RatFunc K:=algebraMap (Polynomial K) (RatFunc K)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial K) (RatFunc K)
 have aq:F≠0:=am.ne_zero
 have ak:F.coeff 1≠0:=by
  rw[← hdeg,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr aq
 have ap:=uAGr am (by omega)
 have hcop:IsCoprime ((F.coeff 0).map ι) ((F.coeff 1).map ι):=by
  refine EuclideanDomain.isCoprime_of_dvd ?_ ?_
  ·rintro ⟨_,h1⟩;exact ((Polynomial.map_ne_zero_iff hι).mpr ak) h1
  ·intro p hp _ hp0 hp1
   apply hp
   apply ap p
   intro k
   rcases (show k=0\/k=1\/2<=k by omega) with rfl|rfl|hk2
   ·exact hp0
   ·exact hp1
   ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero];exact dvd_zero p
 have al:F.coeff 0≠0:=by
  intro h0
  have h1:IsUnit ((F.coeff 1).map ι):=by
   rcases hcop with ⟨a,b,hab⟩
   rw[h0,Polynomial.map_zero,mul_zero,zero_add] at hab
   exact isUnit_iff_exists_inv.mpr ⟨b,by rw[mul_comm];exact hab⟩
  have av:=Polynomial.natDegree_eq_zero_of_isUnit h1
  rw[Polynomial.natDegree_map_eq_of_injective hι] at av
  omega
 refine ⟨al,ak,?_⟩
 intro hres0
 have ao:Polynomial.resultant ((F.coeff 0).map ι) ((F.coeff 1).map ι)
   ((F.coeff 0).map ι).natDegree ((F.coeff 1).map ι).natDegree=0:=by
  rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
   Polynomial.resultant_map_map,hres0,map_zero]
 exact Polynomial.resultant_ne_zero _ _ hcop ao
theorem u06 (Fpoly:Jf9 (Polynomial Fld))
  (aq:Irreducible (kd2 Fpoly)) (hdeg:Fpoly.natDegree=1)
  (aw:1<=(Fpoly.coeff 1).natDegree) :
  let f0:=Fpoly.coeff 0
  let f1:=Fpoly.coeff 1
  f0≠0/\f1≠0/\
  Polynomial.resultant f0 f1 f0.natDegree f1.natDegree≠0:=by
 intro f0 f1
 let alg:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have av:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have ak:Function.Injective (Polynomial.mapRingHom alg):=Polynomial.map_injective alg av
 have ao:Function.Injective (kd3 (F:=Fld)):=
  Polynomial.map_injective _ ak
 have am:(kd2 Fpoly).natDegree=1:=by
  rw[kd2,Polynomial.coe_mapRingHom,Polynomial.natDegree_map_eq_of_injective ao,hdeg]
 have al:∀ k,(kd2 Fpoly).coeff k=(Fpoly.coeff k).map (Polynomial.mapRingHom alg):=fun k => by
  simp only[kd2,kd3,Polynomial.coe_mapRingHom,Polynomial.coeff_map];rfl
 have ap:1<=((kd2 Fpoly).coeff 1).natDegree:=by
  rw[al 1,Polynomial.natDegree_map_eq_of_injective ak];exact aw
 have ⟨hf0_rat,hf1_rat,hres_rat⟩:=aj (kd2 Fpoly) aq am ap
 refine ⟨fun h0 => hf0_rat (by rw[al 0,show Fpoly.coeff 0=0 from h0,Polynomial.map_zero]),
  fun h1 => hf1_rat (by rw[al 1,show Fpoly.coeff 1=0 from h1,Polynomial.map_zero]),
  fun hres0 => hres_rat ?_⟩
 rw[al 0,al 1,Polynomial.natDegree_map_eq_of_injective ak,
  Polynomial.natDegree_map_eq_of_injective ak,Polynomial.resultant_map_map,hres0,map_zero]
