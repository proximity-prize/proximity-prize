import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ukI
open Polynomial ubi ubw umb ucq
open ubl
open ukM (A)
open u1Q (enabled upper a8U u5v cMx cMy cMw)
open usf
open Og
open uke
open u1P
open ubx (linePow ufs)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BCHKSSubstitutionVanish uiw Fa
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
lemma ibE(d m s W_F D_ZF b e a δNum δDen:ℕ)
  (hm:0 < m)(hd:d<=s)(J:0<a)(H:0<δNum)(G:0<δDen)
  (C:(W_F:ℚ)/(wY:ℚ)<=(e:ℚ)/(a:ℚ))
  (k:Idx->ℕ)
  (L:(δNum:ℚ)/(δDen:ℚ) <
   aqM d m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,al3 d m s (k i))/(N:ℚ)):
  ∃ D_Z':ℕ,
   D_ZF<=D_Z' /\
   b*((2*A*m-1)/wY)<=D_Z' /\
   ((D_Z':ℚ)<=max ((D_ZF:ℚ)+(b:ℚ)*(((2*A*m-1)/wY:ℕ):ℚ))
    ((((rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
      (b:ℚ)*(((2*A*m-1)/wY:ℕ):ℚ) *
       ((udw wY (2*A*m-1) s -
        udw wY ((2*A*m-1)-aSS (e*wY) a) (s-d):ℕ):ℚ)/(N:ℚ)) /
     (((m:ℚ)*(m:ℚ))*((δNum:ℚ)/(δDen:ℚ))))+1)) /\
   (Fintype.card Idx*rankKerD m s*(D_Z'+1) +
     b*(udw wY (2*A*m-1) s-udw wY (2*A*m-1-W_F) (s-d)) *
      ((2*A*m-1)/wY) <
    (udw wY (2*A*m-1) s-udw wY (2*A*m-1-W_F) (s-d))*(D_Z'+1) +
    (∑ i:Idx,rankKerD (m-k i) (s-d))*(D_Z'-D_ZF+1)):=by
 let W:=2*A*m-1
 let ΔV:=udw wY W s-udw wY (W-W_F) (s-d)
 let δ:ℚ:=(δNum:ℚ)/(δDen:ℚ)
 have V:(0:ℚ)<δ:=div_pos (by exact_mod_cast H) (by exact_mod_cast G)
 have j:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have U:(0:ℚ)<(m:ℚ):=by exact_mod_cast hm
 have h:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by positivity
 let f:ℚ:=
  ((rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
   (b:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ)) /
   (((m:ℚ)*(m:ℚ))*δ)
 have r:0<=f:=by dsimp[f];positivity
 let D_Z':ℕ:=max (D_ZF+b*(W/wY)) (Nat.floor f+1)
 have o:D_ZF<=D_Z':=(Nat.le_add_right _ _).trans (le_max_left _ _)
 have E:b*(W/wY)<=D_Z':=(Nat.le_add_left _ _).trans (le_max_left _ _)
 have w:W_F<=aSS (e*wY) a:=hUv J C
 have B:ΔV<=udw wY W s -
   udw wY (W-aSS (e*wY) a) (s-d):=by
  have S:W-aSS (e*wY) a<=W-W_F:=Nat.sub_le_sub_left w W
  have K:=bNf wY (s-d) (by norm_num[wY]) S
  exact Nat.sub_le_sub_left K _
 have v:(D_Z':ℚ)<=max ((D_ZF:ℚ)+(b:ℚ)*((W/wY:ℕ):ℚ))
   ((((rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
     (b:ℚ)*((W/wY:ℕ):ℚ) *
      ((udw wY W s -
       udw wY (W-aSS (e*wY) a) (s-d):ℕ):ℚ)/(N:ℚ)) /
    (((m:ℚ)*(m:ℚ))*δ))+1):=by
  dsimp only[D_Z']
  rw[Nat.cast_max]
  apply max_le_max
  ·push_cast;exact le_rfl
  ·have wc:(Nat.floor f:ℚ)<=f:=Nat.floor_le r
   have T:(ΔV:ℚ)<=((udw wY W s -
     udw wY (W-aSS (e*wY) a) (s-d):ℕ):ℚ):=by
    exact_mod_cast B
   have R:f <=
     ((rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
      (b:ℚ)*((W/wY:ℕ):ℚ) *
       ((udw wY W s -
        udw wY (W-aSS (e*wY) a) (s-d):ℕ):ℚ)/(N:ℚ)) /
     (((m:ℚ)*(m:ℚ))*δ):=by
    dsimp only[f]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1:(b:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ) <=
      (b:ℚ)*((W/wY:ℕ):ℚ) *
       ((udw wY W s -
        udw wY (W-aSS (e*wY) a) (s-d):ℕ):ℚ)/(N:ℚ):=by
     apply div_le_div_of_nonneg_right _ j.le
     exact mul_le_mul_of_nonneg_left T (by positivity)
    linarith
   push_cast;linarith
 have O:=hTE d m s W_F hm (c:=(W_F:ℚ)/(wY:ℚ)) (by
  have wa:(wY:ℚ)≠0:=by norm_num[wY]
  rw[div_mul_cancel₀ _ wa])
 have y:(∑ i:Idx,al3 d m s (k i))/(N:ℚ)=
   (∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ))/((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
  unfold al3
  rw[<- Finset.sum_div,div_div];ring_nf
 have u:δ<(ΔV:ℚ)/((N:ℚ)*(m:ℚ)*(m:ℚ)) -
   (∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ))/((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
  rw[<- y];exact lt_of_lt_of_le L (sub_le_sub_right O _)
 have h1:((N:ℚ)*(m:ℚ)*(m:ℚ))*δ <
   (ΔV:ℚ) - ∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ):=by
  have:=mul_lt_mul_of_pos_left u h
  rw[mul_sub,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne'] at this
  exact this
 have p:(0:ℚ)<((D_Z':ℚ)+1):=by positivity
 have h2:(N:ℚ)*(((D_Z':ℚ)+1)*((m:ℚ)*(m:ℚ)*δ)) <
   ((D_Z':ℚ)+1)*((ΔV:ℚ) - ∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ)):=by
  have:=mul_lt_mul_of_pos_left h1 p
  linarith
 have x:f<(D_Z':ℚ)+1:=by
  have wb:f<(Nat.floor f:ℚ)+1:=Nat.lt_floor_add_one f
  have F:((Nat.floor f+1:ℕ):ℚ)<=(D_Z':ℚ):=by exact_mod_cast le_max_right _ _
  push_cast at F;linarith
 have q:(rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
   (b:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ) <=
   ((D_Z':ℚ)+1)*((m:ℚ)*(m:ℚ)*δ):=by
  have P:(0:ℚ)<(m:ℚ)*(m:ℚ)*δ:=by positivity
  exact(div_le_iff₀ P).mp x.le
 have h3:(N:ℚ)*(rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
   (b:ℚ)*(ΔV:ℚ)*((W/wY:ℕ):ℚ) <=
   (N:ℚ)*(((D_Z':ℚ)+1)*((m:ℚ)*(m:ℚ)*δ)):=by
  have:=mul_le_mul_of_nonneg_left q j.le
  rw[mul_add,show (N:ℚ)*((b:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ))=
   (b:ℚ)*(ΔV:ℚ)*((W/wY:ℕ):ℚ) by field_simp[j.ne']] at this
  linarith
 have g:Fintype.card Idx=N:=BinaryIRSProfile.card_index
 have t: ∀ i:Idx,rankKerD (m-k i) (s-d)<=rankKerD m s:=fun i=>
  (u04 (s-d) (Nat.sub_le m (k i))).trans (cpu m (Nat.sub_le s d))
 have l: ∀ i:Idx,rankKerD (m-k i) (s-d)<=rankKerD m (s-d):=fun i=>
  u04 (s-d) (Nat.sub_le m (k i))
 have z:(∑ i:Idx,(rankKerD (m-k i) (s-d):ℚ))<=(N:ℚ)*(rankKerD m (s-d):ℚ):=by
  calc
   _ <= ∑ _i:Idx,(rankKerD m (s-d):ℚ):=Finset.sum_le_sum fun i _=>by exact_mod_cast l i
   _=(Fintype.card Idx:ℚ)*(rankKerD m (s-d):ℚ):=by simp
   _=(N:ℚ)*(rankKerD m (s-d):ℚ):=by rw[g]
 have n:(∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ))=
   (N:ℚ)*(rankKerD m s:ℚ) - ∑ i:Idx,(rankKerD (m-k i) (s-d):ℚ):=by
  have M: ∀ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ)=
    (rankKerD m s:ℚ)-(rankKerD (m-k i) (s-d):ℚ):=fun i=>Nat.cast_sub (t i)
  simp_rw[M,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,g]
 have D:((Fintype.card Idx*rankKerD m s*(D_Z'+1)+b*ΔV*(W/wY):ℕ):ℚ) <
   ((ΔV*(D_Z'+1)+(∑ i:Idx,rankKerD (m-k i) (s-d))*(D_Z'-D_ZF+1):ℕ):ℚ):=by
  rw[g]
  push_cast
  rw[Nat.cast_sub o]
  have I:(0:ℚ)<=(D_ZF:ℚ):=Nat.cast_nonneg _
  have Q:=mul_le_mul_of_nonneg_right z I
  rw[n] at h2
  linarith
 exact⟨D_Z',o,E,v,by exact_mod_cast D⟩
lemma hFB
  (n o:Idx->Fld){d m s W_F D_ZF f g c δNum δDen:ℕ}
  (wf:a5h d m s g c δNum δDen f=true)
  (V:f=1\/f=2)
  (wk:1<=d)(wg:d<=s)(hm:0 < m)
  (K:0<c)(E:0<δNum)(D:0<δDen)
  (M:d*(wY-1)<=W_F)
  (x:(W_F:ℚ)/(wY:ℚ)<=(g:ℚ)/(c:ℚ))
  (b:KerDIdx wY W_F d->Polynomial Fld)
  (U:Irreducible (adY (∑ e:KerDIdx wY W_F d,cC (b e)*ucS e.1)))
  (t:(∑ e:KerDIdx wY W_F d,cC (b e)*ucS e.1).natDegree=d)
  (w:wdeg wY (∑ e:KerDIdx wY W_F d,cC (b e)*ucS e.1)=W_F)
  (y:wYZ f (∑ e:KerDIdx wY W_F d,cC (b e)*ucS e.1)<=D_ZF)
  (k:Idx->ℕ)
  (r: ∀ i:Idx,
   let Fi:= ∑ e:KerDIdx wY W_F d,locC (b e)*udF (C (BinaryIRSProfile.domain i)) (linePow n o f i) e.1
   twOrdGE Fi (k i)/\(k i < m -> ∃ p q,p+q=k i/\acO Fi p q≠0))
  (W:(δNum:ℚ)/(δDen:ℚ) <
   aqM d m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,al3 d m s (k i))/(N:ℚ))
  (S:Finset Fld)(P:Fld->Polynomial Fld)(Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (H: ∀ z∈S,evalContact (ubu (∑ e:KerDIdx wY W_F d,cC (b e)*ucS e.1) z) (P z)=0)
  (L: ∀ z∈S,A<=(Az z).card)
  (B: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=n i+z^f*o i)
  (we: ∀ z∈S,ufs n o (Az z))
  (wb:D_ZF<=(u8m d)):
  (S.card:ℚ)<=(bOr d:ℚ):=by
 let l:ContactPoly (Polynomial Fld):= ∑ e:KerDIdx wY W_F d,cC (b e)*ucS e.1
 have wc:l≠0:=by
  intro h0;exact U.ne_zero (by change adY l=0;rw[h0,map_zero])
 let h:Idx->ℕ:=fun i=>min (k i) m
 have Q: ∀ i,al3 d m s (h i)=al3 d m s (k i):=by
  intro i;unfold al3 h
  have:m-min (k i) m=m-k i:=by omega
  rw[this]
 have v:(δNum:ℚ)/(δDen:ℚ) <
   aqM d m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,al3 d m s (h i))/(N:ℚ):=by
  simpa only[Q] using W
 obtain⟨D_Z',hDZ_le,hqW_le,hDZ'_le,hsurp_int⟩:=
  ibE d m s W_F D_ZF f g c δNum δDen hm wg K E D x h v
 have R: ∀ i:Idx,(linePow n o f i).natDegree<=f:=by
  intro i;unfold linePow
  refine(natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact natDegree_mul_le.trans (by simp)
 have u: ∀ i:Idx,
   let Fi:= ∑ e:KerDIdx wY W_F d,locC (b e)*udF (C (BinaryIRSProfile.domain i)) (linePow n o f i) e.1
   h i<=m/\(h i < m->twOrdGE Fi (h i)/\∃ p q,p+q=h i/\acO Fi p q≠0):=by
  intro i;dsimp only[h]
  refine⟨Nat.min_le_right _ _,fun wn=> ?_⟩
  have wh:k i < m:=by omega
  have wl:min (k i) m=k i:=Nat.min_eq_left wh.le
  rw[wl];exact⟨(r i).1,(r i).2 wh⟩
 obtain⟨G,hGne,_,hGdeg,hGwdeg,_,hGZ,hndvd,hGvan,_,_,_,_⟩:=
  fqU BinaryIRSProfile.domain (linePow n o f)
   (by norm_num[wY]) wg hDZ_le hqW_le R b y wc t w h u hsurp_int
 let Φ:Polynomial (Polynomial (Polynomial Fld)):=Polynomial.resultant l G d s
 have wa:Φ≠0:=cL7 l G d s U t wk hGdeg hGne hndvd
 have I:W_F<=aSS (g*wY) c:=hUv K x
 have J:Fe.Gl.tG Φ wY <=
   d*(2*A*m-1)+s*(W_F-d*(wY-1)):=
  uu4 l G wY W_F (2*A*m-1) d s (le_of_eq w) hGwdeg M
 have wd:Fe.Gl.tG Φ wY <=
   d*(2*A*m-1)+s*(aSS (g*wY) c-d*(wY-1)):=
  J.trans (Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.sub_le_sub_right I _)) _)
 have hB:Φ.natDegree <=
   (d*(2*A*m-1)+s*(aSS (g*wY) c-d*(wY-1)))/wY:=
  (egX Φ wY (by norm_num[wY])).trans (Nat.div_le_div_right wd)
 have hH: ∀ j a,((Φ.coeff j).coeff a).natDegree<=d*D_Z'+s*D_ZF:=
  dhQ l G d s D_ZF D_Z' (unG y) hGZ
 have O: ∀ z∈S,triEval Φ z (P z)=0:=by
  intro z F
  have wi:evalContact (ubu G z) (P z)=0:=by
   refine hGvan A (by norm_num[A];omega) z (P z) (hP z F) (Az z) (L z F) (fun i hi=> ?_) (H z F)
   rw[(B z F i).mp hi]
   simp[linePow];ring
  exact uxP l G d s (le_of_eq t) hGdeg (by omega) z (P z) (H z F) wi
 have T:(D_ZF:ℚ)<=((u8m d:ℕ):ℚ):=by exact_mod_cast wb
 have ht:(D_Z':ℚ)<=(cqX d m s g c δNum δDen f:ℚ):=by
  refine hDZ'_le.trans ?_
  unfold cqX dtW
  simp only[mez,u8M]
  rw[Nat.cast_max]
  apply max_le_max
  ·push_cast
   exact add_le_add T le_rfl
  ·refine(add_le_add ?_ (le_rfl:(1:ℚ)<=1)).trans (lkj _ _ _ _ _ _ _ _ hm E D)
   apply div_le_div_of_nonneg_right _ (by positivity)
   exact add_le_add (mul_le_mul_of_nonneg_left T (Nat.cast_nonneg _)) le_rfl
 have wm:D_Z'<=cqX d m s g c δNum δDen f:=by exact_mod_cast ht
 have wj: ∀ j a,((Φ.coeff j).coeff a).natDegree <=
   d*cqX d m s g c δNum δDen f+s*(u8m d):=by
  intro j a
  exact(hH j a).trans (Nat.add_le_add (Nat.mul_le_mul_left d wm) (Nat.mul_le_mul_left s wb))
 have hq:1<=f:=by rcases V with rfl | rfl<;>decide
 exact(urM.un4 n o f hq Φ _ _ wa hB wj S P Az
  hP O L (fun z F i hi=>(B z F i).mp hi) we).trans (hG8 wf).1
