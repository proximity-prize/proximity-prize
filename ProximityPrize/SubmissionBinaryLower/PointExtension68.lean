import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ukI
open Polynomial ubi ubw umb ucq
open ubl
open ukM (A)
open u1Q (enabled upper upperSafe u5v uACb uACc uACa)
open usf
open udo
open uke
open u1P
open ubx (linePow ufs)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
theorem jdD (d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen:ℕ)
  (hm:0 < m) (hd:d<=s) (aD:0<cHiDen) (hδNum:0<δNum) (hδDen:0<δDen)
  (hWF_hi:(W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ))
  (k:Idx->ℕ)
  (aF:(δNum:ℚ)/(δDen:ℚ) <
   vquotLbQ d m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,kgI d m s (k i))/(N:ℚ)):
  ∃ D_Z':ℕ,
   D_ZF<=D_Z'/\
   q₀*((2*A*m-1)/wY)<=D_Z'/\
   ((D_Z':ℚ)<=max ((D_ZF:ℚ)+(q₀:ℚ)*(((2*A*m-1)/wY:ℕ):ℚ))
    ((((Jcl m (s-d):ℚ)*(D_ZF:ℚ) +
      (q₀:ℚ)*(((2*A*m-1)/wY:ℕ):ℚ) *
       ((udw wY (2*A*m-1) s -
        udw wY ((2*A*m-1)-kgJ (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ)/(N:ℚ)) /
     (((m:ℚ)*(m:ℚ))*((δNum:ℚ)/(δDen:ℚ))))+1))/\
   (Fintype.card Idx*Jcl m s*(D_Z'+1) +
     q₀*(udw wY (2*A*m-1) s-udw wY (2*A*m-1-W_F) (s-d)) *
      ((2*A*m-1)/wY) <
    (udw wY (2*A*m-1) s-udw wY (2*A*m-1-W_F) (s-d))*(D_Z'+1) +
    (∑ i:Idx,Jcl (m-k i) (s-d))*(D_Z' - D_ZF+1)):=by
 let W:=2*A*m-1
 let ΔV:=udw wY W s-udw wY (W-W_F) (s-d)
 let δ:ℚ:=(δNum:ℚ)/(δDen:ℚ)
 have hδpos:(0:ℚ)<δ:=div_pos (by exact_mod_cast hδNum) (by exact_mod_cast hδDen)
 have ai:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have hmQpos:(0:ℚ)<(m:ℚ):=by exact_mod_cast hm
 have a8:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by positivity
 let rhsQ:ℚ:=
  ((Jcl m (s-d):ℚ)*(D_ZF:ℚ) +
   (q₀:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ)) /
   (((m:ℚ)*(m:ℚ))*δ)
 have al:0<=rhsQ:=by dsimp[rhsQ];positivity
 let D_Z':ℕ:=max (D_ZF+q₀*(W/wY)) (Nat.floor rhsQ+1)
 have aj:D_ZF<=D_Z':=(Nat.le_add_right _ _).trans (le_max_left _ _)
 have aA:q₀*(W/wY)<=D_Z':=(Nat.le_add_left _ _).trans (le_max_left _ _)
 have aq:W_F<=kgJ (cHiNum*wY) cHiDen:=kQb aD hWF_hi
 have hΔV_le:ΔV<=udw wY W s -
   udw wY (W-kgJ (cHiNum*wY) cHiDen) (s-d):=by
  have hsub:W-kgJ (cHiNum*wY) cHiDen<=W-W_F:=Nat.sub_le_sub_left aq W
  have aC:=uACd wY (s-d) (by norm_num[wY]) hsub
  exact Nat.sub_le_sub_left aC _
 have hDZ'_le:(D_Z':ℚ)<=max ((D_ZF:ℚ)+(q₀:ℚ)*((W/wY:ℕ):ℚ))
   ((((Jcl m (s-d):ℚ)*(D_ZF:ℚ) +
     (q₀:ℚ)*((W/wY:ℕ):ℚ) *
      ((udw wY W s -
       udw wY (W-kgJ (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ)/(N:ℚ)) /
    (((m:ℚ)*(m:ℚ))*δ))+1):=by
  dsimp only[D_Z']
  rw[Nat.cast_max]
  apply max_le_max
  ·push_cast;exact le_rfl
  ·have hfl:(Nat.floor rhsQ:ℚ)<=rhsQ:=Nat.floor_le al
   have hΔQ:(ΔV:ℚ)<=((udw wY W s -
     udw wY (W-kgJ (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ):=by
    exact_mod_cast hΔV_le
   have hrhs_le:rhsQ<=
     ((Jcl m (s-d):ℚ)*(D_ZF:ℚ) +
      (q₀:ℚ)*((W/wY:ℕ):ℚ) *
       ((udw wY W s -
        udw wY (W-kgJ (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ)/(N:ℚ)) /
     (((m:ℚ)*(m:ℚ))*δ):=by
    dsimp only[rhsQ]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1:(q₀:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ)<=
      (q₀:ℚ)*((W/wY:ℕ):ℚ) *
       ((udw wY W s -
        udw wY (W-kgJ (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ)/(N:ℚ):=by
     apply div_le_div_of_nonneg_right _ ai.le
     exact mul_le_mul_of_nonneg_left hΔQ (by positivity)
    linarith
   push_cast;linarith
 have aH:=klw d m s W_F hm (c:=(W_F:ℚ)/(wY:ℚ)) (by
  have aN:(wY:ℚ)≠0:=by norm_num[wY]
  rw[div_mul_cancel₀ _ aN])
 have av:(∑ i:Idx,kgI d m s (k i))/(N:ℚ) =
   (∑ i:Idx,((Jcl m s-Jcl (m-k i) (s-d):ℕ):ℚ))/((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
  unfold kgI
  rw[← Finset.sum_div,div_div];ring_nf
 have ap:δ<(ΔV:ℚ)/((N:ℚ)*(m:ℚ)*(m:ℚ)) -
   (∑ i:Idx,((Jcl m s-Jcl (m-k i) (s-d):ℕ):ℚ))/((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
  rw[← av];exact lt_of_lt_of_le aF (sub_le_sub_right aH _)
 have h1:((N:ℚ)*(m:ℚ)*(m:ℚ))*δ <
   (ΔV:ℚ) - ∑ i:Idx,((Jcl m s-Jcl (m-k i) (s-d):ℕ):ℚ):=by
  have:=mul_lt_mul_of_pos_left ap a8
  rw[mul_sub,mul_div_cancel₀ _ a8.ne',mul_div_cancel₀ _ a8.ne'] at this
  exact this
 have ao:(0:ℚ)<((D_Z':ℚ)+1):=by positivity
 have h2:(N:ℚ)*(((D_Z':ℚ)+1)*((m:ℚ)*(m:ℚ)*δ)) <
   ((D_Z':ℚ)+1)*((ΔV:ℚ) - ∑ i:Idx,((Jcl m s-Jcl (m-k i) (s-d):ℕ):ℚ)):=by
  have:=mul_lt_mul_of_pos_left h1 ao
  linarith
 have hlt_DZ':rhsQ<(D_Z':ℚ)+1:=by
  have h1':rhsQ<(Nat.floor rhsQ:ℚ)+1:=Nat.lt_floor_add_one rhsQ
  have h2':((Nat.floor rhsQ+1:ℕ):ℚ)<=(D_Z':ℚ):=by exact_mod_cast le_max_right _ _
  push_cast at h2';linarith
 have am:(Jcl m (s-d):ℚ)*(D_ZF:ℚ) +
   (q₀:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ)<=
   ((D_Z':ℚ)+1)*((m:ℚ)*(m:ℚ)*δ):=by
  have aK:(0:ℚ)<(m:ℚ)*(m:ℚ)*δ:=by positivity
  exact (div_le_iff₀ aK).mp hlt_DZ'.le
 have h3:(N:ℚ)*(Jcl m (s-d):ℚ)*(D_ZF:ℚ) +
   (q₀:ℚ)*(ΔV:ℚ)*((W/wY:ℕ):ℚ)<=
   (N:ℚ)*(((D_Z':ℚ)+1)*((m:ℚ)*(m:ℚ)*δ)):=by
  have:=mul_le_mul_of_nonneg_left am ai.le
  rw[mul_add,show (N:ℚ)*((q₀:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ)) =
   (q₀:ℚ)*(ΔV:ℚ)*((W/wY:ℕ):ℚ) by field_simp[ai.ne']] at this
  linarith
 have a7:Fintype.card Idx=N:=BinaryIRSProfile.card_index
 have ak: ∀ i:Idx,Jcl (m-k i) (s-d)<=Jcl m s:=fun i=>
  (u04 (s-d) (Nat.sub_le m (k i))).trans (Jor m (Nat.sub_le s d))
 have a9: ∀ i:Idx,Jcl (m-k i) (s-d)<=Jcl m (s-d):=fun i=>
  u04 (s-d) (Nat.sub_le m (k i))
 have aw:(∑ i:Idx,(Jcl (m-k i) (s-d):ℚ))<=(N:ℚ)*(Jcl m (s-d):ℚ):=by
  calc
   _<= ∑ _i:Idx,(Jcl m (s-d):ℚ):=Finset.sum_le_sum fun i _=> by exact_mod_cast a9 i
   _=(Fintype.card Idx:ℚ)*(Jcl m (s-d):ℚ):=by simp
   _=(N:ℚ)*(Jcl m (s-d):ℚ):=by rw[a7]
 have ab:(∑ i:Idx,((Jcl m s-Jcl (m-k i) (s-d):ℕ):ℚ)) =
   (N:ℚ)*(Jcl m s:ℚ) - ∑ i:Idx,(Jcl (m-k i) (s-d):ℚ):=by
  have aG: ∀ i:Idx,((Jcl m s-Jcl (m-k i) (s-d):ℕ):ℚ) =
    (Jcl m s:ℚ)-(Jcl (m-k i) (s-d):ℚ):=fun i=> Nat.cast_sub (ak i)
  simp_rw[aG,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,a7]
 have aB:((Fintype.card Idx*Jcl m s*(D_Z'+1)+q₀*ΔV*(W/wY):ℕ):ℚ) <
   ((ΔV*(D_Z'+1)+(∑ i:Idx,Jcl (m-k i) (s-d))*(D_Z' - D_ZF+1):ℕ):ℚ):=by
  rw[a7]
  push_cast
  rw[Nat.cast_sub aj]
  have aI:(0:ℚ)<=(D_ZF:ℚ):=Nat.cast_nonneg _
  have hmul_sd:=mul_le_mul_of_nonneg_right aw aI
  rw[ab] at h2
  linarith
 exact ⟨D_Z',aj,aA,hDZ'_le,by exact_mod_cast aB⟩
theorem KcC
  (u₀ u₁:Idx->Fld) {d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen:ℕ}
  (aN:kl6 d m s cHiNum cHiDen δNum δDen q₀=true)
  (hq₀:q₀=1\/q₀=2)
  (aR:1<=d) (aK:d<=s) (hm:0 < m)
  (ao:0<cHiDen) (hδNum:0<δNum) (hδDen:0<δDen)
  (hWF_lo:d*(wY-1)<=W_F)
  (hWF_hi:(W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ))
  (f_coord:Jsx wY W_F d->Polynomial Fld)
  (aF:Irreducible (kd2 (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)))
  (ab:(∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1).natDegree=d)
  (al:wdeg wY (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)=W_F)
  (ak:wYZ q₀ (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)<=D_ZF)
  (k:Idx->ℕ)
  (a7: ∀ i:Idx,
   let Fi:= ∑ e:Jsx wY W_F d,JQF (f_coord e)*udF (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) e.1
   JsG Fi (k i)/\(k i < m-> ∃ p q,p+q=k i/\JQK Fi p q≠0))
  (aI:(δNum:ℚ)/(δDen:ℚ) <
   vquotLbQ d m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,kgI d m s (k i))/(N:ℚ))
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hFvan: ∀ z∈S,Jsy (ubu (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1) z) (P z)=0)
  (am: ∀ z∈S,A<=(Az z).card)
  (aj: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (aP: ∀ z∈S,ufs u₀ u₁ (Az z))
  (aO:D_ZF<=(u8m d)):
  (S.card:ℚ)<=(klm d:ℚ):=by
 let Fpoly:Jf9 (Polynomial Fld):= ∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1
 have aM:Fpoly≠0:=by
  intro h0;exact aF.ne_zero (by change kd2 Fpoly=0;rw[h0,map_zero])
 let k_cap:Idx->ℕ:=fun i=> min (k i) m
 have aC: ∀ i,kgI d m s (k_cap i)=kgI d m s (k i):=by
  intro i;unfold kgI k_cap
  have:m-min (k i) m=m-k i:=by omega
  rw[this]
 have ai:(δNum:ℚ)/(δDen:ℚ) <
   vquotLbQ d m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,kgI d m s (k_cap i))/(N:ℚ):=by
  simpa only [aC] using aI
 obtain ⟨D_Z',av,aB,hDZ'_le,a9⟩:=
  jdD d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen hm aK ao hδNum hδDen hWF_hi k_cap ai
 have aD: ∀ i:Idx,(linePow u₀ u₁ q₀ i).natDegree<=q₀:=by
  intro i;unfold linePow
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact natDegree_mul_le.trans (by simp)
 have a8: ∀ i:Idx,
   let Fi:= ∑ e:Jsx wY W_F d,JQF (f_coord e)*udF (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) e.1
   k_cap i<=m/\(k_cap i < m->JsG Fi (k_cap i)/\∃ p q,p+q=k_cap i/\JQK Fi p q≠0):=by
  intro i;dsimp only[k_cap]
  refine ⟨Nat.min_le_right _ _,fun hlt=> ?_⟩
  have aL:k i < m:=by omega
  have aS:min (k i) m=k i:=Nat.min_eq_left aL.le
  rw[aS];exact ⟨(a7 i).1,(a7 i).2 aL⟩
 obtain ⟨G,aQ,_,aq,aw,_,aU,aJ,aH,_,_,_,_⟩:=
  uAeB BinaryIRSProfile.domain (linePow u₀ u₁ q₀)
   (by norm_num[wY]) aK av aB aD f_coord ak aM ab al k_cap a8 a9
 let Φ:Polynomial (Polynomial (Polynomial Fld)):=Polynomial.resultant Fpoly G d s
 have hΦne:Φ≠0:=kd4 Fpoly G d s aF ab aR aq aQ aJ
 have ap:W_F<=kgJ (cHiNum*wY) cHiDen:=kQb ao hWF_hi
 have hWΦ_WF:ucT.Weighted.ubm Φ wY<=
   d*(2*A*m-1)+s*(W_F-d*(wY-1)):=
  uu4 Fpoly G wY W_F (2*A*m-1) d s (le_of_eq al) aw hWF_lo
 have hWΦ:ucT.Weighted.ubm Φ wY<=
   d*(2*A*m-1)+s*(kgJ (cHiNum*wY) cHiDen-d*(wY-1)):=
  hWΦ_WF.trans (Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.sub_le_sub_right ap _)) _)
 have hB:Φ.natDegree<=
   (d*(2*A*m-1)+s*(kgJ (cHiNum*wY) cHiDen-d*(wY-1)))/wY:=
  (kda Φ wY (by norm_num[wY])).trans (Nat.div_le_div_right hWΦ)
 have hH: ∀ j a,((Φ.coeff j).coeff a).natDegree<=d*D_Z'+s*D_ZF:=
  kd7 Fpoly G d s D_ZF D_Z' (unG ak) aU
 have aA: ∀ z∈S,triEval Φ z (P z)=0:=by
  intro z hz
  have aW:Jsy (ubu G z) (P z)=0:=by
   refine aH A (by norm_num[A];omega) z (P z) (hP z hz) (Az z) (am z hz) (fun i hi=> ?_) (hFvan z hz)
   rw[(aj z hz i).mp hi]
   simp[linePow];ring
  exact uxP Fpoly G d s (le_of_eq ab) aq (by omega) z (P z) (hFvan z hz) aW
 have aG:(D_ZF:ℚ)<=((u8m d:ℕ):ℚ):=by exact_mod_cast aO
 have ht:(D_Z':ℚ)<=(kld d m s cHiNum cHiDen δNum δDen q₀:ℚ):=by
  refine hDZ'_le.trans ?_
  unfold kld klf
  simp only [kly,u8M]
  rw[Nat.cast_max]
  apply max_le_max
  ·push_cast
   exact add_le_add aG le_rfl
  ·refine (add_le_add ?_ (le_rfl:(1:ℚ)<=1)).trans (klz _ _ _ _ _ _ _ _ hm hδNum hδDen)
   apply div_le_div_of_nonneg_right _ (by positivity)
   exact add_le_add (mul_le_mul_of_nonneg_left aG (Nat.cast_nonneg _)) le_rfl
 have aV:D_Z'<=kld d m s cHiNum cHiDen δNum δDen q₀:=by exact_mod_cast ht
 have aT: ∀ j a,((Φ.coeff j).coeff a).natDegree<=
   d*kld d m s cHiNum cHiDen δNum δDen q₀+s*(u8m d):=by
  intro j a
  exact (hH j a).trans (Nat.add_le_add (Nat.mul_le_mul_left d aV) (Nat.mul_le_mul_left s aO))
 have hq:1<=q₀:=by rcases hq₀ with rfl|rfl<;>decide
 exact (urM.un4 u₀ u₁ q₀ hq Φ _ _ hΦne hB aT S P Az
  hP aA am (fun z hz i hi=> (aj z hz i).mp hi) aP).trans (klx aN).1
