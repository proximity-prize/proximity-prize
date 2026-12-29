import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false
set_option linter.all false
noncomputable section
section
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
local notation "Fld" =>BinaryIRSProfile.Field
local notation "Idx" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
theorem zwE (d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen:ℕ)
  (hm:0 < m) (hd:d<=s) (hcHiD:0<cHiDen) (hδNum:0<δNum) (hδDen:0<δDen)
  (hWF_hi:(W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ))
  (k:Idx->ℕ)
  (hsurp:(δNum:ℚ)/(δDen:ℚ) <
   vquotLbQ d m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,rankDiffQ d m s (k i))/(N:ℚ)):
  ∃ D_Z':ℕ,
   D_ZF<=D_Z'/\
   q₀*((2*A*m-1)/wY)<=D_Z'/\
   ((D_Z':ℚ)<=max ((D_ZF:ℚ)+(q₀:ℚ)*(((2*A*m-1)/wY:ℕ):ℚ))
    ((((rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
      (q₀:ℚ)*(((2*A*m-1)/wY:ℕ):ℚ) *
       ((udw wY (2*A*m-1) s -
        udw wY ((2*A*m-1)-ceilDivNat (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ)/(N:ℚ)) /
     (((m:ℚ)*(m:ℚ))*((δNum:ℚ)/(δDen:ℚ))))+1))/\
   (Fintype.card Idx*rankKerD m s*(D_Z'+1) +
     q₀*(udw wY (2*A*m-1) s-udw wY (2*A*m-1-W_F) (s-d)) *
      ((2*A*m-1)/wY) <
    (udw wY (2*A*m-1) s-udw wY (2*A*m-1-W_F) (s-d))*(D_Z'+1) +
    (∑ i:Idx,rankKerD (m-k i) (s-d))*(D_Z' - D_ZF+1)):=by
 let W:=2*A*m-1
 let ΔV:=udw wY W s-udw wY (W-W_F) (s-d)
 let δ:ℚ:=(δNum:ℚ)/(δDen:ℚ)
 have hδpos:(0:ℚ)<δ:=div_pos (by exact_mod_cast hδNum) (by exact_mod_cast hδDen)
 have hNpos:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have hmQpos:(0:ℚ)<(m:ℚ):=by exact_mod_cast hm
 have hNm2pos:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by positivity
 let rhsQ:ℚ:=
  ((rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
   (q₀:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ)) /
   (((m:ℚ)*(m:ℚ))*δ)
 have hrhsQ_nn:0<=rhsQ:=by dsimp[rhsQ];positivity
 let D_Z':ℕ:=max (D_ZF+q₀*(W/wY)) (Nat.floor rhsQ+1)
 have hDZ_le:D_ZF<=D_Z':=(Nat.le_add_right _ _).trans (le_max_left _ _)
 have hqW_le:q₀*(W/wY)<=D_Z':=(Nat.le_add_left _ _).trans (le_max_left _ _)
 have hWF_cHi:W_F<=ceilDivNat (cHiNum*wY) cHiDen:=uBQJ hcHiD hWF_hi
 have hΔV_le:ΔV<=udw wY W s -
   udw wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d):=by
  have hsub:W-ceilDivNat (cHiNum*wY) cHiDen<=W-W_F:=Nat.sub_le_sub_left hWF_cHi W
  have hmono:=uACd wY (s-d) (by norm_num[wY]) hsub
  exact Nat.sub_le_sub_left hmono _
 have hDZ'_le:(D_Z':ℚ)<=max ((D_ZF:ℚ)+(q₀:ℚ)*((W/wY:ℕ):ℚ))
   ((((rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
     (q₀:ℚ)*((W/wY:ℕ):ℚ) *
      ((udw wY W s -
       udw wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ)/(N:ℚ)) /
    (((m:ℚ)*(m:ℚ))*δ))+1):=by
  dsimp only[D_Z']
  rw[Nat.cast_max]
  apply max_le_max
  ·push_cast;exact le_rfl
  ·have hfl:(Nat.floor rhsQ:ℚ)<=rhsQ:=Nat.floor_le hrhsQ_nn
   have hΔQ:(ΔV:ℚ)<=((udw wY W s -
     udw wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ):=by
    exact_mod_cast hΔV_le
   have hrhs_le:rhsQ <=
     ((rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
      (q₀:ℚ)*((W/wY:ℕ):ℚ) *
       ((udw wY W s -
        udw wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ)/(N:ℚ)) /
     (((m:ℚ)*(m:ℚ))*δ):=by
    dsimp only[rhsQ]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1:(q₀:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ) <=
      (q₀:ℚ)*((W/wY:ℕ):ℚ) *
       ((udw wY W s -
        udw wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ)/(N:ℚ):=by
     apply div_le_div_of_nonneg_right _ hNpos.le
     exact mul_le_mul_of_nonneg_left hΔQ (by positivity)
    linarith
   push_cast;linarith
 have hv_le:=uBP6 d m s W_F hm (c:=(W_F:ℚ)/(wY:ℚ)) (by
  have hwQ:(wY:ℚ)≠0:=by norm_num[wY]
  rw[div_mul_cancel₀ _ hwQ])
 have hrk_sum:(∑ i:Idx,rankDiffQ d m s (k i))/(N:ℚ) =
   (∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ))/((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
  unfold rankDiffQ
  rw[<- Finset.sum_div,div_div];ring_nf
 have hsurp_ex:δ<(ΔV:ℚ)/((N:ℚ)*(m:ℚ)*(m:ℚ)) -
   (∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ))/((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
  rw[<- hrk_sum];exact lt_of_lt_of_le hsurp (sub_le_sub_right hv_le _)
 have h1:((N:ℚ)*(m:ℚ)*(m:ℚ))*δ <
   (ΔV:ℚ) - ∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ):=by
  have:=mul_lt_mul_of_pos_left hsurp_ex hNm2pos
  rw[mul_sub,mul_div_cancel₀ _ hNm2pos.ne',mul_div_cancel₀ _ hNm2pos.ne'] at this
  exact this
 have hDZ1_pos:(0:ℚ)<((D_Z':ℚ)+1):=by positivity
 have h2:(N:ℚ)*(((D_Z':ℚ)+1)*((m:ℚ)*(m:ℚ)*δ)) <
   ((D_Z':ℚ)+1)*((ΔV:ℚ) - ∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ)):=by
  have:=mul_lt_mul_of_pos_left h1 hDZ1_pos
  linarith
 have hlt_DZ':rhsQ<(D_Z':ℚ)+1:=by
  have h1':rhsQ<(Nat.floor rhsQ:ℚ)+1:=Nat.lt_floor_add_one rhsQ
  have h2':((Nat.floor rhsQ+1:ℕ):ℚ)<=(D_Z':ℚ):=by exact_mod_cast le_max_right _ _
  push_cast at h2';linarith
 have hDZ_cond:(rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
   (q₀:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ) <=
   ((D_Z':ℚ)+1)*((m:ℚ)*(m:ℚ)*δ):=by
  have hden:(0:ℚ)<(m:ℚ)*(m:ℚ)*δ:=by positivity
  exact (div_le_iff₀ hden).mp hlt_DZ'.le
 have h3:(N:ℚ)*(rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
   (q₀:ℚ)*(ΔV:ℚ)*((W/wY:ℕ):ℚ) <=
   (N:ℚ)*(((D_Z':ℚ)+1)*((m:ℚ)*(m:ℚ)*δ)):=by
  have:=mul_le_mul_of_nonneg_left hDZ_cond hNpos.le
  rw[mul_add,show (N:ℚ)*((q₀:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ)) =
   (q₀:ℚ)*(ΔV:ℚ)*((W/wY:ℕ):ℚ) by field_simp[hNpos.ne']] at this
  linarith
 have hcardIdx:Fintype.card Idx=N:=BinaryIRSProfile.card_index
 have hrk_le_s: ∀ i:Idx,rankKerD (m-k i) (s-d)<=rankKerD m s:=fun i=>
  (u04 (s-d) (Nat.sub_le m (k i))).trans (uAHZ m (Nat.sub_le s d))
 have hrk_le_sd: ∀ i:Idx,rankKerD (m-k i) (s-d)<=rankKerD m (s-d):=fun i=>
  u04 (s-d) (Nat.sub_le m (k i))
 have hsum_sd:(∑ i:Idx,(rankKerD (m-k i) (s-d):ℚ))<=(N:ℚ)*(rankKerD m (s-d):ℚ):=by
  calc
   _ <= ∑ _i:Idx,(rankKerD m (s-d):ℚ):=Finset.sum_le_sum fun i _=>by exact_mod_cast hrk_le_sd i
   _=(Fintype.card Idx:ℚ)*(rankKerD m (s-d):ℚ):=by simp
   _=(N:ℚ)*(rankKerD m (s-d):ℚ):=by rw[hcardIdx]
 have hsum_diff:(∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ)) =
   (N:ℚ)*(rankKerD m s:ℚ) - ∑ i:Idx,(rankKerD (m-k i) (s-d):ℚ):=by
  have hterm: ∀ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ) =
    (rankKerD m s:ℚ)-(rankKerD (m-k i) (s-d):ℚ):=fun i=>Nat.cast_sub (hrk_le_s i)
  simp_rw[hterm,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcardIdx]
 have hgoalQ:((Fintype.card Idx*rankKerD m s*(D_Z'+1)+q₀*ΔV*(W/wY):ℕ):ℚ) <
   ((ΔV*(D_Z'+1)+(∑ i:Idx,rankKerD (m-k i) (s-d))*(D_Z' - D_ZF+1):ℕ):ℚ):=by
  rw[hcardIdx]
  push_cast
  rw[Nat.cast_sub hDZ_le]
  have hDZF0:(0:ℚ)<=(D_ZF:ℚ):=Nat.cast_nonneg _
  have hmul_sd:=mul_le_mul_of_nonneg_right hsum_sd hDZF0
  rw[hsum_diff] at h2
  linarith
 exact ⟨D_Z',hDZ_le,hqW_le,hDZ'_le,by exact_mod_cast hgoalQ⟩
theorem uAqG
  (u₀ u₁:Idx->Fld) {d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen:ℕ}
  (hchk:wjf d m s cHiNum cHiDen δNum δDen q₀=true)
  (hq₀:q₀=1\/q₀=2)
  (hd1:1<=d) (hds:d<=s) (hm:0 < m)
  (hcHiD:0<cHiDen) (hδNum:0<δNum) (hδDen:0<δDen)
  (hWF_lo:d*(wY-1)<=W_F)
  (hWF_hi:(W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ))
  (f_coord:KerDIdx wY W_F d->Polynomial Fld)
  (hirr:Irreducible (liftCRat (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1)))
  (hFdeg:(∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1).natDegree=d)
  (hFwdeg:wdeg wY (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1)=W_F)
  (hf_wYZ:wYZ q₀ (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1)<=D_ZF)
  (k:Idx->ℕ)
  (hk_exact: ∀ i:Idx,
   let Fi:= ∑ e:KerDIdx wY W_F d,locC (f_coord e)*udF (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) e.1
   twOrdGE Fi (k i)/\(k i < m-> ∃ p q,p+q=k i/\twCoeff Fi p q≠0))
  (hsurp:(δNum:ℚ)/(δDen:ℚ) <
   vquotLbQ d m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,rankDiffQ d m s (k i))/(N:ℚ))
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hFvan: ∀ z∈S,evalContact (ubu (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1) z) (P z)=0)
  (hcard: ∀ z∈S,A<=(Az z).card)
  (hmatch: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (hbad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (hDZ:D_ZF<=(u8m d)):
  (S.card:ℚ)<=(wr2 d:ℚ):=by
 let Fpoly:ContactPoly (Polynomial Fld):= ∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1
 have hFne:Fpoly≠0:=by
  intro h0;exact hirr.ne_zero (by change liftCRat Fpoly=0;rw[h0,map_zero])
 let k_cap:Idx->ℕ:=fun i=>min (k i) m
 have hrk_eq: ∀ i,rankDiffQ d m s (k_cap i)=rankDiffQ d m s (k i):=by
  intro i;unfold rankDiffQ k_cap
  have:m-min (k i) m=m-k i:=by omega
  rw[this]
 have hsurp_cap:(δNum:ℚ)/(δDen:ℚ) <
   vquotLbQ d m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,rankDiffQ d m s (k_cap i))/(N:ℚ):=by
  simpa only [hrk_eq] using hsurp
 obtain ⟨D_Z',hDZ_le,hqW_le,hDZ'_le,hsurp_int⟩:=
  zwE d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen hm hds hcHiD hδNum hδDen hWF_hi k_cap hsurp_cap
 have hy_deg: ∀ i:Idx,(linePow u₀ u₁ q₀ i).natDegree<=q₀:=by
  intro i;unfold linePow
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact natDegree_mul_le.trans (by simp)
 have hk_cap_ex: ∀ i:Idx,
   let Fi:= ∑ e:KerDIdx wY W_F d,locC (f_coord e)*udF (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) e.1
   k_cap i<=m/\(k_cap i < m->twOrdGE Fi (k_cap i)/\∃ p q,p+q=k_cap i/\twCoeff Fi p q≠0):=by
  intro i;dsimp only[k_cap]
  refine ⟨Nat.min_le_right _ _,fun hlt=> ?_⟩
  have hkm:k i < m:=by omega
  have heq:min (k i) m=k i:=Nat.min_eq_left hkm.le
  rw[heq];exact ⟨(hk_exact i).1,(hk_exact i).2 hkm⟩
 obtain ⟨G,hGne,_,hGdeg,hGwdeg,_,hGZ,hndvd,hGvan,_,_,_,_⟩:=
  uAeB BinaryIRSProfile.domain (linePow u₀ u₁ q₀)
   (by norm_num[wY]) hds hDZ_le hqW_le hy_deg f_coord hf_wYZ hFne hFdeg hFwdeg k_cap hk_cap_ex hsurp_int
 let Φ:Polynomial (Polynomial (Polynomial Fld)):=Polynomial.resultant Fpoly G d s
 have hΦne:Φ≠0:=uABr Fpoly G d s hirr hFdeg hd1 hGdeg hGne hndvd
 have hWF_cHi:W_F<=ceilDivNat (cHiNum*wY) cHiDen:=uBQJ hcHiD hWF_hi
 have hWΦ_WF:ucT.Weighted.ubm Φ wY <=
   d*(2*A*m-1)+s*(W_F-d*(wY-1)):=
  uu4 Fpoly G wY W_F (2*A*m-1) d s (le_of_eq hFwdeg) hGwdeg hWF_lo
 have hWΦ:ucT.Weighted.ubm Φ wY <=
   d*(2*A*m-1)+s*(ceilDivNat (cHiNum*wY) cHiDen-d*(wY-1)):=
  hWΦ_WF.trans (Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.sub_le_sub_right hWF_cHi _)) _)
 have hB:Φ.natDegree <=
   (d*(2*A*m-1)+s*(ceilDivNat (cHiNum*wY) cHiDen-d*(wY-1)))/wY:=
  (uAVb Φ wY (by norm_num[wY])).trans (Nat.div_le_div_right hWΦ)
 have hH: ∀ j a,((Φ.coeff j).coeff a).natDegree<=d*D_Z'+s*D_ZF:=
  uAEf Fpoly G d s D_ZF D_Z' (unG hf_wYZ) hGZ
 have hcurve: ∀ z∈S,triEval Φ z (P z)=0:=by
  intro z hz
  have hGz:evalContact (ubu G z) (P z)=0:=by
   refine hGvan A (by norm_num[A];omega) z (P z) (hP z hz) (Az z) (hcard z hz) (fun i hi=> ?_) (hFvan z hz)
   rw[(hmatch z hz i).mp hi]
   simp[linePow];ring
  exact uxP Fpoly G d s (le_of_eq hFdeg) hGdeg (by omega) z (P z) (hFvan z hz) hGz
 have hDZQ:(D_ZF:ℚ)<=((u8m d:ℕ):ℚ):=by exact_mod_cast hDZ
 have ht:(D_Z':ℚ)<=(wou d m s cHiNum cHiDen δNum δDen q₀:ℚ):=by
  refine hDZ'_le.trans ?_
  unfold wou wo9
  simp only [uD06,u8M]
  rw[Nat.cast_max]
  apply max_le_max
  ·push_cast
   exact add_le_add hDZQ le_rfl
  ·refine (add_le_add ?_ (le_rfl:(1:ℚ)<=1)).trans (uBXA _ _ _ _ _ _ _ _ hm hδNum hδDen)
   apply div_le_div_of_nonneg_right _ (by positivity)
   exact add_le_add (mul_le_mul_of_nonneg_left hDZQ (Nat.cast_nonneg _)) le_rfl
 have htN:D_Z'<=wou d m s cHiNum cHiDen δNum δDen q₀:=by exact_mod_cast ht
 have hHZ: ∀ j a,((Φ.coeff j).coeff a).natDegree <=
   d*wou d m s cHiNum cHiDen δNum δDen q₀+s*(u8m d):=by
  intro j a
  exact (hH j a).trans (Nat.add_le_add (Nat.mul_le_mul_left d htN) (Nat.mul_le_mul_left s hDZ))
 have hq:1<=q₀:=by rcases hq₀ with rfl | rfl<;>decide
 exact (urM.un4 u₀ u₁ q₀ hq Φ _ _ hΦne hB hHZ S P Az
  hP hcurve hcard (fun z hz i hi=>(hmatch z hz i).mp hi) hbad).trans (uAri hchk).1
end ProximityPrize.SubmissionBinaryLower.ukI
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4900
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
attribute [local irreducible] Ndom
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem total {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182)
  (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (t:Route) (v:G) (hv:A.P=0->v≠0/\
   spatialDegree v<=t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
    ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R)/\
   ∀ x:L,
    let o:=ord x (ext A.layer.next)
    let l:= -ord x (ext (ud5 s q r))
    let a:=ord x (ext (planeMap (D.gj 2)))
    let g:=ord x (ext (planeMap A.G))
    let z:=ord x (ext (planeMap B.den))
    let H:=ord x (ext (udG p q r))
    ∃ J W:ℤ,2*J=o-l+2*z-2*a/\2*W=H-2*a/\
     t.point (g-z) J W (ord x (ext R)) (ord x (ext T)) (ord x v)):
  let k:=spatialDegree (udG p q r)-4*(D.n3:ℤ)
  let l:= -spatialDegree (ud5 s q r)
  let pole:ℤ:=A.secondPhiPoleDegree B
  let i:ℤ:=(D.n0+D.n1:ℕ)
  let a:ℤ:=(D.gj 2).natDegree
  let d:=spatialDegree B.next
  let o:=spatialDegree A.layer.next
  let b:ℤ:=D.n1
  let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
  let y:ℤ:=A.layer.den.natDegree
  let u:ℤ:=max B.num.natDegree B.den.natDegree
  (A.P≠0->0<=6*k-4*l-2*pole+a+11*d-4*o-z+28*i-6*b+3*spatialDegree A.P)/\
  (A.P=0->
   0<=15*k-20*pole+3*a+6*d+2*o-z+50*i-2*b/\z<=o-d+i/\
   ∃ (aux:Bool),∀ flag:Bool,(0<=score flag t k l pole a d o z i b y
    (t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (u-y) (spatialDegree R)) ((ucu.nativeExceptional D:ℤ)+D.n3) (spatialDegree R) (D.n3:ℤ)/\
    0<=ufZ flag t k l pole a d z i b y
    (t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (u-y) (spatialDegree R)) D.n3 (spatialDegree R) (spatialDegree T))/\
    0<=uey aux t k l pole a d o z i b y (spatialDegree R) D.n3
     (t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (u-y) (spatialDegree R))
     (uAWv aux ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T))):=by
 obtain ⟨aux,w,wn,wcap,wpoint⟩:=uDFu A Rn Tn norm t (by
  intro hp ht x
  subst t
  obtain ⟨J,W,_,_,pt⟩:=(hv hp).2.2 x
  exact pt.1)
 let k:=udG p q r
 let u:=ud5 s q r
 let a:=planeMap (D.gj 2)
 let Φ:=ext (A.secondPhi B)
 let pΦ:=(ratModel Φ).denom.roots.toFinset
 let S₁:=support (ext k)∪support (ext u)
 let S₂:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let lead:=((D.gj 2).map jK).roots.toFinset
 let S₃:=(pΦ∪uil D)∪((ui8 D∪lead)∪support (ext A.layer.next))
 let den:=planeMap B.den
 let S₄:=support (ext den)∪(support v∪((support (ext R)∪support (ext T))∪support w))
 let set:=(S₁∪S₂)∪(S₃∪S₄)
 have ck:support (ext k)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cu:support (ext u)⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cf:support (ext B.next)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
 have cp:support (ext A.P)⊆set:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have ca:support (ext a)⊆set:=Finset.subset_union_right.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have cd:support (ext den)⊆set:=Finset.subset_union_left.trans c₄
 have cv:support v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
 have crt:support (ext R)∪support (ext T)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
 have cw:support w⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
 have cr:support (ext R)⊆set:=Finset.subset_union_left.trans crt
 have tsT:=ujZ T Tn set (Finset.subset_union_right.trans crt)
 have rs:=ujZ R Rn set cr
 have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
 have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃)
 have co:ui8 D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃)
 have cl:support (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃)
 have ks:=ujZ k (ukF s p q r p2 q2 r2) set ck
 have us:=ujZ u (ukT s p0 q r q2 r2) set cu
 have fs:=ujZ B.next B.next_ne set cf
 have ts:=uxK Φ set ct
 have three:=uo9 D cap set cc
 have slots:=umP D set
 have point (x:L):=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x
 have asum:=ujZ a (nz _ D.ucc) set ca
 have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at asum
  rw[spatialDegree_algebraMap] at asum
  exact asum
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   (Finset.subset_union_right.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[ucj];omega
 let b:=uem D
 have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co)
 have ls:=ujZ A.layer.next A.layer.next_ne _ cl
 let pole (x:L):=((-ord x Φ).toNat:ℤ)
 have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
  dsimp only[pole]
  rw[<- Nat.cast_sum,ts]
  rfl
 have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole];omega
 let val (x:L):=ord x (ext k)-4*udQ D x
 have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
  dsimp only[val]
  rw[Finset.sum_sub_distrib,<- Finset.mul_sum,ks,three]
 refine ⟨?_,?_⟩
 ·intro Pn
  have ps:=ujZ A.P Pn _ cp
  have row (x:L) (_:x∈set):
    0<=6*val x-4*(-ord x (ext u))-2*pole x+ord x (ext a)+11*ord x (ext B.next)-
     4*ord x (ext A.layer.next)-odd x+28*ucY D x-6*b x+3*ord x (ext A.P):=by
   rw[pn]
   exact (point x).1 Pn
  have total:=Finset.sum_nonneg row
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
   <- Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ps] at total
  change 0<=6*(spatialDegree k-4*(D.n3:ℤ))-4*(-spatialDegree u)-2*(A.secondPhiPoleDegree B:ℤ)+
   ((D.gj 2).natDegree:ℤ)+11*spatialDegree B.next-4*spatialDegree A.layer.next-z+
   28*((D.n0+D.n1:ℕ):ℤ)-6*(D.n1:ℤ)+3*spatialDegree A.P
  linarith only[total,slots]
 ·intro hp
  constructor
  ·have row (x:L) (_:x∈set):
     0<=15*val x-20*pole x+3*ord x (ext a)+6*ord x (ext B.next)+
      2*ord x (ext A.layer.next)-odd x+50*ucY D x-2*b x:=by
    rw[pn]
    exact ((point x).2 hp).1
   have total:=Finset.sum_nonneg row
   simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,
    vs,zs,asum',fs,ls,osum,bs] at total
   change 0<=15*(spatialDegree k-4*(D.n3:ℤ))-20*(A.secondPhiPoleDegree B:ℤ)+
    3*((D.gj 2).natDegree:ℤ)+6*spatialDegree B.next+2*spatialDegree A.layer.next-
    z+50*((D.n0+D.n1:ℕ):ℤ)-2*(D.n1:ℤ)
   linarith only[total,slots]
  ·refine ⟨?_,?_⟩
   ·have row (x:L) (_:x∈set):
      odd x<=ord x (ext A.layer.next)-ord x (ext B.next)+ucY D x:=
     ((point x).2 hp).2.1
    have total:=Finset.sum_le_sum row
    rw[osum,Finset.sum_add_distrib,Finset.sum_sub_distrib,ls,fs] at total
    linarith only[total,slots]
   refine ⟨aux,?_⟩
   intro flag
   obtain ⟨_,bound,vpoint⟩:=hv hp
   have dv:(∑ x∈set,ord x v)=spatialDegree v:=
    ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
   have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
    have hs:=ujZ den (nz _ B.den_ne) set cd
    dsimp only[den] at hs
    rw[spatialDegree_algebraMap,(A.uAld B hp Φn).1] at hs
    exact hs
   refine ⟨⟨?_,?_⟩,?_⟩
   ·have row (x:L) (_:x∈set):
      0<=score flag t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
       (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x)
       (ord x (ext den)) (ord x v) (uwp D x+udQ D x) (ord x (ext R)) (udQ D x):=by
     obtain ⟨J,W,je,we,pt⟩:=vpoint x
     rw[pn]
     exact (((point x).2 hp).2.2 flag t _ J W je we pt).1.1
    have total:=Finset.sum_nonneg row
    change 0<=score flag t (spatialDegree k-4*(D.n3:ℤ)) (-spatialDegree u) (A.secondPhiPoleDegree B)
     (D.gj 2).natDegree (spatialDegree B.next) (spatialDegree A.layer.next) z
     ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (A.layer.den.natDegree:ℤ)
     (t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
      ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R))
     ((ucu.nativeExceptional D:ℤ)+D.n3) (spatialDegree R) (D.n3:ℤ)
    have ex:=uCBO D set
    cases t<;>cases flag <;>
     simp only[score,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      <- Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ds,dv,three,rs] at total ⊢ <;>
     linarith only[total,slots,bound,ex]
   ·have row (x:L) (_:x∈set):
      0<=ufZ flag t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
       (odd x) (ucY D x) (b x)
       (ord x (ext den)) (ord x v) (udQ D x) (ord x (ext R)) (ord x (ext T)):=by
     obtain ⟨J,W,je,we,pt⟩:=vpoint x
     rw[pn]
     exact (((point x).2 hp).2.2 flag t _ J W je we pt).1.2
    have total:=Finset.sum_nonneg row
    change 0<=ufZ flag t (spatialDegree k-4*(D.n3:ℤ)) (-spatialDegree u) (A.secondPhiPoleDegree B)
     (D.gj 2).natDegree (spatialDegree B.next) z
     ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (A.layer.den.natDegree:ℤ)
     (t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
      ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R))
     D.n3 (spatialDegree R) (spatialDegree T)
    cases t<;>cases flag <;>
     simp only[ufZ,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      <- Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ds,dv,three,rs,tsT] at total ⊢ <;>
     first | exact le_rfl | linarith only[total,slots,bound]
   ·have dw:(∑ x∈set,ord x w)=spatialDegree w:=
     ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
    have row (x:L) (_:x∈set):
      0<=uey aux t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
       (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x)
       (ord x (ext den)) (ord x (ext R)) (udQ D x) (ord x v) (ord x w):=by
     obtain ⟨J,W,je,we,pt⟩:=vpoint x
     rw[pn]
     exact (((point x).2 hp).2.2 flag t _ J W je we pt).2 aux _ (fun ht=>wpoint hp ht x)
    have total:=Finset.sum_nonneg row
    change 0<=uey aux t (spatialDegree k-4*(D.n3:ℤ)) (-spatialDegree u) (A.secondPhiPoleDegree B)
     (D.gj 2).natDegree (spatialDegree B.next) (spatialDegree A.layer.next) z
     ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (A.layer.den.natDegree:ℤ) (spatialDegree R) (D.n3:ℤ)
     (t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
      ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R))
     (uAWv aux ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T))
    cases t<;>cases aux <;>
     simp only[uey,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      <- Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ds,dv,three,rs,dw] at total ⊢ <;>
     first | exact le_rfl | linarith only[total,slots,bound,wcap]
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
