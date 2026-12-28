import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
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
theorem KcV (c:T1Cert) (a7:u1l c=true)
  (cVal:ℚ) (bt:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=cVal)
  (bG:cVal<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ))
  (Az:Finset Idx) (bO:A<=Az.card)
  (k:Idx->ℕ)
  (bQ:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=(cVal-1)*(wY:ℚ)+1)
  (bB:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=(cVal-1-(c.d1:ℚ))*(wY:ℚ)+1)
  (bC:2<=c.d1 →
   (∑ i:Idx,(upu c.d1 c.d0Eff (k i):ℚ))<=
    ((c.d1:ℚ)*cVal+((max c.d0Eff (c.d1+1):ℕ):ℚ)*(cVal-1-(c.d1:ℚ)))*(wY:ℚ) +
     ((max c.d0Eff (c.d1+1):ℕ):ℚ)):
  (c.m=0->False)/\
  (0<c.m →
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 1 c.m c.s cVal-(∑ i:Idx,kgI 1 c.m c.s (k i))/(N:ℚ)/\
   kl6 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true/\
   (c.hasCap2=true->kl6 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2=true)):=by
 unfold u1l at a7
 dsimp only at a7
 by_cases h1:(c.cLoDen == 0 || c.cHiDen == 0)=true
 ·rw[if_pos h1] at a7;cases a7
 rw[if_neg h1] at a7
 by_cases h2:(!decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)))=true
 ·rw[if_pos h2] at a7;cases a7
 rw[if_neg h2] at a7
 by_cases h3:(c.m == 0 && c.vx != 0)=true
 ·rw[if_pos h3] at a7;cases a7
 rw[if_neg h3] at a7
 by_cases h4:(c.m != 0 && (c.s<1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true
 ·rw[if_pos h4] at a7;cases a7
 rw[if_neg h4] at a7
 have aT:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by omega] at h1
 have aO:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by omega] at h1
 have bm:(c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen:=by
  have h':decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)=true:=by
   cases hb:decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)
   ·simp[hb] at h2
   ·rfl
  exact decide_eq_true_eq.mp h'
 have aZ:(0:ℚ)<(c.cLoDen:ℚ):=by exact_mod_cast aT
 have aW:(0:ℚ)<(c.cHiDen:ℚ):=by exact_mod_cast aO
 have ao:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
  rw[div_lt_div_iff₀ aZ aW];exact_mod_cast bm
 simp only[Bool.and_eq_true] at a7
 rcases a7 with ⟨⟨⟨hslope,hpt⟩,⟨hepLo,hepHi⟩⟩,hcap⟩
 set dp:ℕ:=max c.d0Eff (c.d1+1)
 set K0:ℕ:=dp+3
 set mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 have aA:0 < mDen:=by
  dsimp[mDen];split_ifs with hm0
  ·norm_num
  ·have:0<c.m:=Nat.pos_of_ne_zero (fun h=> by simp[h] at hm0)
   positivity
 have a9:(0:ℚ)<(mDen:ℚ):=by exact_mod_cast aA
 have aX:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have aJ:(Fintype.card Idx:ℚ)=(N:ℚ):=by
  have:Fintype.card Idx=N:=by rw[BinaryIRSProfile.card_index];rfl
  exact_mod_cast this
 have ap: ∀ k0:ℕ,(c.vx:ℚ)*((ujd 1 c.m c.s k0:ℚ)/(mDen:ℚ)) =
   (c.vx:ℚ)*kgI 1 c.m c.s k0:=by
  intro k0
  by_cases hm0:c.m=0
  ·have aU:c.vx=0:=by
    by_contra hne;simp[hm0,hne] at h3
   simp[aU]
  ·have a8:0<c.m:=Nat.pos_of_ne_zero hm0
   have bL:(c.m == 0)=false:=beq_false_of_ne hm0
   have ab:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by
    dsimp[mDen];simp[bL]
   rw[ab,kLC 1 c.m c.s k0 a8]
 have aK: ∀ (k0:ℕ) (α:ℚ),(α=0\/α=1) →
   (c.vx:ℚ)*kgI 1 c.m c.s k0+(c.ua:ℚ)*α <=
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ)) +
   (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
   (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0):=by
  have aC: ∀ k0≤K0,
    (c.vx:ℚ)*kgI 1 c.m c.s k0 +
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ))<=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
    (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0):=by
   intro k0 hk0
   have hb:=decide_eq_true_eq.mp ((kLz _ _).mp hpt k0 (by omega))
   have hQ:((c.vx:ℚ)*(ujd 1 c.m c.s k0:ℚ) +
     (max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)) -
      (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) -
      (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0))*(mDen:ℚ))<=
     (c.unNum:ℚ):=by
    have hZ:((c.vx:ℤ)*ujd 1 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (if 2<=c.d1 then (c.vres:ℤ)*(upu c.d1 c.d0Eff k0:ℤ) else 0))*mDen:ℚ)<=
      (c.unNum:ℚ):=by
     exact_mod_cast (by simpa [decide_eq_true_eq] using hb:
      (c.vx:ℤ)*ujd 1 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (if 2<=c.d1 then (c.vres:ℤ)*(upu c.d1 c.d0Eff k0:ℤ) else 0))*mDen<=c.unNum)
    push_cast [Int.cast_max] at hZ
    split_ifs at hZ ⊢<;>linarith
   rw[← ap k0]
   have hdiv:=div_le_div_of_nonneg_right hQ a9.le
   rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ a9.ne'] at hdiv
   linarith
  intro k0 α hα
  have hα_max:(c.ua:ℚ)*α-(c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ))<=
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)):=by
   rcases hα with rfl|rfl
   ·simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   ·simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0<=K0
  ·linarith [aC k0 hk0]
  ·have bM:K0<=k0:=by omega
   have hbase:=aC K0 le_rfl
   have aB:max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ))<=
     max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*K0-1:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:((2*K0-1:ℕ):ℚ)<=((2*k0-1:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-1<=2*k0-1)
    have h2:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
    linarith only[h2]
   have aD:=kLA 1 c.m c.s K0 k0 (by dsimp[K0];omega) bM
   have bJ:=decide_eq_true_eq.mp hslope
   have bA:(c.vx:ℚ)*(kgI 1 c.m c.s K0-kgI 1 c.m c.s (K0-1))<=
     2*(c.vlc1:ℚ)+(if 2<=c.d1 then 2*((c.d1:ℚ)+(dp:ℚ))*(c.vres:ℚ) else 0):=by
    have h1:((c.vx:ℚ)*((ujd 1 c.m c.s K0:ℚ)-(ujd 1 c.m c.s (K0-1):ℚ)))<=
      (2*(c.vlc1:ℚ)+(if 2<=c.d1 then 2*((c.d1:ℚ)+(dp:ℚ))*(c.vres:ℚ) else 0))*(mDen:ℚ):=by
     have hZ:((c.vx:ℤ)*(ujd 1 c.m c.s K0-ujd 1 c.m c.s (K0-1)):ℚ)<=
       ((2*(c.vlc1:ℤ)+if 2<=c.d1 then 2*((c.d1:ℤ)+(dp:ℤ))*(c.vres:ℤ) else 0)*mDen:ℚ):=by
      exact_mod_cast (by simpa [decide_eq_true_eq] using bJ)
     push_cast at hZ
     split_ifs at hZ ⊢<;>linarith
    have h2:=div_le_div_of_nonneg_right h1 a9.le
    rw[mul_div_cancel_right₀ _ a9.ne'] at h2
    have h3:(c.vx:ℚ)*((ujd 1 c.m c.s K0:ℚ)-(ujd 1 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
      (c.vx:ℚ)*(kgI 1 c.m c.s K0-kgI 1 c.m c.s (K0-1)):=by
     rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,ap K0,ap (K0-1),← mul_sub]
    linarith
   have aw:((2*K0-1-c.d1:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)<=((2*k0-1-c.d1:ℕ):ℚ):=by
    have:(2*K0-1-c.d1)+2*(k0-K0)<=2*k0-1-c.d1:=by dsimp[K0,dp] at *;omega
    exact_mod_cast this
   have aj:(if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff K0:ℚ) +
     2*((c.d1:ℚ)+(dp:ℚ))*(c.vres:ℚ)*((k0-K0:ℕ):ℚ) else 0)<=
     (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0):=by
    split_ifs with hd2
    ·have bN:=kLH c.d1 c.d0Eff k0 hd2 bM
     have bE:(upu c.d1 c.d0Eff K0:ℚ) +
       2*((c.d1:ℚ)+(dp:ℚ))*((k0-K0:ℕ):ℚ)<=(upu c.d1 c.d0Eff k0:ℚ):=by
      exact_mod_cast bN
     have hm:=mul_le_mul_of_nonneg_left bE (show (0:ℚ)<=(c.vres:ℚ) by positivity)
     linarith only[hm]
    ·exact le_rfl
   have aI:(0:ℚ)<=((k0-K0:ℕ):ℚ):=by positivity
   have aY:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have aG:(0:ℚ)<=(c.vlc1:ℚ):=by positivity
   have aL:=mul_le_mul_of_nonneg_left aD aY
   have aq:=mul_le_mul_of_nonneg_right bA aI
   have aF:=mul_le_mul_of_nonneg_left aw aG
   split_ifs at hbase aj aq ⊢ <;>
    linarith only[hα_max,hbase,aB,aL,aq,aF,aj]
 have am:(c.vx:ℚ)*((∑ i:Idx,kgI 1 c.m c.s (k i))/(N:ℚ))<=
   (c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
   (c.vf1:ℚ)*(((cVal-1)*(wY:ℚ)+1)/(N:ℚ)) +
   (c.vlc1:ℚ)*(((cVal-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
   (if 2<=c.d1 then
    (c.vres:ℚ)*((((c.d1:ℚ)*cVal+(dp:ℚ)*(cVal-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ))/(N:ℚ))
    else 0):=by
  have bj: ∀ i:Idx,
    (c.vx:ℚ)*kgI 1 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0)<=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vf1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) +
    (c.vlc1:ℚ)*((2*k i-1-c.d1:ℕ):ℚ) +
    (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff (k i):ℚ) else 0):=fun i=>
   aK (k i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have aS:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=> bj i
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,aJ] at aS
  have aQ:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by
   simp[Finset.sum_ite_mem]
  have aP:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-1:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[aQ,aP] at aS
  have bH:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast bO
  have aH:(∑ i:Idx,if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff (k i):ℚ) else 0)<=
    (if 2<=c.d1 then (c.vres:ℚ)*(((c.d1:ℚ)*cVal+(dp:ℚ)*(cVal-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ)) else 0):=by
   split_ifs with hd2
   ·rw[← Finset.mul_sum];exact mul_le_mul_of_nonneg_left (bC hd2) (by positivity)
   ·simp
  have be:(c.vx:ℚ)*(∑ i:Idx,kgI 1 c.m c.s (k i))<=
    (N:ℚ)*((c.unNum:ℚ)/(mDen:ℚ))-(c.ua:ℚ)*(A:ℚ) +
    (c.vf1:ℚ)*((cVal-1)*(wY:ℚ)+1) +
    (c.vlc1:ℚ)*((cVal-1-(c.d1:ℚ))*(wY:ℚ)+1) +
    (if 2<=c.d1 then (c.vres:ℚ)*(((c.d1:ℚ)*cVal+(dp:ℚ)*(cVal-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ)) else 0):=by
   have ha:=mul_le_mul_of_nonneg_left bH (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have hb:=mul_le_mul_of_nonneg_left bQ (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
   have hc:=mul_le_mul_of_nonneg_left bB (show (0:ℚ)<=(c.vlc1:ℚ) by positivity)
   linarith only[aS,aH,ha,hb,hc]
  have hdiv:=div_le_div_of_nonneg_right be aX.le
  rw[mul_div_assoc] at hdiv
  refine hdiv.trans ?_
  split_ifs<;>(field_simp[aX.ne'];linarith)
 let L (x:ℚ):ℚ:=
  (c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
  (c.vf1:ℚ)*(((x-1)*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vlc1:ℚ)*(((x-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
  (if 2<=c.d1 then
   (c.vres:ℚ)*((((c.d1:ℚ)*x+(dp:ℚ)*(x-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ))/(N:ℚ))
   else 0)
 have ak: ∀ (x y t:ℚ),L ((1-t)*x+t*y)=(1-t)*L x+t*L y:=by
  intro x y t;dsimp only[L];split_ifs<;>ring
 set t:ℚ:=(cVal-(c.cLoNum:ℚ)/(c.cLoDen:ℚ)) /
   ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)-(c.cLoNum:ℚ)/(c.cLoDen:ℚ))
 have bx:0<=t:=div_nonneg (sub_nonneg.mpr bt) (sub_pos.mpr ao).le
 have bK:t<=1:=(div_le_one (sub_pos.mpr ao)).mpr (sub_le_sub_right bG _)
 have al:cVal=(1-t)*((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=
  kLF ao
 have aR: ∀ (cNum cDen:ℕ) (bl:0<cDen),klr c cNum cDen=true →
   (c.m=0->L ((cNum:ℚ)/(cDen:ℚ))<0)/\
   (0<c.m->L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by
  intro cNum cDen bl hep
  have b9:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast bl
  have bI:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  unfold klr at hep
  dsimp only at hep
  set linZ:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*(cDen:ℤ) +
   (c.vf1:ℤ)*(((cNum:ℤ)-(cDen:ℤ))*(wY:ℤ)+(cDen:ℤ)) +
   (c.vlc1:ℤ)*(((cNum:ℤ)-(1+(c.d1:ℤ))*(cDen:ℤ))*(wY:ℤ)+(cDen:ℤ)) +
   if 2<=c.d1 then
    (c.vres:ℤ)*((((c.d1:ℤ)*(cNum:ℤ)+(dp:ℤ)*((cNum:ℤ)-(1+(c.d1:ℤ))*(cDen:ℤ)))*(wY:ℤ)+(dp:ℤ)*(cDen:ℤ)))
   else 0
  have aN:L ((cNum:ℚ)/(cDen:ℚ)) =
    ((c.unNum:ℚ)*(N:ℚ)*(cDen:ℚ)+(linZ:ℚ)*(mDen:ℚ))/((N:ℚ)*(mDen:ℚ)*(cDen:ℚ)):=by
   dsimp only[L,linZ]
   split_ifs<;>(push_cast;field_simp[aX.ne',a9.ne',b9.ne'];ring)
  constructor
  ·intro hm0
   have ai:(c.m == 0)=true:=beq_iff_eq.mpr hm0
   rw[if_pos ai] at hep
   have hZ:c.unNum*(N:ℤ)*(cDen:ℤ)+linZ<0:=by
    simpa [linZ,dp,decide_eq_true_eq] using decide_eq_true_eq.mp hep
   have bP:(mDen:ℚ)=1:=by dsimp[mDen];simp[ai]
   rw[aN,bP,mul_one,mul_one]
   exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
  ·intro a8
   have ai:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt a8)
   rw[if_neg (by simp[ai])] at hep
   have hδD:0<c.δDen:=by by_contra h;simp[Nat.ne_of_gt a8,show c.δDen=0 by omega] at h4
   have hδDQ:(0:ℚ)<(c.δDen:ℚ):=by exact_mod_cast hδD
   have hZ:=decide_eq_true_eq.mp hep
   have hv:=klu 1 c.m c.s a8 cNum cDen (by exact_mod_cast bl)
   simp only[Int.cast_natCast] at hv
   have ab:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[mDen];simp[ai]
   have aV:(kgK c.m cDen:ℚ)=(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by
    unfold kgK;rw[ab];push_cast;ring
   have aM:L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) =
     (((c.unNum:ℚ)*(N:ℚ)*(cDen:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
      (c.vx:ℚ)*(kle 1 c.m c.s cNum cDen:ℚ)) /
     ((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ)):=by
    rw[aN,← hv,aV]
    field_simp[aX.ne',a9.ne',b9.ne',bI.ne']
   rw[aM]
   have bf:(0:ℚ)<(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) = -((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ bf hδDQ]
   have hQ:(((c.unNum:ℤ)*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
     (c.vx:ℤ)*kle 1 c.m c.s cNum cDen:ℚ)*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ))):=by
    have hZ':((c.unNum*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
      (c.vx:ℤ)*kle 1 c.m c.s cNum cDen)*(c.δDen:ℤ) <
      -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*mDen*(8*(wY:ℤ)*(cDen:ℤ))*(cDen:ℤ))):=by
     simpa [linZ,dp,mDen,ai,decide_eq_true_eq] using hZ
    exact_mod_cast hZ'
   push_cast at hQ;linarith
 have bq:=aR c.cLoNum c.cLoDen aT hepLo
 have bF:=aR c.cHiNum c.cHiDen aO hepHi
 constructor
 ·intro hm0
  have aU:c.vx=0:=by by_contra hne;simp[hm0,hne] at h3
  have av:L cVal<0:=by
   rw[al,ak];exact u0C bx bK (bq.1 hm0) (bF.1 hm0)
  have h0le:(0:ℚ)<=L cVal:=by simpa [aU,L] using am
  linarith
 ·intro a8
  have ai:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt a8)
  have b7:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt a8,show c.vx=0 by omega] at h4
  have ba:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast b7
  have bu:=u9G 1 c.m c.s a8 bt bG ao
  have av:L cVal-(c.vx:ℚ)*vquotLbQ 1 c.m c.s cVal < -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=by
   have hlin:(1-t)*(L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))) +
     t*(L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))) <
     -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=
    u0C bx bK (bq.2 a8) (bF.2 a8)
   have bD:L cVal=(1-t)*L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=by
    rw[← ak,← al]
   have a_:=mul_le_mul_of_nonneg_left bu ba.le
   linarith only[hlin,bD,a_]
  have bo:(c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 1 c.m c.s cVal-(∑ i:Idx,kgI 1 c.m c.s (k i))/(N:ℚ):=by
   have h1:(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) <
     (c.vx:ℚ)*(vquotLbQ 1 c.m c.s cVal-(∑ i:Idx,kgI 1 c.m c.s (k i))/(N:ℚ)):=by
    dsimp only[L] at av;linarith only[av,am]
   exact lt_of_mul_lt_mul_left h1 ba.le
  rw[if_neg (by simp[ai])] at hcap
  simp only[Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at hcap
  refine ⟨bo,hcap.1,fun h2=> ?_⟩
  rcases hcap.2 with hno|hok
  ·rw[h2] at hno;cases hno
  ·exact hok
