import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
import ProximityPrize.SubmissionBinaryLower.PointExtension68
import ProximityPrize.SubmissionBinaryLower.TiltedT36410
set_option linter.all false
set_option Elab.async false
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
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
theorem uBcz (c:T2Cert) (hchk:uAD5 c=true)
  (cVal:ℚ) (hlo:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)≤cVal)
  (hhi:cVal≤(c.cHiNum:ℚ)/(c.cHiDen:ℚ))
  (Az:Finset Idx) (hAz:A≤Az.card)
  (k:Idx→ℕ)
  (hf1:(∑ i∈Az,((2*k i-1:ℕ):ℚ))≤(cVal-1)*(wY:ℚ)+1)
  (hf2:(∑ i∈Az,((2*k i-2:ℕ):ℚ))≤(cVal-2)*(wY:ℚ)+2)
  (hlc1:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))≤(cVal-1-(c.d1:ℚ))*(wY:ℚ)+1)
  (hlc2:(∑ i:Idx,((2*k i-2-c.d2:ℕ):ℚ))≤(cVal-2-(c.d2:ℚ))*(wY:ℚ)+2)
  (hres:1≤c.d1∧2≤c.d2 →
   (∑ i:Idx,(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ)) ≤
    ((c.d2:ℚ)*(cVal-1)+(c.d1:ℚ)*(cVal-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
     ((c.d2:ℚ)+2*(c.d1:ℚ))):
  (c.m=0→False) ∧
  (0<c.m →
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 2 c.m c.s cVal-(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ) ∧
   checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true):=by
 unfold uAD5 at hchk
 dsimp only at hchk
 by_cases h1:(c.cLoDen == 0 || c.cHiDen == 0)=true
 ·rw[if_pos h1] at hchk;cases hchk
 rw[if_neg h1] at hchk
 by_cases h2:(!decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)))=true
 ·rw[if_pos h2] at hchk;cases hchk
 rw[if_neg h2] at hchk
 by_cases h3:(c.m == 0 && c.vx != 0)=true
 ·rw[if_pos h3] at hchk;cases hchk
 rw[if_neg h3] at hchk
 by_cases h4:(c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true
 ·rw[if_pos h4] at hchk;cases hchk
 rw[if_neg h4] at hchk
 have hcLoD:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by omega] at h1
 have hcHiD:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by omega] at h1
 have hcltZ:(c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen:=by
  have h':decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)=true:=by
   cases hb:decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)
   ·simp[hb] at h2
   ·rfl
  exact decide_eq_true_eq.mp h'
 have hcLoDQ:(0:ℚ)<(c.cLoDen:ℚ):=by exact_mod_cast hcLoD
 have hcHiDQ:(0:ℚ)<(c.cHiDen:ℚ):=by exact_mod_cast hcHiD
 have hcltQ:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
  rw[div_lt_div_iff₀ hcLoDQ hcHiDQ];exact_mod_cast hcltZ
 simp only[Bool.and_eq_true] at hchk
 rcases hchk with ⟨⟨⟨hslope,hpt⟩,⟨hepLo,hepHi⟩⟩,hcap⟩
 set K0:ℕ:=max c.d1 c.d2+3
 set mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 have hmDen_pos:0 < mDen:=by
  dsimp[mDen];split_ifs with hm0
  ·norm_num
  ·have:0<c.m:=Nat.pos_of_ne_zero (fun h=> by simp[h] at hm0);positivity
 have hmDenQ:(0:ℚ)<(mDen:ℚ):=by exact_mod_cast hmDen_pos
 have hNQ:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have hcardIdx:(Fintype.card Idx:ℚ)=(N:ℚ):=by
  have:Fintype.card Idx=N:=by rw[BinaryIRSProfile.card_index];rfl
  exact_mod_cast this
 have hrk_eq: ∀ k0:ℕ,(c.vx:ℚ)*((ujd 2 c.m c.s k0:ℚ)/(mDen:ℚ)) =
   (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0:=by
  intro k0
  by_cases hm0:c.m=0
  ·have hvx0:c.vx=0:=by by_contra hne;simp[hm0,hne] at h3
   simp[hvx0]
  ·have hmpos:0<c.m:=Nat.pos_of_ne_zero hm0
   have hmne:(c.m == 0)=false:=beq_false_of_ne hm0
   have hmDen_eq:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[mDen];simp[hmne]
   rw[hmDen_eq,uAkv 2 c.m c.s k0 hmpos]
 have hpt_all: ∀ (k0:ℕ) (α:ℚ),(α=0∨α=1) →
   (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0+(c.ua:ℚ)*α ≤
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ)) +
   (c.vf2:ℚ)*(α*((2*k0-2:ℕ):ℚ)) +
   (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
   (c.vlc2:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) +
   (if 1≤c.d1∧2≤c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
  have hpt_le: ∀ k0≤K0,
    (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0 +
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)) ≤
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
    (c.vlc2:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) +
    (if 1≤c.d1∧2≤c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
   intro k0 hk0
   have hb:=decide_eq_true_eq.mp ((uARf _ _).mp hpt k0 (by omega))
   have hQ:((c.vx:ℚ)*(ujd 2 c.m c.s k0:ℚ) +
     (max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)) -
      (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) -
      (c.vlc2:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) -
      (if 1≤c.d1∧2≤c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0))*(mDen:ℚ)) ≤
     (c.unNum:ℚ):=by
    have hZ:((c.vx:ℤ)*ujd 2 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k0-2:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (c.vlc2:ℤ)*((2*k0-2-c.d2:ℕ):ℤ) -
       (if 1≤c.d1∧2≤c.d2 then (c.vres:ℤ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℤ) else 0))*mDen:ℚ) ≤
      (c.unNum:ℚ):=by
     exact_mod_cast (by simpa [decide_eq_true_eq] using hb:
      (c.vx:ℤ)*ujd 2 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k0-2:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (c.vlc2:ℤ)*((2*k0-2-c.d2:ℕ):ℤ) -
       (if 1≤c.d1∧2≤c.d2 then (c.vres:ℤ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℤ) else 0))*mDen≤c.unNum)
    push_cast [Int.cast_max] at hZ
    split_ifs at hZ ⊢<;>linarith
   rw[← hrk_eq k0]
   have hdiv:=div_le_div_of_nonneg_right hQ hmDenQ.le
   rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
   linarith
  intro k0 α hα
  have hα_max:(c.ua:ℚ)*α-(c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ))-(c.vf2:ℚ)*(α*((2*k0-2:ℕ):ℚ)) ≤
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)):=by
   rcases hα with rfl | rfl
   ·simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   ·simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0≤K0
  ·linarith [hpt_le k0 hk0]
  ·have hgt:K0≤k0:=by omega
   have hbase:=hpt_le K0 le_rfl
   have hmax_mono:max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)) ≤
     max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*K0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*K0-2:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:((2*K0-1:ℕ):ℚ)≤((2*k0-1:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-1≤2*k0-1)
    have h2:((2*K0-2:ℕ):ℚ)≤((2*k0-2:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-2≤2*k0-2)
    have hm1:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)≤(c.vf1:ℚ) by positivity)
    have hm2:=mul_le_mul_of_nonneg_left h2 (show (0:ℚ)≤(c.vf2:ℚ) by positivity)
    linarith only[hm1,hm2]
   have htail_rk:=uAkw 2 c.m c.s K0 k0 (by dsimp[K0];omega) hgt
   have hslZ:=decide_eq_true_eq.mp hslope
   have hslQ:(c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)) ≤
     2*(c.vlc1:ℚ)+2*(c.vlc2:ℚ) +
     (if 1≤c.d1∧2≤c.d2 then 2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ) else 0):=by
    have h1:((c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))) ≤
      (2*(c.vlc1:ℚ)+2*(c.vlc2:ℚ) +
       (if 1≤c.d1∧2≤c.d2 then 2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ) else 0))*(mDen:ℚ):=by
     have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ) ≤
       ((2*(c.vlc1:ℤ)+2*(c.vlc2:ℤ) +
        if 1≤c.d1∧2≤c.d2 then 2*((c.d1:ℤ)+(c.d2:ℤ))*(c.vres:ℤ) else 0)*mDen:ℚ):=by
      exact_mod_cast (by simpa [decide_eq_true_eq] using hslZ)
     push_cast at hZ
     split_ifs at hZ ⊢<;>linarith
    have h2:=div_le_div_of_nonneg_right h1 hmDenQ.le
    rw[mul_div_cancel_right₀ _ hmDenQ.ne'] at h2
    have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
      (c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)):=by
     rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,hrk_eq K0,hrk_eq (K0-1),← mul_sub]
    linarith
   have hlc1_t:((2*K0-1-c.d1:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)≤((2*k0-1-c.d1:ℕ):ℚ):=by
    exact_mod_cast (by dsimp[K0] at *;omega:(2*K0-1-c.d1)+2*(k0-K0)≤2*k0-1-c.d1)
   have hlc2_t:((2*K0-2-c.d2:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)≤((2*k0-2-c.d2:ℕ):ℚ):=by
    exact_mod_cast (by dsimp[K0] at *;omega:(2*K0-2-c.d2)+2*(k0-K0)≤2*k0-2-c.d2)
   have hres_t:(if 1≤c.d1∧2≤c.d2 then
     (c.vres:ℚ)*(ug0 c.d1 (2*K0-1) c.d2 (2*K0-2):ℚ) +
     2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ)*((k0-K0:ℕ):ℚ) else 0) ≤
     (if 1≤c.d1∧2≤c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
    split_ifs with hr
    ·have hre:ug0 c.d1 (2*K0-1) c.d2 (2*K0-2)+2*(c.d1+c.d2)*(k0-K0) ≤
       ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):=by
      unfold ug0
      have hd1ne:c.d1≠0:=by omega
      have hd2ne:c.d2≠0:=by omega
      simp only[hd1ne,hd2ne, ↓reduceIte]
      have hza:c.d1-(2*K0-1)=0:=by dsimp[K0];omega
      have hzb:c.d2-(2*K0-2)=0:=by dsimp[K0];omega
      have hzc:c.d1-(2*k0-1)=0:=by dsimp[K0] at hgt;omega
      have hzd:c.d2-(2*k0-2)=0:=by dsimp[K0] at hgt;omega
      rw[hza,hzb,hzc,hzd,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
      have hK1:c.d1≤2*K0-2:=by dsimp[K0];omega
      have hK2:c.d2≤2*K0-2:=by dsimp[K0];omega
      have hk1:c.d1≤2*k0-2:=by omega
      have hk2:c.d2≤2*k0-2:=by omega
      have hle1:c.d1*c.d2≤c.d2*(2*K0-1)+c.d1*(2*K0-2):=by nlinarith only[hK1,hK2]
      have hle2:c.d1*c.d2≤c.d2*(2*k0-1)+c.d1*(2*k0-2):=by nlinarith only[hk1,hk2]
      have hK0_le:K0≤k0:=hgt
      zify [hle1,hle2,hK0_le,show 1≤2*K0 by dsimp[K0];omega,
       show 1≤2*k0 by dsimp[K0] at hgt;omega,
       show 2≤2*K0 by dsimp[K0];omega,show 2≤2*k0 by dsimp[K0] at hgt;omega]
      ring_nf;linarith
     have hreQ:(ug0 c.d1 (2*K0-1) c.d2 (2*K0-2):ℚ) +
       2*((c.d1:ℚ)+(c.d2:ℚ))*((k0-K0:ℕ):ℚ) ≤
       (ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ):=by exact_mod_cast hre
     have hm:=mul_le_mul_of_nonneg_left hreQ (show (0:ℚ)≤(c.vres:ℚ) by positivity)
     linarith only[hm]
    ·exact le_rfl
   have hstep_nn:(0:ℚ)≤((k0-K0:ℕ):ℚ):=by positivity
   have hvx_nn:(0:ℚ)≤(c.vx:ℚ):=by positivity
   have hvlc1_nn:(0:ℚ)≤(c.vlc1:ℚ):=by positivity
   have hvlc2_nn:(0:ℚ)≤(c.vlc2:ℚ):=by positivity
   have hrk_mul:=mul_le_mul_of_nonneg_left htail_rk hvx_nn
   have hsl_mul:=mul_le_mul_of_nonneg_right hslQ hstep_nn
   have hlc1_mul:=mul_le_mul_of_nonneg_left hlc1_t hvlc1_nn
   have hlc2_mul:=mul_le_mul_of_nonneg_left hlc2_t hvlc2_nn
   split_ifs at hbase hres_t hsl_mul ⊢ <;>
    linarith only[hα_max,hbase,hmax_mono,hrk_mul,hsl_mul,hlc1_mul,hlc2_mul,hres_t]
 let L (x:ℚ):ℚ:=
  (c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
  (c.vf1:ℚ)*(((x-1)*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vf2:ℚ)*(((x-2)*(wY:ℚ)+2)/(N:ℚ)) +
  (c.vlc1:ℚ)*(((x-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vlc2:ℚ)*(((x-2-(c.d2:ℚ))*(wY:ℚ)+2)/(N:ℚ)) +
  (if 1≤c.d1∧2≤c.d2 then
   (c.vres:ℚ)*((((c.d2:ℚ)*(x-1)+(c.d1:ℚ)*(x-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
    ((c.d2:ℚ)+2*(c.d1:ℚ)))/(N:ℚ))
   else 0)
 have hsum_all:(c.vx:ℚ)*((∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ))≤L cVal:=by
  have hpt_i: ∀ i:Idx,
    (c.vx:ℚ)*rankDiffQ 2 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0) ≤
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vf1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) +
    (c.vf2:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-2:ℕ):ℚ)) +
    (c.vlc1:ℚ)*((2*k i-1-c.d1:ℕ):ℚ)+(c.vlc2:ℚ)*((2*k i-2-c.d2:ℕ):ℚ) +
    (if 1≤c.d1∧2≤c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ) else 0):=
   fun i=> hpt_all (k i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have hsum:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=> hpt_i i
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,hcardIdx] at hsum
  have hAz_sum:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by simp[Finset.sum_ite_mem]
  have hf1_sum:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-1:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have hf2_sum:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-2:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-2:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[hAz_sum,hf1_sum,hf2_sum] at hsum
  have hAzQ:(A:ℚ)≤(Az.card:ℚ):=by exact_mod_cast hAz
  have hres_sum:(∑ i:Idx,if 1≤c.d1∧2≤c.d2 then
     (c.vres:ℚ)*(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ) else 0) ≤
    (if 1≤c.d1∧2≤c.d2 then
     (c.vres:ℚ)*(((c.d2:ℚ)*(cVal-1)+(c.d1:ℚ)*(cVal-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
      ((c.d2:ℚ)+2*(c.d1:ℚ))) else 0):=by
   split_ifs with hr
   ·rw[← Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hres hr) (by positivity)
   ·simp
  have hcomb:(c.vx:ℚ)*(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))≤(N:ℚ)*L cVal:=by
   have hNL:(N:ℚ)*L cVal =
     (N:ℚ)*((c.unNum:ℚ)/(mDen:ℚ))-(c.ua:ℚ)*(A:ℚ) +
     (c.vf1:ℚ)*((cVal-1)*(wY:ℚ)+1) +
     (c.vf2:ℚ)*((cVal-2)*(wY:ℚ)+2) +
     (c.vlc1:ℚ)*((cVal-1-(c.d1:ℚ))*(wY:ℚ)+1) +
     (c.vlc2:ℚ)*((cVal-2-(c.d2:ℚ))*(wY:ℚ)+2) +
     (if 1≤c.d1∧2≤c.d2 then
      (c.vres:ℚ)*(((c.d2:ℚ)*(cVal-1)+(c.d1:ℚ)*(cVal-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
       ((c.d2:ℚ)+2*(c.d1:ℚ))) else 0):=by
    dsimp only[L];split_ifs<;>(field_simp[hNQ.ne'];try ring)
   rw[hNL]
   have h1:=mul_le_mul_of_nonneg_left hAzQ (show (0:ℚ)≤(c.ua:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left hf1 (show (0:ℚ)≤(c.vf1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left hf2 (show (0:ℚ)≤(c.vf2:ℚ) by positivity)
   have h4:=mul_le_mul_of_nonneg_left hlc1 (show (0:ℚ)≤(c.vlc1:ℚ) by positivity)
   have h5:=mul_le_mul_of_nonneg_left hlc2 (show (0:ℚ)≤(c.vlc2:ℚ) by positivity)
   linarith
  rw[← mul_div_assoc,div_le_iff₀' hNQ]
  exact hcomb
 have hL_affine: ∀ (x y t:ℚ),L ((1-t)*x+t*y)=(1-t)*L x+t*L y:=by
  intro x y t;dsimp only[L];split_ifs<;>ring
 set t:ℚ:=(cVal-(c.cLoNum:ℚ)/(c.cLoDen:ℚ)) /
   ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)-(c.cLoNum:ℚ)/(c.cLoDen:ℚ))
 have ht0:0≤t:=div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hcltQ).le
 have ht1:t≤1:=(div_le_one (sub_pos.mpr hcltQ)).mpr (sub_le_sub_right hhi _)
 have hcVal_eq:cVal=(1-t)*((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=
  uA3J hcltQ
 have hL_ep: ∀ (cNum cDen:ℕ) (hcD:0<cDen),uASa c cNum cDen=true →
   (c.m=0→L ((cNum:ℚ)/(cDen:ℚ))<0) ∧
   (0<c.m→L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by
  intro cNum cDen hcD hep
  have hcDQ:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast hcD
  have hwYQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  unfold uASa at hep;dsimp only at hep
  set linZ:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*(cDen:ℤ) +
   (c.vf1:ℤ)*(((cNum:ℤ)-(cDen:ℤ))*(wY:ℤ)+(cDen:ℤ)) +
   (c.vf2:ℤ)*(((cNum:ℤ)-2*(cDen:ℤ))*(wY:ℤ)+2*(cDen:ℤ)) +
   (c.vlc1:ℤ)*(((cNum:ℤ)-(1+(c.d1:ℤ))*(cDen:ℤ))*(wY:ℤ)+(cDen:ℤ)) +
   (c.vlc2:ℤ)*(((cNum:ℤ)-(2+(c.d2:ℤ))*(cDen:ℤ))*(wY:ℤ)+2*(cDen:ℤ)) +
   if 1≤c.d1∧2≤c.d2 then
    (c.vres:ℤ)*(((c.d2:ℤ)*((cNum:ℤ)-(cDen:ℤ))+(c.d1:ℤ)*((cNum:ℤ)-2*(cDen:ℤ)) -
     (c.d1:ℤ)*(c.d2:ℤ)*(cDen:ℤ))*(wY:ℤ)+((c.d2:ℤ)+2*(c.d1:ℤ))*(cDen:ℤ))
   else 0
  have hL_eq:L ((cNum:ℚ)/(cDen:ℚ)) =
    ((c.unNum:ℚ)*(N:ℚ)*(cDen:ℚ)+(linZ:ℚ)*(mDen:ℚ))/((N:ℚ)*(mDen:ℚ)*(cDen:ℚ)):=by
   dsimp only[L,linZ]
   split_ifs<;>(push_cast;field_simp[hNQ.ne',hmDenQ.ne',hcDQ.ne'];ring)
  constructor
  ·intro hm0
   have hm0b:(c.m == 0)=true:=beq_iff_eq.mpr hm0
   rw[if_pos hm0b] at hep
   have hZ:c.unNum*(N:ℤ)*(cDen:ℤ)+linZ<0:=by
    simpa [linZ,decide_eq_true_eq] using decide_eq_true_eq.mp hep
   have hm1:(mDen:ℚ)=1:=by dsimp[mDen];simp[hm0b]
   rw[hL_eq,hm1,mul_one,mul_one]
   exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
  ·intro hmpos
   have hm0b:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt hmpos)
   rw[if_neg (by simp[hm0b])] at hep
   have hδD:0<c.δDen:=by by_contra h;simp[Nat.ne_of_gt hmpos,show c.δDen=0 by omega] at h4
   have hδDQ:(0:ℚ)<(c.δDen:ℚ):=by exact_mod_cast hδD
   have hZ:=decide_eq_true_eq.mp hep
   have hv:=uAnP 2 c.m c.s hmpos cNum cDen (by exact_mod_cast hcD)
   simp only[Int.cast_natCast] at hv
   have hmDen_eq:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[mDen];simp[hm0b]
   have hvD_eq:(vquotDen c.m cDen:ℚ)=(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by
    unfold vquotDen;rw[hmDen_eq];push_cast;ring
   have hsub_eq:L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) =
     (((c.unNum:ℚ)*(N:ℚ)*(cDen:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
      (c.vx:ℚ)*(vquotNum 2 c.m c.s cNum cDen:ℚ)) /
     ((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ)):=by
    rw[hL_eq,← hv,hvD_eq];field_simp[hNQ.ne',hmDenQ.ne',hcDQ.ne',hwYQ.ne']
   rw[hsub_eq]
   have hDpos:(0:ℚ)<(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) = -((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ hDpos hδDQ]
   have hQ:(((c.unNum:ℤ)*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
     (c.vx:ℤ)*vquotNum 2 c.m c.s cNum cDen:ℚ)*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ))):=by
    have hZ':((c.unNum*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
      (c.vx:ℤ)*vquotNum 2 c.m c.s cNum cDen)*(c.δDen:ℤ) <
      -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*mDen*(8*(wY:ℤ)*(cDen:ℤ))*(cDen:ℤ))):=by
     simpa [linZ,mDen,hm0b,decide_eq_true_eq] using hZ
    exact_mod_cast hZ'
   push_cast at hQ;linarith
 have hLo:=hL_ep c.cLoNum c.cLoDen hcLoD hepLo
 have hHi:=hL_ep c.cHiNum c.cHiDen hcHiD hepHi
 constructor
 ·intro hm0
  have hvx0:c.vx=0:=by by_contra hne;simp[hm0,hne] at h3
  have hL_lt:L cVal<0:=by rw[hcVal_eq,hL_affine];exact u0C ht0 ht1 (hLo.1 hm0) (hHi.1 hm0)
  have h0le:(0:ℚ)≤L cVal:=by simpa [hvx0] using hsum_all
  linarith
 ·intro hmpos
  have hm0b:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt hmpos)
  have hvxpos:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt hmpos,show c.vx=0 by omega] at h4
  have hvxQ:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast hvxpos
  have hsec:=u9G 2 c.m c.s hmpos hlo hhi hcltQ
  have hL_lt:L cVal-(c.vx:ℚ)*vquotLbQ 2 c.m c.s cVal < -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=by
   have hlin:(1-t)*(L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))) +
     t*(L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))) <
     -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=
    u0C ht0 ht1 (hLo.2 hmpos) (hHi.2 hmpos)
   have hL_c:L cVal=(1-t)*L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=by
    rw[← hL_affine,← hcVal_eq]
   have hsec_m:=mul_le_mul_of_nonneg_left hsec hvxQ.le
   linarith only[hlin,hL_c,hsec_m]
  rw[if_neg (by simp[hm0b])] at hcap
  refine ⟨?_,hcap⟩
  have h1:(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) <
    (c.vx:ℚ)*(vquotLbQ 2 c.m c.s cVal-(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ)):=by
   linarith only[hL_lt,hsum_all]
  exact lt_of_mul_lt_mul_left h1 hvxQ.le
end ProximityPrize.SubmissionBinaryLower.ukI
end
section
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
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
theorem uBcw (c:T1Cert) (hchk:u1l c=true)
  (cVal:ℚ) (hlo:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)≤cVal)
  (hhi:cVal≤(c.cHiNum:ℚ)/(c.cHiDen:ℚ))
  (Az:Finset Idx) (hAz:A≤Az.card)
  (k:Idx→ℕ)
  (hf1:(∑ i∈Az,((2*k i-1:ℕ):ℚ))≤(cVal-1)*(wY:ℚ)+1)
  (hlc1:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))≤(cVal-1-(c.d1:ℚ))*(wY:ℚ)+1)
  (hres:2≤c.d1 →
   (∑ i:Idx,(upu c.d1 c.d0Eff (k i):ℚ)) ≤
    ((c.d1:ℚ)*cVal+((max c.d0Eff (c.d1+1):ℕ):ℚ)*(cVal-1-(c.d1:ℚ)))*(wY:ℚ) +
     ((max c.d0Eff (c.d1+1):ℕ):ℚ)):
  (c.m=0→False) ∧
  (0<c.m →
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 1 c.m c.s cVal-(∑ i:Idx,rankDiffQ 1 c.m c.s (k i))/(N:ℚ) ∧
   checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true ∧
   (c.hasCap2=true→checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2=true)):=by
 unfold u1l at hchk
 dsimp only at hchk
 by_cases h1:(c.cLoDen == 0 || c.cHiDen == 0)=true
 ·rw[if_pos h1] at hchk;cases hchk
 rw[if_neg h1] at hchk
 by_cases h2:(!decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)))=true
 ·rw[if_pos h2] at hchk;cases hchk
 rw[if_neg h2] at hchk
 by_cases h3:(c.m == 0 && c.vx != 0)=true
 ·rw[if_pos h3] at hchk;cases hchk
 rw[if_neg h3] at hchk
 by_cases h4:(c.m != 0 && (c.s<1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true
 ·rw[if_pos h4] at hchk;cases hchk
 rw[if_neg h4] at hchk
 have hcLoD:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by omega] at h1
 have hcHiD:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by omega] at h1
 have hcltZ:(c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen:=by
  have h':decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)=true:=by
   cases hb:decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)
   ·simp[hb] at h2
   ·rfl
  exact decide_eq_true_eq.mp h'
 have hcLoDQ:(0:ℚ)<(c.cLoDen:ℚ):=by exact_mod_cast hcLoD
 have hcHiDQ:(0:ℚ)<(c.cHiDen:ℚ):=by exact_mod_cast hcHiD
 have hcltQ:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
  rw[div_lt_div_iff₀ hcLoDQ hcHiDQ];exact_mod_cast hcltZ
 simp only[Bool.and_eq_true] at hchk
 rcases hchk with ⟨⟨⟨hslope,hpt⟩,⟨hepLo,hepHi⟩⟩,hcap⟩
 set dp:ℕ:=max c.d0Eff (c.d1+1)
 set K0:ℕ:=dp+3
 set mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 have hmDen_pos:0 < mDen:=by
  dsimp[mDen];split_ifs with hm0
  ·norm_num
  ·have:0<c.m:=Nat.pos_of_ne_zero (fun h=> by simp[h] at hm0)
   positivity
 have hmDenQ:(0:ℚ)<(mDen:ℚ):=by exact_mod_cast hmDen_pos
 have hNQ:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have hcardIdx:(Fintype.card Idx:ℚ)=(N:ℚ):=by
  have:Fintype.card Idx=N:=by rw[BinaryIRSProfile.card_index];rfl
  exact_mod_cast this
 have hrk_eq: ∀ k0:ℕ,(c.vx:ℚ)*((ujd 1 c.m c.s k0:ℚ)/(mDen:ℚ)) =
   (c.vx:ℚ)*rankDiffQ 1 c.m c.s k0:=by
  intro k0
  by_cases hm0:c.m=0
  ·have hvx0:c.vx=0:=by
    by_contra hne;simp[hm0,hne] at h3
   simp[hvx0]
  ·have hmpos:0<c.m:=Nat.pos_of_ne_zero hm0
   have hmne:(c.m == 0)=false:=beq_false_of_ne hm0
   have hmDen_eq:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by
    dsimp[mDen];simp[hmne]
   rw[hmDen_eq,uAkv 1 c.m c.s k0 hmpos]
 have hpt_all: ∀ (k0:ℕ) (α:ℚ),(α=0∨α=1) →
   (c.vx:ℚ)*rankDiffQ 1 c.m c.s k0+(c.ua:ℚ)*α ≤
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ)) +
   (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
   (if 2≤c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0):=by
  have hpt_le: ∀ k0≤K0,
    (c.vx:ℚ)*rankDiffQ 1 c.m c.s k0 +
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)) ≤
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
    (if 2≤c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0):=by
   intro k0 hk0
   have hb:=decide_eq_true_eq.mp ((uARf _ _).mp hpt k0 (by omega))
   have hQ:((c.vx:ℚ)*(ujd 1 c.m c.s k0:ℚ) +
     (max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)) -
      (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) -
      (if 2≤c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0))*(mDen:ℚ)) ≤
     (c.unNum:ℚ):=by
    have hZ:((c.vx:ℤ)*ujd 1 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (if 2≤c.d1 then (c.vres:ℤ)*(upu c.d1 c.d0Eff k0:ℤ) else 0))*mDen:ℚ) ≤
      (c.unNum:ℚ):=by
     exact_mod_cast (by simpa [decide_eq_true_eq] using hb:
      (c.vx:ℤ)*ujd 1 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (if 2≤c.d1 then (c.vres:ℤ)*(upu c.d1 c.d0Eff k0:ℤ) else 0))*mDen≤c.unNum)
    push_cast [Int.cast_max] at hZ
    split_ifs at hZ ⊢<;>linarith
   rw[← hrk_eq k0]
   have hdiv:=div_le_div_of_nonneg_right hQ hmDenQ.le
   rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
   linarith
  intro k0 α hα
  have hα_max:(c.ua:ℚ)*α-(c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ)) ≤
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)):=by
   rcases hα with rfl | rfl
   ·simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   ·simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0≤K0
  ·linarith [hpt_le k0 hk0]
  ·have hgt:K0≤k0:=by omega
   have hbase:=hpt_le K0 le_rfl
   have hmax_mono:max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)) ≤
     max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*K0-1:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:((2*K0-1:ℕ):ℚ)≤((2*k0-1:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-1≤2*k0-1)
    have h2:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)≤(c.vf1:ℚ) by positivity)
    linarith only[h2]
   have htail_rk:=uAkw 1 c.m c.s K0 k0 (by dsimp[K0];omega) hgt
   have hslZ:=decide_eq_true_eq.mp hslope
   have hslQ:(c.vx:ℚ)*(rankDiffQ 1 c.m c.s K0-rankDiffQ 1 c.m c.s (K0-1)) ≤
     2*(c.vlc1:ℚ)+(if 2≤c.d1 then 2*((c.d1:ℚ)+(dp:ℚ))*(c.vres:ℚ) else 0):=by
    have h1:((c.vx:ℚ)*((ujd 1 c.m c.s K0:ℚ)-(ujd 1 c.m c.s (K0-1):ℚ))) ≤
      (2*(c.vlc1:ℚ)+(if 2≤c.d1 then 2*((c.d1:ℚ)+(dp:ℚ))*(c.vres:ℚ) else 0))*(mDen:ℚ):=by
     have hZ:((c.vx:ℤ)*(ujd 1 c.m c.s K0-ujd 1 c.m c.s (K0-1)):ℚ) ≤
       ((2*(c.vlc1:ℤ)+if 2≤c.d1 then 2*((c.d1:ℤ)+(dp:ℤ))*(c.vres:ℤ) else 0)*mDen:ℚ):=by
      exact_mod_cast (by simpa [decide_eq_true_eq] using hslZ)
     push_cast at hZ
     split_ifs at hZ ⊢<;>linarith
    have h2:=div_le_div_of_nonneg_right h1 hmDenQ.le
    rw[mul_div_cancel_right₀ _ hmDenQ.ne'] at h2
    have h3:(c.vx:ℚ)*((ujd 1 c.m c.s K0:ℚ)-(ujd 1 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
      (c.vx:ℚ)*(rankDiffQ 1 c.m c.s K0-rankDiffQ 1 c.m c.s (K0-1)):=by
     rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,hrk_eq K0,hrk_eq (K0-1),← mul_sub]
    linarith
   have hlc1_tail:((2*K0-1-c.d1:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)≤((2*k0-1-c.d1:ℕ):ℚ):=by
    have:(2*K0-1-c.d1)+2*(k0-K0)≤2*k0-1-c.d1:=by dsimp[K0,dp] at *;omega
    exact_mod_cast this
   have hres_tail:(if 2≤c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff K0:ℚ) +
     2*((c.d1:ℚ)+(dp:ℚ))*(c.vres:ℚ)*((k0-K0:ℕ):ℚ) else 0) ≤
     (if 2≤c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0):=by
    split_ifs with hd2
    ·have hfn:=uDHV c.d1 c.d0Eff k0 hd2 hgt
     have hfnQ:(upu c.d1 c.d0Eff K0:ℚ) +
       2*((c.d1:ℚ)+(dp:ℚ))*((k0-K0:ℕ):ℚ)≤(upu c.d1 c.d0Eff k0:ℚ):=by
      exact_mod_cast hfn
     have hm:=mul_le_mul_of_nonneg_left hfnQ (show (0:ℚ)≤(c.vres:ℚ) by positivity)
     linarith only[hm]
    ·exact le_rfl
   have hstep_nn:(0:ℚ)≤((k0-K0:ℕ):ℚ):=by positivity
   have hvx_nn:(0:ℚ)≤(c.vx:ℚ):=by positivity
   have hvlc1_nn:(0:ℚ)≤(c.vlc1:ℚ):=by positivity
   have hrk_mul:=mul_le_mul_of_nonneg_left htail_rk hvx_nn
   have hsl_mul:=mul_le_mul_of_nonneg_right hslQ hstep_nn
   have hlc1_mul:=mul_le_mul_of_nonneg_left hlc1_tail hvlc1_nn
   split_ifs at hbase hres_tail hsl_mul ⊢ <;>
    linarith only[hα_max,hbase,hmax_mono,hrk_mul,hsl_mul,hlc1_mul,hres_tail]
 have hsum_all:(c.vx:ℚ)*((∑ i:Idx,rankDiffQ 1 c.m c.s (k i))/(N:ℚ)) ≤
   (c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
   (c.vf1:ℚ)*(((cVal-1)*(wY:ℚ)+1)/(N:ℚ)) +
   (c.vlc1:ℚ)*(((cVal-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
   (if 2≤c.d1 then
    (c.vres:ℚ)*((((c.d1:ℚ)*cVal+(dp:ℚ)*(cVal-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ))/(N:ℚ))
    else 0):=by
  have hpt_i: ∀ i:Idx,
    (c.vx:ℚ)*rankDiffQ 1 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0) ≤
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vf1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) +
    (c.vlc1:ℚ)*((2*k i-1-c.d1:ℕ):ℚ) +
    (if 2≤c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff (k i):ℚ) else 0):=fun i=>
   hpt_all (k i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have hsum:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=> hpt_i i
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,hcardIdx] at hsum
  have hAz_sum:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by
   simp[Finset.sum_ite_mem]
  have hf1_sum:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-1:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[hAz_sum,hf1_sum] at hsum
  have hAzQ:(A:ℚ)≤(Az.card:ℚ):=by exact_mod_cast hAz
  have hres_sum:(∑ i:Idx,if 2≤c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff (k i):ℚ) else 0) ≤
    (if 2≤c.d1 then (c.vres:ℚ)*(((c.d1:ℚ)*cVal+(dp:ℚ)*(cVal-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ)) else 0):=by
   split_ifs with hd2
   ·rw[← Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hres hd2) (by positivity)
   ·simp
  have hcomb:(c.vx:ℚ)*(∑ i:Idx,rankDiffQ 1 c.m c.s (k i)) ≤
    (N:ℚ)*((c.unNum:ℚ)/(mDen:ℚ))-(c.ua:ℚ)*(A:ℚ) +
    (c.vf1:ℚ)*((cVal-1)*(wY:ℚ)+1) +
    (c.vlc1:ℚ)*((cVal-1-(c.d1:ℚ))*(wY:ℚ)+1) +
    (if 2≤c.d1 then (c.vres:ℚ)*(((c.d1:ℚ)*cVal+(dp:ℚ)*(cVal-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ)) else 0):=by
   have ha:=mul_le_mul_of_nonneg_left hAzQ (show (0:ℚ)≤(c.ua:ℚ) by positivity)
   have hb:=mul_le_mul_of_nonneg_left hf1 (show (0:ℚ)≤(c.vf1:ℚ) by positivity)
   have hc:=mul_le_mul_of_nonneg_left hlc1 (show (0:ℚ)≤(c.vlc1:ℚ) by positivity)
   linarith only[hsum,hres_sum,ha,hb,hc]
  have hdiv:=div_le_div_of_nonneg_right hcomb hNQ.le
  rw[mul_div_assoc] at hdiv
  refine hdiv.trans ?_
  split_ifs<;>(field_simp[hNQ.ne'];linarith)
 let L (x:ℚ):ℚ:=
  (c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
  (c.vf1:ℚ)*(((x-1)*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vlc1:ℚ)*(((x-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
  (if 2≤c.d1 then
   (c.vres:ℚ)*((((c.d1:ℚ)*x+(dp:ℚ)*(x-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ))/(N:ℚ))
   else 0)
 have hL_affine: ∀ (x y t:ℚ),L ((1-t)*x+t*y)=(1-t)*L x+t*L y:=by
  intro x y t;dsimp only[L];split_ifs<;>ring
 set t:ℚ:=(cVal-(c.cLoNum:ℚ)/(c.cLoDen:ℚ)) /
   ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)-(c.cLoNum:ℚ)/(c.cLoDen:ℚ))
 have ht0:0≤t:=div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hcltQ).le
 have ht1:t≤1:=(div_le_one (sub_pos.mpr hcltQ)).mpr (sub_le_sub_right hhi _)
 have hcVal_eq:cVal=(1-t)*((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=
  uA3J hcltQ
 have hL_ep: ∀ (cNum cDen:ℕ) (hcD:0<cDen),uASZ c cNum cDen=true →
   (c.m=0→L ((cNum:ℚ)/(cDen:ℚ))<0) ∧
   (0<c.m→L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by
  intro cNum cDen hcD hep
  have hcDQ:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast hcD
  have hwYQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  unfold uASZ at hep
  dsimp only at hep
  set linZ:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*(cDen:ℤ) +
   (c.vf1:ℤ)*(((cNum:ℤ)-(cDen:ℤ))*(wY:ℤ)+(cDen:ℤ)) +
   (c.vlc1:ℤ)*(((cNum:ℤ)-(1+(c.d1:ℤ))*(cDen:ℤ))*(wY:ℤ)+(cDen:ℤ)) +
   if 2≤c.d1 then
    (c.vres:ℤ)*((((c.d1:ℤ)*(cNum:ℤ)+(dp:ℤ)*((cNum:ℤ)-(1+(c.d1:ℤ))*(cDen:ℤ)))*(wY:ℤ)+(dp:ℤ)*(cDen:ℤ)))
   else 0
  have hL_eq:L ((cNum:ℚ)/(cDen:ℚ)) =
    ((c.unNum:ℚ)*(N:ℚ)*(cDen:ℚ)+(linZ:ℚ)*(mDen:ℚ))/((N:ℚ)*(mDen:ℚ)*(cDen:ℚ)):=by
   dsimp only[L,linZ]
   split_ifs<;>(push_cast;field_simp[hNQ.ne',hmDenQ.ne',hcDQ.ne'];ring)
  constructor
  ·intro hm0
   have hm0b:(c.m == 0)=true:=beq_iff_eq.mpr hm0
   rw[if_pos hm0b] at hep
   have hZ:c.unNum*(N:ℤ)*(cDen:ℤ)+linZ<0:=by
    simpa [linZ,dp,decide_eq_true_eq] using decide_eq_true_eq.mp hep
   have hm1:(mDen:ℚ)=1:=by dsimp[mDen];simp[hm0b]
   rw[hL_eq,hm1,mul_one,mul_one]
   exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
  ·intro hmpos
   have hm0b:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt hmpos)
   rw[if_neg (by simp[hm0b])] at hep
   have hδD:0<c.δDen:=by by_contra h;simp[Nat.ne_of_gt hmpos,show c.δDen=0 by omega] at h4
   have hδDQ:(0:ℚ)<(c.δDen:ℚ):=by exact_mod_cast hδD
   have hZ:=decide_eq_true_eq.mp hep
   have hv:=uAnP 1 c.m c.s hmpos cNum cDen (by exact_mod_cast hcD)
   simp only[Int.cast_natCast] at hv
   have hmDen_eq:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[mDen];simp[hm0b]
   have hvD_eq:(vquotDen c.m cDen:ℚ)=(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by
    unfold vquotDen;rw[hmDen_eq];push_cast;ring
   have hsub_eq:L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) =
     (((c.unNum:ℚ)*(N:ℚ)*(cDen:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
      (c.vx:ℚ)*(vquotNum 1 c.m c.s cNum cDen:ℚ)) /
     ((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ)):=by
    rw[hL_eq,← hv,hvD_eq]
    field_simp[hNQ.ne',hmDenQ.ne',hcDQ.ne',hwYQ.ne']
   rw[hsub_eq]
   have hDpos:(0:ℚ)<(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) = -((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ hDpos hδDQ]
   have hQ:(((c.unNum:ℤ)*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
     (c.vx:ℤ)*vquotNum 1 c.m c.s cNum cDen:ℚ)*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ))):=by
    have hZ':((c.unNum*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
      (c.vx:ℤ)*vquotNum 1 c.m c.s cNum cDen)*(c.δDen:ℤ) <
      -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*mDen*(8*(wY:ℤ)*(cDen:ℤ))*(cDen:ℤ))):=by
     simpa [linZ,dp,mDen,hm0b,decide_eq_true_eq] using hZ
    exact_mod_cast hZ'
   push_cast at hQ;linarith
 have hLo:=hL_ep c.cLoNum c.cLoDen hcLoD hepLo
 have hHi:=hL_ep c.cHiNum c.cHiDen hcHiD hepHi
 constructor
 ·intro hm0
  have hvx0:c.vx=0:=by by_contra hne;simp[hm0,hne] at h3
  have hL_lt:L cVal<0:=by
   rw[hcVal_eq,hL_affine];exact u0C ht0 ht1 (hLo.1 hm0) (hHi.1 hm0)
  have h0le:(0:ℚ)≤L cVal:=by simpa [hvx0,L] using hsum_all
  linarith
 ·intro hmpos
  have hm0b:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt hmpos)
  have hvxpos:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt hmpos,show c.vx=0 by omega] at h4
  have hvxQ:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast hvxpos
  have hsec:=u9G 1 c.m c.s hmpos hlo hhi hcltQ
  have hL_lt:L cVal-(c.vx:ℚ)*vquotLbQ 1 c.m c.s cVal < -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=by
   have hlin:(1-t)*(L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))) +
     t*(L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))) <
     -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=
    u0C ht0 ht1 (hLo.2 hmpos) (hHi.2 hmpos)
   have hL_c:L cVal=(1-t)*L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=by
    rw[← hL_affine,← hcVal_eq]
   have hsec_m:=mul_le_mul_of_nonneg_left hsec hvxQ.le
   linarith only[hlin,hL_c,hsec_m]
  have hsurp:(c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 1 c.m c.s cVal-(∑ i:Idx,rankDiffQ 1 c.m c.s (k i))/(N:ℚ):=by
   have h1:(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) <
     (c.vx:ℚ)*(vquotLbQ 1 c.m c.s cVal-(∑ i:Idx,rankDiffQ 1 c.m c.s (k i))/(N:ℚ)):=by
    dsimp only[L] at hL_lt;linarith only[hL_lt,hsum_all]
   exact lt_of_mul_lt_mul_left h1 hvxQ.le
  rw[if_neg (by simp[hm0b])] at hcap
  simp only[Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at hcap
  refine ⟨hsurp,hcap.1,fun h2=> ?_⟩
  rcases hcap.2 with hno | hok
  ·rw[h2] at hno;cases hno
  ·exact hok
end ProximityPrize.SubmissionBinaryLower.ukI
end
section
namespace ProximityPrize.SubmissionBinaryLower.uxT
open uke ukI
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
def uAqK:List T1Cert:=[
 ⟨0,1,1048574,1048575,1979,100,170,12,0,0,92413189,0,1000000000,28269258837900,6316867,687454958,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,2,2,1,1979,100,30,2,2,2,59503424,2,1000000000,906446918400,1,1024,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,4,4,1,1979,100,14,1,0,0,33,0,1000,203596,1,1024,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,6,6,1,1979,100,10,1,0,0,34,0,1000,110200,6436100,7683221477,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,8,8,1,1979,100,10,1,0,0,31,0,1000,112300,1022380,138789391,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,10,10,1,1979,100,10,1,0,0,29,0,1000,113900,3819809,280328627,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,12,12,1,1979,100,8,6,0,0,213213108,0,1000000000,172189249792,280905587,999548636,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,14,14,1,1979,100,8,1,0,0,16,0,1000,85736,11075259875,96843589182554112,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,16,16,1,1979,100,8,1,0,0,16,0,1000,85736,10154656,985352471,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,18,18,1,1979,100,8,1,0,0,16,0,1000,85736,6281090,415132349,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,3,3145724,1048575,1979,100,100,12,0,0,84964302,13613570,1000000000,11063864300000,1,512,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,4,4,1,1979,100,170,12,0,0,0,12019503,1000000000,30592636363300,967339,277770084,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,6,6,1,1979,100,28,2,0,0,0,6138393,1000000000,852624998432,1408022,318891151,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,8,8,1,1979,100,10,2,2,2,2,8892696,1000000000,139200901400,5371002,555691807,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,10,10,1,1979,100,10,1,0,0,0,24,10000,1184000,1,512,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,12,12,1,1979,100,10,1,0,0,0,2,1000,119200,3602997,394375955,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,14,14,1,1979,100,10,1,0,0,0,15,10000,1225000,9239015,867862672,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,16,16,1,1979,100,10,1,0,0,0,1,1000,128600,1483496,241004525,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,18,18,1,1979,100,10,1,0,0,0,1,1000,126400,15732017,988486798,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,5,28,5,1979,100,52,16,0,0,0,715,24336,100340032,1,4096,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,6,6,1,1979,100,70,48,0,0,0,54408164,1000000000,11020999964000,12380356,5550109427,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,8,8,1,1979,100,14,2,0,0,0,7,1000,253096,1,512,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,10,10,1,1979,100,8,6,0,0,0,18298319,1000000000,192392270208,36366739,422569931,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,12,12,1,1979,100,40,6,0,0,0,7656250,1000000000,2216000000000,10775462,211674181,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBaV:uAqK.all ukI.u1l=true:=by decide +kernel
def uAqL:List T1Cert:=[
 ⟨4,14,14,1,1979,100,10,1,0,0,0,13,10000,1260200,2240683,2247549820,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,16,16,1,1979,100,10,1,0,0,0,1,1000,129000,4034629,970920136,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,18,18,1,1979,100,10,1,0,0,0,1,1000,127600,6544192,660012641,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,7,7340024,1048575,1979,100,21,11,0,0,0,3802349,100000000,89471758641,740496988891,68118110429773824,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,8,8,1,99,8,10,10,1084884390,216976878,0,31806775,978670000,335683810000,1,512,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,8,99,8,67,4,10,8,0,0,0,22500001,1000000000,329999994400,129683787,625597318,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,8,67,4,1979,100,10,1,0,0,0,15,10000,1282000,5799289,801742240,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,10,10,1,1979,100,40,6,0,0,0,7656250,1000000000,2338500000000,6256775,895312431,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,12,12,1,1979,100,8,2,0,0,0,45921416,10000000000,1137858820096,4660101,760211408,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,14,14,1,1979,100,10,2,2,2,2,3321349,1000000000,172836843200,5635765,461949004,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,16,16,1,1979,100,10,1,0,0,0,113636364,100000000000,12772727268800,14308166,9978805413,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,18,18,1,1979,100,10,1,0,0,0,8,10000,1322000,4665415,4658040232,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,9,9437174,1048575,72351673,4194300,10,8,0,0,0,25666667,1000000000,314833332500,6551983,512234190,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,9,72351673,4194300,1979,100,8,6,0,0,0,6023598,1000000000,268582236544,80812909,557798415,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,10,10,1,71,4,8,6,0,0,0,1657011,100000000,20773369986,20058969471,8004396868698112,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,10,71,4,1979,100,10,1,0,0,0,13888889,10000000000,1274999999000,1,32768,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,12,12,1,1979,100,8,6,0,0,0,10660656,1000000000,232230057472,31634425,680342444,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,14,14,1,1979,100,10,8,0,0,0,14318182,1000000000,384409090000,39321930,301342309,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,16,16,1,1979,100,10,8,0,0,0,10416667,1000000000,418999996800,171569957,951007854,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,18,18,1,1979,100,10,8,0,0,0,7307693,1000000000,459384605000,168688311,829572712,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨10,11,11534324,1048575,76545973,4194300,8,6,0,0,0,11718750,1000000000,228250000000,1413811,207705341,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨10,11,76545973,4194300,1979,100,8,6,0,0,0,4836310,1000000000,275452376960,2943611,24596685,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨10,12,12,1,1979,100,10,8,0,0,0,117,10000,4160400,83019371443,17262956458803200,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨10,14,14,1,1979,100,10,8,0,0,0,10416667,1000000000,429416663800,81210439,978791024,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨10,16,16,1,1979,100,8,6,0,0,0,4926717,1000000000,273117855232,55889129,724674673,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBaW:uAqL.all ukI.u1l=true:=by decide +kernel
def uAqM:List T1Cert:=[
⟨10,18,18,1,1979,100,8,2,0,0,0,13950893,10000000000,1376785713024,1,512,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,13,13631474,1048575,1979,100,10,8,80918009352,8990889928,0,1000000000,100000000000,43800000000000,219282631,9201786795,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,14,14,1,1979,100,10,8,0,0,0,9,1000,452000,34265109,992853083,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,16,16,1,1979,100,8,4,0,0,0,3904855,1000000000,209011427840,15794559,807147512,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,18,18,1,1979,100,10,3,2,2,2,2634833,1000000000,257992106000,1,256,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨14,15,15728624,1048575,1979,100,10,8,140,13,0,7,1000,482900,11283851,392329348,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨14,16,16,1,1979,100,8,6,279917002,25447001,0,3442797,1000000000,289338980032,40445410,960706807,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨14,18,18,1,1979,100,10,8,0,0,0,6666667,1000000000,488333329300,85491302,794245125,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨16,17,17825774,1048575,1979,100,10,8,0,0,0,7307693,1000000000,480576914700,23076850,272336429,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨16,18,18,1,1979,100,8,4,0,0,0,1,1000,239120,253635,26559991,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨18,19,19922924,1048575,1979,100,10,8,878765802,67597370,0,4354839,1000000000,533403220900,26663377,293483102,⟨false,0,0,0,0,0,0,0,0,0⟩,true,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBaX:uAqM.all ukI.u1l=true:=by decide +kernel
def u95:List T1Cert:=uAqK ++ uAqL ++ uAqM
theorem uBaZ:u95.all ukI.u1l=true:=by
 simp only[u95,List.all_append,uBaV,uBaW,uBaX,Bool.true_and]
noncomputable def uls (c:T2Cert):Bool :=
 uje.uAXe c || ukI.uAD5 c
def uAqN:List T2Cert:=[
 ⟨0,0,2097148,1048575,1979,100,10,3,0,0,0,13214739702,0,0,100000000000,18978526029800,101928074,9271253103,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨1,0,2097148,1048575,2278,1000,568,99,32857754,32857754,0,16398656,0,0,100000000,65009900026498,109590422341835,718060350280302592,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨1,0,1139,500,29,10,0,0,0,0,0,0,0,0,0,0,0,1,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨1,0,29,10,3,1,250,42,0,0,0,15479200001,0,0,100000000000,12586100000000000,18016979423063,619316592640000000,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨1,0,3,1,2179,200,52,9,0,0,0,737,0,0,5408,29441152,1,2048,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨1,0,2179,200,1979,100,8,2,0,0,0,39062500,0,0,1000000000,132000000000,8712749,858681616,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBaa:uAqN.all uls=true:=by decide +kernel
def uAqO:List T2Cert:=[
 ⟨2,0,3145723,1048575,1979,100,100,12,0,0,0,77576102,62411950,0,1000000000,20066000000000,3509722,308496517,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,0,5242873,1048575,1979,100,100,12,0,0,0,38263051,101200000,0,1000000000,20066000000000,22625842,983089171,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,0,7340023,1048575,1979,100,10,2,0,0,0,0,33,0,1000,205200,1,512,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,0,9437173,1048575,1979,100,8,2,0,0,0,0,35997261,0,1000000000,133177051776,9570951,656283089,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨10,0,11534323,1048575,1979,100,8,6,0,0,0,0,209343913,0,1000000000,194611937408,138037107,777164798,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,0,13631473,1048575,1979,100,8,2,0,0,0,0,18,0,1000,142480,1,256,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBab:uAqO.all uls=true:=by decide +kernel
def uAqP:List T2Cert:=[
 ⟨14,0,15728623,1048575,1979,100,8,2,0,0,0,0,16,0,1000,143760,10531210,945816869,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨16,0,17825773,1048575,1979,100,8,2,0,0,0,0,16,0,1000,143760,9424067,526120805,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨18,0,19922923,1048575,1979,100,8,2,0,0,0,0,16,0,1000,143760,11255255,541535439,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,2,4194298,1048575,1979,100,10,2,0,0,0,4326680823,0,0,100000000000,19701995753100,29110493,3486902550,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨1,2,4194298,1048575,1979,100,170,12,0,0,0,60449827,0,0,1000000000,57866000000000,5663297,921500324,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,2,4194298,1048575,1979,100,100,12,0,0,0,14376653,0,31337225,1000000000,20066000000000,10601117,854028301,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBac:uAqP.all uls=true:=by decide +kernel
def uAqQ:List T2Cert:=[
 ⟨3,2,4194298,1048575,1979,100,100,12,118726653,39575551,0,0,0,20030000,1000000000,20888200000000,1,1024,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,5242873,1048575,48639891,5592400,264,56,25088797,8362932,0,0,0,3237034,100000000,15457750210050,6743599515307,134440942894055424,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,2,48639891,5592400,1979,100,264,56,0,0,0,0,0,3237034,100000000,15457750210050,1891968739198157,25807262464805437440,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,2,7340023,1048575,1979,100,170,12,0,0,0,23861676,0,7510814,1000000000,60057624852400,100128581969623,11348327130988544000,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,2,9437173,1048575,1979,100,10,2,0,0,0,202062293,0,350000000,100000000000,20890000000000,18203533,5464956064,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨10,2,11534323,1048575,1979,100,8,6,0,0,0,0,0,17452605,1000000000,214683797120,76570059,773801993,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,2,13631473,1048575,1979,100,100,12,0,0,0,39313051,0,7003572,1000000000,21732785360000,2491459,37214492,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBad:uAqQ.all uls=true:=by decide +kernel
def uAqR:List T2Cert:=[
 ⟨14,2,15728623,1048575,1979,100,8,2,0,0,0,0,0,1,1000,145424,1,512,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨16,2,17825773,1048575,1979,100,8,2,0,0,0,0,0,1,1000,144400,9340107,723346024,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨18,2,19922923,1048575,1979,100,8,2,0,0,0,0,0,4,10000,1507264,10939961793,370015237153226752,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,4,6291448,1048575,1979,100,10,2,0,0,0,34,0,0,1000,201200,8381437,917997929,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBae:uAqR.all uls=true:=by decide +kernel
def uAaK:List T2Cert:=uAqN ++ uAqO ++ uAqP ++ uAqQ ++ uAqR
theorem uBaf:uAaK.all uls=true:=by
 simp only[uAaK,List.all_append,uBaa,uBab,uBac,uBad,uBae,Bool.true_and]
def uAqS:List T2Cert:=[
 ⟨1,4,6291448,1048575,1979,100,10,2,0,0,0,4074392002,0,0,100000000000,20185121599600,53730019,8625149283,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,4,6291448,1048575,1979,100,10,3,0,0,0,0,0,19166667,1000000000,213666666400,7722887,533509689,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨3,4,6291448,1048575,1979,100,100,12,0,0,0,0,0,14307143,1000000000,21231571420000,1,256,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,4,6291448,1048575,1979,100,90,18,0,0,0,0,4259203351,2440917108,100000000000,1796771428551200,31910149,3614220659,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨5,4,6291448,1048575,1979,100,100,12,0,0,0,10436266,0,14307143,1000000000,21231571420000,8510777,3655291414,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,4,7340023,1048575,1979,100,100,12,48222742,9644549,0,0,0,12929351,1000000000,21507129890000,60215050216571,11853703854161920000,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBag:uAqS.all uls=true:=by decide +kernel
def uAqT:List T2Cert:=[
 ⟨8,4,9437173,1048575,1979,100,100,12,0,0,0,39313051,0,8258334,1000000000,22441333200000,3263597,478040894,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨10,4,11534323,1048575,1979,100,100,12,0,0,0,38788051,0,7078572,1000000000,22677285600000,8670701,398865625,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,4,13631473,1048575,1979,100,10,2,0,0,0,0,0,16,10000,2175600,9132431919,253938287457075200,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨14,4,15728623,1048575,1979,100,8,2,0,0,0,0,0,1348806,1000000000,143058230272,2807259,398733665,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨16,4,17825773,1048575,1979,100,100,12,0,0,0,39313051,0,4850000,1000000000,23186000000000,61637752,850162593,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨18,4,19922923,1048575,1979,100,8,2,0,0,0,0,0,71022728,100000000000,14709090902016,59754409,8982113757,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBah:uAqT.all uls=true:=by decide +kernel
def uAqU:List T2Cert:=[
 ⟨0,6,8388598,1048575,1979,100,100,12,0,0,0,100150000,0,0,1000000000,19085500000000,19865385,248617066,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨1,6,8388598,1048575,1979,100,10,2,0,0,0,31,0,0,1000,206400,5460395,792523089,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,6,8388598,1048575,1979,100,10,2,0,0,0,0,0,377429497,79121288000,16267124091800,1,128,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨3,6,8388598,1048575,1979,100,100,12,0,0,0,0,0,11127778,1000000000,21422333320000,21061766,980408343,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,6,8388598,1048575,1979,100,100,12,0,0,0,0,0,12518750,1000000000,21338875000000,10817677,978942288,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨5,6,8388598,1048575,1979,100,90,18,31714365882,6342873177,0,0,459099135,1534792369,100000000000,1943563636309700,68227857155771,9009018893972275200,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBai:uAqU.all uls=true:=by decide +kernel
def uAqV:List T2Cert:=[
 ⟨6,6,8388598,1048575,1979,100,90,18,26317249604,5263449921,0,0,0,1534792369,100000000000,1943563636222000,68227857155771,9009018893972275200,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨7,6,8388598,1048575,1979,100,59,14,19840366378,3968073276,0,0,0,1726254212,100000000000,857018181760560,10819792176057,2756181371936309248,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,6,9437173,1048575,1979,100,100,12,0,0,0,12285779,0,9009091,1000000000,22291181800000,60215050216571,11853703854161920000,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨10,6,11534323,1048575,1979,100,9,6,0,0,0,2659930,0,1350309,100000000,29006248784,31045046875,95156258337718272,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,6,13631473,1048575,1979,100,100,12,0,0,0,39313051,0,5447223,1000000000,23787166340000,15009612,962831287,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨14,6,15728623,1048575,1979,100,100,12,0,0,0,39838051,0,4850000,1000000000,24059000000000,19159319,630429022,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBaj:uAqV.all uls=true:=by decide +kernel
def uAaL:List T2Cert:=uAqS ++ uAqT ++ uAqU ++ uAqV
theorem uBak:uAaL.all uls=true:=by
 simp only[uAaL,List.all_append,uBag,uBah,uBai,uBaj,Bool.true_and]
def uAqW:List T2Cert:=[
 ⟨16,6,17825773,1048575,1979,100,8,3,0,0,0,0,0,1116618,1000000000,193565341952,25221406537,301704722975293440,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨18,6,19922923,1048575,1979,100,100,12,0,0,0,39838051,0,3997917,1000000000,24458874540000,32131591,515947029,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,8,10485748,1048575,1979,100,8,2,0,0,0,23,0,0,1000,137808,16203436,8817689295,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨1,8,10485748,1048575,1979,100,100,12,0,0,0,0,0,11127778,1000000000,20086999960000,69592065,923442719,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,8,10485748,1048575,1979,100,100,12,0,0,0,0,0,9910000,1000000000,20921800000000,48619437,875371046,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨3,8,10485748,1048575,1979,100,10,2,0,0,0,0,0,7,2200,460000,1,128,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBal:uAqW.all uls=true:=by decide +kernel
def uAqX:List T2Cert:=[
 ⟨4,8,10485748,1048575,1979,100,8,6,0,0,0,0,0,18933870,1000000000,216835151360,4822790,126393223,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨5,8,10485748,1048575,1979,100,8,6,0,0,0,0,0,17477419,1000000000,223546478464,1,128,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,8,10485748,1048575,1979,100,100,12,0,0,0,0,0,8258334,1000000000,22441333200000,761245,81899964,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨7,8,10485748,1048575,1979,100,100,12,0,0,0,0,0,9009091,1000000000,22291181800000,1,2048,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,8,10485748,1048575,1979,100,100,13,10363165853,1480452265,0,0,0,849504340,100000000000,2307408177280000,1845760438531,330994519375872000,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨9,8,10485748,1048575,1979,100,96,14,263340900886,37620128698,0,0,0,9124021951,1135287843840,25235405250444288,10502466055055,1790709864075362304,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBam:uAqX.all uls=true:=by decide +kernel
def uAqY:List T2Cert:=[
 ⟨10,8,11534323,1048575,1979,100,330,55,0,0,0,3402096541,0,1023905724,100000000000,27344859999568800,2752617,925936835,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,8,13631473,1048575,1979,100,100,13,0,0,0,706362606,0,714000000,100000000000,2364320000000000,1,2048,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨14,8,15728623,1048575,1979,100,100,12,0,0,0,39838051,0,4409091,1000000000,24861454480000,5644377,546430780,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨16,8,17825773,1048575,1979,100,8,6,0,0,0,0,0,4349167,1000000000,285598397440,50271107,784431844,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨18,8,19922923,1048575,1979,100,8,3,0,0,0,0,0,548928,1000000000,199990042624,84527,10811938,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,10,12582898,1048575,1979,100,8,2,0,0,0,20,0,0,1000,139920,3840473,444316924,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBan:uAqY.all uls=true:=by decide +kernel
def uAqZ:List T2Cert:=[
 ⟨1,10,12582898,1048575,1979,100,8,2,0,0,0,20,0,0,1000,141200,14259346,8351858793,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,10,12582898,1048575,1979,100,100,12,0,0,0,0,0,8258334,1000000000,20954833080000,52341943,695932807,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨3,10,12582898,1048575,1979,100,8,3,0,0,0,0,0,630983714,100000000000,15907831553536,81705300,1931053363,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,10,12582898,1048575,1979,100,10,2,0,0,0,0,0,2,1000,214600,5362885,991398019,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨5,10,12582898,1048575,1979,100,10,2,0,0,0,0,324392002,200000000,100000000000,21500000000000,1,1024,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,10,12582898,1048575,1979,100,100,12,0,0,0,0,0,6128125,1000000000,23256062500000,10200396,544589885,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBao:uAqZ.all uls=true:=by decide +kernel
def uAaM:List T2Cert:=uAqW ++ uAqX ++ uAqY ++ uAqZ
theorem uBap:uAaM.all uls=true:=by
 simp only[uAaM,List.all_append,uBal,uBam,uBan,uBao,Bool.true_and]
def uAqa:List T2Cert:=[
 ⟨7,10,12582898,1048575,1979,100,8,6,0,0,0,0,0,11290736,1000000000,246081860096,15292235,686949911,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,10,12582898,1048575,1979,100,100,12,0,0,0,0,0,6128125,1000000000,23501187500000,1278749,197515583,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨9,10,12582898,1048575,1979,100,100,12,0,0,0,0,1323642288,653666667,100000000000,2332959999860000,1,1024,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨10,10,12582898,1048575,1979,100,100,12,0,0,0,0,0,6536667,1000000000,23329599860000,1,1024,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨11,10,12582898,1048575,1979,100,100,12,0,0,0,355551,0,6536667,1000000000,23329599860000,60215050216571,11853703854161920000,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,10,13631473,1048575,1979,100,330,55,13849645931,1538849548,0,0,0,921315755,100000000000,28149247431226500,42095584,9181005791,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBaq:uAqa.all uls=true:=by decide +kernel
def uAqb:List T2Cert:=[
 ⟨14,10,15728623,1048575,1979,100,100,12,0,0,0,14311735,0,5105264,1000000000,24360209920000,1,2048,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨16,10,17825773,1048575,1979,100,20,4,0,0,0,3434417148,0,322115385,100000000000,107426923060000,39357590,9793155947,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨18,10,19922923,1048575,1979,100,100,12,0,0,0,39838051,0,3426786,1000000000,26206535400000,18260266,982508185,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,12,14680048,1048575,1979,100,8,2,0,0,0,16,0,0,1000,142736,5960540,579776611,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨1,12,14680048,1048575,1979,100,8,2,0,0,0,16,0,0,1000,143760,2588276,412096713,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,12,14680048,1048575,1979,100,100,12,0,0,0,0,0,7003572,1000000000,21032428160000,66563382,702020635,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBar:uAqb.all uls=true:=by decide +kernel
def uAqc:List T2Cert:=[
 ⟨3,12,14680048,1048575,1979,100,100,12,0,0,0,0,0,6536667,1000000000,21760799780000,31293242,408487751,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨4,12,14680048,1048575,1979,100,100,12,0,0,0,0,0,6128125,1000000000,22398125000000,51875564,854982709,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨5,12,14680048,1048575,1979,100,8,3,0,0,0,0,0,413078247,100000000000,16973543312896,205546193,6936884804,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,12,14680048,1048575,1979,100,10,2,0,0,0,0,74392002,166666667,100000000000,21699999998400,1,1024,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨7,12,14680048,1048575,1979,100,8,6,0,0,0,0,0,8244637,1000000000,258787458560,54644136,925971403,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,12,14680048,1048575,1979,100,100,12,0,0,0,0,0,4850000,1000000000,24350000000000,9519790,736399793,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBas:uAqc.all uls=true:=by decide +kernel
def uAqd:List T2Cert:=[
 ⟨9,12,14680048,1048575,1979,100,8,6,0,0,0,0,0,6696429,1000000000,270142855168,6125883,198843577,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨10,12,14680048,1048575,1979,100,8,6,0,0,0,0,0,7031250,1000000000,268600000000,18657463,626024277,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨11,12,14680048,1048575,1979,100,100,13,0,0,0,0,21341043,5576316,1000000000,24769052480000,1845760438531,330994519375872000,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,12,14680048,1048575,1979,100,8,6,0,0,0,0,0,6541851,1000000000,272945368960,59677784009,195456521683861504,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨13,12,14680048,1048575,1979,100,100,13,0,0,0,10188411,0,5576316,1000000000,24769052480000,1845760438531,330994519375872000,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨14,12,15728623,1048575,1979,100,100,12,0,0,0,4101209,0,5105264,1000000000,24360209920000,1,2048,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBat:uAqd.all uls=true:=by decide +kernel
def uAaN:List T2Cert:=uAqa ++ uAqb ++ uAqc ++ uAqd
theorem uBau:uAaN.all uls=true:=by
 simp only[uAaN,List.all_append,uBaq,uBar,uBas,uBat,Bool.true_and]
def uAqe:List T2Cert:=[
 ⟨16,12,17825773,1048575,1979,100,8,6,0,0,0,0,0,3718335,1000000000,292876143360,44670931,986887108,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨18,12,19922923,1048575,1979,100,10,3,31633333334,2433333334,0,294948803,0,133333334,100000000000,29319999992000,20484214889,211810269895065600,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,14,16777198,1048575,1979,100,8,2,0,0,0,16,0,0,1000,142736,2135372,112318679,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨1,14,16777198,1048575,1979,100,8,2,0,0,0,16,0,0,1000,143760,4533502,301997453,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,14,16777198,1048575,1979,100,8,2,0,0,0,0,0,1,1000,144656,10946275,950881026,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨3,14,16777198,1048575,1979,100,8,2,0,0,0,0,0,1,1000,144912,8772260,922258129,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBav:uAqe.all uls=true:=by decide +kernel
def uAqf:List T2Cert:=[
 ⟨4,14,16777198,1048575,1979,100,8,6,0,0,0,0,0,6756480,1000000000,259326768640,20771713,156012480,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨5,14,16777198,1048575,1979,100,8,2,0,0,0,0,0,1175020,1000000000,143923028480,7122639,903139157,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,14,16777198,1048575,1979,100,8,2,0,0,0,0,0,11172259,10000000000,1447046805120,1,512,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨7,14,16777198,1048575,1979,100,10,2,0,0,0,0,311435951,119047620,100000000000,22099999992000,4108222,2132767557,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,14,16777198,1048575,1979,100,8,6,0,0,0,0,0,5521853,1000000000,275885371776,8931631,129964047,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨9,14,16777198,1048575,1979,100,100,12,0,0,0,0,0,4217392,1000000000,24999477760000,15305149,890558361,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBaw:uAqf.all uls=true:=by decide +kernel
def uAqg:List T2Cert:=[
 ⟨10,14,16777198,1048575,1979,100,100,12,0,0,0,0,0,4619048,1000000000,24710285440000,10222769,968183330,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨11,14,16777198,1048575,1979,100,13,4,23660531571,2150957416,0,0,0,462936218,100000000000,49294015707380,28393775,5872165428,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,14,16777198,1048575,1979,100,8,6,315693540,28699413,0,0,0,3580730,1000000000,293791660800,17219002,504527955,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨13,14,16777198,1048575,1979,100,8,6,231562086,21051099,0,0,0,3736414,1000000000,292695645440,9015722,269883203,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨14,14,16777198,1048575,1979,100,8,6,191464222,17405839,0,0,0,3736414,1000000000,292695645440,14602069,444494561,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨15,14,16777198,1048575,1979,100,8,5,21243294533,1931208594,0,0,0,305706522,100000000000,26147826085120,189051676,9285146105,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBax:uAqg.all uls=true:=by decide +kernel
def uAqh:List T2Cert:=[
 ⟨16,14,17825773,1048575,1979,100,99,12,0,0,0,1096955,0,420986,100000000,2493430929386,29434300853803,5846603356163801088,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨18,14,19922923,1048575,1979,100,10,3,25913366232,1993335864,0,0,0,148148149,100000000000,29088888875600,20484214889,211810269895065600,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨0,16,18874348,1048575,1979,100,8,2,0,0,0,16,0,0,1000,142736,3655335,153350621,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨1,16,18874348,1048575,1979,100,8,2,0,0,0,16,0,0,1000,143760,17128809,863501734,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨2,16,18874348,1048575,1979,100,8,2,0,0,0,0,0,5,10000,1496000,14152613,6981493171,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨3,16,18874348,1048575,1979,100,8,6,0,0,0,0,0,7401316,1000000000,244157893120,42538641,273778583,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBay:uAqh.all uls=true:=by decide +kernel
def uAaO:List T2Cert:=uAqe ++ uAqf ++ uAqg ++ uAqh
theorem uBaz:uAaO.all uls=true:=by
 simp only[uAaO,List.all_append,uBav,uBaw,uBax,uBay,Bool.true_and]
def uAqi:List T2Cert:=[
 ⟨4,16,18874348,1048575,1979,100,8,6,0,0,0,0,0,4338437,1000000000,276795684864,131422771,989856138,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨5,16,18874348,1048575,1979,100,8,6,0,0,0,0,0,4145545,1000000000,280264027520,103560662,872743627,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨6,16,18874348,1048575,1979,100,100,12,0,0,0,0,0,4409091,1000000000,23803272640000,55678377,830255761,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨7,16,18874348,1048575,1979,100,100,12,0,0,0,0,0,4171740,1000000000,24385868400000,22963542,424686253,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨8,16,18874348,1048575,1979,100,10,2,0,0,0,0,0,1,1200,270400,1,1024,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨9,16,18874348,1048575,1979,100,8,3,2,2,2,2,2,773333,1000000000,197487149824,25221406537,301704722975293440,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBa0:uAqi.all uls=true:=by decide +kernel
def uAqj:List T2Cert:=[
 ⟨10,16,18874348,1048575,1979,100,100,12,0,0,0,0,0,3690385,1000000000,25695153400000,7459059,349540094,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨11,16,18874348,1048575,1979,100,100,12,0,0,0,0,0,3553704,1000000000,26066925600000,8277017,687155891,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨12,16,18874348,1048575,1979,100,10,3,0,0,0,0,10472267,2200000,1000000000,278800000000,1,4096,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨13,16,18874348,1048575,1979,100,21,4,0,0,0,0,1073326221,354924579,100000000000,115082608672710,15155205721,52454177346945024,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨14,16,18874348,1048575,1979,100,21,4,0,0,0,0,718401642,354924579,100000000000,115082608672710,15155205721,52454177346945024,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨15,16,18874348,1048575,1979,100,8,6,545572965,41967152,0,0,0,1446760,1000000000,315555548160,16056297,395690302,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBa1:uAqj.all uls=true:=by decide +kernel
def uAqk:List T2Cert:=[
 ⟨16,16,18874348,1048575,1979,100,8,6,529881852,40760143,0,0,0,1446760,1000000000,315555548160,12445252,310604927,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨17,16,18874348,1048575,1979,100,10,6,120673990,9282615,0,0,0,5248582,1000000000,424122120800,39264291,820397113,⟨false,0,0,0,0,0,0,0,0,0⟩⟩,
 ⟨18,16,19922923,1048575,1979,100,14,4,31140941979,2395457075,0,0,0,302343159,100000000000,60255555575560,39947846,6365301117,⟨false,0,0,0,0,0,0,0,0,0⟩⟩
]
theorem uBa2:uAqk.all uls=true:=by decide +kernel
def uAaP:List T2Cert:=uAqi ++ uAqj ++ uAqk
theorem uBa3:uAaP.all uls=true:=by
 simp only[uAaP,List.all_append,uBa0,uBa1,uBa2,Bool.true_and]
def uAD2:List T2Cert:=uAaK ++ uAaL ++ uAaM ++ uAaN ++ uAaO ++ uAaP
theorem uBa4:uAD2.all uls=true:=by
 simp only[uAD2,List.all_append,uBaf,uBak,uBap,uBau,uBaz,uBa3,Bool.true_and]
open ubl
open utP (checkCover uAuc)
def splitLeading {α:Type*} (p:α → Bool):List α → List α × List α
 | [] => ([],[])
 | x :: xs =>
   if p x then
    let pr:=splitLeading p xs
    (x :: pr.1,pr.2)
   else ([],x :: xs)
lemma uAmR {α:Type*} (p:α → Bool) (L:List α) :
  (∀ x∈(splitLeading p L).1,x∈L∧p x=true) ∧
  (∀ x∈(splitLeading p L).2,x∈L):=by
 induction L with
 | nil => simp[splitLeading]
 | cons a t ih =>
   unfold splitLeading
   by_cases hp:p a=true
   ·simp only[hp, ↓reduceIte]
    refine ⟨?_,fun x hx => List.mem_cons_of_mem a (ih.2 x hx)⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    ·exact ⟨List.mem_cons_self,hp⟩
    ·exact ⟨List.mem_cons_of_mem a (ih.1 x hx').1,(ih.1 x hx').2⟩
   ·simp only[hp, ↓reduceIte]
    exact ⟨fun _ h => (List.not_mem_nil h).elim,fun _ hx => hx⟩
abbrev cMax:ℚ:=1979/100
def u6T {α:Type*} (lo hi:α → ℕ × ℕ)
  (startN startD endN endD:ℕ) (rows:List α):Bool :=
 if endN*startD<startN*endD then true
 else checkCover lo hi startN startD endN endD rows
theorem uAEu {α:Type*} (lo hi:α → ℕ × ℕ)
  (startN startD endN endD:ℕ) (hstartD:0<startD) (hendD:0<endD)
  (L:List α) (hchk:u6T lo hi startN startD endN endD L=true)
  (x:ℚ) (hlo:(startN:ℚ)/(startD:ℚ)≤x) (hhi:x≤(endN:ℚ)/(endD:ℚ)) :
  ∃ c∈L,((lo c).1:ℚ)/((lo c).2:ℚ)≤x∧x≤((hi c).1:ℚ)/((hi c).2:ℚ):=by
 have cross:=(div_le_div_iff₀ (by exact_mod_cast hstartD:(0:ℚ)< startD)
  (by exact_mod_cast hendD:(0:ℚ)< endD)).mp (hlo.trans hhi)
 have hn:¬ endN*startD<startN*endD:=not_lt_of_ge (by exact_mod_cast cross)
 exact uAuc lo hi startN startD endN endD hstartD hendD L
  (by simpa only [u6T,if_neg hn] using hchk) x hlo hhi
noncomputable abbrev uBcx:=ukI.u1l
theorem uBaY :
  u95.all T1Cert.hasCap2=true:=by decide +kernel
def uAXc:List (ℕ × ℕ) :=
 ((List.range 13).map (2 * ·)).flatMap fun d1 =>
  ((d1+1) :: ((List.range 13).map (2 * ·)).filter (d1+1 < ·)).map fun d0Eff => (d1,d0Eff)
def uzY (d1 d0Eff:ℕ):ℕ × ℕ :=
 if d1 == 4 && d0Eff == 5 then (28,5)
 else if d0Eff == d1+1 then (d0Eff*wY-1,wY)
 else (d0Eff,1)
/-- Test one consecutive group of rows per key. Each group has to pass
the coverage test, including when the key has no rows. -/
def uAHs {α : Type*} (matchesKey : ℕ × ℕ → α → Bool)
    (test : ℕ × ℕ → List α → Bool) : List (ℕ × ℕ) → List α → Bool
  | [], _ => true
  | key :: keys, rows =>
    let part := splitLeading (matchesKey key) rows
    test key part.1 && uAHs matchesKey test keys part.2

theorem uBFO {α : Type*} {matchesKey : ℕ × ℕ → α → Bool}
    {test : ℕ × ℕ → List α → Bool} {keys : List (ℕ × ℕ)} {rows : List α}
    (ok : uAHs matchesKey test keys rows = true) :
    ∀ k ∈ keys, ∃ run : List α,
      (∀ c ∈ run, c ∈ rows ∧ matchesKey k c = true) ∧ test k run = true := by
  induction keys generalizing rows with
  | nil => simp
  | cons key keys ih =>
    intro k hk
    have hs := uAmR (matchesKey key) rows
    rw [uAHs, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp hk with rfl | h
    · exact ⟨_, hs.1, ok.1⟩
    · obtain ⟨run, good, checked⟩ := ih ok.2 k h
      exact ⟨run, fun c hc => ⟨hs.2 c (good c hc).1, (good c hc).2⟩, checked⟩

def uAjR (k : ℕ × ℕ) (c : T1Cert) : Bool :=
 c.d1 == k.1 && c.d0Eff == k.2
def uAjT (k : ℕ × ℕ) (run : List T1Cert) : Bool :=
 u6T (fun c => (c.cLoNum,c.cLoDen)) (fun c => (c.cHiNum,c.cHiDen))
  (uzY k.1 k.2).1 (uzY k.1 k.2).2 1979 100 run
def uBcv : Bool :=
 uAHs uAjR uAjT uAXc u95
theorem uDhV:uBcv=true:=by decide +kernel
theorem uCBp (d1 d0Eff:ℕ) (hd1_le:d1≤24) (hd1_even:d1 % 2=0)
  (hd0:d0Eff=d1+1∨(d1+1<d0Eff∧d0Eff≤24∧d0Eff % 2=0))
  (cVal:ℚ)
  (hlo:((uzY d1 d0Eff).1:ℚ)/((uzY d1 d0Eff).2:ℚ) ≤ cVal)
  (hhi:cVal ≤ cMax) :
  ∃ c∈u95,c.d1=d1∧c.d0Eff=d0Eff∧uBcx c=true ∧
   (c.cLoNum:ℚ)/(c.cLoDen:ℚ) ≤ cVal∧cVal≤(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
 have hmem_key:(d1,d0Eff)∈uAXc:=by
  unfold uAXc
  rw[List.mem_flatMap]
  refine ⟨d1,List.mem_map.mpr ⟨d1/2,List.mem_range.mpr (by omega),by omega⟩, ?_⟩
  rw[List.mem_map]
  rcases hd0 with rfl | ⟨hgt,hle,hev⟩
  ·exact ⟨d1+1,by simp,rfl⟩
  ·refine ⟨d0Eff,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_,by simp; omega⟩),rfl⟩
   exact List.mem_map.mpr ⟨d0Eff/2,List.mem_range.mpr (by omega),by omega⟩
 obtain ⟨run,hrun,hcov⟩:=uBFO (matchesKey := uAjR) (test := uAjT)
  (keys := uAXc) (rows := u95) uDhV (d1,d0Eff) hmem_key
 unfold uAjT at hcov
 have hsD:0<(uzY d1 d0Eff).2:=by
  unfold uzY; split_ifs<;>norm_num[wY]
 obtain ⟨c,hc_filt,hclo,hchi⟩:=uAEu
  (fun c:T1Cert => (c.cLoNum,c.cLoDen)) (fun c:T1Cert => (c.cHiNum,c.cHiDen))
  (uzY d1 d0Eff).1 (uzY d1 d0Eff).2 1979 100 hsD (by norm_num) _ hcov cVal hlo hhi
 have ⟨hc_mem,hc_eq⟩:=hrun c hc_filt
 simp only[uAjR,Bool.and_eq_true,beq_iff_eq] at hc_eq
 exact ⟨c,hc_mem,hc_eq.1,hc_eq.2,List.all_eq_true.mp uBaZ c hc_mem,hclo,hchi⟩
def uAXd:List (ℕ × ℕ) :=
 ((List.range 12).map (2 * ·)).flatMap fun d2 =>
  ((List.range 25).filter fun d1 => d1≤d2+1 || d1 % 2 == 0).map fun d1 => (d1,d2)
def uAjS (k : ℕ × ℕ) (c : T2Cert) : Bool :=
 c.d1 == k.1 && c.d2 == k.2
def uAjU (k : ℕ × ℕ) (run : List T2Cert) : Bool :=
 u6T (fun c => (c.cLoNum,c.cLoDen)) (fun c => (c.cHiNum,c.cHiDen))
  (max (k.2+2) (k.1+1)*wY-2) wY 1979 100 run
def uBcy : Bool :=
 uAHs uAjS uAjU uAXd uAD2
theorem uDhW:uBcy=true:=by decide +kernel
theorem uCBq (d1 d2:ℕ) (hd2_le:d2≤22) (hd2_even:d2 % 2=0)
  (hd1_le:d1≤24) (hd1_par:d1≤d2+1∨d1 % 2=0)
  (cVal:ℚ) (hlo:((max (d2+2) (d1+1)*wY-2:ℕ):ℚ)/(wY:ℚ) ≤ cVal) (hhi:cVal ≤ cMax) :
  ∃ c∈uAD2,c.d1=d1∧c.d2=d2∧uls c=true ∧
   (c.cLoNum:ℚ)/(c.cLoDen:ℚ) ≤ cVal∧cVal≤(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
 have hmem_key:(d1,d2)∈uAXd:=by
  unfold uAXd
  rw[List.mem_flatMap]
  refine ⟨d2,List.mem_map.mpr ⟨d2/2,List.mem_range.mpr (by omega),by omega⟩, ?_⟩
  rw[List.mem_map]
  refine ⟨d1,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩,rfl⟩
  simp only[Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]; exact hd1_par
 obtain ⟨run,hrun,hcov⟩:=uBFO (matchesKey := uAjS) (test := uAjU)
  (keys := uAXd) (rows := uAD2) uDhW (d1,d2) hmem_key
 unfold uAjU at hcov
 obtain ⟨c,hc_filt,hclo,hchi⟩:=uAEu
  (fun c:T2Cert => (c.cLoNum,c.cLoDen)) (fun c:T2Cert => (c.cHiNum,c.cHiDen))
  (max (d2+2) (d1+1)*wY-2) wY 1979 100 (by norm_num[wY]) (by norm_num) _ hcov cVal hlo hhi
 have ⟨hc_mem,hc_eq⟩:=hrun c hc_filt
 simp only[uAjS,Bool.and_eq_true,beq_iff_eq] at hc_eq
 exact ⟨c,hc_mem,hc_eq.1,hc_eq.2,List.all_eq_true.mp uBa4 c hc_mem,hclo,hchi⟩
open Polynomial ubi ubw umb
open ucn ukp udo
open utP (wdegBiDom)
open u3V hiding wdegBiDom
open ucq u1P ukA
open uAnm
open ukM (A)
open ubx (ufs linePow udz)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
open udD (uxs u3t uvk
 uqg uxR u5x uu2)
private lemma uCA3 {F:Type*} [Field F]
  (f g:BiPoly F) (df dg:ℕ) (hf:f.natDegree≤df) (hg:g.natDegree≤dg)
  (P:Polynomial F) (hPf:f.eval P=0) (hPg:g.eval P=0) (hpos:0<df+dg) :
  Polynomial.resultant f g df dg=0:=by
 let ψ:Polynomial F →+* RatFunc F:=algebraMap (Polynomial F) (RatFunc F)
 have hψ:Function.Injective ψ:=IsFractionRing.injective (Polynomial F) (RatFunc F)
 apply hψ; rw[map_zero,← Polynomial.resultant_map_map]
 have hroot_f:(f.map ψ).IsRoot (ψ P):=by
  rw[Polynomial.IsRoot.def,Polynomial.eval_map_apply,hPf,map_zero]
 have hroot_g:(g.map ψ).IsRoot (ψ P):=by
  rw[Polynomial.IsRoot.def,Polynomial.eval_map_apply,hPg,map_zero]
 have hdf:(f.map ψ).natDegree≤df:=Polynomial.natDegree_map_le.trans hf
 have hdg:(g.map ψ).natDegree≤dg:=Polynomial.natDegree_map_le.trans hg
 by_cases hfn:f.map ψ=0
 ·rw[hfn,Polynomial.resultant_zero_left]
  by_cases hdg0:dg=0
  ·subst hdg0
   have hgn:g.map ψ=0:=by
    have hgd0:(g.map ψ).natDegree=0:=Nat.eq_zero_of_le_zero hdg
    have hC:=Polynomial.eq_C_of_natDegree_eq_zero hgd0
    rw[hC,Polynomial.IsRoot.def,Polynomial.eval_C] at hroot_g
    rw[hC,hroot_g,map_zero]
   rw[hgn,Polynomial.coeff_zero,zero_pow (by omega:df≠0),mul_zero]
  ·rw[zero_pow hdg0,zero_mul]
 ·by_cases hgn:g.map ψ=0
  ·rw[hgn,Polynomial.resultant_zero_right]
   by_cases hdf0:df=0
   ·subst hdf0
    have hfn':f.map ψ=0:=by
     have hfd0:(f.map ψ).natDegree=0:=Nat.eq_zero_of_le_zero hdf
     have hC:=Polynomial.eq_C_of_natDegree_eq_zero hfd0
     rw[hC,Polynomial.IsRoot.def,Polynomial.eval_C] at hroot_f
     rw[hC,hroot_f,map_zero]
    exact absurd hfn' hfn
   ·rw[zero_pow hdf0,zero_mul]
  ·rcases Polynomial.dvd_iff_isRoot.mpr hroot_f with ⟨f',hf'⟩
   have hf'_ne:f'≠0:=fun h0 => hfn (by rw[hf',h0,mul_zero])
   have hdf_eq:(f.map ψ).natDegree=1+f'.natDegree:=by
    rw[hf',Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hf'_ne,Polynomial.natDegree_X_sub_C]
   have hres_nat:Polynomial.resultant (f.map ψ) (g.map ψ) (f.map ψ).natDegree (g.map ψ).natDegree=0:=by
    rw[hdf_eq,hf']
    have h1:=Polynomial.resultant_mul_left (Polynomial.X-Polynomial.C (ψ P)) f' (g.map ψ)
     (g.map ψ).natDegree le_rfl
    rw[Polynomial.natDegree_X_sub_C] at h1
    rw[h1]
    have hlin:=Polynomial.resultant_X_sub_C_left (g.map ψ) (g.map ψ).natDegree (ψ P) le_rfl
    rw[hlin,Polynomial.IsRoot.def.mp hroot_g,zero_mul]
   rw[show df=(f.map ψ).natDegree+(df-(f.map ψ).natDegree) by omega,
    Polynomial.resultant_add_left_deg _ _ _ _ _ le_rfl,
    show dg=(g.map ψ).natDegree+(dg-(g.map ψ).natDegree) by omega,
    Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl,hres_nat]
   ring
private lemma uDHW (d0 d1 k:ℕ) (hd0:d0 ≤ max d0 (d1+1)) :
  upu d1 (max d0 (d1+1)) k ≤ utu d0 d1 k:=by
 unfold upu
 by_cases hle:d0≤d1+1
 ·have hmax:max d0 (d1+1)=d1+1:=Nat.max_eq_right hle
  rw[hmax]; simp only[beq_self_eq_true, ↓reduceIte]
  unfold uAlF
  exact uAvM (fun d => utu d d1 k) (List.range (d1+2))
   (utu 0 d1 k) d0 (List.mem_range.mpr (by omega))
 ·have hmax:max d0 (d1+1)=d0:=Nat.max_eq_left (by omega)
  rw[hmax]
  have hne:(d0 == d1+1)=false:=beq_false_of_ne (by omega)
  simp only[hne,Bool.false_eq_true, ↓reduceIte]
  exact le_rfl
theorem uBOv {W_F:ℕ} (f_coord:KerDIdx wY W_F 1 → Fld)
  (y:Idx → Fld) (k:Idx → ℕ)
  (hvan:∀ i:Idx,twOrdGE (∑ e:KerDIdx wY W_F 1,locC (f_coord e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i))
  (P:Polynomial Fld) (hPdeg:P.natDegree≤wY)
  (Az:Finset Idx) (hAz:A≤Az.card)
  (hagree:∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=y i)
  (hFvan:evalContact (∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1) P=0)
  (hf1_ne:(∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1≠0)
  (hWF_hi:(W_F:ℚ)/(wY:ℚ) ≤ cMax)
  (hRes_ne:2≤((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1).natDegree →
   Polynomial.resultant
    ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 0)
    ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1)
    ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 0).natDegree
    ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1).natDegree≠0)
  (hnotT4:¬ (((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 1).natDegree=4 ∧
   ((∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).coeff 0).natDegree≤5 ∧
   (W_F:ℚ)/(wY:ℚ)<28/5)) :
  ∃ c:T1Cert,0<c.m∧1 ≤ c.s∧0<c.cHiDen∧0<c.δNum∧0<c.δDen ∧
   (W_F:ℚ)/(wY:ℚ)≤(c.cHiNum:ℚ)/(c.cHiDen:ℚ) ∧
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    ukI.vquotLbQ 1 c.m c.s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,rankDiffQ 1 c.m c.s (k i))/(N:ℚ) ∧
   checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true ∧
   checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2=true:=by
 set Fpoly:ContactPoly Fld := ∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1
 set f0:BiPoly Fld:=Fpoly.coeff 0
 set f1:BiPoly Fld:=Fpoly.coeff 1
 set d0:ℕ:=f0.natDegree
 set d1:ℕ:=f1.natDegree
 set d0Eff:ℕ:=max d0 (d1+1)
 have hwYpos:0<wY:=by norm_num[wY]
 have hwYQ:(0:ℚ)<(wY:ℚ):=by exact_mod_cast hwYpos
 have hFmem:contactDeriv Fpoly=0∧Fpoly.natDegree≤1∧wdeg wY Fpoly≤W_F :=
  (upr (by norm_num[wY]) Fpoly).mpr ⟨f_coord,rfl,fun c' hc' => by
   funext ⟨⟨k',r',b',a'⟩,he⟩
   have hr:=((uew wY W_F 1 hwYpos k' r' b' a').mp he).1
   rcases (show r'=0∨r'=1 by omega) with rfl | rfl
   ·have h:=congrArg (fun Q:ContactPoly Fld => ((Q.coeff k').coeff (2*b')).coeff (2*a')) hc'
    dsimp only[Fpoly] at h; rw[uha hwYpos,uha hwYpos] at h
    simpa [he] using h.symm
   ·have h:=congrArg (fun Q:ContactPoly Fld => ((Q.coeff k').coeff (2*b'+1)).coeff (2*a')) hc'
    dsimp only[Fpoly] at h; rw[uha hwYpos,uha hwYpos] at h
    have h1:(2*b'+1) % 2=1:=by omega
    have h2:(2*a') % 2=0:=by omega
    have h3:(2*b'+1)/2=b':=by omega
    have h4:(2*a')/2=a':=by omega
    simpa [h1,h2,h3,h4,he] using h.symm⟩
 have ⟨_,hd1_ev,_,hd0_par⟩:=uCRl hFmem.1 hFmem.2.1
 have hWf1:wdegBi wY f1+(wY-1)≤W_F:=by
  simpa only [one_mul] using u3Q hFmem.2.2 1 hf1_ne
 have hWf0:wdegBi wY f0≤W_F:=by simpa using uACg hFmem.2.2 0
 have hd1_wY:d1*wY≤wdegBi wY f1:=by
  have hlc:=Polynomial.leadingCoeff_ne_zero.mpr hf1_ne
  have hle:=(uoe wY (wdegBi wY f1) f1).mp le_rfl d1 _ (Polynomial.leadingCoeff_ne_zero.mpr hlc)
  omega
 have hWF_le_nat:2*W_F≤51*wY:=by
  have:2*(W_F:ℚ)≤51*(wY:ℚ):=by
   have hlegacy:(W_F:ℚ)/(wY:ℚ)≤51/2:=hWF_hi.trans (by norm_num[cMax])
   have:=(div_le_div_iff₀ hwYQ (by norm_num:(0:ℚ)<2)).mp hlegacy; linarith
  exact_mod_cast this
 have hWf1':wdegBi wY f1+1048574≤W_F:=hWf1
 have hd1_wY':d1*1048575≤wdegBi wY f1:=hd1_wY
 have hWF_le':2*W_F≤51*1048575:=hWF_le_nat
 have hd1_le24:d1≤24:=by omega
 have hd0_eff_spec:d0Eff=d1+1∨(d1+1<d0Eff∧d0Eff≤24∧d0Eff % 2=0):=by
  by_cases hle:d0≤d1+1
  ·exact Or.inl (Nat.max_eq_right hle)
  ·right
   have heq:d0Eff=d0:=Nat.max_eq_left (by omega)
   have hev:d0 % 2=0:=hd0_par.resolve_left hle
   have hf0_ne:f0≠0:=by intro h0; simp[d0,h0] at hle
   have hd0_wY:d0*1048575≤W_F:=by
    have hlc:=Polynomial.leadingCoeff_ne_zero.mpr hf0_ne
    have hle':=(uoe wY W_F f0).mp hWf0 d0 _ (Polynomial.leadingCoeff_ne_zero.mpr hlc)
    exact (Nat.le_add_left (d0*wY) _).trans hle'
   refine ⟨by omega,by omega,by omega⟩
 have hlo_t1:((uzY d1 d0Eff).1:ℚ)/((uzY d1 d0Eff).2:ℚ)≤(W_F:ℚ)/(wY:ℚ):=by
  unfold uzY
  by_cases h45:d1=4∧d0Eff=5
  ·have hb:(d1 == 4 && d0Eff == 5)=true:=by simp[h45.1,h45.2]
   rw[if_pos hb]
   by_contra hlt; push Not at hlt
   exact hnotT4 ⟨h45.1,by omega,hlt⟩
  ·have hb:(d1 == 4 && d0Eff == 5)=false:=by
    rw[Bool.and_eq_false_iff,beq_eq_false_iff_ne,beq_eq_false_iff_ne]
    by_cases h1:d1=4
    ·exact Or.inr fun h2 => h45 ⟨h1,h2⟩
    ·exact Or.inl h1
   rw[if_neg (by simp[hb])]
   by_cases heq:d0Eff=d1+1
   ·simp only[heq,beq_self_eq_true, ↓reduceIte]
    apply div_le_div_of_nonneg_right _ hwYQ.le
    have h1:(d1+1)*wY-1≤W_F:=by change (d1+1)*1048575-1≤W_F; omega
    exact_mod_cast h1
   ·have hne:(d0Eff == d1+1)=false:=beq_false_of_ne heq
    simp only[hne,Bool.false_eq_true, ↓reduceIte,Nat.cast_one,div_one]
    have hd0_gt:d1+1<d0:=by omega
    have hf0_ne:f0≠0:=by intro h0; simp[d0,h0] at hd0_gt
    have hd0_wY:d0*wY≤W_F:=by
     have hlc:=Polynomial.leadingCoeff_ne_zero.mpr hf0_ne
     have hle':=(uoe wY W_F f0).mp hWf0 d0 _ (Polynomial.leadingCoeff_ne_zero.mpr hlc)
     omega
    rw[le_div_iff₀ hwYQ]
    have:d0Eff=d0:=Nat.max_eq_left (by omega)
    rw[this]; exact_mod_cast hd0_wY
 obtain ⟨c,hc_mem,hcd1,hcd0,hc_entry,hc_lo,hc_hi⟩ :=
  uCBp d1 d0Eff hd1_le24 hd1_ev hd0_eff_spec ((W_F:ℚ)/(wY:ℚ)) hlo_t1 hWF_hi
 have hchk:ukI.u1l c=true:=hc_entry
 have hf1_P_ne:f1.eval P≠0:=by
  intro h0
  by_cases hd1_0:d1=0
  ·have hC:=Polynomial.eq_C_of_natDegree_eq_zero hd1_0
   rw[hC,Polynomial.eval_C] at h0
   exact hf1_ne (by rw[hC,h0,map_zero])
  ·have hd1_2:2≤d1:=by change d1 % 2=0 at hd1_ev; omega
   have hf0_P:f0.eval P=0:=by
    have hFexp:Fpoly=Polynomial.C f0+Polynomial.C f1*Polynomial.X:=by
     rw[Polynomial.ext_iff]; intro r; cases r with
     | zero => simp[f0]
     | succ r' => cases r' with
      | zero => simp[f1]
      | succ r'' =>
        rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega:Fpoly.natDegree < r''.succ.succ)]
        simp[Polynomial.coeff_C,Polynomial.coeff_mul_X]
    have hev:=hFvan
    change evalContact Fpoly P=0 at hev
    rw[hFexp] at hev; unfold evalContact at hev
    simpa [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,h0] using hev
   exact hRes_ne hd1_2 (uCA3 f0 f1 d0 d1 le_rfl le_rfl P hf0_P h0 (by omega))
 have hbm1:∀ i:Idx,biMultGE (BinaryIRSProfile.domain i) (y i) f1 (2*k i-1) :=
  fun i => (uAF0 hwYpos (BinaryIRSProfile.domain i) (y i) f_coord (hvan i)).2
 have hf1_sum:(∑ i∈Az,((2*k i-1:ℕ):ℚ))≤((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1:=by
  have hnat : ∑ i∈Az,(2*k i-1)≤W_F-(wY-1) :=
   u8v BinaryIRSProfile.domain Az wY (W_F-(wY-1)) f1 P (fun i => 2*k i-1)
    hPdeg (by omega) hf1_P_ne (fun i hi => by rw[hagree i hi]; exact hbm1 i)
  have hQ:((∑ i∈Az,(2*k i-1):ℕ):ℚ)≤((W_F-(wY-1):ℕ):ℚ):=by exact_mod_cast hnat
  rw[Nat.cast_sum] at hQ
  have h1:wY-1≤W_F:=by omega
  have h2:1≤wY:=by norm_num[wY]
  rw[Nat.cast_sub h1,Nat.cast_sub h2,Nat.cast_one] at hQ
  have heq:((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1=(W_F:ℚ)-((wY:ℚ)-1):=by
   field_simp[hwYQ.ne']; ring
  linarith
 have hlc1_sum:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ)) ≤
   ((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1:=by
  rw[hcd1]
  have hdvd:∀ i∈(Finset.univ:Finset Idx),
    (X-C (BinaryIRSProfile.domain i)) ^ (2*k i-1-d1)∣f1.leadingCoeff:=fun i _ =>
   u8C (BinaryIRSProfile.domain i) (y i) f1 d1 (2*k i-1) rfl (hbm1 i)
  have hdeg_lc:f1.leadingCoeff.natDegree≤W_F-(wY-1)-d1*wY:=by
   have hnz:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf1_ne)
   have hle:=(uoe wY (W_F-(wY-1)) f1).mp (by omega) d1 _ hnz
   omega
  have hnat:=(uxL BinaryIRSProfile.domain Finset.univ f1.leadingCoeff
   (Polynomial.leadingCoeff_ne_zero.mpr hf1_ne) _ hdvd).trans hdeg_lc
  have hQ:((∑ i:Idx,(2*k i-1-d1):ℕ):ℚ)≤((W_F-(wY-1)-d1*wY:ℕ):ℚ):=by
   exact_mod_cast hnat
  rw[Nat.cast_sum] at hQ
  have h1:wY-1+d1*wY≤W_F:=by omega
  have h2:1≤wY:=by norm_num[wY]
  rw[Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub h2,Nat.cast_mul,Nat.cast_one] at hQ
  have heq:((W_F:ℚ)/(wY:ℚ)-1-(d1:ℚ))*(wY:ℚ)+1 =
    (W_F:ℚ)-((wY:ℚ)-1)-(d1:ℚ)*(wY:ℚ):=by
   field_simp[hwYQ.ne']; ring
  linarith
 have hres_sum:2 ≤ c.d1 →
   (∑ i:Idx,(upu c.d1 c.d0Eff (k i):ℚ)) ≤
    ((c.d1:ℚ)*((W_F:ℚ)/(wY:ℚ)) +
     ((max c.d0Eff (c.d1+1):ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ)))*(wY:ℚ) +
     ((max c.d0Eff (c.d1+1):ℕ):ℚ):=by
  rw[hcd1,hcd0]; intro hd1_2
  have hdp_eq:max d0Eff (d1+1)=d0Eff:=Nat.max_eq_left (by omega)
  rw[hdp_eq]
  set R:Polynomial Fld:=f1.leadingCoeff ^ (d0Eff-d0)*Polynomial.resultant f0 f1 d0 d1
  have hRne:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf1_ne)) (hRes_ne hd1_2)
  have hdvd:∀ i∈(Finset.univ:Finset Idx),
    (X-C (BinaryIRSProfile.domain i)) ^ upu d1 d0Eff (k i)∣R:=fun i _ =>
   (pow_dvd_pow _ (uDHW d0 d1 (k i) (le_max_left _ _))).trans
    (uCRm hwYpos (BinaryIRSProfile.domain i) (y i) f_coord (hvan i) hd1_2)
  have hdeg_lc:f1.leadingCoeff.natDegree≤W_F-(wY-1)-d1*wY:=by
   have hnz:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf1_ne)
   have hle:=(uoe wY (W_F-(wY-1)) f1).mp (by omega) d1 _ hnz; omega
  have hdeg_res:(Polynomial.resultant f0 f1 d0 d1).natDegree ≤
    d1*W_F+d0*(W_F-(wY-1))-d0*d1*wY :=
   urX wY W_F (W_F-(wY-1)) d0 d1 f0 f1 hWf0 (by omega) le_rfl le_rfl
  have hdeg_R:R.natDegree≤d1*W_F+d0Eff*(W_F-(wY-1)-d1*wY):=by
   have h1:R.natDegree≤(d0Eff-d0)*f1.leadingCoeff.natDegree+(Polynomial.resultant f0 f1 d0 d1).natDegree :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
   have h2:(d0Eff-d0)*f1.leadingCoeff.natDegree≤(d0Eff-d0)*(W_F-(wY-1)-d1*wY) :=
    Nat.mul_le_mul_left _ hdeg_lc
   have hd0_le_eff:d0≤d0Eff:=le_max_left _ _
   have hmul_le:d0*d1*wY≤d0*(W_F-(wY-1)):=by
    rw[mul_assoc]; exact Nat.mul_le_mul_left d0 (by omega)
   have hsub_eq:d0*(W_F-(wY-1))-d0*d1*wY=d0*(W_F-(wY-1)-d1*wY):=by
    rw[mul_assoc d0 d1 wY,← Nat.mul_sub]
   have hsum_eq:(d0Eff-d0)*(W_F-(wY-1)-d1*wY)+d0*(W_F-(wY-1)-d1*wY) =
     d0Eff*(W_F-(wY-1)-d1*wY):=by
    rw[← add_mul,Nat.sub_add_cancel hd0_le_eff]
   omega
  have hnat:=(uxL BinaryIRSProfile.domain Finset.univ R hRne _ hdvd).trans hdeg_R
  have hQ:((∑ i:Idx,upu d1 d0Eff (k i):ℕ):ℚ) ≤
    ((d1*W_F+d0Eff*(W_F-(wY-1)-d1*wY):ℕ):ℚ):=by exact_mod_cast hnat
  rw[Nat.cast_sum] at hQ
  have h1:wY-1+d1*wY≤W_F:=by omega
  have h2:1≤wY:=by norm_num[wY]
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega),
   Nat.cast_sub h2,Nat.cast_mul,Nat.cast_one] at hQ
  have heq:((d1:ℚ)*((W_F:ℚ)/(wY:ℚ))+(d0Eff:ℚ)*((W_F:ℚ)/(wY:ℚ)-1-(d1:ℚ)))*(wY:ℚ) +
    (d0Eff:ℚ)=(d1:ℚ)*(W_F:ℚ)+(d0Eff:ℚ)*((W_F:ℚ)-((wY:ℚ)-1)-(d1:ℚ)*(wY:ℚ)):=by
   field_simp[hwYQ.ne']; ring
  linarith
 have ⟨hm0,hsurp_fn⟩:=ukI.uBcw c hchk ((W_F:ℚ)/(wY:ℚ)) hc_lo hc_hi Az hAz k hf1_sum hlc1_sum hres_sum
 have hmpos:0<c.m:=Nat.pos_of_ne_zero hm0
 have ⟨hsurp,hcap1,hcap2_fn⟩:=hsurp_fn hmpos
 have hpars:1 ≤ c.s∧0<c.cHiDen∧0<c.δNum∧0<c.δDen:=by
  unfold ukI.u1l at hchk
  have hmne:(c.m != 0)=true:=bne_iff_ne.mpr hm0
  by_contra hbad
  push Not at hbad
  have hfail:(c.cLoDen == 0 || c.cHiDen == 0)=true ∨
    (c.m != 0 && (c.s<1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true:=by
   rcases lt_or_ge c.s 1 with hs | hs
   ·exact Or.inr (by simp[hmne,hs])
   ·rcases Nat.eq_zero_or_pos c.cHiDen with hd | hd
    ·exact Or.inl (by simp[hd])
    ·rcases Nat.eq_zero_or_pos c.δNum with hdn | hdn
     ·exact Or.inr (by simp[hmne,hdn])
     ·rcases Nat.eq_zero_or_pos c.δDen with hdd | hdd
      ·exact Or.inr (by simp[hmne,hdd])
      ·have:=hbad hs hd hdn; omega
  rcases hfail with hf | hf
  ·simp[hf] at hchk
  ·split_ifs at hchk<;>simp_all
 refine ⟨c,hmpos,hpars.1,hpars.2.1,hpars.2.2.1,hpars.2.2.2,hc_hi,hsurp,hcap1,?_⟩
 exact hcap2_fn (List.all_eq_true.mp uBaY c hc_mem)
theorem uDbL
  (u₀ u₁:Idx → Fld) {W_F D_ZF q₀:ℕ} (hq₀:q₀=1∨q₀=2)
  (hWF_hi:(W_F:ℚ)/(wY:ℚ) ≤ cMax)
  (hDZ:D_ZF≤468)
  (f_coord:KerDIdx wY W_F 1 → Polynomial Fld)
  (hirr:Irreducible (liftCRat (∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1)))
  (hFdeg:(∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1).natDegree=1)
  (hFwdeg:wdeg wY (∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1)=W_F)
  (hf_wYZ:wYZ q₀ (∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1)≤D_ZF)
  (S:Finset Fld) (P:Fld → Polynomial Fld) (Az:Fld → Finset Idx)
  (hP:∀ z∈S,(P z).natDegree≤wY)
  (hFvan:∀ z∈S,evalContact (ubu (∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1) z) (P z)=0)
  (hcard:∀ z∈S,A≤(Az z).card)
  (hmatch:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z ^ q₀*u₁ i)
  (hbad:∀ z∈S,ufs u₀ u₁ (Az z))
  (outside:let F := ∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1
        ¬((F.coeff 1).natDegree=4∧(F.coeff 0).natDegree≤5∧(W_F:ℚ)/wY<28/5)) :
  (S.card:ℚ)≤1200000000000000000:=by
 classical
 let Fpoly:ContactPoly (Polynomial Fld) := ∑ e:KerDIdx wY W_F 1,cC (f_coord e)*ucS e.1
 have hFne:Fpoly≠0:=fun h0 => hirr.ne_zero (by change liftCRat Fpoly=0; rw[h0,map_zero])
 have hf1_ne:Fpoly.coeff 1≠0:=by
  rw[← hFdeg,Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hFne
 have hWF_lo:1*(wY-1)≤W_F:=by
  have h1:=uxR (le_of_eq hFwdeg) 1 hf1_ne; omega
 have hZ_F:∀ k' j' i',(((Fpoly.coeff k').coeff j').coeff i').natDegree≤D_ZF :=
  unG hf_wYZ
 have hfc_deg:∀ e:KerDIdx wY W_F 1,(f_coord e).natDegree≤D_ZF:=by
  intro e
  by_cases he:f_coord e=0
  ·simp[he]
  ·have h1:=uAAP (by norm_num[wY]) f_coord hf_wYZ e he
   omega
 let Loc (i:Idx):LocalPoly (Polynomial Fld) :=
  ∑ e:KerDIdx wY W_F 1,locC (f_coord e)*udF (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) e.1
 have hLoc_ne:∀ i:Idx,Loc i≠0:=fun i =>
  u4m (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) f_coord hFne
 let k:Idx → ℕ:=fun i => exactTwOrd (Loc i)
 have hk_exact:∀ i:Idx,twOrdGE (Loc i) (k i)∧(∀ m,k i < m → ∃ p q,p+q=k i∧twCoeff (Loc i) p q≠0) :=
  fun i => ⟨u5r (hLoc_ne i),fun _ _ => uyc (hLoc_ne i)⟩
 have hvan_z:∀ (z:Fld) (i:Idx),
   twOrdGE (∑ e:KerDIdx wY W_F 1,
    locC ((f_coord e).eval z)*udF (BinaryIRSProfile.domain i) (u₀ i+z ^ q₀*u₁ i) e.1) (k i):=by
  intro z i
  have h1:=u1H (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) f_coord z (hk_exact i).1
  simpa only [udz] using h1
 let f0:=Fpoly.coeff 0
 let f1:=Fpoly.coeff 1
 have hf0_degZ:∀ j a,((f0.coeff j).coeff a).natDegree≤D_ZF:=fun j a => hZ_F 0 j a
 have hf1_degZ:∀ j a,((f1.coeff j).coeff a).natDegree≤D_ZF:=fun j a => hZ_F 1 j a
 have hd0_le20:f0.natDegree≤20:=by
  by_cases h0:f0=0
  ·simp[h0]
  ·have hw0:wdegBiDom wY f0≤W_F:=by
    simpa only [Nat.zero_mul,Nat.sub_zero] using u5x (le_of_eq hFwdeg) 0
   have h1:=uu2 wY f0 h0
   have hwY:wY=1048575:=rfl
   have hWF_20:2*W_F≤41*wY:=by
    have hwQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
    have hlegacy:(W_F:ℚ)/(wY:ℚ)≤41/2:=hWF_hi.trans (by norm_num[cMax])
    have:=(div_le_div_iff₀ hwQ (by norm_num:(0:ℚ)<2)).mp hlegacy
    exact_mod_cast (show (2:ℚ)*(W_F:ℚ)≤41*(wY:ℚ) by linarith)
   rw[hwY] at hw0 h1 hWF_20
   omega
 have hd1_le20:f1.natDegree≤20:=by
  have hw1:wdegBiDom wY f1+(wY-1)≤W_F:=by
   simpa only [one_mul] using uxR (le_of_eq hFwdeg) 1 hf1_ne
  have h1:=uu2 wY f1 hf1_ne
  have hwY:wY=1048575:=rfl
  have hWF_20:2*W_F≤41*wY:=by
   have hwQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
   have hlegacy:(W_F:ℚ)/(wY:ℚ)≤41/2:=hWF_hi.trans (by norm_num[cMax])
   have:=(div_le_div_iff₀ hwQ (by norm_num:(0:ℚ)<2)).mp hlegacy
   exact_mod_cast (show (2:ℚ)*(W_F:ℚ)≤41*(wY:ℚ) by linarith)
  rw[hwY] at hw1 h1 hWF_20
  omega
 -- Split into Table 4 vs Table 1 globally based on `(f1.natDegree, f0.natDegree, W_F/wY)`!
 have hT4:¬(f1.natDegree=4∧f0.natDegree≤5∧(W_F:ℚ)/wY<28/5):=outside
 let S_clean:Finset Fld :=
  if hd1:2≤f1.natDegree then
   S.filter fun z =>
    (uep f0 z).natDegree=f0.natDegree ∧
    (uep f1 z≠0∧(uep f1 z).natDegree=f1.natDegree) ∧
    (Polynomial.resultant f0 f1 f0.natDegree f1.natDegree).map (Polynomial.evalRingHom z)≠0
  else
   S.filter fun z =>
    (uep f0 z).natDegree=f0.natDegree ∧
    (uep f1 z≠0∧(uep f1 z).natDegree=f1.natDegree)
 have hS_split:S.card≤S_clean.card+42*D_ZF:=by
  dsimp only[S_clean]
  split_ifs with hd1
  ·have ⟨hf0_ne,_,hres_ne⟩:=u06 Fpoly hirr hFdeg (by change 1≤f1.natDegree; omega)
   let B0:=S.filter fun z => (uep f0 z).natDegree≠f0.natDegree
   let B1:=S.filter fun z => ¬ (uep f1 z≠0∧(uep f1 z).natDegree=f1.natDegree)
   let B2:=S.filter fun z => (Polynomial.resultant f0 f1 f0.natDegree f1.natDegree).map (Polynomial.evalRingHom z)=0
   have hB0:B0.card≤D_ZF:=uxs f0 hf0_ne hf0_degZ S
   have hB1:B1.card≤D_ZF:=u3t f1 hf1_ne hf1_degZ S
   have hB2:B2.card≤(f0.natDegree+f1.natDegree)*D_ZF :=
    uqg _ hres_ne (udD.uvk f0 f1 f0.natDegree f1.natDegree D_ZF hf0_degZ hf1_degZ) S
   have hsub:S ⊆ (S.filter fun z => (uep f0 z).natDegree=f0.natDegree ∧
     (uep f1 z≠0∧(uep f1 z).natDegree=f1.natDegree) ∧
     (Polynomial.resultant f0 f1 f0.natDegree f1.natDegree).map (Polynomial.evalRingHom z)≠0) ∪ (B0 ∪ (B1 ∪ B2)):=by
    intro z hz; simp only[Finset.mem_union,B0,B1,B2,Finset.mem_filter]
    by_cases h0:(uep f0 z).natDegree=f0.natDegree
    ·by_cases h1:uep f1 z≠0∧(uep f1 z).natDegree=f1.natDegree
     ·by_cases h2:(Polynomial.resultant f0 f1 f0.natDegree f1.natDegree).map (Polynomial.evalRingHom z)=0
      ·exact Or.inr (Or.inr (Or.inr ⟨hz,h2⟩))
      ·exact Or.inl ⟨hz,h0,h1,h2⟩
     ·exact Or.inr (Or.inr (Or.inl ⟨hz,h1⟩))
    ·exact Or.inr (Or.inl ⟨hz,h0⟩)
   have hle:=(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
   have:(f0.natDegree+f1.natDegree)*D_ZF≤40*D_ZF:=Nat.mul_le_mul_right D_ZF (by omega)
   omega
  ·let B0:=S.filter fun z => (uep f0 z).natDegree≠f0.natDegree
   let B1:=S.filter fun z => ¬ (uep f1 z≠0∧(uep f1 z).natDegree=f1.natDegree)
   have hB0:B0.card≤D_ZF:=by
    by_cases hf0_ne:f0=0
    ·dsimp only[B0]; rw[hf0_ne]; simp[uep]
    ·exact uxs f0 hf0_ne hf0_degZ S
   have hB1:B1.card≤D_ZF:=u3t f1 hf1_ne hf1_degZ S
   have hsub:S ⊆ (S.filter fun z => (uep f0 z).natDegree=f0.natDegree ∧
     (uep f1 z≠0∧(uep f1 z).natDegree=f1.natDegree)) ∪ (B0 ∪ B1):=by
    intro z hz; simp only[Finset.mem_union,B0,B1,Finset.mem_filter]
    by_cases h0:(uep f0 z).natDegree=f0.natDegree
    ·by_cases h1:uep f1 z≠0∧(uep f1 z).natDegree=f1.natDegree
     ·exact Or.inl ⟨hz,h0,h1⟩
     ·exact Or.inr (Or.inr ⟨hz,h1⟩)
    ·exact Or.inr (Or.inl ⟨hz,h0⟩)
   have hle:=(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
   omega
 have hS_clean_sub:S_clean ⊆ S:=by dsimp only[S_clean]; split_ifs<;>exact Finset.filter_subset _ _
 have hcl:(S_clean.card:ℚ)≤(priceLimit 1:ℚ):=by
  by_cases hemp:S_clean.Nonempty
  ·obtain ⟨z0,hz0⟩:=hemp
   have hz0S:z0∈S:=hS_clean_sub hz0
   have hFz0:ubu Fpoly z0 = ∑ e:KerDIdx wY W_F 1,cC ((f_coord e).eval z0)*ucS e.1 :=
    usp f_coord z0
   have hf0z:(∑ e:KerDIdx wY W_F 1,cC ((f_coord e).eval z0)*ucS e.1).coeff 0=uep f0 z0:=by
    rw[← hFz0]; simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f0]
   have hf1z:(∑ e:KerDIdx wY W_F 1,cC ((f_coord e).eval z0)*ucS e.1).coeff 1=uep f1 z0:=by
    rw[← hFz0]; simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f1]
   have ⟨hd0z,hf1z_ne,hd1z,hresz⟩ :
     (uep f0 z0).natDegree=f0.natDegree ∧
     uep f1 z0≠0 ∧
     (uep f1 z0).natDegree=f1.natDegree ∧
     (2≤(uep f1 z0).natDegree →
      Polynomial.resultant (uep f0 z0) (uep f1 z0)
       (uep f0 z0).natDegree (uep f1 z0).natDegree≠0):=by
    dsimp only[S_clean] at hz0
    split_ifs at hz0 with hd1
    ·obtain ⟨_,h0,⟨hne1,h1⟩,h2⟩:=Finset.mem_filter.mp hz0
     refine ⟨h0,hne1,h1,fun _ => ?_⟩
     rw[h0,h1]
     have hm:=Polynomial.resultant_map_map f0 f1 f0.natDegree f1.natDegree
      (Polynomial.mapRingHom (Polynomial.evalRingHom z0))
     rw[← Polynomial.coe_mapRingHom,← hm] at h2
     exact h2
    ·obtain ⟨_,h0,⟨hne1,h1⟩⟩:=Finset.mem_filter.mp hz0
     exact ⟨h0,hne1,h1,fun hge => by omega⟩
   obtain ⟨c,hmpos,hs,hcHiD,hδN,hδD,hcHi,hsurp,hcap1,hcap2_fn⟩ :=
    uBOv (fun e => (f_coord e).eval z0) (fun i => u₀ i+z0 ^ q₀*u₁ i) k
     (hvan_z z0) (P z0) (hP z0 hz0S) (Az z0) (hcard z0 hz0S)
     (fun i hi => (hmatch z0 hz0S i).mp hi) (by rw[← hFz0]; exact hFvan z0 hz0S)
     (by rw[hf1z]; exact hf1z_ne) hWF_hi
     (fun h2 => by rw[hf0z,hf1z]; exact hresz (by rw[← hf1z]; exact h2))
     (by rw[hf0z,hf1z,hd0z,hd1z]; exact hT4)
   have hprice:checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen q₀=true:=by
    rcases hq₀ with rfl | rfl
    ·exact hcap1
    ·exact hcap2_fn
   exact ukI.uAqG u₀ u₁ hprice hq₀ le_rfl hs hmpos
    hcHiD hδN hδD hWF_lo hcHi f_coord hirr hFdeg hFwdeg hf_wYZ k
    (fun i => ⟨(hk_exact i).1,(hk_exact i).2 c.m⟩) hsurp S_clean P Az
    (fun z hz => hP z (hS_clean_sub hz)) (fun z hz => hFvan z (hS_clean_sub hz))
    (fun z hz => hcard z (hS_clean_sub hz)) (fun z hz => hmatch z (hS_clean_sub hz))
    (fun z hz => hbad z (hS_clean_sub hz)) hDZ
  ·rw[Finset.not_nonempty_iff_eq_empty.mp hemp,Finset.card_empty,Nat.cast_zero]
   positivity
 have htot:(S.card:ℚ)≤(S_clean.card:ℚ)+42*(D_ZF:ℚ):=by exact_mod_cast hS_split
 have hz:(D_ZF:ℚ)≤468:=by exact_mod_cast hDZ
 dsimp only[priceLimit] at hcl; norm_num at hcl
 have hclQ:(S_clean.card:ℚ)≤1199999999999979000:=by exact_mod_cast hcl
 linarith only[htot,hclQ,hz]
end ProximityPrize.SubmissionBinaryLower.uxT
end
end
