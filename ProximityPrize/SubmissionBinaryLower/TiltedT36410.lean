import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.u1S
open uke ukI
set_option maxHeartbeats 1950000
set_option maxRecDepth 65536
noncomputable def ujj (c:T3Cert):Bool:=
 uje.recoveryRow c || ukI.FVT c
end ProximityPrize.SubmissionBinaryLower.u1S
end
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
private lemma zNN (K0 rB k0 rr0 d:ℕ) (hrem:2*K0-rB <= 2*k0-rr0) (hd:d+1 <= 2*K0-rB):
    (2*K0-1-rB-d) + ((2*k0-rr0)-(2*K0-rB)) <= 2*k0-1-rr0-d:=by omega
private lemma zO1 (K0 rB k0 rr0 d:ℕ) (hrem:2*K0-rB <= 2*k0-rr0) (hd:d+2 <= 2*K0-rB):
    (2*K0-2-rB-d) + ((2*k0-rr0)-(2*K0-rB)) <= 2*k0-2-rr0-d:=by omega
private lemma zQQ (K0 rB k0 rr0:ℕ) (hrem:2*K0-rB <= 2*k0-rr0) (hd:2 <= 2*K0-rB):
    (2*K0-2-rB) + ((2*k0-rr0)-(2*K0-rB)) <= 2*k0-2-rr0:=by omega
private lemma zQZ (K0 rB k0 rr0:ℕ) (hrem:2*K0-rB <= 2*k0-rr0) (hd:1 <= 2*K0-rB):
    (2*K0-1-rB) + ((2*k0-rr0)-(2*K0-rB)) = 2*k0-1-rr0:=by omega
private lemma zPj (K0 rB k0 rr0:ℕ) (hrem:2*K0-rB <= 2*k0-rr0) (hd:2 <= 2*K0-rB):
    (2*K0-2-rB) + ((2*k0-rr0)-(2*K0-rB)) = 2*k0-2-rr0:=by omega
private lemma zQo (a b d:ℕ) (h:a <= b):a-1-d <= b-1-d:=by omega
private lemma zNL (a b d:ℕ) (h:a <= b):a-2-d <= b-2-d:=by omega
private lemma qNk (K0 rB k0 rr0:ℕ) (hrem:2*K0-rB <= 2*k0-rr0) (hp0:(2*k0-rr0)-(2*K0-rB) = 0):
    2*k0-1-rr0 = 2*K0-1-rB:=by omega
private lemma qPP (K0 rB k0 rr0:ℕ) (hrem:2*K0-rB <= 2*k0-rr0) (hp0:(2*k0-rr0)-(2*K0-rB) = 0):
    2*k0-2-rr0 = 2*K0-2-rB:=by omega
private lemma qGJ (P:Prop) [Decidable P] (a b:ℚ):
    (if P then a else 0) * b = if P then a * b else 0:=by split<;>simp
private lemma qaN (un N uZ lin mDen w8 cD vx vq cgD:ℚ)
    (hN:N ≠ 0) (hm:mDen ≠ 0) (hc:cD ≠ 0) (hcg:cgD ≠ 0) (hw:w8 ≠ 0) (hu:uZ = cD * cgD):
    (un * N * uZ + lin * mDen) / (N * mDen * uZ) - vx * (vq / (N * mDen * (w8 * cD) * cD)) =
    ((un * N * uZ + lin * mDen) * (w8 * cD) - vx * vq * cgD) / (N * mDen * (w8 * cD) * uZ):=by
  subst hu;field_simp
theorem uBc1 (c:T3Cert) (hchk:FVT c=true)
  (cVal cgVal:ℚ)
  (hlo:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=cVal)
  (hhi:cVal<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ))
  (hcg_lo:(c.dg:ℚ)<=cgVal)
  (hcg_hi:cgVal<=max (c.dg:ℚ) (cVal-((max (2+(c.d2-c.dg)) (1+(c.d1-c.dg)):ℕ):ℚ)+2/(wY:ℚ)))
  (Az:Finset Idx) (hAz:A<=Az.card)
  (k rr:Idx->ℕ) (hrr_le: ∀ i,rr i<=2*k i)
  (hg:(∑ i∈Az,(rr i:ℚ))<=cgVal*(wY:ℚ))
  (hh1:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))<=(cVal-1-cgVal)*(wY:ℚ)+1)
  (hh2:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))<=(cVal-2-cgVal)*(wY:ℚ)+2)
  (hlcg:(∑ i:Idx,((ul8.charge c.d2 c.dg c.d1 (rr i):ℕ):ℚ))<=(cgVal-(c.dg:ℚ))*(wY:ℚ))
  (hlch1:(∑ i:Idx,((2*k i-1-rr i-(c.d1-c.dg):ℕ):ℚ)) <=
   (cVal-1-cgVal-((c.d1-c.dg:ℕ):ℚ))*(wY:ℚ)+1)
  (hlch2:(∑ i:Idx,((2*k i-2-rr i-(c.d2-c.dg):ℕ):ℚ)) <=
   (cVal-2-cgVal-((c.d2-c.dg:ℕ):ℚ))*(wY:ℚ)+2)
  (hrh:1<=c.d1-c.dg/\2<=c.d2-c.dg->
   (∑ i:Idx,(ug0 (c.d1-c.dg) (2*k i-1-rr i) (c.d2-c.dg) (2*k i-2-rr i):ℚ)) <=
    (((c.d2-c.dg:ℕ):ℚ)*(cVal-1-cgVal)+((c.d1-c.dg:ℕ):ℚ)*(cVal-2-cgVal) -
     ((c.d1-c.dg:ℕ):ℚ)*((c.d2-c.dg:ℕ):ℚ))*(wY:ℚ) +
     (((c.d2-c.dg:ℕ):ℚ)+2*((c.d1-c.dg:ℕ):ℚ)))
  (hrf0:c.hasDStar=true->
   let dStarEff:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
   (∑ i:Idx,(uja c.mode c.dg dStarEff (k i) (rr i):ℚ)) <=
    ((c.dg:ℚ)*(cVal-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ))
  (hh11:c.mode=2->
   (∑ i:Idx,((2*k i-2-rr i:ℕ):ℚ))<=(cVal-4-cgVal)*(wY:ℚ)+1):
  (c.m=0->False)/\
  (0<c.m->
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 2 c.m c.s cVal-(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ)/\
   wjf 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true):=by
 unfold FVT at hchk
 dsimp only at hchk
 by_cases h1:(c.cLoDen == 0 || c.cHiDen == 0 || c.dg == 0 || c.dg>c.d1 || c.dg>c.d2)=true
 ·rw[if_pos h1] at hchk;cases hchk
 rw[if_neg h1] at hchk
 by_cases h2:(!decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)))=true
 ·rw[if_pos h2] at hchk;cases hchk
 rw[if_neg h2] at hchk
 by_cases h3:(c.dg % 2 != 0)=true
 ·rw[if_pos h3] at hchk;cases hchk
 rw[if_neg h3] at hchk
 by_cases h3b:(c.hasDStar && (if c.mode == 3 then c.dStar<=1 else c.dStar == 0))=true
 ·rw[if_pos h3b] at hchk;cases hchk
 rw[if_neg h3b] at hchk
 by_cases h4:(c.mode == 3 && (!c.hasDStar || c.dStar == 0 || (c.dStar-1) % 2 != 0))=true
 ·rw[if_pos h4] at hchk;cases hchk
 rw[if_neg h4] at hchk
 by_cases h5:(c.m == 0 && c.vx != 0)=true
 ·rw[if_pos h5] at hchk;cases hchk
 rw[if_neg h5] at hchk
 by_cases h6:(c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true
 ·rw[if_pos h6] at hchk;cases hchk
 rw[if_neg h6] at hchk
 by_cases h7:decide (c.unNum<0)=true
 ·rw[if_pos h7] at hchk;cases hchk
 rw[if_neg h7] at hchk
 have hun_nn:0<=c.unNum:=by
  by_contra hlt;push Not at hlt;exact h7 (decide_eq_true hlt)
 have hun_toNat:(c.unNum.toNat:ℤ)=c.unNum:=Int.toNat_of_nonneg hun_nn
 have hcLoD:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by clear*-h;omega] at h1
 have hcHiD:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by clear*-h;omega] at h1
 have hdg_pos:0<c.dg:=by by_contra h;simp[show c.dg=0 by clear*-h;omega] at h1
 have hdg1:c.dg<=c.d1:=by by_contra h;simp[show c.dg>c.d1 by clear*-h;omega] at h1
 have hdg2:c.dg<=c.d2:=by by_contra h;simp[show c.dg>c.d2 by clear*-h;omega] at h1
 have hdg_even:2*(c.dg/2)=c.dg:=by
  have:c.dg % 2=0:=by by_contra hne;simp[hne] at h3
  clear*-this;omega
 have hds_pos:c.hasDStar=true->0<(if c.mode == 3 then c.dStar-1 else c.dStar):=by
  intro hds
  by_cases hm3:c.mode=3
  ·have hgt1: ¬ (c.dStar<=1):=by intro hle;simp[hds,hm3,hle] at h3b
   simp only[hm3,beq_self_eq_true,↓reduceIte];clear*-hgt1;omega
  ·have hm3b:(c.mode == 3)=false:=beq_false_of_ne hm3
   have hne0:c.dStar≠0:=by intro h0;simp[hds,hm3b,h0] at h3b
   simp only[hm3b,Bool.false_eq_true,↓reduceIte];clear*-hne0;omega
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
 set dh2:ℕ:=c.d2-c.dg
 set dh1:ℕ:=c.d1-c.dg
 set dStarEff:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
 set K0:ℕ:=max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2)+3
 set mDenNat:ℕ:=if c.m == 0 then 1 else c.m*c.m
 set mDen:ℤ:=(mDenNat:ℤ)
 have hmDen_eq_orig:mDen=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ):=by
  dsimp[mDen,mDenNat];split_ifs<;>simp
 have hmDen_pos:0 < mDen:=by
  rw[hmDen_eq_orig];split_ifs with hm0
  ·norm_num
  ·have:0<c.m:=Nat.pos_of_ne_zero (fun h=>by simp[h] at hm0);positivity
 have hmDenQ:(0:ℚ)<(mDen:ℚ):=by exact_mod_cast hmDen_pos
 have hNQ:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have hwYQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have hcardIdx:(Fintype.card Idx:ℚ)=(N:ℚ):=
  congrArg (fun n:ℕ=>(n:ℚ)) (show Fintype.card Idx=N from BinaryIRSProfile.card_index)
 have hds_even:c.mode=3->2*(dStarEff/2)=dStarEff:=by
  intro hm3
  have hmod:(c.dStar-1) % 2=0:=by by_contra hne;simp[hm3,hne] at h4
  have hde:dStarEff=c.dStar-1:=by dsimp[dStarEff];simp[hm3]
  clear*-hmod hde;omega
 simp only[Bool.and_eq_true] at hchk
 rcases hchk with ⟨⟨⟨⟨hslopeA,hslopeB⟩,hpt⟩,⟨⟨⟨hep0,hep1⟩,hep2⟩,hep3⟩⟩,hcap⟩
 have hrk_eq: ∀ k0:ℕ,(c.vx:ℚ)*((ujd 2 c.m c.s k0:ℚ)/(mDen:ℚ)) =
   (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0:=by as_aux_lemma =>
  intro k0
  by_cases hm0:c.m=0
  ·have hvx0:c.vx=0:=by by_contra hne;simp[hm0,hne] at h5
   simp[hvx0]
  ·have hmpos:0<c.m:=Nat.pos_of_ne_zero hm0
   have hmne:(c.m == 0)=false:=beq_false_of_ne hm0
   have hmDen_eq:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by rw[hmDen_eq_orig];simp[hmne]
   rw[hmDen_eq,uAkv 2 c.m c.s k0 hmpos]
 have hpt_le: ∀ k0≤K0,∀ rr0≤2*k0,
   (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0 +
   max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
    (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)) <=
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℚ) +
   (c.vlch1:ℚ)*((2*k0-1-rr0-dh1:ℕ):ℚ) +
   (c.vlch2:ℚ)*((2*k0-2-rr0-dh2:ℕ):ℚ) +
   (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0) +
   (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff k0 rr0:ℚ) else 0) +
   (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0):=by as_aux_lemma =>
  intro k0 hk0 rr0 hrr0
  set rkN:ℕ:=rkDiffNat 2 c.m c.s k0
  set h1:ℕ:=c.ua-(c.vg*rr0+c.vh1*(2*k0-1-rr0)+c.vh2*(2*k0-2-rr0))
  set baseSub:ℕ:=
   c.vlcg*(ul8.charge c.d2 c.dg c.d1 (rr0)) +
   c.vlch1*(2*k0-1-rr0-dh1) +
   c.vlch2*(2*k0-2-rr0-dh2) +
   (if decide (1<=dh1/\2<=dh2) && (c.vrh != 0) then
    c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0) +
   (if (c.mode == 2) && (c.vh11 != 0) then c.vh11*(2*k0-2-rr0) else 0)
  set subTot:ℕ:=
   c.vlcg*(ul8.charge c.d2 c.dg c.d1 (rr0)) +
   c.vlch1*(2*k0-1-rr0-dh1) +
   c.vlch2*(2*k0-2-rr0-dh2) +
   (if 1<=dh1/\2<=dh2 then c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0) +
   (if c.hasDStar=true then c.vrf0*uja c.mode c.dg dStarEff k0 rr0 else 0) +
   (if c.mode=2 then c.vh11*(2*k0-2-rr0) else 0)
  have hbase_eq:baseSub+(if c.hasDStar=true then c.vrf0*uja c.mode c.dg dStarEff k0 rr0 else 0)=subTot:=by
   dsimp only[baseSub,subTot]
   have hrh_eq:(if decide (1<=dh1/\2<=dh2) && (c.vrh != 0) then
      c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0) =
     (if 1<=dh1/\2<=dh2 then c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0):=by
    by_cases hp:1<=dh1/\2<=dh2
    ·by_cases hv:c.vrh=0<;>simp[hp,hv]
    ·simp[hp]
   have hh11_eq:(if (c.mode == 2) && (c.vh11 != 0) then c.vh11*(2*k0-2-rr0) else 0) =
     (if c.mode=2 then c.vh11*(2*k0-2-rr0) else 0):=by
    by_cases hp:c.mode=2
    ·by_cases hv:c.vh11=0<;>simp[hp,hv]
    ·simp[hp]
   rw[hrh_eq,hh11_eq];ac_rfl
  have hNat:c.vx*rkN+h1*mDenNat<=c.unNum.toNat+subTot*mDenNat:=by
   have hk_ok:=(uARf _ _).mp hpt k0 (by clear*-hk0;omega)
   set h1U:ℕ:=c.ua-max (min c.vg c.vh1*(2*k0-1)) (min c.vg (c.vh1+c.vh2)*(2*k0-2))
   by_cases hU:Nat.ble (c.vx*rkN+h1U*mDenNat) c.unNum.toNat=true
   ·have hleU:c.vx*rkN+h1U*mDenNat<=c.unNum.toNat:=Nat.ble_eq.mp hU
    have hh1_le:h1<=h1U:=uCNK c.ua c.vg c.vh1 c.vh2 k0 rr0 hrr0
    have hm:=Nat.mul_le_mul_right mDenNat hh1_le
    clear*-hleU hm;omega
   ·rw[if_neg hU] at hk_ok
    have hrr_ok:=(uARf _ _).mp hk_ok rr0 (by clear*-hrr0;omega)
    by_cases hB:Nat.ble (c.vx*rkN+h1*mDenNat) (c.unNum.toNat+baseSub*mDenNat)=true
    ·have hleB:c.vx*rkN+h1*mDenNat<=c.unNum.toNat+baseSub*mDenNat:=Nat.ble_eq.mp hB
     have hsub_le:baseSub<=subTot:=by clear*-hbase_eq;omega
     have hm:=Nat.mul_le_mul_right mDenNat hsub_le
     clear*-hleB hm;omega
    ·simp only[<- Bool.and_eq_true] at hrr_ok
     rw[if_neg hB] at hrr_ok
     by_cases hRf:(c.hasDStar && (c.vrf0 != 0))=true
     ·rw[if_pos hRf] at hrr_ok
      have hds:c.hasDStar=true:=by simp at hRf;exact hRf.1
      have hrf0_eq:(if Nat.ble (dStarEff+3) k0 then 2*c.dg*k0+dStarEff*rr0-dStarEff*c.dg
        else uja c.mode c.dg dStarEff k0 rr0)=uja c.mode c.dg dStarEff k0 rr0:=by
       by_cases hge:Nat.ble (dStarEff+3) k0=true
       ·rw[if_pos hge]
        exact (uAXg c.mode c.dg dStarEff k0 rr0 hdg_pos (hds_pos hds) hdg_even hds_even (Nat.ble_eq.mp hge)).symm
       ·rw[if_neg hge]
      rw[hrf0_eq] at hrr_ok
      have hleR:=Nat.ble_eq.mp hrr_ok
      have htot_eq:baseSub+c.vrf0*uja c.mode c.dg dStarEff k0 rr0=subTot:=by
       rw[<- hbase_eq,if_pos hds]
      rwa [htot_eq] at hleR
     ·rw[if_neg hRf] at hrr_ok;cases hrr_ok
  have hZ:((c.vx:ℤ)*ujd 2 c.m c.s k0 +
    (max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(rr0:ℤ) -
      (c.vh1:ℤ)*((2*k0-1-rr0:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-rr0:ℕ):ℤ)) -
     (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℤ) -
     (c.vlch1:ℤ)*((2*k0-1-rr0-dh1:ℕ):ℤ) -
     (c.vlch2:ℤ)*((2*k0-2-rr0-dh2:ℕ):ℤ) -
     (if 1<=dh1/\2<=dh2 then (c.vrh:ℤ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℤ) else 0) -
     (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg dStarEff k0 rr0:ℤ) else 0) -
     (if c.mode=2 then (c.vh11:ℤ)*((2*k0-2-rr0:ℕ):ℤ) else 0))*mDen:ℚ) <=
    (c.unNum:ℚ):=by
   have hNatZ:(c.vx:ℤ)*(rkN:ℤ)+(h1:ℤ)*mDen<=c.unNum+(subTot:ℤ)*mDen:=by
    have h':((c.vx*rkN+h1*mDenNat:ℕ):ℤ)<=((c.unNum.toNat+subTot*mDenNat:ℕ):ℤ):=by
     exact_mod_cast hNat
    push_cast at h'
    rwa [hun_toNat] at h'
   have hrkZ:(rkN:ℤ)=ujd 2 c.m c.s k0:=uDHy 2 c.m c.s k0
   have hh1Z:(h1:ℤ)=max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(rr0:ℤ) -
     (c.vh1:ℤ)*((2*k0-1-rr0:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-rr0:ℕ):ℤ)):=by
    dsimp only[h1];rw[uCZR];congr 1;push_cast;ring
   have hsubZ:(subTot:ℤ) =
     (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℤ) +
     (c.vlch1:ℤ)*((2*k0-1-rr0-dh1:ℕ):ℤ) +
     (c.vlch2:ℤ)*((2*k0-2-rr0-dh2:ℕ):ℤ) +
     (if 1<=dh1/\2<=dh2 then (c.vrh:ℤ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℤ) else 0) +
     (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg dStarEff k0 rr0:ℤ) else 0) +
     (if c.mode=2 then (c.vh11:ℤ)*((2*k0-2-rr0:ℕ):ℤ) else 0):=by
    simp only[subTot,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero]
   have hb':(c.vx:ℤ)*ujd 2 c.m c.s k0 +
     (max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(rr0:ℤ) -
       (c.vh1:ℤ)*((2*k0-1-rr0:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-rr0:ℕ):ℤ)) -
      (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℤ) -
      (c.vlch1:ℤ)*((2*k0-1-rr0-dh1:ℕ):ℤ) -
      (c.vlch2:ℤ)*((2*k0-2-rr0-dh2:ℕ):ℤ) -
      (if 1<=dh1/\2<=dh2 then (c.vrh:ℤ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℤ) else 0) -
      (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg dStarEff k0 rr0:ℤ) else 0) -
      (if c.mode=2 then (c.vh11:ℤ)*((2*k0-2-rr0:ℕ):ℤ) else 0))*mDen<=c.unNum:=by
    rw[hrkZ,hh1Z,hsubZ] at hNatZ
    linarith only[hNatZ]
   exact_mod_cast hb'
  push_cast [Int.cast_max,Int.cast_ite] at hZ
  have hQ:(c.vx:ℚ)*(ujd 2 c.m c.s k0:ℚ) +
    (max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
      (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)) -
     (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℚ) -
     (c.vlch1:ℚ)*((2*k0-1-rr0-dh1:ℕ):ℚ) -
     (c.vlch2:ℚ)*((2*k0-2-rr0-dh2:ℕ):ℚ) -
     (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0) -
     (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff k0 rr0:ℚ) else 0) -
     (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0))*(mDen:ℚ) <=
    (c.unNum:ℚ):=by
   exact hZ
  rw[<- hrk_eq k0]
  have hdiv:=div_le_div_of_nonneg_right hQ hmDenQ.le
  rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
  linarith only[hdiv]
 have hslA:(c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)) <=
   2*(c.vlch1:ℚ)+2*(c.vlch2:ℚ) +
   (if 1<=dh1/\2<=dh2 then 2*((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ) else 0) +
   (if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ) else 0) +
   (if c.mode=2 then 2*(c.vh11:ℚ) else 0):=by as_aux_lemma =>
  have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ) <=
    ((2*(c.vlch1:ℤ)+2*(c.vlch2:ℤ) +
     (if 1<=dh1/\2<=dh2 then 2*((dh1:ℤ)+(dh2:ℤ))*(c.vrh:ℤ) else 0) +
     (if c.hasDStar=true then 2*(c.dg:ℤ)*(c.vrf0:ℤ) else 0) +
     (if c.mode=2 then 2*(c.vh11:ℤ) else 0))*mDen:ℚ):=by
   exact_mod_cast (by simpa [dh1,dh2,decide_eq_true_eq,beq_iff_eq] using decide_eq_true_eq.mp hslopeA)
  push_cast [Int.cast_ite] at hZ
  have hdiv:=div_le_div_of_nonneg_right (show (c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ)) <=
    (2*(c.vlch1:ℚ)+2*(c.vlch2:ℚ) +
     (if 1<=dh1/\2<=dh2 then 2*((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ) else 0) +
     (if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ) else 0) +
     (if c.mode=2 then 2*(c.vh11:ℚ) else 0))*(mDen:ℚ) by exact hZ) hmDenQ.le
  rw[mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
  have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
    (c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)):=by
   rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,hrk_eq K0,hrk_eq (K0-1),<- mul_sub]
  rwa [h3] at hdiv
 have hslB:(c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)) <=
   2*(c.vlcg:ℚ) +
   (if c.hasDStar=true then 2*((c.dg:ℚ)+(dStarEff:ℚ))*(c.vrf0:ℚ) else 0):=by as_aux_lemma =>
  have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ) <=
    ((2*(c.vlcg:ℤ) +
     (if c.hasDStar=true then 2*((c.dg:ℤ)+(dStarEff:ℤ))*(c.vrf0:ℤ) else 0))*mDen:ℚ):=by
   exact_mod_cast (by simpa [dStarEff,decide_eq_true_eq] using decide_eq_true_eq.mp hslopeB)
  push_cast [Int.cast_ite] at hZ
  have hdiv:=div_le_div_of_nonneg_right (show (c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ)) <=
    (2*(c.vlcg:ℚ)+(if c.hasDStar=true then 2*((c.dg:ℚ)+(dStarEff:ℚ))*(c.vrf0:ℚ) else 0))*(mDen:ℚ) by
   exact hZ) hmDenQ.le
  rw[mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
  have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
    (c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)):=by
   rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,hrk_eq K0,hrk_eq (K0-1),<- mul_sub]
  rwa [h3] at hdiv
 have hpt_all: ∀ (k0 rr0:ℕ) (hrr0:rr0<=2*k0) (α:ℚ),(α=0\/α=1)->
   (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0+(c.ua:ℚ)*α <=
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vg:ℚ)*(α*(rr0:ℚ))+(c.vh1:ℚ)*(α*((2*k0-1-rr0:ℕ):ℚ))+(c.vh2:ℚ)*(α*((2*k0-2-rr0:ℕ):ℚ)) +
   (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℚ) +
   (c.vlch1:ℚ)*((2*k0-1-rr0-dh1:ℕ):ℚ) +
   (c.vlch2:ℚ)*((2*k0-2-rr0-dh2:ℕ):ℚ) +
   (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0) +
   (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff k0 rr0:ℚ) else 0) +
   (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0):=by as_aux_lemma =>
  intro k0 rr0 hrr0 α hα
  have hα_max:(c.ua:ℚ)*α-(c.vg:ℚ)*(α*(rr0:ℚ)) -
    (c.vh1:ℚ)*(α*((2*k0-1-rr0:ℕ):ℚ))-(c.vh2:ℚ)*(α*((2*k0-2-rr0:ℕ):ℚ)) <=
    max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
     (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)):=by
   rcases hα with rfl | rfl
   ·simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   ·simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0<=K0
  ·linarith only[hα_max,hpt_le k0 hk0 rr0 hrr0]
  ·have hgt:K0<=k0:=by clear*-hk0;omega
   set M:ℕ:=max (dh1+1) (dh2+2)
   have hdgM:c.dg+M<=2*K0:=by dsimp[M,K0,dh1,dh2];clear*-hdg1 hdg2;omega
   set rB:ℕ:=
    if rr0<=c.dg then rr0
    else if 2*k0-rr0<=M then 2*K0-(2*k0-rr0)
    else min rr0 (2*K0-M)
   have hrB_le:rB<=2*K0:=by dsimp[rB];clear*-hdgM hgt hrr0;split_ifs<;>omega
   have hrB_le_rr:rB<=rr0:=by dsimp[rB];clear*-hdgM hgt hrr0;split_ifs<;>omega
   have hrem_le:2*K0-rB<=2*k0-rr0:=by dsimp[rB];clear*-hdgM hgt hrr0;split_ifs<;>omega
   set q:ℕ:=rr0-rB
   set p:ℕ:=(2*k0-rr0)-(2*K0-rB)
   have hpq:p+q=2*(k0-K0):=by clear*-hrB_le hrB_le_rr hrem_le hgt hrr0;omega
   have hp_hinge:0<p->M<=2*K0-rB:=by dsimp[p,rB];clear*-hdgM hgt hrr0;split_ifs<;>omega
   have hq_hinge:0<q->c.dg<=rB:=by dsimp[q,rB];clear*-hdgM hgt hrr0;split_ifs<;>omega
   have hbase:=hpt_le K0 le_rfl rB hrB_le
   have hmax_mono:max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
      (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)) <=
     max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rB:ℚ) -
      (c.vh1:ℚ)*((2*K0-1-rB:ℕ):ℚ)-(c.vh2:ℚ)*((2*K0-2-rB:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:(rB:ℚ)<=(rr0:ℚ):=by exact_mod_cast hrB_le_rr
    have h2:((2*K0-1-rB:ℕ):ℚ)<=((2*k0-1-rr0:ℕ):ℚ):=by exact_mod_cast (by clear*-hrem_le;omega:2*K0-1-rB<=2*k0-1-rr0)
    have h3:((2*K0-2-rB:ℕ):ℚ)<=((2*k0-2-rr0:ℕ):ℚ):=by exact_mod_cast (by clear*-hrem_le;omega:2*K0-2-rB<=2*k0-2-rr0)
    have hm1:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vg:ℚ) by positivity)
    have hm2:=mul_le_mul_of_nonneg_left h2 (show (0:ℚ)<=(c.vh1:ℚ) by positivity)
    have hm3:=mul_le_mul_of_nonneg_left h3 (show (0:ℚ)<=(c.vh2:ℚ) by positivity)
    linarith only[hm1,hm2,hm3]
   have htail_rk:=uAkw 2 c.m c.s K0 k0 (by dsimp[K0];clear*-hdg1 hdg2;omega) hgt
   have hstep_split:((k0-K0:ℕ):ℚ)=(p:ℚ)/2+(q:ℚ)/2:=by
    have:(p:ℚ)+(q:ℚ)=2*((k0-K0:ℕ):ℚ):=by exact_mod_cast hpq
    linarith only[this]
   have hlcg_g:(ul8.charge c.d2 c.dg c.d1 rB:ℚ)+(q:ℚ) <=
     (ul8.charge c.d2 c.dg c.d1 rr0:ℚ):=by
    exact_mod_cast ul8.uArc c.d2 c.dg c.d1 rB rr0 q hrB_le_rr rfl hq_hinge
   have hlch1_g:((2*K0-1-rB-dh1:ℕ):ℚ)+(p:ℚ)<=((2*k0-1-rr0-dh1:ℕ):ℚ):=by
    by_cases hp0:p=0
    ·rw[hp0,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*K0) 1 rB,Nat.sub_right_comm (2*k0) 1 rr0];exact zQo _ _ dh1 hrem_le)
    ·have hM_rB:=hp_hinge (Nat.pos_of_ne_zero hp0)
     exact_mod_cast zNN K0 rB k0 rr0 dh1 hrem_le ((le_max_left _ _).trans hM_rB)
   have hlch2_g:((2*K0-2-rB-dh2:ℕ):ℚ)+(p:ℚ)<=((2*k0-2-rr0-dh2:ℕ):ℚ):=by
    by_cases hp0:p=0
    ·rw[hp0,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*K0) 2 rB,Nat.sub_right_comm (2*k0) 2 rr0];exact zNL _ _ dh2 hrem_le)
    ·have hM_rB:=hp_hinge (Nat.pos_of_ne_zero hp0)
     exact_mod_cast zO1 K0 rB k0 rr0 dh2 hrem_le ((le_max_right _ _).trans hM_rB)
   have hh11_g:((2*K0-2-rB:ℕ):ℚ)+(p:ℚ)<=((2*k0-2-rr0:ℕ):ℚ):=by
    by_cases hp0:p=0
    ·rw[hp0,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*K0) 2 rB,Nat.sub_right_comm (2*k0) 2 rr0];exact Nat.sub_le_sub_right hrem_le 2)
    ·have hM_rB:=hp_hinge (Nat.pos_of_ne_zero hp0)
     exact_mod_cast zQQ K0 rB k0 rr0 hrem_le ((Nat.le_add_left 2 dh2).trans ((le_max_right _ _).trans hM_rB))
   have hrh_g:(if 1<=dh1/\2<=dh2 then
     (c.vrh:ℚ)*(ug0 dh1 (2*K0-1-rB) dh2 (2*K0-2-rB):ℚ) +
     ((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0) <=
     (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0):=by
    split_ifs with hr
    ·by_cases hp0:p=0
     ·have h1:2*k0-1-rr0=2*K0-1-rB:=qNk K0 rB k0 rr0 hrem_le hp0
      have h2:2*k0-2-rr0=2*K0-2-rB:=qPP K0 rB k0 rr0 hrem_le hp0
      rw[hp0,h1,h2,Nat.cast_zero,mul_zero,add_zero]
     ·have hM_rB:=hp_hinge (Nat.pos_of_ne_zero hp0)
      have hre:ug0 dh1 (2*K0-1-rB) dh2 (2*K0-2-rB)+(dh1+dh2)*p <=
        ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):=by
       unfold ug0
       have hd1ne:dh1≠0:=Nat.ne_of_gt hr.1
       have hd2ne:dh2≠0:=Nat.ne_of_gt (lt_of_lt_of_le (by decide) hr.2)
       simp only[hd1ne,hd2ne,↓reduceIte]
       have hM1:dh1 + 1 <= 2*K0 - rB:=(le_max_left _ _).trans hM_rB
       have hM2:dh2 + 2 <= 2*K0 - rB:=(le_max_right _ _).trans hM_rB
       have hd1_leK:dh1<=2*K0-1-rB:=by rw[Nat.sub_right_comm];exact Nat.le_sub_of_add_le hM1
       have hd2_leK:dh2<=2*K0-2-rB:=by rw[Nat.sub_right_comm];exact Nat.le_sub_of_add_le hM2
       have hp1:(2*K0-1-rB)+p=2*k0-1-rr0:=zQZ K0 rB k0 rr0 hrem_le ((Nat.le_add_left 1 dh1).trans hM1)
       have hp2:(2*K0-2-rB)+p=2*k0-2-rr0:=zPj K0 rB k0 rr0 hrem_le ((Nat.le_add_left 2 dh2).trans hM2)
       have hd1_lek:dh1<=2*k0-1-rr0:=hp1 ▸ hd1_leK.trans (Nat.le_add_right _ _)
       have hd2_lek:dh2<=2*k0-2-rr0:=hp2 ▸ hd2_leK.trans (Nat.le_add_right _ _)
       have hza:dh1-(2*K0-1-rB)=0:=Nat.sub_eq_zero_of_le hd1_leK
       have hzb:dh2-(2*K0-2-rB)=0:=Nat.sub_eq_zero_of_le hd2_leK
       have hzc:dh1-(2*k0-1-rr0)=0:=Nat.sub_eq_zero_of_le hd1_lek
       have hzd:dh2-(2*k0-2-rr0)=0:=Nat.sub_eq_zero_of_le hd2_lek
       rw[hza,hzb,hzc,hzd,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
       have hle1:dh1*dh2<=dh2*(2*K0-1-rB)+dh1*(2*K0-2-rB):=
        (Nat.mul_le_mul_left dh1 hd2_leK).trans (Nat.le_add_left _ _)
       have hle2:dh1*dh2<=dh2*(2*k0-1-rr0)+dh1*(2*k0-2-rr0):=
        (Nat.mul_le_mul_left dh1 hd2_lek).trans (Nat.le_add_left _ _)
       zify [hle1,hle2]
       have hp1Z:((2*K0-1-rB:ℕ):ℤ)+(p:ℤ)=((2*k0-1-rr0:ℕ):ℤ):=by exact_mod_cast hp1
       have hp2Z:((2*K0-2-rB:ℕ):ℤ)+(p:ℤ)=((2*k0-2-rr0:ℕ):ℤ):=by exact_mod_cast hp2
       have heqZ:((dh2:ℤ)*((2*K0-1-rB:ℕ):ℤ)+(dh1:ℤ)*((2*K0-2-rB:ℕ):ℤ)-(dh1:ℤ)*(dh2:ℤ)) +
         ((dh1:ℤ)+(dh2:ℤ))*(p:ℤ) =
         (dh2:ℤ)*((2*k0-1-rr0:ℕ):ℤ)+(dh1:ℤ)*((2*k0-2-rr0:ℕ):ℤ)-(dh1:ℤ)*(dh2:ℤ):=by
        linear_combination (dh2:ℤ)*hp1Z+(dh1:ℤ)*hp2Z
       linarith only[heqZ]
      have hreQ:(ug0 dh1 (2*K0-1-rB) dh2 (2*K0-2-rB):ℚ) +
        ((dh1:ℚ)+(dh2:ℚ))*(p:ℚ) <=
        (ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ):=by exact_mod_cast hre
      have hmul:=mul_le_mul_of_nonneg_left hreQ (show (0:ℚ)<=(c.vrh:ℚ) by positivity)
      linarith only[hmul]
    ·exact le_rfl
   have hrf0_g:(if c.hasDStar=true then
     (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff K0 rB:ℚ) +
     ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(dStarEff:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0) <=
     (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff k0 rr0:ℚ) else 0):=by
    split_ifs with hds
    ·have hK_ds:dStarEff+3<=K0:=by dsimp[K0,dStarEff];rw[if_pos hds];clear*-hds;split_ifs<;>omega
     have h1:=uAXg c.mode c.dg dStarEff K0 rB hdg_pos (hds_pos hds) hdg_even hds_even hK_ds
     have h2:=uAXg c.mode c.dg dStarEff k0 rr0 hdg_pos (hds_pos hds) hdg_even hds_even (by clear*-hgt hK_ds;omega)
     rw[h1,h2]
     have hle1:dStarEff*c.dg<=2*c.dg*K0+dStarEff*rB:=by nlinarith only[hK_ds]
     have hle2:dStarEff*c.dg<=2*c.dg*k0+dStarEff*rr0:=by nlinarith only[hK_ds,hgt]
     have heq:(2*c.dg*K0+dStarEff*rB-dStarEff*c.dg) +
       (c.dg*p+(c.dg+dStarEff)*q)=2*c.dg*k0+dStarEff*rr0-dStarEff*c.dg:=by
      zify [hle1,hle2]
      have hqZ:(q:ℤ)=(rr0:ℤ)-(rB:ℤ):=by clear*-hrB_le_rr;omega
      have hpqZ:(p:ℤ)+(q:ℤ)=2*((k0:ℤ)-(K0:ℤ)):=by clear*-hpq hgt;omega
      linear_combination (c.dg:ℤ)*hpqZ+(dStarEff:ℤ)*hqZ
     have heqQ:((2*c.dg*K0+dStarEff*rB-dStarEff*c.dg:ℕ):ℚ) +
       ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(dStarEff:ℚ))*(q:ℚ)) =
       ((2*c.dg*k0+dStarEff*rr0-dStarEff*c.dg:ℕ):ℚ):=by exact_mod_cast heq
     have hmul:=congrArg ((c.vrf0:ℚ) * ·) heqQ
     linarith only[hmul]
    ·exact le_rfl
   have hp_nn:(0:ℚ)<=(p:ℚ)/2:=by positivity
   have hq_nn:(0:ℚ)<=(q:ℚ)/2:=by positivity
   have hvx_nn:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have hcomb_sl:(c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1))*((k0-K0:ℕ):ℚ) <=
     (c.vlcg:ℚ)*(q:ℚ)+(c.vlch1:ℚ)*(p:ℚ)+(c.vlch2:ℚ)*(p:ℚ) +
     (if 1<=dh1/\2<=dh2 then ((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0) +
     (if c.hasDStar=true then ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(dStarEff:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*(p:ℚ) else 0):=by
    rw[hstep_split]
    have hA:=mul_le_mul_of_nonneg_right hslA hp_nn
    have hB:=mul_le_mul_of_nonneg_right hslB hq_nn
    simp only[add_mul,qGJ] at hA hB
    have hds_add:(if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ)*((p:ℚ)/2) else 0) +
      (if c.hasDStar=true then 2*((c.dg:ℚ)+(dStarEff:ℚ))*(c.vrf0:ℚ)*((q:ℚ)/2) else 0) =
      (if c.hasDStar=true then ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(dStarEff:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0):=by
     split_ifs<;>ring
    have hrh_eq:(if 1<=dh1/\2<=dh2 then 2*((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*((p:ℚ)/2) else 0) =
      (if 1<=dh1/\2<=dh2 then ((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0):=by
     split_ifs<;>ring
    have hm2_eq:(if c.mode=2 then 2*(c.vh11:ℚ)*((p:ℚ)/2) else 0) =
      (if c.mode=2 then (c.vh11:ℚ)*(p:ℚ) else 0):=by
     split_ifs<;>ring
    linarith only[hA,hB,hds_add,hrh_eq,hm2_eq]
   have hrk_mul:=mul_le_mul_of_nonneg_left htail_rk hvx_nn
   have h1:=mul_le_mul_of_nonneg_left hlcg_g (show (0:ℚ)<=(c.vlcg:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left hlch1_g (show (0:ℚ)<=(c.vlch1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left hlch2_g (show (0:ℚ)<=(c.vlch2:ℚ) by positivity)
   have h4:(if c.mode=2 then (c.vh11:ℚ)*((2*K0-2-rB:ℕ):ℚ)+(c.vh11:ℚ)*(p:ℚ) else 0) <=
     (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0):=by
    split_ifs
    ·have:=mul_le_mul_of_nonneg_left hh11_g (show (0:ℚ)<=(c.vh11:ℚ) by positivity);linarith only[this]
    ·exact le_rfl
   have ite_sum (P:Prop) [Decidable P] (a b:ℚ):
     (if P then a+b else 0) = (if P then a else 0)+(if P then b else 0):=by
    split<;>simp
   rw[ite_sum] at h4 hrh_g hrf0_g
   linarith only[hα_max,hbase,hmax_mono,hrk_mul,hcomb_sl,h1,h2,h3,h4,hrh_g,hrf0_g]
 let L (x y:ℚ):ℚ:=
  (c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
  (c.vg:ℚ)*(y*(wY:ℚ)/(N:ℚ)) +
  (c.vh1:ℚ)*(((x-1-y)*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vh2:ℚ)*(((x-2-y)*(wY:ℚ)+2)/(N:ℚ)) +
  (c.vlcg:ℚ)*(((y-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ)) +
  (c.vlch1:ℚ)*(((x-1-y-(dh1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vlch2:ℚ)*(((x-2-y-(dh2:ℚ))*(wY:ℚ)+2)/(N:ℚ)) +
  (if 1<=dh1/\2<=dh2 then
   (c.vrh:ℚ)*((((dh2:ℚ)*(x-1-y)+(dh1:ℚ)*(x-2-y)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ) +
    ((dh2:ℚ)+2*(dh1:ℚ)))/(N:ℚ)) else 0) +
  (if c.hasDStar=true then
   (c.vrf0:ℚ)*((((c.dg:ℚ)*(x-(dStarEff:ℚ))+(dStarEff:ℚ)*y)*(wY:ℚ))/(N:ℚ)) else 0) +
  (if c.mode=2 then (c.vh11:ℚ)*(((x-4-y)*(wY:ℚ)+1)/(N:ℚ)) else 0)
 have hsum_all:(c.vx:ℚ)*((∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ))<=L cVal cgVal:=by as_aux_lemma =>
  have hpt_i: ∀ i:Idx,
    (c.vx:ℚ)*rankDiffQ 2 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0) <=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vg:ℚ)*((if i∈Az then (1:ℚ) else 0)*(rr i:ℚ)) +
    (c.vh1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1-rr i:ℕ):ℚ)) +
    (c.vh2:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-2-rr i:ℕ):ℚ)) +
    (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr i):ℕ):ℚ) +
    (c.vlch1:ℚ)*((2*k i-1-rr i-dh1:ℕ):ℚ) +
    (c.vlch2:ℚ)*((2*k i-2-rr i-dh2:ℕ):ℚ) +
    (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k i-1-rr i) dh2 (2*k i-2-rr i):ℚ) else 0) +
    (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff (k i) (rr i):ℚ) else 0) +
    (if c.mode=2 then (c.vh11:ℚ)*((2*k i-2-rr i:ℕ):ℚ) else 0):=
   fun i=>hpt_all (k i) (rr i) (hrr_le i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have hsum:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>hpt_i i
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,hcardIdx] at hsum
  have hAz_sum:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by simp[Finset.sum_ite_mem]
  have hg_sum:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*(rr i:ℚ)) = ∑ i∈Az,(rr i:ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have hh1_sum:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1-rr i:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have hh2_sum:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-2-rr i:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[hAz_sum,hg_sum,hh1_sum,hh2_sum] at hsum
  have hAzQ:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast hAz
  have hrh_s:(∑ i:Idx,if 1<=dh1/\2<=dh2 then
     (c.vrh:ℚ)*(ug0 dh1 (2*k i-1-rr i) dh2 (2*k i-2-rr i):ℚ) else 0) <=
    (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(((dh2:ℚ)*(cVal-1-cgVal)+(dh1:ℚ)*(cVal-2-cgVal) -
     (dh1:ℚ)*(dh2:ℚ))*(wY:ℚ)+((dh2:ℚ)+2*(dh1:ℚ))) else 0):=by
   split_ifs with hr
   ·rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hrh hr) (by positivity)
   ·simp
  have hrf0_s:(∑ i:Idx,if c.hasDStar=true then
     (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff (k i) (rr i):ℚ) else 0) <=
    (if c.hasDStar=true then (c.vrf0:ℚ)*(((c.dg:ℚ)*(cVal-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ)) else 0):=by
   split_ifs with hds
   ·rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hrf0 hds) (by positivity)
   ·simp
  have hh11_s:(∑ i:Idx,if c.mode=2 then (c.vh11:ℚ)*((2*k i-2-rr i:ℕ):ℚ) else 0) <=
    (if c.mode=2 then (c.vh11:ℚ)*((cVal-4-cgVal)*(wY:ℚ)+1) else 0):=by
   split_ifs with hm2
   ·rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hh11 hm2) (by positivity)
   ·simp
  have hcomb:(c.vx:ℚ)*(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))<=(N:ℚ)*L cVal cgVal:=by
   have hNL:(N:ℚ)*L cVal cgVal =
     (N:ℚ)*((c.unNum:ℚ)/(mDen:ℚ))-(c.ua:ℚ)*(A:ℚ) +
     (c.vg:ℚ)*(cgVal*(wY:ℚ)) +
     (c.vh1:ℚ)*((cVal-1-cgVal)*(wY:ℚ)+1) +
     (c.vh2:ℚ)*((cVal-2-cgVal)*(wY:ℚ)+2) +
     (c.vlcg:ℚ)*((cgVal-(c.dg:ℚ))*(wY:ℚ)) +
     (c.vlch1:ℚ)*((cVal-1-cgVal-(dh1:ℚ))*(wY:ℚ)+1) +
     (c.vlch2:ℚ)*((cVal-2-cgVal-(dh2:ℚ))*(wY:ℚ)+2) +
     (if 1<=dh1/\2<=dh2 then
      (c.vrh:ℚ)*(((dh2:ℚ)*(cVal-1-cgVal)+(dh1:ℚ)*(cVal-2-cgVal)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ) +
       ((dh2:ℚ)+2*(dh1:ℚ))) else 0) +
     (if c.hasDStar=true then
      (c.vrf0:ℚ)*(((c.dg:ℚ)*(cVal-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ)) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*((cVal-4-cgVal)*(wY:ℚ)+1) else 0):=by
    have hmN: ∀ a b:ℚ,(N:ℚ)*(a*(b/(N:ℚ)))=a*b:=fun a b=>by
     rw[<- mul_assoc,mul_comm (N:ℚ) a,mul_assoc,mul_div_cancel₀ _ hNQ.ne']
    dsimp only[L];simp only[mul_add,mul_sub,mul_ite,mul_zero,hmN]
   rw[hNL]
   have ha:=mul_le_mul_of_nonneg_left hAzQ (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have h1:=mul_le_mul_of_nonneg_left hg (show (0:ℚ)<=(c.vg:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left hh1 (show (0:ℚ)<=(c.vh1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left hh2 (show (0:ℚ)<=(c.vh2:ℚ) by positivity)
   have h4:=mul_le_mul_of_nonneg_left hlcg (show (0:ℚ)<=(c.vlcg:ℚ) by positivity)
   have h5:=mul_le_mul_of_nonneg_left hlch1 (show (0:ℚ)<=(c.vlch1:ℚ) by positivity)
   have h6:=mul_le_mul_of_nonneg_left hlch2 (show (0:ℚ)<=(c.vlch2:ℚ) by positivity)
   linarith only[hsum,ha,h1,h2,h3,h4,h5,h6,hrh_s,hrf0_s,hh11_s]
  rw[<- mul_div_assoc,div_le_iff₀' hNQ]
  exact hcomb
 have hL_corner: ∀ (cNum cDen cgNum cgDen:ℕ) (hcD:0<cDen) (hcgD:0<cgDen),
   FcM c cNum cDen cgNum cgDen=true->
   (c.m=0->L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ))<0)/\
   (0<c.m->L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ)) -
     (c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by as_aux_lemma =>
  intro cNum cDen cgNum cgDen hcD hcgD hep
  have hcDQ:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast hcD
  have hcgDQ:(0:ℚ)<(cgDen:ℚ):=by exact_mod_cast hcgD
  unfold FcM at hep;dsimp only at hep
  set cZ:ℤ:=(cNum:ℤ)*(cgDen:ℤ)
  set cgZ:ℤ:=(cgNum:ℤ)*(cDen:ℤ)
  set uZ:ℤ:=(cDen:ℤ)*(cgDen:ℤ)
  set linZ:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*uZ +
   (c.vg:ℤ)*(cgZ*(wY:ℤ)) +
   (c.vh1:ℤ)*((cZ-uZ-cgZ)*(wY:ℤ)+uZ) +
   (c.vh2:ℤ)*((cZ-2*uZ-cgZ)*(wY:ℤ)+2*uZ) +
   (c.vlcg:ℤ)*((cgZ-(c.dg:ℤ)*uZ)*(wY:ℤ)) +
   (c.vlch1:ℤ)*((cZ-(1+(dh1:ℤ))*uZ-cgZ)*(wY:ℤ)+uZ) +
   (c.vlch2:ℤ)*((cZ-(2+(dh2:ℤ))*uZ-cgZ)*(wY:ℤ)+2*uZ) +
   (if 1<=dh1/\2<=dh2 then
    (c.vrh:ℤ)*(((dh2:ℤ)*(cZ-uZ-cgZ)+(dh1:ℤ)*(cZ-2*uZ-cgZ) -
     (dh1:ℤ)*(dh2:ℤ)*uZ)*(wY:ℤ)+((dh2:ℤ)+2*(dh1:ℤ))*uZ) else 0) +
   (if c.hasDStar=true then
    (c.vrf0:ℤ)*(((c.dg:ℤ)*(cZ-(dStarEff:ℤ)*uZ)+(dStarEff:ℤ)*cgZ)*(wY:ℤ)) else 0) +
   (if c.mode=2 then (c.vh11:ℤ)*((cZ-4*uZ-cgZ)*(wY:ℤ)+uZ) else 0)
  have huQ:(uZ:ℚ)=(cDen:ℚ)*(cgDen:ℚ):=by dsimp[uZ];push_cast;ring
  have hL_eq:L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ)) =
    ((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(linZ:ℚ)*(mDen:ℚ))/((N:ℚ)*(mDen:ℚ)*(uZ:ℚ)):=by as_aux_lemma =>
   have huPos:(0:ℚ)<(uZ:ℚ):=by rw[huQ];positivity
   have huQ_ne:(uZ:ℚ)≠0:=huPos.ne'
   have hc_eq:(cNum:ℚ)/(cDen:ℚ)=(cZ:ℚ)/(uZ:ℚ):=by
    dsimp only[cZ,uZ];push_cast;field_simp[hcDQ.ne',hcgDQ.ne']
   have hcg_eq:(cgNum:ℚ)/(cgDen:ℚ)=(cgZ:ℚ)/(uZ:ℚ):=by
    dsimp only[cgZ,uZ];push_cast;field_simp[hcDQ.ne',hcgDQ.ne']
   rw[hc_eq,hcg_eq,eq_div_iff (by positivity)]
   set cQ:ℚ:=(cZ:ℚ);set cgQ:ℚ:=(cgZ:ℚ);set uQ:ℚ:=(uZ:ℚ)
   have hcU:(cQ/uQ)*uQ = cQ:=div_mul_cancel₀ cQ huQ_ne
   have hcgU:(cgQ/uQ)*uQ = cgQ:=div_mul_cancel₀ cgQ huQ_ne
   have hcl: ∀ a b:ℚ,(a*(b/(N:ℚ)))*((N:ℚ)*(mDen:ℚ)*uQ)=(a*(b*uQ))*(mDen:ℚ):=fun a b=>by
    rw[mul_assoc a,mul_assoc (N:ℚ),<- mul_assoc (b/(N:ℚ)) (N:ℚ),div_mul_cancel₀ b hNQ.ne'];ring
   have h0:((c.unNum:ℚ)/(mDen:ℚ))*((N:ℚ)*(mDen:ℚ)*uQ)=(c.unNum:ℚ)*(N:ℚ)*uQ:=by
    rw[mul_comm (N:ℚ),mul_assoc (mDen:ℚ),<- mul_assoc _ (mDen:ℚ),div_mul_cancel₀ _ hmDenQ.ne'];ring
   have ha:((c.ua:ℚ)*((A:ℚ)/(N:ℚ)))*((N:ℚ)*(mDen:ℚ)*uQ)=((c.ua:ℚ)*(A:ℚ)*uQ)*(mDen:ℚ):=by
    rw[hcl];ring
   have h1:(cgQ/uQ*(wY:ℚ))*uQ=cgQ*(wY:ℚ):=by rw[mul_right_comm,hcgU]
   have h2:((cQ/uQ-1-cgQ/uQ)*(wY:ℚ)+1)*uQ=(cQ-uQ-cgQ)*(wY:ℚ)+uQ:=by linear_combination (wY:ℚ)*hcU-(wY:ℚ)*hcgU
   have h3:((cQ/uQ-2-cgQ/uQ)*(wY:ℚ)+2)*uQ=(cQ-2*uQ-cgQ)*(wY:ℚ)+2*uQ:=by linear_combination (wY:ℚ)*hcU-(wY:ℚ)*hcgU
   have h4:((cgQ/uQ-(c.dg:ℚ))*(wY:ℚ))*uQ=(cgQ-(c.dg:ℚ)*uQ)*(wY:ℚ):=by linear_combination (wY:ℚ)*hcgU
   have h5:((cQ/uQ-1-cgQ/uQ-(dh1:ℚ))*(wY:ℚ)+1)*uQ=(cQ-(1+(dh1:ℚ))*uQ-cgQ)*(wY:ℚ)+uQ:=by linear_combination (wY:ℚ)*hcU-(wY:ℚ)*hcgU
   have h6:((cQ/uQ-2-cgQ/uQ-(dh2:ℚ))*(wY:ℚ)+2)*uQ=(cQ-(2+(dh2:ℚ))*uQ-cgQ)*(wY:ℚ)+2*uQ:=by linear_combination (wY:ℚ)*hcU-(wY:ℚ)*hcgU
   have h7:(((dh2:ℚ)*(cQ/uQ-1-cgQ/uQ)+(dh1:ℚ)*(cQ/uQ-2-cgQ/uQ)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ)+((dh2:ℚ)+2*(dh1:ℚ)))*uQ =
     ((dh2:ℚ)*(cQ-uQ-cgQ)+(dh1:ℚ)*(cQ-2*uQ-cgQ)-(dh1:ℚ)*(dh2:ℚ)*uQ)*(wY:ℚ)+((dh2:ℚ)+2*(dh1:ℚ))*uQ:=by
    linear_combination ((dh2:ℚ)+(dh1:ℚ))*(wY:ℚ)*hcU-((dh2:ℚ)+(dh1:ℚ))*(wY:ℚ)*hcgU
   have h8:(((c.dg:ℚ)*(cQ/uQ-(dStarEff:ℚ))+(dStarEff:ℚ)*(cgQ/uQ))*(wY:ℚ))*uQ =
     ((c.dg:ℚ)*(cQ-(dStarEff:ℚ)*uQ)+(dStarEff:ℚ)*cgQ)*(wY:ℚ):=by
    linear_combination (c.dg:ℚ)*(wY:ℚ)*hcU+(dStarEff:ℚ)*(wY:ℚ)*hcgU
   have h9:((cQ/uQ-4-cgQ/uQ)*(wY:ℚ)+1)*uQ=(cQ-4*uQ-cgQ)*(wY:ℚ)+uQ:=by linear_combination (wY:ℚ)*hcU-(wY:ℚ)*hcgU
   have hlinQ:(linZ:ℚ) =
     -(c.ua:ℚ)*(A:ℚ)*uQ +
     (c.vg:ℚ)*(cgQ*(wY:ℚ)) +
     (c.vh1:ℚ)*((cQ-uQ-cgQ)*(wY:ℚ)+uQ) +
     (c.vh2:ℚ)*((cQ-2*uQ-cgQ)*(wY:ℚ)+2*uQ) +
     (c.vlcg:ℚ)*((cgQ-(c.dg:ℚ)*uQ)*(wY:ℚ)) +
     (c.vlch1:ℚ)*((cQ-(1+(dh1:ℚ))*uQ-cgQ)*(wY:ℚ)+uQ) +
     (c.vlch2:ℚ)*((cQ-(2+(dh2:ℚ))*uQ-cgQ)*(wY:ℚ)+2*uQ) +
     (if 1<=dh1/\2<=dh2 then
      (c.vrh:ℚ)*(((dh2:ℚ)*(cQ-uQ-cgQ)+(dh1:ℚ)*(cQ-2*uQ-cgQ) -
       (dh1:ℚ)*(dh2:ℚ)*uQ)*(wY:ℚ)+((dh2:ℚ)+2*(dh1:ℚ))*uQ) else 0) +
     (if c.hasDStar=true then
      (c.vrf0:ℚ)*(((c.dg:ℚ)*(cQ-(dStarEff:ℚ)*uQ)+(dStarEff:ℚ)*cgQ)*(wY:ℚ)) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*((cQ-4*uQ-cgQ)*(wY:ℚ)+uQ) else 0):=by
    dsimp only[linZ,cQ,cgQ,uQ];simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,
     Int.cast_natCast,Int.cast_ofNat,Int.cast_one,Int.cast_ite,Int.cast_zero]
   dsimp only[L]
   rw[hlinQ]
   have htop: ∀ x y:ℚ,(x+y)*((N:ℚ)*(mDen:ℚ)*uQ) =
     x*((N:ℚ)*(mDen:ℚ)*uQ)+y*((N:ℚ)*(mDen:ℚ)*uQ):=fun _ _=>add_mul _ _ _
   have htopS: ∀ x y:ℚ,(x-y)*((N:ℚ)*(mDen:ℚ)*uQ) =
     x*((N:ℚ)*(mDen:ℚ)*uQ)-y*((N:ℚ)*(mDen:ℚ)*uQ):=fun _ _=>sub_mul _ _ _
   have htopI: ∀ (P:Prop) [Decidable P] (x:ℚ),
     (if P then x else 0)*((N:ℚ)*(mDen:ℚ)*uQ) =
     if P then x*((N:ℚ)*(mDen:ℚ)*uQ) else 0:=fun P _ x=>by rw[ite_mul,zero_mul]
   have hrmul: ∀ x y:ℚ,(x+y)*(mDen:ℚ)=x*(mDen:ℚ)+y*(mDen:ℚ):=fun _ _=>add_mul _ _ _
   have hrmulI: ∀ (P:Prop) [Decidable P] (x:ℚ),
     (if P then x else 0)*(mDen:ℚ)=if P then x*(mDen:ℚ) else 0:=fun P _ x=>by rw[ite_mul,zero_mul]
   conv_lhs=>
    rw[htop,htop,htop,htop,htop,htop,htop,htop,htop,htopS]
    rw[htopI,htopI,htopI]
    rw[h0,ha,hcl,hcl,hcl,hcl,hcl,hcl,hcl,hcl,hcl]
    rw[h1,h2,h3,h4,h5,h6,h7,h8,h9]
   conv_rhs=>
    rw[hrmul,hrmul,hrmul,hrmul,hrmul,hrmul,hrmul,hrmul,hrmul]
    rw[hrmulI,hrmulI,hrmulI]
   simp only[neg_mul,sub_eq_add_neg,add_assoc]
  constructor
  ·intro hm0
   have hm0b:(c.m == 0)=true:=beq_iff_eq.mpr hm0
   rw[if_pos hm0b] at hep
   have hZ:c.unNum*(N:ℤ)*uZ+linZ<0:=by
    have h':=decide_eq_true_eq.mp hep
    simpa [linZ,cZ,cgZ,uZ,dh1,dh2,dStarEff,decide_eq_true_eq,beq_iff_eq] using h'
   have hm1:(mDen:ℚ)=1:=by rw[hmDen_eq_orig];simp[hm0b]
   rw[hL_eq,hm1,mul_one,mul_one]
   have huPos:(0:ℚ)<(uZ:ℚ):=by rw[huQ];positivity
   exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
  ·intro hmpos
   have hm0b:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt hmpos)
   rw[if_neg (by simp[hm0b])] at hep
   have hδD:0<c.δDen:=by by_contra h;simp[Nat.ne_of_gt hmpos,show c.δDen=0 by omega] at h6
   have hδDQ:(0:ℚ)<(c.δDen:ℚ):=by exact_mod_cast hδD
   have hZ:=decide_eq_true_eq.mp hep
   have hv:=uAnP 2 c.m c.s hmpos cNum cDen (by exact_mod_cast hcD)
   simp only[Int.cast_natCast] at hv
   have hmDen_eq:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by rw[hmDen_eq_orig];simp[hm0b]
   have hvD_eq:(vquotDen c.m cDen:ℚ)=(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by
    unfold vquotDen;rw[hmDen_eq];push_cast;ring
   have huPos:(0:ℚ)<(uZ:ℚ):=by rw[huQ];positivity
   have hsub_eq:L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ)) -
      (c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) =
     (((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
      (c.vx:ℚ)*(wqv 2 c.m c.s cNum cDen:ℚ)*(cgDen:ℚ)) /
     ((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(uZ:ℚ)):=by
    rw[hL_eq,<- hv,hvD_eq]
    exact qaN _ _ _ _ _ (8*(wY:ℚ)) _ _ _ _ hNQ.ne' hmDenQ.ne' hcDQ.ne' hcgDQ.ne' (mul_ne_zero (by norm_num) hwYQ.ne') huQ
   rw[hsub_eq]
   have hDpos:(0:ℚ)<(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(uZ:ℚ):=
    mul_pos (mul_pos (mul_pos hNQ hmDenQ) (mul_pos (mul_pos (by norm_num) hwYQ) hcDQ)) huPos
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) = -((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ hDpos hδDQ]
   have hZ':((c.unNum*(N:ℤ)*uZ+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
     (c.vx:ℤ)*wqv 2 c.m c.s cNum cDen*(cgDen:ℤ))*(c.δDen:ℤ) <
     -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*mDen*(8*(wY:ℤ)*(cDen:ℤ))*uZ)):=by
    rw[hmDen_eq_orig]
    simpa [linZ,cZ,cgZ,uZ,dh1,dh2,dStarEff,hm0b,decide_eq_true_eq,beq_iff_eq] using hZ
   have hQ:(((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
     (c.vx:ℚ)*(wqv 2 c.m c.s cNum cDen:ℚ)*(cgDen:ℚ))*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(uZ:ℚ))):=by
    exact_mod_cast hZ'
   rw[neg_mul];exact hQ
 set capCg:ℕ:=max (2+dh2) (1+dh1)
 set cLoQ:ℚ:=(c.cLoNum:ℚ)/(c.cLoDen:ℚ)
 set cHiQ:ℚ:=(c.cHiNum:ℚ)/(c.cHiDen:ℚ)
 set cgMax:=fun (x:ℚ)=>max (c.dg:ℚ) (x-(capCg:ℚ)+2/(wY:ℚ))
 have hcgPair_eq: ∀ (cNum cDen:ℕ) (hcD:0<cDen),
   let den:=wY*cDen
   let lhs:=wY*cNum+2*cDen
   let rhs:=(c.dg+capCg)*den
   let pr:ℕ × ℕ:=if lhs<=rhs then (c.dg,1) else (lhs-capCg*den,den)
   0<pr.2/\(pr.1:ℚ)/(pr.2:ℚ)=cgMax ((cNum:ℚ)/(cDen:ℚ)):=by as_aux_lemma =>
  intro cNum cDen hcD
  dsimp only[cgMax]
  have hcDQ:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast hcD
  have hden_pos:0<wY*cDen:=Nat.mul_pos (by norm_num[wY]) hcD
  split_ifs with hle
  ·refine ⟨by norm_num,?_⟩
   rw[Nat.cast_one,div_one]
   symm;apply max_eq_left
   have hQ:(wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ)<=((c.dg:ℚ)+(capCg:ℚ))*((wY:ℚ)*(cDen:ℚ)):=by
    exact_mod_cast hle
   have h1:(cNum:ℚ)/(cDen:ℚ)-(capCg:ℚ)+2/(wY:ℚ) =
     ((wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ)-(capCg:ℚ)*((wY:ℚ)*(cDen:ℚ)))/((wY:ℚ)*(cDen:ℚ)):=by
    field_simp[hcDQ.ne',hwYQ.ne'];ring
   rw[h1,div_le_iff₀ (by positivity)];linarith only[hQ]
  ·refine ⟨hden_pos,?_⟩
   have hgt_n:(c.dg+capCg)*(wY*cDen)<wY*cNum+2*cDen:=Nat.lt_of_not_ge hle
   have hsub:capCg*(wY*cDen)<=wY*cNum+2*cDen:=
    (Nat.mul_le_mul_right (wY*cDen) (Nat.le_add_left capCg c.dg)).trans hgt_n.le
   have hQ:((c.dg:ℚ)+(capCg:ℚ))*((wY:ℚ)*(cDen:ℚ))<(wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ):=by
    exact_mod_cast hgt_n
   have h1:((wY*cNum+2*cDen-capCg*(wY*cDen):ℕ):ℚ)/((wY*cDen:ℕ):ℚ) =
     (cNum:ℚ)/(cDen:ℚ)-(capCg:ℚ)+2/(wY:ℚ):=by
    rw[Nat.cast_sub hsub];push_cast;field_simp[hcDQ.ne',hwYQ.ne'];ring
   rw[h1];symm;apply max_eq_right
   have h2:(cNum:ℚ)/(cDen:ℚ)-(capCg:ℚ)+2/(wY:ℚ) =
     ((wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ)-(capCg:ℚ)*((wY:ℚ)*(cDen:ℚ)))/((wY:ℚ)*(cDen:ℚ)):=by
    field_simp[hcDQ.ne',hwYQ.ne'];ring
   rw[h2,le_div_iff₀ (by positivity)];linarith only[hQ]
 have hprLo:=hcgPair_eq c.cLoNum c.cLoDen hcLoD
 have hprHi:=hcgPair_eq c.cHiNum c.cHiDen hcHiD
 have hC0:=hL_corner c.cLoNum c.cLoDen c.dg 1 hcLoD (by norm_num) hep0
 have hC1:=hL_corner c.cLoNum c.cLoDen _ _ hcLoD hprLo.1 hep1
 have hC2:=hL_corner c.cHiNum c.cHiDen c.dg 1 hcHiD (by norm_num) hep2
 have hC3:=hL_corner c.cHiNum c.cHiDen _ _ hcHiD hprHi.1 hep3
 rw[Nat.cast_one,div_one] at hC0 hC2
 rw[hprLo.2] at hC1
 rw[hprHi.2] at hC3
 set t:ℚ:=(cVal-cLoQ)/(cHiQ-cLoQ)
 have ht0:0<=t:=div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hcltQ).le
 have ht1:t<=1:=(div_le_one (sub_pos.mpr hcltQ)).mpr (sub_le_sub_right hhi _)
 have hcVal_eq:cVal=(1-t)*cLoQ+t*cHiQ:=by
  have hden:cHiQ-cLoQ≠0:=(sub_pos.mpr hcltQ).ne'
  dsimp only[t];field_simp[hden];ring
 have hcg_ub:cgVal<=(1-t)*cgMax cLoQ+t*cgMax cHiQ:=by as_aux_lemma =>
  refine hcg_hi.trans ?_
  apply max_le
  ·have h1:(c.dg:ℚ)<=cgMax cLoQ:=le_max_left _ _
   have h2:(c.dg:ℚ)<=cgMax cHiQ:=le_max_left _ _
   have hm1:=mul_le_mul_of_nonneg_left h1 (by linarith only[ht1]:(0:ℚ)<=1-t)
   have hm2:=mul_le_mul_of_nonneg_left h2 ht0
   linarith only[hm1,hm2]
  ·have h1:cLoQ-(capCg:ℚ)+2/(wY:ℚ)<=cgMax cLoQ:=le_max_right _ _
   have h2:cHiQ-(capCg:ℚ)+2/(wY:ℚ)<=cgMax cHiQ:=le_max_right _ _
   have hm1:=mul_le_mul_of_nonneg_left h1 (by linarith only[ht1]:(0:ℚ)<=1-t)
   have hm2:=mul_le_mul_of_nonneg_left h2 ht0
   rw[hcVal_eq];linarith only[hm1,hm2]
 have hL_aff: ∀ x₁ y₁ x₂ y₂ s:ℚ,L ((1-s)*x₁+s*x₂) ((1-s)*y₁+s*y₂) =
   (1-s)*L x₁ y₁+s*L x₂ y₂:=by as_aux_lemma =>
  intro x₁ y₁ x₂ y₂ s
  have hconst: ∀ a:ℚ,a=(1-s)*a+s*a:=fun a=>by ring
  have hadd: ∀ a₁ a₂ b₁ b₂:ℚ,((1-s)*a₁+s*a₂)+((1-s)*b₁+s*b₂) =
    (1-s)*(a₁+b₁)+s*(a₂+b₂):=fun _ _ _ _=>by ring
  have haddC: ∀ a₁ a₂ k:ℚ,((1-s)*a₁+s*a₂)+k=(1-s)*(a₁+k)+s*(a₂+k):=
   fun _ _ _=>by ring
  have hlmul: ∀ k a₁ a₂:ℚ,k*((1-s)*a₁+s*a₂)=(1-s)*(k*a₁)+s*(k*a₂):=
   fun _ _ _=>by ring
  have hrmul: ∀ k a₁ a₂:ℚ,((1-s)*a₁+s*a₂)*k=(1-s)*(a₁*k)+s*(a₂*k):=
   fun _ _ _=>by ring
  have hdiv: ∀ k a₁ a₂:ℚ,((1-s)*a₁+s*a₂)/k=(1-s)*(a₁/k)+s*(a₂/k):=
   fun _ _ _=>by ring
  have hite: ∀ (P:Prop) [Decidable P] (a₁ a₂:ℚ),
    (if P then (1-s)*a₁+s*a₂ else 0)=(1-s)*(if P then a₁ else 0)+s*(if P then a₂ else 0):=by
   intro P _ a₁ a₂;split_ifs<;>ring
  have t0:(c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) =
    (1-s)*((c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))) +
    s*((c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))):=hconst _
  have t1:((1-s)*y₁+s*y₂)*(wY:ℚ)/(N:ℚ) =
    (1-s)*(y₁*(wY:ℚ)/(N:ℚ))+s*(y₂*(wY:ℚ)/(N:ℚ)):=by rw[hrmul,hdiv]
  have t2:(((1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂))*(wY:ℚ)+1)/(N:ℚ) =
    (1-s)*(((x₁-1-y₁)*(wY:ℚ)+1)/(N:ℚ))+s*(((x₂-1-y₂)*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)=(1-s)*(x₁-1-y₁)+s*(x₂-1-y₂) by ring,
    hrmul,haddC,hdiv]
  have t3:(((1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂))*(wY:ℚ)+2)/(N:ℚ) =
    (1-s)*(((x₁-2-y₁)*(wY:ℚ)+2)/(N:ℚ))+s*(((x₂-2-y₂)*(wY:ℚ)+2)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂)=(1-s)*(x₁-2-y₁)+s*(x₂-2-y₂) by ring,
    hrmul,haddC,hdiv]
  have t4:(((1-s)*y₁+s*y₂-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ) =
    (1-s)*(((y₁-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ))+s*(((y₂-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ)):=by
   rw[show (1-s)*y₁+s*y₂-(c.dg:ℚ)=(1-s)*(y₁-(c.dg:ℚ))+s*(y₂-(c.dg:ℚ)) by ring,hrmul,hdiv]
  have t5:(((1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)-(dh1:ℚ))*(wY:ℚ)+1)/(N:ℚ) =
    (1-s)*(((x₁-1-y₁-(dh1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
    s*(((x₂-1-y₂-(dh1:ℚ))*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)-(dh1:ℚ) =
     (1-s)*(x₁-1-y₁-(dh1:ℚ))+s*(x₂-1-y₂-(dh1:ℚ)) by ring,hrmul,haddC,hdiv]
  have t6:(((1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂)-(dh2:ℚ))*(wY:ℚ)+2)/(N:ℚ) =
    (1-s)*(((x₁-2-y₁-(dh2:ℚ))*(wY:ℚ)+2)/(N:ℚ)) +
    s*(((x₂-2-y₂-(dh2:ℚ))*(wY:ℚ)+2)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂)-(dh2:ℚ) =
     (1-s)*(x₁-2-y₁-(dh2:ℚ))+s*(x₂-2-y₂-(dh2:ℚ)) by ring,hrmul,haddC,hdiv]
  have t7:((((dh2:ℚ)*((1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)) +
     (dh1:ℚ)*((1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂))-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ) +
     ((dh2:ℚ)+2*(dh1:ℚ)))/(N:ℚ)) =
    (1-s)*((((dh2:ℚ)*(x₁-1-y₁)+(dh1:ℚ)*(x₁-2-y₁)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ) +
     ((dh2:ℚ)+2*(dh1:ℚ)))/(N:ℚ)) +
    s*((((dh2:ℚ)*(x₂-1-y₂)+(dh1:ℚ)*(x₂-2-y₂)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ) +
     ((dh2:ℚ)+2*(dh1:ℚ)))/(N:ℚ)):=by
   rw[show (dh2:ℚ)*((1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)) +
      (dh1:ℚ)*((1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂))-(dh1:ℚ)*(dh2:ℚ) =
     (1-s)*((dh2:ℚ)*(x₁-1-y₁)+(dh1:ℚ)*(x₁-2-y₁)-(dh1:ℚ)*(dh2:ℚ)) +
     s*((dh2:ℚ)*(x₂-1-y₂)+(dh1:ℚ)*(x₂-2-y₂)-(dh1:ℚ)*(dh2:ℚ)) by ring,
    hrmul,haddC,hdiv]
  have t8:((((c.dg:ℚ)*((1-s)*x₁+s*x₂-(dStarEff:ℚ)) +
     (dStarEff:ℚ)*((1-s)*y₁+s*y₂))*(wY:ℚ))/(N:ℚ)) =
    (1-s)*((((c.dg:ℚ)*(x₁-(dStarEff:ℚ))+(dStarEff:ℚ)*y₁)*(wY:ℚ))/(N:ℚ)) +
    s*((((c.dg:ℚ)*(x₂-(dStarEff:ℚ))+(dStarEff:ℚ)*y₂)*(wY:ℚ))/(N:ℚ)):=by
   rw[show (c.dg:ℚ)*((1-s)*x₁+s*x₂-(dStarEff:ℚ))+(dStarEff:ℚ)*((1-s)*y₁+s*y₂) =
     (1-s)*((c.dg:ℚ)*(x₁-(dStarEff:ℚ))+(dStarEff:ℚ)*y₁) +
     s*((c.dg:ℚ)*(x₂-(dStarEff:ℚ))+(dStarEff:ℚ)*y₂) by ring,hrmul,hdiv]
  have t9:(((1-s)*x₁+s*x₂-4-((1-s)*y₁+s*y₂))*(wY:ℚ)+1)/(N:ℚ) =
    (1-s)*(((x₁-4-y₁)*(wY:ℚ)+1)/(N:ℚ))+s*(((x₂-4-y₂)*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-4-((1-s)*y₁+s*y₂)=(1-s)*(x₁-4-y₁)+s*(x₂-4-y₂) by ring,
    hrmul,haddC,hdiv]
  dsimp only[L]
  conv_lhs=>
   rw[t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
   rw[hlmul,hlmul,hlmul,hlmul,hlmul,hlmul,hlmul,hlmul,hlmul]
   rw[hite,hite,hite]
   rw[hadd,hadd,hadd,hadd,hadd,hadd,hadd,hadd,hadd]
 have hL_y_bound: ∀ B:ℚ,
   L cLoQ (c.dg:ℚ)<B->L cLoQ (cgMax cLoQ)<B->
   L cHiQ (c.dg:ℚ)<B->L cHiQ (cgMax cHiQ)<B->
   L cVal cgVal<B:=by as_aux_lemma =>
  intro B hb0 hb1 hb2 hb3
  have hL_top:L cVal ((1-t)*cgMax cLoQ+t*cgMax cHiQ)<B:=by
   rw[hcVal_eq,hL_aff];exact u0C ht0 ht1 hb1 hb3
  have hL_bot:L cVal (c.dg:ℚ)<B:=by
   have:(c.dg:ℚ)=(1-t)*(c.dg:ℚ)+t*(c.dg:ℚ):=by ring
   rw[hcVal_eq,this,hL_aff];exact u0C ht0 ht1 hb0 hb2
  set yTop:ℚ:=(1-t)*cgMax cLoQ+t*cgMax cHiQ
  by_cases heq:(c.dg:ℚ)=yTop
  ·have hcg_eq:cgVal=(c.dg:ℚ):=le_antisymm (hcg_ub.trans heq.ge) hcg_lo
   rwa [hcg_eq]
  ·have hlt:(c.dg:ℚ)<yTop:=lt_of_le_of_ne (hcg_lo.trans hcg_ub) heq
   set u:ℚ:=(cgVal-(c.dg:ℚ))/(yTop-(c.dg:ℚ))
   have hu0:0<=u:=div_nonneg (sub_nonneg.mpr hcg_lo) (sub_pos.mpr hlt).le
   have hu1:u<=1:=(div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hcg_ub _)
   have hy_eq:cgVal=(1-u)*(c.dg:ℚ)+u*yTop:=by
    have hden:yTop-(c.dg:ℚ)≠0:=(sub_pos.mpr hlt).ne'
    dsimp only[u];field_simp[hden];ring
   have hx_eq:cVal=(1-u)*cVal+u*cVal:=by ring
   rw[hx_eq,hy_eq,hL_aff];exact u0C hu0 hu1 hL_bot hL_top
 constructor
 ·intro hm0
  have hvx0:c.vx=0:=by by_contra hne;simp[hm0,hne] at h5
  have hL_lt:L cVal cgVal<0:=hL_y_bound 0 (hC0.1 hm0) (hC1.1 hm0) (hC2.1 hm0) (hC3.1 hm0)
  have h0le:(0:ℚ)<=L cVal cgVal:=by simpa [hvx0] using hsum_all
  exact (not_lt_of_ge h0le) hL_lt
 ·intro hmpos
  have hm0b:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt hmpos)
  have hvxpos:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt hmpos,show c.vx=0 by clear*-h;omega] at h6
  have hvxQ:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast hvxpos
  have hsec:=u9G 2 c.m c.s hmpos hlo hhi hcltQ
  set vLo:ℚ:=vquotLbQ 2 c.m c.s cLoQ
  set vHi:ℚ:=vquotLbQ 2 c.m c.s cHiQ
  set B:ℚ:= -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))
  have hL_top:L cVal ((1-t)*cgMax cLoQ+t*cgMax cHiQ)-(c.vx:ℚ)*((1-t)*vLo+t*vHi)<B:=by as_aux_lemma =>
   rw[hcVal_eq,hL_aff]
   have hcc:=u0C ht0 ht1 (hC1.2 hmpos) (hC3.2 hmpos)
   linarith only[hcc]
  have hL_bot:L cVal (c.dg:ℚ)-(c.vx:ℚ)*((1-t)*vLo+t*vHi)<B:=by as_aux_lemma =>
   have:(c.dg:ℚ)=(1-t)*(c.dg:ℚ)+t*(c.dg:ℚ):=by ring
   rw[hcVal_eq,this,hL_aff]
   have hcc:=u0C ht0 ht1 (hC0.2 hmpos) (hC2.2 hmpos)
   linarith only[hcc]
  have hL_lt:L cVal cgVal-(c.vx:ℚ)*((1-t)*vLo+t*vHi)<B:=by as_aux_lemma =>
   set yTop:ℚ:=(1-t)*cgMax cLoQ+t*cgMax cHiQ
   by_cases heq:(c.dg:ℚ)=yTop
   ·have hcg_eq:cgVal=(c.dg:ℚ):=le_antisymm (hcg_ub.trans heq.ge) hcg_lo
    rwa [hcg_eq]
   ·have hlt:(c.dg:ℚ)<yTop:=lt_of_le_of_ne (hcg_lo.trans hcg_ub) heq
    set u:ℚ:=(cgVal-(c.dg:ℚ))/(yTop-(c.dg:ℚ))
    have hu0:0<=u:=div_nonneg (sub_nonneg.mpr hcg_lo) (sub_pos.mpr hlt).le
    have hu1:u<=1:=(div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hcg_ub _)
    have hy_eq:cgVal=(1-u)*(c.dg:ℚ)+u*yTop:=by
     have hden:yTop-(c.dg:ℚ)≠0:=(sub_pos.mpr hlt).ne'
     dsimp only[u];field_simp[hden];ring
    have hx_eq:cVal=(1-u)*cVal+u*cVal:=by ring
    rw[hx_eq,hy_eq,hL_aff]
    have hcc:=u0C hu0 hu1 hL_bot hL_top
    linarith only[hcc]
  rw[if_neg (by simp[hm0b])] at hcap
  refine ⟨?_,hcap⟩
  have h1:(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) <
    (c.vx:ℚ)*(vquotLbQ 2 c.m c.s cVal-(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ)):=by as_aux_lemma =>
   dsimp only[B,vLo,vHi] at hL_lt
   have hsm:=mul_le_mul_of_nonneg_left hsec hvxQ.le
   linarith only[hL_lt,hsum_all,hsm]
  exact lt_of_mul_lt_mul_left h1 hvxQ.le
end ProximityPrize.SubmissionBinaryLower.ukI
end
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
theorem uBcw (c:T1Cert) (hchk:u1l c=true)
  (cVal:ℚ) (hlo:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=cVal)
  (hhi:cVal<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ))
  (Az:Finset Idx) (hAz:A<=Az.card)
  (k:Idx->ℕ)
  (hf1:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=(cVal-1)*(wY:ℚ)+1)
  (hlc1:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=(cVal-1-(c.d1:ℚ))*(wY:ℚ)+1)
  (hres:2<=c.d1->
   (∑ i:Idx,(upu c.d1 c.d0Eff (k i):ℚ)) <=
    ((c.d1:ℚ)*cVal+((max c.d0Eff (c.d1+1):ℕ):ℚ)*(cVal-1-(c.d1:ℚ)))*(wY:ℚ) +
     ((max c.d0Eff (c.d1+1):ℕ):ℚ)):
  (c.m=0->False)/\
  (0<c.m->
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 1 c.m c.s cVal-(∑ i:Idx,rankDiffQ 1 c.m c.s (k i))/(N:ℚ)/\
   wjf 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true/\
   (c.hasCap2=true->wjf 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2=true)):=by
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
  ·have:0<c.m:=Nat.pos_of_ne_zero (fun h=>by simp[h] at hm0)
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
 have hpt_all: ∀ (k0:ℕ) (α:ℚ),(α=0\/α=1)->
   (c.vx:ℚ)*rankDiffQ 1 c.m c.s k0+(c.ua:ℚ)*α <=
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ)) +
   (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
   (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0):=by
  have hpt_le: ∀ k0≤K0,
    (c.vx:ℚ)*rankDiffQ 1 c.m c.s k0 +
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)) <=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
    (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0):=by
   intro k0 hk0
   have hb:=decide_eq_true_eq.mp ((uARf _ _).mp hpt k0 (by omega))
   have hQ:((c.vx:ℚ)*(ujd 1 c.m c.s k0:ℚ) +
     (max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)) -
      (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) -
      (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0))*(mDen:ℚ)) <=
     (c.unNum:ℚ):=by
    have hZ:((c.vx:ℤ)*ujd 1 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (if 2<=c.d1 then (c.vres:ℤ)*(upu c.d1 c.d0Eff k0:ℤ) else 0))*mDen:ℚ) <=
      (c.unNum:ℚ):=by
     exact_mod_cast (by simpa [decide_eq_true_eq] using hb:
      (c.vx:ℤ)*ujd 1 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (if 2<=c.d1 then (c.vres:ℤ)*(upu c.d1 c.d0Eff k0:ℤ) else 0))*mDen<=c.unNum)
    push_cast [Int.cast_max] at hZ
    split_ifs at hZ ⊢<;>linarith
   rw[<- hrk_eq k0]
   have hdiv:=div_le_div_of_nonneg_right hQ hmDenQ.le
   rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
   linarith
  intro k0 α hα
  have hα_max:(c.ua:ℚ)*α-(c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ)) <=
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)):=by
   rcases hα with rfl | rfl
   ·simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   ·simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0<=K0
  ·linarith [hpt_le k0 hk0]
  ·have hgt:K0<=k0:=by omega
   have hbase:=hpt_le K0 le_rfl
   have hmax_mono:max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)) <=
     max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*K0-1:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:((2*K0-1:ℕ):ℚ)<=((2*k0-1:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-1<=2*k0-1)
    have h2:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
    linarith only[h2]
   have htail_rk:=uAkw 1 c.m c.s K0 k0 (by dsimp[K0];omega) hgt
   have hslZ:=decide_eq_true_eq.mp hslope
   have hslQ:(c.vx:ℚ)*(rankDiffQ 1 c.m c.s K0-rankDiffQ 1 c.m c.s (K0-1)) <=
     2*(c.vlc1:ℚ)+(if 2<=c.d1 then 2*((c.d1:ℚ)+(dp:ℚ))*(c.vres:ℚ) else 0):=by
    have h1:((c.vx:ℚ)*((ujd 1 c.m c.s K0:ℚ)-(ujd 1 c.m c.s (K0-1):ℚ))) <=
      (2*(c.vlc1:ℚ)+(if 2<=c.d1 then 2*((c.d1:ℚ)+(dp:ℚ))*(c.vres:ℚ) else 0))*(mDen:ℚ):=by
     have hZ:((c.vx:ℤ)*(ujd 1 c.m c.s K0-ujd 1 c.m c.s (K0-1)):ℚ) <=
       ((2*(c.vlc1:ℤ)+if 2<=c.d1 then 2*((c.d1:ℤ)+(dp:ℤ))*(c.vres:ℤ) else 0)*mDen:ℚ):=by
      exact_mod_cast (by simpa [decide_eq_true_eq] using hslZ)
     push_cast at hZ
     split_ifs at hZ ⊢<;>linarith
    have h2:=div_le_div_of_nonneg_right h1 hmDenQ.le
    rw[mul_div_cancel_right₀ _ hmDenQ.ne'] at h2
    have h3:(c.vx:ℚ)*((ujd 1 c.m c.s K0:ℚ)-(ujd 1 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
      (c.vx:ℚ)*(rankDiffQ 1 c.m c.s K0-rankDiffQ 1 c.m c.s (K0-1)):=by
     rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,hrk_eq K0,hrk_eq (K0-1),<- mul_sub]
    linarith
   have hlc1_tail:((2*K0-1-c.d1:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)<=((2*k0-1-c.d1:ℕ):ℚ):=by
    have:(2*K0-1-c.d1)+2*(k0-K0)<=2*k0-1-c.d1:=by dsimp[K0,dp] at *;omega
    exact_mod_cast this
   have hres_tail:(if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff K0:ℚ) +
     2*((c.d1:ℚ)+(dp:ℚ))*(c.vres:ℚ)*((k0-K0:ℕ):ℚ) else 0) <=
     (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0):=by
    split_ifs with hd2
    ·have hfn:=uDHV c.d1 c.d0Eff k0 hd2 hgt
     have hfnQ:(upu c.d1 c.d0Eff K0:ℚ) +
       2*((c.d1:ℚ)+(dp:ℚ))*((k0-K0:ℕ):ℚ)<=(upu c.d1 c.d0Eff k0:ℚ):=by
      exact_mod_cast hfn
     have hm:=mul_le_mul_of_nonneg_left hfnQ (show (0:ℚ)<=(c.vres:ℚ) by positivity)
     linarith only[hm]
    ·exact le_rfl
   have hstep_nn:(0:ℚ)<=((k0-K0:ℕ):ℚ):=by positivity
   have hvx_nn:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have hvlc1_nn:(0:ℚ)<=(c.vlc1:ℚ):=by positivity
   have hrk_mul:=mul_le_mul_of_nonneg_left htail_rk hvx_nn
   have hsl_mul:=mul_le_mul_of_nonneg_right hslQ hstep_nn
   have hlc1_mul:=mul_le_mul_of_nonneg_left hlc1_tail hvlc1_nn
   split_ifs at hbase hres_tail hsl_mul ⊢ <;>
    linarith only[hα_max,hbase,hmax_mono,hrk_mul,hsl_mul,hlc1_mul,hres_tail]
 have hsum_all:(c.vx:ℚ)*((∑ i:Idx,rankDiffQ 1 c.m c.s (k i))/(N:ℚ)) <=
   (c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
   (c.vf1:ℚ)*(((cVal-1)*(wY:ℚ)+1)/(N:ℚ)) +
   (c.vlc1:ℚ)*(((cVal-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
   (if 2<=c.d1 then
    (c.vres:ℚ)*((((c.d1:ℚ)*cVal+(dp:ℚ)*(cVal-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ))/(N:ℚ))
    else 0):=by
  have hpt_i: ∀ i:Idx,
    (c.vx:ℚ)*rankDiffQ 1 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0) <=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vf1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) +
    (c.vlc1:ℚ)*((2*k i-1-c.d1:ℕ):ℚ) +
    (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff (k i):ℚ) else 0):=fun i=>
   hpt_all (k i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have hsum:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>hpt_i i
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,hcardIdx] at hsum
  have hAz_sum:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by
   simp[Finset.sum_ite_mem]
  have hf1_sum:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-1:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[hAz_sum,hf1_sum] at hsum
  have hAzQ:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast hAz
  have hres_sum:(∑ i:Idx,if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff (k i):ℚ) else 0) <=
    (if 2<=c.d1 then (c.vres:ℚ)*(((c.d1:ℚ)*cVal+(dp:ℚ)*(cVal-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ)) else 0):=by
   split_ifs with hd2
   ·rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hres hd2) (by positivity)
   ·simp
  have hcomb:(c.vx:ℚ)*(∑ i:Idx,rankDiffQ 1 c.m c.s (k i)) <=
    (N:ℚ)*((c.unNum:ℚ)/(mDen:ℚ))-(c.ua:ℚ)*(A:ℚ) +
    (c.vf1:ℚ)*((cVal-1)*(wY:ℚ)+1) +
    (c.vlc1:ℚ)*((cVal-1-(c.d1:ℚ))*(wY:ℚ)+1) +
    (if 2<=c.d1 then (c.vres:ℚ)*(((c.d1:ℚ)*cVal+(dp:ℚ)*(cVal-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ)) else 0):=by
   have ha:=mul_le_mul_of_nonneg_left hAzQ (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have hb:=mul_le_mul_of_nonneg_left hf1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
   have hc:=mul_le_mul_of_nonneg_left hlc1 (show (0:ℚ)<=(c.vlc1:ℚ) by positivity)
   linarith only[hsum,hres_sum,ha,hb,hc]
  have hdiv:=div_le_div_of_nonneg_right hcomb hNQ.le
  rw[mul_div_assoc] at hdiv
  refine hdiv.trans ?_
  split_ifs<;>(field_simp[hNQ.ne'];linarith)
 let L (x:ℚ):ℚ:=
  (c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
  (c.vf1:ℚ)*(((x-1)*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vlc1:ℚ)*(((x-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
  (if 2<=c.d1 then
   (c.vres:ℚ)*((((c.d1:ℚ)*x+(dp:ℚ)*(x-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ))/(N:ℚ))
   else 0)
 have hL_affine: ∀ (x y t:ℚ),L ((1-t)*x+t*y)=(1-t)*L x+t*L y:=by
  intro x y t;dsimp only[L];split_ifs<;>ring
 set t:ℚ:=(cVal-(c.cLoNum:ℚ)/(c.cLoDen:ℚ)) /
   ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)-(c.cLoNum:ℚ)/(c.cLoDen:ℚ))
 have ht0:0<=t:=div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hcltQ).le
 have ht1:t<=1:=(div_le_one (sub_pos.mpr hcltQ)).mpr (sub_le_sub_right hhi _)
 have hcVal_eq:cVal=(1-t)*((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=
  uA3J hcltQ
 have hL_ep: ∀ (cNum cDen:ℕ) (hcD:0<cDen),VFt c cNum cDen=true->
   (c.m=0->L ((cNum:ℚ)/(cDen:ℚ))<0)/\
   (0<c.m->L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by
  intro cNum cDen hcD hep
  have hcDQ:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast hcD
  have hwYQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  unfold VFt at hep
  dsimp only at hep
  set linZ:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*(cDen:ℤ) +
   (c.vf1:ℤ)*(((cNum:ℤ)-(cDen:ℤ))*(wY:ℤ)+(cDen:ℤ)) +
   (c.vlc1:ℤ)*(((cNum:ℤ)-(1+(c.d1:ℤ))*(cDen:ℤ))*(wY:ℤ)+(cDen:ℤ)) +
   if 2<=c.d1 then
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
      (c.vx:ℚ)*(wqv 1 c.m c.s cNum cDen:ℚ)) /
     ((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ)):=by
    rw[hL_eq,<- hv,hvD_eq]
    field_simp[hNQ.ne',hmDenQ.ne',hcDQ.ne',hwYQ.ne']
   rw[hsub_eq]
   have hDpos:(0:ℚ)<(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) = -((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ hDpos hδDQ]
   have hQ:(((c.unNum:ℤ)*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
     (c.vx:ℤ)*wqv 1 c.m c.s cNum cDen:ℚ)*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ))):=by
    have hZ':((c.unNum*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
      (c.vx:ℤ)*wqv 1 c.m c.s cNum cDen)*(c.δDen:ℤ) <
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
  have h0le:(0:ℚ)<=L cVal:=by simpa [hvx0,L] using hsum_all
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
    rw[<- hL_affine,<- hcVal_eq]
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
theorem uBcz (c:T2Cert) (hchk:FG2 c=true)
  (cVal:ℚ) (hlo:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=cVal)
  (hhi:cVal<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ))
  (Az:Finset Idx) (hAz:A<=Az.card)
  (k:Idx->ℕ)
  (hf1:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=(cVal-1)*(wY:ℚ)+1)
  (hf2:(∑ i∈Az,((2*k i-2:ℕ):ℚ))<=(cVal-2)*(wY:ℚ)+2)
  (hlc1:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=(cVal-1-(c.d1:ℚ))*(wY:ℚ)+1)
  (hlc2:(∑ i:Idx,((2*k i-2-c.d2:ℕ):ℚ))<=(cVal-2-(c.d2:ℚ))*(wY:ℚ)+2)
  (hres:1<=c.d1/\2<=c.d2->
   (∑ i:Idx,(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ)) <=
    ((c.d2:ℚ)*(cVal-1)+(c.d1:ℚ)*(cVal-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
     ((c.d2:ℚ)+2*(c.d1:ℚ))):
  (c.m=0->False)/\
  (0<c.m->
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 2 c.m c.s cVal-(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ)/\
   wjf 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true):=by
 unfold FG2 at hchk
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
  ·have:0<c.m:=Nat.pos_of_ne_zero (fun h=>by simp[h] at hm0);positivity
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
 have hpt_all: ∀ (k0:ℕ) (α:ℚ),(α=0\/α=1)->
   (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0+(c.ua:ℚ)*α <=
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ)) +
   (c.vf2:ℚ)*(α*((2*k0-2:ℕ):ℚ)) +
   (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
   (c.vlc2:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) +
   (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
  have hpt_le: ∀ k0≤K0,
    (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0 +
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)) <=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
    (c.vlc2:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) +
    (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
   intro k0 hk0
   have hb:=decide_eq_true_eq.mp ((uARf _ _).mp hpt k0 (by omega))
   have hQ:((c.vx:ℚ)*(ujd 2 c.m c.s k0:ℚ) +
     (max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)) -
      (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) -
      (c.vlc2:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) -
      (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0))*(mDen:ℚ)) <=
     (c.unNum:ℚ):=by
    have hZ:((c.vx:ℤ)*ujd 2 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k0-2:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (c.vlc2:ℤ)*((2*k0-2-c.d2:ℕ):ℤ) -
       (if 1<=c.d1/\2<=c.d2 then (c.vres:ℤ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℤ) else 0))*mDen:ℚ) <=
      (c.unNum:ℚ):=by
     exact_mod_cast (by simpa [decide_eq_true_eq] using hb:
      (c.vx:ℤ)*ujd 2 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k0-2:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (c.vlc2:ℤ)*((2*k0-2-c.d2:ℕ):ℤ) -
       (if 1<=c.d1/\2<=c.d2 then (c.vres:ℤ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℤ) else 0))*mDen<=c.unNum)
    push_cast [Int.cast_max] at hZ
    split_ifs at hZ ⊢<;>linarith
   rw[<- hrk_eq k0]
   have hdiv:=div_le_div_of_nonneg_right hQ hmDenQ.le
   rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
   linarith
  intro k0 α hα
  have hα_max:(c.ua:ℚ)*α-(c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ))-(c.vf2:ℚ)*(α*((2*k0-2:ℕ):ℚ)) <=
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)):=by
   rcases hα with rfl | rfl
   ·simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   ·simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0<=K0
  ·linarith [hpt_le k0 hk0]
  ·have hgt:K0<=k0:=by omega
   have hbase:=hpt_le K0 le_rfl
   have hmax_mono:max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)) <=
     max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*K0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*K0-2:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:((2*K0-1:ℕ):ℚ)<=((2*k0-1:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-1<=2*k0-1)
    have h2:((2*K0-2:ℕ):ℚ)<=((2*k0-2:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-2<=2*k0-2)
    have hm1:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
    have hm2:=mul_le_mul_of_nonneg_left h2 (show (0:ℚ)<=(c.vf2:ℚ) by positivity)
    linarith only[hm1,hm2]
   have htail_rk:=uAkw 2 c.m c.s K0 k0 (by dsimp[K0];omega) hgt
   have hslZ:=decide_eq_true_eq.mp hslope
   have hslQ:(c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)) <=
     2*(c.vlc1:ℚ)+2*(c.vlc2:ℚ) +
     (if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ) else 0):=by
    have h1:((c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))) <=
      (2*(c.vlc1:ℚ)+2*(c.vlc2:ℚ) +
       (if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ) else 0))*(mDen:ℚ):=by
     have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ) <=
       ((2*(c.vlc1:ℤ)+2*(c.vlc2:ℤ) +
        if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℤ)+(c.d2:ℤ))*(c.vres:ℤ) else 0)*mDen:ℚ):=by
      exact_mod_cast (by simpa [decide_eq_true_eq] using hslZ)
     push_cast at hZ
     split_ifs at hZ ⊢<;>linarith
    have h2:=div_le_div_of_nonneg_right h1 hmDenQ.le
    rw[mul_div_cancel_right₀ _ hmDenQ.ne'] at h2
    have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
      (c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)):=by
     rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,hrk_eq K0,hrk_eq (K0-1),<- mul_sub]
    linarith
   have hlc1_t:((2*K0-1-c.d1:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)<=((2*k0-1-c.d1:ℕ):ℚ):=by
    exact_mod_cast (by dsimp[K0] at *;omega:(2*K0-1-c.d1)+2*(k0-K0)<=2*k0-1-c.d1)
   have hlc2_t:((2*K0-2-c.d2:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)<=((2*k0-2-c.d2:ℕ):ℚ):=by
    exact_mod_cast (by dsimp[K0] at *;omega:(2*K0-2-c.d2)+2*(k0-K0)<=2*k0-2-c.d2)
   have hres_t:(if 1<=c.d1/\2<=c.d2 then
     (c.vres:ℚ)*(ug0 c.d1 (2*K0-1) c.d2 (2*K0-2):ℚ) +
     2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ)*((k0-K0:ℕ):ℚ) else 0) <=
     (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
    split_ifs with hr
    ·have hre:ug0 c.d1 (2*K0-1) c.d2 (2*K0-2)+2*(c.d1+c.d2)*(k0-K0) <=
       ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):=by
      unfold ug0
      have hd1ne:c.d1≠0:=by omega
      have hd2ne:c.d2≠0:=by omega
      simp only[hd1ne,hd2ne,↓reduceIte]
      have hza:c.d1-(2*K0-1)=0:=by dsimp[K0];omega
      have hzb:c.d2-(2*K0-2)=0:=by dsimp[K0];omega
      have hzc:c.d1-(2*k0-1)=0:=by dsimp[K0] at hgt;omega
      have hzd:c.d2-(2*k0-2)=0:=by dsimp[K0] at hgt;omega
      rw[hza,hzb,hzc,hzd,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
      have hK1:c.d1<=2*K0-2:=by dsimp[K0];omega
      have hK2:c.d2<=2*K0-2:=by dsimp[K0];omega
      have hk1:c.d1<=2*k0-2:=by omega
      have hk2:c.d2<=2*k0-2:=by omega
      have hle1:c.d1*c.d2<=c.d2*(2*K0-1)+c.d1*(2*K0-2):=by nlinarith only[hK1,hK2]
      have hle2:c.d1*c.d2<=c.d2*(2*k0-1)+c.d1*(2*k0-2):=by nlinarith only[hk1,hk2]
      have hK0_le:K0<=k0:=hgt
      zify [hle1,hle2,hK0_le,show 1<=2*K0 by dsimp[K0];omega,
       show 1<=2*k0 by dsimp[K0] at hgt;omega,
       show 2<=2*K0 by dsimp[K0];omega,show 2<=2*k0 by dsimp[K0] at hgt;omega]
      ring_nf;linarith
     have hreQ:(ug0 c.d1 (2*K0-1) c.d2 (2*K0-2):ℚ) +
       2*((c.d1:ℚ)+(c.d2:ℚ))*((k0-K0:ℕ):ℚ) <=
       (ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ):=by exact_mod_cast hre
     have hm:=mul_le_mul_of_nonneg_left hreQ (show (0:ℚ)<=(c.vres:ℚ) by positivity)
     linarith only[hm]
    ·exact le_rfl
   have hstep_nn:(0:ℚ)<=((k0-K0:ℕ):ℚ):=by positivity
   have hvx_nn:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have hvlc1_nn:(0:ℚ)<=(c.vlc1:ℚ):=by positivity
   have hvlc2_nn:(0:ℚ)<=(c.vlc2:ℚ):=by positivity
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
  (if 1<=c.d1/\2<=c.d2 then
   (c.vres:ℚ)*((((c.d2:ℚ)*(x-1)+(c.d1:ℚ)*(x-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
    ((c.d2:ℚ)+2*(c.d1:ℚ)))/(N:ℚ))
   else 0)
 have hsum_all:(c.vx:ℚ)*((∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ))<=L cVal:=by
  have hpt_i: ∀ i:Idx,
    (c.vx:ℚ)*rankDiffQ 2 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0) <=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vf1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) +
    (c.vf2:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-2:ℕ):ℚ)) +
    (c.vlc1:ℚ)*((2*k i-1-c.d1:ℕ):ℚ)+(c.vlc2:ℚ)*((2*k i-2-c.d2:ℕ):ℚ) +
    (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ) else 0):=
   fun i=>hpt_all (k i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have hsum:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>hpt_i i
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,hcardIdx] at hsum
  have hAz_sum:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by simp[Finset.sum_ite_mem]
  have hf1_sum:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-1:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have hf2_sum:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-2:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-2:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[hAz_sum,hf1_sum,hf2_sum] at hsum
  have hAzQ:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast hAz
  have hres_sum:(∑ i:Idx,if 1<=c.d1/\2<=c.d2 then
     (c.vres:ℚ)*(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ) else 0) <=
    (if 1<=c.d1/\2<=c.d2 then
     (c.vres:ℚ)*(((c.d2:ℚ)*(cVal-1)+(c.d1:ℚ)*(cVal-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
      ((c.d2:ℚ)+2*(c.d1:ℚ))) else 0):=by
   split_ifs with hr
   ·rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hres hr) (by positivity)
   ·simp
  have hcomb:(c.vx:ℚ)*(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))<=(N:ℚ)*L cVal:=by
   have hNL:(N:ℚ)*L cVal =
     (N:ℚ)*((c.unNum:ℚ)/(mDen:ℚ))-(c.ua:ℚ)*(A:ℚ) +
     (c.vf1:ℚ)*((cVal-1)*(wY:ℚ)+1) +
     (c.vf2:ℚ)*((cVal-2)*(wY:ℚ)+2) +
     (c.vlc1:ℚ)*((cVal-1-(c.d1:ℚ))*(wY:ℚ)+1) +
     (c.vlc2:ℚ)*((cVal-2-(c.d2:ℚ))*(wY:ℚ)+2) +
     (if 1<=c.d1/\2<=c.d2 then
      (c.vres:ℚ)*(((c.d2:ℚ)*(cVal-1)+(c.d1:ℚ)*(cVal-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
       ((c.d2:ℚ)+2*(c.d1:ℚ))) else 0):=by
    dsimp only[L];split_ifs<;>(field_simp[hNQ.ne'];try ring)
   rw[hNL]
   have h1:=mul_le_mul_of_nonneg_left hAzQ (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left hf1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left hf2 (show (0:ℚ)<=(c.vf2:ℚ) by positivity)
   have h4:=mul_le_mul_of_nonneg_left hlc1 (show (0:ℚ)<=(c.vlc1:ℚ) by positivity)
   have h5:=mul_le_mul_of_nonneg_left hlc2 (show (0:ℚ)<=(c.vlc2:ℚ) by positivity)
   linarith
  rw[<- mul_div_assoc,div_le_iff₀' hNQ]
  exact hcomb
 have hL_affine: ∀ (x y t:ℚ),L ((1-t)*x+t*y)=(1-t)*L x+t*L y:=by
  intro x y t;dsimp only[L];split_ifs<;>ring
 set t:ℚ:=(cVal-(c.cLoNum:ℚ)/(c.cLoDen:ℚ)) /
   ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)-(c.cLoNum:ℚ)/(c.cLoDen:ℚ))
 have ht0:0<=t:=div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hcltQ).le
 have ht1:t<=1:=(div_le_one (sub_pos.mpr hcltQ)).mpr (sub_le_sub_right hhi _)
 have hcVal_eq:cVal=(1-t)*((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=
  uA3J hcltQ
 have hL_ep: ∀ (cNum cDen:ℕ) (hcD:0<cDen),VUf c cNum cDen=true->
   (c.m=0->L ((cNum:ℚ)/(cDen:ℚ))<0)/\
   (0<c.m->L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by
  intro cNum cDen hcD hep
  have hcDQ:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast hcD
  have hwYQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  unfold VUf at hep;dsimp only at hep
  set linZ:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*(cDen:ℤ) +
   (c.vf1:ℤ)*(((cNum:ℤ)-(cDen:ℤ))*(wY:ℤ)+(cDen:ℤ)) +
   (c.vf2:ℤ)*(((cNum:ℤ)-2*(cDen:ℤ))*(wY:ℤ)+2*(cDen:ℤ)) +
   (c.vlc1:ℤ)*(((cNum:ℤ)-(1+(c.d1:ℤ))*(cDen:ℤ))*(wY:ℤ)+(cDen:ℤ)) +
   (c.vlc2:ℤ)*(((cNum:ℤ)-(2+(c.d2:ℤ))*(cDen:ℤ))*(wY:ℤ)+2*(cDen:ℤ)) +
   if 1<=c.d1/\2<=c.d2 then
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
      (c.vx:ℚ)*(wqv 2 c.m c.s cNum cDen:ℚ)) /
     ((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ)):=by
    rw[hL_eq,<- hv,hvD_eq];field_simp[hNQ.ne',hmDenQ.ne',hcDQ.ne',hwYQ.ne']
   rw[hsub_eq]
   have hDpos:(0:ℚ)<(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) = -((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ hDpos hδDQ]
   have hQ:(((c.unNum:ℤ)*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
     (c.vx:ℤ)*wqv 2 c.m c.s cNum cDen:ℚ)*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ))):=by
    have hZ':((c.unNum*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
      (c.vx:ℤ)*wqv 2 c.m c.s cNum cDen)*(c.δDen:ℤ) <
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
  have h0le:(0:ℚ)<=L cVal:=by simpa [hvx0] using hsum_all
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
    rw[<- hL_affine,<- hcVal_eq]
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
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def Fw0:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,8,11,12,1,97784829,12705779,913429484,10000000000,35260000007168,(4140919286765/0x7a801cd30000000),⟨78125000,8680556,8680556,0,36349826,4446844421,0,0⟩⟩
private theorem uBGm:Valid Fw0/\Priced Fw0:=
  ub9 Fw0 (by decide +kernel) (ub8 Fw0 ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQn:Covers 10 8 11 12 1 (12582898/1048575) (1626339697/134217600):=
  wce Fw0 uBGm.1 uBGm.2
noncomputable def Fq0:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,8,11,12,1,97539067,12828660,913429484,10000000000,35260000007168,(435424913101/0xce510820000000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBGn:Valid Fq0/\Priced Fq0:=
  ub9 Fq0 (by decide +kernel) (ub8 Fq0 ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQo:Covers 10 8 11 12 1 (1626339697/134217600) (783/64):=
  wce Fq0 uBGn.1 uBGn.2
theorem uDQm:Covers 10 8 11 12 1 (12582898/1048575) (783/64):=(join uDQn uDQo)
noncomputable def FRs:Plan:=⟨(783/64),(12649/1024),2,10,10,8,11,12,1,97291259,12952564,910014791,10000000000,35244444486656,(687203195155/91605088270811136),⟨14467593,0,4822531,0,26101948,31888985,0,482253⟩⟩
private theorem uBGo:Valid FRs/\Priced FRs:=
  ub9 FRs (by decide +kernel) (ub8 FRs ⟨0,0,31888984,0,26101948⟩ ⟨4822531,0,27066453,0,26101948⟩ (by decide +kernel))
theorem uDQq:Covers 10 8 11 12 1 (783/64) (12649/1024):=
  wce FRs uBGo.1 uBGo.2
noncomputable def VaW:Plan:=⟨(12649/1024),(6385/512),2,10,10,8,11,12,1,97043451,13076468,910014791,10000000000,35244444486656,(98068885397/0x2e7e0c86000000),⟨14467593,0,4822531,0,26101948,31888985,0,482253⟩⟩
private theorem uBGp:Valid VaW/\Priced VaW:=
  ub9 VaW (by decide +kernel) (ub8 VaW ⟨0,0,31888984,0,26101948⟩ ⟨4822531,0,27066453,0,26101948⟩ (by decide +kernel))
theorem uDQr:Covers 10 8 11 12 1 (12649/1024) (6385/512):=
  wce VaW uBGp.1 uBGp.2
theorem uDQp:Covers 10 8 11 12 1 (783/64) (6385/512):=(join uDQq uDQr)
noncomputable def FVL:Plan:=⟨(6385/512),(25/2),2,10,10,8,11,12,1,96982011,13107188,910014791,10000000000,35244444486656,(686303438099/91605088270811136),⟨14467593,0,4822531,0,26101948,31888985,0,482253⟩⟩
private theorem uBGq:Valid FVL/\Priced FVL:=
  ub9 FVL (by decide +kernel) (ub8 FVL ⟨0,0,31888984,0,26101948⟩ ⟨4822531,0,27066453,0,26101948⟩ (by decide +kernel))
theorem uDQs:Covers 10 8 11 12 1 (6385/512) (25/2):=
  wce FVL uBGq.1 uBGq.2
theorem uBiM:Covers 10 8 11 12 1 (12582898/1048575) (25/2):=(join uDQm (join uDQp uDQs))
noncomputable def FRu:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,10,11,12,1,97784829,12705779,913429484,10000000000,35240999995392,(4140919286765/0x7a801cd30000000),⟨3472222,0,3472222,0,26204427,4447712476,0,434028⟩⟩
private theorem uBGr:Valid FRu/\Priced FRu:=
  ub9 FRu (by decide +kernel) (ub8 FRu ⟨0,0,31412763,0,26204427⟩ ⟨3472222,0,27940541,0,26204427⟩ (by decide +kernel))
theorem uDQu:Covers 10 10 11 12 1 (12582898/1048575) (1626339697/134217600):=
  wce FRu uBGr.1 uBGr.2
noncomputable def Fi7:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,10,11,12,1,97539067,12828660,913429484,10000000000,35240999995392,(435424913101/0xce510820000000),⟨3472222,0,3472222,0,26204427,31412760,0,434028⟩⟩
private theorem uBGs:Valid Fi7/\Priced Fi7:=
  ub9 Fi7 (by decide +kernel) (ub8 Fi7 ⟨0,0,31412760,0,26204424⟩ ⟨3472222,0,27940541,0,26204427⟩ (by decide +kernel))
theorem uDQv:Covers 10 10 11 12 1 (1626339697/134217600) (783/64):=
  wce Fi7 uBGs.1 uBGs.2
theorem uDQt:Covers 10 10 11 12 1 (12582898/1048575) (783/64):=(join uDQu uDQv)
noncomputable def FwW:Plan:=⟨(783/64),(12649/1024),2,10,10,10,11,12,1,97291259,12952564,910014791,10000000000,35240999995392,(687203195155/91605088270811136),⟨3472222,0,3472222,0,26204427,31412760,0,434028⟩⟩
private theorem uBGt:Valid FwW/\Priced FwW:=
  ub9 FwW (by decide +kernel) (ub8 FwW ⟨0,0,31412760,0,26204424⟩ ⟨3472222,0,27940541,0,26204427⟩ (by decide +kernel))
theorem uDQx:Covers 10 10 11 12 1 (783/64) (12649/1024):=
  wce FwW uBGt.1 uBGt.2
noncomputable def FQX:Plan:=⟨(12649/1024),(6385/512),2,10,10,10,11,12,1,97043451,13076468,910014791,10000000000,35240999995392,(98068885397/0x2e7e0c86000000),⟨3472222,0,3472222,0,26204427,31412760,0,434028⟩⟩
private theorem uBGu:Valid FQX/\Priced FQX:=
  ub9 FQX (by decide +kernel) (ub8 FQX ⟨0,0,31412760,0,26204424⟩ ⟨3472222,0,27940541,0,26204427⟩ (by decide +kernel))
theorem uDQy:Covers 10 10 11 12 1 (12649/1024) (6385/512):=
  wce FQX uBGu.1 uBGu.2
theorem uDQw:Covers 10 10 11 12 1 (783/64) (6385/512):=(join uDQx uDQy)
noncomputable def VrF:Plan:=⟨(6385/512),(25/2),2,10,10,10,11,12,1,96982011,13107188,910014791,10000000000,35240999995392,(686303438099/91605088270811136),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBGv:Valid VrF/\Priced VrF:=
  ub9 VrF (by decide +kernel) (ub8 VrF ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDQz:Covers 10 10 11 12 1 (6385/512) (25/2):=
  wce VrF uBGv.1 uBGv.2
theorem uBiN:Covers 10 10 11 12 1 (12582898/1048575) (25/2):=(join uDQt (join uDQw uDQz))
noncomputable def Fjm:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,6,8,10,1,102030329,10583029,941698119,10000000000,35239374998848,(2838405407807/0x5431c26a8000000),⟨2995334201,426974826,429144965,0,25531046,3255208,27701185,542535⟩⟩
private theorem uBGw:Valid Fjm/\Priced Fjm:=
  ub9 Fjm (by decide +kernel) (ub8 Fjm ⟨0,0,3255208,27701185,25531043⟩ ⟨429144965,0,3255208,25531049,25531046⟩ (by decide +kernel))
theorem uDQ1:Covers 8 6 8 10 1 (10485748/1048575) (10837021601/1073740800):=
  wce Fjm uBGw.1 uBGw.2
noncomputable def VwH:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,6,8,10,1,101835767,10680310,941698119,10000000000,35239374998848,(708971481797/94794436495540224),⟨2995334201,426974826,429144965,0,25531046,3255208,27701185,542535⟩⟩
private theorem uBGx:Valid VwH/\Priced VwH:=
  ub9 VwH (by decide +kernel) (ub8 VwH ⟨0,0,3255208,27701185,25531043⟩ ⟨429144965,0,3255208,25531049,25531046⟩ (by decide +kernel))
theorem uDQ2:Covers 8 6 8 10 1 (10837021601/1073740800) (5215/512):=
  wce VwH uBGx.1 uBGx.2
theorem uDQ0:Covers 8 6 8 10 1 (10485748/1048575) (5215/512):=(join uDQ1 uDQ2)
noncomputable def VAd:Plan:=⟨(5215/512),(5263/512),2,10,8,6,8,10,1,101639159,10778614,938069221,10000000000,35239374998848,(33126852475/0xfb9c1a0680000),⟨2995334201,426974826,429144965,0,25531046,3255208,27701185,542535⟩⟩
private theorem uBGy:Valid VAd/\Priced VAd:=
  ub9 VAd (by decide +kernel) (ub8 VAd ⟨0,0,3255208,27701185,25531043⟩ ⟨429144965,0,3255208,25531049,25531046⟩ (by decide +kernel))
theorem uDQ4:Covers 8 6 8 10 1 (5215/512) (5263/512):=
  wce VAd uBGy.1 uBGy.2
noncomputable def Vi3:Plan:=⟨(5263/512),(5311/512),2,10,8,6,8,10,1,101442551,10876918,938069221,10000000000,35238124999360,(33097619323/0xfb9c1a0680000),⟨2988823785,426974826,426974826,0,25531046,5425347,25531046,542535⟩⟩
private theorem uBGz:Valid Vi3/\Priced Vi3:=
  ub9 Vi3 (by decide +kernel) (ub8 Vi3 ⟨0,0,5425347,25531046,25531043⟩ ⟨426974826,0,5425347,25531046,25531043⟩ (by decide +kernel))
theorem uDQ5:Covers 8 6 8 10 1 (5263/512) (5311/512):=
  wce Vi3 uBGz.1 uBGz.2
theorem uDQ3:Covers 8 6 8 10 1 (5215/512) (5311/512):=(join uDQ4 uDQ5)
noncomputable def Fsr:Plan:=⟨(5311/512),(21/2),2,10,8,6,8,10,1,101176311,11010038,938069221,10000000000,35205138885376,(33058032763/0xfb9c1a0680000),⟨2851683063,407383295,407383295,0,0,20495756,0,2049576⟩⟩
private theorem uBG0:Valid Fsr/\Priced Fsr:=
  ub9 Fsr (by decide +kernel) (ub8 Fsr ⟨0,0,20495756,0,0⟩ ⟨407383295,0,20495756,0,0⟩ (by decide +kernel))
theorem uDQ6:Covers 8 6 8 10 1 (5311/512) (21/2):=
  wce Fsr uBG0.1 uBG0.2
theorem uBiO:Covers 8 6 8 10 1 (10485748/1048575) (21/2):=(join uDQ0 (join uDQ3 uDQ6))
noncomputable def FxJ:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,6,9,10,1,102030329,10583029,941698119,10000000000,35241249998080,(2838405407807/0x5431c26a8000000),⟨2993706597,425347222,430772569,0,25531046,4363482692,0,542535⟩⟩
private theorem uBG1:Valid FxJ/\Priced FxJ:=
  ub9 FxJ (by decide +kernel) (ub8 FxJ ⟨0,0,30956396,0,25531046⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDQ8:Covers 8 6 9 10 1 (10485748/1048575) (10837021601/1073740800):=
  wce FxJ uBG1.1 uBG1.2
noncomputable def FEn:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,6,9,10,1,101835767,10680310,941698119,10000000000,35241249998080,(708971481797/94794436495540224),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBG2:Valid FEn/\Priced FEn:=
  ub9 FEn (by decide +kernel) (ub8 FEn ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDQ9:Covers 8 6 9 10 1 (10837021601/1073740800) (5215/512):=
  wce FEn uBG2.1 uBG2.2
theorem uDQ7:Covers 8 6 9 10 1 (10485748/1048575) (5215/512):=(join uDQ8 uDQ9)
noncomputable def Vih:Plan:=⟨(5215/512),(5263/512),2,10,8,6,9,10,1,101639159,10778614,938069221,10000000000,35241249998080,(33126852475/0xfb9c1a0680000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBG3:Valid Vih/\Priced Vih:=
  ub9 Vih (by decide +kernel) (ub8 Vih ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDRB:Covers 8 6 9 10 1 (5215/512) (5263/512):=
  wce Vih uBG3.1 uBG3.2
noncomputable def Ff0:Plan:=⟨(5263/512),(5311/512),2,10,8,6,9,10,1,101442551,10876918,938069221,10000000000,35241249998080,(33097619323/0xfb9c1a0680000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBG4:Valid Ff0/\Priced Ff0:=
  ub9 Ff0 (by decide +kernel) (ub8 Ff0 ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDRC:Covers 8 6 9 10 1 (5263/512) (5311/512):=
  wce Ff0 uBG4.1 uBG4.2
theorem uDRA:Covers 8 6 9 10 1 (5215/512) (5311/512):=(join uDRB uDRC)
noncomputable def FRv:Plan:=⟨(5311/512),(1051/100),2,10,8,6,9,10,1,101155339,11020524,934468185,10000000000,35241249998080,(3777704513/503928468799488),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBG5:Valid FRv/\Priced FRv:=
  ub9 FRv (by decide +kernel) (ub8 FRv ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDRD:Covers 8 6 9 10 1 (5311/512) (1051/100):=
  wce FRv uBG5.1 uBG5.2
theorem uBiP:Covers 8 6 9 10 1 (10485748/1048575) (1051/100):=(join uDQ7 (join uDRA uDRD))
noncomputable def Vhw:Plan:=⟨(6291448/1048575),(6527378351/1073740800),2,5,4,4,5,6,0,80911201,6374393,1312285828,10000000000,19162000027136,(1112885637377/0x57fee1148000000),⟨255208333,0,255208333,0,614390432,3461827344,0,42534722⟩⟩
private theorem uBG6:Valid Vhw/\Priced Vhw:=
  ub9 Vhw (by decide +kernel) (ub8 Vhw ⟨0,0,869598764,0,614390432⟩ ⟨255208333,0,614390431,0,614390432⟩ (by decide +kernel))
theorem uDRF:Covers 4 4 5 6 0 (6291448/1048575) (6527378351/1073740800):=
  wce Vhw uBG6.1 uBG6.2
noncomputable def VgX:Plan:=⟨(6527378351/1073740800),(3153/512),2,5,4,4,5,6,0,80745311,6457338,1305249439,10000000000,19162000027136,(1482504166931/0x74b2c9ee8000000),⟨255208333,0,255208333,0,614390432,869598765,0,42534722⟩⟩
private theorem uBG7:Valid VgX/\Priced VgX:=
  ub9 VgX (by decide +kernel) (ub8 VgX ⟨0,0,869598764,0,614390432⟩ ⟨255208333,0,614390431,0,614390432⟩ (by decide +kernel))
theorem uDRG:Covers 4 4 5 6 0 (6527378351/1073740800) (3153/512):=
  wce VgX uBG7.1 uBG7.2
theorem uDRE:Covers 4 4 5 6 0 (6291448/1048575) (3153/512):=(join uDRF uDRG)
noncomputable def VjF:Plan:=⟨(3153/512),(3187/512),2,5,4,4,5,6,0,80606047,6526970,1305249439,10000000000,19162000027136,(1108018927643/0x57861772e000000),⟨255208333,0,255208333,0,614390432,869598765,0,42534722⟩⟩
private theorem uBG9:Valid VjF/\Priced VjF:=
  ub9 VjF (by decide +kernel) (ub8 VjF ⟨0,0,869598764,0,614390432⟩ ⟨255208333,0,614390431,0,614390432⟩ (by decide +kernel))
theorem uDRJ:Covers 4 4 5 6 0 (3153/512) (3187/512):=
  wce VjF uBG9.1 uBG9.2
noncomputable def VsO:Plan:=⟨(3187/512),(3221/512),2,5,4,4,5,6,0,80466783,6596602,1305249439,10000000000,19162000027136,(1107194693659/0x57861772e000000),⟨255208333,0,255208333,0,614390432,869598765,0,42534722⟩⟩
private theorem uBHA:Valid VsO/\Priced VsO:=
  ub9 VsO (by decide +kernel) (ub8 VsO ⟨0,0,869598764,0,614390432⟩ ⟨255208333,0,614390431,0,614390432⟩ (by decide +kernel))
theorem uDRK:Covers 4 4 5 6 0 (3187/512) (3221/512):=
  wce VsO uBHA.1 uBHA.2
theorem uDRI:Covers 4 4 5 6 0 (3153/512) (3221/512):=(join uDRJ uDRK)
noncomputable def Fiw:Plan:=⟨(3221/512),(6513/1024),2,10,4,4,5,6,0,109857775,6669306,999708318,10000000000,33562000000000,(62442260435/8386161194041344),⟨515625000,0,515625000,0,0,515625000,0,85937500⟩⟩
private theorem uBHB:Valid Fiw/\Priced Fiw:=
  ub9 Fiw (by decide +kernel) (ub8 Fiw ⟨0,0,515625000,0,0⟩ ⟨515625000,0,0,0,0⟩ (by decide +kernel))
theorem uDRM:Covers 4 4 5 6 0 (3221/512) (6513/1024):=
  wce Fiw uBHB.1 uBHB.2
noncomputable def FOG:Plan:=⟨(6513/1024),(823/128),2,10,4,4,5,6,0,109712367,6742010,999708318,10000000000,33562000000000,(187191151993/0x596181ed000000),⟨515625000,0,515625000,0,0,515625000,0,85937500⟩⟩
private theorem uBHC:Valid FOG/\Priced FOG:=
  ub9 FOG (by decide +kernel) (ub8 FOG ⟨0,0,515625000,0,0⟩ ⟨515625000,0,0,0,0⟩ (by decide +kernel))
theorem uDRN:Covers 4 4 5 6 0 (6513/1024) (823/128):=
  wce FOG uBHC.1 uBHC.2
theorem uDRL:Covers 4 4 5 6 0 (3221/512) (823/128):=(join uDRM uDRN)
noncomputable def Frj:Plan:=⟨(823/128),(3331/512),2,10,4,4,5,6,0,109552623,6821882,995619529,10000000000,33562000000000,(6033617767/808244704444416),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem uBHD:Valid Frj/\Priced Frj:=
  ub9 Frj (by decide +kernel) (ub8 Frj ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem uDRP:Covers 4 4 5 6 0 (823/128) (3331/512):=
  wce Frj uBHD.1 uBHD.2
noncomputable def FyP:Plan:=⟨(3331/512),(1685/256),2,10,4,4,5,6,0,109392879,6901754,995619529,10000000000,33562000000000,(186893149561/0x5903ec2d800000),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem uBHE:Valid FyP/\Priced FyP:=
  ub9 FyP (by decide +kernel) (ub8 FyP ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem uDRQ:Covers 4 4 5 6 0 (3331/512) (1685/256):=
  wce FyP uBHE.1 uBHE.2
theorem uDRO:Covers 4 4 5 6 0 (823/128) (1685/256):=(join uDRP uDRQ)
noncomputable def FhH:Plan:=⟨(1685/256),(6825/1024),2,10,4,4,5,6,0,109218799,6988794,995619529,10000000000,33562000000000,(62243592147/8351861945925632),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem uBHF:Valid FhH/\Priced FhH:=
  ub9 FhH (by decide +kernel) (ub8 FhH ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem uDRS:Covers 4 4 5 6 0 (1685/256) (6825/1024):=
  wce FhH uBHF.1 uBHF.2
noncomputable def Fxb:Plan:=⟨(6825/1024),(3455/512),2,10,4,4,5,6,0,109044719,7075834,995619529,10000000000,33562000000000,(496258502665/0xed5fcb24000000),⟨0,0,0,0,0,515625000,0,85937500⟩⟩
private theorem uBHG:Valid Fxb/\Priced Fxb:=
  ub9 Fxb (by decide +kernel) (ub8 Fxb ⟨0,0,515625000,0,0⟩ ⟨0,0,515625000,0,0⟩ (by decide +kernel))
theorem uDRT:Covers 4 4 5 6 0 (6825/1024) (3455/512):=
  wce Fxb uBHG.1 uBHG.2
theorem uDRR:Covers 4 4 5 6 0 (1685/256) (3455/512):=(join uDRS uDRT)
noncomputable def Vx5:Plan:=⟨(3455/512),(7019/1024),1,10,4,4,5,6,0,89854423,7187450,1161952278,10000000000,22774000000768,(1686563611205/0x67e2fa210000000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHH:Valid Vx5/\Priced Vx5:=
  ub9 Vx5 (by decide +kernel) (ub8 Vx5 ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRV:Covers 4 4 5 6 0 (3455/512) (7019/1024):=
  wce Vx5 uBHH.1 uBHH.2
noncomputable def Fsx:Plan:=⟨(7019/1024),(891/128),1,10,4,4,5,6,0,89742807,7299066,1161952278,10000000000,22774000000768,(1685458333765/0x67e2fa210000000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHI:Valid Fsx/\Priced Fsx:=
  ub9 Fsx (by decide +kernel) (ub8 Fsx ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRW:Covers 4 4 5 6 0 (7019/1024) (891/128):=
  wce Fsx uBHI.1 uBHI.2
theorem uDRU:Covers 4 4 5 6 0 (3455/512) (891/128):=(join uDRV uDRW)
noncomputable def FfS:Plan:=⟨(891/128),(1821/256),1,10,4,4,5,6,0,89583064,7458809,1156432311,10000000000,22774000000768,(2525814718975/0x9b16f3dbc000000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHJ:Valid FfS/\Priced FfS:=
  ub9 FfS (by decide +kernel) (ub8 FfS ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRY:Covers 4 4 5 6 0 (891/128) (1821/256):=
  wce FfS uBHJ.1 uBHJ.2
noncomputable def Vxl:Plan:=⟨(1821/256),(465/64),1,10,4,4,5,6,0,89423320,7618553,1150964542,10000000000,22774000000768,(2523441921535/0x9a5b3b4b8000000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHK:Valid Vxl/\Priced Vxl:=
  ub9 Vxl (by decide +kernel) (ub8 Vxl ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRZ:Covers 4 4 5 6 0 (1821/256) (465/64):=
  wce Vxl uBHK.1 uBHK.2
theorem uDRX:Covers 4 4 5 6 0 (891/128) (465/64):=(join uDRY uDRZ)
noncomputable def FHp:Plan:=⟨(465/64),(7657/1024),1,10,4,4,5,6,0,89201112,7840761,1145548235,10000000000,22774000000768,(38771404607/0x25d10d8c000000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHL:Valid FHp/\Priced FHp:=
  ub9 FHp (by decide +kernel) (ub8 FHp ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRb:Covers 4 4 5 6 0 (465/64) (7657/1024):=
  wce FHp uBHL.1 uBHL.2
noncomputable def Vhb:Plan:=⟨(7657/1024),(3937/512),1,10,4,4,5,6,0,88978904,8062969,1134867125,10000000000,22774000000768,(627359374091/0x260ca485d000000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHM:Valid Vhb/\Priced Vhb:=
  ub9 Vhb (by decide +kernel) (ub8 Vhb ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRc:Covers 4 4 5 6 0 (7657/1024) (3937/512):=
  wce Vhb uBHM.1 uBHM.2
theorem uDRa:Covers 4 4 5 6 0 (465/64) (3937/512):=(join uDRb uDRc)
noncomputable def Vvb:Plan:=⟨(3937/512),(4085/512),1,10,4,4,5,6,0,88675800,8366073,1129600917,10000000000,22774000000768,(626259788555/0x25df7143d000000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHN:Valid Vvb/\Priced Vvb:=
  ub9 Vvb (by decide +kernel) (ub8 Vvb ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRe:Covers 4 4 5 6 0 (3937/512) (4085/512):=
  wce Vvb uBHN.1 uBHN.2
noncomputable def FYG:Plan:=⟨(4085/512),(4233/512),1,10,4,4,5,6,0,88372697,8669176,1119213775,10000000000,22774000000768,(625160206421/0x258649f47000000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHO:Valid FYG/\Priced FYG:=
  ub9 FYG (by decide +kernel) (ub8 FYG ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRf:Covers 4 4 5 6 0 (4085/512) (4233/512):=
  wce FYG uBHO.1 uBHO.2
theorem uDRd:Covers 4 4 5 6 0 (3937/512) (4233/512):=(join uDRe uDRf)
noncomputable def FI4:Plan:=⟨(4233/512),(4427/512),1,10,4,4,5,6,0,87975385,9066488,1109015920,10000000000,22774000000768,(4975279411597/0x1297614780000000),⟨0,0,0,0,0,1083333333,0,180555556⟩⟩
private theorem uBHP:Valid FI4/\Priced FI4:=
  ub9 FI4 (by decide +kernel) (ub8 FI4 ⟨0,0,1083333333,0,0⟩ ⟨0,0,1083333333,0,0⟩ (by decide +kernel))
theorem uDRh:Covers 4 4 5 6 0 (4233/512) (4427/512):=
  wce FI4 uBHP.1 uBHP.2
noncomputable def FDS:Plan:=⟨(4427/512),(4621/512),1,10,4,4,5,6,0,87578074,9463799,1094062886,10000000000,23194000002816,(4964034320107/0x12573562b0000000),⟨0,0,0,0,0,901041667,0,150173611⟩⟩
private theorem uBHQ:Valid FDS/\Priced FDS:=
  ub9 FDS (by decide +kernel) (ub8 FDS ⟨0,0,901041666,0,0⟩ ⟨0,0,901041666,0,0⟩ (by decide +kernel))
theorem uDRi:Covers 4 4 5 6 0 (4427/512) (4621/512):=
  wce FDS uBHQ.1 uBHQ.2
theorem uDRg:Covers 4 4 5 6 0 (4233/512) (4621/512):=(join uDRh uDRi)
noncomputable def FZK:Plan:=⟨(4621/512),(151/16),1,10,4,4,5,6,0,87145946,9895927,1084316216,10000000000,23194000002816,(4951803801323/0x122d615fc0000000),⟨0,0,0,0,0,901041667,0,150173611⟩⟩
private theorem uBG8:Valid FZK/\Priced FZK:=
  ub9 FZK (by decide +kernel) (ub8 FZK ⟨0,0,901041666,0,0⟩ ⟨0,0,901041666,0,0⟩ (by decide +kernel))
theorem uDRH:Covers 4 4 5 6 0 (4621/512) (151/16):=
  wce FZK uBG8.1 uBG8.2
theorem uBiQ:Covers 4 4 5 6 0 (6291448/1048575) (151/16):=(join (join (join uDRE uDRI) (join uDRL (join uDRO uDRR))) (join (join uDRU (join uDRX uDRa)) (join uDRd (join uDRg uDRH))))
noncomputable def FIG:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,4,10,12,0,97784829,12705779,913429484,10000000000,35260000007168,(4140919286765/0x7a801cd30000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHR:Valid FIG/\Priced FIG:=
  ub9 FIG (by decide +kernel) (ub8 FIG ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRk:Covers 10 4 10 12 0 (12582898/1048575) (1626339697/134217600):=
  wce FIG uBHR.1 uBHR.2
noncomputable def Fwk:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,4,10,12,0,97539067,12828660,913429484,10000000000,35260000007168,(435424913101/0xce510820000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHS:Valid Fwk/\Priced Fwk:=
  ub9 Fwk (by decide +kernel) (ub8 Fwk ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRl:Covers 10 4 10 12 0 (1626339697/134217600) (783/64):=
  wce Fwk uBHS.1 uBHS.2
theorem uDRj:Covers 10 4 10 12 0 (12582898/1048575) (783/64):=(join uDRk uDRl)
noncomputable def VB3:Plan:=⟨(783/64),(12649/1024),2,10,10,4,10,12,0,97291259,12952564,910014791,10000000000,35260000007168,(687203195155/91605088270811136),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHT:Valid VB3/\Priced VB3:=
  ub9 VB3 (by decide +kernel) (ub8 VB3 ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRn:Covers 10 4 10 12 0 (783/64) (12649/1024):=
  wce VB3 uBHT.1 uBHT.2
noncomputable def VlF:Plan:=⟨(12649/1024),(6385/512),2,10,10,4,10,12,0,97043451,13076468,910014791,10000000000,35260000007168,(98068885397/0x2e7e0c86000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHU:Valid VlF/\Priced VlF:=
  ub9 VlF (by decide +kernel) (ub8 VlF ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRo:Covers 10 4 10 12 0 (12649/1024) (6385/512):=
  wce VlF uBHU.1 uBHU.2
theorem uDRm:Covers 10 4 10 12 0 (783/64) (6385/512):=(join uDRn uDRo)
noncomputable def FTl:Plan:=⟨(6385/512),(25/2),2,10,10,4,10,12,0,96982011,13107188,910014791,10000000000,35260000007168,(686303438099/91605088270811136),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHV:Valid FTl/\Priced FTl:=
  ub9 FTl (by decide +kernel) (ub8 FTl ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRp:Covers 10 4 10 12 0 (6385/512) (25/2):=
  wce FTl uBHV.1 uBHV.2
theorem uBiR:Covers 10 4 10 12 0 (12582898/1048575) (25/2):=(join uDRj (join uDRm uDRp))
noncomputable def Fv0:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,4,11,12,0,97784829,12705779,913429484,10000000000,35260000007168,(4140919286765/0x7a801cd30000000),⟨78125000,8680556,8680556,0,36349826,4446844421,0,0⟩⟩
private theorem uBHW:Valid Fv0/\Priced Fv0:=
  ub9 Fv0 (by decide +kernel) (ub8 Fv0 ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDRr:Covers 10 4 11 12 0 (12582898/1048575) (1626339697/134217600):=
  wce Fv0 uBHW.1 uBHW.2
noncomputable def VvW:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,4,11,12,0,97539067,12828660,913429484,10000000000,35260000007168,(435424913101/0xce510820000000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBHX:Valid VvW/\Priced VvW:=
  ub9 VvW (by decide +kernel) (ub8 VvW ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDRs:Covers 10 4 11 12 0 (1626339697/134217600) (783/64):=
  wce VvW uBHX.1 uBHX.2
theorem uDRq:Covers 10 4 11 12 0 (12582898/1048575) (783/64):=(join uDRr uDRs)
noncomputable def Vf4:Plan:=⟨(783/64),(12649/1024),2,10,10,4,11,12,0,97291259,12952564,910014791,10000000000,35260000007168,(687203195155/91605088270811136),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBHY:Valid Vf4/\Priced Vf4:=
  ub9 Vf4 (by decide +kernel) (ub8 Vf4 ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDRu:Covers 10 4 11 12 0 (783/64) (12649/1024):=
  wce Vf4 uBHY.1 uBHY.2
noncomputable def FvX:Plan:=⟨(12649/1024),(6385/512),2,10,10,4,11,12,0,97043451,13076468,910014791,10000000000,35260000007168,(98068885397/0x2e7e0c86000000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBHZ:Valid FvX/\Priced FvX:=
  ub9 FvX (by decide +kernel) (ub8 FvX ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDRv:Covers 10 4 11 12 0 (12649/1024) (6385/512):=
  wce FvX uBHZ.1 uBHZ.2
theorem uDRt:Covers 10 4 11 12 0 (783/64) (6385/512):=(join uDRu uDRv)
noncomputable def Fvu:Plan:=⟨(6385/512),(25/2),2,10,10,4,11,12,0,96982011,13107188,910014791,10000000000,35260000007168,(686303438099/91605088270811136),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBHa:Valid Fvu/\Priced Fvu:=
  ub9 Fvu (by decide +kernel) (ub8 Fvu ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDRw:Covers 10 4 11 12 0 (6385/512) (25/2):=
  wce Fvu uBHa.1 uBHa.2
theorem uBiS:Covers 10 4 11 12 0 (12582898/1048575) (25/2):=(join uDRq (join uDRt uDRw))
noncomputable def FRZ:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,4,9,12,0,97784829,12705779,913429484,10000000000,35260000007168,(4140919286765/0x7a801cd30000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHb:Valid FRZ/\Priced FRZ:=
  ub9 FRZ (by decide +kernel) (ub8 FRZ ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRy:Covers 10 4 9 12 0 (12582898/1048575) (1626339697/134217600):=
  wce FRZ uBHb.1 uBHb.2
noncomputable def Vh4:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,4,9,12,0,97539067,12828660,913429484,10000000000,35260000007168,(435424913101/0xce510820000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHc:Valid Vh4/\Priced Vh4:=
  ub9 Vh4 (by decide +kernel) (ub8 Vh4 ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDRz:Covers 10 4 9 12 0 (1626339697/134217600) (783/64):=
  wce Vh4 uBHc.1 uBHc.2
theorem uDRx:Covers 10 4 9 12 0 (12582898/1048575) (783/64):=(join uDRy uDRz)
noncomputable def FIU:Plan:=⟨(783/64),(12649/1024),2,10,10,4,9,12,0,97291259,12952564,910014791,10000000000,35260000007168,(687203195155/91605088270811136),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHd:Valid FIU/\Priced FIU:=
  ub9 FIU (by decide +kernel) (ub8 FIU ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDR1:Covers 10 4 9 12 0 (783/64) (12649/1024):=
  wce FIU uBHd.1 uBHd.2
noncomputable def Vvx:Plan:=⟨(12649/1024),(6385/512),2,10,10,4,9,12,0,97043451,13076468,910014791,10000000000,35260000007168,(98068885397/0x2e7e0c86000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHe:Valid Vvx/\Priced Vvx:=
  ub9 Vvx (by decide +kernel) (ub8 Vvx ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDR2:Covers 10 4 9 12 0 (12649/1024) (6385/512):=
  wce Vvx uBHe.1 uBHe.2
theorem uDR0:Covers 10 4 9 12 0 (783/64) (6385/512):=(join uDR1 uDR2)
noncomputable def Vty:Plan:=⟨(6385/512),(25/2),2,10,10,4,9,12,0,96982011,13107188,910014791,10000000000,35260000007168,(686303438099/91605088270811136),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHf:Valid Vty/\Priced Vty:=
  ub9 Vty (by decide +kernel) (ub8 Vty ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDR3:Covers 10 4 9 12 0 (6385/512) (25/2):=
  wce Vty uBHf.1 uBHf.2
theorem uBiT:Covers 10 4 9 12 0 (12582898/1048575) (25/2):=(join uDRx (join uDR0 uDR3))
noncomputable def FKC:Plan:=⟨(7340023/1048575),(71/10),2,10,4,4,6,7,0,108306621,7444883,987541473,10000000000,33670000000000,(1483377797321/0x2c2583e8c000000),⟨0,0,0,0,0,4444928419,546875000,78125000⟩⟩
private theorem uBHl:Valid FKC/\Priced FKC:=
  ub9 FKC (by decide +kernel) (ub8 FKC ⟨0,0,0,546875000,0⟩ ⟨0,0,0,546875000,0⟩ (by decide +kernel))
theorem uDSB:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=
  wce FKC uBHl.1 uBHl.2
theorem uBiW:Covers 4 4 6 7 0 (7340023/1048575) (71/10):=uDSB
noncomputable def Vmf:Plan:=⟨(11534323/1048575),(5956954063/536870400),2,10,8,6,10,11,0,99927035,11634676,927348421,10000000000,35245588234560,(0xf460777fe7/0x1f177eced000000),⟨22467320,0,5616830,0,26304714,4619145821,0,510621⟩⟩
private theorem uBHm:Valid Vmf/\Priced Vmf:=
  ub9 Vmf (by decide +kernel) (ub8 Vmf ⟨0,0,31921545,0,26304714⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDSD:Covers 8 6 10 11 0 (11534323/1048575) (5956954063/536870400):=
  wce Vmf uBHm.1 uBHm.2
noncomputable def Vz7:Plan:=⟨(5956954063/536870400),(2865/256),2,10,8,6,10,11,0,99726329,11735029,927348421,10000000000,35245588234560,(0xf428c76b89/0x1f177eced000000),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private theorem uBHn:Valid Vz7/\Priced Vz7:=
  ub9 Vz7 (by decide +kernel) (ub8 Vz7 ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDSE:Covers 8 6 10 11 0 (5956954063/536870400) (2865/256):=
  wce Vz7 uBHn.1 uBHn.2
theorem uDSC:Covers 8 6 10 11 0 (11534323/1048575) (2865/256):=(join uDSD uDSE)
noncomputable def Vy9:Plan:=⟨(2865/256),(2891/256),2,10,8,6,10,11,0,99513337,11841525,923829069,10000000000,35245588234560,(0xf3625f115f/0x1ef949db5000000),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private theorem uBHo:Valid Vy9/\Priced Vy9:=
  ub9 Vy9 (by decide +kernel) (ub8 Vy9 ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDSG:Covers 8 6 10 11 0 (2865/256) (2891/256):=
  wce Vy9 uBHo.1 uBHo.2
noncomputable def FmJ:Plan:=⟨(2891/256),(2917/256),2,10,8,6,10,11,0,99300345,11948021,923829069,10000000000,35245588234560,(38679867405/5166426612563968),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private theorem uBHp:Valid FmJ/\Priced FmJ:=
  ub9 FmJ (by decide +kernel) (ub8 FmJ ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDSH:Covers 8 6 10 11 0 (2891/256) (2917/256):=
  wce FmJ uBHp.1 uBHp.2
theorem uDSF:Covers 8 6 10 11 0 (2865/256) (2917/256):=(join uDSG uDSH)
noncomputable def Vvh:Plan:=⟨(2917/256),(577/50),2,10,8,6,10,11,0,98995275,12100556,920336329,10000000000,35245588234560,(347655201935/0xa491a75b000000),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private theorem uBHq:Valid Vvh/\Priced Vvh:=
  ub9 Vvh (by decide +kernel) (ub8 Vvh ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDSI:Covers 8 6 10 11 0 (2917/256) (577/50):=
  wce Vvh uBHq.1 uBHq.2
theorem uBiX:Covers 8 6 10 11 0 (11534323/1048575) (577/50):=(join uDSC (join uDSF uDSI))
noncomputable def VBP:Plan:=⟨(13631473/1048575),(66/5),2,10,10,8,12,13,0,95514007,13841190,899922197,10000000000,35260000007744,(2722523965931/0x5075959f8000000),⟨78125000,8680556,8680556,0,37522401,4265892015,0,0⟩⟩
private theorem uBHr:Valid VBP/\Priced VBP:=
  ub9 VBP (by decide +kernel) (ub8 VBP ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDSJ:Covers 10 8 12 13 0 (13631473/1048575) (66/5):=
  wce VBP uBHr.1 uBHr.2
theorem uBiY:Covers 10 8 12 13 0 (13631473/1048575) (66/5):=uDSJ
noncomputable def FWg:Plan:=⟨(25/2),(1261/100),2,10,10,10,11,12,1,96751325,13222531,906625534,10000000000,35240999995392,(342816128591/0xa21e05fa000000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBHs:Valid FWg/\Priced FWg:=
  ub9 FWg (by decide +kernel) (ub8 FWg ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDSK:Covers 10 10 11 12 1 (25/2) (1261/100):=
  wce FWg uBHs.1 uBHs.2
theorem uBiZ:Covers 10 10 11 12 1 (25/2) (1261/100):=uDSK
noncomputable def VDK:Plan:=⟨(12582898/1048575),(601/50),2,10,10,6,9,12,0,97988643,12603872,913429484,10000000000,35260000007168,(8289107701747/0xf50039a60000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBHt:Valid VDK/\Priced VDK:=
  ub9 VDK (by decide +kernel) (ub8 VDK ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDSL:Covers 10 6 9 12 0 (12582898/1048575) (601/50):=
  wce VDK uBHt.1 uBHt.2
theorem uBia:Covers 10 6 9 12 0 (12582898/1048575) (601/50):=uDSL
noncomputable def VjM:Plan:=⟨(8388598/1048575),(202/25),2,10,6,2,7,8,0,106251415,8472486,971772335,10000000000,34750000004032,(8768228451523/0x104a64f938000000),⟨3537326389,316840278,750868056,0,0,4278478820,0,54253472⟩⟩
private theorem uBHu:Valid VjM/\Priced VjM:=
  ub9 VjM (by decide +kernel) (ub8 VjM ⟨0,0,434027776,0,0⟩ ⟨750868054,0,0,0,0⟩ (by decide +kernel))
theorem uDSM:Covers 6 2 7 8 0 (8388598/1048575) (202/25):=
  wce VjM uBHu.1 uBHu.2
theorem uBib:Covers 6 2 7 8 0 (8388598/1048575) (202/25):=uDSM
noncomputable def FwX:Plan:=⟨(1051/100),(263/25),2,10,8,6,9,10,1,101134369,11031009,934468185,10000000000,35241249998080,(52882874419/7054998563192832),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBHv:Valid FwX/\Priced FwX:=
  ub9 FwX (by decide +kernel) (ub8 FwX ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDSN:Covers 8 6 9 10 1 (1051/100) (263/25):=
  wce FwX uBHv.1 uBHv.2
theorem uBic:Covers 8 6 9 10 1 (10510/1000) (263/25):=by rw[show (10510:ℚ)/1000=1051/100 by norm_num];exact uDSN
noncomputable def FUx:Plan:=⟨(66/5),(1321/100),2,10,10,8,12,13,0,95493035,13851676,899922197,10000000000,35260000007744,(2722285409431/0x5075959f8000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBHw:Valid FUx/\Priced FUx:=
  ub9 FUx (by decide +kernel) (ub8 FUx ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDSO:Covers 10 8 12 13 0 (66/5) (1321/100):=
  wce FUx uBHw.1 uBHw.2
theorem uBid:Covers 10 8 12 13 0 (13200/1000) (1321/100):=by rw[show (13200:ℚ)/1000=66/5 by norm_num];exact uDSO
noncomputable def Fxi:Plan:=⟨(8388598/1048575),(403/50),2,10,6,2,6,8,0,106293357,8451515,971772335,10000000000,34750000004032,(365416543367/0xadc4350d000000),⟨3537326389,316840278,750868056,0,0,0,434027778,54253472⟩⟩
private theorem uBHx:Valid Fxi/\Priced Fxi:=
  ub9 Fxi (by decide +kernel) (ub8 Fxi ⟨0,0,0,434027776,0⟩ ⟨750868054,0,0,0,0⟩ (by decide +kernel))
theorem uDSP:Covers 6 2 6 8 0 (8388598/1048575) (403/50):=
  wce Fxi uBHx.1 uBHx.2
theorem uBie:Covers 6 2 6 8 0 (8388598/1048575) (403/50):=uDSP
noncomputable def VcX:Plan:=⟨(202/25),(809/100),2,10,6,2,7,8,0,106230443,8482972,971772335,10000000000,34750000004608,(8767344114713/0x104a64f938000000),⟨1953125000,0,434027778,0,0,434027778,0,54253472⟩⟩
private theorem uBHy:Valid VcX/\Priced VcX:=
  ub9 VcX (by decide +kernel) (ub8 VcX ⟨0,0,434027776,0,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem uDSQ:Covers 6 2 7 8 0 (202/25) (809/100):=
  wce VcX uBHy.1 uBHy.2
theorem uBif:Covers 6 2 7 8 0 (202/25) (809/100):=uDSQ
noncomputable def Fkj:Plan:=⟨(14680048/1048575),(701/50),2,10,12,12,13,14,0,93794343,14701022,886808565,10000000000,35260000002560,(1346094437759/0x27a4b7f7c000000),⟨0,0,0,0,38773148,4130692308,0,0⟩⟩
private theorem uBIU:Valid Fkj/\Priced Fkj:=
  ub9 Fkj (by decide +kernel) (ub8 Fkj ⟨0,0,38773148,0,38773148⟩ ⟨0,0,38773148,0,38773148⟩ (by decide +kernel))
theorem uDTB:Covers 12 12 13 14 0 (14680048/1048575) (701/50):=
  wce Fkj uBIU.1 uBIU.2
theorem uBig:Covers 12 12 13 14 0 (14680048/1048575) (701/50):=uDTB
noncomputable def FNU:Plan:=⟨(263/25),(527/50),2,10,8,6,9,10,1,101092425,11051981,934468185,10000000000,35241249998080,(264364479707/0x7d526b48400000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBIV:Valid FNU/\Priced FNU:=
  ub9 FNU (by decide +kernel) (ub8 FNU ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDTC:Covers 8 6 9 10 1 (263/25) (527/50):=
  wce FNU uBIV.1 uBIV.2
theorem uBih:Covers 8 6 9 10 1 (263/25) (527/50):=uDTC
noncomputable def VmZ:Plan:=⟨(809/100),(81/10),2,10,6,2,7,8,0,106209471,8493458,971772335,10000000000,34750000004608,(2922153259301/0x56e21a868000000),⟨1953125000,0,434027778,0,0,434027778,0,54253472⟩⟩
private theorem uBIW:Valid VmZ/\Priced VmZ:=
  ub9 VmZ (by decide +kernel) (ub8 VmZ ⟨0,0,434027776,0,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem uDTD:Covers 6 2 7 8 0 (809/100) (81/10):=
  wce VmZ uBIW.1 uBIW.2
theorem uBii:Covers 6 2 7 8 0 (809/100) (81/10):=uDTD
noncomputable def Fpi:Plan:=⟨(601/50),(1203/100),2,10,10,6,9,12,0,97967671,12614358,913429484,10000000000,35260000007168,(8288359724881/0xf50039a60000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBIX:Valid Fpi/\Priced Fpi:=
  ub9 Fpi (by decide +kernel) (ub8 Fpi ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDTE:Covers 10 6 9 12 0 (601/50) (1203/100):=
  wce Fpi uBIX.1 uBIX.2
theorem uBij:Covers 10 6 9 12 0 (601/50) (1203/100):=uDTE
noncomputable def Fxl:Plan:=⟨(1321/100),(661/50),2,10,10,8,12,13,0,95472063,13862162,899922197,10000000000,35260000007744,(907348950977/0x1ad1dc8a8000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBIY:Valid Fxl/\Priced Fxl:=
  ub9 Fxl (by decide +kernel) (ub8 Fxl ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDTF:Covers 10 8 12 13 0 (1321/100) (661/50):=
  wce Fxl uBIY.1 uBIY.2
theorem uBik:Covers 10 8 12 13 0 (1321/100) (661/50):=uDTF
noncomputable def FVK:Plan:=⟨(1261/100),(631/50),2,10,10,10,11,12,1,96730353,13233017,906625534,10000000000,35240999995392,(171392809787/0x510f02fd000000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBIZ:Valid FVK/\Priced FVK:=
  ub9 FVK (by decide +kernel) (ub8 FVK ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDTG:Covers 10 10 11 12 1 (1261/100) (631/50):=
  wce FVK uBIZ.1 uBIZ.2
theorem uBil:Covers 10 10 11 12 1 (1261/100) (631/50):=uDTG
structure wqR {E:Type*} [Fintype E] (k:E->ℕ) (S:Finset E) (c:ℚ):Prop where
 many:A<=S.card
 f1Fit:(∑ i∈S,((2*k i-1:ℕ):ℚ))<=(c-1)*wY+1
 lc1Lead:(∑ i,((2*k i-1-1:ℕ):ℚ))<=(c-2)*wY+1
end ProximityPrize.SubmissionBinaryLower.uje
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def VhZ:Plan:=⟨(403/50),(81/10),2,10,6,2,6,8,0,106209471,8493458,971772335,10000000000,34750000004608,(2922153259301/0x56e21a868000000),⟨1953125000,0,434027778,0,0,0,434027778,54253472⟩⟩
private theorem uBIa:Valid VhZ/\Priced VhZ:=
  ub9 VhZ (by decide +kernel) (ub8 VhZ ⟨0,0,0,434027776,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem uDTH:Covers 6 2 6 8 0 (403/50) (81/10):=
  wce VhZ uBIa.1 uBIa.2
noncomputable def extra76:Plan:=⟨(81/10),(811/100),2,10,6,2,6,8,0,106188499,8503944,971772335,10000000000,34750000004608,(8765575441093/0x104a64f938000000),⟨1953125000,0,434027778,0,0,0,434027778,54253472⟩⟩
private theorem zDd:Valid extra76/\Priced extra76:=
  ub9 extra76 (by decide +kernel) (ub8 extra76 ⟨0,0,0,434027776,0⟩ ⟨434027776,0,0,0,0⟩ (by decide +kernel))
theorem qaf:Covers 6 2 6 8 0 (81/10) (811/100):=
  wce extra76 zDd.1 zDd.2
theorem uBim:Covers 6 2 6 8 0 (403/50) (811/100):=join uDTH qaf
noncomputable def Vzl:Plan:=⟨(81/10),(41771/5120),2,8,6,2,7,8,0,94272441,8554693,1065334737,10000000000,28270000049664,(6717860011831/0x11dbebb2c8000000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBIb:Valid Vzl/\Priced Vzl:=
  ub9 Vzl (by decide +kernel) (ub8 Vzl ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDTJ:Covers 6 2 7 8 0 (81/10) (41771/5120):=
  wce Vzl uBIb.1 uBIb.2
noncomputable def FVn:Plan:=⟨(41771/5120),(4207/512),2,8,6,2,7,8,0,94149971,8615928,1065334737,10000000000,28270000049664,(31082709371/5957783664984064),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBIc:Valid FVn/\Priced FVn:=
  ub9 FVn (by decide +kernel) (ub8 FVn ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDTK:Covers 6 2 7 8 0 (41771/5120) (4207/512):=
  wce FVn uBIc.1 uBIc.2
theorem uDTI:Covers 6 2 7 8 0 (81/10) (4207/512):=(join uDTJ uDTK)
noncomputable def FIc:Plan:=⟨(4207/512),(4237/512),2,8,6,2,7,8,0,94027091,8677368,1065334737,10000000000,28270000049664,(279577377619/0xbe7f2773000000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBIx:Valid FIc/\Priced FIc:=
  ub9 FIc (by decide +kernel) (ub8 FIc ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDTq:Covers 6 2 7 8 0 (4207/512) (4237/512):=
  wce FIc uBIx.1 uBIx.2
noncomputable def FQT:Plan:=⟨(4237/512),(4267/512),2,8,6,2,7,8,0,93904211,8738808,1065334737,10000000000,28270000049664,(279410370899/0xbe7f2773000000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBIy:Valid FQT/\Priced FQT:=
  ub9 FQT (by decide +kernel) (ub8 FQT ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDTr:Covers 6 2 7 8 0 (4237/512) (4267/512):=
  wce FQT uBIy.1 uBIy.2
theorem uDTp:Covers 6 2 7 8 0 (4207/512) (4267/512):=(join uDTq uDTr)
noncomputable def Fll:Plan:=⟨(4267/512),(4297/512),2,8,6,2,7,8,0,93781331,8800248,1060692752,10000000000,28270000049664,(93081121393/0x3f38e310000000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBJJ:Valid Fll/\Priced Fll:=
  ub9 Fll (by decide +kernel) (ub8 Fll ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDUN:Covers 6 2 7 8 0 (4267/512) (4297/512):=
  wce Fll uBJJ.1 uBJJ.2
noncomputable def FvA:Plan:=⟨(4297/512),(4327/512),2,8,6,2,7,8,0,93658451,8861688,1060692752,10000000000,28270000049664,(279076357459/0xbdaaa930000000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBJK:Valid FvA/\Priced FvA:=
  ub9 FvA (by decide +kernel) (ub8 FvA ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDUO:Covers 6 2 7 8 0 (4297/512) (4327/512):=
  wce FvA uBJK.1 uBJK.2
theorem uDUM:Covers 6 2 7 8 0 (4267/512) (4327/512):=(join uDUN uDUO)
noncomputable def FgK:Plan:=⟨(4327/512),(1089/128),2,8,6,2,7,8,0,93539667,8921080,1060692752,10000000000,28270000049664,(836744752889/0x238fffb90000000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBJM:Valid FgK/\Priced FgK:=
  ub9 FgK (by decide +kernel) (ub8 FgK ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDUR:Covers 6 2 7 8 0 (4327/512) (1089/128):=
  wce FgK uBJM.1 uBJM.2
noncomputable def FSQ:Plan:=⟨(1089/128),(4385/512),2,8,6,2,7,8,0,93420883,8980472,1060692752,10000000000,28270000049664,(836260433401/0x238fffb90000000),⟨1171875000,0,260416667,0,82465278,342881944,0,32552083⟩⟩
private theorem uBJN:Valid FSQ/\Priced FSQ:=
  ub9 FSQ (by decide +kernel) (ub8 FSQ ⟨0,0,342881942,0,82465278⟩ ⟨260416667,0,82465275,0,82465278⟩ (by decide +kernel))
theorem uDUS:Covers 6 2 7 8 0 (1089/128) (4385/512):=
  wce FSQ uBJN.1 uBJN.2
theorem uDUQ:Covers 6 2 7 8 0 (4327/512) (4385/512):=(join uDUR uDUS)
noncomputable def FGb:Plan:=⟨(4385/512),(8827/1024),2,8,6,2,7,8,0,93304147,9038840,1060692752,10000000000,28330000000192,(208433970235/0x8e3ffee4000000),⟨1041666667,0,208333333,0,147569444,355902778,0,26041667⟩⟩
private theorem uBJO:Valid FGb/\Priced FGb:=
  ub9 FGb (by decide +kernel) (ub8 FGb ⟨0,0,355902778,0,147569442⟩ ⟨208333333,0,147569447,0,147569444⟩ (by decide +kernel))
theorem uDUU:Covers 6 2 7 8 0 (4385/512) (8827/1024):=
  wce FGb uBJO.1 uBJO.2
noncomputable def FoQ:Plan:=⟨(8827/1024),(2221/256),2,8,6,2,7,8,0,93187411,9097208,1056091045,10000000000,28330000000192,(41663519807/7973220409933824),⟨1041666667,0,208333333,0,147569444,355902778,0,26041667⟩⟩
private theorem uBJP:Valid FoQ/\Priced FoQ:=
  ub9 FoQ (by decide +kernel) (ub8 FoQ ⟨0,0,355902778,0,147569442⟩ ⟨208333333,0,147569447,0,147569444⟩ (by decide +kernel))
theorem uDUV:Covers 6 2 7 8 0 (8827/1024) (2221/256):=
  wce FoQ uBJP.1 uBJP.2
theorem uDUT:Covers 6 2 7 8 0 (4385/512) (2221/256):=(join uDUU uDUV)
noncomputable def Fzc:Plan:=⟨(2221/256),(4471/512),2,10,6,2,7,8,0,104883187,9156600,964075123,10000000000,35219777777664,(2172515059669/0x40a572416000000),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJQ:Valid Fzc/\Priced Fzc:=
  ub9 Fzc (by decide +kernel) (ub8 Fzc ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUX:Covers 6 2 7 8 0 (2221/256) (4471/512):=
  wce Fzc uBJQ.1 uBJQ.2
noncomputable def Fuj:Plan:=⟨(4471/512),(1125/128),2,10,6,2,7,8,0,104764403,9215992,960272062,10000000000,35219777777664,(8664352406359/0x10190a6570000000),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJR:Valid Fuj/\Priced Fuj:=
  ub9 Fuj (by decide +kernel) (ub8 Fuj ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUY:Covers 6 2 7 8 0 (4471/512) (1125/128):=
  wce Fuj uBJR.1 uBJR.2
theorem uDUW:Covers 6 2 7 8 0 (2221/256) (1125/128):=(join uDUX uDUY)
noncomputable def Fyv:Plan:=⟨(1125/128),(1133/128),2,10,6,2,7,8,0,104633331,9281528,960272062,10000000000,35219777777664,(8659045170007/0x10190a6570000000),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJS:Valid Fyv/\Priced Fyv:=
  ub9 Fyv (by decide +kernel) (ub8 Fyv ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUa:Covers 6 2 7 8 0 (1125/128) (1133/128):=
  wce Fyv uBJS.1 uBJS.2
noncomputable def Vbd:Plan:=⟨(1133/128),(1141/128),2,10,6,2,7,8,0,104502259,9347064,960272062,10000000000,35219777777664,(8653737933655/0x10190a6570000000),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJT:Valid Vbd/\Priced Vbd:=
  ub9 Vbd (by decide +kernel) (ub8 Vbd ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUb:Covers 6 2 7 8 0 (1133/128) (1141/128):=
  wce Vbd uBJT.1 uBJT.2
theorem uDUZ:Covers 6 2 7 8 0 (1125/128) (1141/128):=(join uDUa uDUb)
noncomputable def Fn2:Plan:=⟨(1141/128),(2299/256),2,10,6,2,7,8,0,104362995,9416696,960272062,10000000000,35219777777664,(8648098995031/0x10190a6570000000),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJU:Valid Fn2/\Priced Fn2:=
  ub9 Fn2 (by decide +kernel) (ub8 Fn2 ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUd:Covers 6 2 7 8 0 (1141/128) (2299/256):=
  wce Fn2 uBJU.1 uBJU.2
noncomputable def FWI:Plan:=⟨(2299/256),(579/64),2,10,6,2,7,8,0,104223733,9486327,956498887,10000000000,35219777777664,(8642460137389/0x1008d90ff8000000),⟨2939814815,401234568,427469136,0,0,26234568,0,3279321⟩⟩
private theorem uBJV:Valid FWI/\Priced FWI:=
  ub9 FWI (by decide +kernel) (ub8 FWI ⟨0,0,26234568,0,0⟩ ⟨427469136,0,0,0,0⟩ (by decide +kernel))
theorem uDUe:Covers 6 2 7 8 0 (2299/256) (579/64):=
  wce FWI uBJV.1 uBJV.2
theorem uDUc:Covers 6 2 7 8 0 (1141/128) (579/64):=(join uDUd uDUe)
noncomputable def Fty:Plan:=⟨(579/64),(1167/128),2,10,6,2,7,8,0,104076277,9560055,956498887,10000000000,35219777777664,(8636489496493/0x1008d90ff8000000),⟨2939814815,401234568,427469136,0,26234568,26234568,0,3279321⟩⟩
private theorem uBJW:Valid Fty/\Priced Fty:=
  ub9 Fty (by decide +kernel) (ub8 Fty ⟨0,0,26234568,0,0⟩ ⟨427469136,0,26234568,0,26234568⟩ (by decide +kernel))
theorem uDUg:Covers 6 2 7 8 0 (579/64) (1167/128):=
  wce Fty uBJW.1 uBJW.2
noncomputable def Fpc:Plan:=⟨(1167/128),(147/16),2,10,6,2,7,8,0,103928821,9633783,956498887,10000000000,35219777777664,(8630518855597/0x1008d90ff8000000),⟨2939814815,401234568,427469136,0,26234568,26234568,0,3279321⟩⟩
private theorem uBJX:Valid Fpc/\Priced Fpc:=
  ub9 Fpc (by decide +kernel) (ub8 Fpc ⟨0,0,26234568,0,0⟩ ⟨427469136,0,26234568,0,26234568⟩ (by decide +kernel))
theorem uDUh:Covers 6 2 7 8 0 (1167/128) (147/16):=
  wce Fpc uBJX.1 uBJX.2
theorem uDUf:Covers 6 2 7 8 0 (579/64) (147/16):=(join uDUg uDUh)
noncomputable def Vyv:Plan:=⟨(147/16),(9485/1024),2,10,6,2,7,8,0,103771125,9712631,952755249,10000000000,35219777777664,(477984258227/0xe32790c4000000),⟨2939814815,401234568,427469136,0,26234568,26234568,0,3279321⟩⟩
private theorem uBJY:Valid Vyv/\Priced Vyv:=
  ub9 Vyv (by decide +kernel) (ub8 Vyv ⟨0,0,26234568,0,0⟩ ⟨427469136,0,26234568,0,26234568⟩ (by decide +kernel))
theorem uDUj:Covers 6 2 7 8 0 (147/16) (9485/1024):=
  wce Vyv uBJY.1 uBJY.2
noncomputable def FHH:Plan:=⟨(9485/1024),(4781/512),2,10,6,2,7,8,0,103613429,9791479,952755249,10000000000,35219777777664,(477636538547/0xe32790c4000000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBJZ:Valid FHH/\Priced FHH:=
  ub9 FHH (by decide +kernel) (ub8 FHH ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDUk:Covers 6 2 7 8 0 (9485/1024) (4781/512):=
  wce FHH uBJZ.1 uBJZ.2
theorem uDUi:Covers 6 2 7 8 0 (147/16) (4781/512):=(join uDUj uDUk)
noncomputable def FIH:Plan:=⟨(4781/512),(9643/1024),2,10,6,2,7,8,0,103447541,9874423,952755249,10000000000,35219777777664,(477270755507/0xe32790c4000000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBId:Valid FIH/\Priced FIH:=
  ub9 FIH (by decide +kernel) (ub8 FIH ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTM:Covers 6 2 7 8 0 (4781/512) (9643/1024):=
  wce FIH uBId.1 uBId.2
noncomputable def VBj:Plan:=⟨(9643/1024),(2431/256),2,10,6,2,7,8,0,103281653,9957367,952755249,10000000000,35219777777664,(476904972467/0xe32790c4000000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIe:Valid VBj/\Priced VBj:=
  ub9 VBj (by decide +kernel) (ub8 VBj ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTN:Covers 6 2 7 8 0 (9643/1024) (2431/256):=
  wce VBj uBIe.1 uBIe.2
theorem uDTL:Covers 6 2 7 8 0 (4781/512) (2431/256):=(join uDTM uDTN)
noncomputable def FKn:Plan:=⟨(2431/256),(613/64),2,10,6,2,7,8,0,103109621,10043383,949040800,10000000000,35219777777664,(476525641907/0xe244da80000000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIf:Valid FKn/\Priced FKn:=
  ub9 FKn (by decide +kernel) (ub8 FKn ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTP:Covers 6 2 7 8 0 (2431/256) (613/64):=
  wce FKn uBIf.1 uBIf.2
noncomputable def Vlf:Plan:=⟨(613/64),(2473/256),2,10,6,2,7,8,0,102937589,10129399,949040800,10000000000,35219777777664,(476146311347/0xe244da80000000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIg:Valid Vlf/\Priced Vlf:=
  ub9 Vlf (by decide +kernel) (ub8 Vlf ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTQ:Covers 6 2 7 8 0 (613/64) (2473/256):=
  wce Vlf uBIg.1 uBIg.2
theorem uDTO:Covers 6 2 7 8 0 (2431/256) (2473/256):=(join uDTP uDTQ)
noncomputable def Fjq:Plan:=⟨(2473/256),(9979/1024),2,10,6,2,7,8,0,102759413,10218487,949040800,10000000000,35219777777664,(569569336213/76426859973181440),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIh:Valid Fjq/\Priced Fjq:=
  ub9 Fjq (by decide +kernel) (ub8 Fjq ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTS:Covers 6 2 7 8 0 (2473/256) (9979/1024):=
  wce Fjq uBIh.1 uBIh.2
noncomputable def VqV:Plan:=⟨(9979/1024),(5033/512),2,10,6,2,7,8,0,102581237,10307575,945355202,10000000000,35219777777664,(2845539390953/0x548576a30000000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIi:Valid VqV/\Priced VqV:=
  ub9 VqV (by decide +kernel) (ub8 VqV ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTT:Covers 6 2 7 8 0 (9979/1024) (5033/512):=
  wce VqV uBIi.1 uBIi.2
theorem uDTR:Covers 6 2 7 8 0 (2473/256) (5033/512):=(join uDTS uDTT)
noncomputable def Vpb:Plan:=⟨(5033/512),(2539/256),2,10,6,2,7,8,0,102396917,10399735,945355202,10000000000,35219777777664,(2843152539113/0x548576a30000000),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIj:Valid Vpb/\Priced Vpb:=
  ub9 Vpb (by decide +kernel) (ub8 Vpb ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTV:Covers 6 2 7 8 0 (5033/512) (2539/256):=
  wce Vpb uBIj.1 uBIj.2
noncomputable def FDc:Plan:=⟨(2539/256),(5123/512),2,10,6,2,7,8,0,102212599,10491894,941698119,10000000000,35219777777664,(710191428293/94794436495540224),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIk:Valid FDc/\Priced FDc:=
  ub9 FDc (by decide +kernel) (ub8 FDc ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTW:Covers 6 2 7 8 0 (2539/256) (5123/512):=
  wce FDc uBIk.1 uBIk.2
theorem uDTU:Covers 6 2 7 8 0 (5033/512) (5123/512):=(join uDTV uDTW)
noncomputable def FWc:Plan:=⟨(5123/512),(10337/1024),2,10,6,2,7,8,0,102026231,10585078,941698119,10000000000,35219777777664,(709588085189/94794436495540224),⟨2920138889,407793210,420910494,0,0,26234568,0,3279321⟩⟩
private theorem uBIl:Valid FWc/\Priced FWc:=
  ub9 FWc (by decide +kernel) (ub8 FWc ⟨0,0,26234568,0,0⟩ ⟨420910494,0,13117284,0,0⟩ (by decide +kernel))
theorem uDTY:Covers 6 2 7 8 0 (5123/512) (10337/1024):=
  wce FWc uBIl.1 uBIl.2
noncomputable def FXk:Plan:=⟨(10337/1024),(2607/256),2,10,6,2,7,8,0,101839863,10678262,941698119,10000000000,35219777777664,(708984742085/94794436495540224),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIm:Valid FXk/\Priced FXk:=
  ub9 FXk (by decide +kernel) (ub8 FXk ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTZ:Covers 6 2 7 8 0 (10337/1024) (2607/256):=
  wce FXk uBIm.1 uBIm.2
theorem uDTX:Covers 6 2 7 8 0 (5123/512) (2607/256):=(join uDTY uDTZ)
noncomputable def FnQ:Plan:=⟨(2607/256),(1315/128),2,10,6,2,7,8,0,101651447,10772470,938069221,10000000000,35219777777664,(33128679547/0xfb9c1a0680000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIn:Valid FnQ/\Priced FnQ:=
  ub9 FnQ (by decide +kernel) (ub8 FnQ ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTb:Covers 6 2 7 8 0 (2607/256) (1315/128):=
  wce FnQ uBIn.1 uBIn.2
noncomputable def Fmi:Plan:=⟨(1315/128),(2653/256),2,10,6,2,7,8,0,101463031,10866678,938069221,10000000000,35219777777664,(33100664443/0xfb9c1a0680000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIo:Valid Fmi/\Priced Fmi:=
  ub9 Fmi (by decide +kernel) (ub8 Fmi ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTc:Covers 6 2 7 8 0 (1315/128) (2653/256):=
  wce Fmi uBIo.1 uBIo.2
theorem uDTa:Covers 6 2 7 8 0 (2607/256) (2653/256):=(join uDTb uDTc)
noncomputable def FHZ:Plan:=⟨(2653/256),(10705/1024),2,10,6,2,7,8,0,101272567,10961910,938069221,10000000000,35219777777664,(33072344827/0xfb9c1a0680000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIp:Valid FHZ/\Priced FHZ:=
  ub9 FHZ (by decide +kernel) (ub8 FHZ ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTe:Covers 6 2 7 8 0 (2653/256) (10705/1024):=
  wce FHZ uBIp.1 uBIp.2
noncomputable def FN7:Plan:=⟨(10705/1024),(5399/512),2,10,6,2,7,8,0,101082103,11057142,934468185,10000000000,35219777777664,(33044025211/0xfaa4d69080000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIq:Valid FN7/\Priced FN7:=
  ub9 FN7 (by decide +kernel) (ub8 FN7 ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTf:Covers 6 2 7 8 0 (10705/1024) (5399/512):=
  wce FN7 uBIq.1 uBIq.2
theorem uDTd:Covers 6 2 7 8 0 (2653/256) (5399/512):=(join uDTe uDTf)
noncomputable def VEn:Plan:=⟨(5399/512),(5445/512),2,10,6,2,7,8,0,100893687,11151350,934468185,10000000000,35219777777664,(33016010107/0xfaa4d69080000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIr:Valid VEn/\Priced VEn:=
  ub9 VEn (by decide +kernel) (ub8 VEn ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTh:Covers 6 2 7 8 0 (5399/512) (5445/512):=
  wce VEn uBIr.1 uBIr.2
noncomputable def FZQ:Plan:=⟨(5445/512),(5491/512),2,10,6,2,7,8,0,100705271,11245558,934468185,10000000000,35219777777664,(32987995003/0xfaa4d69080000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIs:Valid FZQ/\Priced FZQ:=
  ub9 FZQ (by decide +kernel) (ub8 FZQ ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTi:Covers 6 2 7 8 0 (5445/512) (5491/512):=
  wce FZQ uBIs.1 uBIs.2
theorem uDTg:Covers 6 2 7 8 0 (5399/512) (5491/512):=(join uDTh uDTi)
noncomputable def Fkw:Plan:=⟨(5491/512),(11073/1024),2,10,6,2,7,8,0,100518903,11338742,930894690,10000000000,35219777777664,(116927290003/0x377c5362000000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIt:Valid Fkw/\Priced Fkw:=
  ub9 Fkw (by decide +kernel) (ub8 Fkw ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTk:Covers 6 2 7 8 0 (5491/512) (11073/1024):=
  wce Fkw uBIt.1 uBIt.2
noncomputable def FNL:Plan:=⟨(11073/1024),(2791/256),2,10,6,2,7,8,0,100332535,11431926,930894690,10000000000,35219777777664,(0xf4d0fa072b/0x1f35eee72000000),⟨2854552469,407793210,407793210,0,0,26234568,0,3279321⟩⟩
private theorem uBIu:Valid FNL/\Priced FNL:=
  ub9 FNL (by decide +kernel) (ub8 FNL ⟨0,0,26234568,0,0⟩ ⟨407793210,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTl:Covers 6 2 7 8 0 (11073/1024) (2791/256):=
  wce FNL uBIu.1 uBIu.2
theorem uDTj:Covers 6 2 7 8 0 (5491/512) (2791/256):=(join uDTk uDTl)
noncomputable def FXL:Plan:=⟨(2791/256),(11255/1024),2,10,6,2,7,8,0,100146167,11525110,930894690,10000000000,35219777777664,(0xf49d445f2b/0x1f35eee72000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBIv:Valid FXL/\Priced FXL:=
  ub9 FXL (by decide +kernel) (ub8 FXL ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTn:Covers 6 2 7 8 0 (2791/256) (11255/1024):=
  wce FXL uBIv.1 uBIv.2
noncomputable def FRR:Plan:=⟨(11255/1024),(5673/512),2,10,6,2,7,8,0,99959801,11618293,927348421,10000000000,35219777777664,(0xf4698edb89/0x1f177eced000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBIw:Valid FRR/\Priced FRR:=
  ub9 FRR (by decide +kernel) (ub8 FRR ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTo:Covers 6 2 7 8 0 (11255/1024) (5673/512):=
  wce FRR uBIw.1 uBIw.2
theorem uDTm:Covers 6 2 7 8 0 (2791/256) (5673/512):=(join uDTn uDTo)
noncomputable def FMv:Plan:=⟨(5673/512),(5721/512),2,10,6,2,7,8,0,99763193,11716597,927348421,10000000000,35219777777664,(0xf43301db89/0x1f177eced000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBIz:Valid FMv/\Priced FMv:=
  ub9 FMv (by decide +kernel) (ub8 FMv ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTt:Covers 6 2 7 8 0 (5673/512) (5721/512):=
  wce FMv uBIz.1 uBIz.2
noncomputable def FEt:Plan:=⟨(5721/512),(5769/512),2,10,6,2,7,8,0,99566585,11814901,923829069,10000000000,35219777777664,(0xf370d7415f/0x1ef949db5000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI0:Valid FEt/\Priced FEt:=
  ub9 FEt (by decide +kernel) (ub8 FEt ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTu:Covers 6 2 7 8 0 (5721/512) (5769/512):=
  wce FEt uBI0.1 uBI0.2
theorem uDTs:Covers 6 2 7 8 0 (5673/512) (5769/512):=(join uDTt uDTu)
noncomputable def FTh:Plan:=⟨(5769/512),(1455/128),2,10,6,2,7,8,0,99357689,11919349,923829069,10000000000,35219777777664,(0xf33813715f/0x1ef949db5000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI1:Valid FTh/\Priced FTh:=
  ub9 FTh (by decide +kernel) (ub8 FTh ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTw:Covers 6 2 7 8 0 (5769/512) (1455/128):=
  wce FTh uBI1.1 uBI1.2
noncomputable def Fwn:Plan:=⟨(1455/128),(5871/512),2,10,6,2,7,8,0,99148793,12023797,923829069,10000000000,35219777777664,(0xf2ff4fa15f/0x1ef949db5000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI2:Valid Fwn/\Priced Fwn:=
  ub9 Fwn (by decide +kernel) (ub8 Fwn ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTx:Covers 6 2 7 8 0 (1455/128) (5871/512):=
  wce Fwn uBI2.1 uBI2.2
theorem uDTv:Covers 6 2 7 8 0 (5769/512) (5871/512):=(join uDTw uDTx)
noncomputable def FDK:Plan:=⟨(5871/512),(1481/128),2,10,6,2,7,8,0,98931705,12132341,920336329,10000000000,35219777777664,(115852865575/0x36db37c9000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI3:Valid FDK/\Priced FDK:=
  ub9 FDK (by decide +kernel) (ub8 FDK ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDTz:Covers 6 2 7 8 0 (5871/512) (1481/128):=
  wce FDK uBI3.1 uBI3.2
noncomputable def FRL:Plan:=⟨(1481/128),(5977/512),2,10,6,2,7,8,0,98714617,12240885,920336329,10000000000,35219777777664,(0xf28954415f/0x1edb4f611000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI4:Valid FRL/\Priced FRL:=
  ub9 FRL (by decide +kernel) (ub8 FRL ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT0:Covers 6 2 7 8 0 (1481/128) (5977/512):=
  wce FRL uBI4.1 uBI4.2
theorem uDTy:Covers 6 2 7 8 0 (5871/512) (5977/512):=(join uDTz uDT0)
noncomputable def Fzm:Plan:=⟨(5977/512),(377/32),2,10,6,2,7,8,0,98489337,12353525,916869899,10000000000,35219777777664,(21409704133/0xa242486000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI5:Valid Fzm/\Priced Fzm:=
  ub9 Fzm (by decide +kernel) (ub8 Fzm ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT2:Covers 6 2 7 8 0 (5977/512) (377/32):=
  wce Fzm uBI5.1 uBI5.2
noncomputable def FSP:Plan:=⟨(377/32),(6087/512),2,10,6,2,7,8,0,98264057,12466165,916869899,10000000000,35219777777664,(2074732619941/0x3d7b1d6c6000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI6:Valid FSP/\Priced FSP:=
  ub9 FSP (by decide +kernel) (ub8 FSP ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT3:Covers 6 2 7 8 0 (377/32) (6087/512):=
  wce FSP uBI6.1 uBI6.2
theorem uDT1:Covers 6 2 7 8 0 (5977/512) (6087/512):=(join uDT2 uDT3)
noncomputable def FOi:Plan:=⟨(6087/512),(12287/1024),2,10,6,2,7,8,0,98032633,12581877,916869899,10000000000,35219777777664,(2072669156773/0x3d7b1d6c6000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI7:Valid FOi/\Priced FOi:=
  ub9 FOi (by decide +kernel) (ub8 FOi ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT5:Covers 6 2 7 8 0 (6087/512) (12287/1024):=
  wce FOi uBI7.1 uBI7.2
noncomputable def FrJ:Plan:=⟨(12287/1024),(775/64),2,10,6,2,7,8,0,97801211,12697588,913429484,10000000000,35219777777664,(8282422845751/0xf50039a60000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI8:Valid FrJ/\Priced FrJ:=
  ub9 FrJ (by decide +kernel) (ub8 FrJ ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT6:Covers 6 2 7 8 0 (12287/1024) (775/64):=
  wce FrJ uBI8.1 uBI8.2
theorem uDT4:Covers 6 2 7 8 0 (6087/512) (775/64):=(join uDT5 uDT6)
noncomputable def FuY:Plan:=⟨(775/64),(6257/512),2,10,6,2,7,8,0,97567739,12814324,913429484,10000000000,35219777777664,(8274095950135/0xf50039a60000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBI9:Valid FuY/\Priced FuY:=
  ub9 FuY (by decide +kernel) (ub8 FuY ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT8:Covers 6 2 7 8 0 (775/64) (6257/512):=
  wce FuY uBI9.1 uBI9.2
noncomputable def VC1:Plan:=⟨(6257/512),(3157/256),2,10,6,2,7,8,0,97334267,12931060,910014791,10000000000,35219777777664,(687328326931/91605088270811136),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJA:Valid VC1/\Priced VC1:=
  ub9 VC1 (by decide +kernel) (ub8 VC1 ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDT9:Covers 6 2 7 8 0 (6257/512) (3157/256):=
  wce VC1 uBJA.1 uBJA.2
theorem uDT7:Covers 6 2 7 8 0 (775/64) (3157/256):=(join uDT8 uDT9)
noncomputable def VkA:Plan:=⟨(3157/256),(6371/512),2,10,6,2,7,8,0,97100795,13047796,910014791,10000000000,35219777777664,(98092720021/0x2e7e0c86000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJB:Valid VkA/\Priced VkA:=
  ub9 VkA (by decide +kernel) (ub8 VkA ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUB:Covers 6 2 7 8 0 (3157/256) (6371/512):=
  wce VkA uBJB.1 uBJB.2
noncomputable def FZZ:Plan:=⟨(6371/512),(1607/128),2,10,6,2,7,8,0,96867323,13164532,906625534,10000000000,35219777777664,(685969753363/91263914490200064),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJC:Valid FZZ/\Priced FZZ:=
  ub9 FZZ (by decide +kernel) (ub8 FZZ ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUC:Covers 6 2 7 8 0 (6371/512) (1607/128):=
  wce FZZ uBJC.1 uBJC.2
theorem uDUA:Covers 6 2 7 8 0 (3157/256) (1607/128):=(join uDUB uDUC)
noncomputable def Frg:Plan:=⟨(1607/128),(1621/128),2,10,6,2,7,8,0,96637947,13279220,906625534,10000000000,35219777777664,(685302383891/91263914490200064),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJD:Valid Frg/\Priced Frg:=
  ub9 Frg (by decide +kernel) (ub8 Frg ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUE:Covers 6 2 7 8 0 (1607/128) (1621/128):=
  wce Frg uBJD.1 uBJD.2
noncomputable def FNN:Plan:=⟨(1621/128),(1635/128),2,10,6,2,7,8,0,96408571,13393908,903261429,10000000000,35219777777664,(390385661633/0xb896e348000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJE:Valid FNN/\Priced FNN:=
  ub9 FNN (by decide +kernel) (ub8 FNN ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUF:Covers 6 2 7 8 0 (1621/128) (1635/128):=
  wce FNN uBJE.1 uBJE.2
theorem uDUD:Covers 6 2 7 8 0 (1607/128) (1635/128):=(join uDUE uDUF)
noncomputable def Fj7:Plan:=⟨(1635/128),(13191/1024),2,10,6,2,7,8,0,96181243,13507572,903261429,10000000000,35219777777664,(390016253633/0xb896e348000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJF:Valid Fj7/\Priced Fj7:=
  ub9 Fj7 (by decide +kernel) (ub8 Fj7 ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUH:Covers 6 2 7 8 0 (1635/128) (13191/1024):=
  wce Fj7 uBJF.1 uBJF.2
noncomputable def VkY:Plan:=⟨(13191/1024),(6651/512),2,10,6,2,7,8,0,95953915,13621236,903261429,10000000000,35219777777664,(389646845633/0xb896e348000000),⟨0,0,0,0,0,26234568,0,3279321⟩⟩
private theorem uBJG:Valid VkY/\Priced VkY:=
  ub9 VkY (by decide +kernel) (ub8 VkY ⟨0,0,26234568,0,0⟩ ⟨0,0,26234568,0,0⟩ (by decide +kernel))
theorem uDUI:Covers 6 2 7 8 0 (13191/1024) (6651/512):=
  wce VkY uBJG.1 uBJG.2
theorem uDUG:Covers 6 2 7 8 0 (1635/128) (6651/512):=(join uDUH uDUI)
noncomputable def Vg9:Plan:=⟨(6651/512),(13429/1024),1,8,6,2,7,8,0,77383310,13751283,1033668713,10000000000,23177500000960,(2038204506929/0x8aa032ec4000000),⟨683593750,75954861,75954861,0,0,772569444,0,96571181⟩⟩
private theorem uBJH:Valid Vg9/\Priced Vg9:=
  ub9 Vg9 (by decide +kernel) (ub8 Vg9 ⟨0,0,772569444,0,0⟩ ⟨75954861,0,772569444,0,0⟩ (by decide +kernel))
theorem uDUK:Covers 6 2 7 8 0 (6651/512) (13429/1024):=
  wce Vg9 uBJH.1 uBJH.2
noncomputable def VxM:Plan:=⟨(13429/1024),(3389/256),1,8,6,2,7,8,0,77253262,13881331,1029298017,10000000000,23177500000960,(2036787601457/0x8a0a249a4000000),⟨683593750,75954861,75954861,0,0,772569444,0,96571181⟩⟩
private theorem uBJI:Valid VxM/\Priced VxM:=
  ub9 VxM (by decide +kernel) (ub8 VxM ⟨0,0,772569444,0,0⟩ ⟨75954861,0,772569444,0,0⟩ (by decide +kernel))
theorem uDUL:Covers 6 2 7 8 0 (13429/1024) (3389/256):=
  wce VxM uBJI.1 uBJI.2
theorem uDUJ:Covers 6 2 7 8 0 (6651/512) (3389/256):=(join uDUK uDUL)
noncomputable def Fy8:Plan:=⟨(3389/256),(1979/100),0,6,6,2,7,8,0,70887359,20751300,880394031,10000000000,18072000001408,(271092836059/0x1a3cdf978000000),⟨1015625000,112847222,112847222,0,0,1569444444,0,196180556⟩⟩
private theorem uBJL:Valid Fy8/\Priced Fy8:=
  ub9 Fy8 (by decide +kernel) (ub8 Fy8 ⟨0,0,1569444444,0,0⟩ ⟨112847222,0,1569444444,0,0⟩ (by decide +kernel))
theorem uDUP:Covers 6 2 7 8 0 (3389/256) (1979/100):=
  wce Fy8 uBJL.1 uBJL.2
theorem uBin:Covers 6 2 7 8 0 (81/10) (1979/100):=(join (join (join (join uDTI (join uDTp uDUM)) (join (join uDUQ uDUT) (join uDUW uDUZ))) (join (join (join uDUc uDUf) (join uDUi uDTL)) (join (join uDTO uDTR) (join uDTU uDTX)))) (join (join (join (join uDTa uDTd) (join uDTg uDTj)) (join (join uDTm uDTs) (join uDTv uDTy))) (join (join (join uDT1 uDT4) (join uDT7 uDUA)) (join (join uDUD uDUG) (join uDUJ uDUP)))))
end ProximityPrize.SubmissionBinaryLower.uje
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def VmA:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,4,9,10,0,102030329,10583029,941698119,10000000000,35245714285504,(2838405407807/0x5431c26a8000000),⟨3008432540,425347222,431547619,0,25531046,4363482692,0,620040⟩⟩
private theorem uBNJ:Valid VmA/\Priced VmA:=
  ub9 VmA (by decide +kernel) (ub8 VmA ⟨0,0,31731446,0,25531046⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDZ5:Covers 8 4 9 10 0 (10485748/1048575) (10837021601/1073740800):=
  wce VmA uBNJ.1 uBNJ.2
noncomputable def Vym:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,4,9,10,0,101835767,10680310,941698119,10000000000,35245714285504,(708971481797/94794436495540224),⟨3008432540,425347222,431547619,0,25531046,31731443,0,620040⟩⟩
private theorem uBNK:Valid Vym/\Priced Vym:=
  ub9 Vym (by decide +kernel) (ub8 Vym ⟨0,0,31731443,0,25531043⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDZ6:Covers 8 4 9 10 0 (10837021601/1073740800) (5215/512):=
  wce Vym uBNK.1 uBNK.2
theorem uDZ4:Covers 8 4 9 10 0 (10485748/1048575) (5215/512):=(join uDZ5 uDZ6)
noncomputable def Vfx:Plan:=⟨(5215/512),(5263/512),2,10,8,4,9,10,0,101639159,10778614,938069221,10000000000,35245714285504,(33126852475/0xfb9c1a0680000),⟨3008432540,425347222,431547619,0,25531046,31731443,0,620040⟩⟩
private theorem uBNL:Valid Vfx/\Priced Vfx:=
  ub9 Vfx (by decide +kernel) (ub8 Vfx ⟨0,0,31731443,0,25531043⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDZ8:Covers 8 4 9 10 0 (5215/512) (5263/512):=
  wce Vfx uBNL.1 uBNL.2
noncomputable def VAa:Plan:=⟨(5263/512),(5311/512),2,10,8,4,9,10,0,101442551,10876918,938069221,10000000000,35245714285504,(33097619323/0xfb9c1a0680000),⟨3008432540,425347222,431547619,0,25531046,31731443,0,620040⟩⟩
private theorem uBNM:Valid VAa/\Priced VAa:=
  ub9 VAa (by decide +kernel) (ub8 VAa ⟨0,0,31731443,0,25531043⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDZ9:Covers 8 4 9 10 0 (5263/512) (5311/512):=
  wce VAa uBNM.1 uBNM.2
theorem uDZ7:Covers 8 4 9 10 0 (5215/512) (5311/512):=(join uDZ8 uDZ9)
noncomputable def Vei:Plan:=⟨(5311/512),(10717/1024),2,10,8,4,9,10,0,101247991,10974198,938069221,10000000000,35245714285504,(33068690683/0xfb9c1a0680000),⟨3008432540,425347222,431547619,0,25531046,31731443,0,620040⟩⟩
private theorem uBNN:Valid Vei/\Priced Vei:=
  ub9 Vei (by decide +kernel) (ub8 Vei ⟨0,0,31731443,0,25531043⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDaB:Covers 8 4 9 10 0 (5311/512) (10717/1024):=
  wce Vei uBNN.1 uBNN.2
noncomputable def FvC:Plan:=⟨(10717/1024),(2703/256),2,10,8,4,9,10,0,101053431,11071478,934468185,10000000000,35245714285504,(33039762043/0xfaa4d69080000),⟨3008432540,425347222,431547619,0,25531046,31731443,0,620040⟩⟩
private theorem uBNO:Valid FvC/\Priced FvC:=
  ub9 FvC (by decide +kernel) (ub8 FvC ⟨0,0,31731443,0,25531043⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDaC:Covers 8 4 9 10 0 (10717/1024) (2703/256):=
  wce FvC uBNO.1 uBNO.2
theorem uDaA:Covers 8 4 9 10 0 (5311/512) (2703/256):=(join uDaB uDaC)
noncomputable def Vd9:Plan:=⟨(2703/256),(107/10),2,10,8,4,9,10,0,100756881,11219753,934468185,10000000000,35245714285504,(263965350119/0x7d526b48400000),⟨3008432540,425347222,431547619,0,25531046,31731443,0,620040⟩⟩
private theorem uBNP:Valid Vd9/\Priced Vd9:=
  ub9 Vd9 (by decide +kernel) (ub8 Vd9 ⟨0,0,31731443,0,25531043⟩ ⟨431547619,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDaD:Covers 8 4 9 10 0 (2703/256) (107/10):=
  wce Vd9 uBNP.1 uBNP.2
theorem FHq:Covers 8 4 9 10 0 (10485748/1048575) (107/10):=(join (join uDZ4 uDZ7) (join uDaA uDaD))
noncomputable def FKU:Plan:=⟨(9437173/1048575),(9742309301/1073740800),2,10,6,4,8,9,0,104168439,9513974,956498887,10000000000,34807692312384,(8640221228035/0x1008d90ff8000000),⟨1201923077,0,300480769,0,0,4535508586,0,33386752⟩⟩
private theorem uBNQ:Valid FKU/\Priced FKU:=
  ub9 FKU (by decide +kernel) (ub8 FKU ⟨0,0,300480768,0,0⟩ ⟨300480768,0,0,0,0⟩ (by decide +kernel))
theorem uDaH:Covers 6 4 8 9 0 (9437173/1048575) (9742309301/1073740800):=
  wce FKU uBNQ.1 uBNQ.2
noncomputable def Fhp:Plan:=⟨(9742309301/1073740800),(4683/512),2,10,6,4,8,9,0,104014837,9590775,956498887,10000000000,35216581195968,(8634001729453/0x1008d90ff8000000),⟨2899453941,401234568,423937559,0,0,22702991,0,2522555⟩⟩
private theorem uBNR:Valid Fhp/\Priced Fhp:=
  ub9 Fhp (by decide +kernel) (ub8 Fhp ⟨0,0,22702991,0,0⟩ ⟨423937559,0,4,0,0⟩ (by decide +kernel))
theorem uDaI:Covers 6 4 8 9 0 (9742309301/1073740800) (4683/512):=
  wce Fhp uBNR.1 uBNR.2
theorem uDaG:Covers 6 4 8 9 0 (9437173/1048575) (4683/512):=(join uDaH uDaI)
noncomputable def Vc0:Plan:=⟨(4683/512),(9443/1024),2,10,6,4,8,9,0,103857141,9669623,956498887,10000000000,35216581195968,(8627616460717/0x1008d90ff8000000),⟨2899453941,401234568,423937559,0,0,22702991,0,2522555⟩⟩
private theorem uBNS:Valid Vc0/\Priced Vc0:=
  ub9 Vc0 (by decide +kernel) (ub8 Vc0 ⟨0,0,22702991,0,0⟩ ⟨423937559,0,4,0,0⟩ (by decide +kernel))
theorem uDaK:Covers 6 4 8 9 0 (4683/512) (9443/1024):=
  wce Vc0 uBNS.1 uBNS.2
noncomputable def VzC:Plan:=⟨(9443/1024),(595/64),2,10,6,4,8,9,0,103699445,9748471,952755249,10000000000,35216581195968,(477826203827/0xe32790c4000000),⟨2899453941,401234568,423937559,0,0,22702991,0,2522555⟩⟩
private theorem uBNT:Valid VzC/\Priced VzC:=
  ub9 VzC (by decide +kernel) (ub8 VzC ⟨0,0,22702991,0,0⟩ ⟨423937559,0,4,0,0⟩ (by decide +kernel))
theorem uDaL:Covers 6 4 8 9 0 (9443/1024) (595/64):=
  wce VzC uBNT.1 uBNT.2
theorem uDaJ:Covers 6 4 8 9 0 (4683/512) (595/64):=(join uDaK uDaL)
noncomputable def Vlk:Plan:=⟨(595/64),(4801/512),2,10,6,4,8,9,0,103531509,9832439,952755249,10000000000,35216581195968,(477455904947/0xe32790c4000000),⟨2899453941,401234568,423937559,0,0,22702991,0,2522555⟩⟩
private theorem uBNU:Valid Vlk/\Priced Vlk:=
  ub9 Vlk (by decide +kernel) (ub8 Vlk ⟨0,0,22702991,0,0⟩ ⟨423937559,0,4,0,0⟩ (by decide +kernel))
theorem uDaN:Covers 6 4 8 9 0 (595/64) (4801/512):=
  wce Vlk uBNU.1 uBNU.2
noncomputable def FCS:Plan:=⟨(4801/512),(2421/256),2,10,6,4,8,9,0,103363573,9916407,952755249,10000000000,35216581195968,(477085606067/0xe32790c4000000),⟨2899453941,401234568,423937559,0,0,22702991,0,2522555⟩⟩
private theorem uBNV:Valid FCS/\Priced FCS:=
  ub9 FCS (by decide +kernel) (ub8 FCS ⟨0,0,22702991,0,0⟩ ⟨423937559,0,4,0,0⟩ (by decide +kernel))
theorem uDaO:Covers 6 4 8 9 0 (4801/512) (2421/256):=
  wce FCS uBNV.1 uBNV.2
theorem uDaM:Covers 6 4 8 9 0 (595/64) (2421/256):=(join uDaN uDaO)
noncomputable def FhR:Plan:=⟨(2421/256),(2377/250),2,10,6,4,8,9,0,103256683,9969852,949040800,10000000000,35216581195968,(476849913617/0xe244da80000000),⟨2899453941,401234568,423937559,0,0,22702991,0,2522555⟩⟩
private theorem uBNW:Valid FhR/\Priced FhR:=
  ub9 FhR (by decide +kernel) (ub8 FhR ⟨0,0,22702991,0,0⟩ ⟨423937559,0,4,0,0⟩ (by decide +kernel))
theorem uDaP:Covers 6 4 8 9 0 (2421/256) (2377/250):=
  wce FhR uBNW.1 uBNW.2
theorem Vze:Covers 6 4 8 9 0 (9437173/1048575) (2377/250):=(join (join uDaG uDaJ) (join uDaM uDaP))
noncomputable def FWK:Plan:=⟨(8388598/1048575),(8651791301/1073740800),2,10,6,4,6,8,0,106298357,8449015,971772335,10000000000,34583333343040,(2192551969577/0x412993e4e000000),⟨2994791667,425347222,714699074,0,0,0,289351852,36168981⟩⟩
private theorem uBNX:Valid FWK/\Priced FWK:=
  ub9 FWK (by decide +kernel) (ub8 FWK ⟨0,0,0,289351848,0⟩ ⟨714699070,0,0,0,0⟩ (by decide +kernel))
theorem uDaR:Covers 6 4 6 8 0 (8388598/1048575) (8651791301/1073740800):=
  wce FWK uBNX.1 uBNX.2
noncomputable def Va9:Plan:=⟨(8651791301/1073740800),(4155/512),2,10,6,4,6,8,0,106177523,8509432,971772335,10000000000,34583333349120,(8765112610613/0x104a64f938000000),⟨868055556,0,289351852,0,0,0,289351852,36168981⟩⟩
private theorem uBNY:Valid Va9/\Priced Va9:=
  ub9 Va9 (by decide +kernel) (ub8 Va9 ⟨0,0,0,289351848,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDaS:Covers 6 4 6 8 0 (8651791301/1073740800) (4155/512):=
  wce Va9 uBNY.1 uBNY.2
theorem uDaQ:Covers 6 4 6 8 0 (8388598/1048575) (4155/512):=(join uDaR uDaS)
noncomputable def Vqh:Plan:=⟨(4155/512),(8369/1024),2,10,6,4,6,8,0,106056691,8569848,971772335,10000000000,34583333349120,(8760017427253/0x104a64f938000000),⟨868055556,0,289351852,0,0,0,289351852,36168981⟩⟩
private theorem uBNZ:Valid Vqh/\Priced Vqh:=
  ub9 Vqh (by decide +kernel) (ub8 Vqh ⟨0,0,0,289351848,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDaU:Covers 6 4 6 8 0 (4155/512) (8369/1024):=
  wce Vqh uBNZ.1 uBNZ.2
noncomputable def VlN:Plan:=⟨(8369/1024),(2107/256),2,10,6,4,6,8,0,105935859,8630264,971772335,10000000000,34583333349120,(2918307414631/0x56e21a868000000),⟨868055556,0,289351852,0,0,0,289351852,36168981⟩⟩
private theorem uBNa:Valid VlN/\Priced VlN:=
  ub9 VlN (by decide +kernel) (ub8 VlN ⟨0,0,0,289351848,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDaV:Covers 6 4 6 8 0 (8369/1024) (2107/256):=
  wce VlN uBNa.1 uBNa.2
theorem uDaT:Covers 6 4 6 8 0 (4155/512) (2107/256):=(join uDaU uDaV)
noncomputable def VDz:Plan:=⟨(2107/256),(4245/512),2,10,6,4,6,8,0,105808883,8693752,967908426,10000000000,34416666677760,(2182084442069/0x40e73fd34000000),⟨0,0,0,0,0,289351852,0,36168981⟩⟩
private theorem uBNb:Valid VDz/\Priced VDz:=
  ub9 VDz (by decide +kernel) (ub8 VDz ⟨0,0,289351848,0,0⟩ ⟨0,0,289351848,0,0⟩ (by decide +kernel))
theorem uDaX:Covers 6 4 6 8 0 (2107/256) (4245/512):=
  wce VDz uBNb.1 uBNb.2
noncomputable def Vx2:Plan:=⟨(4245/512),(1069/128),2,10,6,4,6,8,0,105681907,8757240,967908426,10000000000,34416666677760,(2180771827669/0x40e73fd34000000),⟨0,0,0,0,0,289351852,0,36168981⟩⟩
private theorem uBNc:Valid Vx2/\Priced Vx2:=
  ub9 Vx2 (by decide +kernel) (ub8 Vx2 ⟨0,0,289351848,0,0⟩ ⟨0,0,289351848,0,0⟩ (by decide +kernel))
theorem uDaY:Covers 6 4 6 8 0 (4245/512) (1069/128):=
  wce Vx2 uBNc.1 uBNc.2
theorem uDaW:Covers 6 4 6 8 0 (2107/256) (1069/128):=(join uDaX uDaY)
noncomputable def FRY:Plan:=⟨(1069/128),(8617/1024),2,10,6,4,6,8,0,105548787,8823800,967908426,10000000000,34416666677760,(80718359247/0x267612dc000000),⟨0,0,0,0,0,289351852,0,36168981⟩⟩
private theorem uBNd:Valid FRY/\Priced FRY:=
  ub9 FRY (by decide +kernel) (ub8 FRY ⟨0,0,289351848,0,0⟩ ⟨0,0,289351848,0,0⟩ (by decide +kernel))
theorem uDaa:Covers 6 4 6 8 0 (1069/128) (8617/1024):=
  wce FRY uBNd.1 uBNd.2
noncomputable def Vh7:Plan:=⟨(8617/1024),(4341/512),2,10,6,4,6,8,0,105415667,8890360,967908426,10000000000,34416666677760,(2178019571669/0x40e73fd34000000),⟨0,0,0,0,0,289351852,0,36168981⟩⟩
private theorem uBNe:Valid Vh7/\Priced Vh7:=
  ub9 Vh7 (by decide +kernel) (ub8 Vh7 ⟨0,0,289351848,0,0⟩ ⟨0,0,289351848,0,0⟩ (by decide +kernel))
theorem uDab:Covers 6 4 6 8 0 (8617/1024) (4341/512):=
  wce Vh7 uBNe.1 uBNe.2
theorem uDaZ:Covers 6 4 6 8 0 (1069/128) (4341/512):=(join uDaa uDab)
noncomputable def FjI:Plan:=⟨(4341/512),(17/2),2,10,6,4,6,8,0,105370611,8912888,967908426,10000000000,34416666677760,(725851268423/97432852387332096),⟨0,0,0,0,0,289351852,0,36168981⟩⟩
private theorem uBNf:Valid FjI/\Priced FjI:=
  ub9 FjI (by decide +kernel) (ub8 FjI ⟨0,0,289351848,0,0⟩ ⟨0,0,289351848,0,0⟩ (by decide +kernel))
theorem uDac:Covers 6 4 6 8 0 (4341/512) (17/2):=
  wce FjI uBNf.1 uBNf.2
theorem FUk:Covers 6 4 6 8 0 (8388598/1048575) (17/2):=(join (join uDaQ uDaT) (join uDaW (join uDaZ uDac)))
noncomputable def VCa:Plan:=⟨(8388598/1048575),(8651791301/1073740800),2,10,6,4,7,8,0,106298357,8449015,971772335,10000000000,34583333343040,(2192551969577/0x412993e4e000000),⟨2994791667,425347222,714699074,0,0,4281636246,0,36168981⟩⟩
private theorem uBNg:Valid VCa/\Priced VCa:=
  ub9 VCa (by decide +kernel) (ub8 VCa ⟨0,0,289351848,0,0⟩ ⟨714699070,0,0,0,0⟩ (by decide +kernel))
theorem uDae:Covers 6 4 7 8 0 (8388598/1048575) (8651791301/1073740800):=
  wce VCa uBNg.1 uBNg.2
noncomputable def FuV:Plan:=⟨(8651791301/1073740800),(4155/512),2,10,6,4,7,8,0,106177523,8509432,971772335,10000000000,34583333349120,(8765112610613/0x104a64f938000000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNh:Valid FuV/\Priced FuV:=
  ub9 FuV (by decide +kernel) (ub8 FuV ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDaf:Covers 6 4 7 8 0 (8651791301/1073740800) (4155/512):=
  wce FuV uBNh.1 uBNh.2
theorem uDad:Covers 6 4 7 8 0 (8388598/1048575) (4155/512):=(join uDae uDaf)
noncomputable def FUf:Plan:=⟨(4155/512),(8369/1024),2,10,6,4,7,8,0,106056691,8569848,971772335,10000000000,34583333349120,(8760017427253/0x104a64f938000000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNi:Valid FUf/\Priced FUf:=
  ub9 FUf (by decide +kernel) (ub8 FUf ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDah:Covers 6 4 7 8 0 (4155/512) (8369/1024):=
  wce FUf uBNi.1 uBNi.2
noncomputable def FrQ:Plan:=⟨(8369/1024),(2107/256),2,10,6,4,7,8,0,105935859,8630264,971772335,10000000000,34583333349120,(2918307414631/0x56e21a868000000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNj:Valid FrQ/\Priced FrQ:=
  ub9 FrQ (by decide +kernel) (ub8 FrQ ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDai:Covers 6 4 7 8 0 (8369/1024) (2107/256):=
  wce FrQ uBNj.1 uBNj.2
theorem uDag:Covers 6 4 7 8 0 (4155/512) (2107/256):=(join uDah uDai)
noncomputable def FWA:Plan:=⟨(2107/256),(4245/512),2,10,6,4,7,8,0,105808883,8693752,967908426,10000000000,34583333349120,(2182084442069/0x40e73fd34000000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNk:Valid FWA/\Priced FWA:=
  ub9 FWA (by decide +kernel) (ub8 FWA ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDak:Covers 6 4 7 8 0 (2107/256) (4245/512):=
  wce FWA uBNk.1 uBNk.2
noncomputable def VAM:Plan:=⟨(4245/512),(1069/128),2,10,6,4,7,8,0,105681907,8757240,967908426,10000000000,34583333349120,(2180771827669/0x40e73fd34000000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNl:Valid VAM/\Priced VAM:=
  ub9 VAM (by decide +kernel) (ub8 VAM ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDal:Covers 6 4 7 8 0 (4245/512) (1069/128):=
  wce VAM uBNl.1 uBNl.2
theorem uDaj:Covers 6 4 7 8 0 (2107/256) (1069/128):=(join uDak uDal)
noncomputable def Va8:Plan:=⟨(1069/128),(8617/1024),2,10,6,4,7,8,0,105548787,8823800,967908426,10000000000,34583333349120,(80718359247/0x267612dc000000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNm:Valid Va8/\Priced Va8:=
  ub9 Va8 (by decide +kernel) (ub8 Va8 ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDan:Covers 6 4 7 8 0 (1069/128) (8617/1024):=
  wce Va8 uBNm.1 uBNm.2
noncomputable def FBE:Plan:=⟨(8617/1024),(4341/512),2,10,6,4,7,8,0,105415667,8890360,967908426,10000000000,34583333349120,(2178019571669/0x40e73fd34000000),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNn:Valid FBE/\Priced FBE:=
  ub9 FBE (by decide +kernel) (ub8 FBE ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDao:Covers 6 4 7 8 0 (8617/1024) (4341/512):=
  wce FBE uBNn.1 uBNn.2
theorem uDam:Covers 6 4 7 8 0 (1069/128) (4341/512):=(join uDan uDao)
noncomputable def VuI:Plan:=⟨(4341/512),(17/2),2,10,6,4,7,8,0,105370611,8912888,967908426,10000000000,34583333349120,(725851268423/97432852387332096),⟨868055556,0,289351852,0,0,289351852,0,36168981⟩⟩
private theorem uBNo:Valid VuI/\Priced VuI:=
  ub9 VuI (by decide +kernel) (ub8 VuI ⟨0,0,289351848,0,0⟩ ⟨289351848,0,0,0,0⟩ (by decide +kernel))
theorem uDap:Covers 6 4 7 8 0 (4341/512) (17/2):=
  wce VuI uBNo.1 uBNo.2
theorem Vnc:Covers 6 4 7 8 0 (8388598/1048575) (17/2):=(join (join uDad uDag) (join uDaj (join uDam uDap)))
noncomputable def Fqt:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,6,10,12,0,97784829,12705779,913429484,10000000000,35260000007168,(4140919286765/0x7a801cd30000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBNp:Valid Fqt/\Priced Fqt:=
  ub9 Fqt (by decide +kernel) (ub8 Fqt ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDar:Covers 10 6 10 12 0 (12582898/1048575) (1626339697/134217600):=
  wce Fqt uBNp.1 uBNp.2
noncomputable def Fwa:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,6,10,12,0,97539067,12828660,913429484,10000000000,35260000007168,(435424913101/0xce510820000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBNq:Valid Fwa/\Priced Fwa:=
  ub9 Fwa (by decide +kernel) (ub8 Fwa ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDas:Covers 10 6 10 12 0 (1626339697/134217600) (783/64):=
  wce Fwa uBNq.1 uBNq.2
theorem uDaq:Covers 10 6 10 12 0 (12582898/1048575) (783/64):=(join uDar uDas)
noncomputable def FPc:Plan:=⟨(783/64),(12649/1024),2,10,10,6,10,12,0,97291259,12952564,910014791,10000000000,35260000007168,(687203195155/91605088270811136),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBNr:Valid FPc/\Priced FPc:=
  ub9 FPc (by decide +kernel) (ub8 FPc ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDau:Covers 10 6 10 12 0 (783/64) (12649/1024):=
  wce FPc uBNr.1 uBNr.2
noncomputable def VCy:Plan:=⟨(12649/1024),(6385/512),2,10,10,6,10,12,0,97043451,13076468,910014791,10000000000,35260000007168,(98068885397/0x2e7e0c86000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBNs:Valid VCy/\Priced VCy:=
  ub9 VCy (by decide +kernel) (ub8 VCy ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDav:Covers 10 6 10 12 0 (12649/1024) (6385/512):=
  wce VCy uBNs.1 uBNs.2
theorem uDat:Covers 10 6 10 12 0 (783/64) (6385/512):=(join uDau uDav)
noncomputable def FSa:Plan:=⟨(6385/512),(25/2),2,10,10,6,10,12,0,96982011,13107188,910014791,10000000000,35260000007168,(686303438099/91605088270811136),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBNt:Valid FSa/\Priced FSa:=
  ub9 FSa (by decide +kernel) (ub8 FSa ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDaw:Covers 10 6 10 12 0 (6385/512) (25/2):=
  wce FSa uBNt.1 uBNt.2
theorem VvF:Covers 10 6 10 12 0 (12582898/1048575) (25/2):=(join uDaq (join uDat uDaw))
noncomputable def VwB:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,6,11,12,0,97784829,12705779,913429484,10000000000,35260000007168,(4140919286765/0x7a801cd30000000),⟨78125000,8680556,8680556,0,36349826,4446844421,0,0⟩⟩
private theorem uBGc:Valid VwB/\Priced VwB:=
  ub9 VwB (by decide +kernel) (ub8 VwB ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQZ:Covers 10 6 11 12 0 (12582898/1048575) (1626339697/134217600):=
  wce VwB uBGc.1 uBGc.2
noncomputable def VdL:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,6,11,12,0,97539067,12828660,913429484,10000000000,35260000007168,(435424913101/0xce510820000000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBGd:Valid VdL/\Priced VdL:=
  ub9 VdL (by decide +kernel) (ub8 VdL ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQa:Covers 10 6 11 12 0 (1626339697/134217600) (783/64):=
  wce VdL uBGd.1 uBGd.2
theorem uDQY:Covers 10 6 11 12 0 (12582898/1048575) (783/64):=(join uDQZ uDQa)
noncomputable def Vzz:Plan:=⟨(783/64),(12649/1024),2,10,10,6,11,12,0,97291259,12952564,910014791,10000000000,35260000007168,(687203195155/91605088270811136),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBGe:Valid Vzz/\Priced Vzz:=
  ub9 Vzz (by decide +kernel) (ub8 Vzz ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQc:Covers 10 6 11 12 0 (783/64) (12649/1024):=
  wce Vzz uBGe.1 uBGe.2
noncomputable def FrM:Plan:=⟨(12649/1024),(6385/512),2,10,10,6,11,12,0,97043451,13076468,910014791,10000000000,35260000007168,(98068885397/0x2e7e0c86000000),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBGf:Valid FrM/\Priced FrM:=
  ub9 FrM (by decide +kernel) (ub8 FrM ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQd:Covers 10 6 11 12 0 (12649/1024) (6385/512):=
  wce FrM uBGf.1 uBGf.2
theorem uDQb:Covers 10 6 11 12 0 (783/64) (6385/512):=(join uDQc uDQd)
noncomputable def VdX:Plan:=⟨(6385/512),(25/2),2,10,10,6,11,12,0,96982011,13107188,910014791,10000000000,35260000007168,(686303438099/91605088270811136),⟨78125000,8680556,8680556,0,36349826,36349826,0,0⟩⟩
private theorem uBGg:Valid VdX/\Priced VdX:=
  ub9 VdX (by decide +kernel) (ub8 VdX ⟨0,0,36349826,0,36349826⟩ ⟨8680556,0,36349826,0,36349826⟩ (by decide +kernel))
theorem uDQe:Covers 10 6 11 12 0 (6385/512) (25/2):=
  wce VdX uBGg.1 uBGg.2
theorem uBiK:Covers 10 6 11 12 0 (12582898/1048575) (25/2):=(join uDQY (join uDQb uDQe))
noncomputable def VhD:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,8,10,12,1,97784829,12705779,913429484,10000000000,35260000007168,(4140919286765/0x7a801cd30000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBGh:Valid VhD/\Priced VhD:=
  ub9 VhD (by decide +kernel) (ub8 VhD ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDQg:Covers 10 8 10 12 1 (12582898/1048575) (1626339697/134217600):=
  wce VhD uBGh.1 uBGh.2
noncomputable def FSr:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,8,10,12,1,97539067,12828660,913429484,10000000000,35260000007168,(435424913101/0xce510820000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBGi:Valid FSr/\Priced FSr:=
  ub9 FSr (by decide +kernel) (ub8 FSr ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDQh:Covers 10 8 10 12 1 (1626339697/134217600) (783/64):=
  wce FSr uBGi.1 uBGi.2
theorem uDQf:Covers 10 8 10 12 1 (12582898/1048575) (783/64):=(join uDQg uDQh)
noncomputable def Vvj:Plan:=⟨(783/64),(12649/1024),2,10,10,8,10,12,1,97291259,12952564,910014791,10000000000,35242105415168,(687203195155/91605088270811136),⟨0,0,0,0,26641310,5482456,26641310,456871⟩⟩
private theorem uBGj:Valid Vvj/\Priced Vvj:=
  ub9 Vvj (by decide +kernel) (ub8 Vvj ⟨0,0,5482456,26641306,26641310⟩ ⟨0,0,5482456,26641306,26641310⟩ (by decide +kernel))
theorem uDQj:Covers 10 8 10 12 1 (783/64) (12649/1024):=
  wce Vvj uBGj.1 uBGj.2
noncomputable def VdB:Plan:=⟨(12649/1024),(6385/512),2,10,10,8,10,12,1,97043451,13076468,910014791,10000000000,35242105415168,(98068885397/0x2e7e0c86000000),⟨0,0,0,0,26641310,5482456,26641310,456871⟩⟩
private theorem uBGk:Valid VdB/\Priced VdB:=
  ub9 VdB (by decide +kernel) (ub8 VdB ⟨0,0,5482456,26641306,26641310⟩ ⟨0,0,5482456,26641306,26641310⟩ (by decide +kernel))
theorem uDQk:Covers 10 8 10 12 1 (12649/1024) (6385/512):=
  wce VdB uBGk.1 uBGk.2
theorem uDQi:Covers 10 8 10 12 1 (783/64) (6385/512):=(join uDQj uDQk)
noncomputable def FXb:Plan:=⟨(6385/512),(25/2),2,10,10,8,10,12,1,96982011,13107188,910014791,10000000000,35242105415168,(686303438099/91605088270811136),⟨0,0,0,0,26641310,5482456,26641310,456871⟩⟩
private theorem uBGl:Valid FXb/\Priced FXb:=
  ub9 FXb (by decide +kernel) (ub8 FXb ⟨0,0,5482456,26641306,26641310⟩ ⟨0,0,5482456,26641306,26641310⟩ (by decide +kernel))
theorem uDQl:Covers 10 8 10 12 1 (6385/512) (25/2):=
  wce FXb uBGl.1 uBGl.2
theorem uBiL:Covers 10 8 10 12 1 (12582898/1048575) (25/2):=(join uDQf (join uDQi uDQl))
end ProximityPrize.SubmissionBinaryLower.uje
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def xoS:Plan:=⟨(21/2),(2711/256),2,10,8,4,8,10,0,100987895,11104246,934468185,10000000000,35245714285504,(33030017659/0xfaa4d69080000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem zSI:Valid xoS/\Priced xoS:=
  ub9 xoS (by decide +kernel) (ub8 xoS ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem qqC:Covers 8 4 8 10 0 (21/2) (2711/256):=
  wce xoS zSI.1 zSI.2
noncomputable def xgB:Plan:=⟨(2711/256),(1367/128),2,10,8,4,8,10,0,100799479,11198454,934468185,10000000000,35245714285504,(6600400511/881874820399104),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem zTo:Valid xgB/\Priced xgB:=
  ub9 xgB (by decide +kernel) (ub8 xgB ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem qwa:Covers 8 4 8 10 0 (2711/256) (1367/128):=
  wce xgB zTo.1 zTo.2
theorem uDY7:Covers 8 4 8 10 0 (21/2) (1367/128):=join qqC qwa
noncomputable def Vi0:Plan:=⟨(1367/128),(2757/256),2,10,8,4,8,10,0,100611063,11292662,930894690,10000000000,35245714285504,(38991652401/5205940429127680),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBMf:Valid Vi0/\Priced Vi0:=
  ub9 Vi0 (by decide +kernel) (ub8 Vi0 ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZH:Covers 8 4 8 10 0 (1367/128) (2757/256):=
  wce Vi0 uBMf.1 uBMf.2
noncomputable def VtM:Plan:=⟨(2757/256),(695/64),2,10,8,4,8,10,0,100422647,11386870,930894690,10000000000,35245714285504,(0xf4e9faa72b/0x1f35eee72000000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBMg:Valid VtM/\Priced VtM:=
  ub9 VtM (by decide +kernel) (ub8 VtM ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZI:Covers 8 4 8 10 0 (2757/256) (695/64):=
  wce VtM uBMg.1 uBMg.2
theorem uDZG:Covers 8 4 8 10 0 (1367/128) (695/64):=(join uDZH uDZI)
noncomputable def xhv:Plan:=⟨(695/64),(1401/128),2,10,8,4,8,10,0,100242423,11476982,930894690,10000000000,35245714283520,(116784288403/0x377c5362000000),⟨31001984,0,6200397,0,25531046,0,31731443,620040⟩⟩
private theorem zSS:Valid xhv/\Priced xhv:=
  ub9 xhv (by decide +kernel) (ub8 xhv ⟨0,0,0,31731443,25531043⟩ ⟨6200397,0,0,25531049,25531046⟩ (by decide +kernel))
theorem qq9:Covers 8 4 8 10 0 (695/64) (1401/128):=
  wce xhv zSS.1 zSS.2
noncomputable def xgH:Plan:=⟨(1401/128),(353/32),2,10,8,4,8,10,0,100062201,11567093,927348421,10000000000,35245714283520,(350073220739/0xa5d2a44f000000),⟨31001984,0,6200397,0,25531046,0,31731443,620040⟩⟩
private theorem zSf:Valid xgH/\Priced xgH:=
  ub9 xgH (by decide +kernel) (ub8 xgH ⟨0,0,0,31731443,25531043⟩ ⟨6200397,0,0,25531049,25531046⟩ (by decide +kernel))
theorem qqn:Covers 8 4 8 10 0 (1401/128) (353/32):=
  wce xgH zSf.1 zSf.2
theorem uDZJ:Covers 8 4 8 10 0 (695/64) (353/32):=join qq9 qqn
noncomputable def Vhf:Plan:=⟨(353/32),(89/8),2,10,8,4,8,10,0,99865593,11665397,927348421,10000000000,35245714283520,(116589383553/0x374636c5000000),⟨31001984,0,6200397,0,25531046,0,31731443,620040⟩⟩
private theorem uBMi:Valid Vhf/\Priced Vhf:=
  ub9 Vhf (by decide +kernel) (ub8 Vhf ⟨0,0,0,31731443,25531043⟩ ⟨6200397,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZL:Covers 8 4 8 10 0 (353/32) (89/8):=
  wce Vhf uBMi.1 uBMi.2
noncomputable def FNu:Plan:=⟨(89/8),(359/32),2,10,8,4,8,10,0,99668985,11763701,927348421,10000000000,35242142854848,(349463080579/0xa5d2a44f000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMj:Valid FNu/\Priced FNu:=
  ub9 FNu (by decide +kernel) (ub8 FNu ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZM:Covers 8 4 8 10 0 (89/8) (359/32):=
  wce FNu uBMj.1 uBMj.2
theorem uDZK:Covers 8 4 8 10 0 (353/32) (359/32):=(join uDZL uDZM)
noncomputable def xhw:Plan:=⟨(359/32),(2897/256),2,10,8,4,8,10,0,99464185,11866101,923829069,10000000000,35242142854848,(0xf35503d15f/0x1ef949db5000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem zUR:Valid xhw/\Priced xhw:=
  ub9 xhw (by decide +kernel) (ub8 xhw ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem qrX:Covers 8 4 8 10 0 (359/32) (2897/256):=
  wce xhw zUR.1 zUR.2
noncomputable def xhl:Plan:=⟨(2897/256),(1461/128),2,10,8,4,8,10,0,99259385,11968501,923829069,10000000000,35242142854848,(0xf31d5cf15f/0x1ef949db5000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem zSP:Valid xhl/\Priced xhl:=
  ub9 xhl (by decide +kernel) (ub8 xhl ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem qwc:Covers 8 4 8 10 0 (2897/256) (1461/128):=
  wce xhl zSP.1 zSP.2
theorem uDZN:Covers 8 4 8 10 0 (359/32) (1461/128):=join qrX qwc
noncomputable def xoD:Plan:=⟨(1461/128),(737/64),2,10,8,4,8,10,0,99046393,12074997,920336329,10000000000,35242142854848,(0xf2e37c315f/0x1edb4f611000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem zR6:Valid xoD/\Priced xoD:=
  ub9 xoD (by decide +kernel) (ub8 xoD ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem qtT:Covers 8 4 8 10 0 (1461/128) (737/64):=
  wce xoD zR6.1 zR6.2
noncomputable def xj5:Plan:=⟨(737/64),(1487/128),2,10,8,4,8,10,0,98833401,12181493,920336329,10000000000,35242142854848,(347409207413/0xa491a75b000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem zUJ:Valid xj5/\Priced xj5:=
  ub9 xj5 (by decide +kernel) (ub8 xj5 ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem quu:Covers 8 4 8 10 0 (737/64) (1487/128):=
  wce xj5 zUJ.1 zUJ.2
theorem uDZO:Covers 8 4 8 10 0 (1461/128) (1487/128):=join qtT quu
noncomputable def xjv:Plan:=⟨(1487/128),(3001/256),2,10,8,4,8,10,0,98612217,12292085,920336329,10000000000,35242142854848,(347073081461/0xa491a75b000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem zSW:Valid xjv/\Priced xjv:=
  ub9 xjv (by decide +kernel) (ub8 xjv ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem qvo:Covers 8 4 8 10 0 (1487/128) (3001/256):=
  wce xjv zSW.1 zSW.2
noncomputable def qX3:Plan:=⟨(3001/256),(757/64),2,10,8,4,8,10,0,98391033,12402677,916869899,10000000000,35242142854848,(2075864785573/0x3d7b1d6c6000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem zU2:Valid qX3/\Priced qX3:=
  ub9 qX3 (by decide +kernel) (ub8 qX3 ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem qwb:Covers 8 4 8 10 0 (3001/256) (757/64):=
  wce qX3 zU2.1 zU2.2
theorem uDZP:Covers 8 4 8 10 0 (1487/128) (757/64):=join qvo qwb
noncomputable def FXv:Plan:=⟨(757/64),(191/16),2,10,8,4,8,10,0,98161657,12517365,916869899,10000000000,35242142854848,(2073819583141/0x3d7b1d6c6000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMn:Valid FXv/\Priced FXv:=
  ub9 FXv (by decide +kernel) (ub8 FXv ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZR:Covers 8 4 8 10 0 (757/64) (191/16):=
  wce FXv uBMn.1 uBMn.2
noncomputable def Vy7:Plan:=⟨(191/16),(771/64),2,10,8,4,8,10,0,97932283,12632052,913429484,10000000000,35242142854848,(8287097594167/0xf50039a60000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMo:Valid Vy7/\Priced Vy7:=
  ub9 Vy7 (by decide +kernel) (ub8 Vy7 ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZS:Covers 8 4 8 10 0 (191/16) (771/64):=
  wce Vy7 uBMo.1 uBMo.2
theorem uDZQ:Covers 8 4 8 10 0 (757/64) (771/64):=(join uDZR uDZS)
noncomputable def xiW:Plan:=⟨(771/64),(389/32),2,10,8,4,8,10,0,97702907,12746740,913429484,10000000000,35242142854848,(8278916784439/0xf50039a60000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem zUM:Valid xiW/\Priced xiW:=
  ub9 xiW (by decide +kernel) (ub8 xiW ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem qqE:Covers 8 4 8 10 0 (771/64) (389/32):=
  wce xiW zUM.1 zUM.2
noncomputable def xdA:Plan:=⟨(389/32),(785/64),2,10,8,4,8,10,0,97473531,12861428,910014791,10000000000,35242142854848,(98247645077/0x2e7e0c86000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem zUt:Valid xdA/\Priced xdA:=
  ub9 xdA (by decide +kernel) (ub8 xdA ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem qxp:Covers 8 4 8 10 0 (389/32) (785/64):=
  wce xdA zUt.1 zUt.2
theorem uDZT:Covers 8 4 8 10 0 (771/64) (785/64):=join qqE qxp
noncomputable def xi1:Plan:=⟨(785/64),(99/8),2,10,8,4,8,10,0,97244155,12976116,910014791,10000000000,35242142854848,(32717435527/0xf7f5982000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem zTh:Valid xi1/\Priced xi1:=
  ub9 xi1 (by decide +kernel) (ub8 xi1 ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem qvK:Covers 8 4 8 10 0 (785/64) (99/8):=
  wce xi1 zTh.1 zTh.2
noncomputable def xi8:Plan:=⟨(99/8),(799/64),2,10,8,4,8,10,0,97014779,13090804,910014791,10000000000,35242142854848,(98056968085/0x2e7e0c86000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem zS5:Valid xi8/\Priced xi8:=
  ub9 xi8 (by decide +kernel) (ub8 xi8 ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem qtP:Covers 8 4 8 10 0 (99/8) (799/64):=
  wce xi8 zS5.1 zS5.2
theorem uDZU:Covers 8 4 8 10 0 (785/64) (799/64):=join qvK qtP
noncomputable def xkt:Plan:=⟨(799/64),(403/32),2,11,8,4,8,10,0,102692683,13205492,870944355,10000000000,38940000000576,(930146936983/0x175c4cdfc000000),⟨859375000,95486111,95486111,0,0,0,0,0⟩⟩
private theorem zR9:Valid xkt/\Priced xkt:=
  ub9 xkt (by decide +kernel) (ub8 xkt ⟨0,0,0,0,0⟩ ⟨95486111,0,0,0,0⟩ (by decide +kernel))
theorem qs6:Covers 8 4 8 10 0 (799/64) (403/32):=
  wce xkt zR9.1 zR9.2
noncomputable def xaE:Plan:=⟨(403/32),(813/64),2,11,8,4,8,10,0,102463307,13320180,867839381,10000000000,38940000000576,(4646279228147/0x7462e68f4000000),⟨859375000,95486111,95486111,0,0,0,0,0⟩⟩
private theorem zUb:Valid xaE/\Priced xaE:=
  ub9 xaE (by decide +kernel) (ub8 xaE ⟨0,0,0,0,0⟩ ⟨95486111,0,0,0,0⟩ (by decide +kernel))
theorem qsV:Covers 8 4 8 10 0 (403/32) (813/64):=
  wce xaE zUb.1 zUb.2
theorem uDY8:Covers 8 4 8 10 0 (799/64) (813/64):=join qs6 qsV
noncomputable def Fq9:Plan:=⟨(813/64),(205/16),2,10,8,4,8,10,0,96326651,13434868,903261429,10000000000,35242142854848,(390252541633/0xb896e348000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMa:Valid Fq9/\Priced Fq9:=
  ub9 Fq9 (by decide +kernel) (ub8 Fq9 ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZA:Covers 8 4 8 10 0 (813/64) (205/16):=
  wce Fq9 uBMa.1 uBMa.2
noncomputable def VEc:Plan:=⟨(205/16),(827/64),2,10,8,4,8,10,0,96097275,13549556,903261429,10000000000,35242142854848,(129959935211/0x3d87a118000000),⟨0,0,0,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBMb:Valid VEc/\Priced VEc:=
  ub9 VEc (by decide +kernel) (ub8 VEc ⟨0,0,6200397,25531046,25531043⟩ ⟨0,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDZB:Covers 8 4 8 10 0 (205/16) (827/64):=
  wce VEc uBMb.1 uBMb.2
theorem uDY9:Covers 8 4 8 10 0 (813/64) (827/64):=(join uDZA uDZB)
noncomputable def Vry:Plan:=⟨(827/64),(417/32),1,8,8,4,8,10,0,77470350,13664243,1033668713,10000000000,23193392857216,(2039152829489/0x8aa032ec4000000),⟨683593750,75954861,75954861,0,0,689794147,0,68979415⟩⟩
private theorem uBMc:Valid Vry/\Priced Vry:=
  ub9 Vry (by decide +kernel) (ub8 Vry ⟨0,0,689794147,0,0⟩ ⟨75954861,0,689794147,0,0⟩ (by decide +kernel))
theorem uDZD:Covers 8 4 8 10 0 (827/64) (417/32):=
  wce Vry uBMc.1 uBMc.2
noncomputable def VyT:Plan:=⟨(417/32),(841/64),1,8,8,4,8,10,0,77355662,13778931,1033668713,10000000000,23193392857216,(2037903275057/0x8aa032ec4000000),⟨683593750,75954861,75954861,0,0,689794147,0,68979415⟩⟩
private theorem uBMd:Valid VyT/\Priced VyT:=
  ub9 VyT (by decide +kernel) (ub8 VyT ⟨0,0,689794147,0,0⟩ ⟨75954861,0,689794147,0,0⟩ (by decide +kernel))
theorem uDZE:Covers 8 4 8 10 0 (417/32) (841/64):=
  wce VyT uBMd.1 uBMd.2
theorem uDZC:Covers 8 4 8 10 0 (827/64) (841/64):=(join uDZD uDZE)
noncomputable def Vhd:Plan:=⟨(841/64),(1979/100),0,6,8,4,8,10,0,70887359,20751300,880394031,10000000000,18104285725696,(271092836059/0x1a3cdf978000000),⟨1015625000,112847222,112847222,0,0,1401289683,0,140128968⟩⟩
private theorem uBMe:Valid Vhd/\Priced Vhd:=
  ub9 Vhd (by decide +kernel) (ub8 Vhd ⟨0,0,1401289680,0,0⟩ ⟨112847222,0,1401289680,0,0⟩ (by decide +kernel))
theorem uDZF:Covers 8 4 8 10 0 (841/64) (1979/100):=
  wce Vhd uBMe.1 uBMe.2
theorem uBiy:Covers 8 4 8 10 0 (21/2) (1979/100):=(join (join (join uDY7 (join uDZG uDZJ)) (join (join uDZK uDZN) (join uDZO uDZP))) (join (join uDZQ (join uDZT uDZU)) (join (join uDY8 uDY9) (join uDZC uDZF))))
end ProximityPrize.SubmissionBinaryLower.uje
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def xo0:Plan:=⟨(1203/100),(77721/6400),2,10,10,6,9,12,0,97728793,12733797,913429484,10000000000,35260000007168,(2069960005393/0x3d400e698000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem zUq:Valid xo0/\Priced xo0:=
  ub9 xo0 (by decide +kernel) (ub8 xo0 ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem qrz:Covers 10 6 9 12 0 (1203/100) (77721/6400):=
  wce xo0 zUq.1 zUq.2
noncomputable def qXi:Plan:=⟨(77721/6400),(1569/128),2,10,10,6,9,12,0,97489915,12853236,910014791,10000000000,35260000007168,(229260394929/0x6c7b728e000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem zSw:Valid qXi/\Priced qXi:=
  ub9 qXi (by decide +kernel) (ub8 qXi ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem qwo:Covers 10 6 9 12 0 (77721/6400) (1569/128):=
  wce qXi zSw.1 zSw.2
theorem uDZV:Covers 10 6 9 12 0 (1203/100) (1569/128):=join qrz qwo
noncomputable def VsL:Plan:=⟨(1569/128),(99/8),2,10,10,6,9,12,0,97244155,12976116,910014791,10000000000,35260000007168,(32717435527/0xf7f5982000000),⟨78125000,8680556,8680556,0,36349826,0,36349826,0⟩⟩
private theorem uBMs:Valid VsL/\Priced VsL:=
  ub9 VsL (by decide +kernel) (ub8 VsL ⟨0,0,0,36349826,36349826⟩ ⟨8680556,0,0,36349826,36349826⟩ (by decide +kernel))
theorem uDZX:Covers 10 6 9 12 0 (1569/128) (99/8):=
  wce VsL uBMs.1 uBMs.2
noncomputable def Vod:Plan:=⟨(99/8),(1599/128),2,10,10,6,9,12,0,96998395,13098996,910014791,10000000000,35243333367680,(228783702449/0x6c7b728e000000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uBMt:Valid Vod/\Priced Vod:=
  ub9 Vod (by decide +kernel) (ub8 Vod ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uDZY:Covers 10 6 9 12 0 (99/8) (1599/128):=
  wce Vod uBMt.1 uBMt.2
theorem uDZW:Covers 10 6 9 12 0 (1569/128) (1599/128):=(join uDZX uDZY)
noncomputable def qY0:Plan:=⟨(1599/128),(3227/256),2,10,10,6,9,12,0,96760827,13217780,906625534,10000000000,35243333367680,(685659903251/91263914490200064),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem zT4:Valid qY0/\Priced qY0:=
  ub9 qY0 (by decide +kernel) (ub8 qY0 ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem qrI:Covers 10 6 9 12 0 (1599/128) (3227/256):=
  wce qY0 zT4.1 zT4.2
noncomputable def xhm:Plan:=⟨(3227/256),(407/32),2,10,10,6,9,12,0,96523259,13336564,906625534,10000000000,35243333367680,(684968699155/91263914490200064),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem zT7:Valid xhm/\Priced xhm:=
  ub9 xhm (by decide +kernel) (ub8 xhm ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem qqF:Covers 10 6 9 12 0 (3227/256) (407/32):=
  wce xhm zT7.1 zT7.2
theorem uDZZ:Covers 10 6 9 12 0 (1599/128) (407/32):=join qrI qqF
noncomputable def xd3:Plan:=⟨(407/32),(3285/256),2,10,10,6,9,12,0,96285691,13455348,903261429,10000000000,35243333367680,(390185981633/0xb896e348000000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem zSU:Valid xd3/\Priced xd3:=
  ub9 xd3 (by decide +kernel) (ub8 xd3 ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem quQ:Covers 10 6 9 12 0 (407/32) (3285/256):=
  wce xd3 zSU.1 zSU.2
noncomputable def xjX:Plan:=⟨(3285/256),(1657/128),2,10,10,6,9,12,0,96048123,13574132,903261429,10000000000,35243333367680,(14437034579/0x6d62e58000000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem zUp:Valid xjX/\Priced xjX:=
  ub9 xjX (by decide +kernel) (ub8 xjX ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem qus:Covers 10 6 9 12 0 (3285/256) (1657/128):=
  wce xjX zUp.1 zUp.2
theorem uDZa:Covers 10 6 9 12 0 (407/32) (1657/128):=join quQ qus
noncomputable def xmN:Plan:=⟨(1657/128),(1671/128),2,10,10,6,9,12,0,95818749,13688819,899922197,10000000000,35243333367680,(908663468727/0x1ad1dc8a8000000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem zTR:Valid xmN/\Priced xmN:=
  ub9 xmN (by decide +kernel) (ub8 xmN ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem qrf:Covers 10 6 9 12 0 (1657/128) (1671/128):=
  wce xmN zTR.1 zTR.2
noncomputable def xjA:Plan:=⟨(1671/128),(1685/128),2,10,10,6,9,12,0,95589373,13803507,899922197,10000000000,35243333367680,(2723381254181/0x5075959f8000000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem zR3:Valid xjA/\Priced xjA:=
  ub9 xjA (by decide +kernel) (ub8 xjA ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem qxj:Covers 10 6 9 12 0 (1671/128) (1685/128):=
  wce xjA zR3.1 zR3.2
theorem uDZb:Covers 10 6 9 12 0 (1657/128) (1685/128):=join qrf qxj
noncomputable def xl2:Plan:=⟨(1685/128),(3397/256),2,10,10,6,9,12,0,95368189,13914099,896607563,10000000000,35243333367680,(4072729258133/0x783e93e8c000000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem zVt:Valid xl2/\Priced xl2:=
  ub9 xl2 (by decide +kernel) (ub8 xl2 ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem qwY:Covers 10 6 9 12 0 (1685/128) (3397/256):=
  wce xl2 zVt.1 zVt.2
noncomputable def xhJ:Plan:=⟨(3397/256),(107/8),2,10,10,6,9,12,0,95147005,14024691,896607563,10000000000,35243333367680,(4069036591253/0x783e93e8c000000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem zUz:Valid xhJ/\Priced xhJ:=
  ub9 xhJ (by decide +kernel) (ub8 xhJ ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem qqP:Covers 10 6 9 12 0 (3397/256) (107/8):=
  wce xhJ zUz.1 zUz.2
theorem uDZc:Covers 10 6 9 12 0 (1685/128) (107/8):=join qwY qqP
noncomputable def FF8:Plan:=⟨(107/8),(1725/128),2,10,10,6,9,12,0,94934013,14131187,896607563,10000000000,35243333367680,(4065480689813/0x783e93e8c000000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uBMy:Valid FF8/\Priced FF8:=
  ub9 FF8 (by decide +kernel) (ub8 FF8 ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uDZe:Covers 10 6 9 12 0 (107/8) (1725/128):=
  wce FF8 uBMy.1 uBMy.2
noncomputable def Flf:Plan:=⟨(1725/128),(869/64),2,10,10,6,9,12,0,94721021,14237683,893317258,10000000000,35243333367680,(4061924788373/0x77cd9d368000000),⟨0,0,0,0,27126736,5787037,27126736,482253⟩⟩
private theorem uBMz:Valid Flf/\Priced Flf:=
  ub9 Flf (by decide +kernel) (ub8 Flf ⟨0,0,5787037,27126735,27126736⟩ ⟨0,0,5787037,27126735,27126736⟩ (by decide +kernel))
theorem uDZf:Covers 10 6 9 12 0 (1725/128) (869/64):=
  wce Flf uBMz.1 uBMz.2
theorem uDZd:Covers 10 6 9 12 0 (107/8) (869/64):=(join uDZe uDZf)
noncomputable def Vf6:Plan:=⟨(869/64),(3505/256),1,10,10,6,9,12,0,82685406,14356467,971772335,10000000000,26663333335104,(119142628711/0x6842863b000000),⟨2734375000,303819444,303819444,0,0,596064815,0,49672068⟩⟩
private theorem uBM0:Valid Vf6/\Priced Vf6:=
  ub9 Vf6 (by decide +kernel) (ub8 Vf6 ⟨0,0,596064815,0,0⟩ ⟨303819444,0,596064815,0,0⟩ (by decide +kernel))
theorem uDZh:Covers 10 6 9 12 0 (869/64) (3505/256):=
  wce Vf6 uBM0.1 uBM0.2
noncomputable def Vuj:Plan:=⟨(3505/256),(1767/128),1,10,10,6,9,12,0,82566622,14475251,971772335,10000000000,26663333332800,(119068507495/0x6842863b000000),⟨0,0,0,0,0,596064815,0,49672068⟩⟩
private theorem uBM1:Valid Vuj/\Priced Vuj:=
  ub9 Vuj (by decide +kernel) (ub8 Vuj ⟨0,0,596064815,0,0⟩ ⟨0,0,596064815,0,0⟩ (by decide +kernel))
theorem uDZi:Covers 10 6 9 12 0 (3505/256) (1767/128):=
  wce Vuj uBM1.1 uBM1.2
theorem uDZg:Covers 10 6 9 12 0 (869/64) (1767/128):=(join uDZh uDZi)
noncomputable def FZ4:Plan:=⟨(1767/128),(1979/100),0,6,10,6,9,12,0,70887359,20751300,880394031,10000000000,18373333335040,(271092836059/0x1a3cdf978000000),⟨0,0,0,0,0,1307870370,0,108989198⟩⟩
private theorem uBM2:Valid FZ4/\Priced FZ4:=
  ub9 FZ4 (by decide +kernel) (ub8 FZ4 ⟨0,0,1307870370,0,0⟩ ⟨0,0,1307870370,0,0⟩ (by decide +kernel))
theorem uDZj:Covers 10 6 9 12 0 (1767/128) (1979/100):=
  wce FZ4 uBM2.1 uBM2.2
theorem uBiz:Covers 10 6 9 12 0 (1203/100) (1979/100):=(join (join (join uDZV uDZW) (join uDZZ uDZa)) (join (join uDZb uDZc) (join uDZd (join uDZg uDZj))))
end ProximityPrize.SubmissionBinaryLower.uje
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def FLn:Plan:=⟨(631/50),(81509/6400),2,10,10,10,11,12,1,96487543,13354422,906625534,10000000000,35240999995392,(228288261151/0x6c1403fc000000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLo:Valid FLn/\Priced FLn:=
  ub9 FLn (by decide +kernel) (ub8 FLn ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX3:Covers 10 10 11 12 1 (631/50) (81509/6400):=
  wce FLn uBLo.1 uBLo.2
noncomputable def FXR:Plan:=⟨(81509/6400),(1645/128),2,10,10,10,11,12,1,96244731,13475828,903261429,10000000000,35240999995392,(130039807211/0x3d87a118000000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLp:Valid FXR/\Priced FXR:=
  ub9 FXR (by decide +kernel) (ub8 FXR ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX4:Covers 10 10 11 12 1 (81509/6400) (1645/128):=
  wce FXR uBLp.1 uBLp.2
theorem uDX2:Covers 10 10 11 12 1 (631/50) (1645/128):=(join uDX3 uDX4)
noncomputable def FWs:Plan:=⟨(1645/128),(13277/1024),2,10,10,10,11,12,1,96005115,13595636,903261429,10000000000,35240999995392,(129910015211/0x3d87a118000000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLq:Valid FWs/\Priced FWs:=
  ub9 FWs (by decide +kernel) (ub8 FWs ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX6:Covers 10 10 11 12 1 (1645/128) (13277/1024):=
  wce FWs uBLq.1 uBLq.2
noncomputable def FzF:Plan:=⟨(13277/1024),(6697/512),2,10,10,10,11,12,1,95765501,13715443,899922197,10000000000,35240999995392,(2725384710181/0x5075959f8000000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLr:Valid FzF/\Priced FzF:=
  ub9 FzF (by decide +kernel) (ub8 FzF ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX7:Covers 10 10 11 12 1 (13277/1024) (6697/512):=
  wce FzF uBLr.1 uBLr.2
theorem uDX5:Covers 10 10 11 12 1 (1645/128) (6697/512):=(join uDX6 uDX7)
noncomputable def FAH:Plan:=⟨(6697/512),(6753/512),2,10,10,10,11,12,1,95536125,13830131,899922197,10000000000,35240999995392,(907591852727/0x1ad1dc8a8000000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLs:Valid FAH/\Priced FAH:=
  ub9 FAH (by decide +kernel) (ub8 FAH ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX9:Covers 10 10 11 12 1 (6697/512) (6753/512):=
  wce FAH uBLs.1 uBLs.2
noncomputable def VlZ:Plan:=⟨(6753/512),(6809/512),2,10,10,10,11,12,1,95306749,13944819,896607563,10000000000,35240999995392,(4071703517333/0x783e93e8c000000),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLt:Valid VlZ/\Priced VlZ:=
  ub9 VlZ (by decide +kernel) (ub8 VlZ ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDYA:Covers 10 10 11 12 1 (6753/512) (6809/512):=
  wce VlZ uBLt.1 uBLt.2
theorem uDX8:Covers 10 10 11 12 1 (6697/512) (6809/512):=(join uDX9 uDYA)
noncomputable def Fp2:Plan:=⟨(6809/512),(229637897/16777200),0,6,10,10,11,12,1,70887359,14352369,1070017530,10000000000,18236363633920,(271092836059/0x1fe395fd0000000),⟨2620738636,291193182,291193182,0,0,1070075758,0,89172980⟩⟩
private theorem uBLu:Valid Fp2/\Priced Fp2:=
  ub9 Fp2 (by decide +kernel) (ub8 Fp2 ⟨0,0,1070075758,0,0⟩ ⟨291193182,0,1070075758,0,0⟩ (by decide +kernel))
theorem uDYB:Covers 10 10 11 12 1 (6809/512) (229637897/16777200):=
  wce Fp2 uBLu.1 uBLu.2
theorem uBiv:Covers 10 10 11 12 1 (631/50) (229637897/16777200):=(join (join uDX2 uDX5) (join uDX8 uDYB))
end ProximityPrize.SubmissionBinaryLower.uje
end
section
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def VaS:Plan:=⟨(13631473/1048575),(14081312651/1073740800),2,10,10,6,12,13,0,95693823,13751282,899922197,10000000000,35260000007744,(908189790977/0x1ad1dc8a8000000),⟨78125000,8680556,8680556,0,37522401,4277986846,0,0⟩⟩
private theorem uBKJ:Valid VaS/\Priced VaS:=
  ub9 VaS (by decide +kernel) (ub8 VaS ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDVq:Covers 10 6 12 13 0 (13631473/1048575) (14081312651/1073740800):=
  wce VaS uBKJ.1 uBKJ.2
noncomputable def FKy:Plan:=⟨(14081312651/1073740800),(6773/512),2,10,10,6,12,13,0,95454205,13871091,899922197,10000000000,35260000007744,(2721843718181/0x5075959f8000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKK:Valid FKy/\Priced FKy:=
  ub9 FKy (by decide +kernel) (ub8 FKy ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDVr:Covers 10 6 12 13 0 (14081312651/1073740800) (6773/512):=
  wce FKy uBKK.1 uBKK.2
theorem uDVp:Covers 10 6 12 13 0 (13631473/1048575) (6773/512):=(join uDVq uDVr)
noncomputable def Vdf:Plan:=⟨(6773/512),(6829/512),2,10,10,6,12,13,0,95224829,13985779,896607563,10000000000,35260000007744,(4070335862933/0x783e93e8c000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKf:Valid Vdf/\Priced Vdf:=
  ub9 Vdf (by decide +kernel) (ub8 Vdf ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWN:Covers 10 6 12 13 0 (6773/512) (6829/512):=
  wce Vdf uBKf.1 uBKf.2
noncomputable def Vzb:Plan:=⟨(6829/512),(6885/512),2,10,10,6,12,13,0,94995453,14100467,896607563,10000000000,35260000007744,(4066506430613/0x783e93e8c000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKg:Valid Vzb/\Priced Vzb:=
  ub9 Vzb (by decide +kernel) (ub8 Vzb ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWO:Covers 10 6 12 13 0 (6829/512) (6885/512):=
  wce Vzb uBKg.1 uBKg.2
theorem uDWM:Covers 10 6 12 13 0 (6773/512) (6885/512):=(join uDWN uDWO)
noncomputable def VdY:Plan:=⟨(6885/512),(3469/256),2,10,10,6,12,13,0,94778365,14209011,893317258,10000000000,35260000007744,(4062882146453/0x77cd9d368000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKq:Valid VdY/\Priced VdY:=
  ub9 VdY (by decide +kernel) (ub8 VdY ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWd:Covers 10 6 12 13 0 (6885/512) (3469/256):=
  wce VdY uBKq.1 uBKq.2
noncomputable def Fvf:Plan:=⟨(3469/256),(6991/512),2,10,10,6,12,13,0,94561277,14317555,893317258,10000000000,35260000007744,(4059257862293/0x77cd9d368000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKr:Valid Fvf/\Priced Fvf:=
  ub9 Fvf (by decide +kernel) (ub8 Fvf ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWe:Covers 10 6 12 13 0 (3469/256) (6991/512):=
  wce Fvf uBKr.1 uBKr.2
theorem uDWc:Covers 10 6 12 13 0 (6885/512) (6991/512):=(join uDWd uDWe)
noncomputable def Fl9:Plan:=⟨(6991/512),(14081/1024),2,10,10,6,12,13,0,94358525,14418931,893317258,10000000000,35260000007744,(8094969397121/0xef9b3a6d0000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBKs:Valid Fl9/\Priced Fl9:=
  ub9 Fl9 (by decide +kernel) (ub8 Fl9 ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWg:Covers 10 6 12 13 0 (6991/512) (14081/1024):=
  wce Fl9 uBKs.1 uBKs.2
noncomputable def FCv:Plan:=⟨(14081/1024),(3545/256),2,10,10,6,12,13,0,94155773,14520307,890051012,10000000000,35260000007744,(8088355931009/0xeebaf3f20000000),⟨0,0,0,0,37522401,37522401,0,0⟩⟩
private theorem uBKt:Valid FCv/\Priced FCv:=
  ub9 FCv (by decide +kernel) (ub8 FCv ⟨0,0,37522401,0,37522401⟩ ⟨0,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDWh:Covers 10 6 12 13 0 (14081/1024) (3545/256):=
  wce FCv uBKt.1 uBKt.2
theorem uDWf:Covers 10 6 12 13 0 (6991/512) (3545/256):=(join uDWg uDWh)
noncomputable def VDJ:Plan:=⟨(3545/256),(7139/512),2,12,10,6,12,13,0,105769629,14620659,821008208,10000000000,42780000000000,(643651049573/0xdc3628e8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKu:Valid VDJ/\Priced VDJ:=
  ub9 VDJ (by decide +kernel) (ub8 VDJ ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWj:Covers 10 6 12 13 0 (3545/256) (7139/512):=
  wce VDJ uBKu.1 uBKu.2
noncomputable def FkU:Plan:=⟨(7139/512),(1797/128),2,12,10,6,12,13,0,105568927,14721010,821008208,10000000000,42780000000000,(857509813789/82645392260333568),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKv:Valid FkU/\Priced FkU:=
  ub9 FkU (by decide +kernel) (ub8 FkU ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWk:Covers 10 6 12 13 0 (7139/512) (1797/128):=
  wce FkU uBKv.1 uBKv.2
theorem uDWi:Covers 10 6 12 13 0 (3545/256) (1797/128):=(join uDWj uDWk)
noncomputable def Vi7:Plan:=⟨(1797/128),(1809/128),2,12,10,6,12,13,0,105372319,14819314,818248514,10000000000,42780000000000,(285610778463/0x618af684000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKw:Valid Vi7/\Priced Vi7:=
  ub9 Vi7 (by decide +kernel) (ub8 Vi7 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWm:Covers 10 6 12 13 0 (1797/128) (1809/128):=
  wce Vi7 uBKw.1 uBKw.2
noncomputable def VCO:Plan:=⟨(1809/128),(1821/128),2,12,10,6,12,13,0,105175711,14917618,818248514,10000000000,42780000000000,(856154856989/82367592366342144),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKx:Valid VCO/\Priced VCO:=
  ub9 VCO (by decide +kernel) (ub8 VCO ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWn:Covers 10 6 12 13 0 (1809/128) (1821/128):=
  wce VCO uBKx.1 uBKx.2
theorem uDWl:Covers 10 6 12 13 0 (1797/128) (1821/128):=(join uDWm uDWn)
noncomputable def FmO:Plan:=⟨(1821/128),(14661/1024),2,12,10,6,12,13,0,104985247,15012850,818248514,10000000000,42780000000000,(285166183263/0x618af684000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKy:Valid FmO/\Priced FmO:=
  ub9 FmO (by decide +kernel) (ub8 FmO ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWp:Covers 10 6 12 13 0 (1821/128) (14661/1024):=
  wce FmO uBKy.1 uBKy.2
noncomputable def Voo:Plan:=⟨(14661/1024),(7377/512),2,12,10,6,12,13,0,104794783,15108082,815507311,10000000000,42780000000000,(1137476077859/0x184dd3b78000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKz:Valid Voo/\Priced Voo:=
  ub9 Voo (by decide +kernel) (ub8 Voo ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWq:Covers 10 6 12 13 0 (14661/1024) (7377/512):=
  wce Voo uBKz.1 uBKz.2
theorem uDWo:Covers 10 6 12 13 0 (1821/128) (7377/512):=(join uDWp uDWq)
noncomputable def Vg2:Plan:=⟨(7377/512),(14845/1024),2,12,10,6,12,13,0,104608415,15201266,815507311,10000000000,42780000000000,(1136637608227/0x184dd3b78000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK0:Valid Vg2/\Priced Vg2:=
  ub9 Vg2 (by decide +kernel) (ub8 Vg2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWs:Covers 10 6 12 13 0 (7377/512) (14845/1024):=
  wce Vg2 uBK0.1 uBK0.2
noncomputable def VeV:Plan:=⟨(14845/1024),(1867/128),2,12,10,6,12,13,0,104422047,15294450,815507311,10000000000,42780000000000,(1135799138595/0x184dd3b78000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK1:Valid VeV/\Priced VeV:=
  ub9 VeV (by decide +kernel) (ub8 VeV ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWt:Covers 10 6 12 13 0 (14845/1024) (1867/128):=
  wce VeV uBK1.1 uBK1.2
theorem uDWr:Covers 10 6 12 13 0 (7377/512) (1867/128):=(join uDWs uDWt)
noncomputable def Vur:Plan:=⟨(1867/128),(15023/1024),2,12,10,6,12,13,0,104243871,15383538,812784412,10000000000,42780000000000,(103181593161/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK2:Valid Vur/\Priced Vur:=
  ub9 Vur (by decide +kernel) (ub8 Vur ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWv:Covers 10 6 12 13 0 (1867/128) (15023/1024):=
  wce Vur uBK2.1 uBK2.2
noncomputable def FLj:Plan:=⟨(15023/1024),(7555/512),2,12,10,6,12,13,0,104065695,15472626,812784412,10000000000,42780000000000,(103108719177/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK3:Valid FLj/\Priced FLj:=
  ub9 FLj (by decide +kernel) (ub8 FLj ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWw:Covers 10 6 12 13 0 (15023/1024) (7555/512):=
  wce FLj uBK3.1 uBK3.2
theorem uDWu:Covers 10 6 12 13 0 (1867/128) (7555/512):=(join uDWv uDWw)
noncomputable def FsL:Plan:=⟨(7555/512),(1899/128),2,12,10,6,12,13,0,103897759,15556594,812784412,10000000000,42780000000000,(103040033353/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK4:Valid FsL/\Priced FsL:=
  ub9 FsL (by decide +kernel) (ub8 FsL ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWy:Covers 10 6 12 13 0 (7555/512) (1899/128):=
  wce FsL uBK4.1 uBK4.2
noncomputable def VA0:Plan:=⟨(1899/128),(7637/512),2,12,10,6,12,13,0,103729823,15640562,810079636,10000000000,42780000000000,(5086889774749/0x6ca3e08d0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBK5:Valid VA0/\Priced VA0:=
  ub9 VA0 (by decide +kernel) (ub8 VA0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDWz:Covers 10 6 12 13 0 (1899/128) (7637/512):=
  wce VA0 uBK5.1 uBK5.2
theorem uDWx:Covers 10 6 12 13 0 (7555/512) (7637/512):=(join uDWy uDWz)
noncomputable def Frp:Plan:=⟨(7637/512),(15353/1024),2,12,10,6,12,13,0,103568031,15721458,810079636,10000000000,42780000000000,(5083679012509/0x6ca3e08d0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKL:Valid Frp/\Priced Frp:=
  ub9 Frp (by decide +kernel) (ub8 Frp ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVt:Covers 10 6 12 13 0 (7637/512) (15353/1024):=
  wce Frp uBKL.1 uBKL.2
noncomputable def FFB:Plan:=⟨(15353/1024),(1929/128),2,12,10,6,12,13,0,103406241,15802353,810079636,10000000000,42780000000000,(5080468289959/0x6ca3e08d0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKM:Valid FFB/\Priced FFB:=
  ub9 FFB (by decide +kernel) (ub8 FFB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVu:Covers 10 6 12 13 0 (15353/1024) (1929/128):=
  wce FFB uBKM.1 uBKM.2
theorem uDVs:Covers 10 6 12 13 0 (7637/512) (1929/128):=(join uDVt uDVu)
noncomputable def FWG:Plan:=⟨(1929/128),(7753/512),2,12,10,6,12,13,0,103254689,15878129,807392802,10000000000,42780000000000,(5077460740519/0x6c47a1cc8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKN:Valid FWG/\Priced FWG:=
  ub9 FWG (by decide +kernel) (ub8 FWG ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVw:Covers 10 6 12 13 0 (1929/128) (7753/512):=
  wce FWG uBKN.1 uBKN.2
noncomputable def FUY:Plan:=⟨(7753/512),(3895/256),2,12,10,6,12,13,0,103103137,15953905,807392802,10000000000,42780000000000,(267076483741/0x5b2ed918000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKO:Valid FUY/\Priced FUY:=
  ub9 FUY (by decide +kernel) (ub8 FUY ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVx:Covers 10 6 12 13 0 (7753/512) (3895/256):=
  wce FUY uBKO.1 uBKO.2
theorem uDVv:Covers 10 6 12 13 0 (1929/128) (3895/256):=(join uDVw uDVx)
noncomputable def Fmj:Plan:=⟨(3895/256),(489/32),2,12,10,6,12,13,0,102963873,16023537,807392802,10000000000,42780000000000,(5071689496999/0x6c47a1cc8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKP:Valid Fmj/\Priced Fmj:=
  ub9 Fmj (by decide +kernel) (ub8 Fmj ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDVz:Covers 10 6 12 13 0 (3895/256) (489/32):=
  wce Fmj uBKP.1 uBKP.2
noncomputable def FrF:Plan:=⟨(489/32),(3929/256),2,12,10,6,12,13,0,102824609,16093169,807392802,10000000000,42780000000000,(5068925802919/0x6c47a1cc8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKQ:Valid FrF/\Priced FrF:=
  ub9 FrF (by decide +kernel) (ub8 FrF ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV0:Covers 10 6 12 13 0 (489/32) (3929/256):=
  wce FrF uBKQ.1 uBKQ.2
theorem uDVy:Covers 10 6 12 13 0 (3895/256) (3929/256):=(join uDVz uDV0)
noncomputable def Vhr:Plan:=⟨(3929/256),(15779/1024),2,12,10,6,12,13,0,102695585,16157681,804723732,10000000000,42780000000000,(0x9328f9f5611/0xd7d7fe5a0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKR:Valid Vhr/\Priced Vhr:=
  ub9 Vhr (by decide +kernel) (ub8 Vhr ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV2:Covers 10 6 12 13 0 (3929/256) (15779/1024):=
  wce Vhr uBKR.1 uBKR.2
noncomputable def VCx:Plan:=⟨(15779/1024),(7921/512),2,12,10,6,12,13,0,102566561,16222193,804723732,10000000000,42780000000000,(0x93164dc5a11/0xd7d7fe5a0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKS:Valid VCx/\Priced VCx:=
  ub9 VCx (by decide +kernel) (ub8 VCx ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV3:Covers 10 6 12 13 0 (15779/1024) (7921/512):=
  wce VCx uBKS.1 uBKS.2
theorem uDV1:Covers 10 6 12 13 0 (3929/256) (7921/512):=(join uDV2 uDV3)
noncomputable def FxX:Plan:=⟨(7921/512),(15901/1024),2,12,10,6,12,13,0,102445729,16282609,804723732,10000000000,42780000000000,(0x9304d116e11/0xd7d7fe5a0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKT:Valid FxX/\Priced FxX:=
  ub9 FxX (by decide +kernel) (ub8 FxX ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV5:Covers 10 6 12 13 0 (7921/512) (15901/1024):=
  wce FxX uBKT.1 uBKT.2
noncomputable def Vxi:Plan:=⟨(15901/1024),(1995/128),2,12,10,6,12,13,0,102324897,16343025,804723732,10000000000,42780000000000,(0x92f35468211/0xd7d7fe5a0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKU:Valid Vxi/\Priced Vxi:=
  ub9 Vxi (by decide +kernel) (ub8 Vxi ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV6:Covers 10 6 12 13 0 (15901/1024) (1995/128):=
  wce Vxi uBKU.1 uBKU.2
theorem uDV4:Covers 10 6 12 13 0 (7921/512) (1995/128):=(join uDV5 uDV6)
noncomputable def FZo:Plan:=⟨(1995/128),(8007/512),2,12,10,6,12,13,0,102214305,16398321,802072251,10000000000,42780000000000,(0x92e3531aa11/0xd721ee498000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKV:Valid FZo/\Priced FZo:=
  ub9 FZo (by decide +kernel) (ub8 FZo ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV8:Covers 10 6 12 13 0 (1995/128) (8007/512):=
  wce FZo uBKV.1 uBKV.2
noncomputable def Vh0:Plan:=⟨(8007/512),(4017/256),2,12,10,6,12,13,0,102103713,16453617,802072251,10000000000,42780000000000,(0x92d351cd211/0xd721ee498000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBKW:Valid Vh0/\Priced Vh0:=
  ub9 Vh0 (by decide +kernel) (ub8 Vh0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDV9:Covers 10 6 12 13 0 (8007/512) (4017/256):=
  wce Vh0 uBKW.1 uBKW.2
theorem uDV7:Covers 10 6 12 13 0 (1995/128) (4017/256):=(join uDV8 uDV9)
noncomputable def FNl:Plan:=⟨(4017/256),(16129/1024),1,10,10,6,12,13,0,80525792,16516081,927348421,10000000000,27979473682816,(293010724283/0xf8bbf676800000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKX:Valid FNl/\Priced FNl:=
  ub9 FNl (by decide +kernel) (ub8 FNl ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWB:Covers 10 6 12 13 0 (4017/256) (16129/1024):=
  wce FNl uBKX.1 uBKX.2
noncomputable def FwG:Plan:=⟨(16129/1024),(8095/512),1,10,10,6,12,13,0,80463328,16578545,927348421,10000000000,27979473682816,(292918300987/0xf8bbf676800000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKY:Valid FwG/\Priced FwG:=
  ub9 FwG (by decide +kernel) (ub8 FwG ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWC:Covers 10 6 12 13 0 (16129/1024) (8095/512):=
  wce FwG uBKY.1 uBKY.2
theorem uDWA:Covers 10 6 12 13 0 (4017/256) (8095/512):=(join uDWB uDWC)
noncomputable def VaD:Plan:=⟨(8095/512),(4065/256),1,10,10,6,12,13,0,80391648,16650225,923829069,10000000000,27979473682816,(97604080489/0x5298c4f3800000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKZ:Valid VaD/\Priced VaD:=
  ub9 VaD (by decide +kernel) (ub8 VaD ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWE:Covers 10 6 12 13 0 (8095/512) (4065/256):=
  wce VaD uBKZ.1 uBKZ.2
noncomputable def FQ7:Plan:=⟨(4065/256),(8165/512),1,10,10,6,12,13,0,80319968,16721905,923829069,10000000000,27979473682816,(292706181947/0xf7ca4eda800000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKa:Valid FQ7/\Priced FQ7:=
  ub9 FQ7 (by decide +kernel) (ub8 FQ7 ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWF:Covers 10 6 12 13 0 (4065/256) (8165/512):=
  wce FQ7 uBKa.1 uBKa.2
theorem uDWD:Covers 10 6 12 13 0 (8095/512) (8165/512):=(join uDWE uDWF)
noncomputable def VfU:Plan:=⟨(8165/512),(8205/512),1,10,10,6,12,13,0,80238049,16803824,920336329,10000000000,27979473682816,(146292486227/0x7b6d3d84400000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKb:Valid VfU/\Priced VfU:=
  ub9 VfU (by decide +kernel) (ub8 VfU ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWH:Covers 10 6 12 13 0 (8165/512) (8205/512):=
  wce VfU uBKb.1 uBKb.2
noncomputable def VyG:Plan:=⟨(8205/512),(8245/512),1,10,10,6,12,13,0,80156129,16885744,920336329,10000000000,27979473682816,(146231880787/0x7b6d3d84400000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKc:Valid VyG/\Priced VyG:=
  ub9 VyG (by decide +kernel) (ub8 VyG ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWI:Covers 10 6 12 13 0 (8205/512) (8245/512):=
  wce VyG uBKc.1 uBKc.2
theorem uDWG:Covers 10 6 12 13 0 (8165/512) (8245/512):=(join uDWH uDWI)
noncomputable def VuY:Plan:=⟨(8245/512),(16579/1024),1,10,10,6,12,13,0,80064993,16976880,916869899,10000000000,27979473682816,(48721485745/0x28fcbe48400000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKd:Valid VuY/\Priced VuY:=
  ub9 VuY (by decide +kernel) (ub8 VuY ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWK:Covers 10 6 12 13 0 (8245/512) (16579/1024):=
  wce VuY uBKd.1 uBKd.2
noncomputable def VoQ:Plan:=⟨(16579/1024),(4167/256),1,10,10,6,12,13,0,79973857,17068016,916869899,10000000000,27979473682816,(146097033683/0x7af63ad8c00000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKe:Valid VoQ/\Priced VoQ:=
  ub9 VoQ (by decide +kernel) (ub8 VoQ ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWL:Covers 10 6 12 13 0 (16579/1024) (4167/256):=
  wce VoQ uBKe.1 uBKe.2
theorem uDWJ:Covers 10 6 12 13 0 (8245/512) (4167/256):=(join uDWK uDWL)
noncomputable def Ff4:Plan:=⟨(4167/256),(8383/512),1,10,10,6,12,13,0,79873505,17168368,913429484,10000000000,27979473682816,(146022792019/0x7a801cd3000000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKh:Valid Ff4/\Priced Ff4:=
  ub9 Ff4 (by decide +kernel) (ub8 Ff4 ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWQ:Covers 10 6 12 13 0 (4167/256) (8383/512):=
  wce Ff4 uBKh.1 uBKh.2
noncomputable def FG3:Plan:=⟨(8383/512),(527/32),1,10,10,6,12,13,0,79773153,17268720,913429484,10000000000,27979473682816,(16216505595/0xd9c74fb000000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKi:Valid FG3/\Priced FG3:=
  ub9 FG3 (by decide +kernel) (ub8 FG3 ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWR:Covers 10 6 12 13 0 (8383/512) (527/32):=
  wce FG3 uBKi.1 uBKi.2
theorem uDWP:Covers 10 6 12 13 0 (4167/256) (527/32):=(join uDWQ uDWR)
noncomputable def FiN:Plan:=⟨(527/32),(4243/256),1,10,10,6,12,13,0,79662561,17379312,910014791,10000000000,27979473682816,(4655944263895/0xf415c1bf8000000),⟨2625868056,238715278,238715278,0,0,0,448419225,34493787⟩⟩
private theorem uBKj:Valid FiN/\Priced FiN:=
  ub9 FiN (by decide +kernel) (ub8 FiN ⟨0,0,0,448419225,0⟩ ⟨238715278,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWT:Covers 10 6 12 13 0 (527/32) (4243/256):=
  wce FiN uBKj.1 uBKj.2
noncomputable def Fux:Plan:=⟨(4243/256),(2135/128),1,10,10,6,12,13,0,79551969,17489904,906625534,10000000000,27979473682816,(4653397883095/0xf32d08f70000000),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKk:Valid Fux/\Priced Fux:=
  ub9 Fux (by decide +kernel) (ub8 Fux ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWU:Covers 10 6 12 13 0 (4243/256) (2135/128):=
  wce Fux uBKk.1 uBKk.2
theorem uDWS:Covers 10 6 12 13 0 (527/32) (2135/128):=(join uDWT uDWU)
noncomputable def FqA:Plan:=⟨(2135/128),(17209/1024),1,10,10,6,12,13,0,79419873,17622000,906625534,10000000000,27979473682816,(4650356372695/0xf32d08f70000000),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKl:Valid FqA/\Priced FqA:=
  ub9 FqA (by decide +kernel) (ub8 FqA ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWW:Covers 10 6 12 13 0 (2135/128) (17209/1024):=
  wce FqA uBKl.1 uBKl.2
noncomputable def Vk4:Plan:=⟨(17209/1024),(8669/512),1,10,10,6,12,13,0,79287777,17754096,903261429,10000000000,27979473682816,(663902123185/0x229c4a9d8000000),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKm:Valid Vk4/\Priced Vk4:=
  ub9 Vk4 (by decide +kernel) (ub8 Vk4 ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWX:Covers 10 6 12 13 0 (17209/1024) (8669/512):=
  wce Vk4 uBKm.1 uBKm.2
theorem uDWV:Covers 10 6 12 13 0 (2135/128) (8669/512):=(join uDWW uDWX)
noncomputable def Vxq:Plan:=⟨(8669/512),(8745/512),1,10,10,6,12,13,0,79132130,17909743,899922197,10000000000,27979473682816,(4643731091545/0xf160c0de8000000),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKn:Valid Vxq/\Priced Vxq:=
  ub9 Vxq (by decide +kernel) (ub8 Vxq ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWZ:Covers 10 6 12 13 0 (8669/512) (8745/512):=
  wce Vxq uBKn.1 uBKn.2
noncomputable def FkD:Plan:=⟨(8745/512),(8821/512),1,10,10,6,12,13,0,78976482,18065391,896607563,10000000000,27979473682816,(4640147296345/0xf07d27d18000000),⟨0,0,0,0,0,0,448419225,34493787⟩⟩
private theorem uBKo:Valid FkD/\Priced FkD:=
  ub9 FkD (by decide +kernel) (ub8 FkD ⟨0,0,0,448419225,0⟩ ⟨0,0,0,448419225,0⟩ (by decide +kernel))
theorem uDWa:Covers 10 6 12 13 0 (8745/512) (8821/512):=
  wce FkD uBKo.1 uBKo.2
theorem uDWY:Covers 10 6 12 13 0 (8669/512) (8821/512):=(join uDWZ uDWa)
noncomputable def Vk5:Plan:=⟨(8821/512),(80740271/4194300),0,6,10,6,12,13,0,70887359,20185068,893317258,10000000000,20364210557440,(271092836059/0x1a9f78450000000),⟨0,0,0,0,0,0,1265076754,97313596⟩⟩
private theorem uBKp:Valid Vk5/\Priced Vk5:=
  ub9 Vk5 (by decide +kernel) (ub8 Vk5 ⟨0,0,0,1265076748,0⟩ ⟨0,0,0,1265076748,0⟩ (by decide +kernel))
theorem uDWb:Covers 10 6 12 13 0 (8821/512) (80740271/4194300):=
  wce Vk5 uBKp.1 uBKp.2
theorem uBiq:Covers 10 6 12 13 0 (13631473/1048575) (80740271/4194300):=(join (join (join (join uDVp (join uDWM uDWc)) (join uDWf (join uDWi uDWl))) (join (join uDWo (join uDWr uDWu)) (join uDWx (join uDVs uDVv)))) (join (join (join uDVy (join uDV1 uDV4)) (join uDV7 (join uDWA uDWD))) (join (join uDWG (join uDWJ uDWP)) (join (join uDWS uDWV) (join uDWY uDWb)))))
noncomputable def VgP:Plan:=⟨(661/50),(341241/25600),2,10,10,8,12,13,0,95241949,13977219,896607563,10000000000,35260000007744,(4070621681333/0x783e93e8c000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBK6:Valid VgP/\Priced VgP:=
  ub9 VgP (by decide +kernel) (ub8 VgP ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDW1:Covers 10 8 12 13 0 (661/50) (341241/25600):=
  wce VgP uBK6.1 uBK6.2
noncomputable def FlP:Plan:=⟨(341241/25600),(6881/512),2,10,10,8,12,13,0,95011837,14092275,896607563,10000000000,35260000007744,(4066779961493/0x783e93e8c000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBK7:Valid FlP/\Priced FlP:=
  ub9 FlP (by decide +kernel) (ub8 FlP ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDW2:Covers 10 8 12 13 0 (341241/25600) (6881/512):=
  wce FlP uBK7.1 uBK7.2
theorem uDW0:Covers 10 8 12 13 0 (661/50) (6881/512):=(join uDW1 uDW2)
noncomputable def VAr:Plan:=⟨(6881/512),(3467/256),2,10,10,8,12,13,0,94794749,14200819,893317258,10000000000,35260000007744,(4063155677333/0x77cd9d368000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBLB:Valid VAr/\Priced VAr:=
  ub9 VAr (by decide +kernel) (ub8 VAr ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDW8:Covers 10 8 12 13 0 (6881/512) (3467/256):=
  wce VAr uBLB.1 uBLB.2
noncomputable def FNw:Plan:=⟨(3467/256),(6987/512),2,10,10,8,12,13,0,94577661,14309363,893317258,10000000000,35260000007744,(4059531393173/0x77cd9d368000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBLC:Valid FNw/\Priced FNw:=
  ub9 FNw (by decide +kernel) (ub8 FNw ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDW9:Covers 10 8 12 13 0 (3467/256) (6987/512):=
  wce FNw uBLC.1 uBLC.2
theorem uDW7:Covers 10 8 12 13 0 (6881/512) (6987/512):=(join uDW8 uDW9)
noncomputable def FUp:Plan:=⟨(6987/512),(14073/1024),2,10,10,8,12,13,0,94374909,14410739,893317258,10000000000,35260000007744,(4056146448533/0x77cd9d368000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBLD:Valid FUp/\Priced FUp:=
  ub9 FUp (by decide +kernel) (ub8 FUp ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDXB:Covers 10 8 12 13 0 (6987/512) (14073/1024):=
  wce FUp uBLD.1 uBLD.2
noncomputable def Fim:Plan:=⟨(14073/1024),(3543/256),2,10,10,8,12,13,0,94172157,14512115,890051012,10000000000,35260000007744,(2696296784171/0x4f93a6a60000000),⟨0,0,0,0,37522401,37522401,0,0⟩⟩
private theorem uBLE:Valid Fim/\Priced Fim:=
  ub9 Fim (by decide +kernel) (ub8 Fim ⟨0,0,37522401,0,37522401⟩ ⟨0,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDXC:Covers 10 8 12 13 0 (14073/1024) (3543/256):=
  wce Fim uBLE.1 uBLE.2
theorem uDXA:Covers 10 8 12 13 0 (6987/512) (3543/256):=(join uDXB uDXC)
noncomputable def FY0:Plan:=⟨(3543/256),(7135/512),2,12,10,8,12,13,0,105786013,14612467,821008208,10000000000,42780000000000,(71521487997/6887116021694464),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLF:Valid FY0/\Priced FY0:=
  ub9 FY0 (by decide +kernel) (ub8 FY0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXE:Covers 10 8 12 13 0 (3543/256) (7135/512):=
  wce FY0 uBLF.1 uBLF.2
noncomputable def FzP:Plan:=⟨(7135/512),(449/32),2,12,10,8,12,13,0,105585311,14712818,821008208,10000000000,42780000000000,(2572698810967/0x370d8a3a0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLG:Valid FzP/\Priced FzP:=
  ub9 FzP (by decide +kernel) (ub8 FzP ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXF:Covers 10 8 12 13 0 (7135/512) (449/32):=
  wce FzP uBLG.1 uBLG.2
theorem uDXD:Covers 10 8 12 13 0 (3543/256) (449/32):=(join uDXE uDXF)
noncomputable def Fj3:Plan:=⟨(449/32),(113/8),2,12,10,8,12,13,0,105388703,14811122,818248514,10000000000,42780000000000,(2570666375767/0x36de2aaa4000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLH:Valid Fj3/\Priced Fj3:=
  ub9 Fj3 (by decide +kernel) (ub8 Fj3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXH:Covers 10 8 12 13 0 (449/32) (113/8):=
  wce Fj3 uBLH.1 uBLH.2
noncomputable def FHa:Plan:=⟨(113/8),(455/32),2,12,10,8,12,13,0,105192095,14909426,818248514,10000000000,42780000000000,(2568633940567/0x36de2aaa4000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLI:Valid FHa/\Priced FHa:=
  ub9 FHa (by decide +kernel) (ub8 FHa ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXI:Covers 10 8 12 13 0 (113/8) (455/32):=
  wce FHa uBLI.1 uBLI.2
theorem uDXG:Covers 10 8 12 13 0 (449/32) (455/32):=(join uDXH uDXI)
noncomputable def FpY:Plan:=⟨(455/32),(14653/1024),2,12,10,8,12,13,0,105001631,15004658,818248514,10000000000,42780000000000,(2566665018967/0x36de2aaa4000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLJ:Valid FpY/\Priced FpY:=
  ub9 FpY (by decide +kernel) (ub8 FpY ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXK:Covers 10 8 12 13 0 (455/32) (14653/1024):=
  wce FpY uBLJ.1 uBLJ.2
noncomputable def FDn:Plan:=⟨(14653/1024),(7373/512),2,12,10,8,12,13,0,104811167,15099890,815507311,10000000000,42780000000000,(1137549789475/0x184dd3b78000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLK:Valid FDn/\Priced FDn:=
  ub9 FDn (by decide +kernel) (ub8 FDn ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXL:Covers 10 8 12 13 0 (14653/1024) (7373/512):=
  wce FDn uBLK.1 uBLK.2
theorem uDXJ:Covers 10 8 12 13 0 (455/32) (7373/512):=(join uDXK uDXL)
noncomputable def FUy:Plan:=⟨(7373/512),(14837/1024),2,12,10,8,12,13,0,104624799,15193074,815507311,10000000000,42780000000000,(1136711319843/0x184dd3b78000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLL:Valid FUy/\Priced FUy:=
  ub9 FUy (by decide +kernel) (ub8 FUy ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXN:Covers 10 8 12 13 0 (7373/512) (14837/1024):=
  wce FUy uBLL.1 uBLL.2
noncomputable def FLe:Plan:=⟨(14837/1024),(933/64),2,12,10,8,12,13,0,104438431,15286258,815507311,10000000000,42780000000000,(1135872850211/0x184dd3b78000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLM:Valid FLe/\Priced FLe:=
  ub9 FLe (by decide +kernel) (ub8 FLe ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXO:Covers 10 8 12 13 0 (14837/1024) (933/64):=
  wce FLe uBLM.1 uBLM.2
theorem uDXM:Covers 10 8 12 13 0 (7373/512) (933/64):=(join uDXN uDXO)
noncomputable def FPq:Plan:=⟨(933/64),(15015/1024),2,12,10,8,12,13,0,104260255,15375346,812784412,10000000000,42780000000000,(103188294217/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLN:Valid FPq/\Priced FPq:=
  ub9 FPq (by decide +kernel) (ub8 FPq ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXQ:Covers 10 8 12 13 0 (933/64) (15015/1024):=
  wce FPq uBLN.1 uBLN.2
noncomputable def FqU:Plan:=⟨(15015/1024),(7551/512),2,12,10,8,12,13,0,104082079,15464434,812784412,10000000000,42780000000000,(103115420233/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLO:Valid FqU/\Priced FqU:=
  ub9 FqU (by decide +kernel) (ub8 FqU ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXR:Covers 10 8 12 13 0 (15015/1024) (7551/512):=
  wce FqU uBLO.1 uBLO.2
theorem uDXP:Covers 10 8 12 13 0 (933/64) (7551/512):=(join uDXQ uDXR)
noncomputable def FOM:Plan:=⟨(7551/512),(15203/1024),1,10,10,8,12,13,0,81474015,15567858,945355202,10000000000,27055714296832,(1574403701587/0x548576a30000000),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBLP:Valid FOM/\Priced FOM:=
  ub9 FOM (by decide +kernel) (ub8 FOM ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDXT:Covers 10 8 12 13 0 (7551/512) (15203/1024):=
  wce FOM uBLP.1 uBLP.2
noncomputable def Fta:Plan:=⟨(15203/1024),(1913/128),1,10,10,8,12,13,0,81370591,15671282,945355202,10000000000,27055714296832,(4720698573817/0xfd9063e90000000),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBLQ:Valid Fta/\Priced Fta:=
  ub9 Fta (by decide +kernel) (ub8 Fta ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDXU:Covers 10 8 12 13 0 (15203/1024) (1913/128):=
  wce Fta uBLQ.1 uBLQ.2
theorem uDXS:Covers 10 8 12 13 0 (7551/512) (1913/128):=(join uDXT uDXU)
noncomputable def FHm:Plan:=⟨(1913/128),(7713/512),1,10,10,8,12,13,0,81245664,15796209,941698119,10000000000,27055714296832,(23125802261/5576143323267072),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBLR:Valid FHm/\Priced FHm:=
  ub9 FHm (by decide +kernel) (ub8 FHm ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDXW:Covers 10 8 12 13 0 (1913/128) (7713/512):=
  wce FHm uBLR.1 uBLR.2
noncomputable def FLM:Plan:=⟨(7713/512),(3887/256),1,10,10,8,12,13,0,81120736,15921137,938069221,10000000000,27055714296832,(1178657180719/0x3ee70681a000000),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBLS:Valid FLM/\Priced FLM:=
  ub9 FLM (by decide +kernel) (ub8 FLM ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDXX:Covers 10 8 12 13 0 (7713/512) (3887/256):=
  wce FLM uBLS.1 uBLS.2
theorem uDXV:Covers 10 8 12 13 0 (1913/128) (3887/256):=(join uDXW uDXX)
noncomputable def FkY:Plan:=⟨(3887/256),(15693/1024),1,10,10,8,12,13,0,80972256,16069617,934468185,10000000000,27055714296832,(392585135333/94066647509237760),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBK8:Valid FkY/\Priced FkY:=
  ub9 FkY (by decide +kernel) (ub8 FkY ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDW4:Covers 10 8 12 13 0 (3887/256) (15693/1024):=
  wce FkY uBK8.1 uBK8.2
noncomputable def FRW:Plan:=⟨(15693/1024),(7919/512),1,10,10,8,12,13,0,80823776,16218097,934468185,10000000000,27055714296832,(1176853631279/0x3ea935a42000000),⟨0,0,0,0,0,0,553488757,42576058⟩⟩
private theorem uBK9:Valid FRW/\Priced FRW:=
  ub9 FRW (by decide +kernel) (ub8 FRW ⟨0,0,0,553488754,0⟩ ⟨0,0,0,553488754,0⟩ (by decide +kernel))
theorem uDW5:Covers 10 8 12 13 0 (15693/1024) (7919/512):=
  wce FRW uBK9.1 uBK9.2
theorem uDW3:Covers 10 8 12 13 0 (3887/256) (7919/512):=(join uDW4 uDW5)
noncomputable def Foj:Plan:=⟨(7919/512),(45088721/2796200),0,6,10,8,12,13,0,70887359,16908271,983551404,10000000000,19234285723648,(271092836059/0x1d4fe6d60000000),⟨0,0,0,0,0,0,1214451058,93419312⟩⟩
private theorem uBLA:Valid Foj/\Priced Foj:=
  ub9 Foj (by decide +kernel) (ub8 Foj ⟨0,0,0,1214451056,0⟩ ⟨0,0,0,1214451056,0⟩ (by decide +kernel))
theorem uDW6:Covers 10 8 12 13 0 (7919/512) (45088721/2796200):=
  wce Foj uBLA.1 uBLA.2
theorem uBir:Covers 10 8 12 13 0 (661/50) (45088721/2796200):=(join (join (join uDW0 (join uDW7 uDXA)) (join uDXD (join uDXG uDXJ))) (join (join uDXM (join uDXP uDXS)) (join uDXV (join uDW3 uDW6))))
noncomputable def VBS:Plan:=⟨(701/50),(141/10),2,10,12,12,13,14,0,93626571,14784908,886808565,10000000000,35260000002560,(224197059877/0x69b73fea000000),⟨0,0,0,0,38773148,38773148,0,0⟩⟩
private theorem uBLT:Valid VBS/\Priced VBS:=
  ub9 VBS (by decide +kernel) (ub8 VBS ⟨0,0,38773148,0,38773148⟩ ⟨0,0,38773148,0,38773148⟩ (by decide +kernel))
theorem uDXY:Covers 12 12 13 14 0 (701/50) (141/10):=
  wce VBS uBLT.1 uBLT.2
theorem uBis:Covers 12 12 13 14 0 (701/50) (141/10):=uDXY
noncomputable def VBk:Plan:=⟨(141/10),(36333/2560),2,12,12,12,13,14,0,105246981,14881983,818248514,10000000000,42780000000000,(160575082787/0x36de2aaa400000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLU:Valid VBk/\Priced VBk:=
  ub9 VBk (by decide +kernel) (ub8 VBk ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXa:Covers 12 12 13 14 0 (141/10) (36333/2560):=
  wce VBk uBLU.1 uBLU.2
noncomputable def Vyi:Plan:=⟨(36333/2560),(3657/256),2,12,12,12,13,14,0,105052831,14979058,818248514,10000000000,42780000000000,(855731432989/82367592366342144),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLV:Valid Vyi/\Priced Vyi:=
  ub9 Vyi (by decide +kernel) (ub8 Vyi ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXb:Covers 12 12 13 14 0 (36333/2560) (3657/256):=
  wce Vyi uBLV.1 uBLV.2
theorem uDXZ:Covers 12 12 13 14 0 (141/10) (3657/256):=(join uDXa uDXb)
noncomputable def VeB:Plan:=⟨(3657/256),(14721/1024),2,12,12,12,13,14,0,104862367,15074290,815507311,10000000000,42780000000000,(855075125789/82091653837357056),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLW:Valid VeB/\Priced VeB:=
  ub9 VeB (by decide +kernel) (ub8 VeB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXd:Covers 12 12 13 14 0 (3657/256) (14721/1024):=
  wce VeB uBLW.1 uBLW.2
noncomputable def Vdo:Plan:=⟨(14721/1024),(7407/512),2,12,12,12,13,14,0,104671903,15169522,815507311,10000000000,42780000000000,(1136923240739/0x184dd3b78000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLX:Valid Vdo/\Priced Vdo:=
  ub9 Vdo (by decide +kernel) (ub8 Vdo ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXe:Covers 12 12 13 14 0 (14721/1024) (7407/512):=
  wce Vdo uBLX.1 uBLX.2
theorem uDXc:Covers 12 12 13 14 0 (3657/256) (7407/512):=(join uDXd uDXe)
noncomputable def FS2:Plan:=⟨(7407/512),(1863/128),2,12,12,12,13,14,0,104487583,15261682,815507311,10000000000,42780000000000,(1136093985059/0x184dd3b78000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLY:Valid FS2/\Priced FS2:=
  ub9 FS2 (by decide +kernel) (ub8 FS2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXg:Covers 12 12 13 14 0 (7407/512) (1863/128):=
  wce FS2 uBLY.1 uBLY.2
noncomputable def FOj:Plan:=⟨(1863/128),(7497/512),2,12,12,12,13,14,0,104303263,15353842,812784412,10000000000,42780000000000,(103205884489/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLZ:Valid FOj/\Priced FOj:=
  ub9 FOj (by decide +kernel) (ub8 FOj ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXh:Covers 12 12 13 14 0 (1863/128) (7497/512):=
  wce FOj uBLZ.1 uBLZ.2
theorem uDXf:Covers 12 12 13 14 0 (7407/512) (7497/512):=(join uDXg uDXh)
noncomputable def FKK:Plan:=⟨(7497/512),(1885/128),2,12,12,12,13,14,0,104127135,15441906,812784412,10000000000,42780000000000,(3326898327/319912249655296),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLa:Valid FKK/\Priced FKK:=
  ub9 FKK (by decide +kernel) (ub8 FKK ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXj:Covers 12 12 13 14 0 (7497/512) (1885/128):=
  wce FKK uBLa.1 uBLa.2
noncomputable def FAV:Plan:=⟨(1885/128),(7583/512),2,12,12,12,13,14,0,103951007,15529970,812784412,10000000000,42780000000000,(103061811785/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLb:Valid FAV/\Priced FAV:=
  ub9 FAV (by decide +kernel) (ub8 FAV ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDXk:Covers 12 12 13 14 0 (1885/128) (7583/512):=
  wce FAV uBLb.1 uBLb.2
theorem uDXi:Covers 12 12 13 14 0 (7497/512) (7583/512):=(join uDXj uDXk)
noncomputable def VqQ:Plan:=⟨(7583/512),(15251/1024),1,10,12,12,13,14,0,81424863,15617010,945355202,10000000000,27725769230848,(524668558961/0x1c2c7ce10000000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLc:Valid VqQ/\Priced VqQ:=
  ub9 VqQ (by decide +kernel) (ub8 VqQ ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXm:Covers 12 12 13 14 0 (7583/512) (15251/1024):=
  wce VqQ uBLc.1 uBLc.2
noncomputable def FGy:Plan:=⟨(15251/1024),(1917/128),1,10,12,12,13,14,0,81337823,15704050,945355202,10000000000,27725769230848,(4719902524409/0xfd9063e90000000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLd:Valid FGy/\Priced FGy:=
  ub9 FGy (by decide +kernel) (ub8 FGy ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXn:Covers 12 12 13 14 0 (15251/1024) (1917/128):=
  wce FGy uBLd.1 uBLd.2
theorem uDXl:Covers 12 12 13 14 0 (7583/512) (1917/128):=(join uDXm uDXn)
noncomputable def FG1:Plan:=⟨(1917/128),(965/64),1,10,12,12,13,14,0,81231328,15810545,941698119,10000000000,27725769230848,(1179328847407/0x3f2551cfe000000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLe:Valid FG1/\Priced FG1:=
  ub9 FG1 (by decide +kernel) (ub8 FG1 ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXp:Covers 12 12 13 14 0 (1917/128) (965/64):=
  wce FG1 uBLe.1 uBLe.2
noncomputable def FKZ:Plan:=⟨(965/64),(1943/128),1,10,12,12,13,14,0,81124832,15917041,938069221,10000000000,27725769230848,(1178682057263/0x3ee70681a000000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLf:Valid FKZ/\Priced FKZ:=
  ub9 FKZ (by decide +kernel) (ub8 FKZ ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXq:Covers 12 12 13 14 0 (965/64) (1943/128):=
  wce FKZ uBLf.1 uBLf.2
theorem uDXo:Covers 12 12 13 14 0 (1917/128) (1943/128):=(join uDXp uDXq)
noncomputable def FED:Plan:=⟨(1943/128),(15667/1024),1,10,12,12,13,14,0,80998880,16042993,938069221,10000000000,27725769230848,(1177917103535/0x3ee70681a000000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLg:Valid FED/\Priced FED:=
  ub9 FED (by decide +kernel) (ub8 FED ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXs:Covers 12 12 13 14 0 (1943/128) (15667/1024):=
  wce FED uBLg.1 uBLg.2
noncomputable def ViW:Plan:=⟨(15667/1024),(7895/512),1,10,12,12,13,14,0,80872928,16168945,934468185,10000000000,27725769230848,(1177152149807/0x3ea935a42000000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLh:Valid ViW/\Priced ViW:=
  ub9 ViW (by decide +kernel) (ub8 ViW ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXt:Covers 12 12 13 14 0 (15667/1024) (7895/512):=
  wce ViW uBLh.1 uBLh.2
theorem uDXr:Covers 12 12 13 14 0 (1943/128) (7895/512):=(join uDXs uDXt)
noncomputable def FjW:Plan:=⟨(7895/512),(15935/1024),1,10,12,12,13,14,0,80724448,16317425,930894690,10000000000,27725769230848,(293304660667/0xf9af7739000000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLi:Valid FjW/\Priced FjW:=
  ub9 FjW (by decide +kernel) (ub8 FjW ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXv:Covers 12 12 13 14 0 (7895/512) (15935/1024):=
  wce FjW uBLi.1 uBLi.2
noncomputable def FUS:Plan:=⟨(15935/1024),(1005/64),1,10,12,12,13,14,0,80575968,16465905,927348421,10000000000,27725769230848,(97694988649/0x52e95227800000),⟨2625868056,238715278,238715278,0,0,352897970,0,25206998⟩⟩
private theorem uBLj:Valid FUS/\Priced FUS:=
  ub9 FUS (by decide +kernel) (ub8 FUS ⟨0,0,352897970,0,0⟩ ⟨238715278,0,352897970,0,0⟩ (by decide +kernel))
theorem uDXw:Covers 12 12 13 14 0 (15935/1024) (1005/64):=
  wce FUS uBLj.1 uBLj.2
theorem uDXu:Covers 12 12 13 14 0 (7895/512) (1005/64):=(join uDXv uDXw)
noncomputable def FXa:Plan:=⟨(1005/64),(47185871/2796200),0,6,12,12,13,14,0,70887359,17694702,960272062,10000000000,19648461543424,(271092836059/0x1c9e4b5f0000000),⟨1241319444,112847222,112847222,0,0,995592949,0,71113782⟩⟩
private theorem uBLk:Valid FXa/\Priced FXa:=
  ub9 FXa (by decide +kernel) (ub8 FXa ⟨0,0,995592948,0,0⟩ ⟨112847222,0,995592948,0,0⟩ (by decide +kernel))
theorem uDXx:Covers 12 12 13 14 0 (1005/64) (47185871/2796200):=
  wce FXa uBLk.1 uBLk.2
theorem uBit:Covers 12 12 13 14 0 (141/10) (47185871/2796200):=(join (join (join uDXZ uDXc) (join uDXf uDXi)) (join (join uDXl uDXo) (join uDXr (join uDXu uDXx))))
end ProximityPrize.SubmissionBinaryLower.uje
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def Vbs:Plan:=⟨(8388598/1048575),(2165307119/268435200),2,10,6,6,7,8,0,106279925,8458231,971772335,10000000000,34392857146368,(2192357661737/0x412993e4e000000),⟨2374751984,425347222,673363095,0,0,4280396469,0,31001984⟩⟩
private theorem uBGR:Valid Vbs/\Priced Vbs:=
  ub9 Vbs (by decide +kernel) (ub8 Vbs ⟨0,0,248015872,0,0⟩ ⟨673363094,0,0,0,0⟩ (by decide +kernel))
theorem uDQJ:Covers 6 6 7 8 0 (8388598/1048575) (2165307119/268435200):=
  wce Vbs uBGR.1 uBGR.2
noncomputable def Fsy:Plan:=⟨(2165307119/268435200),(1041/128),2,10,6,6,7,8,0,106140659,8527864,971772335,10000000000,34392857146944,(8763558147893/0x104a64f938000000),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private theorem uBGS:Valid Fsy/\Priced Fsy:=
  ub9 Fsy (by decide +kernel) (ub8 Fsy ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
theorem uDQK:Covers 6 6 7 8 0 (2165307119/268435200) (1041/128):=
  wce Fsy uBGS.1 uBGS.2
theorem uDQI:Covers 6 6 7 8 0 (8388598/1048575) (1041/128):=(join uDQJ uDQK)
noncomputable def VjH:Plan:=⟨(1041/128),(4199/512),2,10,6,6,7,8,0,105997299,8599544,971772335,10000000000,34392857146944,(973057001677/0x1cf608d78000000),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private theorem uBGT:Valid VjH/\Priced VjH:=
  ub9 VjH (by decide +kernel) (ub8 VjH ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
theorem uDQM:Covers 6 6 7 8 0 (1041/128) (4199/512):=
  wce VjH uBGT.1 uBGT.2
noncomputable def VhI:Plan:=⟨(4199/512),(2117/256),2,10,6,6,7,8,0,105853939,8671224,967908426,10000000000,34392857146944,(2182550208469/0x40e73fd34000000),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private theorem uBGU:Valid VhI/\Priced VhI:=
  ub9 VhI (by decide +kernel) (ub8 VhI ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
theorem uDQN:Covers 6 6 7 8 0 (4199/512) (2117/256):=
  wce VhI uBGU.1 uBGU.2
theorem uDQL:Covers 6 6 7 8 0 (1041/128) (2117/256):=(join uDQM uDQN)
noncomputable def Vf7:Plan:=⟨(2117/256),(4271/512),2,10,6,6,7,8,0,105702387,8747000,967908426,10000000000,34392857146944,(726994513223/97432852387332096),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private theorem uBGV:Valid Vf7/\Priced Vf7:=
  ub9 Vf7 (by decide +kernel) (ub8 Vf7 ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
theorem uDQP:Covers 6 6 7 8 0 (2117/256) (4271/512):=
  wce Vf7 uBGV.1 uBGV.2
noncomputable def Fkn:Plan:=⟨(4271/512),(1077/128),2,10,6,6,7,8,0,105550835,8822776,967908426,10000000000,34392857146944,(2179416870869/0x40e73fd34000000),⟨248015873,0,248015873,0,0,248015873,0,31001984⟩⟩
private theorem uBGW:Valid Fkn/\Priced Fkn:=
  ub9 Fkn (by decide +kernel) (ub8 Fkn ⟨0,0,248015872,0,0⟩ ⟨248015872,0,0,0,0⟩ (by decide +kernel))
theorem uDQQ:Covers 6 6 7 8 0 (4271/512) (1077/128):=
  wce Fkn uBGW.1 uBGW.2
theorem uDQO:Covers 6 6 7 8 0 (2117/256) (1077/128):=(join uDQP uDQQ)
noncomputable def FQg:Plan:=⟨(1077/128),(8693/1024),2,10,6,6,7,8,0,105393139,8901624,967908426,10000000000,34392857146368,(2177786688469/0x40e73fd34000000),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private theorem uBGX:Valid FQg/\Priced FQg:=
  ub9 FQg (by decide +kernel) (ub8 FQg ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide +kernel))
theorem uDQS:Covers 6 6 7 8 0 (1077/128) (8693/1024):=
  wce FQg uBGX.1 uBGX.2
noncomputable def FN3:Plan:=⟨(8693/1024),(4385/512),2,10,6,6,7,8,0,105235443,8980472,964075123,10000000000,34392857146368,(241795167341/0x72ed3ce6000000),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private theorem uBGY:Valid FN3/\Priced FN3:=
  ub9 FN3 (by decide +kernel) (ub8 FN3 ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide +kernel))
theorem uDQT:Covers 6 6 7 8 0 (8693/1024) (4385/512):=
  wce FN3 uBGY.1 uBGY.2
theorem uDQR:Covers 6 6 7 8 0 (1077/128) (4385/512):=(join uDQS uDQT)
noncomputable def Vso:Plan:=⟨(4385/512),(4427/512),2,10,6,6,7,8,0,105063411,9066488,964075123,10000000000,34392857146368,(724792708423/97046979472785408),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private theorem uBGZ:Valid Vso/\Priced Vso:=
  ub9 Vso (by decide +kernel) (ub8 Vso ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide +kernel))
theorem uDQV:Covers 6 6 7 8 0 (4385/512) (4427/512):=
  wce Vso uBGZ.1 uBGZ.2
noncomputable def Fku:Plan:=⟨(4427/512),(4469/512),2,10,6,6,7,8,0,104891379,9152504,964075123,10000000000,34392857146368,(5985123263/802041152667648),⟨0,0,0,0,0,248015873,0,31001984⟩⟩
private theorem uBGa:Valid Fku/\Priced Fku:=
  ub9 Fku (by decide +kernel) (ub8 Fku ⟨0,0,248015872,0,0⟩ ⟨0,0,248015872,0,0⟩ (by decide +kernel))
theorem uDQW:Covers 6 6 7 8 0 (4427/512) (4469/512):=
  wce Fku uBGa.1 uBGa.2
theorem uDQU:Covers 6 6 7 8 0 (4385/512) (4469/512):=(join uDQV uDQW)
noncomputable def FfK:Plan:=⟨(4469/512),(89/10),2,9,6,6,7,8,0,98624471,9332318,1003830830,10000000000,31144285722624,(952378672097/0x21a7f2f9e000000),⟨0,0,0,0,0,198412698,0,24801587⟩⟩
private theorem uBGb:Valid FfK/\Priced FfK:=
  ub9 FfK (by decide +kernel) (ub8 FfK ⟨0,0,198412696,0,0⟩ ⟨0,0,198412696,0,0⟩ (by decide +kernel))
theorem uDQX:Covers 6 6 7 8 0 (4469/512) (89/10):=
  wce FfK uBGb.1 uBGb.2
theorem FAY:Covers 6 6 7 8 0 (8388598/1048575) (89/10):=(join (join uDQI (join uDQL uDQO)) (join uDQR (join uDQU uDQX)))
noncomputable def VA3:Plan:=⟨(11534323/1048575),(5956954063/536870400),2,10,8,4,10,11,0,99927035,11634676,927348421,10000000000,35250333330624,(0xf460777fe7/0x1f177eced000000),⟨38194444,0,6365741,0,26304714,4619145821,0,578704⟩⟩
private theorem uBHg:Valid VA3/\Priced VA3:=
  ub9 VA3 (by decide +kernel) (ub8 VA3 ⟨0,0,32670458,0,26304714⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
theorem uDR5:Covers 8 4 10 11 0 (11534323/1048575) (5956954063/536870400):=
  wce VA3 uBHg.1 uBHg.2
noncomputable def Fyd:Plan:=⟨(5956954063/536870400),(2865/256),2,10,8,4,10,11,0,99726329,11735029,927348421,10000000000,35250333330624,(0xf428c76b89/0x1f177eced000000),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private theorem uBHh:Valid Fyd/\Priced Fyd:=
  ub9 Fyd (by decide +kernel) (ub8 Fyd ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
theorem uDR6:Covers 8 4 10 11 0 (5956954063/536870400) (2865/256):=
  wce Fyd uBHh.1 uBHh.2
theorem uDR4:Covers 8 4 10 11 0 (11534323/1048575) (2865/256):=(join uDR5 uDR6)
noncomputable def Vrs:Plan:=⟨(2865/256),(2891/256),2,10,8,4,10,11,0,99513337,11841525,923829069,10000000000,35250333330624,(0xf3625f115f/0x1ef949db5000000),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private theorem uBHi:Valid Vrs/\Priced Vrs:=
  ub9 Vrs (by decide +kernel) (ub8 Vrs ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
theorem uDR8:Covers 8 4 10 11 0 (2865/256) (2891/256):=
  wce Vrs uBHi.1 uBHi.2
noncomputable def FmS:Plan:=⟨(2891/256),(2917/256),2,10,8,4,10,11,0,99300345,11948021,923829069,10000000000,35250333330624,(38679867405/5166426612563968),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private theorem uBHj:Valid FmS/\Priced FmS:=
  ub9 FmS (by decide +kernel) (ub8 FmS ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
theorem uDR9:Covers 8 4 10 11 0 (2891/256) (2917/256):=
  wce FmS uBHj.1 uBHj.2
theorem uDR7:Covers 8 4 10 11 0 (2865/256) (2917/256):=(join uDR8 uDR9)
noncomputable def VAC:Plan:=⟨(2917/256),(2877/250),2,10,8,4,10,11,0,99062383,12067002,920336329,10000000000,35250333330624,(0xf2e7d488c9/0x1edb4f611000000),⟨38194444,0,6365741,0,26304714,32670455,0,578704⟩⟩
private theorem uBHk:Valid VAC/\Priced VAC:=
  ub9 VAC (by decide +kernel) (ub8 VAC ⟨0,0,32670455,0,26304711⟩ ⟨6365741,0,26304717,0,26304714⟩ (by decide +kernel))
theorem uDSA:Covers 8 4 10 11 0 (2917/256) (2877/250):=
  wce VAC uBHk.1 uBHk.2
theorem FuR:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):=(join uDR4 (join uDR7 uDSA))
noncomputable def VDW:Plan:=⟨(10485748/1048575),(2723149019/268435200),1,10,8,8,9,10,1,86404572,10637301,1065334737,10000000000,25313333333056,(819508489673/0x2f9fc9dcc000000),⟨5358796296,570023148,1938657407,0,1102430556,1484166613,0,66550926⟩⟩
private theorem uBHz:Valid VDW/\Priced VDW:=
  ub9 VDW (by decide +kernel) (ub8 VDW ⟨0,0,1484166613,0,818657353⟩ ⟨1938657407,0,399305557,0,1102430556⟩ (by decide +kernel))
theorem uDSS:Covers 8 8 9 10 1 (10485748/1048575) (2723149019/268435200):=
  wce VDW uBHz.1 uBHz.2
noncomputable def FgJ:Plan:=⟨(2723149019/268435200),(1317/128),2,8,8,8,9,10,1,89804119,10788854,1029298017,10000000000,28570000000000,(6514427319055/0x1141449348000000),⟨2083333333,260416667,520833333,0,441984954,441984954,0,0⟩⟩
private theorem uBH0:Valid FgJ/\Priced FgJ:=
  ub9 FgJ (by decide +kernel) (ub8 FgJ ⟨0,0,441984954,0,441984954⟩ ⟨520833333,0,181568288,0,441984954⟩ (by decide +kernel))
theorem uDST:Covers 8 8 9 10 1 (2723149019/268435200) (1317/128):=
  wce FgJ uBH0.1 uBH0.2
theorem uDSR:Covers 8 8 9 10 1 (10485748/1048575) (1317/128):=(join uDSS uDST)
noncomputable def Vom:Plan:=⟨(1317/128),(10623/1024),2,8,8,8,9,10,1,89625943,10877942,1029298017,10000000000,28098571505664,(591739468685/0x19191ded8000000),⟨223214286,0,223214286,0,148809524,265273644,0,18601190⟩⟩
private theorem uBIC:Valid Vom/\Priced Vom:=
  ub9 Vom (by decide +kernel) (ub8 Vom ⟨0,0,265273644,0,79261744⟩ ⟨223214286,0,111607138,0,148809524⟩ (by decide +kernel))
theorem uDSl:Covers 8 8 9 10 1 (1317/128) (10623/1024):=
  wce Vom uBIC.1 uBIC.2
noncomputable def Fs4:Plan:=⟨(10623/1024),(5355/512),2,8,8,8,9,10,1,89447767,10967030,1024964127,10000000000,28098571505664,(6503840992015/0x112eab38b8000000),⟨223214286,0,223214286,0,148809524,265273644,0,18601190⟩⟩
private theorem uBID:Valid Fs4/\Priced Fs4:=
  ub9 Fs4 (by decide +kernel) (ub8 Fs4 ⟨0,0,265273644,0,79261744⟩ ⟨223214286,0,111607138,0,148809524⟩ (by decide +kernel))
theorem uDSm:Covers 8 8 9 10 1 (10623/1024) (5355/512):=
  wce Fs4 uBID.1 uBID.2
theorem uDSk:Covers 8 8 9 10 1 (1317/128) (5355/512):=(join uDSl uDSm)
noncomputable def Vj9:Plan:=⟨(5355/512),(10791/1024),2,8,8,8,9,10,1,89281879,11049974,1024964127,10000000000,28098571574784,(6498912874255/0x112eab38b8000000),⟨0,0,0,0,79261739,265273644,0,18601190⟩⟩
private theorem uBIE:Valid Vj9/\Priced Vj9:=
  ub9 Vj9 (by decide +kernel) (ub8 Vj9 ⟨0,0,265273639,0,79261739⟩ ⟨0,0,265273639,0,79261739⟩ (by decide +kernel))
theorem uDSo:Covers 8 8 9 10 1 (5355/512) (10791/1024):=
  wce Vj9 uBIE.1 uBIE.2
noncomputable def VjS:Plan:=⟨(10791/1024),(1359/128),2,8,8,8,9,10,1,89115991,11132918,1024964127,10000000000,28098571574784,(1619771105339/0x44baace2e000000),⟨0,0,0,0,79261739,265273644,0,18601190⟩⟩
private theorem uBIF:Valid VjS/\Priced VjS:=
  ub9 VjS (by decide +kernel) (ub8 VjS ⟨0,0,265273639,0,79261739⟩ ⟨0,0,265273639,0,79261739⟩ (by decide +kernel))
theorem uDSp:Covers 8 8 9 10 1 (10791/1024) (1359/128):=
  wce VjS uBIF.1 uBIF.2
theorem uDSn:Covers 8 8 9 10 1 (5355/512) (1359/128):=(join uDSo uDSp)
noncomputable def Vp9:Plan:=⟨(1359/128),(10955/1024),2,10,8,8,9,10,1,100760567,11217910,934468185,10000000000,35203827160320,(4713745261/629910585999360),⟨2859653635,408521948,408521948,0,0,18218450,0,1821845⟩⟩
private theorem uBIG:Valid Vp9/\Priced Vp9:=
  ub9 Vp9 (by decide +kernel) (ub8 Vp9 ⟨0,0,18218450,0,0⟩ ⟨408521948,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSr:Covers 8 8 9 10 1 (1359/128) (10955/1024):=
  wce Vp9 uBIG.1 uBIG.2
noncomputable def VCN:Plan:=⟨(10955/1024),(5519/512),2,10,8,8,9,10,1,100590583,11302902,930894690,10000000000,35203827160320,(0xf51893172b/0x1f35eee72000000),⟨2859653635,408521948,408521948,0,0,18218450,0,1821845⟩⟩
private theorem uBIH:Valid VCN/\Priced VCN:=
  ub9 VCN (by decide +kernel) (ub8 VCN ⟨0,0,18218450,0,0⟩ ⟨408521948,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSs:Covers 8 8 9 10 1 (10955/1024) (5519/512):=
  wce VCN uBIH.1 uBIH.2
theorem uDSq:Covers 8 8 9 10 1 (1359/128) (5519/512):=(join uDSr uDSs)
noncomputable def FYM:Plan:=⟨(5519/512),(1391/128),2,10,8,8,9,10,1,100406263,11395062,930894690,10000000000,35203827160320,(0xf4e56ee72b/0x1f35eee72000000),⟨2859653635,408521948,408521948,0,0,18218450,0,1821845⟩⟩
private theorem uBII:Valid FYM/\Priced FYM:=
  ub9 FYM (by decide +kernel) (ub8 FYM ⟨0,0,18218450,0,0⟩ ⟨408521948,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSu:Covers 8 8 9 10 1 (5519/512) (1391/128):=
  wce FYM uBII.1 uBII.2
noncomputable def Vzk:Plan:=⟨(1391/128),(5609/512),2,10,8,8,9,10,1,100221943,11487222,930894690,10000000000,35203827160320,(95542114657/0x2d65b896000000),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIJ:Valid Vzk/\Priced Vzk:=
  ub9 Vzk (by decide +kernel) (ub8 Vzk ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSv:Covers 8 8 9 10 1 (1391/128) (5609/512):=
  wce Vzk uBIJ.1 uBIJ.2
theorem uDSt:Covers 8 8 9 10 1 (5519/512) (5609/512):=(join uDSu uDSv)
noncomputable def FCj:Plan:=⟨(5609/512),(5657/512),2,10,8,8,9,10,1,100025337,11585525,927348421,10000000000,35203827160320,(350016020099/0xa5d2a44f000000),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIK:Valid FCj/\Priced FCj:=
  ub9 FCj (by decide +kernel) (ub8 FCj ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSx:Covers 8 8 9 10 1 (5609/512) (5657/512):=
  wce FCj uBIK.1 uBIK.2
noncomputable def Fw5:Plan:=⟨(5657/512),(5705/512),2,10,8,8,9,10,1,99828729,11683829,927348421,10000000000,35203827160320,(116570316673/0x374636c5000000),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIL:Valid Fw5/\Priced Fw5:=
  ub9 Fw5 (by decide +kernel) (ub8 Fw5 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSy:Covers 8 8 9 10 1 (5657/512) (5705/512):=
  wce Fw5 uBIL.1 uBIL.2
theorem uDSw:Covers 8 8 9 10 1 (5609/512) (5705/512):=(join uDSx uDSy)
noncomputable def FVj:Plan:=⟨(5705/512),(11525/1024),1,8,8,8,9,10,1,79333004,11801589,1084316216,10000000000,22513333350400,(460340701707/0x2050ad1c0000000),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private theorem uBIM:Valid FVj/\Priced FVj:=
  ub9 FVj (by decide +kernel) (ub8 FVj ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
theorem uDS0:Covers 8 8 9 10 1 (5705/512) (11525/1024):=
  wce FVj uBIM.1 uBIM.2
noncomputable def Vgj:Plan:=⟨(11525/1024),(1455/128),1,8,8,8,9,10,1,79215244,11919349,1079507715,10000000000,22513333350400,(1380118297121/0x6083f8848000000),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private theorem uBIN:Valid Vgj/\Priced Vgj:=
  ub9 Vgj (by decide +kernel) (ub8 Vgj ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
theorem uDS1:Covers 8 8 9 10 1 (11525/1024) (1455/128):=
  wce Vgj uBIN.1 uBIN.2
theorem uDSz:Covers 8 8 9 10 1 (5705/512) (1455/128):=(join uDS0 uDS1)
noncomputable def Fpq:Plan:=⟨(1455/128),(11793/1024),1,8,8,8,9,10,1,79058572,12076021,1079507715,10000000000,22513333350400,(125355985411/0x8c62ddd8000000),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private theorem uBIO:Valid Fpq/\Priced Fpq:=
  ub9 Fpq (by decide +kernel) (ub8 Fpq ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
theorem uDS3:Covers 8 8 9 10 1 (1455/128) (11793/1024):=
  wce Fpq uBIO.1 uBIO.2
noncomputable def Fk3:Plan:=⟨(11793/1024),(5973/512),1,8,8,8,9,10,1,78901900,12232693,1074741673,10000000000,22513333350400,(1377713381921/0x6016e27d8000000),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private theorem uBIP:Valid Fk3/\Priced Fk3:=
  ub9 Fk3 (by decide +kernel) (ub8 Fk3 ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
theorem uDS4:Covers 8 8 9 10 1 (11793/1024) (5973/512):=
  wce Fk3 uBIP.1 uBIP.2
theorem uDS2:Covers 8 8 9 10 1 (1455/128) (5973/512):=(join uDS3 uDS4)
noncomputable def Fhz:Plan:=⟨(5973/512),(12147/1024),1,8,8,8,9,10,1,78696076,12438517,1070017530,10000000000,22513333350400,(1376133682721/0x5faac1f70000000),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private theorem uBIQ:Valid Fhz/\Priced Fhz:=
  ub9 Fhz (by decide +kernel) (ub8 Fhz ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
theorem uDS6:Covers 8 8 9 10 1 (5973/512) (12147/1024):=
  wce Fhz uBIQ.1 uBIQ.2
noncomputable def FYT:Plan:=⟨(12147/1024),(3087/256),1,8,8,8,9,10,1,78490253,12644340,1060692752,10000000000,22513333350400,(293733283087/91519567251111936),⟨0,0,0,0,0,578703704,0,57870370⟩⟩
private theorem uBIR:Valid FYT/\Priced FYT:=
  ub9 FYT (by decide +kernel) (ub8 FYT ⟨0,0,578703700,0,0⟩ ⟨0,0,578703700,0,0⟩ (by decide +kernel))
theorem uDS7:Covers 8 8 9 10 1 (12147/1024) (3087/256):=
  wce FYT uBIR.1 uBIR.2
theorem uDS5:Covers 8 8 9 10 1 (5973/512) (3087/256):=(join uDS6 uDS7)
noncomputable def FOH:Plan:=⟨(3087/256),(12609/1024),1,14,8,8,9,10,1,95944829,12911604,920336329,10000000000,31393333335040,(6494013909743/0xf6da7b088000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBIS:Valid FOH/\Priced FOH:=
  ub9 FOH (by decide +kernel) (ub8 FOH ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDS9:Covers 8 8 9 10 1 (3087/256) (12609/1024):=
  wce FOH uBIS.1 uBIS.2
noncomputable def FNW:Plan:=⟨(12609/1024),(6435/512),1,14,8,8,9,10,1,95677565,13178868,913429484,10000000000,31393333335040,(6484893525743/0xf50039a60000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBIT:Valid FNW/\Priced FNW:=
  ub9 FNW (by decide +kernel) (ub8 FNW ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDTA:Covers 8 8 9 10 1 (12609/1024) (6435/512):=
  wce FNW uBIT.1 uBIT.2
theorem uDS8:Covers 8 8 9 10 1 (3087/256) (6435/512):=(join uDS9 uDTA)
noncomputable def FJl:Plan:=⟨(6435/512),(13209/1024),1,14,8,8,9,10,1,95330429,13526004,906625534,10000000000,31393333335040,(358663217837/0xd82807f8000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBH1:Valid FJl/\Priced FJl:=
  ub9 FJl (by decide +kernel) (ub8 FJl ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDSV:Covers 8 8 9 10 1 (6435/512) (13209/1024):=
  wce FJl uBH1.1 uBH1.2
noncomputable def ViV:Plan:=⟨(13209/1024),(3387/256),1,14,8,8,9,10,1,94983294,13873139,899922197,10000000000,31393333335040,(358019282527/0xd68ee454000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBH2:Valid ViV/\Priced ViV:=
  ub9 ViV (by decide +kernel) (ub8 ViV ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDSW:Covers 8 8 9 10 1 (13209/1024) (3387/256):=
  wce ViV uBH2.1 uBH2.2
theorem uDSU:Covers 8 8 9 10 1 (6435/512) (3387/256):=(join uDSV uDSW)
noncomputable def Von:Plan:=⟨(3387/256),(13971/1024),1,14,8,8,9,10,1,94550142,14306291,893317258,10000000000,31393333335040,(357215785567/0xd4fbc228000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBH3:Valid Von/\Priced Von:=
  ub9 Von (by decide +kernel) (ub8 Von ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDSY:Covers 8 8 9 10 1 (3387/256) (13971/1024):=
  wce Von uBH3.1 uBH3.2
noncomputable def ViP:Plan:=⟨(13971/1024),(7197/512),1,14,8,8,9,10,1,94116991,14739442,886808565,10000000000,31393333335040,(355490618419/0xd36e7fd4000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBH4:Valid ViP/\Priced ViP:=
  ub9 ViP (by decide +kernel) (ub8 ViP ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDSZ:Covers 8 8 9 10 1 (13971/1024) (7197/512):=
  wce ViP uBH4.1 uBH4.2
theorem uDSX:Covers 8 8 9 10 1 (3387/256) (7197/512):=(join uDSY uDSZ)
noncomputable def FQF:Plan:=⟨(7197/512),(7449/512),1,14,8,8,9,10,1,93600895,15255538,877221437,10000000000,31393333335040,(354555380787/0xd12558f4000000),⟨0,0,0,0,0,839120370,0,83912037⟩⟩
private theorem uBH5:Valid FQF/\Priced FQF:=
  ub9 FQF (by decide +kernel) (ub8 FQF ⟨0,0,839120370,0,0⟩ ⟨0,0,839120370,0,0⟩ (by decide +kernel))
theorem uDSb:Covers 8 8 9 10 1 (7197/512) (7449/512):=
  wce FQF uBH5.1 uBH5.2
noncomputable def VtA:Plan:=⟨(7449/512),(7701/512),1,14,8,8,9,10,1,93084800,15771633,867839381,10000000000,32171111111936,(793616443217/0x1d18b9a3d000000),⟨0,0,0,0,0,670331790,0,67033179⟩⟩
private theorem uBH6:Valid VtA/\Priced VtA:=
  ub9 VtA (by decide +kernel) (ub8 VtA ⟨0,0,670331790,0,0⟩ ⟨0,0,670331790,0,0⟩ (by decide +kernel))
theorem uDSc:Covers 8 8 9 10 1 (7449/512) (7701/512):=
  wce VtA uBH6.1 uBH6.2
theorem uDSa:Covers 8 8 9 10 1 (7197/512) (7701/512):=(join uDSb uDSc)
noncomputable def FOL:Plan:=⟨(7701/512),(7985/512),1,14,8,8,9,10,1,92503168,16353265,855637762,10000000000,32171111111936,(87921909513/0x32ffff02000000),⟨0,0,0,0,0,670331790,0,67033179⟩⟩
private theorem uBH7:Valid FOL/\Priced FOL:=
  ub9 FOL (by decide +kernel) (ub8 FOL ⟨0,0,670331790,0,0⟩ ⟨0,0,670331790,0,0⟩ (by decide +kernel))
theorem uDSe:Covers 8 8 9 10 1 (7701/512) (7985/512):=
  wce FOL uBH7.1 uBH7.2
noncomputable def FhJ:Plan:=⟨(7985/512),(8269/512),1,14,8,8,9,10,1,91921537,16934896,846709360,10000000000,32171111111936,(0xf451cf7b63/0x25d9d1d40000000),⟨0,0,0,0,0,670331790,0,67033179⟩⟩
private theorem uBH8:Valid FhJ/\Priced FhJ:=
  ub9 FhJ (by decide +kernel) (ub8 FhJ ⟨0,0,670331790,0,0⟩ ⟨0,0,670331790,0,0⟩ (by decide +kernel))
theorem uDSf:Covers 8 8 9 10 1 (7985/512) (8269/512):=
  wce FhJ uBH8.1 uBH8.2
theorem uDSd:Covers 8 8 9 10 1 (7701/512) (8269/512):=(join uDSe uDSf)
noncomputable def Vxb:Plan:=⟨(8269/512),(4291/256),1,10,8,8,9,10,1,79465953,17575920,906625534,10000000000,26091111111168,(4651417364695/0xf32d08f70000000),⟨0,0,0,0,0,496720679,0,49672068⟩⟩
private theorem uBH9:Valid Vxb/\Priced Vxb:=
  ub9 Vxb (by decide +kernel) (ub8 Vxb ⟨0,0,496720679,0,0⟩ ⟨0,0,496720679,0,0⟩ (by decide +kernel))
theorem uDSh:Covers 8 8 9 10 1 (8269/512) (4291/256):=
  wce Vxb uBH9.1 uBH9.2
noncomputable def FSL:Plan:=⟨(4291/256),(8895/512),1,10,8,8,9,10,1,78824930,18216943,893317258,10000000000,26091111111168,(4636657811545/0xef9b3a6d0000000),⟨0,0,0,0,0,496720679,0,49672068⟩⟩
private theorem uBIA:Valid FSL/\Priced FSL:=
  ub9 FSL (by decide +kernel) (ub8 FSL ⟨0,0,496720679,0,0⟩ ⟨0,0,496720679,0,0⟩ (by decide +kernel))
theorem uDSi:Covers 8 8 9 10 1 (4291/256) (8895/512):=
  wce FSL uBIA.1 uBIA.2
theorem uDSg:Covers 8 8 9 10 1 (8269/512) (8895/512):=(join uDSh uDSi)
noncomputable def Vsb:Plan:=⟨(8895/512),(74448821/4194300),1,8,8,8,9,10,1,72522387,18612206,923829069,10000000000,22707777776128,(437188874165/0x1b8841a68000000),⟨0,0,0,0,0,536506559,0,53650656⟩⟩
private theorem uBIB:Valid Vsb/\Priced Vsb:=
  ub9 Vsb (by decide +kernel) (ub8 Vsb ⟨0,0,536506559,0,0⟩ ⟨0,0,536506559,0,0⟩ (by decide +kernel))
theorem uDSj:Covers 8 8 9 10 1 (8895/512) (74448821/4194300):=
  wce Vsb uBIB.1 uBIB.2
theorem FfL:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):=(join (join (join (join uDSR uDSk) (join uDSn uDSq)) (join (join uDSt uDSw) (join uDSz uDS2))) (join (join (join uDS5 uDS8) (join uDSU uDSX)) (join (join uDSa uDSd) (join uDSg uDSj))))
noncomputable def FV8:Plan:=⟨(9437173/1048575),(4879018963/536870400),2,10,6,6,8,9,0,104137719,9529334,956498887,10000000000,34450000005120,(8638977344515/0x1008d90ff8000000),⟨0,0,0,0,0,4533442290,260416667,28935185⟩⟩
private theorem uBKE:Valid FV8/\Priced FV8:=
  ub9 FV8 (by decide +kernel) (ub8 FV8 ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
theorem uDVj:Covers 6 6 8 9 0 (9437173/1048575) (4879018963/536870400):=
  wce FV8 uBKE.1 uBKE.2
noncomputable def Fn3:Plan:=⟨(4879018963/536870400),(2349/256),2,10,6,6,8,9,0,103953397,9621495,956498887,10000000000,34450000005120,(8631513962413/0x1008d90ff8000000),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private theorem uBKF:Valid Fn3/\Priced Fn3:=
  ub9 Fn3 (by decide +kernel) (ub8 Fn3 ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
theorem uDVk:Covers 6 6 8 9 0 (4879018963/536870400) (2349/256):=
  wce Fn3 uBKF.1 uBKF.2
theorem uDVi:Covers 6 6 8 9 0 (9437173/1048575) (2349/256):=(join uDVj uDVk)
noncomputable def FyK:Plan:=⟨(2349/256),(2373/256),2,10,6,6,8,9,0,103756789,9719799,952755249,10000000000,34450000005120,(477952647347/0xe32790c4000000),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private theorem uBKG:Valid FyK/\Priced FyK:=
  ub9 FyK (by decide +kernel) (ub8 FyK ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
theorem uDVm:Covers 6 6 8 9 0 (2349/256) (2373/256):=
  wce FyK uBKG.1 uBKG.2
noncomputable def Fqx:Plan:=⟨(2373/256),(2397/256),2,10,6,6,8,9,0,103560181,9818103,952755249,10000000000,34450000005120,(477519126707/0xe32790c4000000),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private theorem uBKH:Valid Fqx/\Priced Fqx:=
  ub9 Fqx (by decide +kernel) (ub8 Fqx ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
theorem uDVn:Covers 6 6 8 9 0 (2373/256) (2397/256):=
  wce Fqx uBKH.1 uBKH.2
theorem uDVl:Covers 6 6 8 9 0 (2349/256) (2397/256):=(join uDVm uDVn)
noncomputable def VjA:Plan:=⟨(2397/256),(19/2),2,10,6,6,8,9,0,103273461,9961463,952755249,10000000000,34450000005120,(476886909107/0xe32790c4000000),⟨0,0,0,0,0,0,260416667,28935185⟩⟩
private theorem uBKI:Valid VjA/\Priced VjA:=
  ub9 VjA (by decide +kernel) (ub8 VjA ⟨0,0,0,260416665,0⟩ ⟨0,0,0,260416665,0⟩ (by decide +kernel))
theorem uDVo:Covers 6 6 8 9 0 (2397/256) (19/2):=
  wce VjA uBKI.1 uBKI.2
theorem Fjj:Covers 6 6 8 9 0 (9437173/1048575) (19/2):=(join uDVi (join uDVl uDVo))
noncomputable def Fke:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,4,8,10,0,102030329,10583029,941698119,10000000000,35245714285504,(2838405407807/0x5431c26a8000000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBM3:Valid Fke/\Priced Fke:=
  ub9 Fke (by decide +kernel) (ub8 Fke ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZl:Covers 8 4 8 10 0 (10485748/1048575) (10837021601/1073740800):=
  wce Fke uBM3.1 uBM3.2
noncomputable def FVs:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,4,8,10,0,101835767,10680310,941698119,10000000000,35245714285504,(708971481797/94794436495540224),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBM4:Valid FVs/\Priced FVs:=
  ub9 FVs (by decide +kernel) (ub8 FVs ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZm:Covers 8 4 8 10 0 (10837021601/1073740800) (5215/512):=
  wce FVs uBM4.1 uBM4.2
theorem uDZk:Covers 8 4 8 10 0 (10485748/1048575) (5215/512):=(join uDZl uDZm)
noncomputable def Flm:Plan:=⟨(5215/512),(5263/512),2,10,8,4,8,10,0,101639159,10778614,938069221,10000000000,35245714285504,(33126852475/0xfb9c1a0680000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBM5:Valid Flm/\Priced Flm:=
  ub9 Flm (by decide +kernel) (ub8 Flm ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZo:Covers 8 4 8 10 0 (5215/512) (5263/512):=
  wce Flm uBM5.1 uBM5.2
noncomputable def VaT:Plan:=⟨(5263/512),(5311/512),2,10,8,4,8,10,0,101442551,10876918,938069221,10000000000,35245714285504,(33097619323/0xfb9c1a0680000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBM6:Valid VaT/\Priced VaT:=
  ub9 VaT (by decide +kernel) (ub8 VaT ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZp:Covers 8 4 8 10 0 (5263/512) (5311/512):=
  wce VaT uBM6.1 uBM6.2
theorem uDZn:Covers 8 4 8 10 0 (5215/512) (5311/512):=(join uDZo uDZp)
noncomputable def FZq:Plan:=⟨(5311/512),(21/2),2,10,8,4,8,10,0,101176311,11010038,938069221,10000000000,35245714285504,(33058032763/0xfb9c1a0680000),⟨3008432540,425347222,431547619,0,25531046,0,31731443,620040⟩⟩
private theorem uBM7:Valid FZq/\Priced FZq:=
  ub9 FZq (by decide +kernel) (ub8 FZq ⟨0,0,0,31731443,25531043⟩ ⟨431547619,0,0,25531049,25531046⟩ (by decide +kernel))
theorem uDZq:Covers 8 4 8 10 0 (5311/512) (21/2):=
  wce FZq uBM7.1 uBM7.2
theorem FKr:Covers 8 4 8 10 0 (10485748/1048575) (21/2):=(join uDZk (join uDZn uDZq))
end ProximityPrize.SubmissionBinaryLower.uje
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def Vwd:Plan:=⟨(10485748/1048575),(5426375113/536870400),2,6,8,4,7,10,0,78370489,10598389,1140182666,10000000000,22530000000512,(128519255071/0x80c443f8000000),⟨607638889,86805556,86805556,0,992063492,0,992063492,0⟩⟩
private theorem uBJa:Valid Vwd/\Priced Vwd:=
  ub9 Vwd (by decide +kernel) (ub8 Vwd ⟨0,0,0,992063492,992063492⟩ ⟨86805556,0,0,992063492,992063492⟩ (by decide +kernel))
theorem uDUm:Covers 8 4 7 10 0 (10485748/1048575) (5426375113/536870400):=
  wce Vwd uBJa.1 uBJa.2
noncomputable def Fki:Plan:=⟨(5426375113/536870400),(2615/256),2,10,8,4,7,10,0,101774327,10711030,941698119,10000000000,35238571428736,(708772577477/94794436495540224),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBJb:Valid Fki/\Priced Fki:=
  ub9 Fki (by decide +kernel) (ub8 Fki ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDUn:Covers 8 4 7 10 0 (5426375113/536870400) (2615/256):=
  wce Fki uBJb.1 uBJb.2
theorem uDUl:Covers 8 4 7 10 0 (10485748/1048575) (2615/256):=(join uDUm uDUn)
noncomputable def VwR:Plan:=⟨(2615/256),(2639/256),2,10,8,4,7,10,0,101577719,10809334,938069221,10000000000,35238571428736,(33117717115/0xfb9c1a0680000),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBJc:Valid VwR/\Priced VwR:=
  ub9 VwR (by decide +kernel) (ub8 VwR ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDUp:Covers 8 4 7 10 0 (2615/256) (2639/256):=
  wce VwR uBJc.1 uBJc.2
noncomputable def VwT:Plan:=⟨(2639/256),(2663/256),2,10,8,4,7,10,0,101381111,10907638,938069221,10000000000,35238571428736,(33088483963/0xfb9c1a0680000),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBJd:Valid VwT/\Priced VwT:=
  ub9 VwT (by decide +kernel) (ub8 VwT ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDUq:Covers 8 4 7 10 0 (2639/256) (2663/256):=
  wce VwT uBJd.1 uBJd.2
theorem uDUo:Covers 8 4 7 10 0 (2615/256) (2663/256):=(join uDUp uDUq)
noncomputable def Vov:Plan:=⟨(2663/256),(2687/256),2,10,8,4,7,10,0,101184503,11005942,938069221,10000000000,35238571428736,(33059250811/0xfb9c1a0680000),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBJe:Valid Vov/\Priced Vov:=
  ub9 Vov (by decide +kernel) (ub8 Vov ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDUs:Covers 8 4 7 10 0 (2663/256) (2687/256):=
  wce Vov uBJe.1 uBJe.2
noncomputable def FtW:Plan:=⟨(2687/256),(2711/256),2,10,8,4,7,10,0,100987895,11104246,934468185,10000000000,35238571428736,(33030017659/0xfaa4d69080000),⟨2977430556,425347222,425347222,0,25531046,6200397,25531046,620040⟩⟩
private theorem uBJf:Valid FtW/\Priced FtW:=
  ub9 FtW (by decide +kernel) (ub8 FtW ⟨0,0,6200397,25531046,25531043⟩ ⟨425347222,0,6200397,25531046,25531043⟩ (by decide +kernel))
theorem uDUt:Covers 8 4 7 10 0 (2687/256) (2711/256):=
  wce FtW uBJf.1 uBJf.2
theorem uDUr:Covers 8 4 7 10 0 (2663/256) (2711/256):=(join uDUs uDUt)
noncomputable def FCJ:Plan:=⟨(2711/256),(5469/512),2,10,8,4,7,10,0,100795383,11200502,934468185,10000000000,35206825438208,(33001393531/0xfaa4d69080000),⟨2808641975,401234568,401234568,0,0,23423721,0,2342372⟩⟩
private theorem uBJg:Valid FCJ/\Priced FCJ:=
  ub9 FCJ (by decide +kernel) (ub8 FCJ ⟨0,0,23423720,0,0⟩ ⟨401234568,0,23423720,0,0⟩ (by decide +kernel))
theorem uDUv:Covers 8 4 7 10 0 (2711/256) (5469/512):=
  wce FCJ uBJg.1 uBJg.2
noncomputable def Vsq:Plan:=⟨(5469/512),(1379/128),2,10,8,4,7,10,0,100602871,11296758,930894690,10000000000,35206825438208,(0xf51bfbe72b/0x1f35eee72000000),⟨2808641975,401234568,401234568,0,0,23423721,0,2342372⟩⟩
private theorem uBJh:Valid Vsq/\Priced Vsq:=
  ub9 Vsq (by decide +kernel) (ub8 Vsq ⟨0,0,23423720,0,0⟩ ⟨401234568,0,23423720,0,0⟩ (by decide +kernel))
theorem uDUw:Covers 8 4 7 10 0 (5469/512) (1379/128):=
  wce Vsq uBJh.1 uBJh.2
theorem uDUu:Covers 8 4 7 10 0 (2711/256) (1379/128):=(join uDUv uDUw)
noncomputable def FIn:Plan:=⟨(1379/128),(11125/1024),2,10,8,4,7,10,0,100412407,11391990,930894690,10000000000,35206825438208,(0xf4e7234f2b/0x1f35eee72000000),⟨2808641975,401234568,401234568,0,0,23423721,0,2342372⟩⟩
private theorem uBJi:Valid FIn/\Priced FIn:=
  ub9 FIn (by decide +kernel) (ub8 FIn ⟨0,0,23423720,0,0⟩ ⟨401234568,0,23423720,0,0⟩ (by decide +kernel))
theorem uDUy:Covers 8 4 7 10 0 (1379/128) (11125/1024):=
  wce FIn uBJi.1 uBJi.2
noncomputable def FMy:Plan:=⟨(11125/1024),(5609/512),2,10,8,4,7,10,0,100221943,11487222,930894690,10000000000,35206825438208,(95542114657/0x2d65b896000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJj:Valid FMy/\Priced FMy:=
  ub9 FMy (by decide +kernel) (ub8 FMy ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDUz:Covers 8 4 7 10 0 (11125/1024) (5609/512):=
  wce FMy uBJj.1 uBJj.2
theorem uDUx:Covers 8 4 7 10 0 (1379/128) (5609/512):=(join uDUy uDUz)
noncomputable def Fm3:Plan:=⟨(5609/512),(11313/1024),2,10,8,4,7,10,0,100027385,11584501,927348421,10000000000,35206825438208,(0xf47c4f5389/0x1f177eced000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJk:Valid Fm3/\Priced Fm3:=
  ub9 Fm3 (by decide +kernel) (ub8 Fm3 ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDU1:Covers 8 4 7 10 0 (5609/512) (11313/1024):=
  wce Fm3 uBJk.1 uBJk.2
noncomputable def VqM:Plan:=⟨(11313/1024),(713/64),2,10,8,4,7,10,0,99832825,11681781,927348421,10000000000,35206825438208,(0xf44653cb89/0x1f177eced000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJl:Valid VqM/\Priced VqM:=
  ub9 VqM (by decide +kernel) (ub8 VqM ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDU2:Covers 8 4 7 10 0 (11313/1024) (713/64):=
  wce VqM uBJl.1 uBJl.2
theorem uDU0:Covers 8 4 7 10 0 (5609/512) (713/64):=(join uDU1 uDU2)
noncomputable def FW7:Plan:=⟨(713/64),(11509/1024),2,10,8,4,7,10,0,99625977,11785205,927348421,10000000000,35206825438208,(116465448833/0x374636c5000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJm:Valid FW7/\Priced FW7:=
  ub9 FW7 (by decide +kernel) (ub8 FW7 ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDU4:Covers 8 4 7 10 0 (713/64) (11509/1024):=
  wce FW7 uBJm.1 uBJm.2
noncomputable def FSv:Plan:=⟨(11509/1024),(5805/512),2,10,8,4,7,10,0,99419129,11888629,923829069,10000000000,35206825438208,(0xf348c5815f/0x1ef949db5000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJn:Valid FSv/\Priced FSv:=
  ub9 FSv (by decide +kernel) (ub8 FSv ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDU5:Covers 8 4 7 10 0 (11509/1024) (5805/512):=
  wce FSv uBJn.1 uBJn.2
theorem uDU3:Covers 8 4 7 10 0 (713/64) (5805/512):=(join uDU4 uDU5)
noncomputable def FEz:Plan:=⟨(5805/512),(2929/256),2,10,8,4,7,10,0,99202041,11997173,923829069,10000000000,35206825438208,(347969417333/0xa53189e7000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJo:Valid FEz/\Priced FEz:=
  ub9 FEz (by decide +kernel) (ub8 FEz ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDU7:Covers 8 4 7 10 0 (5805/512) (2929/256):=
  wce FEz uBJo.1 uBJo.2
noncomputable def FJC:Plan:=⟨(2929/256),(5911/512),2,10,8,4,7,10,0,98984953,12105717,920336329,10000000000,35206825438208,(0xf2d2ca215f/0x1edb4f611000000),⟨0,0,0,0,0,23423721,0,2342372⟩⟩
private theorem uBJp:Valid FJC/\Priced FJC:=
  ub9 FJC (by decide +kernel) (ub8 FJC ⟨0,0,23423720,0,0⟩ ⟨0,0,23423720,0,0⟩ (by decide +kernel))
theorem uDU8:Covers 8 4 7 10 0 (2929/256) (5911/512):=
  wce FJC uBJp.1 uBJp.2
theorem uDU6:Covers 8 4 7 10 0 (5805/512) (5911/512):=(join uDU7 uDU8)
noncomputable def Vfc:Plan:=⟨(5911/512),(1979/100),0,6,8,4,7,10,0,70887359,20751300,880394031,10000000000,0xf7a71e7a400,(271092836059/0x1a3cdf978000000),⟨0,0,0,0,0,1481894841,0,148189484⟩⟩
private theorem uBJq:Valid Vfc/\Priced Vfc:=
  ub9 Vfc (by decide +kernel) (ub8 Vfc ⟨0,0,1481894840,0,0⟩ ⟨0,0,1481894840,0,0⟩ (by decide +kernel))
theorem uDU9:Covers 8 4 7 10 0 (5911/512) (1979/100):=
  wce Vfc uBJq.1 uBJq.2
theorem uBio:Covers 8 4 7 10 0 (10485748/1048575) (1979/100):=(join (join (join uDUl uDUo) (join uDUr uDUu)) (join (join uDUx uDU0) (join uDU3 (join uDU6 uDU9))))
noncomputable def Va7:Plan:=⟨(527/50),(136081/12800),2,10,8,6,9,10,1,100900897,11147745,934468185,10000000000,35241249998080,(264136657151/0x7d526b48400000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBJr:Valid Va7/\Priced Va7:=
  ub9 Va7 (by decide +kernel) (ub8 Va7 ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDVB:Covers 8 6 9 10 1 (527/50) (136081/12800):=
  wce Va7 uBJr.1 uBJr.2
noncomputable def Vls:Plan:=⟨(136081/12800),(2745/256),2,10,8,6,9,10,1,100709367,11243510,934468185,10000000000,35241249998080,(1064148517/0x815d55f80000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBJs:Valid Vls/\Priced Vls:=
  ub9 Vls (by decide +kernel) (ub8 Vls ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDVC:Covers 8 6 9 10 1 (136081/12800) (2745/256):=
  wce Vls uBJs.1 uBJs.2
theorem uDVA:Covers 8 6 9 10 1 (527/50) (2745/256):=(join uDVB uDVC)
noncomputable def FQE:Plan:=⟨(2745/256),(11073/1024),2,10,8,6,9,10,1,100518903,11338742,930894690,10000000000,35241249998080,(116927290003/0x377c5362000000),⟨2993706597,425347222,430772569,0,25531046,30956393,0,542535⟩⟩
private theorem uBJw:Valid FQE/\Priced FQE:=
  ub9 FQE (by decide +kernel) (ub8 FQE ⟨0,0,30956393,0,25531043⟩ ⟨430772569,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDVI:Covers 8 6 9 10 1 (2745/256) (11073/1024):=
  wce FQE uBJw.1 uBJw.2
noncomputable def VyR:Plan:=⟨(11073/1024),(5583/512),2,10,8,6,9,10,1,100328439,11433974,930894690,10000000000,35216944440832,(350486333369/0xa674fa26000000),⟨2870129244,401234568,421730324,0,0,20495756,0,2049576⟩⟩
private theorem uBJx:Valid VyR/\Priced VyR:=
  ub9 VyR (by decide +kernel) (ub8 VyR ⟨0,0,20495756,0,0⟩ ⟨421730324,0,4,0,0⟩ (by decide +kernel))
theorem uDVJ:Covers 8 6 9 10 1 (11073/1024) (5583/512):=
  wce VyR uBJx.1 uBJx.2
theorem uDVH:Covers 8 6 9 10 1 (2745/256) (5583/512):=(join uDVI uDVJ)
noncomputable def VzT:Plan:=⟨(5583/512),(11259/1024),2,10,8,6,9,10,1,100137975,11529206,930894690,10000000000,35216944440576,(350190796729/0xa674fa26000000),⟨61487269,0,20495756,0,0,20495756,0,2049576⟩⟩
private theorem uBJy:Valid VzT/\Priced VzT:=
  ub9 VzT (by decide +kernel) (ub8 VzT ⟨0,0,20495756,0,0⟩ ⟨20495756,0,4,0,0⟩ (by decide +kernel))
theorem uDVL:Covers 8 6 9 10 1 (5583/512) (11259/1024):=
  wce VzT uBJy.1 uBJy.2
noncomputable def Fmy:Plan:=⟨(11259/1024),(1419/128),2,10,8,6,9,10,1,99947513,11624437,927348421,10000000000,35241249996096,(0xf466260b89/0x1f177eced000000),⟨16276042,0,5425347,0,25531046,30956393,0,542535⟩⟩
private theorem uBJz:Valid Fmy/\Priced Fmy:=
  ub9 Fmy (by decide +kernel) (ub8 Fmy ⟨0,0,30956393,0,25531043⟩ ⟨5425347,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDVM:Covers 8 6 9 10 1 (11259/1024) (1419/128):=
  wce Fmy uBJz.1 uBJz.2
theorem uDVK:Covers 8 6 9 10 1 (5583/512) (1419/128):=(join uDVL uDVM)
noncomputable def Vnt:Plan:=⟨(1419/128),(5725/512),2,10,8,6,9,10,1,99746809,11724789,927348421,10000000000,35241249996096,(0xf42e761b89/0x1f177eced000000),⟨16276042,0,5425347,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ0:Valid Vnt/\Priced Vnt:=
  ub9 Vnt (by decide +kernel) (ub8 Vnt ⟨0,0,30956393,0,25531043⟩ ⟨5425347,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDVO:Covers 8 6 9 10 1 (1419/128) (5725/512):=
  wce Vnt uBJ0.1 uBJ0.2
noncomputable def FYg:Plan:=⟨(5725/512),(2887/256),2,10,8,6,9,10,1,99546105,11825141,923829069,10000000000,35241249996096,(348492279925/0xa53189e7000000),⟨16276042,0,5425347,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ1:Valid FYg/\Priced FYg:=
  ub9 FYg (by decide +kernel) (ub8 FYg ⟨0,0,30956393,0,25531043⟩ ⟨5425347,0,25531049,0,25531046⟩ (by decide +kernel))
theorem uDVP:Covers 8 6 9 10 1 (5725/512) (2887/256):=
  wce FYg uBJ1.1 uBJ1.2
theorem uDVN:Covers 8 6 9 10 1 (1419/128) (2887/256):=(join uDVO uDVP)
noncomputable def VlL:Plan:=⟨(2887/256),(11651/1024),2,10,8,6,9,10,1,99335161,11930613,923829069,10000000000,35241249995520,(0xf331f4495f/0x1ef949db5000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ2:Valid VlL/\Priced VlL:=
  ub9 VlL (by decide +kernel) (ub8 VlL ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVR:Covers 8 6 9 10 1 (2887/256) (11651/1024):=
  wce VlL uBJ2.1 uBJ2.2
noncomputable def FN6:Plan:=⟨(11651/1024),(5877/512),2,10,8,6,9,10,1,99124217,12036085,923829069,10000000000,35241249995520,(0xf2f8a2015f/0x1ef949db5000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ3:Valid FN6/\Priced FN6:=
  ub9 FN6 (by decide +kernel) (ub8 FN6 ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVS:Covers 8 6 9 10 1 (11651/1024) (5877/512):=
  wce FN6 uBJ3.1 uBJ3.2
theorem uDVQ:Covers 8 6 9 10 1 (2887/256) (5877/512):=(join uDVR uDVS)
noncomputable def FA4:Plan:=⟨(5877/512),(11861/1024),2,10,8,6,9,10,1,98905081,12145653,920336329,10000000000,35241249995520,(0xf2bd15d95f/0x1edb4f611000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ4:Valid FA4/\Priced FA4:=
  ub9 FA4 (by decide +kernel) (ub8 FA4 ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVU:Covers 8 6 9 10 1 (5877/512) (11861/1024):=
  wce FA4 uBJ4.1 uBJ4.2
noncomputable def FpA:Plan:=⟨(11861/1024),(187/16),2,10,8,6,9,10,1,98685945,12255221,920336329,10000000000,35241249995520,(347185123445/0xa491a75b000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ5:Valid FpA/\Priced FpA:=
  ub9 FpA (by decide +kernel) (ub8 FpA ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVV:Covers 8 6 9 10 1 (11861/1024) (187/16):=
  wce FpA uBJ5.1 uBJ5.2
theorem uDVT:Covers 8 6 9 10 1 (5877/512) (187/16):=(join uDVU uDVV)
noncomputable def Ve1:Plan:=⟨(187/16),(12079/1024),2,10,8,6,9,10,1,98458617,12368885,916869899,10000000000,35241249995520,(2076467389861/0x3d7b1d6c6000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ6:Valid Ve1/\Priced Ve1:=
  ub9 Ve1 (by decide +kernel) (ub8 Ve1 ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVX:Covers 8 6 9 10 1 (187/16) (12079/1024):=
  wce Ve1 uBJ6.1 uBJ6.2
noncomputable def Fgi:Plan:=⟨(12079/1024),(6095/512),2,10,8,6,9,10,1,98231289,12482549,916869899,10000000000,35241249995520,(2074440448165/0x3d7b1d6c6000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ7:Valid Fgi/\Priced Fgi:=
  ub9 Fgi (by decide +kernel) (ub8 Fgi ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVY:Covers 8 6 9 10 1 (12079/1024) (6095/512):=
  wce Fgi uBJ7.1 uBJ7.2
theorem uDVW:Covers 8 6 9 10 1 (187/16) (6095/512):=(join uDVX uDVY)
noncomputable def Vtd:Plan:=⟨(6095/512),(769/64),2,10,8,6,9,10,1,97997819,12599284,913429484,10000000000,35241249995520,(753584997125/0x1645d6b20000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ8:Valid Vtd/\Priced Vtd:=
  ub9 Vtd (by decide +kernel) (ub8 Vtd ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVa:Covers 8 6 9 10 1 (6095/512) (769/64):=
  wce Vtd uBJ8.1 uBJ8.2
noncomputable def VrM:Plan:=⟨(769/64),(6209/512),2,10,8,6,9,10,1,97764347,12716020,913429484,10000000000,35241249995520,(8281108072759/0xf50039a60000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBJ9:Valid VrM/\Priced VrM:=
  ub9 VrM (by decide +kernel) (ub8 VrM ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVb:Covers 8 6 9 10 1 (769/64) (6209/512):=
  wce VrM uBJ9.1 uBJ9.2
theorem uDVZ:Covers 8 6 9 10 1 (6095/512) (6209/512):=(join uDVa uDVb)
noncomputable def FBd:Plan:=⟨(6209/512),(12533/1024),2,10,8,6,9,10,1,97528827,12833780,913429484,10000000000,35241249995520,(8272708134199/0xf50039a60000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBKA:Valid FBd/\Priced FBd:=
  ub9 FBd (by decide +kernel) (ub8 FBd ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVd:Covers 8 6 9 10 1 (6209/512) (12533/1024):=
  wce FBd uBKA.1 uBKA.2
noncomputable def FqE:Plan:=⟨(12533/1024),(1581/128),2,10,8,6,9,10,1,97293307,12951540,910014791,10000000000,35241249995520,(229069717937/0x6c7b728e000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBKB:Valid FqE/\Priced FqE:=
  ub9 FqE (by decide +kernel) (ub8 FqE ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVe:Covers 8 6 9 10 1 (12533/1024) (1581/128):=
  wce FqE uBKB.1 uBKB.2
theorem uDVc:Covers 8 6 9 10 1 (6209/512) (1581/128):=(join uDVd uDVe)
noncomputable def FFJ:Plan:=⟨(1581/128),(12763/1024),2,10,8,6,9,10,1,97057787,13069300,910014791,10000000000,35241249995520,(98074844053/0x2e7e0c86000000),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBKC:Valid FFJ/\Priced FFJ:=
  ub9 FFJ (by decide +kernel) (ub8 FFJ ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVg:Covers 8 6 9 10 1 (1581/128) (12763/1024):=
  wce FFJ uBKC.1 uBKC.2
noncomputable def FCw:Plan:=⟨(12763/1024),(6439/512),2,10,8,6,9,10,1,96822267,13187060,906625534,10000000000,35241249995520,(685838662931/91263914490200064),⟨0,0,0,0,25531046,30956393,0,542535⟩⟩
private theorem uBKD:Valid FCw/\Priced FCw:=
  ub9 FCw (by decide +kernel) (ub8 FCw ⟨0,0,30956393,0,25531043⟩ ⟨0,0,30956393,0,25531043⟩ (by decide +kernel))
theorem uDVh:Covers 8 6 9 10 1 (12763/1024) (6439/512):=
  wce FCw uBKD.1 uBKD.2
theorem uDVf:Covers 8 6 9 10 1 (1581/128) (6439/512):=(join uDVg uDVh)
noncomputable def Vfw:Plan:=⟨(6439/512),(13001/1024),1,8,8,6,9,10,1,77821581,13313012,1042522413,10000000000,22929999998848,(2048636499817/0x8bd02aa54000000),⟨0,0,0,0,0,651041667,0,65104167⟩⟩
private theorem uBJt:Valid Vfw/\Priced Vfw:=
  ub9 Vfw (by decide +kernel) (ub8 Vfw ⟨0,0,651041667,0,0⟩ ⟨0,0,651041667,0,0⟩ (by decide +kernel))
theorem uDVE:Covers 8 6 9 10 1 (6439/512) (13001/1024):=
  wce Vfw uBJt.1 uBJt.2
noncomputable def FgT:Plan:=⟨(13001/1024),(3281/256),1,8,8,6,9,10,1,77695629,13438964,1042522413,10000000000,22929999998848,(2047224451945/0x8bd02aa54000000),⟨0,0,0,0,0,651041667,0,65104167⟩⟩
private theorem uBJu:Valid FgT/\Priced FgT:=
  ub9 FgT (by decide +kernel) (ub8 FgT ⟨0,0,651041667,0,0⟩ ⟨0,0,651041667,0,0⟩ (by decide +kernel))
theorem uDVF:Covers 8 6 9 10 1 (13001/1024) (3281/256):=
  wce FgT uBJu.1 uBJu.2
theorem uDVD:Covers 8 6 9 10 1 (6439/512) (3281/256):=(join uDVE uDVF)
noncomputable def Vfv:Plan:=⟨(3281/256),(74448821/4194300),0,6,8,6,9,10,1,70887359,18612206,934468185,10000000000,17658750000384,(271092836059/0x1bd96d2c8000000),⟨0,0,0,0,0,1296657986,0,129665799⟩⟩
private theorem uBJv:Valid Vfv/\Priced Vfv:=
  ub9 Vfv (by decide +kernel) (ub8 Vfv ⟨0,0,1296657986,0,0⟩ ⟨0,0,1296657986,0,0⟩ (by decide +kernel))
theorem uDVG:Covers 8 6 9 10 1 (3281/256) (74448821/4194300):=
  wce Vfv uBJv.1 uBJv.2
theorem uBip:Covers 8 6 9 10 1 (527/50) (74448821/4194300):=(join (join (join uDVA (join uDVH uDVK)) (join uDVN (join uDVQ uDVT))) (join (join uDVW (join uDVZ uDVc)) (join uDVf (join uDVD uDVG))))
end ProximityPrize.SubmissionBinaryLower.uje
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def FBq:Plan:=⟨(14680048/1048575),(15134081951/1073740800),2,12,12,10,13,14,0,105452193,14779377,821008208,10000000000,42780000000000,(1285661351821/0x1b86c51d0000000),⟨0,0,0,0,0,4755890741,0,0⟩⟩
private theorem uBLv:Valid FBq/\Priced FBq:=
  ub9 FBq (by decide +kernel) (ub8 FBq ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYD:Covers 12 10 13 14 0 (14680048/1048575) (15134081951/1073740800):=
  wce FBq uBLv.1 uBLv.2
noncomputable def FXJ:Plan:=⟨(15134081951/1073740800),(7265/512),2,12,12,10,13,14,0,105253535,14878706,818248514,10000000000,42780000000000,(2569269076567/0x36de2aaa4000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLw:Valid FXJ/\Priced FXJ:=
  ub9 FXJ (by decide +kernel) (ub8 FXJ ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYE:Covers 12 10 13 14 0 (15134081951/1073740800) (7265/512):=
  wce FXJ uBLw.1 uBLw.2
theorem uDYC:Covers 12 10 13 14 0 (14680048/1048575) (7265/512):=(join uDYD uDYE)
noncomputable def Fln:Plan:=⟨(7265/512),(457/32),2,12,12,10,13,14,0,105061023,14974962,818248514,10000000000,42780000000000,(2567278983767/0x36de2aaa4000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBME:Valid Fln/\Priced Fln:=
  ub9 Fln (by decide +kernel) (ub8 Fln ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYf:Covers 12 10 13 14 0 (7265/512) (457/32):=
  wce Fln uBME.1 uBME.2
noncomputable def FsP:Plan:=⟨(457/32),(7359/512),2,12,12,10,13,14,0,104868511,15071218,815507311,10000000000,42780000000000,(855096296989/82091653837357056),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMF:Valid FsP/\Priced FsP:=
  ub9 FsP (by decide +kernel) (ub8 FsP ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYg:Covers 12 10 13 14 0 (457/32) (7359/512):=
  wce FsP uBMF.1 uBMF.2
theorem uDYe:Covers 12 10 13 14 0 (7265/512) (7359/512):=(join uDYf uDYg)
noncomputable def VgN:Plan:=⟨(7359/512),(14809/1024),2,12,12,10,13,14,0,104682143,15164402,815507311,10000000000,42780000000000,(1136969310499/0x184dd3b78000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMG:Valid VgN/\Priced VgN:=
  ub9 VgN (by decide +kernel) (ub8 VgN ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYi:Covers 12 10 13 14 0 (7359/512) (14809/1024):=
  wce VgN uBMG.1 uBMG.2
noncomputable def Fhy:Plan:=⟨(14809/1024),(3725/256),2,12,12,10,13,14,0,104495775,15257586,815507311,10000000000,42780000000000,(1136130840867/0x184dd3b78000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMH:Valid Fhy/\Priced Fhy:=
  ub9 Fhy (by decide +kernel) (ub8 Fhy ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYj:Covers 12 10 13 14 0 (14809/1024) (3725/256):=
  wce Fhy uBMH.1 uBMH.2
theorem uDYh:Covers 12 10 13 14 0 (7359/512) (3725/256):=(join uDYi uDYj)
noncomputable def FDT:Plan:=⟨(3725/256),(3747/256),2,12,12,10,13,14,0,104315551,15347698,812784412,10000000000,42780000000000,(103210910281/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMI:Valid FDT/\Priced FDT:=
  ub9 FDT (by decide +kernel) (ub8 FDT ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYl:Covers 12 10 13 14 0 (3725/256) (3747/256):=
  wce FDT uBMI.1 uBMI.2
noncomputable def Vbx:Plan:=⟨(3747/256),(3769/256),2,12,12,10,13,14,0,104135327,15437810,812784412,10000000000,42780000000000,(103137198665/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMJ:Valid Vbx/\Priced Vbx:=
  ub9 Vbx (by decide +kernel) (ub8 Vbx ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYm:Covers 12 10 13 14 0 (3747/256) (3769/256):=
  wce Vbx uBMJ.1 uBMJ.2
theorem uDYk:Covers 12 10 13 14 0 (3725/256) (3769/256):=(join uDYl uDYm)
noncomputable def Frc:Plan:=⟨(3769/256),(15159/1024),2,12,12,10,13,14,0,103965343,15522802,812784412,10000000000,42780000000000,(103067675209/9917279739314176),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMK:Valid Frc/\Priced Frc:=
  ub9 Frc (by decide +kernel) (ub8 Frc ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYo:Covers 12 10 13 14 0 (3769/256) (15159/1024):=
  wce Frc uBMK.1 uBMK.2
noncomputable def FWT:Plan:=⟨(15159/1024),(7621/512),2,12,12,10,13,14,0,103795359,15607794,810079636,10000000000,42780000000000,(5088190336669/0x6ca3e08d0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBML:Valid FWT/\Priced FWT:=
  ub9 FWT (by decide +kernel) (ub8 FWT ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYp:Covers 12 10 13 14 0 (15159/1024) (7621/512):=
  wce FWT uBML.1 uBML.2
theorem uDYn:Covers 12 10 13 14 0 (3769/256) (7621/512):=(join uDYo uDYp)
noncomputable def VfL:Plan:=⟨(7621/512),(15321/1024),2,12,12,10,13,14,0,103633567,15688690,810079636,10000000000,42780000000000,(5084979574429/0x6ca3e08d0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMM:Valid VfL/\Priced VfL:=
  ub9 VfL (by decide +kernel) (ub8 VfL ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYr:Covers 12 10 13 14 0 (7621/512) (15321/1024):=
  wce VfL uBMM.1 uBMM.2
noncomputable def Fx9:Plan:=⟨(15321/1024),(1925/128),2,12,12,10,13,14,0,103471777,15769585,810079636,10000000000,42780000000000,(5081768851879/0x6ca3e08d0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMN:Valid Fx9/\Priced Fx9:=
  ub9 Fx9 (by decide +kernel) (ub8 Fx9 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYs:Covers 12 10 13 14 0 (15321/1024) (1925/128):=
  wce Fx9 uBMN.1 uBMN.2
theorem uDYq:Covers 12 10 13 14 0 (7621/512) (1925/128):=(join uDYr uDYs)
noncomputable def FNs:Plan:=⟨(1925/128),(15475/1024),2,12,12,10,13,14,0,103318177,15846385,810079636,10000000000,42780000000000,(5078720659879/0x6ca3e08d0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMO:Valid FNs/\Priced FNs:=
  ub9 FNs (by decide +kernel) (ub8 FNs ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYu:Covers 12 10 13 14 0 (1925/128) (15475/1024):=
  wce FNs uBMO.1 uBMO.2
noncomputable def FpG:Plan:=⟨(15475/1024),(7775/512),2,12,12,10,13,14,0,103164577,15923185,807392802,10000000000,42780000000000,(5075672467879/0x6c47a1cc8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMP:Valid FpG/\Priced FpG:=
  ub9 FpG (by decide +kernel) (ub8 FpG ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYv:Covers 12 10 13 14 0 (15475/1024) (7775/512):=
  wce FpG uBMP.1 uBMP.2
theorem uDYt:Covers 12 10 13 14 0 (1925/128) (7775/512):=(join uDYu uDYv)
noncomputable def FyE:Plan:=⟨(7775/512),(15619/1024),2,12,12,10,13,14,0,103023265,15993841,807392802,10000000000,42780000000000,(5072868131239/0x6c47a1cc8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMQ:Valid FyE/\Priced FyE:=
  ub9 FyE (by decide +kernel) (ub8 FyE ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYx:Covers 12 10 13 14 0 (7775/512) (15619/1024):=
  wce FyE uBMQ.1 uBMQ.2
noncomputable def Voe:Plan:=⟨(15619/1024),(1961/128),2,12,12,10,13,14,0,102881953,16064497,807392802,10000000000,42780000000000,(5070063794599/0x6c47a1cc8000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMR:Valid Voe/\Priced Voe:=
  ub9 Voe (by decide +kernel) (ub8 Voe ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYy:Covers 12 10 13 14 0 (15619/1024) (1961/128):=
  wce Voe uBMR.1 uBMR.2
theorem uDYw:Covers 12 10 13 14 0 (7775/512) (1961/128):=(join uDYx uDYy)
noncomputable def Vgk:Plan:=⟨(1961/128),(1969/128),2,12,12,10,13,14,0,102750881,16130033,804723732,10000000000,42780000000000,(0x9330fa9c211/0xd7d7fe5a0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMS:Valid Vgk/\Priced Vgk:=
  ub9 Vgk (by decide +kernel) (ub8 Vgk ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY0:Covers 12 10 13 14 0 (1961/128) (1969/128):=
  wce Vgk uBMS.1 uBMS.2
noncomputable def FwF:Plan:=⟨(1969/128),(1977/128),2,12,12,10,13,14,0,102619809,16195569,804723732,10000000000,42780000000000,(0x931e028c211/0xd7d7fe5a0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMT:Valid FwF/\Priced FwF:=
  ub9 FwF (by decide +kernel) (ub8 FwF ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY1:Covers 12 10 13 14 0 (1969/128) (1977/128):=
  wce FwF uBMT.1 uBMT.2
theorem uDYz:Covers 12 10 13 14 0 (1961/128) (1977/128):=(join uDY0 uDY1)
noncomputable def Fvi:Plan:=⟨(1977/128),(3969/256),2,12,12,10,13,14,0,102496929,16257009,804723732,10000000000,42780000000000,(0x930c39fd211/0xd7d7fe5a0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMU:Valid Fvi/\Priced Fvi:=
  ub9 Fvi (by decide +kernel) (ub8 Fvi ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY3:Covers 12 10 13 14 0 (1977/128) (3969/256):=
  wce Fvi uBMU.1 uBMU.2
noncomputable def FxD:Plan:=⟨(3969/256),(249/16),2,12,12,10,13,14,0,102374049,16318449,804723732,10000000000,42780000000000,(0x92fa716e211/0xd7d7fe5a0000000),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMV:Valid FxD/\Priced FxD:=
  ub9 FxD (by decide +kernel) (ub8 FxD ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY4:Covers 12 10 13 14 0 (3969/256) (249/16):=
  wce FxD uBMV.1 uBMV.2
theorem uDY2:Covers 12 10 13 14 0 (1977/128) (249/16):=(join uDY3 uDY4)
noncomputable def FnS:Plan:=⟨(249/16),(1999/128),1,10,12,10,13,14,0,80666080,16375793,930894690,10000000000,27962916672768,(58643659583/0x31efe4a5000000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBLx:Valid FnS/\Priced FnS:=
  ub9 FnS (by decide +kernel) (ub8 FnS ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYG:Covers 12 10 13 14 0 (249/16) (1999/128):=
  wce FnS uBLx.1 uBLx.2
noncomputable def FCk:Plan:=⟨(1999/128),(1003/64),1,10,12,10,13,14,0,80608736,16433137,927348421,10000000000,27962916672768,(293133450299/0xf8bbf676800000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBLy:Valid FCk/\Priced FCk:=
  ub9 FCk (by decide +kernel) (ub8 FCk ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYH:Covers 12 10 13 14 0 (1999/128) (1003/64):=
  wce FCk uBLy.1 uBLy.2
theorem uDYF:Covers 12 10 13 14 0 (249/16) (1003/64):=(join uDYG uDYH)
noncomputable def FtS:Plan:=⟨(1003/64),(8057/512),1,10,12,10,13,14,0,80541152,16500721,927348421,10000000000,27962916672768,(293033451323/0xf8bbf676800000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBLz:Valid FtS/\Priced FtS:=
  ub9 FtS (by decide +kernel) (ub8 FtS ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYJ:Covers 12 10 13 14 0 (1003/64) (8057/512):=
  wce FtS uBLz.1 uBLz.2
noncomputable def FXx:Plan:=⟨(8057/512),(4045/256),1,10,12,10,13,14,0,80473568,16568305,927348421,10000000000,27962916672768,(292933452347/0xf8bbf676800000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL0:Valid FXx/\Priced FXx:=
  ub9 FXx (by decide +kernel) (ub8 FXx ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYK:Covers 12 10 13 14 0 (8057/512) (4045/256):=
  wce FXx uBL0.1 uBL0.2
theorem uDYI:Covers 12 10 13 14 0 (1003/64) (4045/256):=(join uDYJ uDYK)
noncomputable def Vt6:Plan:=⟨(4045/256),(127/8),1,10,12,10,13,14,0,80395744,16646129,923829069,10000000000,27962916672768,(292818302011/0xf7ca4eda800000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL1:Valid Vt6/\Priced Vt6:=
  ub9 Vt6 (by decide +kernel) (ub8 Vt6 ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYM:Covers 12 10 13 14 0 (4045/256) (127/8):=
  wce Vt6 uBL1.1 uBL1.2
noncomputable def FSV:Plan:=⟨(127/8),(4083/256),1,10,12,10,13,14,0,80317920,16723953,923829069,10000000000,27962916672768,(97567717225/0x5298c4f3800000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL2:Valid FSV/\Priced FSV:=
  ub9 FSV (by decide +kernel) (ub8 FSV ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYN:Covers 12 10 13 14 0 (127/8) (4083/256):=
  wce FSV uBL2.1 uBL2.2
theorem uDYL:Covers 12 10 13 14 0 (4045/256) (4083/256):=(join uDYM uDYN)
noncomputable def FjK:Plan:=⟨(4083/256),(16419/1024),1,10,12,10,13,14,0,80228833,16813040,920336329,10000000000,27962916672768,(146285668115/0x7b6d3d84400000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL3:Valid FjK/\Priced FjK:=
  ub9 FjK (by decide +kernel) (ub8 FjK ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYP:Covers 12 10 13 14 0 (4083/256) (16419/1024):=
  wce FjK uBL3.1 uBL3.2
noncomputable def Fis:Plan:=⟨(16419/1024),(8253/512),1,10,12,10,13,14,0,80139745,16902128,920336329,10000000000,27962916672768,(146219759699/0x7b6d3d84400000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL4:Valid Fis/\Priced Fis:=
  ub9 Fis (by decide +kernel) (ub8 Fis ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYQ:Covers 12 10 13 14 0 (16419/1024) (8253/512):=
  wce Fis uBL4.1 uBL4.2
theorem uDYO:Covers 12 10 13 14 0 (4083/256) (8253/512):=(join uDYP uDYQ)
noncomputable def Vks:Plan:=⟨(8253/512),(16603/1024),1,10,12,10,13,14,0,80040417,17001456,916869899,10000000000,27962916672768,(16238475067/0xda994c2c00000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL5:Valid Vks/\Priced Vks:=
  ub9 Vks (by decide +kernel) (ub8 Vks ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYS:Covers 12 10 13 14 0 (8253/512) (16603/1024):=
  wce Vks uBL5.1 uBL5.2
noncomputable def VgF:Plan:=⟨(16603/1024),(4175/256),1,10,12,10,13,14,0,79941089,17100784,916869899,10000000000,27962916672768,(146072791507/0x7af63ad8c00000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL6:Valid VgF/\Priced VgF:=
  ub9 VgF (by decide +kernel) (ub8 VgF ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYT:Covers 12 10 13 14 0 (16603/1024) (4175/256):=
  wce VgF uBL6.1 uBL6.2
theorem uDYR:Covers 12 10 13 14 0 (8253/512) (4175/256):=(join uDYS uDYT)
noncomputable def FTI:Plan:=⟨(4175/256),(8403/512),1,10,12,10,13,14,0,79832545,17209328,913429484,10000000000,27962916672768,(145992489299/0x7a801cd3000000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL7:Valid FTI/\Priced FTI:=
  ub9 FTI (by decide +kernel) (ub8 FTI ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYV:Covers 12 10 13 14 0 (4175/256) (8403/512):=
  wce FTI uBL7.1 uBL7.2
noncomputable def FL4:Plan:=⟨(8403/512),(1057/64),1,10,12,10,13,14,0,79724001,17317872,910014791,10000000000,27962916672768,(48637395697/0x28ae4af5400000),⟨2625868056,238715278,238715278,0,0,382306134,0,27307581⟩⟩
private theorem uBL8:Valid FL4/\Priced FL4:=
  ub9 FL4 (by decide +kernel) (ub8 FL4 ⟨0,0,382306134,0,0⟩ ⟨238715278,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYW:Covers 12 10 13 14 0 (8403/512) (1057/64):=
  wce FL4 uBL8.1 uBL8.2
theorem uDYU:Covers 12 10 13 14 0 (4175/256) (1057/64):=(join uDYV uDYW)
noncomputable def Ft1:Plan:=⟨(1057/64),(17031/1024),1,10,12,10,13,14,0,79602145,17439728,910014791,10000000000,27962916672768,(4654553185495/0xf415c1bf8000000),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private theorem uBL9:Valid Ft1/\Priced Ft1:=
  ub9 Ft1 (by decide +kernel) (ub8 Ft1 ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYY:Covers 12 10 13 14 0 (1057/64) (17031/1024):=
  wce Ft1 uBL9.1 uBL9.2
noncomputable def FDD:Plan:=⟨(17031/1024),(8575/512),1,10,12,10,13,14,0,79480289,17561584,906625534,10000000000,27962916672768,(4651747451095/0xf32d08f70000000),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private theorem uBMA:Valid FDD/\Priced FDD:=
  ub9 FDD (by decide +kernel) (ub8 FDD ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYZ:Covers 12 10 13 14 0 (17031/1024) (8575/512):=
  wce FDD uBMA.1 uBMA.2
theorem uDYX:Covers 12 10 13 14 0 (1057/64) (8575/512):=(join uDYY uDYZ)
noncomputable def Vvn:Plan:=⟨(8575/512),(17293/1024),1,10,12,10,13,14,0,79333857,17708016,903261429,10000000000,27962916672768,(4648375854295/0xf2460a4e8000000),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private theorem uBMB:Valid Vvn/\Priced Vvn:=
  ub9 Vvn (by decide +kernel) (ub8 Vvn ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYb:Covers 12 10 13 14 0 (8575/512) (17293/1024):=
  wce Vvn uBMB.1 uBMB.2
noncomputable def FPM:Plan:=⟨(17293/1024),(4359/256),1,10,12,10,13,14,0,79187426,17854447,899922197,10000000000,27962916672768,(4645004281945/0xf160c0de8000000),⟨0,0,0,0,0,382306134,0,27307581⟩⟩
private theorem uBMC:Valid FPM/\Priced FPM:=
  ub9 FPM (by decide +kernel) (ub8 FPM ⟨0,0,382306134,0,0⟩ ⟨0,0,382306134,0,0⟩ (by decide +kernel))
theorem uDYc:Covers 12 10 13 14 0 (17293/1024) (4359/256):=
  wce FPM uBMC.1 uBMC.2
theorem uDYa:Covers 12 10 13 14 0 (8575/512) (4359/256):=(join uDYb uDYc)
noncomputable def FtQ:Plan:=⟨(4359/256),(82837421/4194300),0,6,12,10,13,14,0,70887359,20709356,880394031,10000000000,20317499998720,(271092836059/0x1a3cdf978000000),⟨0,0,0,0,0,1078559028,0,77039931⟩⟩
private theorem uBMD:Valid FtQ/\Priced FtQ:=
  ub9 FtQ (by decide +kernel) (ub8 FtQ ⟨0,0,1078559028,0,0⟩ ⟨0,0,1078559028,0,0⟩ (by decide +kernel))
theorem uDYd:Covers 12 10 13 14 0 (4359/256) (82837421/4194300):=
  wce FtQ uBMD.1 uBMD.2
theorem uBiw:Covers 12 10 13 14 0 (14680048/1048575) (82837421/4194300):=(join (join (join (join uDYC uDYe) (join uDYh uDYk)) (join (join uDYn uDYq) (join uDYt (join uDYw uDYz)))) (join (join (join uDY2 uDYF) (join uDYI (join uDYL uDYO))) (join (join uDYR uDYU) (join uDYX (join uDYa uDYd)))))
end ProximityPrize.SubmissionBinaryLower.uje
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def FSm:Plan:=⟨(13631473/1048575),(3520066019/268435200),2,10,10,10,12,13,1,95695871,13750258,899922197,10000000000,35260000007744,(2724592668931/0x5075959f8000000),⟨78125000,8680556,8680556,0,37522401,4278124599,0,0⟩⟩
private theorem uBM8:Valid FSm/\Priced FSm:=
  ub9 FSm (by decide +kernel) (ub8 FSm ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDZs:Covers 10 10 12 13 1 (13631473/1048575) (3520066019/268435200):=
  wce FSm uBM8.1 uBM8.2
noncomputable def Vlw:Plan:=⟨(3520066019/268435200),(1693/128),2,10,10,10,12,13,1,95458301,13869043,899922197,10000000000,35260000007744,(2721890310181/0x5075959f8000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBM9:Valid Vlw/\Priced Vlw:=
  ub9 Vlw (by decide +kernel) (ub8 Vlw ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDZt:Covers 10 10 12 13 1 (3520066019/268435200) (1693/128):=
  wce Vlw uBM9.1 uBM9.2
theorem uDZr:Covers 10 10 12 13 1 (13631473/1048575) (1693/128):=(join uDZs uDZt)
noncomputable def Fjt:Plan:=⟨(1693/128),(1707/128),2,10,10,10,12,13,1,95228925,13983731,896607563,10000000000,35260000007744,(4070404245653/0x783e93e8c000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBNA:Valid Fjt/\Priced Fjt:=
  ub9 Fjt (by decide +kernel) (ub8 Fjt ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDZv:Covers 10 10 12 13 1 (1693/128) (1707/128):=
  wce Fjt uBNA.1 uBNA.2
noncomputable def VCP:Plan:=⟨(1707/128),(1721/128),2,10,10,10,12,13,1,94999549,14098419,896607563,10000000000,35260000007744,(4066574813333/0x783e93e8c000000),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBNB:Valid VCP/\Priced VCP:=
  ub9 VCP (by decide +kernel) (ub8 VCP ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDZw:Covers 10 10 12 13 1 (1707/128) (1721/128):=
  wce VCP uBNB.1 uBNB.2
theorem uDZu:Covers 10 10 12 13 1 (1693/128) (1721/128):=(join uDZv uDZw)
noncomputable def qW1:Plan:=⟨(1721/128),(867/64),2,10,10,10,12,13,1,94786557,14204915,893317258,10000000000,35240526489152,(4063018911893/0x77cd9d368000000),⟨0,0,0,0,25997453,25997453,5939327,456871⟩⟩
private theorem zTA:Valid qW1/\Priced qW1:=
  ub9 qW1 (by decide +kernel) (ub8 qW1 ⟨0,0,25997449,5939327,25997453⟩ ⟨0,0,25997449,5939327,25997453⟩ (by decide +kernel))
theorem qwP:Covers 10 10 12 13 1 (1721/128) (867/64):=
  wce qW1 zTA.1 zTA.2
noncomputable def xok:Plan:=⟨(867/64),(1747/128),2,10,10,10,12,13,1,94573565,14311411,893317258,10000000000,35240526489152,(4059463010453/0x77cd9d368000000),⟨0,0,0,0,25997453,25997453,5939327,456871⟩⟩
private theorem zSD:Valid xok/\Priced xok:=
  ub9 xok (by decide +kernel) (ub8 xok ⟨0,0,25997449,5939327,25997453⟩ ⟨0,0,25997449,5939327,25997453⟩ (by decide +kernel))
theorem quI:Covers 10 10 12 13 1 (867/64) (1747/128):=
  wce xok zSD.1 zSD.2
theorem uDZx:Covers 10 10 12 13 1 (1721/128) (1747/128):=join qwP quI
noncomputable def Fjv:Plan:=⟨(1747/128),(1771/128),2,11,10,10,12,13,1,100087629,14508019,855637762,10000000000,38940000000576,(1145403240437/0x1cafff712000000),⟨859375000,95486111,95486111,0,0,0,0,0⟩⟩
private theorem uBND:Valid Fjv/\Priced Fjv:=
  ub9 Fjv (by decide +kernel) (ub8 Fjv ⟨0,0,0,0,0⟩ ⟨95486111,0,0,0,0⟩ (by decide +kernel))
theorem uDZy:Covers 10 10 12 13 1 (1747/128) (1771/128):=
  wce Fjv uBND.1 uBND.2
noncomputable def FKQ:Plan:=⟨(1771/128),(3573/256),1,10,10,10,12,13,1,82406878,14634995,967908426,10000000000,26723043496960,(594844136195/0x20739fe9a000000),⟨0,0,0,0,0,0,505359300,38873792⟩⟩
private theorem uBNE:Valid FKQ/\Priced FKQ:=
  ub9 FKQ (by decide +kernel) (ub8 FKQ ⟨0,0,0,505359296,0⟩ ⟨0,0,0,505359296,0⟩ (by decide +kernel))
theorem uDZ0:Covers 10 10 12 13 1 (1771/128) (3573/256):=
  wce FKQ uBNE.1 uBNE.2
noncomputable def FXU:Plan:=⟨(3573/256),(901/64),1,10,10,10,12,13,1,82279903,14761970,964075123,10000000000,26723043496960,(37152998375/9098154325573632),⟨0,0,0,0,0,0,505359300,38873792⟩⟩
private theorem uBNF:Valid FXU/\Priced FXU:=
  ub9 FXU (by decide +kernel) (ub8 FXU ⟨0,0,0,505359296,0⟩ ⟨0,0,0,505359296,0⟩ (by decide +kernel))
theorem uDZ1:Covers 10 10 12 13 1 (3573/256) (901/64):=
  wce FXU uBNF.1 uBNF.2
theorem uDZz:Covers 10 10 12 13 1 (1771/128) (901/64):=(join uDZ0 uDZ1)
noncomputable def FBP:Plan:=⟨(901/64),(45088721/2796200),0,6,10,10,12,13,1,70887359,16908271,983551404,10000000000,18504347820544,(271092836059/0x1d4fe6d60000000),⟨0,0,0,0,0,0,1108846618,85295894⟩⟩
private theorem uBNG:Valid FBP/\Priced FBP:=
  ub9 FBP (by decide +kernel) (ub8 FBP ⟨0,0,0,1108846618,0⟩ ⟨0,0,0,1108846618,0⟩ (by decide +kernel))
theorem uDZ2:Covers 10 10 12 13 1 (901/64) (45088721/2796200):=
  wce FBP uBNG.1 uBNG.2
theorem uBi0:Covers 10 10 12 13 1 (13631473/1048575) (45088721/2796200):=(join (join uDZr (join uDZu uDZx)) (join uDZy (join uDZz uDZ2)))
noncomputable def Fs6:Plan:=⟨(14680048/1048575),(29569811/2097150),2,10,12,10,12,14,1,93626575,14784906,886808565,10000000000,35260000002560,(4035547143023/0x76ee27e74000000),⟨0,0,0,0,38773148,0,38773148,0⟩⟩
private theorem uBNH:Valid Fs6/\Priced Fs6:=
  ub9 Fs6 (by decide +kernel) (ub8 Fs6 ⟨0,0,0,38773148,38773148⟩ ⟨0,0,0,38773148,38773148⟩ (by decide +kernel))
theorem uBi1:Covers 12 10 12 14 1 (14680048/1048575) (29569811/2097150):=
  wce Fs6 uBNH.1 uBNH.2
noncomputable def FqI:Plan:=⟨(11534323/1048575),(23278361/2097150),2,7,8,8,10,11,1,82196185,11639181,1065334737,10000000000,25470000001728,(43697875541/0x23b7d765900000),⟨0,0,0,0,726102941,3673611687,0,0⟩⟩
private theorem uBNI:Valid FqI/\Priced FqI:=
  ub9 FqI (by decide +kernel) (ub8 FqI ⟨0,0,726102941,0,726102941⟩ ⟨0,0,726102941,0,726102941⟩ (by decide +kernel))
theorem uBi2:Covers 8 8 10 11 1 (11534323/1048575) (23278361/2097150):=
  wce FqI uBNI.1 uBNI.2
end ProximityPrize.SubmissionBinaryLower.uje
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def qZL:Plan:=⟨(71/10),(4597/640),2,8,4,4,6,7,0,96318391,7531718,1084316216,10000000000,27408181817856,(6820720047457/0x122d615fc0000000),⟨0,0,0,0,0,0,436395202,62342172⟩⟩
private theorem zSq:Valid qZL/\Priced qZL:=
  ub9 qZL (by decide +kernel) (ub8 qZL ⟨0,0,0,436395202,0⟩ ⟨0,0,0,436395202,0⟩ (by decide +kernel))
theorem qqA:Covers 4 4 6 7 0 (71/10) (4597/640):=
  wce qZL zSq.1 zSq.2
noncomputable def qXd:Plan:=⟨(4597/640),(465/64),2,8,4,4,6,7,0,96144721,7618553,1084316216,10000000000,27408181817856,(6814793558707/0x122d615fc0000000),⟨0,0,0,0,0,0,436395202,62342172⟩⟩
private theorem zUk:Valid qXd/\Priced qXd:=
  ub9 qXd (by decide +kernel) (ub8 qXd ⟨0,0,0,436395202,0⟩ ⟨0,0,0,436395202,0⟩ (by decide +kernel))
theorem qr3:Covers 4 4 6 7 0 (4597/640) (465/64):=
  wce qXd zUk.1 zUk.2
theorem uDY5:Covers 4 4 6 7 0 (71/10) (465/64):=join qqA qr3
noncomputable def zcj:Plan:=⟨(465/64),(1508039/204800),2,10,4,4,6,7,0,107754081,7721153,983551404,10000000000,33670000000000,(2213510067877/0x41f3c7618000000),⟨0,0,0,0,0,0,546875000,78125000⟩⟩
private theorem zkf:Valid zcj/\Priced zcj:=
  ub9 zcj (by decide +kernel) (ub8 zcj ⟨0,0,0,546875000,0⟩ ⟨0,0,0,546875000,0⟩ (by decide +kernel))
theorem zBc:Covers 4 4 6 7 0 (465/64) (1508039/204800):=
  wce zcj zkf.1 zkf.2
noncomputable def zbR:Plan:=⟨(1508039/204800),(764039/102400),0,6,4,4,6,7,0,70887359,7823752,1371431141,10000000000,0xd0a946b8780,(271092836059/0x28df30728000000),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private theorem zj8:Valid zbR/\Priced zbR:=
  ub9 zbR (by decide +kernel) (ub8 zbR ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
theorem zA0:Covers 4 4 6 7 0 (1508039/204800) (764039/102400):=
  wce zbR zj8.1 zj8.2
theorem zFD:Covers 4 4 6 7 0 (465/64) (764039/102400):=join zBc zA0
noncomputable def zhC:Plan:=⟨(764039/102400),(392039/51200),0,6,4,4,6,7,0,70887359,8028952,1356150562,10000000000,0xd0a946b8780,(271092836059/0x286a9b910000000),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private theorem zmY:Valid zhC/\Priced zhC:=
  ub9 zhC (by decide +kernel) (ub8 zhC ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
theorem zEM:Covers 4 4 6 7 0 (764039/102400) (392039/51200):=
  wce zhC zmY.1 zmY.2
theorem zL1:Covers 4 4 6 7 0 (465/64) (392039/51200):=join zFD zEM
noncomputable def zn9:Plan:=⟨(392039/51200),(206039/25600),0,6,4,4,6,7,0,70887359,8439350,1333857663,10000000000,0xd0a946b8780,(271092836059/0x27c086bf8000000),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private theorem zrA:Valid zn9/\Priced zn9:=
  ub9 zn9 (by decide +kernel) (ub8 zn9 ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
theorem zIh:Covers 4 4 6 7 0 (392039/51200) (206039/25600):=
  wce zn9 zrA.1 zrA.2
theorem zP7:Covers 4 4 6 7 0 (465/64) (206039/25600):=join zL1 zIh
noncomputable def zw9:Plan:=⟨(206039/25600),(113039/12800),0,6,4,4,6,7,0,70887359,9260147,1291400630,10000000000,0xd0a946b8780,(271092836059/0x267c9adb0000000),⟨0,0,0,0,0,0,1463857323,209122475⟩⟩
private theorem zxe:Valid zw9/\Priced zw9:=
  ub9 zw9 (by decide +kernel) (ub8 zw9 ⟨0,0,0,1463857323,0⟩ ⟨0,0,0,1463857323,0⟩ (by decide +kernel))
theorem zOH:Covers 4 4 6 7 0 (206039/25600) (113039/12800):=
  wce zw9 zxe.1 zxe.2
theorem zZ5:Covers 4 4 6 7 0 (465/64) (113039/12800):=join zP7 zOH
noncomputable def zK1:Plan:=⟨(113039/12800),(66539/6400),0,6,4,4,6,7,0,70887359,10901740,1208084410,10000000000,0xd2b99716600,(7326833407/0xf91b590000000),⟨0,0,0,0,0,0,1392045455,198863636⟩⟩
private theorem zDb:Valid zK1/\Priced zK1:=
  ub9 zK1 (by decide +kernel) (ub8 zK1 ⟨0,0,0,1392045452,0⟩ ⟨0,0,0,1392045452,0⟩ (by decide +kernel))
theorem zXE:Covers 4 4 6 7 0 (113039/12800) (66539/6400):=
  wce zK1 zDb.1 zDb.2
theorem qod:Covers 4 4 6 7 0 (465/64) (66539/6400):=join zZ5 zXE
noncomputable def qh4:Plan:=⟨(66539/6400),(43289/3200),0,6,4,4,6,7,0,70887359,14184926,1074741673,10000000000,0xd2b99716600,(271092836059/0x2007a0d48000000),⟨0,0,0,0,0,0,1392045455,198863636⟩⟩
private theorem zJv:Valid qh4/\Priced qh4:=
  ub9 qh4 (by decide +kernel) (ub8 qh4 ⟨0,0,0,1392045452,0⟩ ⟨0,0,0,1392045452,0⟩ (by decide +kernel))
theorem qgd:Covers 4 4 6 7 0 (66539/6400) (43289/3200):=
  wce qh4 zJv.1 zJv.2
theorem quz:Covers 4 4 6 7 0 (465/64) (43289/3200):=join qod qgd
noncomputable def xlN:Plan:=⟨(43289/3200),(1979/100),0,6,4,4,6,7,0,70887359,20751300,880394031,10000000000,0xd6ae3118b00,(271092836059/0x1a3cdf978000000),⟨0,0,0,0,0,0,1320233586,188604798⟩⟩
private theorem zVB:Valid xlN/\Priced xlN:=
  ub9 xlN (by decide +kernel) (ub8 xlN ⟨0,0,0,1320233586,0⟩ ⟨0,0,0,1320233586,0⟩ (by decide +kernel))
theorem qt2:Covers 4 4 6 7 0 (43289/3200) (1979/100):=
  wce xlN zVB.1 zVB.2
theorem uDY6:Covers 4 4 6 7 0 (465/64) (1979/100):=join quz qt2
theorem uBix:Covers 4 4 6 7 0 (71/10) (1979/100):=(join uDY5 uDY6)
end ProximityPrize.SubmissionBinaryLower.uje
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable def VyO:Plan:=⟨(577/50),(298187/25600),2,10,8,6,10,11,0,98768931,12213728,920336329,10000000000,35245588234560,(115770411501/0x36db37c9000000),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private theorem uBLl:Valid VyO/\Priced VyO:=
  ub9 VyO (by decide +kernel) (ub8 VyO ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDXz:Covers 8 6 10 11 0 (577/50) (298187/25600):=
  wce VyO uBLl.1 uBLl.2
noncomputable def Fq3:Plan:=⟨(298187/25600),(6019/512),2,10,8,6,10,11,0,98542585,12326901,916869899,10000000000,35242352940480,(2077216080037/0x3d7b1d6c6000000),⟨0,0,0,0,26304714,26304714,5616830,510621⟩⟩
private theorem uBLm:Valid Fq3/\Priced Fq3:=
  ub9 Fq3 (by decide +kernel) (ub8 Fq3 ⟨0,0,26304714,5616830,26304713⟩ ⟨0,0,26304714,5616830,26304713⟩ (by decide +kernel))
theorem uDX0:Covers 8 6 10 11 0 (298187/25600) (6019/512):=
  wce Fq3 uBLm.1 uBLm.2
theorem uDXy:Covers 8 6 10 11 0 (577/50) (6019/512):=(join uDXz uDX0)
noncomputable def FOs:Plan:=⟨(6019/512),(26633801/2236960),2,10,8,6,10,11,0,98227197,12484595,916869899,10000000000,35242352940480,(4148807924717/0x7af63ad8c000000),⟨0,0,0,0,26304714,26304714,5616830,510621⟩⟩
private theorem uBLn:Valid FOs/\Priced FOs:=
  ub9 FOs (by decide +kernel) (ub8 FOs ⟨0,0,26304714,5616830,26304713⟩ ⟨0,0,26304714,5616830,26304713⟩ (by decide +kernel))
theorem uDX1:Covers 8 6 10 11 0 (6019/512) (26633801/2236960):=
  wce FOs uBLn.1 uBLn.2
theorem uBiu:Covers 8 6 10 11 0 (577/50) (26633801/2236960):=(join uDXy uDX1)
end ProximityPrize.SubmissionBinaryLower.uje
end
section
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
namespace win76
def zj2 (k:ℕ):ℕ:=
 uun (mult 16 7 12 k) 19-uun (mult 16 7 12 k-k) 17
theorem qgm (k:ℕ):
  zj2 k=rankKerD (mult 16 7 12 k) 19-rankKerD (mult 16 7 12 k-k) 17:=by
 simp only[zj2,u8M]
theorem zB8 (k:ℕ):zj2 k<=15230:=by
 by_cases h:k<16
 ·have b:(List.range 16).all (fun i=>decide (zj2 i<=15230))=true:=by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp b k (List.mem_range.mpr h))
 ·have e:mult 16 7 12 k=9:=by unfold mult;rw[if_neg (by decide),Nat.min_eq_right (by omega)]
  unfold zj2
  rw[e,show 9-k=0 by omega]
  decide +kernel
private theorem qsx (k T H:ℕ) (ht:H<=T) (hh:H<=197):
  localSize (mult 16 7 12 k) 19 1 T-localSize (mult 16 7 12 k-k) 17 1 (T-H) <=
   (zj2 k:ℤ)*(T+1)+(rankKerD 93 17:ℤ)*((197+19+2*93:ℕ):ℤ):=by
 let μ:=mult 16 7 12 k
 let a:=rankKerD (μ-k) 17
 have μmax:μ<=93:=mult_le 16 7 12 k (by decide)
 have hA:a<=rankKerD 93 17:=
  u04 17 ((Nat.sub_le μ k).trans μmax)
 have L:=za9 (μ-k) 17
 have LL:localMoment (μ-k) 17+a*H<=rankKerD 93 17*(197+19+2*93):=by
  have h₁:17+2*(μ-k)+H<=197+19+2*93:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(zj2 k:ℤ)=(rankKerD μ 19:ℤ)-a:=by
  rw[qgm]
  exact Nat.cast_sub ((u04 17 (Nat.sub_le μ k)).trans (uAHZ μ (by decide)))
 have LC:(localMoment (μ-k) 17:ℤ)+a*H<=(rankKerD 93 17:ℤ)*((197+19+2*93:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)<=localMoment μ 19:=Int.natCast_nonneg _
 change localSize μ 19 1 T-localSize (μ-k) 17 1 (T-H)<=_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
theorem jkM {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (lo:(518:ℚ)/100<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=526/100)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x4563918244f40000:=by
 have wf:f.WF<=5515505:=by norm_num[wY] at hi;exact_mod_cast (show (f.WF:ℚ)<=5515505 by linarith)
 have wl:5431618<=f.WF:=by norm_num[wY] at lo;exact_mod_cast (show (5431618:ℚ)<=f.WF by linarith)
 let H:=mixed 1 f.F
 have ht:H<=350000000:=seed.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have budget:
   (∑ i,(localSize (mult 16 7 12 (f.k i)) 19 1 350000000 -
    localSize (mult 16 7 12 (f.k i)-f.k i) 17 1 (350000000-H))) <
   sourceSize wY 233082262 19 1 350000000-sourceSize wY (233082262-f.WF) 17 1 (350000000-H):=by
  have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
   (qsx (f.k i) 350000000 H ht seed).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (zB8 (f.k i))) (by positivity)) _))
  simp only[Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
  apply lt_of_le_of_lt each
  have v:udw wY (233082262-f.WF) 17<=udw wY (233082262-5431618) 17:=
   u9M.uACd wY 17 (by decide) (Nat.sub_le_sub_left wl _)
  have cm:(0:ℤ)<=gMoment wY (233082262-f.WF) 17:=by positivity
  have cf:((udw wY (233082262-f.WF) 17:ℤ)*((350000000-H:ℕ)+1)<=
    (udw wY (233082262-5431618) 17:ℤ)*(350000000+1)):=by
   exact_mod_cast Nat.mul_le_mul v (Nat.add_le_add_right (Nat.sub_le 350000000 H) 1)
  have gm:(gMoment wY 233082262 19:ℤ)<=(udw wY 233082262 19:ℤ)*↑(233082262/(wY-1)):=by
   exact_mod_cast FdP _ _
  have cert:(N:ℤ)*(15230*((350000000:ℤ)+1)+(rankKerD 93 17:ℤ)*((197+19+2*93:ℕ):ℤ))<
    (udw wY 233082262 19:ℤ)*(350000000+1)-(udw wY 233082262 19:ℤ)*↑(233082262/(wY-1))-
    (udw wY (233082262-5431618) 17:ℤ)*(350000000+1):=by
   rw[ubt.fmE_eq,ubt.fmE_eq,ubt.fmR_eq]
   decide +kernel
  unfold sourceSize
  simp only[Nat.cast_one,one_mul,Nat.cast_ofNat]
  linarith only[cert,cm,cf,gm]
 obtain ⟨R,ne,rb,cap,zero⟩:=ukM.uBEr f 16 19 7 12 233082262 350000000 5515505
   (by decide) (by decide) wf (by decide) seed ht
   (by apply le_trans _ (Nat.succ_le_succ (Nat.sub_le_sub_left seed _));decide)
   (by omega) budget (by decide)
 refine le_trans (urM.un4 u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=>zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=>by simpa only [pow_one] using matchP z hz i hi) bad) ?_
 decide +kernel
end win76
def zGr {E:Type*} [Fintype E] (WF:ℕ) (k:E->ℕ) (fits:Finset E):Prop:=
 (∃ (d2 dg d1 ds mode:ℕ) (l u:ℚ),Covers d2 dg d1 ds mode l u/\
  ∃ r:E->ℕ,∃ g:ℚ,l<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=u/\
  (dg:ℚ)<=g/\g<=top d2 dg d1 ((WF:ℚ)/wY)/\Profile d2 dg d1 ds mode k r fits ((WF:ℚ)/wY) g)\/
 ((518:ℚ)/100<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=526/100)\/
 ((1136:ℚ)/500<=(WF:ℚ)/wY/\(WF:ℚ)/wY<=29/10/\wqR k fits ((WF:ℚ)/wY))
theorem uDhZ {E:Type*} [Fintype E] (c:T2Cert) (W_F d1 d2:ℕ)
  (k:E->ℕ) (Az:Finset E)
  (recover:uAXe c=true)
  (hcd1:c.d1=d1)
  (hc_lo:(c.cLoNum:ℚ)/c.cLoDen<=(W_F:ℚ)/wY)
  (hc_hi:(W_F:ℚ)/wY<=(c.cHiNum:ℚ)/c.cHiDen)
  (hAz:A<=Az.card)
  (hf1_sum:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1)
  (hlc1_sum:(∑ i:E,((2*k i-1-c.d1:ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1):
  zGr W_F k Az:=by
 simp only[uAXe,Bool.or_eq_true_iff,window76,Bool.and_eq_true,beq_iff_eq] at recover
 rcases recover with ⟨⟨⟨a,b⟩,d⟩,e⟩|recover
 ·refine Or.inr (Or.inl ⟨?_,?_⟩)
  ·simpa only [a,b,Nat.cast_ofNat] using hc_lo
  ·simpa only [d,e,Nat.cast_ofNat] using hc_hi
 have e1:c.d1=1:=by clear*-recover;tauto
 have loN:c.cLoNum=1136:=by clear*-recover;tauto
 have loD:c.cLoDen=500:=by clear*-recover;tauto
 have hiN:c.cHiNum=29:=by clear*-recover;tauto
 have hiD:c.cHiDen=10:=by clear*-recover;tauto
 refine Or.inr (Or.inr ⟨?_,?_,⟨hAz,hf1_sum,?_⟩⟩)
 ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
 ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
 ·rw[e1] at hlc1_sum
  have hsub:((W_F:ℚ)/(wY:ℚ)-1-((1:ℕ):ℚ))=(W_F:ℚ)/(wY:ℚ)-2:=by norm_num;ring
  simpa only [hsub] using hlc1_sum
theorem uDGk {E:Type*} [Fintype E] (c:T3Cert) (W_F d2 dg d1:ℕ)
  (k rr:E->ℕ) (Az:Finset E) (cgVal:ℚ)
  (recover:recoveryRow c=true)
  (hcd2:c.d2=d2) (hcdg:c.dg=dg) (hcd1:c.d1=d1)
  (hc_lo:(c.cLoNum:ℚ)/c.cLoDen<=(W_F:ℚ)/wY)
  (hc_hi:(W_F:ℚ)/wY<=(c.cHiNum:ℚ)/c.cHiDen)
  (hcg_lo:(dg:ℚ)<=cgVal)
  (hcg_hi:cgVal<=max (dg:ℚ) ((W_F:ℚ)/(wY:ℚ) -
    ((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)))
  (hrr_le: ∀ i,rr i<=2*k i) (hAz:A<=Az.card)
  (hg_sum:(∑ i∈Az,(rr i:ℚ))<=cgVal*(wY:ℚ))
  (hh1_sum:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1-cgVal)*(wY:ℚ)+1)
  (hh2_sum:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-2-cgVal)*(wY:ℚ)+2)
  (hlcg_sum:(∑ i:E,((ul8.charge d2 dg d1 (rr i)):ℚ))<=(cgVal-(dg:ℚ))*(wY:ℚ))
  (hlch1_sum:(∑ i:E,((2*k i-1-rr i-(d1-dg):ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-1-cgVal-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1)
  (hlch2_sum:(∑ i:E,((2*k i-2-rr i-(d2-dg):ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-2-cgVal-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2)
  (hrf0:c.hasDStar=true->
   let dStarEff:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
   (∑ i:E,(uja c.mode c.dg dStarEff (k i) (rr i):ℚ)) <=
    ((c.dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ)):
  zGr W_F k Az:=by
 simp only[recoveryRow,Bool.or_eq_true_iff] at recover
 rcases recover with wi|recover
 ·simp only[win3,Bool.and_eq_true,beq_iff_eq] at wi
  rcases wi with ⟨⟨⟨a,b⟩,d⟩,e⟩
  refine Or.inr (Or.inl ⟨?_,?_⟩)
  ·simpa only [a,b,Nat.cast_ofNat] using hc_lo
  ·simpa only [d,e,Nat.cast_ofNat] using hc_hi
 rcases recover with tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag | tag
 ·simp only[uBDk,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=7:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=8388598:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=89:=by clear*-tag;tauto
  have hiD:c.cHiDen=10:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,FAY,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDl,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=10:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=11:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=11534323:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=11508:=by clear*-tag;tauto
  have hiD:c.cHiDen=1000:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,FuR,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·exact hc_hi.trans (by norm_num [hiN,hiD])
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDw,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=8:=by clear*-tag;tauto
  have e1:c.d1=9:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=10485748:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=74448821:=by clear*-tag;tauto
  have hiD:c.cHiDen=4194300:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,FfL,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBD7,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=8:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=9:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=9437173:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=19:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Fjj,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEI,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=8:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=10485748:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=21:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,FKr,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBET,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=9:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=10485748:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=107:=by clear*-tag;tauto
  have hiD:c.cHiDen=10:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,FHq,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEX,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=8:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=9:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=9437173:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=9508:=by clear*-tag;tauto
  have hiD:c.cHiDen=1000:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Vze,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·exact hc_hi.trans (by norm_num [hiN,hiD])
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEY,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=6:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=8388598:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=17:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,FUk,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEZ,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=7:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=8388598:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=17:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,Vnc,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEa,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=10:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=12582898:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=25:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,VvF,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDm,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=11:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=12582898:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=25:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiK,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDn,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=8:=by clear*-tag;tauto
  have e1:c.d1=10:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=12582898:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=25:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiL,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDo,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=8:=by clear*-tag;tauto
  have e1:c.d1=11:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=12582898:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=25:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiM,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDp,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=10:=by clear*-tag;tauto
  have e1:c.d1=11:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=12582898:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=25:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiN,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDq,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=8:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=10485748:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=21:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiO,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDr,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=9:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=10485748:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=10510:=by clear*-tag;tauto
  have hiD:c.cHiDen=1000:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiP,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·exact hc_hi.trans (by norm_num [hiN,hiD])
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDs,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=4:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=5:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=6:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=6291448:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=151:=by clear*-tag;tauto
  have hiD:c.cHiDen=16:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiQ,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDt,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=10:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=12582898:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=25:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiR,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDu,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=11:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=12582898:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=25:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiS,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDv,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=9:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=12582898:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=25:=by clear*-tag;tauto
  have hiD:c.cHiDen=2:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiT,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDx,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=4:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=6:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=7:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=7340023:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=71:=by clear*-tag;tauto
  have hiD:c.cHiDen=10:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiW,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDy,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=10:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=11:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=11534323:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=577:=by clear*-tag;tauto
  have hiD:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiX,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBDz,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=8:=by clear*-tag;tauto
  have e1:c.d1=12:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=13:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=13631473:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=13200:=by clear*-tag;tauto
  have hiD:c.cHiDen=1000:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiY,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·exact hc_hi.trans (by norm_num [hiN,hiD])
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBD0,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=10:=by clear*-tag;tauto
  have e1:c.d1=11:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=25:=by clear*-tag;tauto
  have loD:c.cLoDen=2:=by clear*-tag;tauto
  have hiN:c.cHiNum=1261:=by clear*-tag;tauto
  have hiD:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiZ,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBD1,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=9:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=12582898:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=601:=by clear*-tag;tauto
  have hiD:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBia,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBD2,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear*-tag;tauto
  have eg:c.dg=2:=by clear*-tag;tauto
  have e1:c.d1=7:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=8388598:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=202:=by clear*-tag;tauto
  have hiD:c.cHiDen=25:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBib,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBD3,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=9:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=10510:=by clear*-tag;tauto
  have loD:c.cLoDen=1000:=by clear*-tag;tauto
  have hiN:c.cHiNum=263:=by clear*-tag;tauto
  have hiD:c.cHiDen=25:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBic,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBD4,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=8:=by clear*-tag;tauto
  have e1:c.d1=12:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=13:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=13200:=by clear*-tag;tauto
  have loD:c.cLoDen=1000:=by clear*-tag;tauto
  have hiN:c.cHiNum=1321:=by clear*-tag;tauto
  have hiD:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBid,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBD5,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear*-tag;tauto
  have eg:c.dg=2:=by clear*-tag;tauto
  have e1:c.d1=6:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=8388598:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=403:=by clear*-tag;tauto
  have hiD:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBie,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBD6,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear*-tag;tauto
  have eg:c.dg=2:=by clear*-tag;tauto
  have e1:c.d1=7:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=202:=by clear*-tag;tauto
  have loD:c.cLoDen=25:=by clear*-tag;tauto
  have hiN:c.cHiNum=809:=by clear*-tag;tauto
  have hiD:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBif,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBD8,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear*-tag;tauto
  have eg:c.dg=12:=by clear*-tag;tauto
  have e1:c.d1=13:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=14:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=14680048:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=701:=by clear*-tag;tauto
  have hiD:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBig,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBD9,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=9:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=263:=by clear*-tag;tauto
  have loD:c.cLoDen=25:=by clear*-tag;tauto
  have hiN:c.cHiNum=527:=by clear*-tag;tauto
  have hiD:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBih,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEA,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear*-tag;tauto
  have eg:c.dg=2:=by clear*-tag;tauto
  have e1:c.d1=7:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=809:=by clear*-tag;tauto
  have loD:c.cLoDen=100:=by clear*-tag;tauto
  have hiN:c.cHiNum=81:=by clear*-tag;tauto
  have hiD:c.cHiDen=10:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBii,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEB,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=9:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=601:=by clear*-tag;tauto
  have loD:c.cLoDen=50:=by clear*-tag;tauto
  have hiN:c.cHiNum=1203:=by clear*-tag;tauto
  have hiD:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBij,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEC,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=8:=by clear*-tag;tauto
  have e1:c.d1=12:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=13:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=1321:=by clear*-tag;tauto
  have loD:c.cLoDen=100:=by clear*-tag;tauto
  have hiN:c.cHiNum=661:=by clear*-tag;tauto
  have hiD:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBik,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBED,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=10:=by clear*-tag;tauto
  have e1:c.d1=11:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=1261:=by clear*-tag;tauto
  have loD:c.cLoDen=100:=by clear*-tag;tauto
  have hiN:c.cHiNum=631:=by clear*-tag;tauto
  have hiD:c.cHiDen=50:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBil,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEE,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear*-tag;tauto
  have eg:c.dg=2:=by clear*-tag;tauto
  have e1:c.d1=6:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=403:=by clear*-tag;tauto
  have loD:c.cLoDen=50:=by clear*-tag;tauto
  have hiN:c.cHiNum=811:=by clear*-tag;tauto
  have hiD:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBim,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEF,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=6:=by clear*-tag;tauto
  have eg:c.dg=2:=by clear*-tag;tauto
  have e1:c.d1=7:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=8:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=81:=by clear*-tag;tauto
  have loD:c.cLoDen=10:=by clear*-tag;tauto
  have hiN:c.cHiNum=1979:=by clear*-tag;tauto
  have hiD:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBin,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEG,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=7:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=10485748:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=1979:=by clear*-tag;tauto
  have hiD:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBio,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEH,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=9:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=527:=by clear*-tag;tauto
  have loD:c.cLoDen=50:=by clear*-tag;tauto
  have hiN:c.cHiNum=74448821:=by clear*-tag;tauto
  have hiD:c.cHiDen=4194300:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBip,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEJ,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=12:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=13:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=13631473:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=80740271:=by clear*-tag;tauto
  have hiD:c.cHiDen=4194300:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiq,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEK,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=8:=by clear*-tag;tauto
  have e1:c.d1=12:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=13:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=661:=by clear*-tag;tauto
  have loD:c.cLoDen=50:=by clear*-tag;tauto
  have hiN:c.cHiNum=45088721:=by clear*-tag;tauto
  have hiD:c.cHiDen=2796200:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBir,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEL,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear*-tag;tauto
  have eg:c.dg=12:=by clear*-tag;tauto
  have e1:c.d1=13:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=14:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=701:=by clear*-tag;tauto
  have loD:c.cLoDen=50:=by clear*-tag;tauto
  have hiN:c.cHiNum=141:=by clear*-tag;tauto
  have hiD:c.cHiDen=10:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBis,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEM,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear*-tag;tauto
  have eg:c.dg=12:=by clear*-tag;tauto
  have e1:c.d1=13:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=14:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=141:=by clear*-tag;tauto
  have loD:c.cLoDen=10:=by clear*-tag;tauto
  have hiN:c.cHiNum=47185871:=by clear*-tag;tauto
  have hiD:c.cHiDen=2796200:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBit,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEN,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=10:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=11:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=577:=by clear*-tag;tauto
  have loD:c.cLoDen=50:=by clear*-tag;tauto
  have hiN:c.cHiNum=26633801:=by clear*-tag;tauto
  have hiD:c.cHiDen=2236960:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiu,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEO,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=10:=by clear*-tag;tauto
  have e1:c.d1=11:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=631:=by clear*-tag;tauto
  have loD:c.cLoDen=50:=by clear*-tag;tauto
  have hiN:c.cHiNum=229637897:=by clear*-tag;tauto
  have hiD:c.cHiDen=16777200:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiv,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEP,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear*-tag;tauto
  have eg:c.dg=10:=by clear*-tag;tauto
  have e1:c.d1=13:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=14:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=14680048:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=82837421:=by clear*-tag;tauto
  have hiD:c.cHiDen=4194300:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiw,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEQ,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=4:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=6:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=7:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=71:=by clear*-tag;tauto
  have loD:c.cLoDen=10:=by clear*-tag;tauto
  have hiN:c.cHiNum=1979:=by clear*-tag;tauto
  have hiD:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBix,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBER,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=4:=by clear*-tag;tauto
  have e1:c.d1=8:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=10:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=21:=by clear*-tag;tauto
  have loD:c.cLoDen=2:=by clear*-tag;tauto
  have hiN:c.cHiNum=1979:=by clear*-tag;tauto
  have hiD:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiy,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBES,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=6:=by clear*-tag;tauto
  have e1:c.d1=9:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=12:=by clear*-tag;tauto
  have mode:c.mode=0:=by clear*-tag;tauto
  have loN:c.cLoNum=1203:=by clear*-tag;tauto
  have loD:c.cLoDen=100:=by clear*-tag;tauto
  have hiN:c.cHiNum=1979:=by clear*-tag;tauto
  have hiD:c.cHiDen=100:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBiz,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (0==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEU,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=10:=by clear*-tag;tauto
  have eg:c.dg=10:=by clear*-tag;tauto
  have e1:c.d1=12:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=13:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=13631473:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=45088721:=by clear*-tag;tauto
  have hiD:c.cHiDen=2796200:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBi0,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEV,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=12:=by clear*-tag;tauto
  have eg:c.dg=10:=by clear*-tag;tauto
  have e1:c.d1=12:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=14:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=14680048:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=29569811:=by clear*-tag;tauto
  have hiD:c.cHiDen=2097150:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBi1,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
 ·simp only[uBEW,Bool.and_eq_true,beq_iff_eq] at tag
  have e2:c.d2=8:=by clear*-tag;tauto
  have eg:c.dg=8:=by clear*-tag;tauto
  have e1:c.d1=10:=by clear*-tag;tauto
  have hasStar:c.hasDStar=true:=by clear*-tag;tauto
  have star:c.dStar=11:=by clear*-tag;tauto
  have mode:c.mode=1:=by clear*-tag;tauto
  have loN:c.cLoNum=11534323:=by clear*-tag;tauto
  have loD:c.cLoDen=1048575:=by clear*-tag;tauto
  have hiN:c.cHiNum=23278361:=by clear*-tag;tauto
  have hiD:c.cHiDen=2097150:=by clear*-tag;tauto
  refine Or.inl ⟨_,_,_,_,_,_,_,uBi2,rr,cgVal,?_,?_,?_,?_,?_⟩
  ·simpa only [loN,loD,Nat.cast_ofNat] using hc_lo
  ·simpa only [hiN,hiD,Nat.cast_ofNat] using hc_hi
  ·simpa only [<-hcdg,eg,Nat.cast_ofNat] using hcg_lo
  ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,top,Nat.cast_ofNat] using hcg_hi
  ·refine ⟨hrr_le,hAz,hg_sum,hh1_sum,hh2_sum,?_,?_,?_,?_⟩
   ·simpa only [<-hcd2,<-hcdg,<-hcd1,e2,eg,e1,Nat.cast_ofNat] using hlcg_sum
   ·simpa only [<-hcd1,<-hcdg,e1,eg] using hlch1_sum
   ·simpa only [<-hcd2,<-hcdg,e2,eg] using hlch2_sum
   ·have b:=hrf0 hasStar
    rw[eg,star,mode] at b
    simpa only [Bool.false_eq_true,show (1==3)=false by decide,↓reduceIte,Nat.cast_ofNat] using b
namespace uhs
structure Window where
 lo:ℚ
 hi:ℚ
 W:ℕ
 T:ℕ
 cap:ℕ
 delta:ℚ
def usZ (k:ℕ):ℕ:=
 uun (mult 21 3 9 k) 8-uun (mult 21 3 9 k-k) 6
theorem uBOx (k:ℕ):
  usZ k=rankKerD (mult 21 3 9 k) 8-rankKerD (mult 21 3 9 k-k) 6:=by
 simp only[usZ,u8M]
private theorem uBOy (k:ℕ) (h:21<=k):usZ k=rankKerD 18 8:=by
 rw[uBOx]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le (by omega:21-3<=k)]
 have h0:rankKerD 0 6=0:=by decide
 rw[h0,Nat.sub_zero]
def qSg (k:ℕ) (hit:Bool):ℕ:=
 2*fit hit (2*k-1)+2*(2*k-1-1)
def FdU (k:ℕ) (hit:Bool):Prop:=
 10000000000*usZ k+441*fit hit 2<=35560000000000+441*qSg k hit
instance (k:ℕ) (hit:Bool):Decidable (FdU k hit):=
 inferInstanceAs (Decidable (_<=_))
def uBc0:Bool:=
 (List.range 22).all fun k=>decide (FdU k false) && decide (FdU k true)
private theorem uDhX:uBc0=true:=by decide +kernel
private theorem uDhY (k:ℕ) (hit:Bool):FdU k hit:=by
 have bounded (a:ℕ) (ha:a<=21):FdU a hit:=by
  have h:=(List.all_eq_true.mp uDhX) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp h
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k<=21
 ·exact bounded k hk
 ·have a1:2*21-1<=2*k-1:=by omega
  have a2:2*21-1-1<=2*k-1-1:=by omega
  have fit_mono {a b:ℕ} (h:a<=b):fit hit a<=fit hit b:=by cases hit<;>simp[fit,h]
  have growth:qSg 21 hit<=qSg k hit:=by
   unfold qSg
   gcongr
   exact fit_mono a1
  have h:=bounded 21 le_rfl
  unfold FdU at h ⊢
  rw[uBOy k (by omega),<- uBOy 21 le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
def u8z (c:ℚ):ℚ:=
 -(2:ℚ)*A+2*((c-1)*wY+1)+2*((c-2)*wY+1)
def u5c (v:Window) (c:ℚ):ℚ:=
 v.delta+(35560000000000:ℚ)/(441*10000000000) +
  u8z c/((N:ℚ)*10000000000)
def u8y (v:Window) (c:ℚ):ℚ:=uwN.vquotLbQ v.W 2 21 8 c
private def qEx (v:Window):ℕ:=
 udw wY v.W 8*(v.W/(wY-1))+N*rankKerD 45 6*(197+8+2*45)
def ul5 (v:Window):ℕ:=(2*v.W+8*(v.cap-2*(wY-1)))/wY
noncomputable def ukn (v:Window):ℕ:=2*v.T+8*197
structure Checks (v:Window):Prop where
 span:v.lo < v.hi
 positive:0 < v.delta
 upper:v.hi*wY <= v.cap
 space:v.cap <= v.W
 globalCap:197 + v.W/(wY-1) <= v.T
 localCap:197 + (8+2*(21+(9-1)*3)) <= v.T
 load:v.W + 3*(v.cap-(wY-1)) < (2*21+(2*9-3)*3)*A
 cost:(qEx v:ℚ) <= v.delta*N*441*v.T
 endpoints:u5c v v.lo < u8y v v.lo/\u5c v v.hi < u8y v v.hi
 price:max (ukn v:ℚ) (urM.uhQ 1 (ul5 v) (ukn v)) <= 0x4563918244f40000
 degree:ul5 v <= 99950
 height:ukn v < 2^192
private theorem uDha (v:Window) (ok:Checks v) {E:Type*} [Fintype E] [DecidableEq E] (n:Fintype.card E=N)
  (k:E->ℕ) (S:Finset E) (c:ℚ) (lo:v.lo<=c) (hi:c<=v.hi)
  (h:wqR k S c):
  v.delta+(∑ i,(usZ (k i):ℚ))/((N:ℚ)*441)<u8y v c:=by
 classical
 let u (i:E):=qSg (k i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:E) _=>uDhY (k i) (decide (i∈S)))
 change (∑ i,(10000000000*usZ (k i)+441*fit (decide (i∈S)) 2)) <=
  (∑ i,(35560000000000+441*u i)) at pt
 simp only[Finset.sum_add_distrib,<- Finset.mul_sum,zo7,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(10000000000:ℚ)*(∑ i,(usZ (k i):ℚ))+441*(S.card:ℚ)*2 <=
   (N:ℚ)*35560000000000+441*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show 10000000000*(∑ i,usZ (k i))+441*S.card*2 <=
   N*35560000000000+441*(∑ i,u i) by simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   2*(∑ i∈S,(2*k i-1))+2*(∑ i,(2*k i-1-1)):=by
  dsimp only[u,qSg]
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,zo7]
 have eq:=congrArg (fun m:ℕ=>(m:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*2<=u8z c:=by
  rw[eq];unfold u8z
  have count:(A:ℚ)<=S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (by positivity:(0:ℚ)<=2)
  have h1:=mul_le_mul_of_nonneg_left h.f1Fit (by positivity:(0:ℚ)<=2)
  have h2:=mul_le_mul_of_nonneg_left h.lc1Lead (by positivity:(0:ℚ)<=2)
  linarith only[h0,h1,h2]
 have un:(∑ i,(usZ (k i):ℚ))/((N:ℚ)*441) <=
   (35560000000000:ℚ)/(441*10000000000)+u8z c/((N:ℚ)*10000000000):=by
  have raw:(10000000000:ℚ)*(∑ i,(usZ (k i):ℚ)) <=
    (N:ℚ)*35560000000000+441*u8z c:=by linarith only[pq,lin]
  have nn:(0:ℚ)<N:=by decide
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ (by positivity:(0:ℚ)<10000000000)).mpr (by linarith only[raw]:
   (∑ i,(usZ (k i):ℚ))*10000000000<=(N:ℚ)*35560000000000+441*u8z c)
  exact clean.trans (by field_simp[nn.ne'];ring_nf;exact le_rfl)
 let t:=(c-v.lo)/(v.hi-v.lo)
 have den:(0:ℚ)<v.hi-v.lo:=sub_pos.mpr ok.span
 have t0:0<=t:=div_nonneg (sub_nonneg.mpr lo) den.le
 have t1:t<=1:=(div_le_one den).mpr (sub_le_sub_right hi _)
 have cl:c=(1-t)*(v.lo)+t*(v.hi):=by dsimp[t];field_simp[den.ne'];ring
 have aff:u5c v c=(1-t)*u5c v (v.lo)+t*u5c v (v.hi):=by
  rw[cl];unfold u5c u8z;ring
 have sec:(1-t)*u8y v (v.lo)+t*u8y v (v.hi)<=u8y v c:=
  uwN.u9G v.W 2 21 8 (by decide) lo hi ok.span
 have objLt:u5c v c<u8y v c:=by
  rw[aff]
  exact (between t0 t1 ok.endpoints.1 ok.endpoints.2).trans_le sec
 unfold u5c at objLt
 linarith only[objLt,un]
private theorem Ffz (k T H:ℕ) (ht:H<=T) (hh:H<=197):
  localSize (mult 21 3 9 k) 8 1 T-localSize (mult 21 3 9 k-k) 6 1 (T-H) <=
   (usZ k:ℤ)*(T+1)+(rankKerD 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
 let μ:=mult 21 3 9 k
 let a:=rankKerD (μ-k) 6
 have μmax:μ<=45:=mult_le 21 3 9 k (by decide)
 have hA:a<=rankKerD 45 6:=
  u04 6 ((Nat.sub_le μ k).trans μmax)
 have L:=za9 (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H<=rankKerD 45 6*(197+8+2*45):=by
  have h₁:6+2*(μ-k)+H<=197+8+2*45:=by omega
  have h₂:=Nat.mul_le_mul hA h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have rf:(usZ k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[uBOx]
  exact Nat.cast_sub ((u04 6 (Nat.sub_le μ k)).trans (uAHZ μ (by decide)))
 have LC:(localMoment (μ-k) 6:ℤ)+a*H<=(rankKerD 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)<=localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)<=_
 unfold localSize
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
theorem uqv (v:Window) (ok:Checks v) {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:v.lo<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=v.hi)
  (geom:wqR f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5 v/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn v)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0->
    triEval R z P=0:=by
 have pos:(0:ℚ)<wY:=by decide
 have wfQ:(f.WF:ℚ)<=v.cap:=by
  have h:=mul_le_mul_of_nonneg_right hi pos.le
  rw[div_mul_cancel₀ _ pos.ne'] at h
  exact h.trans ok.upper
 have wf:f.WF<=v.cap:=by exact_mod_cast wfQ
 have ww:f.WF<=v.W:=wf.trans ok.space
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have span:=uDha v ok n f.k S ((f.WF:ℚ)/wY) lo hi geom
 have hQ:=uwN.uAQA v.W 2 21 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY<=f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:v.delta+(∑ i,(usZ (f.k i):ℚ))/((N:ℚ)*441) <
   ((udw wY v.W 8:ℚ)-udw wY (v.W-f.WF) 6)/((N:ℚ)*441):=by
  change _<=((udw wY v.W 8:ℚ)-udw wY (v.W-f.WF) 6)/((N:ℚ)*21*21) at hQ
  rw[show (N:ℚ)*21*21=(N:ℚ)*441 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F<=v.T:=seed.trans ((Nat.le_add_right _ _).trans ok.globalCap)
 have budget:
   (∑ i,(localSize (mult 21 3 9 (f.k i)) 8 1 v.T -
    localSize (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-mixed 1 f.F))) <
   sourceSize wY v.W 8 1 v.T-sourceSize wY (v.W-f.WF) 6 1 (v.T-mixed 1 f.F):=by
  let H:=mixed 1 f.F
  let V:ℤ:=(udw wY v.W 8:ℤ)-udw wY (v.W-f.WF) 6
  have lc:(∑ i,(localSize (mult 21 3 9 (f.k i)) 8 1 v.T -
    localSize (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-H))) <=
    (∑ i,(usZ (f.k i):ℤ))*((v.T:ℤ)+1)+(N:ℤ)*(rankKerD 45 6:ℤ)*((197+8+2*45:ℕ):ℤ):=by
   have each:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Ffz (f.k i) v.T H ht seed)
   simp only[Finset.sum_add_distrib,<- Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at each
   exact each
  have localQ:(∑ i,((localSize (mult 21 3 9 (f.k i)) 8 1 v.T -
    localSize (mult 21 3 9 (f.k i)-f.k i) 6 1 (v.T-H):ℤ):ℚ)) <=
    (∑ i,(usZ (f.k i):ℚ))*((v.T:ℚ)+1) +
    (N:ℚ)*(rankKerD 45 6:ℚ)*((197+8+2*45:ℕ):ℚ):=by
   have hq:=(Int.cast_le (R:=ℚ)).mpr lc
   push_cast at hq ⊢;nlinarith only[hq]
  have gc:(gMoment wY v.W 8:ℚ)<=(udw wY v.W 8:ℚ)*(v.W/(wY-1):ℕ):=by
   exact_mod_cast FdP v.W 8
  have cof:(udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)-H+1) <=
    (udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)+1):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have hH:(0:ℚ)<=H:=by positivity
   linarith
  have cm:(0:ℚ)<=(gMoment wY (v.W-f.WF) 6:ℚ):=by positivity
  have slack:(qEx v:ℚ)<(v.delta)*N*441*((v.T:ℚ)+1):=by
   have hpos:(0:ℚ)<(v.delta)*N*441:=by have:=ok.positive;unfold N;positivity
   linarith only[ok.cost,hpos]
  have lossOK:(udw wY v.W 8:ℚ)*(v.W/(wY-1):ℕ) +
    (N:ℚ)*(rankKerD 45 6:ℚ)*((197+8+2*45:ℕ):ℚ)=(qEx v:ℚ):=by
   unfold qEx;push_cast;rfl
  have strict:(v.delta)*N*441*((v.T:ℚ)+1) +
    (∑ i,(usZ (f.k i):ℚ))*((v.T:ℚ)+1)<(V:ℚ)*((v.T:ℚ)+1):=by
   have nm:(0:ℚ)<(N:ℚ)*441:=by norm_num[N]
   have step:=mul_lt_mul_of_pos_left hs nm
   rw[mul_add,mul_div_cancel₀ _ nm.ne',mul_div_cancel₀ _ nm.ne'] at step
   have tp:(0:ℚ)<(v.T:ℚ)+1:=by positivity
   have fin:=mul_lt_mul_of_pos_right step tp
   dsimp only[V];push_cast at fin ⊢;nlinarith only[fin]
  have sc:((sourceSize wY v.W 8 1 v.T -
    sourceSize wY (v.W-f.WF) 6 1 (v.T-H):ℤ):ℚ) =
    (udw wY v.W 8:ℚ)*((v.T:ℚ)+1)-gMoment wY v.W 8 -
    ((udw wY (v.W-f.WF) 6:ℚ)*((v.T:ℚ)-H+1) -
     gMoment wY (v.W-f.WF) 6):=by
   unfold sourceSize
   have ht':H<=v.T:=ht
   push_cast [Nat.cast_sub ht']
   ring
  apply (Int.cast_lt (R:=ℚ)).mp
  rw[sc]
  push_cast at localQ ⊢
  dsimp only[V] at strict;push_cast at strict
  nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
 have cg:v.W/(wY-1)<=v.T-mixed 1 f.F+1:=by
  have hcap:=ok.globalCap
  omega
 have cl:8+2*(21+(9-1)*3)<=v.T-mixed 1 f.F+1:=by have:=ok.localCap;omega
 exact ukM.uBEr f 21 8 3 9 v.W v.T v.cap (by decide) (by decide)
  wf ok.space seed ht cg cl budget ok.load
theorem u4h (v:Window) (ok:Checks v) {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (fits:Finset I) (lo:v.lo<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=v.hi)
  (geom:wqR f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x4563918244f40000:=by
 obtain ⟨R,ne,rb,cap,zero⟩:=uqv v ok f seed fits lo hi geom
 apply le_trans _ ok.price
 exact urM.un4 u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=>zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=>by simpa only [pow_one] using matchP z hz i hi) bad
noncomputable def uAhS:Window:=⟨1136/500,237/100,124173692,1020666581,2485123,401825967875/0x77c59493580000⟩
private theorem ok0:Checks uAhS:=by
  constructor<;>decide +kernel
noncomputable def uAhT:Window:=⟨237/100,2471/1000,123855974,1016404921,2591029,401169880205/0x77458e94380000⟩
private theorem ok1:Checks uAhT:=by
  constructor<;>decide +kernel
noncomputable def uAhU:Window:=⟨2471/1000,103/40,123528818,1016404921,2700081,0xa2c23480971/0xd0b9b9836200000⟩
private theorem ok2:Checks uAhU:=by
  constructor<;>decide +kernel
noncomputable def uAhV:Window:=⟨103/40,1341/500,123192224,1016404921,2812279,5582783522537/0x685cdcc1b100000⟩
private theorem ok3:Checks uAhV:=by
  constructor<;>decide +kernel
noncomputable def uAhW:Window:=⟨1341/500,2791/1000,122849342,1016404921,2926573,0xa2326be6e3b/0xd0b9b9836200000⟩
private theorem ok4:Checks uAhW:=by
  constructor<;>decide +kernel
def uAhX:Window:=⟨2791/1000,29/10,122506457,1016404921,3040868,154137915873/0x2e622939a40000⟩
private theorem ok5:Checks uAhX:=by
  constructor<;>decide +kernel
end uhs
namespace uARO
def ul5:=uhs.ul5 uhs.uAhS
def ukn:=uhs.ukn uhs.uAhS
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ok0.price,uhs.ok0.degree,uhs.ok0.height⟩
theorem uqv {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:(1136:ℚ)/500<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=237/100)
  (geom:wqR f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ok0 f seed S lo hi geom
end uARO
namespace uARP
def ul5:=uhs.ul5 uhs.uAhT
def ukn:=uhs.ukn uhs.uAhT
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ok1.price,uhs.ok1.degree,uhs.ok1.height⟩
theorem uqv {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:(237:ℚ)/100<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=2471/1000)
  (geom:wqR f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ok1 f seed S lo hi geom
end uARP
namespace uARQ
def ul5:=uhs.ul5 uhs.uAhU
def ukn:=uhs.ukn uhs.uAhU
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ok2.price,uhs.ok2.degree,uhs.ok2.height⟩
theorem uqv {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:(2471:ℚ)/1000<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=103/40)
  (geom:wqR f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ok2 f seed S lo hi geom
end uARQ
namespace uARR
def ul5:=uhs.ul5 uhs.uAhV
def ukn:=uhs.ukn uhs.uAhV
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ok3.price,uhs.ok3.degree,uhs.ok3.height⟩
theorem uqv {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:(103:ℚ)/40<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=1341/500)
  (geom:wqR f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ok3 f seed S lo hi geom
end uARR
namespace uARS
def ul5:=uhs.ul5 uhs.uAhW
def ukn:=uhs.ukn uhs.uAhW
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ok4.price,uhs.ok4.degree,uhs.ok4.height⟩
theorem uqv {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:(1341:ℚ)/500<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=2791/1000)
  (geom:wqR f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ok4 f seed S lo hi geom
end uARS
namespace uART
noncomputable def ul5:=uhs.ul5 uhs.uAhX
noncomputable def ukn:=uhs.ukn uhs.uAhX
theorem usY:
  max (ukn:ℚ) (urM.uhQ 1 ul5 ukn)<=0x4563918244f40000/\
  ul5<=99950/\ukn<2^192:=
 ⟨uhs.ok5.price,uhs.ok5.degree,uhs.ok5.height⟩
theorem uqv {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (S:Finset I) (lo:(2791:ℚ)/1000<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=29/10)
  (geom:wqR f.k S ((f.WF:ℚ)/wY)):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<=ul5/\
   (∀ j a,((R.coeff j).coeff a).natDegree<=ukn)/\
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree<=wY->A<=U.card->
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0->
    triEval R z P=0:=by
 exact uhs.uqv _ uhs.ok5 f seed S lo hi geom
end uART
theorem u4h {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (fits:Finset I) (lo:(1136:ℚ)/500<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<=29/10)
  (geom:wqR f.k fits ((f.WF:ℚ)/wY))
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (many: ∀ z∈S,A<=(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x4563918244f40000:=by
 rcases le_total ((f.WF:ℚ)/wY) (237/100) with cut0 | cut0
 ·exact uhs.u4h _ uhs.ok0 f seed fits lo cut0 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (2471/1000) with cut1 | cut1
 ·exact uhs.u4h _ uhs.ok1 f seed fits cut0 cut1 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (103/40) with cut2 | cut2
 ·exact uhs.u4h _ uhs.ok2 f seed fits cut1 cut2 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (1341/500) with cut3 | cut3
 ·exact uhs.u4h _ uhs.ok3 f seed fits cut2 cut3 geom S P Az deg many matchP onF nonzero bad
 rcases le_total ((f.WF:ℚ)/wY) (2791/1000) with cut4 | cut4
 ·exact uhs.u4h _ uhs.ok4 f seed fits cut3 cut4 geom S P Az deg many matchP onF nonzero bad
 exact uhs.u4h _ uhs.ok5 f seed fits cut4 hi geom S P Az deg many matchP onF nonzero bad
end ProximityPrize.SubmissionBinaryLower.uje
end
