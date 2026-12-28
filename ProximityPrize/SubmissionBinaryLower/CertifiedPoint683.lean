import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
set_option linter.all false
set_option Elab.async false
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
private lemma t3_sub_add_le1 (K0 rB k0 rr0 d : ℕ) (hrem : 2*K0-rB ≤ 2*k0-rr0) (hd : d+1 ≤ 2*K0-rB) :
    (2*K0-1-rB-d) + ((2*k0-rr0)-(2*K0-rB)) ≤ 2*k0-1-rr0-d := by omega
private lemma t3_sub_add_le2 (K0 rB k0 rr0 d : ℕ) (hrem : 2*K0-rB ≤ 2*k0-rr0) (hd : d+2 ≤ 2*K0-rB) :
    (2*K0-2-rB-d) + ((2*k0-rr0)-(2*K0-rB)) ≤ 2*k0-2-rr0-d := by omega
private lemma t3_sub_add_le0 (K0 rB k0 rr0 : ℕ) (hrem : 2*K0-rB ≤ 2*k0-rr0) (hd : 2 ≤ 2*K0-rB) :
    (2*K0-2-rB) + ((2*k0-rr0)-(2*K0-rB)) ≤ 2*k0-2-rr0 := by omega
private lemma t3_sub_add_eq1 (K0 rB k0 rr0 : ℕ) (hrem : 2*K0-rB ≤ 2*k0-rr0) (hd : 1 ≤ 2*K0-rB) :
    (2*K0-1-rB) + ((2*k0-rr0)-(2*K0-rB)) = 2*k0-1-rr0 := by omega
private lemma t3_sub_add_eq2 (K0 rB k0 rr0 : ℕ) (hrem : 2*K0-rB ≤ 2*k0-rr0) (hd : 2 ≤ 2*K0-rB) :
    (2*K0-2-rB) + ((2*k0-rr0)-(2*K0-rB)) = 2*k0-2-rr0 := by omega
private lemma t3_sub_le_sub1 (a b d : ℕ) (h : a ≤ b) : a-1-d ≤ b-1-d := by omega
private lemma t3_sub_le_sub2 (a b d : ℕ) (h : a ≤ b) : a-2-d ≤ b-2-d := by omega
private lemma t3_sub_eq1 (K0 rB k0 rr0 : ℕ) (hrem : 2*K0-rB ≤ 2*k0-rr0) (hp0 : (2*k0-rr0)-(2*K0-rB) = 0) :
    2*k0-1-rr0 = 2*K0-1-rB := by omega
private lemma t3_sub_eq2 (K0 rB k0 rr0 : ℕ) (hrem : 2*K0-rB ≤ 2*k0-rr0) (hp0 : (2*k0-rr0)-(2*K0-rB) = 0) :
    2*k0-2-rr0 = 2*K0-2-rB := by omega
private lemma t3_ite_mul (P : Prop) [Decidable P] (a b : ℚ) :
    (if P then a else 0) * b = if P then a * b else 0 := by split <;> simp
private lemma t3_sub_eq_aux (un N uZ lin mDen w8 cD vx vq cgD : ℚ)
    (hN : N ≠ 0) (hm : mDen ≠ 0) (hc : cD ≠ 0) (hcg : cgD ≠ 0) (hw : w8 ≠ 0) (hu : uZ = cD * cgD) :
    (un * N * uZ + lin * mDen) / (N * mDen * uZ) - vx * (vq / (N * mDen * (w8 * cD) * cD)) =
    ((un * N * uZ + lin * mDen) * (w8 * cD) - vx * vq * cgD) / (N * mDen * (w8 * cD) * uZ) := by
  subst hu; field_simp
theorem uBc1 (c:T3Cert) (hchk:uAD6 c=true)
  (cVal cgVal:ℚ)
  (hlo:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)≤cVal)
  (hhi:cVal≤(c.cHiNum:ℚ)/(c.cHiDen:ℚ))
  (hcg_lo:(c.dg:ℚ)≤cgVal)
  (hcg_hi:cgVal≤max (c.dg:ℚ) (cVal-((max (2+(c.d2-c.dg)) (1+(c.d1-c.dg)):ℕ):ℚ)+2/(wY:ℚ)))
  (Az:Finset Idx) (hAz:A≤Az.card)
  (k rr:Idx→ℕ) (hrr_le: ∀ i,rr i≤2*k i)
  (hg:(∑ i∈Az,(rr i:ℚ))≤cgVal*(wY:ℚ))
  (hh1:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))≤(cVal-1-cgVal)*(wY:ℚ)+1)
  (hh2:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))≤(cVal-2-cgVal)*(wY:ℚ)+2)
  (hlcg:(∑ i:Idx,((ul8.charge c.d2 c.dg c.d1 (rr i):ℕ):ℚ))≤(cgVal-(c.dg:ℚ))*(wY:ℚ))
  (hlch1:(∑ i:Idx,((2*k i-1-rr i-(c.d1-c.dg):ℕ):ℚ)) ≤
   (cVal-1-cgVal-((c.d1-c.dg:ℕ):ℚ))*(wY:ℚ)+1)
  (hlch2:(∑ i:Idx,((2*k i-2-rr i-(c.d2-c.dg):ℕ):ℚ)) ≤
   (cVal-2-cgVal-((c.d2-c.dg:ℕ):ℚ))*(wY:ℚ)+2)
  (hrh:1≤c.d1-c.dg∧2≤c.d2-c.dg →
   (∑ i:Idx,(ug0 (c.d1-c.dg) (2*k i-1-rr i) (c.d2-c.dg) (2*k i-2-rr i):ℚ)) ≤
    (((c.d2-c.dg:ℕ):ℚ)*(cVal-1-cgVal)+((c.d1-c.dg:ℕ):ℚ)*(cVal-2-cgVal) -
     ((c.d1-c.dg:ℕ):ℚ)*((c.d2-c.dg:ℕ):ℚ))*(wY:ℚ) +
     (((c.d2-c.dg:ℕ):ℚ)+2*((c.d1-c.dg:ℕ):ℚ)))
  (hrf0:c.hasDStar=true →
   let dStarEff:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
   (∑ i:Idx,(uja c.mode c.dg dStarEff (k i) (rr i):ℚ)) ≤
    ((c.dg:ℚ)*(cVal-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ))
  (hh11:c.mode=2 →
   (∑ i:Idx,((2*k i-2-rr i:ℕ):ℚ))≤(cVal-4-cgVal)*(wY:ℚ)+1):
  (c.m=0→False) ∧
  (0<c.m →
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 2 c.m c.s cVal-(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ) ∧
   checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true):=by
 unfold uAD6 at hchk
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
 by_cases h3b:(c.hasDStar && (if c.mode == 3 then c.dStar≤1 else c.dStar == 0))=true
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
 have hun_nn:0≤c.unNum:=by
  by_contra hlt;push Not at hlt;exact h7 (decide_eq_true hlt)
 have hun_toNat:(c.unNum.toNat:ℤ)=c.unNum:=Int.toNat_of_nonneg hun_nn
 have hcLoD:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by clear * - h;omega] at h1
 have hcHiD:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by clear * - h;omega] at h1
 have hdg_pos:0<c.dg:=by by_contra h;simp[show c.dg=0 by clear * - h;omega] at h1
 have hdg1:c.dg≤c.d1:=by by_contra h;simp[show c.dg>c.d1 by clear * - h;omega] at h1
 have hdg2:c.dg≤c.d2:=by by_contra h;simp[show c.dg>c.d2 by clear * - h;omega] at h1
 have hdg_even:2*(c.dg/2)=c.dg:=by
  have:c.dg % 2=0:=by by_contra hne;simp[hne] at h3
  clear * - this;omega
 have hds_pos:c.hasDStar=true→0<(if c.mode == 3 then c.dStar-1 else c.dStar):=by
  intro hds
  by_cases hm3:c.mode=3
  ·have hgt1: ¬ (c.dStar≤1):=by intro hle;simp[hds,hm3,hle] at h3b
   simp only[hm3,beq_self_eq_true, ↓reduceIte];clear * - hgt1;omega
  ·have hm3b:(c.mode == 3)=false:=beq_false_of_ne hm3
   have hne0:c.dStar≠0:=by intro h0;simp[hds,hm3b,h0] at h3b
   simp only[hm3b,Bool.false_eq_true, ↓reduceIte];clear * - hne0;omega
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
  ·have:0<c.m:=Nat.pos_of_ne_zero (fun h=> by simp[h] at hm0);positivity
 have hmDenQ:(0:ℚ)<(mDen:ℚ):=by exact_mod_cast hmDen_pos
 have hNQ:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have hwYQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have hcardIdx:(Fintype.card Idx:ℚ)=(N:ℚ):=
  congrArg (fun n:ℕ=>(n:ℚ)) (show Fintype.card Idx=N from BinaryIRSProfile.card_index)
 have hds_even:c.mode=3→2*(dStarEff/2)=dStarEff:=by
  intro hm3
  have hmod:(c.dStar-1) % 2=0:=by by_contra hne;simp[hm3,hne] at h4
  have hde:dStarEff=c.dStar-1:=by dsimp[dStarEff];simp[hm3]
  clear * - hmod hde;omega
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
    (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)) ≤
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℚ) +
   (c.vlch1:ℚ)*((2*k0-1-rr0-dh1:ℕ):ℚ) +
   (c.vlch2:ℚ)*((2*k0-2-rr0-dh2:ℕ):ℚ) +
   (if 1≤dh1∧2≤dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0) +
   (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff k0 rr0:ℚ) else 0) +
   (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0):=by as_aux_lemma =>
  intro k0 hk0 rr0 hrr0
  set rkN:ℕ:=rkDiffNat 2 c.m c.s k0
  set h1:ℕ:=c.ua-(c.vg*rr0+c.vh1*(2*k0-1-rr0)+c.vh2*(2*k0-2-rr0))
  set baseSub:ℕ:=
   c.vlcg*(ul8.charge c.d2 c.dg c.d1 (rr0)) +
   c.vlch1*(2*k0-1-rr0-dh1) +
   c.vlch2*(2*k0-2-rr0-dh2) +
   (if decide (1≤dh1∧2≤dh2) && (c.vrh != 0) then
    c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0) +
   (if (c.mode == 2) && (c.vh11 != 0) then c.vh11*(2*k0-2-rr0) else 0)
  set subTot:ℕ:=
   c.vlcg*(ul8.charge c.d2 c.dg c.d1 (rr0)) +
   c.vlch1*(2*k0-1-rr0-dh1) +
   c.vlch2*(2*k0-2-rr0-dh2) +
   (if 1≤dh1∧2≤dh2 then c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0) +
   (if c.hasDStar=true then c.vrf0*uja c.mode c.dg dStarEff k0 rr0 else 0) +
   (if c.mode=2 then c.vh11*(2*k0-2-rr0) else 0)
  have hbase_eq:baseSub+(if c.hasDStar=true then c.vrf0*uja c.mode c.dg dStarEff k0 rr0 else 0)=subTot:=by
   dsimp only[baseSub,subTot]
   have hrh_eq:(if decide (1≤dh1∧2≤dh2) && (c.vrh != 0) then
      c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0) =
     (if 1≤dh1∧2≤dh2 then c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0):=by
    by_cases hp:1≤dh1∧2≤dh2
    ·by_cases hv:c.vrh=0<;>simp[hp,hv]
    ·simp[hp]
   have hh11_eq:(if (c.mode == 2) && (c.vh11 != 0) then c.vh11*(2*k0-2-rr0) else 0) =
     (if c.mode=2 then c.vh11*(2*k0-2-rr0) else 0):=by
    by_cases hp:c.mode=2
    ·by_cases hv:c.vh11=0<;>simp[hp,hv]
    ·simp[hp]
   rw[hrh_eq,hh11_eq]; ac_rfl
  have hNat:c.vx*rkN+h1*mDenNat≤c.unNum.toNat+subTot*mDenNat:=by
   have hk_ok:=(uARf _ _).mp hpt k0 (by clear * - hk0;omega)
   set h1U:ℕ:=c.ua-max (min c.vg c.vh1*(2*k0-1)) (min c.vg (c.vh1+c.vh2)*(2*k0-2))
   by_cases hU:Nat.ble (c.vx*rkN+h1U*mDenNat) c.unNum.toNat=true
   ·have hleU:c.vx*rkN+h1U*mDenNat≤c.unNum.toNat:=Nat.ble_eq.mp hU
    have hh1_le:h1≤h1U:=uCNK c.ua c.vg c.vh1 c.vh2 k0 rr0 hrr0
    have hm:=Nat.mul_le_mul_right mDenNat hh1_le
    clear * - hleU hm;omega
   ·rw[if_neg hU] at hk_ok
    have hrr_ok:=(uARf _ _).mp hk_ok rr0 (by clear * - hrr0;omega)
    by_cases hB:Nat.ble (c.vx*rkN+h1*mDenNat) (c.unNum.toNat+baseSub*mDenNat)=true
    ·have hleB:c.vx*rkN+h1*mDenNat≤c.unNum.toNat+baseSub*mDenNat:=Nat.ble_eq.mp hB
     have hsub_le:baseSub≤subTot:=by clear * - hbase_eq;omega
     have hm:=Nat.mul_le_mul_right mDenNat hsub_le
     clear * - hleB hm;omega
    ·simp only[← Bool.and_eq_true] at hrr_ok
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
       rw[← hbase_eq,if_pos hds]
      rwa [htot_eq] at hleR
     ·rw[if_neg hRf] at hrr_ok;cases hrr_ok
  have hZ:((c.vx:ℤ)*ujd 2 c.m c.s k0 +
    (max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(rr0:ℤ) -
      (c.vh1:ℤ)*((2*k0-1-rr0:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-rr0:ℕ):ℤ)) -
     (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℤ) -
     (c.vlch1:ℤ)*((2*k0-1-rr0-dh1:ℕ):ℤ) -
     (c.vlch2:ℤ)*((2*k0-2-rr0-dh2:ℕ):ℤ) -
     (if 1≤dh1∧2≤dh2 then (c.vrh:ℤ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℤ) else 0) -
     (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg dStarEff k0 rr0:ℤ) else 0) -
     (if c.mode=2 then (c.vh11:ℤ)*((2*k0-2-rr0:ℕ):ℤ) else 0))*mDen:ℚ) ≤
    (c.unNum:ℚ):=by
   have hNatZ:(c.vx:ℤ)*(rkN:ℤ)+(h1:ℤ)*mDen≤c.unNum+(subTot:ℤ)*mDen:=by
    have h':((c.vx*rkN+h1*mDenNat:ℕ):ℤ)≤((c.unNum.toNat+subTot*mDenNat:ℕ):ℤ):=by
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
     (if 1≤dh1∧2≤dh2 then (c.vrh:ℤ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℤ) else 0) +
     (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg dStarEff k0 rr0:ℤ) else 0) +
     (if c.mode=2 then (c.vh11:ℤ)*((2*k0-2-rr0:ℕ):ℤ) else 0):=by
    simp only[subTot,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero]
   have hb':(c.vx:ℤ)*ujd 2 c.m c.s k0 +
     (max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(rr0:ℤ) -
       (c.vh1:ℤ)*((2*k0-1-rr0:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-rr0:ℕ):ℤ)) -
      (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℤ) -
      (c.vlch1:ℤ)*((2*k0-1-rr0-dh1:ℕ):ℤ) -
      (c.vlch2:ℤ)*((2*k0-2-rr0-dh2:ℕ):ℤ) -
      (if 1≤dh1∧2≤dh2 then (c.vrh:ℤ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℤ) else 0) -
      (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg dStarEff k0 rr0:ℤ) else 0) -
      (if c.mode=2 then (c.vh11:ℤ)*((2*k0-2-rr0:ℕ):ℤ) else 0))*mDen≤c.unNum:=by
    rw[hrkZ,hh1Z,hsubZ] at hNatZ
    linarith only[hNatZ]
   exact_mod_cast hb'
  push_cast [Int.cast_max, Int.cast_ite] at hZ
  have hQ:(c.vx:ℚ)*(ujd 2 c.m c.s k0:ℚ) +
    (max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
      (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)) -
     (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℚ) -
     (c.vlch1:ℚ)*((2*k0-1-rr0-dh1:ℕ):ℚ) -
     (c.vlch2:ℚ)*((2*k0-2-rr0-dh2:ℕ):ℚ) -
     (if 1≤dh1∧2≤dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0) -
     (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff k0 rr0:ℚ) else 0) -
     (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0))*(mDen:ℚ) ≤
    (c.unNum:ℚ):=by
   exact hZ
  rw[← hrk_eq k0]
  have hdiv:=div_le_div_of_nonneg_right hQ hmDenQ.le
  rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
  linarith only[hdiv]
 have hslA:(c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)) ≤
   2*(c.vlch1:ℚ)+2*(c.vlch2:ℚ) +
   (if 1≤dh1∧2≤dh2 then 2*((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ) else 0) +
   (if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ) else 0) +
   (if c.mode=2 then 2*(c.vh11:ℚ) else 0):=by as_aux_lemma =>
  have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ) ≤
    ((2*(c.vlch1:ℤ)+2*(c.vlch2:ℤ) +
     (if 1≤dh1∧2≤dh2 then 2*((dh1:ℤ)+(dh2:ℤ))*(c.vrh:ℤ) else 0) +
     (if c.hasDStar=true then 2*(c.dg:ℤ)*(c.vrf0:ℤ) else 0) +
     (if c.mode=2 then 2*(c.vh11:ℤ) else 0))*mDen:ℚ):=by
   exact_mod_cast (by simpa [dh1,dh2,decide_eq_true_eq,beq_iff_eq] using decide_eq_true_eq.mp hslopeA)
  push_cast [Int.cast_ite] at hZ
  have hdiv:=div_le_div_of_nonneg_right (show (c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ)) ≤
    (2*(c.vlch1:ℚ)+2*(c.vlch2:ℚ) +
     (if 1≤dh1∧2≤dh2 then 2*((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ) else 0) +
     (if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ) else 0) +
     (if c.mode=2 then 2*(c.vh11:ℚ) else 0))*(mDen:ℚ) by exact hZ) hmDenQ.le
  rw[mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
  have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
    (c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)):=by
   rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,hrk_eq K0,hrk_eq (K0-1),← mul_sub]
  rwa [h3] at hdiv
 have hslB:(c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)) ≤
   2*(c.vlcg:ℚ) +
   (if c.hasDStar=true then 2*((c.dg:ℚ)+(dStarEff:ℚ))*(c.vrf0:ℚ) else 0):=by as_aux_lemma =>
  have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ) ≤
    ((2*(c.vlcg:ℤ) +
     (if c.hasDStar=true then 2*((c.dg:ℤ)+(dStarEff:ℤ))*(c.vrf0:ℤ) else 0))*mDen:ℚ):=by
   exact_mod_cast (by simpa [dStarEff,decide_eq_true_eq] using decide_eq_true_eq.mp hslopeB)
  push_cast [Int.cast_ite] at hZ
  have hdiv:=div_le_div_of_nonneg_right (show (c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ)) ≤
    (2*(c.vlcg:ℚ)+(if c.hasDStar=true then 2*((c.dg:ℚ)+(dStarEff:ℚ))*(c.vrf0:ℚ) else 0))*(mDen:ℚ) by
   exact hZ) hmDenQ.le
  rw[mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
  have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
    (c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)):=by
   rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,hrk_eq K0,hrk_eq (K0-1),← mul_sub]
  rwa [h3] at hdiv
 have hpt_all: ∀ (k0 rr0:ℕ) (hrr0:rr0≤2*k0) (α:ℚ),(α=0∨α=1) →
   (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0+(c.ua:ℚ)*α ≤
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vg:ℚ)*(α*(rr0:ℚ))+(c.vh1:ℚ)*(α*((2*k0-1-rr0:ℕ):ℚ))+(c.vh2:ℚ)*(α*((2*k0-2-rr0:ℕ):ℚ)) +
   (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℚ) +
   (c.vlch1:ℚ)*((2*k0-1-rr0-dh1:ℕ):ℚ) +
   (c.vlch2:ℚ)*((2*k0-2-rr0-dh2:ℕ):ℚ) +
   (if 1≤dh1∧2≤dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0) +
   (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff k0 rr0:ℚ) else 0) +
   (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0):=by as_aux_lemma =>
  intro k0 rr0 hrr0 α hα
  have hα_max:(c.ua:ℚ)*α-(c.vg:ℚ)*(α*(rr0:ℚ)) -
    (c.vh1:ℚ)*(α*((2*k0-1-rr0:ℕ):ℚ))-(c.vh2:ℚ)*(α*((2*k0-2-rr0:ℕ):ℚ)) ≤
    max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
     (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)):=by
   rcases hα with rfl | rfl
   ·simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   ·simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0≤K0
  ·linarith only[hα_max,hpt_le k0 hk0 rr0 hrr0]
  ·have hgt:K0≤k0:=by clear * - hk0;omega
   set M:ℕ:=max (dh1+1) (dh2+2)
   have hdgM:c.dg+M≤2*K0:=by dsimp[M,K0,dh1,dh2];clear * - hdg1 hdg2;omega
   set rB:ℕ:=
    if rr0≤c.dg then rr0
    else if 2*k0-rr0≤M then 2*K0-(2*k0-rr0)
    else min rr0 (2*K0-M)
   have hrB_le:rB≤2*K0:=by dsimp[rB];clear * - hdgM hgt hrr0;split_ifs<;>omega
   have hrB_le_rr:rB≤rr0:=by dsimp[rB];clear * - hdgM hgt hrr0;split_ifs<;>omega
   have hrem_le:2*K0-rB≤2*k0-rr0:=by dsimp[rB];clear * - hdgM hgt hrr0;split_ifs<;>omega
   set q:ℕ:=rr0-rB
   set p:ℕ:=(2*k0-rr0)-(2*K0-rB)
   have hpq:p+q=2*(k0-K0):=by clear * - hrB_le hrB_le_rr hrem_le hgt hrr0;omega
   have hp_hinge:0<p→M≤2*K0-rB:=by dsimp[p,rB];clear * - hdgM hgt hrr0;split_ifs<;>omega
   have hq_hinge:0<q→c.dg≤rB:=by dsimp[q,rB];clear * - hdgM hgt hrr0;split_ifs<;>omega
   have hbase:=hpt_le K0 le_rfl rB hrB_le
   have hmax_mono:max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
      (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)) ≤
     max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rB:ℚ) -
      (c.vh1:ℚ)*((2*K0-1-rB:ℕ):ℚ)-(c.vh2:ℚ)*((2*K0-2-rB:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:(rB:ℚ)≤(rr0:ℚ):=by exact_mod_cast hrB_le_rr
    have h2:((2*K0-1-rB:ℕ):ℚ)≤((2*k0-1-rr0:ℕ):ℚ):=by exact_mod_cast (by clear * - hrem_le;omega:2*K0-1-rB≤2*k0-1-rr0)
    have h3:((2*K0-2-rB:ℕ):ℚ)≤((2*k0-2-rr0:ℕ):ℚ):=by exact_mod_cast (by clear * - hrem_le;omega:2*K0-2-rB≤2*k0-2-rr0)
    have hm1:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)≤(c.vg:ℚ) by positivity)
    have hm2:=mul_le_mul_of_nonneg_left h2 (show (0:ℚ)≤(c.vh1:ℚ) by positivity)
    have hm3:=mul_le_mul_of_nonneg_left h3 (show (0:ℚ)≤(c.vh2:ℚ) by positivity)
    linarith only[hm1,hm2,hm3]
   have htail_rk:=uAkw 2 c.m c.s K0 k0 (by dsimp[K0];clear * - hdg1 hdg2;omega) hgt
   have hstep_split:((k0-K0:ℕ):ℚ)=(p:ℚ)/2+(q:ℚ)/2:=by
    have:(p:ℚ)+(q:ℚ)=2*((k0-K0:ℕ):ℚ):=by exact_mod_cast hpq
    linarith only[this]
   have hlcg_g:(ul8.charge c.d2 c.dg c.d1 rB:ℚ)+(q:ℚ) ≤
     (ul8.charge c.d2 c.dg c.d1 rr0:ℚ):=by
    exact_mod_cast ul8.uArc c.d2 c.dg c.d1 rB rr0 q hrB_le_rr rfl hq_hinge
   have hlch1_g:((2*K0-1-rB-dh1:ℕ):ℚ)+(p:ℚ)≤((2*k0-1-rr0-dh1:ℕ):ℚ):=by
    by_cases hp0:p=0
    ·rw[hp0,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*K0) 1 rB,Nat.sub_right_comm (2*k0) 1 rr0];exact t3_sub_le_sub1 _ _ dh1 hrem_le)
    ·have hM_rB:=hp_hinge (Nat.pos_of_ne_zero hp0)
     exact_mod_cast t3_sub_add_le1 K0 rB k0 rr0 dh1 hrem_le ((le_max_left _ _).trans hM_rB)
   have hlch2_g:((2*K0-2-rB-dh2:ℕ):ℚ)+(p:ℚ)≤((2*k0-2-rr0-dh2:ℕ):ℚ):=by
    by_cases hp0:p=0
    ·rw[hp0,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*K0) 2 rB,Nat.sub_right_comm (2*k0) 2 rr0];exact t3_sub_le_sub2 _ _ dh2 hrem_le)
    ·have hM_rB:=hp_hinge (Nat.pos_of_ne_zero hp0)
     exact_mod_cast t3_sub_add_le2 K0 rB k0 rr0 dh2 hrem_le ((le_max_right _ _).trans hM_rB)
   have hh11_g:((2*K0-2-rB:ℕ):ℚ)+(p:ℚ)≤((2*k0-2-rr0:ℕ):ℚ):=by
    by_cases hp0:p=0
    ·rw[hp0,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*K0) 2 rB,Nat.sub_right_comm (2*k0) 2 rr0];exact Nat.sub_le_sub_right hrem_le 2)
    ·have hM_rB:=hp_hinge (Nat.pos_of_ne_zero hp0)
     exact_mod_cast t3_sub_add_le0 K0 rB k0 rr0 hrem_le ((Nat.le_add_left 2 dh2).trans ((le_max_right _ _).trans hM_rB))
   have hrh_g:(if 1≤dh1∧2≤dh2 then
     (c.vrh:ℚ)*(ug0 dh1 (2*K0-1-rB) dh2 (2*K0-2-rB):ℚ) +
     ((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0) ≤
     (if 1≤dh1∧2≤dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0):=by
    split_ifs with hr
    ·by_cases hp0:p=0
     ·have h1:2*k0-1-rr0=2*K0-1-rB:=t3_sub_eq1 K0 rB k0 rr0 hrem_le hp0
      have h2:2*k0-2-rr0=2*K0-2-rB:=t3_sub_eq2 K0 rB k0 rr0 hrem_le hp0
      rw[hp0,h1,h2,Nat.cast_zero,mul_zero,add_zero]
     ·have hM_rB:=hp_hinge (Nat.pos_of_ne_zero hp0)
      have hre:ug0 dh1 (2*K0-1-rB) dh2 (2*K0-2-rB)+(dh1+dh2)*p ≤
        ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):=by
       unfold ug0
       have hd1ne:dh1≠0:=Nat.ne_of_gt hr.1
       have hd2ne:dh2≠0:=Nat.ne_of_gt (lt_of_lt_of_le (by decide) hr.2)
       simp only[hd1ne,hd2ne, ↓reduceIte]
       have hM1 : dh1 + 1 ≤ 2*K0 - rB := (le_max_left _ _).trans hM_rB
       have hM2 : dh2 + 2 ≤ 2*K0 - rB := (le_max_right _ _).trans hM_rB
       have hd1_leK:dh1≤2*K0-1-rB:=by rw[Nat.sub_right_comm];exact Nat.le_sub_of_add_le hM1
       have hd2_leK:dh2≤2*K0-2-rB:=by rw[Nat.sub_right_comm];exact Nat.le_sub_of_add_le hM2
       have hp1:(2*K0-1-rB)+p=2*k0-1-rr0:=t3_sub_add_eq1 K0 rB k0 rr0 hrem_le ((Nat.le_add_left 1 dh1).trans hM1)
       have hp2:(2*K0-2-rB)+p=2*k0-2-rr0:=t3_sub_add_eq2 K0 rB k0 rr0 hrem_le ((Nat.le_add_left 2 dh2).trans hM2)
       have hd1_lek:dh1≤2*k0-1-rr0:=hp1 ▸ hd1_leK.trans (Nat.le_add_right _ _)
       have hd2_lek:dh2≤2*k0-2-rr0:=hp2 ▸ hd2_leK.trans (Nat.le_add_right _ _)
       have hza:dh1-(2*K0-1-rB)=0:=Nat.sub_eq_zero_of_le hd1_leK
       have hzb:dh2-(2*K0-2-rB)=0:=Nat.sub_eq_zero_of_le hd2_leK
       have hzc:dh1-(2*k0-1-rr0)=0:=Nat.sub_eq_zero_of_le hd1_lek
       have hzd:dh2-(2*k0-2-rr0)=0:=Nat.sub_eq_zero_of_le hd2_lek
       rw[hza,hzb,hzc,hzd,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
       have hle1:dh1*dh2≤dh2*(2*K0-1-rB)+dh1*(2*K0-2-rB):=
        (Nat.mul_le_mul_left dh1 hd2_leK).trans (Nat.le_add_left _ _)
       have hle2:dh1*dh2≤dh2*(2*k0-1-rr0)+dh1*(2*k0-2-rr0):=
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
        ((dh1:ℚ)+(dh2:ℚ))*(p:ℚ) ≤
        (ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ):=by exact_mod_cast hre
      have hmul:=mul_le_mul_of_nonneg_left hreQ (show (0:ℚ)≤(c.vrh:ℚ) by positivity)
      linarith only[hmul]
    ·exact le_rfl
   have hrf0_g:(if c.hasDStar=true then
     (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff K0 rB:ℚ) +
     ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(dStarEff:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0) ≤
     (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff k0 rr0:ℚ) else 0):=by
    split_ifs with hds
    ·have hK_ds:dStarEff+3≤K0:=by dsimp[K0,dStarEff];rw[if_pos hds];clear * - hds;split_ifs<;>omega
     have h1:=uAXg c.mode c.dg dStarEff K0 rB hdg_pos (hds_pos hds) hdg_even hds_even hK_ds
     have h2:=uAXg c.mode c.dg dStarEff k0 rr0 hdg_pos (hds_pos hds) hdg_even hds_even (by clear * - hgt hK_ds;omega)
     rw[h1,h2]
     have hle1:dStarEff*c.dg≤2*c.dg*K0+dStarEff*rB:=by nlinarith only[hK_ds]
     have hle2:dStarEff*c.dg≤2*c.dg*k0+dStarEff*rr0:=by nlinarith only[hK_ds,hgt]
     have heq:(2*c.dg*K0+dStarEff*rB-dStarEff*c.dg) +
       (c.dg*p+(c.dg+dStarEff)*q)=2*c.dg*k0+dStarEff*rr0-dStarEff*c.dg:=by
      zify [hle1,hle2]
      have hqZ:(q:ℤ)=(rr0:ℤ)-(rB:ℤ):=by clear * - hrB_le_rr;omega
      have hpqZ:(p:ℤ)+(q:ℤ)=2*((k0:ℤ)-(K0:ℤ)):=by clear * - hpq hgt;omega
      linear_combination (c.dg:ℤ)*hpqZ+(dStarEff:ℤ)*hqZ
     have heqQ:((2*c.dg*K0+dStarEff*rB-dStarEff*c.dg:ℕ):ℚ) +
       ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(dStarEff:ℚ))*(q:ℚ)) =
       ((2*c.dg*k0+dStarEff*rr0-dStarEff*c.dg:ℕ):ℚ):=by exact_mod_cast heq
     have hmul:=congrArg ((c.vrf0:ℚ) * ·) heqQ
     linarith only[hmul]
    ·exact le_rfl
   have hp_nn:(0:ℚ)≤(p:ℚ)/2:=by positivity
   have hq_nn:(0:ℚ)≤(q:ℚ)/2:=by positivity
   have hvx_nn:(0:ℚ)≤(c.vx:ℚ):=by positivity
   have hcomb_sl:(c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1))*((k0-K0:ℕ):ℚ) ≤
     (c.vlcg:ℚ)*(q:ℚ)+(c.vlch1:ℚ)*(p:ℚ)+(c.vlch2:ℚ)*(p:ℚ) +
     (if 1≤dh1∧2≤dh2 then ((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0) +
     (if c.hasDStar=true then ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(dStarEff:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*(p:ℚ) else 0):=by
    rw[hstep_split]
    have hA:=mul_le_mul_of_nonneg_right hslA hp_nn
    have hB:=mul_le_mul_of_nonneg_right hslB hq_nn
    simp only[add_mul,t3_ite_mul] at hA hB
    have hds_add : (if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ)*((p:ℚ)/2) else 0) +
      (if c.hasDStar=true then 2*((c.dg:ℚ)+(dStarEff:ℚ))*(c.vrf0:ℚ)*((q:ℚ)/2) else 0) =
      (if c.hasDStar=true then ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(dStarEff:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0) := by
     split_ifs <;> ring
    have hrh_eq : (if 1≤dh1∧2≤dh2 then 2*((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*((p:ℚ)/2) else 0) =
      (if 1≤dh1∧2≤dh2 then ((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0) := by
     split_ifs <;> ring
    have hm2_eq : (if c.mode=2 then 2*(c.vh11:ℚ)*((p:ℚ)/2) else 0) =
      (if c.mode=2 then (c.vh11:ℚ)*(p:ℚ) else 0) := by
     split_ifs <;> ring
    linarith only[hA,hB,hds_add,hrh_eq,hm2_eq]
   have hrk_mul:=mul_le_mul_of_nonneg_left htail_rk hvx_nn
   have h1:=mul_le_mul_of_nonneg_left hlcg_g (show (0:ℚ)≤(c.vlcg:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left hlch1_g (show (0:ℚ)≤(c.vlch1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left hlch2_g (show (0:ℚ)≤(c.vlch2:ℚ) by positivity)
   have h4:(if c.mode=2 then (c.vh11:ℚ)*((2*K0-2-rB:ℕ):ℚ)+(c.vh11:ℚ)*(p:ℚ) else 0) ≤
     (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0):=by
    split_ifs
    ·have:=mul_le_mul_of_nonneg_left hh11_g (show (0:ℚ)≤(c.vh11:ℚ) by positivity);linarith only[this]
    ·exact le_rfl
   have ite_sum (P:Prop) [Decidable P] (a b:ℚ) :
     (if P then a+b else 0) = (if P then a else 0)+(if P then b else 0):=by
    split <;> simp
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
  (if 1≤dh1∧2≤dh2 then
   (c.vrh:ℚ)*((((dh2:ℚ)*(x-1-y)+(dh1:ℚ)*(x-2-y)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ) +
    ((dh2:ℚ)+2*(dh1:ℚ)))/(N:ℚ)) else 0) +
  (if c.hasDStar=true then
   (c.vrf0:ℚ)*((((c.dg:ℚ)*(x-(dStarEff:ℚ))+(dStarEff:ℚ)*y)*(wY:ℚ))/(N:ℚ)) else 0) +
  (if c.mode=2 then (c.vh11:ℚ)*(((x-4-y)*(wY:ℚ)+1)/(N:ℚ)) else 0)
 have hsum_all:(c.vx:ℚ)*((∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ))≤L cVal cgVal:=by as_aux_lemma =>
  have hpt_i: ∀ i:Idx,
    (c.vx:ℚ)*rankDiffQ 2 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0) ≤
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vg:ℚ)*((if i∈Az then (1:ℚ) else 0)*(rr i:ℚ)) +
    (c.vh1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1-rr i:ℕ):ℚ)) +
    (c.vh2:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-2-rr i:ℕ):ℚ)) +
    (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr i):ℕ):ℚ) +
    (c.vlch1:ℚ)*((2*k i-1-rr i-dh1:ℕ):ℚ) +
    (c.vlch2:ℚ)*((2*k i-2-rr i-dh2:ℕ):ℚ) +
    (if 1≤dh1∧2≤dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k i-1-rr i) dh2 (2*k i-2-rr i):ℚ) else 0) +
    (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff (k i) (rr i):ℚ) else 0) +
    (if c.mode=2 then (c.vh11:ℚ)*((2*k i-2-rr i:ℕ):ℚ) else 0):=
   fun i=> hpt_all (k i) (rr i) (hrr_le i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have hsum:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=> hpt_i i
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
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
  have hAzQ:(A:ℚ)≤(Az.card:ℚ):=by exact_mod_cast hAz
  have hrh_s:(∑ i:Idx,if 1≤dh1∧2≤dh2 then
     (c.vrh:ℚ)*(ug0 dh1 (2*k i-1-rr i) dh2 (2*k i-2-rr i):ℚ) else 0) ≤
    (if 1≤dh1∧2≤dh2 then (c.vrh:ℚ)*(((dh2:ℚ)*(cVal-1-cgVal)+(dh1:ℚ)*(cVal-2-cgVal) -
     (dh1:ℚ)*(dh2:ℚ))*(wY:ℚ)+((dh2:ℚ)+2*(dh1:ℚ))) else 0):=by
   split_ifs with hr
   ·rw[← Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hrh hr) (by positivity)
   ·simp
  have hrf0_s:(∑ i:Idx,if c.hasDStar=true then
     (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff (k i) (rr i):ℚ) else 0) ≤
    (if c.hasDStar=true then (c.vrf0:ℚ)*(((c.dg:ℚ)*(cVal-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ)) else 0):=by
   split_ifs with hds
   ·rw[← Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hrf0 hds) (by positivity)
   ·simp
  have hh11_s:(∑ i:Idx,if c.mode=2 then (c.vh11:ℚ)*((2*k i-2-rr i:ℕ):ℚ) else 0) ≤
    (if c.mode=2 then (c.vh11:ℚ)*((cVal-4-cgVal)*(wY:ℚ)+1) else 0):=by
   split_ifs with hm2
   ·rw[← Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hh11 hm2) (by positivity)
   ·simp
  have hcomb:(c.vx:ℚ)*(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))≤(N:ℚ)*L cVal cgVal:=by
   have hNL:(N:ℚ)*L cVal cgVal =
     (N:ℚ)*((c.unNum:ℚ)/(mDen:ℚ))-(c.ua:ℚ)*(A:ℚ) +
     (c.vg:ℚ)*(cgVal*(wY:ℚ)) +
     (c.vh1:ℚ)*((cVal-1-cgVal)*(wY:ℚ)+1) +
     (c.vh2:ℚ)*((cVal-2-cgVal)*(wY:ℚ)+2) +
     (c.vlcg:ℚ)*((cgVal-(c.dg:ℚ))*(wY:ℚ)) +
     (c.vlch1:ℚ)*((cVal-1-cgVal-(dh1:ℚ))*(wY:ℚ)+1) +
     (c.vlch2:ℚ)*((cVal-2-cgVal-(dh2:ℚ))*(wY:ℚ)+2) +
     (if 1≤dh1∧2≤dh2 then
      (c.vrh:ℚ)*(((dh2:ℚ)*(cVal-1-cgVal)+(dh1:ℚ)*(cVal-2-cgVal)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ) +
       ((dh2:ℚ)+2*(dh1:ℚ))) else 0) +
     (if c.hasDStar=true then
      (c.vrf0:ℚ)*(((c.dg:ℚ)*(cVal-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ)) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*((cVal-4-cgVal)*(wY:ℚ)+1) else 0):=by
    have hmN: ∀ a b:ℚ,(N:ℚ)*(a*(b/(N:ℚ)))=a*b:=fun a b=> by
     rw[← mul_assoc,mul_comm (N:ℚ) a,mul_assoc,mul_div_cancel₀ _ hNQ.ne']
    dsimp only[L];simp only[mul_add,mul_sub,mul_ite,mul_zero,hmN]
   rw[hNL]
   have ha:=mul_le_mul_of_nonneg_left hAzQ (show (0:ℚ)≤(c.ua:ℚ) by positivity)
   have h1:=mul_le_mul_of_nonneg_left hg (show (0:ℚ)≤(c.vg:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left hh1 (show (0:ℚ)≤(c.vh1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left hh2 (show (0:ℚ)≤(c.vh2:ℚ) by positivity)
   have h4:=mul_le_mul_of_nonneg_left hlcg (show (0:ℚ)≤(c.vlcg:ℚ) by positivity)
   have h5:=mul_le_mul_of_nonneg_left hlch1 (show (0:ℚ)≤(c.vlch1:ℚ) by positivity)
   have h6:=mul_le_mul_of_nonneg_left hlch2 (show (0:ℚ)≤(c.vlch2:ℚ) by positivity)
   linarith only[hsum,ha,h1,h2,h3,h4,h5,h6,hrh_s,hrf0_s,hh11_s]
  rw[← mul_div_assoc,div_le_iff₀' hNQ]
  exact hcomb
 have hL_corner: ∀ (cNum cDen cgNum cgDen:ℕ) (hcD:0<cDen) (hcgD:0<cgDen),
   uAAA c cNum cDen cgNum cgDen=true →
   (c.m=0→L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ))<0) ∧
   (0<c.m→L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ)) -
     (c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by as_aux_lemma =>
  intro cNum cDen cgNum cgDen hcD hcgD hep
  have hcDQ:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast hcD
  have hcgDQ:(0:ℚ)<(cgDen:ℚ):=by exact_mod_cast hcgD
  unfold uAAA at hep;dsimp only at hep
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
   (if 1≤dh1∧2≤dh2 then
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
   have hcU : (cQ/uQ)*uQ = cQ := div_mul_cancel₀ cQ huQ_ne
   have hcgU : (cgQ/uQ)*uQ = cgQ := div_mul_cancel₀ cgQ huQ_ne
   have hcl: ∀ a b:ℚ,(a*(b/(N:ℚ)))*((N:ℚ)*(mDen:ℚ)*uQ)=(a*(b*uQ))*(mDen:ℚ):=fun a b=> by
    rw[mul_assoc a,mul_assoc (N:ℚ),← mul_assoc (b/(N:ℚ)) (N:ℚ),div_mul_cancel₀ b hNQ.ne'];ring
   have h0:((c.unNum:ℚ)/(mDen:ℚ))*((N:ℚ)*(mDen:ℚ)*uQ)=(c.unNum:ℚ)*(N:ℚ)*uQ:=by
    rw[mul_comm (N:ℚ),mul_assoc (mDen:ℚ),← mul_assoc _ (mDen:ℚ),div_mul_cancel₀ _ hmDenQ.ne'];ring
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
     (if 1≤dh1∧2≤dh2 then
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
     x*((N:ℚ)*(mDen:ℚ)*uQ)+y*((N:ℚ)*(mDen:ℚ)*uQ):=fun _ _=> add_mul _ _ _
   have htopS: ∀ x y:ℚ,(x-y)*((N:ℚ)*(mDen:ℚ)*uQ) =
     x*((N:ℚ)*(mDen:ℚ)*uQ)-y*((N:ℚ)*(mDen:ℚ)*uQ):=fun _ _=> sub_mul _ _ _
   have htopI: ∀ (P:Prop) [Decidable P] (x:ℚ),
     (if P then x else 0)*((N:ℚ)*(mDen:ℚ)*uQ) =
     if P then x*((N:ℚ)*(mDen:ℚ)*uQ) else 0:=fun P _ x=> by rw[ite_mul,zero_mul]
   have hrmul: ∀ x y:ℚ,(x+y)*(mDen:ℚ)=x*(mDen:ℚ)+y*(mDen:ℚ):=fun _ _=> add_mul _ _ _
   have hrmulI: ∀ (P:Prop) [Decidable P] (x:ℚ),
     (if P then x else 0)*(mDen:ℚ)=if P then x*(mDen:ℚ) else 0:=fun P _ x=> by rw[ite_mul,zero_mul]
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
      (c.vx:ℚ)*(vquotNum 2 c.m c.s cNum cDen:ℚ)*(cgDen:ℚ)) /
     ((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(uZ:ℚ)):=by
    rw[hL_eq,← hv,hvD_eq]
    exact t3_sub_eq_aux _ _ _ _ _ (8*(wY:ℚ)) _ _ _ _ hNQ.ne' hmDenQ.ne' hcDQ.ne' hcgDQ.ne' (mul_ne_zero (by norm_num) hwYQ.ne') huQ
   rw[hsub_eq]
   have hDpos:(0:ℚ)<(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(uZ:ℚ):=
    mul_pos (mul_pos (mul_pos hNQ hmDenQ) (mul_pos (mul_pos (by norm_num) hwYQ) hcDQ)) huPos
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) = -((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ hDpos hδDQ]
   have hZ':((c.unNum*(N:ℤ)*uZ+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
     (c.vx:ℤ)*vquotNum 2 c.m c.s cNum cDen*(cgDen:ℤ))*(c.δDen:ℤ) <
     -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*mDen*(8*(wY:ℤ)*(cDen:ℤ))*uZ)):=by
    rw[hmDen_eq_orig]
    simpa [linZ,cZ,cgZ,uZ,dh1,dh2,dStarEff,hm0b,decide_eq_true_eq,beq_iff_eq] using hZ
   have hQ:(((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
     (c.vx:ℚ)*(vquotNum 2 c.m c.s cNum cDen:ℚ)*(cgDen:ℚ))*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(uZ:ℚ))):=by
    exact_mod_cast hZ'
   rw[neg_mul];exact hQ
 set capCg:ℕ:=max (2+dh2) (1+dh1)
 set cLoQ:ℚ:=(c.cLoNum:ℚ)/(c.cLoDen:ℚ)
 set cHiQ:ℚ:=(c.cHiNum:ℚ)/(c.cHiDen:ℚ)
 set cgMax:=fun (x:ℚ)=> max (c.dg:ℚ) (x-(capCg:ℚ)+2/(wY:ℚ))
 have hcgPair_eq: ∀ (cNum cDen:ℕ) (hcD:0<cDen),
   let den:=wY*cDen
   let lhs:=wY*cNum+2*cDen
   let rhs:=(c.dg+capCg)*den
   let pr:ℕ × ℕ:=if lhs≤rhs then (c.dg,1) else (lhs-capCg*den,den)
   0<pr.2∧(pr.1:ℚ)/(pr.2:ℚ)=cgMax ((cNum:ℚ)/(cDen:ℚ)):=by as_aux_lemma =>
  intro cNum cDen hcD
  dsimp only[cgMax]
  have hcDQ:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast hcD
  have hden_pos:0<wY*cDen:=Nat.mul_pos (by norm_num[wY]) hcD
  split_ifs with hle
  ·refine ⟨by norm_num, ?_⟩
   rw[Nat.cast_one,div_one]
   symm;apply max_eq_left
   have hQ:(wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ)≤((c.dg:ℚ)+(capCg:ℚ))*((wY:ℚ)*(cDen:ℚ)):=by
    exact_mod_cast hle
   have h1:(cNum:ℚ)/(cDen:ℚ)-(capCg:ℚ)+2/(wY:ℚ) =
     ((wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ)-(capCg:ℚ)*((wY:ℚ)*(cDen:ℚ)))/((wY:ℚ)*(cDen:ℚ)):=by
    field_simp[hcDQ.ne',hwYQ.ne'];ring
   rw[h1,div_le_iff₀ (by positivity)];linarith only[hQ]
  ·refine ⟨hden_pos, ?_⟩
   have hgt_n:(c.dg+capCg)*(wY*cDen)<wY*cNum+2*cDen:=Nat.lt_of_not_ge hle
   have hsub:capCg*(wY*cDen)≤wY*cNum+2*cDen:=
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
 have ht0:0≤t:=div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hcltQ).le
 have ht1:t≤1:=(div_le_one (sub_pos.mpr hcltQ)).mpr (sub_le_sub_right hhi _)
 have hcVal_eq:cVal=(1-t)*cLoQ+t*cHiQ:=by
  have hden:cHiQ-cLoQ≠0:=(sub_pos.mpr hcltQ).ne'
  dsimp only[t];field_simp[hden];ring
 have hcg_ub:cgVal≤(1-t)*cgMax cLoQ+t*cgMax cHiQ:=by as_aux_lemma =>
  refine hcg_hi.trans ?_
  apply max_le
  ·have h1:(c.dg:ℚ)≤cgMax cLoQ:=le_max_left _ _
   have h2:(c.dg:ℚ)≤cgMax cHiQ:=le_max_left _ _
   have hm1:=mul_le_mul_of_nonneg_left h1 (by linarith only[ht1]:(0:ℚ)≤1-t)
   have hm2:=mul_le_mul_of_nonneg_left h2 ht0
   linarith only[hm1,hm2]
  ·have h1:cLoQ-(capCg:ℚ)+2/(wY:ℚ)≤cgMax cLoQ:=le_max_right _ _
   have h2:cHiQ-(capCg:ℚ)+2/(wY:ℚ)≤cgMax cHiQ:=le_max_right _ _
   have hm1:=mul_le_mul_of_nonneg_left h1 (by linarith only[ht1]:(0:ℚ)≤1-t)
   have hm2:=mul_le_mul_of_nonneg_left h2 ht0
   rw[hcVal_eq];linarith only[hm1,hm2]
 have hL_aff: ∀ x₁ y₁ x₂ y₂ s:ℚ,L ((1-s)*x₁+s*x₂) ((1-s)*y₁+s*y₂) =
   (1-s)*L x₁ y₁+s*L x₂ y₂:=by as_aux_lemma =>
  intro x₁ y₁ x₂ y₂ s
  have hconst: ∀ a:ℚ,a=(1-s)*a+s*a:=fun a=> by ring
  have hadd: ∀ a₁ a₂ b₁ b₂:ℚ,((1-s)*a₁+s*a₂)+((1-s)*b₁+s*b₂) =
    (1-s)*(a₁+b₁)+s*(a₂+b₂):=fun _ _ _ _=> by ring
  have haddC: ∀ a₁ a₂ k:ℚ,((1-s)*a₁+s*a₂)+k=(1-s)*(a₁+k)+s*(a₂+k):=
   fun _ _ _=> by ring
  have hlmul: ∀ k a₁ a₂:ℚ,k*((1-s)*a₁+s*a₂)=(1-s)*(k*a₁)+s*(k*a₂):=
   fun _ _ _=> by ring
  have hrmul: ∀ k a₁ a₂:ℚ,((1-s)*a₁+s*a₂)*k=(1-s)*(a₁*k)+s*(a₂*k):=
   fun _ _ _=> by ring
  have hdiv: ∀ k a₁ a₂:ℚ,((1-s)*a₁+s*a₂)/k=(1-s)*(a₁/k)+s*(a₂/k):=
   fun _ _ _=> by ring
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
   L cLoQ (c.dg:ℚ)<B→L cLoQ (cgMax cLoQ)<B →
   L cHiQ (c.dg:ℚ)<B→L cHiQ (cgMax cHiQ)<B →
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
   have hu0:0≤u:=div_nonneg (sub_nonneg.mpr hcg_lo) (sub_pos.mpr hlt).le
   have hu1:u≤1:=(div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hcg_ub _)
   have hy_eq:cgVal=(1-u)*(c.dg:ℚ)+u*yTop:=by
    have hden:yTop-(c.dg:ℚ)≠0:=(sub_pos.mpr hlt).ne'
    dsimp only[u];field_simp[hden];ring
   have hx_eq:cVal=(1-u)*cVal+u*cVal:=by ring
   rw[hx_eq,hy_eq,hL_aff];exact u0C hu0 hu1 hL_bot hL_top
 constructor
 ·intro hm0
  have hvx0:c.vx=0:=by by_contra hne;simp[hm0,hne] at h5
  have hL_lt:L cVal cgVal<0:=hL_y_bound 0 (hC0.1 hm0) (hC1.1 hm0) (hC2.1 hm0) (hC3.1 hm0)
  have h0le:(0:ℚ)≤L cVal cgVal:=by simpa [hvx0] using hsum_all
  exact (not_lt_of_ge h0le) hL_lt
 ·intro hmpos
  have hm0b:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt hmpos)
  have hvxpos:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt hmpos,show c.vx=0 by clear * - h;omega] at h6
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
    have hu0:0≤u:=div_nonneg (sub_nonneg.mpr hcg_lo) (sub_pos.mpr hlt).le
    have hu1:u≤1:=(div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hcg_ub _)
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
