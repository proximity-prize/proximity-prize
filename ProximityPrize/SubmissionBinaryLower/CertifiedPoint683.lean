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
theorem KcX (c:T3Cert) (ai:klq c=true)
  (cVal cgVal:ℚ)
  (eW:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=cVal)
  (fM:cVal<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ))
  (aD:(c.dg:ℚ)<=cgVal)
  (dV:cgVal<=max (c.dg:ℚ) (cVal-((max (2+(c.d2-c.dg)) (1+(c.d1-c.dg)):ℕ):ℚ)+2/(wY:ℚ)))
  (Az:Finset Idx) (gN:A<=Az.card)
  (k rr:Idx->ℕ) (dW: ∀ i,rr i<=2*k i)
  (hg:(∑ i∈Az,(rr i:ℚ))<=cgVal*(wY:ℚ))
  (gT:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))<=(cVal-1-cgVal)*(wY:ℚ)+1)
  (gD:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))<=(cVal-2-cgVal)*(wY:ℚ)+2)
  (ft:(∑ i:Idx,((ul8.charge c.d2 c.dg c.d1 (rr i):ℕ):ℚ))<=(cgVal-(c.dg:ℚ))*(wY:ℚ))
  (eB:(∑ i:Idx,((2*k i-1-rr i-(c.d1-c.dg):ℕ):ℚ))<=
   (cVal-1-cgVal-((c.d1-c.dg:ℕ):ℚ))*(wY:ℚ)+1)
  (eC:(∑ i:Idx,((2*k i-2-rr i-(c.d2-c.dg):ℕ):ℚ))<=
   (cVal-2-cgVal-((c.d2-c.dg:ℕ):ℚ))*(wY:ℚ)+2)
  (hrh:1<=c.d1-c.dg/\2<=c.d2-c.dg →
   (∑ i:Idx,(ug0 (c.d1-c.dg) (2*k i-1-rr i) (c.d2-c.dg) (2*k i-2-rr i):ℚ))<=
    (((c.d2-c.dg:ℕ):ℚ)*(cVal-1-cgVal)+((c.d1-c.dg:ℕ):ℚ)*(cVal-2-cgVal) -
     ((c.d1-c.dg:ℕ):ℚ)*((c.d2-c.dg:ℕ):ℚ))*(wY:ℚ) +
     (((c.d2-c.dg:ℕ):ℚ)+2*((c.d1-c.dg:ℕ):ℚ)))
  (fB:c.hasDStar=true →
   let dStarEff:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
   (∑ i:Idx,(uja c.mode c.dg dStarEff (k i) (rr i):ℚ))<=
    ((c.dg:ℚ)*(cVal-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ))
  (fW:c.mode=2 →
   (∑ i:Idx,((2*k i-2-rr i:ℕ):ℚ))<=(cVal-4-cgVal)*(wY:ℚ)+1):
  (c.m=0->False)/\
  (0<c.m →
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 2 c.m c.s cVal-(∑ i:Idx,kgI 2 c.m c.s (k i))/(N:ℚ)/\
   kl6 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true):=by
 unfold klq at ai
 dsimp only at ai
 by_cases h1:(c.cLoDen == 0 || c.cHiDen == 0 || c.dg == 0 || c.dg>c.d1 || c.dg>c.d2)=true
 ·rw[if_pos h1] at ai;cases ai
 rw[if_neg h1] at ai
 by_cases h2:(!decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)))=true
 ·rw[if_pos h2] at ai;cases ai
 rw[if_neg h2] at ai
 by_cases h3:(c.dg % 2 != 0)=true
 ·rw[if_pos h3] at ai;cases ai
 rw[if_neg h3] at ai
 by_cases h3b:(c.hasDStar && (if c.mode == 3 then c.dStar<=1 else c.dStar == 0))=true
 ·rw[if_pos h3b] at ai;cases ai
 rw[if_neg h3b] at ai
 by_cases h4:(c.mode == 3 && (!c.hasDStar || c.dStar == 0 || (c.dStar-1) % 2 != 0))=true
 ·rw[if_pos h4] at ai;cases ai
 rw[if_neg h4] at ai
 by_cases h5:(c.m == 0 && c.vx != 0)=true
 ·rw[if_pos h5] at ai;cases ai
 rw[if_neg h5] at ai
 by_cases h6:(c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true
 ·rw[if_pos h6] at ai;cases ai
 rw[if_neg h6] at ai
 by_cases h7:decide (c.unNum<0)=true
 ·rw[if_pos h7] at ai;cases ai
 rw[if_neg h7] at ai
 have dY:0<=c.unNum:=by
  by_contra aX;push Not at aX;exact h7 (decide_eq_true aX)
 have bI:(c.unNum.toNat:ℤ)=c.unNum:=Int.toNat_of_nonneg dY
 have ba:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by clear * - h;omega] at h1
 have b9:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by clear * - h;omega] at h1
 have aU:0<c.dg:=by by_contra h;simp[show c.dg=0 by clear * - h;omega] at h1
 have ei:c.dg<=c.d1:=by by_contra h;simp[show c.dg>c.d1 by clear * - h;omega] at h1
 have eg:c.dg<=c.d2:=by by_contra h;simp[show c.dg>c.d2 by clear * - h;omega] at h1
 have aL:2*(c.dg/2)=c.dg:=by
  have:c.dg % 2=0:=by by_contra hne;simp[hne] at h3
  clear * - this;omega
 have aT:c.hasDStar=true->0<(if c.mode == 3 then c.dStar-1 else c.dStar):=by
  intro aR
  by_cases bC:c.mode=3
  ·have g7: ¬ (c.dStar<=1):=by intro hle;simp[aR,bC,hle] at h3b
   simp only[bC,beq_self_eq_true,↓reduceIte];clear * - g7;omega
  ·have ee:(c.mode == 3)=false:=beq_false_of_ne bC
   have fu:c.dStar≠0:=by intro h0;simp[aR,ee,h0] at h3b
   simp only[ee,Bool.false_eq_true,↓reduceIte];clear * - fu;omega
 have eK:(c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen:=by
  have h':decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)=true:=by
   cases hb:decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)
   ·simp[hb] at h2
   ·rfl
  exact decide_eq_true_eq.mp h'
 have e6:(0:ℚ)<(c.cLoDen:ℚ):=by exact_mod_cast ba
 have dU:(0:ℚ)<(c.cHiDen:ℚ):=by exact_mod_cast b9
 have be:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
  rw[div_lt_div_iff₀ e6 dU];exact_mod_cast eK
 set a8:ℕ:=c.d2-c.dg
 set a9:ℕ:=c.d1-c.dg
 set dStarEff:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
 set K0:ℕ:=max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2)+3
 set mDenNat:ℕ:=if c.m == 0 then 1 else c.m*c.m
 set mDen:ℤ:=(mDenNat:ℤ)
 have ak:mDen=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ):=by
  dsimp[mDen,mDenNat];split_ifs<;>simp
 have bO:0 < mDen:=by
  rw[ak];split_ifs with hm0
  ·norm_num
  ·have:0<c.m:=Nat.pos_of_ne_zero (fun h=> by simp[h] at hm0);positivity
 have ap:(0:ℚ)<(mDen:ℚ):=by exact_mod_cast bO
 have e5:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have bP:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have ci:(Fintype.card Idx:ℚ)=(N:ℚ):=
  congrArg (fun n:ℕ=>(n:ℚ)) (show Fintype.card Idx=N from BinaryIRSProfile.card_index)
 have aN:c.mode=3->2*(dStarEff/2)=dStarEff:=by
  intro bC
  have fA:(c.dStar-1) % 2=0:=by by_contra hne;simp[bC,hne] at h4
  have gS:dStarEff=c.dStar-1:=by dsimp[dStarEff];simp[bC]
  clear * - fA gS;omega
 simp only[Bool.and_eq_true] at ai
 rcases ai with ⟨⟨⟨⟨hslopeA,hslopeB⟩,hpt⟩,⟨⟨⟨hep0,hep1⟩,hep2⟩,hep3⟩⟩,hcap⟩
 have aK: ∀ k0:ℕ,(c.vx:ℚ)*((ujd 2 c.m c.s k0:ℚ)/(mDen:ℚ)) =
   (c.vx:ℚ)*kgI 2 c.m c.s k0:=by as_aux_lemma =>
  intro k0
  by_cases hm0:c.m=0
  ·have dk:c.vx=0:=by by_contra hne;simp[hm0,hne] at h5
   simp[dk]
  ·have am:0<c.m:=Nat.pos_of_ne_zero hm0
   have g6:(c.m == 0)=false:=beq_false_of_ne hm0
   have aO:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by rw[ak];simp[g6]
   rw[aO,kLC 2 c.m c.s k0 am]
 have bV: ∀ k0≤K0,∀ a7≤2*k0,
   (c.vx:ℚ)*kgI 2 c.m c.s k0 +
   max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(a7:ℚ) -
    (c.vh1:ℚ)*((2*k0-1-a7:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-a7:ℕ):ℚ))<=
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (a7):ℕ):ℚ) +
   (c.vlch1:ℚ)*((2*k0-1-a7-a9:ℕ):ℚ) +
   (c.vlch2:ℚ)*((2*k0-2-a7-a8:ℕ):ℚ) +
   (if 1<=a9/\2<=a8 then (c.vrh:ℚ)*(ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7):ℚ) else 0) +
   (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff k0 a7:ℚ) else 0) +
   (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-a7:ℕ):ℚ) else 0):=by as_aux_lemma =>
  intro k0 hk0 a7 aC
  set rkN:ℕ:=kLo 2 c.m c.s k0
  set h1:ℕ:=c.ua-(c.vg*a7+c.vh1*(2*k0-1-a7)+c.vh2*(2*k0-2-a7))
  set baseSub:ℕ:=
   c.vlcg*(ul8.charge c.d2 c.dg c.d1 (a7)) +
   c.vlch1*(2*k0-1-a7-a9) +
   c.vlch2*(2*k0-2-a7-a8) +
   (if decide (1<=a9/\2<=a8) && (c.vrh != 0) then
    c.vrh*ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7) else 0) +
   (if (c.mode == 2) && (c.vh11 != 0) then c.vh11*(2*k0-2-a7) else 0)
  set subTot:ℕ:=
   c.vlcg*(ul8.charge c.d2 c.dg c.d1 (a7)) +
   c.vlch1*(2*k0-1-a7-a9) +
   c.vlch2*(2*k0-2-a7-a8) +
   (if 1<=a9/\2<=a8 then c.vrh*ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7) else 0) +
   (if c.hasDStar=true then c.vrf0*uja c.mode c.dg dStarEff k0 a7 else 0) +
   (if c.mode=2 then c.vh11*(2*k0-2-a7) else 0)
  have b7:baseSub+(if c.hasDStar=true then c.vrf0*uja c.mode c.dg dStarEff k0 a7 else 0)=subTot:=by
   dsimp only[baseSub,subTot]
   have dZ:(if decide (1<=a9/\2<=a8) && (c.vrh != 0) then
      c.vrh*ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7) else 0) =
     (if 1<=a9/\2<=a8 then c.vrh*ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7) else 0):=by
    by_cases hp:1<=a9/\2<=a8
    ·by_cases hv:c.vrh=0<;>simp[hp,hv]
    ·simp[hp]
   have di:(if (c.mode == 2) && (c.vh11 != 0) then c.vh11*(2*k0-2-a7) else 0) =
     (if c.mode=2 then c.vh11*(2*k0-2-a7) else 0):=by
    by_cases hp:c.mode=2
    ·by_cases hv:c.vh11=0<;>simp[hp,hv]
    ·simp[hp]
   rw[dZ,di];ac_rfl
  have fH:c.vx*rkN+h1*mDenNat<=c.unNum.toNat+subTot*mDenNat:=by
   have cv:=(kLz _ _).mp hpt k0 (by clear * - hk0;omega)
   set h1U:ℕ:=c.ua-max (min c.vg c.vh1*(2*k0-1)) (min c.vg (c.vh1+c.vh2)*(2*k0-2))
   by_cases hU:Nat.ble (c.vx*rkN+h1U*mDenNat) c.unNum.toNat=true
   ·have gi:c.vx*rkN+h1U*mDenNat<=c.unNum.toNat:=Nat.ble_eq.mp hU
    have dJ:h1<=h1U:=kLK c.ua c.vg c.vh1 c.vh2 k0 a7 aC
    have hm:=Nat.mul_le_mul_right mDenNat dJ
    clear * - gi hm;omega
   ·rw[if_neg hU] at cv
    have aw:=(kLz _ _).mp cv a7 (by clear * - aC;omega)
    by_cases hB:Nat.ble (c.vx*rkN+h1*mDenNat) (c.unNum.toNat+baseSub*mDenNat)=true
    ·have fz:c.vx*rkN+h1*mDenNat<=c.unNum.toNat+baseSub*mDenNat:=Nat.ble_eq.mp hB
     have cs:baseSub<=subTot:=by clear * - b7;omega
     have hm:=Nat.mul_le_mul_right mDenNat cs
     clear * - fz hm;omega
    ·simp only[← Bool.and_eq_true] at aw
     rw[if_neg hB] at aw
     by_cases hRf:(c.hasDStar && (c.vrf0 != 0))=true
     ·rw[if_pos hRf] at aw
      have aR:c.hasDStar=true:=by simp at hRf;exact hRf.1
      have cO:(if Nat.ble (dStarEff+3) k0 then 2*c.dg*k0+dStarEff*a7-dStarEff*c.dg
        else uja c.mode c.dg dStarEff k0 a7)=uja c.mode c.dg dStarEff k0 a7:=by
       by_cases hge:Nat.ble (dStarEff+3) k0=true
       ·rw[if_pos hge]
        exact (kLy c.mode c.dg dStarEff k0 a7 aU (aT aR) aL aN (Nat.ble_eq.mp hge)).symm
       ·rw[if_neg hge]
      rw[cO] at aw
      have g9:=Nat.ble_eq.mp aw
      have cy:baseSub+c.vrf0*uja c.mode c.dg dStarEff k0 a7=subTot:=by
       rw[← b7,if_pos aR]
      rwa [cy] at g9
     ·rw[if_neg hRf] at aw;cases aw
  have hZ:((c.vx:ℤ)*ujd 2 c.m c.s k0 +
    (max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(a7:ℤ) -
      (c.vh1:ℤ)*((2*k0-1-a7:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-a7:ℕ):ℤ)) -
     (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (a7):ℕ):ℤ) -
     (c.vlch1:ℤ)*((2*k0-1-a7-a9:ℕ):ℤ) -
     (c.vlch2:ℤ)*((2*k0-2-a7-a8:ℕ):ℤ) -
     (if 1<=a9/\2<=a8 then (c.vrh:ℤ)*(ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7):ℤ) else 0) -
     (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg dStarEff k0 a7:ℤ) else 0) -
     (if c.mode=2 then (c.vh11:ℤ)*((2*k0-2-a7:ℕ):ℤ) else 0))*mDen:ℚ)<=
    (c.unNum:ℚ):=by
   have cU:(c.vx:ℤ)*(rkN:ℤ)+(h1:ℤ)*mDen<=c.unNum+(subTot:ℤ)*mDen:=by
    have h':((c.vx*rkN+h1*mDenNat:ℕ):ℤ)<=((c.unNum.toNat+subTot*mDenNat:ℕ):ℤ):=by
     exact_mod_cast fH
    push_cast at h'
    rwa [bI] at h'
   have fb:(rkN:ℤ)=ujd 2 c.m c.s k0:=kLI 2 c.m c.s k0
   have fo:(h1:ℤ)=max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(a7:ℤ) -
     (c.vh1:ℤ)*((2*k0-1-a7:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-a7:ℕ):ℤ)):=by
    dsimp only[h1];rw[kLJ];congr 1;push_cast;ring
   have eD:(subTot:ℤ) =
     (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (a7):ℕ):ℤ) +
     (c.vlch1:ℤ)*((2*k0-1-a7-a9:ℕ):ℤ) +
     (c.vlch2:ℤ)*((2*k0-2-a7-a8:ℕ):ℤ) +
     (if 1<=a9/\2<=a8 then (c.vrh:ℤ)*(ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7):ℤ) else 0) +
     (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg dStarEff k0 a7:ℤ) else 0) +
     (if c.mode=2 then (c.vh11:ℤ)*((2*k0-2-a7:ℕ):ℤ) else 0):=by
    simp only[subTot,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero]
   have hb':(c.vx:ℤ)*ujd 2 c.m c.s k0 +
     (max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(a7:ℤ) -
       (c.vh1:ℤ)*((2*k0-1-a7:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-a7:ℕ):ℤ)) -
      (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (a7):ℕ):ℤ) -
      (c.vlch1:ℤ)*((2*k0-1-a7-a9:ℕ):ℤ) -
      (c.vlch2:ℤ)*((2*k0-2-a7-a8:ℕ):ℤ) -
      (if 1<=a9/\2<=a8 then (c.vrh:ℤ)*(ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7):ℤ) else 0) -
      (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg dStarEff k0 a7:ℤ) else 0) -
      (if c.mode=2 then (c.vh11:ℤ)*((2*k0-2-a7:ℕ):ℤ) else 0))*mDen<=c.unNum:=by
    rw[fb,fo,eD] at cU
    linarith only[cU]
   exact_mod_cast hb'
  push_cast [Int.cast_max,Int.cast_ite] at hZ
  have hQ:(c.vx:ℚ)*(ujd 2 c.m c.s k0:ℚ) +
    (max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(a7:ℚ) -
      (c.vh1:ℚ)*((2*k0-1-a7:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-a7:ℕ):ℚ)) -
     (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (a7):ℕ):ℚ) -
     (c.vlch1:ℚ)*((2*k0-1-a7-a9:ℕ):ℚ) -
     (c.vlch2:ℚ)*((2*k0-2-a7-a8:ℕ):ℚ) -
     (if 1<=a9/\2<=a8 then (c.vrh:ℚ)*(ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7):ℚ) else 0) -
     (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff k0 a7:ℚ) else 0) -
     (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-a7:ℕ):ℚ) else 0))*(mDen:ℚ)<=
    (c.unNum:ℚ):=by
   exact hZ
  rw[← aK k0]
  have hdiv:=div_le_div_of_nonneg_right hQ ap.le
  rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ ap.ne'] at hdiv
  linarith only[hdiv]
 have fD:(c.vx:ℚ)*(kgI 2 c.m c.s K0-kgI 2 c.m c.s (K0-1))<=
   2*(c.vlch1:ℚ)+2*(c.vlch2:ℚ) +
   (if 1<=a9/\2<=a8 then 2*((a9:ℚ)+(a8:ℚ))*(c.vrh:ℚ) else 0) +
   (if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ) else 0) +
   (if c.mode=2 then 2*(c.vh11:ℚ) else 0):=by as_aux_lemma =>
  have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ)<=
    ((2*(c.vlch1:ℤ)+2*(c.vlch2:ℤ) +
     (if 1<=a9/\2<=a8 then 2*((a9:ℤ)+(a8:ℤ))*(c.vrh:ℤ) else 0) +
     (if c.hasDStar=true then 2*(c.dg:ℤ)*(c.vrf0:ℤ) else 0) +
     (if c.mode=2 then 2*(c.vh11:ℤ) else 0))*mDen:ℚ):=by
   exact_mod_cast (by simpa [a9,a8,decide_eq_true_eq,beq_iff_eq] using decide_eq_true_eq.mp hslopeA)
  push_cast [Int.cast_ite] at hZ
  have hdiv:=div_le_div_of_nonneg_right (show (c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))<=
    (2*(c.vlch1:ℚ)+2*(c.vlch2:ℚ) +
     (if 1<=a9/\2<=a8 then 2*((a9:ℚ)+(a8:ℚ))*(c.vrh:ℚ) else 0) +
     (if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ) else 0) +
     (if c.mode=2 then 2*(c.vh11:ℚ) else 0))*(mDen:ℚ) by exact hZ) ap.le
  rw[mul_div_cancel_right₀ _ ap.ne'] at hdiv
  have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
    (c.vx:ℚ)*(kgI 2 c.m c.s K0-kgI 2 c.m c.s (K0-1)):=by
   rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,aK K0,aK (K0-1),← mul_sub]
  rwa [h3] at hdiv
 have fi:(c.vx:ℚ)*(kgI 2 c.m c.s K0-kgI 2 c.m c.s (K0-1))<=
   2*(c.vlcg:ℚ) +
   (if c.hasDStar=true then 2*((c.dg:ℚ)+(dStarEff:ℚ))*(c.vrf0:ℚ) else 0):=by as_aux_lemma =>
  have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ)<=
    ((2*(c.vlcg:ℤ) +
     (if c.hasDStar=true then 2*((c.dg:ℤ)+(dStarEff:ℤ))*(c.vrf0:ℤ) else 0))*mDen:ℚ):=by
   exact_mod_cast (by simpa [dStarEff,decide_eq_true_eq] using decide_eq_true_eq.mp hslopeB)
  push_cast [Int.cast_ite] at hZ
  have hdiv:=div_le_div_of_nonneg_right (show (c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))<=
    (2*(c.vlcg:ℚ)+(if c.hasDStar=true then 2*((c.dg:ℚ)+(dStarEff:ℚ))*(c.vrf0:ℚ) else 0))*(mDen:ℚ) by
   exact hZ) ap.le
  rw[mul_div_cancel_right₀ _ ap.ne'] at hdiv
  have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
    (c.vx:ℚ)*(kgI 2 c.m c.s K0-kgI 2 c.m c.s (K0-1)):=by
   rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,aK K0,aK (K0-1),← mul_sub]
  rwa [h3] at hdiv
 have cq: ∀ (k0 a7:ℕ) (aC:a7<=2*k0) (α:ℚ),(α=0\/α=1) →
   (c.vx:ℚ)*kgI 2 c.m c.s k0+(c.ua:ℚ)*α <=
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vg:ℚ)*(α*(a7:ℚ))+(c.vh1:ℚ)*(α*((2*k0-1-a7:ℕ):ℚ))+(c.vh2:ℚ)*(α*((2*k0-2-a7:ℕ):ℚ)) +
   (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (a7):ℕ):ℚ) +
   (c.vlch1:ℚ)*((2*k0-1-a7-a9:ℕ):ℚ) +
   (c.vlch2:ℚ)*((2*k0-2-a7-a8:ℕ):ℚ) +
   (if 1<=a9/\2<=a8 then (c.vrh:ℚ)*(ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7):ℚ) else 0) +
   (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff k0 a7:ℚ) else 0) +
   (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-a7:ℕ):ℚ) else 0):=by as_aux_lemma =>
  intro k0 a7 aC α hα
  have hα_max:(c.ua:ℚ)*α-(c.vg:ℚ)*(α*(a7:ℚ)) -
    (c.vh1:ℚ)*(α*((2*k0-1-a7:ℕ):ℚ))-(c.vh2:ℚ)*(α*((2*k0-2-a7:ℕ):ℚ))<=
    max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(a7:ℚ) -
     (c.vh1:ℚ)*((2*k0-1-a7:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-a7:ℕ):ℚ)):=by
   rcases hα with rfl|rfl
   ·simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   ·simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0<=K0
  ·linarith only[hα_max,bV k0 hk0 a7 aC]
  ·have aY:K0<=k0:=by clear * - hk0;omega
   set M:ℕ:=max (a9+1) (a8+2)
   have bx:c.dg+M<=2*K0:=by dsimp[M,K0,a9,a8];clear * - ei eg;omega
   set rB:ℕ:=
    if a7<=c.dg then a7
    else if 2*k0-a7<=M then 2*K0-(2*k0-a7)
    else min a7 (2*K0-M)
   have bQ:rB<=2*K0:=by dsimp[rB];clear * - bx aY aC;split_ifs<;>omega
   have aA:rB<=a7:=by dsimp[rB];clear * - bx aY aC;split_ifs<;>omega
   have ab:2*K0-rB<=2*k0-a7:=by dsimp[rB];clear * - bx aY aC;split_ifs<;>omega
   set q:ℕ:=a7-rB
   set p:ℕ:=(2*k0-a7)-(2*K0-rB)
   have fh:p+q=2*(k0-K0):=by clear * - bQ aA ab aY aC;omega
   have aG:0<p->M<=2*K0-rB:=by dsimp[p,rB];clear * - bx aY aC;split_ifs<;>omega
   have cj:0<q->c.dg<=rB:=by dsimp[q,rB];clear * - bx aY aC;split_ifs<;>omega
   have hbase:=bV K0 le_rfl rB bQ
   have bG:max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(a7:ℚ) -
      (c.vh1:ℚ)*((2*k0-1-a7:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-a7:ℕ):ℚ))<=
     max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rB:ℚ) -
      (c.vh1:ℚ)*((2*K0-1-rB:ℕ):ℚ)-(c.vh2:ℚ)*((2*K0-2-rB:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:(rB:ℚ)<=(a7:ℚ):=by exact_mod_cast aA
    have h2:((2*K0-1-rB:ℕ):ℚ)<=((2*k0-1-a7:ℕ):ℚ):=by exact_mod_cast (by clear * - ab;omega:2*K0-1-rB<=2*k0-1-a7)
    have h3:((2*K0-2-rB:ℕ):ℚ)<=((2*k0-2-a7:ℕ):ℚ):=by exact_mod_cast (by clear * - ab;omega:2*K0-2-rB<=2*k0-2-a7)
    have bF:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vg:ℚ) by positivity)
    have bK:=mul_le_mul_of_nonneg_left h2 (show (0:ℚ)<=(c.vh1:ℚ) by positivity)
    have bC:=mul_le_mul_of_nonneg_left h3 (show (0:ℚ)<=(c.vh2:ℚ) by positivity)
    linarith only[bF,bK,bC]
   have cm:=kLA 2 c.m c.s K0 k0 (by dsimp[K0];clear * - ei eg;omega) aY
   have bl:((k0-K0:ℕ):ℚ)=(p:ℚ)/2+(q:ℚ)/2:=by
    have:(p:ℚ)+(q:ℚ)=2*((k0-K0:ℕ):ℚ):=by exact_mod_cast fh
    linarith only[this]
   have dL:(ul8.charge c.d2 c.dg c.d1 rB:ℚ)+(q:ℚ)<=
     (ul8.charge c.d2 c.dg c.d1 a7:ℚ):=by
    exact_mod_cast ul8.kLE c.d2 c.dg c.d1 rB a7 q aA rfl cj
   have cB:((2*K0-1-rB-a9:ℕ):ℚ)+(p:ℚ)<=((2*k0-1-a7-a9:ℕ):ℚ):=by
    by_cases hp0:p=0
    ·rw[hp0,Nat.cast_zero,add_zero];exact_mod_cast (by clear * - ab;omega:2*K0-1-rB-a9<=2*k0-1-a7-a9)
    ·have al:=aG (Nat.pos_of_ne_zero hp0)
     exact_mod_cast (by dsimp[M] at al;clear * - ab al;omega:(2*K0-1-rB-a9)+p<=2*k0-1-a7-a9)
   have cN:((2*K0-2-rB-a8:ℕ):ℚ)+(p:ℚ)<=((2*k0-2-a7-a8:ℕ):ℚ):=by
    by_cases hp0:p=0
    ·rw[hp0,Nat.cast_zero,add_zero];exact_mod_cast (by clear * - ab;omega:2*K0-2-rB-a8<=2*k0-2-a7-a8)
    ·have al:=aG (Nat.pos_of_ne_zero hp0)
     exact_mod_cast (by dsimp[M] at al;clear * - ab al;omega:(2*K0-2-rB-a8)+p<=2*k0-2-a7-a8)
   have dI:((2*K0-2-rB:ℕ):ℚ)+(p:ℚ)<=((2*k0-2-a7:ℕ):ℚ):=by
    by_cases hp0:p=0
    ·rw[hp0,Nat.cast_zero,add_zero];exact_mod_cast (by clear * - ab;omega:2*K0-2-rB<=2*k0-2-a7)
    ·have al:=aG (Nat.pos_of_ne_zero hp0)
     exact_mod_cast (by dsimp[M] at al;clear * - ab al;omega:(2*K0-2-rB)+p<=2*k0-2-a7)
   have dB:(if 1<=a9/\2<=a8 then
     (c.vrh:ℚ)*(ug0 a9 (2*K0-1-rB) a8 (2*K0-2-rB):ℚ) +
     ((a9:ℚ)+(a8:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0)<=
     (if 1<=a9/\2<=a8 then (c.vrh:ℚ)*(ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7):ℚ) else 0):=by
    split_ifs with hr
    ·by_cases hp0:p=0
     ·have h1:2*k0-1-a7=2*K0-1-rB:=by clear * - ab hp0;omega
      have h2:2*k0-2-a7=2*K0-2-rB:=by clear * - ab hp0;omega
      rw[hp0,h1,h2,Nat.cast_zero,mul_zero,add_zero]
     ·have al:=aG (Nat.pos_of_ne_zero hp0)
      have hre:ug0 a9 (2*K0-1-rB) a8 (2*K0-2-rB)+(a9+a8)*p<=
        ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7):=by
       unfold ug0
       have eH:a9≠0:=by clear * - hr;omega
       have eM:a8≠0:=by clear * - hr;omega
       simp only[eH,eM,↓reduceIte]
       have aW:a9<=2*K0-1-rB:=by dsimp[M] at al;clear * - al;omega
       have aS:a8<=2*K0-2-rB:=by dsimp[M] at al;clear * - al;omega
       have bB:a9<=2*k0-1-a7:=by clear * - aW ab;omega
       have bt:a8<=2*k0-2-a7:=by clear * - aS ab;omega
       have gB:a9-(2*K0-1-rB)=0:=Nat.sub_eq_zero_of_le aW
       have gx:a8-(2*K0-2-rB)=0:=Nat.sub_eq_zero_of_le aS
       have gz:a9-(2*k0-1-a7)=0:=Nat.sub_eq_zero_of_le bB
       have gy:a8-(2*k0-2-a7)=0:=Nat.sub_eq_zero_of_le bt
       rw[gB,gx,gz,gy,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
       have cT:a9*a8<=a8*(2*K0-1-rB)+a9*(2*K0-2-rB):=by
        have h1:a9<=2*K0-1-rB:=aW
        have h2:a8<=2*K0-2-rB:=aS
        nlinarith only[h1,h2]
       have cH:a9*a8<=a8*(2*k0-1-a7)+a9*(2*k0-2-a7):=by
        have h1:a9<=2*k0-1-a7:=bB
        have h2:a8<=2*k0-2-a7:=bt
        nlinarith only[h1,h2]
       have gm:(2*K0-1-rB)+p=2*k0-1-a7:=by dsimp[M] at al;clear * - ab al;omega
       have gr:(2*K0-2-rB)+p=2*k0-2-a7:=by dsimp[M] at al;clear * - ab al;omega
       zify [cT,cH]
       have fv:((2*K0-1-rB:ℕ):ℤ)+(p:ℤ)=((2*k0-1-a7:ℕ):ℤ):=by exact_mod_cast gm
       have fN:((2*K0-2-rB:ℕ):ℤ)+(p:ℤ)=((2*k0-2-a7:ℕ):ℤ):=by exact_mod_cast gr
       have fs:((a8:ℤ)*((2*K0-1-rB:ℕ):ℤ)+(a9:ℤ)*((2*K0-2-rB:ℕ):ℤ)-(a9:ℤ)*(a8:ℤ)) +
         ((a9:ℤ)+(a8:ℤ))*(p:ℤ) =
         (a8:ℤ)*((2*k0-1-a7:ℕ):ℤ)+(a9:ℤ)*((2*k0-2-a7:ℕ):ℤ)-(a9:ℤ)*(a8:ℤ):=by
        linear_combination (a8:ℤ)*fv+(a9:ℤ)*fN
       linarith only[fs]
      have g8:(ug0 a9 (2*K0-1-rB) a8 (2*K0-2-rB):ℚ) +
        ((a9:ℚ)+(a8:ℚ))*(p:ℚ)<=
        (ug0 a9 (2*k0-1-a7) a8 (2*k0-2-a7):ℚ):=by exact_mod_cast hre
      have hmul:=mul_le_mul_of_nonneg_left g8 (show (0:ℚ)<=(c.vrh:ℚ) by positivity)
      linarith only[hmul]
    ·exact le_rfl
   have bW:(if c.hasDStar=true then
     (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff K0 rB:ℚ) +
     ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(dStarEff:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0)<=
     (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff k0 a7:ℚ) else 0):=by
    split_ifs with aR
    ·have bm:dStarEff+3<=K0:=by dsimp[K0,dStarEff];rw[if_pos aR];clear * - aR;split_ifs<;>omega
     have h1:=kLy c.mode c.dg dStarEff K0 rB aU (aT aR) aL aN bm
     have h2:=kLy c.mode c.dg dStarEff k0 a7 aU (aT aR) aL aN (by clear * - aY bm;omega)
     rw[h1,h2]
     have cT:dStarEff*c.dg<=2*c.dg*K0+dStarEff*rB:=by nlinarith only[bm]
     have cH:dStarEff*c.dg<=2*c.dg*k0+dStarEff*a7:=by nlinarith only[bm,aY]
     have bH:(2*c.dg*K0+dStarEff*rB-dStarEff*c.dg) +
       (c.dg*p+(c.dg+dStarEff)*q)=2*c.dg*k0+dStarEff*a7-dStarEff*c.dg:=by
      zify [cT,cH]
      have gK:(q:ℤ)=(a7:ℤ)-(rB:ℤ):=by clear * - aA;omega
      have fQ:(p:ℤ)+(q:ℤ)=2*((k0:ℤ)-(K0:ℤ)):=by clear * - fh aY;omega
      linear_combination (c.dg:ℤ)*fQ+(dStarEff:ℤ)*gK
     have gl:((2*c.dg*K0+dStarEff*rB-dStarEff*c.dg:ℕ):ℚ) +
       ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(dStarEff:ℚ))*(q:ℚ)) =
       ((2*c.dg*k0+dStarEff*a7-dStarEff*c.dg:ℕ):ℚ):=by exact_mod_cast bH
     have hmul:=congrArg ((c.vrf0:ℚ) * ·) gl
     linarith only[hmul]
    ·exact le_rfl
   have eF:(0:ℚ)<=(p:ℚ)/2:=by positivity
   have es:(0:ℚ)<=(q:ℚ)/2:=by positivity
   have dM:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have ch:(c.vx:ℚ)*(kgI 2 c.m c.s K0-kgI 2 c.m c.s (K0-1))*((k0-K0:ℕ):ℚ)<=
     (c.vlcg:ℚ)*(q:ℚ)+(c.vlch1:ℚ)*(p:ℚ)+(c.vlch2:ℚ)*(p:ℚ) +
     (if 1<=a9/\2<=a8 then ((a9:ℚ)+(a8:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0) +
     (if c.hasDStar=true then ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(dStarEff:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*(p:ℚ) else 0):=by
    rw[bl]
    have hA:=mul_le_mul_of_nonneg_right fD eF
    have hB:=mul_le_mul_of_nonneg_right fi es
    split_ifs at hA hB ⊢<;>linarith only[hA,hB]
   have cw:=mul_le_mul_of_nonneg_left cm dM
   have h1:=mul_le_mul_of_nonneg_left dL (show (0:ℚ)<=(c.vlcg:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left cB (show (0:ℚ)<=(c.vlch1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left cN (show (0:ℚ)<=(c.vlch2:ℚ) by positivity)
   have h4:(if c.mode=2 then (c.vh11:ℚ)*((2*K0-2-rB:ℕ):ℚ)+(c.vh11:ℚ)*(p:ℚ) else 0)<=
     (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-a7:ℕ):ℚ) else 0):=by
    split_ifs
    ·have:=mul_le_mul_of_nonneg_left dI (show (0:ℚ)<=(c.vh11:ℚ) by positivity);linarith only[this]
    ·exact le_rfl
   have ite_sum (P:Prop) [Decidable P] (a b:ℚ) :
     (if P then a+b else 0)=(if P then a else 0)+(if P then b else 0):=by
    split <;> simp
   rw[ite_sum] at h4 dB bW
   linarith only[hα_max,hbase,bG,cw,ch,h1,h2,h3,h4,dB,bW]
 let L (x y:ℚ):ℚ:=
  (c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
  (c.vg:ℚ)*(y*(wY:ℚ)/(N:ℚ)) +
  (c.vh1:ℚ)*(((x-1-y)*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vh2:ℚ)*(((x-2-y)*(wY:ℚ)+2)/(N:ℚ)) +
  (c.vlcg:ℚ)*(((y-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ)) +
  (c.vlch1:ℚ)*(((x-1-y-(a9:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vlch2:ℚ)*(((x-2-y-(a8:ℚ))*(wY:ℚ)+2)/(N:ℚ)) +
  (if 1<=a9/\2<=a8 then
   (c.vrh:ℚ)*((((a8:ℚ)*(x-1-y)+(a9:ℚ)*(x-2-y)-(a9:ℚ)*(a8:ℚ))*(wY:ℚ) +
    ((a8:ℚ)+2*(a9:ℚ)))/(N:ℚ)) else 0) +
  (if c.hasDStar=true then
   (c.vrf0:ℚ)*((((c.dg:ℚ)*(x-(dStarEff:ℚ))+(dStarEff:ℚ)*y)*(wY:ℚ))/(N:ℚ)) else 0) +
  (if c.mode=2 then (c.vh11:ℚ)*(((x-4-y)*(wY:ℚ)+1)/(N:ℚ)) else 0)
 have a_:(c.vx:ℚ)*((∑ i:Idx,kgI 2 c.m c.s (k i))/(N:ℚ))<=L cVal cgVal:=by as_aux_lemma =>
  have ep: ∀ i:Idx,
    (c.vx:ℚ)*kgI 2 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0)<=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vg:ℚ)*((if i∈Az then (1:ℚ) else 0)*(rr i:ℚ)) +
    (c.vh1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1-rr i:ℕ):ℚ)) +
    (c.vh2:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-2-rr i:ℕ):ℚ)) +
    (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr i):ℕ):ℚ) +
    (c.vlch1:ℚ)*((2*k i-1-rr i-a9:ℕ):ℚ) +
    (c.vlch2:ℚ)*((2*k i-2-rr i-a8:ℕ):ℚ) +
    (if 1<=a9/\2<=a8 then (c.vrh:ℚ)*(ug0 a9 (2*k i-1-rr i) a8 (2*k i-2-rr i):ℚ) else 0) +
    (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff (k i) (rr i):ℚ) else 0) +
    (if c.mode=2 then (c.vh11:ℚ)*((2*k i-2-rr i:ℕ):ℚ) else 0):=
   fun i=> cq (k i) (rr i) (dW i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have cF:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=> ep i
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,ci] at cF
  have cx:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by simp[Finset.sum_ite_mem]
  have dN:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*(rr i:ℚ)) = ∑ i∈Az,(rr i:ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have cW:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1-rr i:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have dp:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-2-rr i:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[cx,dN,cW,dp] at cF
  have fk:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast gN
  have eU:(∑ i:Idx,if 1<=a9/\2<=a8 then
     (c.vrh:ℚ)*(ug0 a9 (2*k i-1-rr i) a8 (2*k i-2-rr i):ℚ) else 0)<=
    (if 1<=a9/\2<=a8 then (c.vrh:ℚ)*(((a8:ℚ)*(cVal-1-cgVal)+(a9:ℚ)*(cVal-2-cgVal) -
     (a9:ℚ)*(a8:ℚ))*(wY:ℚ)+((a8:ℚ)+2*(a9:ℚ))) else 0):=by
   split_ifs with hr
   ·rw[← Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hrh hr) (by positivity)
   ·simp
  have dQ:(∑ i:Idx,if c.hasDStar=true then
     (c.vrf0:ℚ)*(uja c.mode c.dg dStarEff (k i) (rr i):ℚ) else 0)<=
    (if c.hasDStar=true then (c.vrf0:ℚ)*(((c.dg:ℚ)*(cVal-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ)) else 0):=by
   split_ifs with aR
   ·rw[← Finset.mul_sum];exact mul_le_mul_of_nonneg_left (fB aR) (by positivity)
   ·simp
  have dK:(∑ i:Idx,if c.mode=2 then (c.vh11:ℚ)*((2*k i-2-rr i:ℕ):ℚ) else 0)<=
    (if c.mode=2 then (c.vh11:ℚ)*((cVal-4-cgVal)*(wY:ℚ)+1) else 0):=by
   split_ifs with bK
   ·rw[← Finset.mul_sum];exact mul_le_mul_of_nonneg_left (fW bK) (by positivity)
   ·simp
  have el:(c.vx:ℚ)*(∑ i:Idx,kgI 2 c.m c.s (k i))<=(N:ℚ)*L cVal cgVal:=by
   have go:(N:ℚ)*L cVal cgVal =
     (N:ℚ)*((c.unNum:ℚ)/(mDen:ℚ))-(c.ua:ℚ)*(A:ℚ) +
     (c.vg:ℚ)*(cgVal*(wY:ℚ)) +
     (c.vh1:ℚ)*((cVal-1-cgVal)*(wY:ℚ)+1) +
     (c.vh2:ℚ)*((cVal-2-cgVal)*(wY:ℚ)+2) +
     (c.vlcg:ℚ)*((cgVal-(c.dg:ℚ))*(wY:ℚ)) +
     (c.vlch1:ℚ)*((cVal-1-cgVal-(a9:ℚ))*(wY:ℚ)+1) +
     (c.vlch2:ℚ)*((cVal-2-cgVal-(a8:ℚ))*(wY:ℚ)+2) +
     (if 1<=a9/\2<=a8 then
      (c.vrh:ℚ)*(((a8:ℚ)*(cVal-1-cgVal)+(a9:ℚ)*(cVal-2-cgVal)-(a9:ℚ)*(a8:ℚ))*(wY:ℚ) +
       ((a8:ℚ)+2*(a9:ℚ))) else 0) +
     (if c.hasDStar=true then
      (c.vrf0:ℚ)*(((c.dg:ℚ)*(cVal-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ)) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*((cVal-4-cgVal)*(wY:ℚ)+1) else 0):=by
    have gq: ∀ a b:ℚ,(N:ℚ)*(a*(b/(N:ℚ)))=a*b:=fun a b=> by
     rw[← mul_assoc,mul_comm (N:ℚ) a,mul_assoc,mul_div_cancel₀ _ e5.ne']
    dsimp only[L];simp only[mul_add,mul_sub,mul_ite,mul_zero,gq]
   rw[go]
   have ha:=mul_le_mul_of_nonneg_left fk (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have h1:=mul_le_mul_of_nonneg_left hg (show (0:ℚ)<=(c.vg:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left gT (show (0:ℚ)<=(c.vh1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left gD (show (0:ℚ)<=(c.vh2:ℚ) by positivity)
   have h4:=mul_le_mul_of_nonneg_left ft (show (0:ℚ)<=(c.vlcg:ℚ) by positivity)
   have h5:=mul_le_mul_of_nonneg_left eB (show (0:ℚ)<=(c.vlch1:ℚ) by positivity)
   have h6:=mul_le_mul_of_nonneg_left eC (show (0:ℚ)<=(c.vlch2:ℚ) by positivity)
   linarith only[cF,ha,h1,h2,h3,h4,h5,h6,eU,dQ,dK]
  rw[← mul_div_assoc,div_le_iff₀' e5]
  exact el
 have aB: ∀ (cNum cDen cgNum cgDen:ℕ) (bD:0<cDen) (ef:0<cgDen),
   klo c cNum cDen cgNum cgDen=true →
   (c.m=0->L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ))<0)/\
   (0<c.m->L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ)) -
     (c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by as_aux_lemma =>
  intro cNum cDen cgNum cgDen bD ef hep
  have aV:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast bD
  have bE:(0:ℚ)<(cgDen:ℚ):=by exact_mod_cast ef
  unfold klo at hep;dsimp only at hep
  set cZ:ℤ:=(cNum:ℤ)*(cgDen:ℤ)
  set cgZ:ℤ:=(cgNum:ℤ)*(cDen:ℤ)
  set uZ:ℤ:=(cDen:ℤ)*(cgDen:ℤ)
  set linZ:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*uZ +
   (c.vg:ℤ)*(cgZ*(wY:ℤ)) +
   (c.vh1:ℤ)*((cZ-uZ-cgZ)*(wY:ℤ)+uZ) +
   (c.vh2:ℤ)*((cZ-2*uZ-cgZ)*(wY:ℤ)+2*uZ) +
   (c.vlcg:ℤ)*((cgZ-(c.dg:ℤ)*uZ)*(wY:ℤ)) +
   (c.vlch1:ℤ)*((cZ-(1+(a9:ℤ))*uZ-cgZ)*(wY:ℤ)+uZ) +
   (c.vlch2:ℤ)*((cZ-(2+(a8:ℤ))*uZ-cgZ)*(wY:ℤ)+2*uZ) +
   (if 1<=a9/\2<=a8 then
    (c.vrh:ℤ)*(((a8:ℤ)*(cZ-uZ-cgZ)+(a9:ℤ)*(cZ-2*uZ-cgZ) -
     (a9:ℤ)*(a8:ℤ)*uZ)*(wY:ℤ)+((a8:ℤ)+2*(a9:ℤ))*uZ) else 0) +
   (if c.hasDStar=true then
    (c.vrf0:ℤ)*(((c.dg:ℤ)*(cZ-(dStarEff:ℤ)*uZ)+(dStarEff:ℤ)*cgZ)*(wY:ℤ)) else 0) +
   (if c.mode=2 then (c.vh11:ℤ)*((cZ-4*uZ-cgZ)*(wY:ℤ)+uZ) else 0)
  have e9:(uZ:ℚ)=(cDen:ℚ)*(cgDen:ℚ):=by dsimp[uZ];push_cast;ring
  have dD:L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ)) =
    ((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(linZ:ℚ)*(mDen:ℚ))/((N:ℚ)*(mDen:ℚ)*(uZ:ℚ)):=by as_aux_lemma =>
   have bJ:(0:ℚ)<(uZ:ℚ):=by rw[e9];positivity
   have ao:(uZ:ℚ)≠0:=bJ.ne'
   have eN:(cNum:ℚ)/(cDen:ℚ)=(cZ:ℚ)/(uZ:ℚ):=by
    dsimp only[cZ,uZ];push_cast;field_simp[aV.ne',bE.ne']
   have aI:(cgNum:ℚ)/(cgDen:ℚ)=(cgZ:ℚ)/(uZ:ℚ):=by
    dsimp only[cgZ,uZ];push_cast;field_simp[aV.ne',bE.ne']
   rw[eN,aI,eq_div_iff (by positivity)]
   set cQ:ℚ:=(cZ:ℚ);set cgQ:ℚ:=(cgZ:ℚ);set uQ:ℚ:=(uZ:ℚ)
   have aZ: ∀ a b:ℚ,(a*(b/(N:ℚ)))*((N:ℚ)*(mDen:ℚ)*uQ)=(a*(b*uQ))*(mDen:ℚ):=
    fun a b=> by field_simp[e5.ne']
   have h0:((c.unNum:ℚ)/(mDen:ℚ))*((N:ℚ)*(mDen:ℚ)*uQ)=(c.unNum:ℚ)*(N:ℚ)*uQ:=by
    field_simp[ap.ne']
   have ha:((c.ua:ℚ)*((A:ℚ)/(N:ℚ)))*((N:ℚ)*(mDen:ℚ)*uQ)=((c.ua:ℚ)*(A:ℚ)*uQ)*(mDen:ℚ):=by
    rw[aZ];ring
   have h1:(cgQ/uQ*(wY:ℚ))*uQ=cgQ*(wY:ℚ):=by field_simp[ao]
   have h2:((cQ/uQ-1-cgQ/uQ)*(wY:ℚ)+1)*uQ=(cQ-uQ-cgQ)*(wY:ℚ)+uQ:=by
    field_simp[ao]
   have h3:((cQ/uQ-2-cgQ/uQ)*(wY:ℚ)+2)*uQ=(cQ-2*uQ-cgQ)*(wY:ℚ)+2*uQ:=by
    field_simp[ao]
   have h4:((cgQ/uQ-(c.dg:ℚ))*(wY:ℚ))*uQ=(cgQ-(c.dg:ℚ)*uQ)*(wY:ℚ):=by
    field_simp[ao]
   have h5:((cQ/uQ-1-cgQ/uQ-(a9:ℚ))*(wY:ℚ)+1)*uQ =
     (cQ-(1+(a9:ℚ))*uQ-cgQ)*(wY:ℚ)+uQ:=by field_simp[ao];ring
   have h6:((cQ/uQ-2-cgQ/uQ-(a8:ℚ))*(wY:ℚ)+2)*uQ =
     (cQ-(2+(a8:ℚ))*uQ-cgQ)*(wY:ℚ)+2*uQ:=by field_simp[ao];ring
   have h7:(((a8:ℚ)*(cQ/uQ-1-cgQ/uQ)+(a9:ℚ)*(cQ/uQ-2-cgQ/uQ) -
      (a9:ℚ)*(a8:ℚ))*(wY:ℚ)+((a8:ℚ)+2*(a9:ℚ)))*uQ =
     ((a8:ℚ)*(cQ-uQ-cgQ)+(a9:ℚ)*(cQ-2*uQ-cgQ)-(a9:ℚ)*(a8:ℚ)*uQ)*(wY:ℚ) +
      ((a8:ℚ)+2*(a9:ℚ))*uQ:=by field_simp[ao]
   have h8:(((c.dg:ℚ)*(cQ/uQ-(dStarEff:ℚ))+(dStarEff:ℚ)*(cgQ/uQ))*(wY:ℚ))*uQ =
     ((c.dg:ℚ)*(cQ-(dStarEff:ℚ)*uQ)+(dStarEff:ℚ)*cgQ)*(wY:ℚ):=by field_simp[ao]
   have h9:((cQ/uQ-4-cgQ/uQ)*(wY:ℚ)+1)*uQ=(cQ-4*uQ-cgQ)*(wY:ℚ)+uQ:=by
    field_simp[ao]
   have eQ:(linZ:ℚ) =
     -(c.ua:ℚ)*(A:ℚ)*uQ +
     (c.vg:ℚ)*(cgQ*(wY:ℚ)) +
     (c.vh1:ℚ)*((cQ-uQ-cgQ)*(wY:ℚ)+uQ) +
     (c.vh2:ℚ)*((cQ-2*uQ-cgQ)*(wY:ℚ)+2*uQ) +
     (c.vlcg:ℚ)*((cgQ-(c.dg:ℚ)*uQ)*(wY:ℚ)) +
     (c.vlch1:ℚ)*((cQ-(1+(a9:ℚ))*uQ-cgQ)*(wY:ℚ)+uQ) +
     (c.vlch2:ℚ)*((cQ-(2+(a8:ℚ))*uQ-cgQ)*(wY:ℚ)+2*uQ) +
     (if 1<=a9/\2<=a8 then
      (c.vrh:ℚ)*(((a8:ℚ)*(cQ-uQ-cgQ)+(a9:ℚ)*(cQ-2*uQ-cgQ) -
       (a9:ℚ)*(a8:ℚ)*uQ)*(wY:ℚ)+((a8:ℚ)+2*(a9:ℚ))*uQ) else 0) +
     (if c.hasDStar=true then
      (c.vrf0:ℚ)*(((c.dg:ℚ)*(cQ-(dStarEff:ℚ)*uQ)+(dStarEff:ℚ)*cgQ)*(wY:ℚ)) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*((cQ-4*uQ-cgQ)*(wY:ℚ)+uQ) else 0):=by
    dsimp only[linZ,cQ,cgQ,uQ];simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,
     Int.cast_natCast,Int.cast_ofNat,Int.cast_one,Int.cast_ite,Int.cast_zero]
   dsimp only[L]
   rw[eQ]
   have aJ: ∀ x y:ℚ,(x+y)*((N:ℚ)*(mDen:ℚ)*uQ) =
     x*((N:ℚ)*(mDen:ℚ)*uQ)+y*((N:ℚ)*(mDen:ℚ)*uQ):=fun _ _=> add_mul _ _ _
   have eA: ∀ x y:ℚ,(x-y)*((N:ℚ)*(mDen:ℚ)*uQ) =
     x*((N:ℚ)*(mDen:ℚ)*uQ)-y*((N:ℚ)*(mDen:ℚ)*uQ):=fun _ _=> sub_mul _ _ _
   have bM: ∀ (P:Prop) [Decidable P] (x:ℚ),
     (if P then x else 0)*((N:ℚ)*(mDen:ℚ)*uQ) =
     if P then x*((N:ℚ)*(mDen:ℚ)*uQ) else 0:=fun P _ x=> by rw[ite_mul,zero_mul]
   have aj: ∀ x y:ℚ,(x+y)*(mDen:ℚ)=x*(mDen:ℚ)+y*(mDen:ℚ):=fun _ _=> add_mul _ _ _
   have bo: ∀ (P:Prop) [Decidable P] (x:ℚ),
     (if P then x else 0)*(mDen:ℚ)=if P then x*(mDen:ℚ) else 0:=fun P _ x=> by rw[ite_mul,zero_mul]
   conv_lhs=>
    rw[aJ,aJ,aJ,aJ,aJ,aJ,aJ,aJ,aJ,eA]
    rw[bM,bM,bM]
    rw[h0,ha,aZ,aZ,aZ,aZ,aZ,aZ,aZ,aZ,aZ]
    rw[h1,h2,h3,h4,h5,h6,h7,h8,h9]
   conv_rhs=>
    rw[aj,aj,aj,aj,aj,aj,aj,aj,aj]
    rw[bo,bo,bo]
   simp only[neg_mul,sub_eq_add_neg,add_assoc]
  constructor
  ·intro hm0
   have aP:(c.m == 0)=true:=beq_iff_eq.mpr hm0
   rw[if_pos aP] at hep
   have hZ:c.unNum*(N:ℤ)*uZ+linZ<0:=by
    have h':=decide_eq_true_eq.mp hep
    simpa [linZ,cZ,cgZ,uZ,a9,a8,dStarEff,decide_eq_true_eq,beq_iff_eq] using h'
   have bF:(mDen:ℚ)=1:=by rw[ak];simp[aP]
   rw[dD,bF,mul_one,mul_one]
   have bJ:(0:ℚ)<(uZ:ℚ):=by rw[e9];positivity
   exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
  ·intro am
   have aP:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt am)
   rw[if_neg (by simp[aP])] at hep
   have hδD:0<c.δDen:=by by_contra h;simp[Nat.ne_of_gt am,show c.δDen=0 by omega] at h6
   have hδDQ:(0:ℚ)<(c.δDen:ℚ):=by exact_mod_cast hδD
   have hZ:=decide_eq_true_eq.mp hep
   have hv:=klu 2 c.m c.s am cNum cDen (by exact_mod_cast bD)
   simp only[Int.cast_natCast] at hv
   have aO:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by rw[ak];simp[aP]
   have dP:(kgK c.m cDen:ℚ)=(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by
    unfold kgK;rw[aO];push_cast;ring
   have bJ:(0:ℚ)<(uZ:ℚ):=by rw[e9];positivity
   have dC:L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ)) -
      (c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) =
     (((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
      (c.vx:ℚ)*(kle 2 c.m c.s cNum cDen:ℚ)*(cgDen:ℚ)) /
     ((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(uZ:ℚ)):=by
    rw[dD,← hv,dP,e9]
    field_simp[e5.ne',ap.ne',aV.ne',bE.ne',bP.ne']
   rw[dC]
   have eo:(0:ℚ)<(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(uZ:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) = -((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ eo hδDQ]
   have hZ':((c.unNum*(N:ℤ)*uZ+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
     (c.vx:ℤ)*kle 2 c.m c.s cNum cDen*(cgDen:ℤ))*(c.δDen:ℤ) <
     -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*mDen*(8*(wY:ℤ)*(cDen:ℤ))*uZ)):=by
    rw[ak]
    simpa [linZ,cZ,cgZ,uZ,a9,a8,dStarEff,aP,decide_eq_true_eq,beq_iff_eq] using hZ
   have hQ:(((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
     (c.vx:ℚ)*(kle 2 c.m c.s cNum cDen:ℚ)*(cgDen:ℚ))*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(uZ:ℚ))):=by
    exact_mod_cast hZ'
   rw[neg_mul];exact hQ
 set capCg:ℕ:=max (2+a8) (1+a9)
 set cLoQ:ℚ:=(c.cLoNum:ℚ)/(c.cLoDen:ℚ)
 set cHiQ:ℚ:=(c.cHiNum:ℚ)/(c.cHiDen:ℚ)
 set cgMax:=fun (x:ℚ)=> max (c.dg:ℚ) (x-(capCg:ℚ)+2/(wY:ℚ))
 have aQ: ∀ (cNum cDen:ℕ) (bD:0<cDen),
   let den:=wY*cDen
   let lhs:=wY*cNum+2*cDen
   let rhs:=(c.dg+capCg)*den
   let pr:ℕ × ℕ:=if lhs<=rhs then (c.dg,1) else (lhs-capCg*den,den)
   0<pr.2/\(pr.1:ℚ)/(pr.2:ℚ)=cgMax ((cNum:ℚ)/(cDen:ℚ)):=by as_aux_lemma =>
  intro cNum cDen bD
  dsimp only[cgMax]
  have aV:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast bD
  have bZ:0<wY*cDen:=Nat.mul_pos (by norm_num[wY]) bD
  split_ifs with hle
  ·refine ⟨by norm_num,?_⟩
   rw[Nat.cast_one,div_one]
   symm;apply max_eq_left
   have hQ:(wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ)<=((c.dg:ℚ)+(capCg:ℚ))*((wY:ℚ)*(cDen:ℚ)):=by
    exact_mod_cast hle
   have h1:(cNum:ℚ)/(cDen:ℚ)-(capCg:ℚ)+2/(wY:ℚ) =
     ((wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ)-(capCg:ℚ)*((wY:ℚ)*(cDen:ℚ)))/((wY:ℚ)*(cDen:ℚ)):=by
    field_simp[aV.ne',bP.ne'];ring
   rw[h1,div_le_iff₀ (by positivity)];linarith only[hQ]
  ·refine ⟨bZ,?_⟩
   have dj:(c.dg+capCg)*(wY*cDen)<wY*cNum+2*cDen:=Nat.lt_of_not_ge hle
   have hsub:capCg*(wY*cDen)<=wY*cNum+2*cDen:=
    (Nat.mul_le_mul_right (wY*cDen) (Nat.le_add_left capCg c.dg)).trans dj.le
   have hQ:((c.dg:ℚ)+(capCg:ℚ))*((wY:ℚ)*(cDen:ℚ))<(wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ):=by
    exact_mod_cast dj
   have h1:((wY*cNum+2*cDen-capCg*(wY*cDen):ℕ):ℚ)/((wY*cDen:ℕ):ℚ) =
     (cNum:ℚ)/(cDen:ℚ)-(capCg:ℚ)+2/(wY:ℚ):=by
    rw[Nat.cast_sub hsub];push_cast;field_simp[aV.ne',bP.ne'];ring
   rw[h1];symm;apply max_eq_right
   have h2:(cNum:ℚ)/(cDen:ℚ)-(capCg:ℚ)+2/(wY:ℚ) =
     ((wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ)-(capCg:ℚ)*((wY:ℚ)*(cDen:ℚ)))/((wY:ℚ)*(cDen:ℚ)):=by
    field_simp[aV.ne',bP.ne'];ring
   rw[h2,le_div_iff₀ (by positivity)];linarith only[hQ]
 have dH:=aQ c.cLoNum c.cLoDen ba
 have cP:=aQ c.cHiNum c.cHiDen b9
 have eL:=aB c.cLoNum c.cLoDen c.dg 1 ba (by norm_num) hep0
 have eV:=aB c.cLoNum c.cLoDen _ _ ba dH.1 hep1
 have ew:=aB c.cHiNum c.cHiDen c.dg 1 b9 (by norm_num) hep2
 have eT:=aB c.cHiNum c.cHiDen _ _ b9 cP.1 hep3
 rw[Nat.cast_one,div_one] at eL ew
 rw[dH.2] at eV
 rw[cP.2] at eT
 set t:ℚ:=(cVal-cLoQ)/(cHiQ-cLoQ)
 have cg:0<=t:=div_nonneg (sub_nonneg.mpr eW) (sub_pos.mpr be).le
 have c9:t<=1:=(div_le_one (sub_pos.mpr be)).mpr (sub_le_sub_right fM _)
 have aq:cVal=(1-t)*cLoQ+t*cHiQ:=by
  have bu:cHiQ-cLoQ≠0:=(sub_pos.mpr be).ne'
  dsimp only[t];field_simp[bu];ring
 have aF:cgVal<=(1-t)*cgMax cLoQ+t*cgMax cHiQ:=by as_aux_lemma =>
  refine dV.trans ?_
  apply max_le
  ·have h1:(c.dg:ℚ)<=cgMax cLoQ:=le_max_left _ _
   have h2:(c.dg:ℚ)<=cgMax cHiQ:=le_max_left _ _
   have bF:=mul_le_mul_of_nonneg_left h1 (by linarith only[c9]:(0:ℚ)<=1-t)
   have bK:=mul_le_mul_of_nonneg_left h2 cg
   linarith only[bF,bK]
  ·have h1:cLoQ-(capCg:ℚ)+2/(wY:ℚ)<=cgMax cLoQ:=le_max_right _ _
   have h2:cHiQ-(capCg:ℚ)+2/(wY:ℚ)<=cgMax cHiQ:=le_max_right _ _
   have bF:=mul_le_mul_of_nonneg_left h1 (by linarith only[c9]:(0:ℚ)<=1-t)
   have bK:=mul_le_mul_of_nonneg_left h2 cg
   rw[aq];linarith only[bF,bK]
 have aH: ∀ x₁ y₁ x₂ y₂ s:ℚ,L ((1-s)*x₁+s*x₂) ((1-s)*y₁+s*y₂) =
   (1-s)*L x₁ y₁+s*L x₂ y₂:=by as_aux_lemma =>
  intro x₁ y₁ x₂ y₂ s
  have e8: ∀ a:ℚ,a=(1-s)*a+s*a:=fun a=> by ring
  have hadd: ∀ a₁ a₂ b₁ b₂:ℚ,((1-s)*a₁+s*a₂)+((1-s)*b₁+s*b₂) =
    (1-s)*(a₁+b₁)+s*(a₂+b₂):=fun _ _ _ _=> by ring
  have aM: ∀ a₁ a₂ k:ℚ,((1-s)*a₁+s*a₂)+k=(1-s)*(a₁+k)+s*(a₂+k):=
   fun _ _ _=> by ring
  have av: ∀ k a₁ a₂:ℚ,k*((1-s)*a₁+s*a₂)=(1-s)*(k*a₁)+s*(k*a₂):=
   fun _ _ _=> by ring
  have aj: ∀ k a₁ a₂:ℚ,((1-s)*a₁+s*a₂)*k=(1-s)*(a₁*k)+s*(a₂*k):=
   fun _ _ _=> by ring
  have hdiv: ∀ k a₁ a₂:ℚ,((1-s)*a₁+s*a₂)/k=(1-s)*(a₁/k)+s*(a₂/k):=
   fun _ _ _=> by ring
  have dA: ∀ (P:Prop) [Decidable P] (a₁ a₂:ℚ),
    (if P then (1-s)*a₁+s*a₂ else 0)=(1-s)*(if P then a₁ else 0)+s*(if P then a₂ else 0):=by
   intro P _ a₁ a₂;split_ifs<;>ring
  have t0:(c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) =
    (1-s)*((c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))) +
    s*((c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))):=e8 _
  have t1:((1-s)*y₁+s*y₂)*(wY:ℚ)/(N:ℚ) =
    (1-s)*(y₁*(wY:ℚ)/(N:ℚ))+s*(y₂*(wY:ℚ)/(N:ℚ)):=by rw[aj,hdiv]
  have t2:(((1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂))*(wY:ℚ)+1)/(N:ℚ) =
    (1-s)*(((x₁-1-y₁)*(wY:ℚ)+1)/(N:ℚ))+s*(((x₂-1-y₂)*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)=(1-s)*(x₁-1-y₁)+s*(x₂-1-y₂) by ring,
    aj,aM,hdiv]
  have t3:(((1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂))*(wY:ℚ)+2)/(N:ℚ) =
    (1-s)*(((x₁-2-y₁)*(wY:ℚ)+2)/(N:ℚ))+s*(((x₂-2-y₂)*(wY:ℚ)+2)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂)=(1-s)*(x₁-2-y₁)+s*(x₂-2-y₂) by ring,
    aj,aM,hdiv]
  have t4:(((1-s)*y₁+s*y₂-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ) =
    (1-s)*(((y₁-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ))+s*(((y₂-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ)):=by
   rw[show (1-s)*y₁+s*y₂-(c.dg:ℚ)=(1-s)*(y₁-(c.dg:ℚ))+s*(y₂-(c.dg:ℚ)) by ring,aj,hdiv]
  have t5:(((1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)-(a9:ℚ))*(wY:ℚ)+1)/(N:ℚ) =
    (1-s)*(((x₁-1-y₁-(a9:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
    s*(((x₂-1-y₂-(a9:ℚ))*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)-(a9:ℚ) =
     (1-s)*(x₁-1-y₁-(a9:ℚ))+s*(x₂-1-y₂-(a9:ℚ)) by ring,aj,aM,hdiv]
  have t6:(((1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂)-(a8:ℚ))*(wY:ℚ)+2)/(N:ℚ) =
    (1-s)*(((x₁-2-y₁-(a8:ℚ))*(wY:ℚ)+2)/(N:ℚ)) +
    s*(((x₂-2-y₂-(a8:ℚ))*(wY:ℚ)+2)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂)-(a8:ℚ) =
     (1-s)*(x₁-2-y₁-(a8:ℚ))+s*(x₂-2-y₂-(a8:ℚ)) by ring,aj,aM,hdiv]
  have t7:((((a8:ℚ)*((1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)) +
     (a9:ℚ)*((1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂))-(a9:ℚ)*(a8:ℚ))*(wY:ℚ) +
     ((a8:ℚ)+2*(a9:ℚ)))/(N:ℚ)) =
    (1-s)*((((a8:ℚ)*(x₁-1-y₁)+(a9:ℚ)*(x₁-2-y₁)-(a9:ℚ)*(a8:ℚ))*(wY:ℚ) +
     ((a8:ℚ)+2*(a9:ℚ)))/(N:ℚ)) +
    s*((((a8:ℚ)*(x₂-1-y₂)+(a9:ℚ)*(x₂-2-y₂)-(a9:ℚ)*(a8:ℚ))*(wY:ℚ) +
     ((a8:ℚ)+2*(a9:ℚ)))/(N:ℚ)):=by
   rw[show (a8:ℚ)*((1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)) +
      (a9:ℚ)*((1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂))-(a9:ℚ)*(a8:ℚ) =
     (1-s)*((a8:ℚ)*(x₁-1-y₁)+(a9:ℚ)*(x₁-2-y₁)-(a9:ℚ)*(a8:ℚ)) +
     s*((a8:ℚ)*(x₂-1-y₂)+(a9:ℚ)*(x₂-2-y₂)-(a9:ℚ)*(a8:ℚ)) by ring,
    aj,aM,hdiv]
  have t8:((((c.dg:ℚ)*((1-s)*x₁+s*x₂-(dStarEff:ℚ)) +
     (dStarEff:ℚ)*((1-s)*y₁+s*y₂))*(wY:ℚ))/(N:ℚ)) =
    (1-s)*((((c.dg:ℚ)*(x₁-(dStarEff:ℚ))+(dStarEff:ℚ)*y₁)*(wY:ℚ))/(N:ℚ)) +
    s*((((c.dg:ℚ)*(x₂-(dStarEff:ℚ))+(dStarEff:ℚ)*y₂)*(wY:ℚ))/(N:ℚ)):=by
   rw[show (c.dg:ℚ)*((1-s)*x₁+s*x₂-(dStarEff:ℚ))+(dStarEff:ℚ)*((1-s)*y₁+s*y₂) =
     (1-s)*((c.dg:ℚ)*(x₁-(dStarEff:ℚ))+(dStarEff:ℚ)*y₁) +
     s*((c.dg:ℚ)*(x₂-(dStarEff:ℚ))+(dStarEff:ℚ)*y₂) by ring,aj,hdiv]
  have t9:(((1-s)*x₁+s*x₂-4-((1-s)*y₁+s*y₂))*(wY:ℚ)+1)/(N:ℚ) =
    (1-s)*(((x₁-4-y₁)*(wY:ℚ)+1)/(N:ℚ))+s*(((x₂-4-y₂)*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-4-((1-s)*y₁+s*y₂)=(1-s)*(x₁-4-y₁)+s*(x₂-4-y₂) by ring,
    aj,aM,hdiv]
  dsimp only[L]
  conv_lhs=>
   rw[t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
   rw[av,av,av,av,av,av,av,av,av]
   rw[dA,dA,dA]
   rw[hadd,hadd,hadd,hadd,hadd,hadd,hadd,hadd,hadd]
 have bA: ∀ B:ℚ,
   L cLoQ (c.dg:ℚ)<B->L cLoQ (cgMax cLoQ)<B →
   L cHiQ (c.dg:ℚ)<B->L cHiQ (cgMax cHiQ)<B →
   L cVal cgVal<B:=by as_aux_lemma =>
  intro B hb0 hb1 hb2 hb3
  have bj:L cVal ((1-t)*cgMax cLoQ+t*cgMax cHiQ)<B:=by
   rw[aq,aH];exact u0C cg c9 hb1 hb3
  have bq:L cVal (c.dg:ℚ)<B:=by
   have:(c.dg:ℚ)=(1-t)*(c.dg:ℚ)+t*(c.dg:ℚ):=by ring
   rw[aq,this,aH];exact u0C cg c9 hb0 hb2
  set yTop:ℚ:=(1-t)*cgMax cLoQ+t*cgMax cHiQ
  by_cases bH:(c.dg:ℚ)=yTop
  ·have aI:cgVal=(c.dg:ℚ):=le_antisymm (aF.trans bH.ge) aD
   rwa [aI]
  ·have aX:(c.dg:ℚ)<yTop:=lt_of_le_of_ne (aD.trans aF) bH
   set u:ℚ:=(cgVal-(c.dg:ℚ))/(yTop-(c.dg:ℚ))
   have eJ:0<=u:=div_nonneg (sub_nonneg.mpr aD) (sub_pos.mpr aX).le
   have eR:u<=1:=(div_le_one (sub_pos.mpr aX)).mpr (sub_le_sub_right aF _)
   have bL:cgVal=(1-u)*(c.dg:ℚ)+u*yTop:=by
    have bu:yTop-(c.dg:ℚ)≠0:=(sub_pos.mpr aX).ne'
    dsimp only[u];field_simp[bu];ring
   have bN:cVal=(1-u)*cVal+u*cVal:=by ring
   rw[bN,bL,aH];exact u0C eJ eR bq bj
 constructor
 ·intro hm0
  have dk:c.vx=0:=by by_contra hne;simp[hm0,hne] at h5
  have bf:L cVal cgVal<0:=bA 0 (eL.1 hm0) (eV.1 hm0) (ew.1 hm0) (eT.1 hm0)
  have gb:(0:ℚ)<=L cVal cgVal:=by simpa [dk] using a_
  exact (not_lt_of_ge gb) bf
 ·intro am
  have aP:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt am)
  have e7:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt am,show c.vx=0 by clear * - h;omega] at h6
  have eh:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast e7
  have gh:=u9G 2 c.m c.s am eW fM be
  set vLo:ℚ:=vquotLbQ 2 c.m c.s cLoQ
  set vHi:ℚ:=vquotLbQ 2 c.m c.s cHiQ
  set B:ℚ:= -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))
  have bj:L cVal ((1-t)*cgMax cLoQ+t*cgMax cHiQ)-(c.vx:ℚ)*((1-t)*vLo+t*vHi)<B:=by as_aux_lemma =>
   rw[aq,aH]
   have dF:=u0C cg c9 (eV.2 am) (eT.2 am)
   linarith only[dF]
  have bq:L cVal (c.dg:ℚ)-(c.vx:ℚ)*((1-t)*vLo+t*vHi)<B:=by as_aux_lemma =>
   have:(c.dg:ℚ)=(1-t)*(c.dg:ℚ)+t*(c.dg:ℚ):=by ring
   rw[aq,this,aH]
   have dF:=u0C cg c9 (eL.2 am) (ew.2 am)
   linarith only[dF]
  have bf:L cVal cgVal-(c.vx:ℚ)*((1-t)*vLo+t*vHi)<B:=by as_aux_lemma =>
   set yTop:ℚ:=(1-t)*cgMax cLoQ+t*cgMax cHiQ
   by_cases bH:(c.dg:ℚ)=yTop
   ·have aI:cgVal=(c.dg:ℚ):=le_antisymm (aF.trans bH.ge) aD
    rwa [aI]
   ·have aX:(c.dg:ℚ)<yTop:=lt_of_le_of_ne (aD.trans aF) bH
    set u:ℚ:=(cgVal-(c.dg:ℚ))/(yTop-(c.dg:ℚ))
    have eJ:0<=u:=div_nonneg (sub_nonneg.mpr aD) (sub_pos.mpr aX).le
    have eR:u<=1:=(div_le_one (sub_pos.mpr aX)).mpr (sub_le_sub_right aF _)
    have bL:cgVal=(1-u)*(c.dg:ℚ)+u*yTop:=by
     have bu:yTop-(c.dg:ℚ)≠0:=(sub_pos.mpr aX).ne'
     dsimp only[u];field_simp[bu];ring
    have bN:cVal=(1-u)*cVal+u*cVal:=by ring
    rw[bN,bL,aH]
    have dF:=u0C eJ eR bq bj
    linarith only[dF]
  rw[if_neg (by simp[aP])] at hcap
  refine ⟨?_,hcap⟩
  have h1:(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) <
    (c.vx:ℚ)*(vquotLbQ 2 c.m c.s cVal-(∑ i:Idx,kgI 2 c.m c.s (k i))/(N:ℚ)):=by as_aux_lemma =>
   dsimp only[B,vLo,vHi] at bf
   have gp:=mul_le_mul_of_nonneg_left gh eh.le
   linarith only[bf,a_,gp]
  exact lt_of_mul_lt_mul_left h1 eh.le
