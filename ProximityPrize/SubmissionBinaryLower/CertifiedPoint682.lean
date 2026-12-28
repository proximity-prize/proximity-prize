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
theorem KcW (c:T2Cert) (a7:klp c=true)
  (cVal:ℚ) (bE:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=cVal)
  (bO:cVal<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ))
  (Az:Finset Idx) (cH:A<=Az.card)
  (k:Idx->ℕ)
  (cs:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=(cVal-1)*(wY:ℚ)+1)
  (cN:(∑ i∈Az,((2*k i-2:ℕ):ℚ))<=(cVal-2)*(wY:ℚ)+2)
  (bZ:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=(cVal-1-(c.d1:ℚ))*(wY:ℚ)+1)
  (ch:(∑ i:Idx,((2*k i-2-c.d2:ℕ):ℚ))<=(cVal-2-(c.d2:ℚ))*(wY:ℚ)+2)
  (bG:1<=c.d1/\2<=c.d2 →
   (∑ i:Idx,(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ))<=
    ((c.d2:ℚ)*(cVal-1)+(c.d1:ℚ)*(cVal-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
     ((c.d2:ℚ)+2*(c.d1:ℚ))):
  (c.m=0->False)/\
  (0<c.m →
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 2 c.m c.s cVal-(∑ i:Idx,kgI 2 c.m c.s (k i))/(N:ℚ)/\
   kl6 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true):=by
 unfold klp at a7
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
 by_cases h4:(c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true
 ·rw[if_pos h4] at a7;cases a7
 rw[if_neg h4] at a7
 have aO:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by omega] at h1
 have aM:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by omega] at h1
 have bB:(c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen:=by
  have h':decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)=true:=by
   cases hb:decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)
   ·simp[hb] at h2
   ·rfl
  exact decide_eq_true_eq.mp h'
 have ba:(0:ℚ)<(c.cLoDen:ℚ):=by exact_mod_cast aO
 have a_:(0:ℚ)<(c.cHiDen:ℚ):=by exact_mod_cast aM
 have am:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
  rw[div_lt_div_iff₀ ba a_];exact_mod_cast bB
 simp only[Bool.and_eq_true] at a7
 rcases a7 with ⟨⟨⟨hslope,hpt⟩,⟨hepLo,hepHi⟩⟩,hcap⟩
 set K0:ℕ:=max c.d1 c.d2+3
 set mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 have av:0 < mDen:=by
  dsimp[mDen];split_ifs with hm0
  ·norm_num
  ·have:0<c.m:=Nat.pos_of_ne_zero (fun h=> by simp[h] at hm0);positivity
 have a9:(0:ℚ)<(mDen:ℚ):=by exact_mod_cast av
 have b7:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have aF:(Fintype.card Idx:ℚ)=(N:ℚ):=by
  have:Fintype.card Idx=N:=by rw[BinaryIRSProfile.card_index];rfl
  exact_mod_cast this
 have ao: ∀ k0:ℕ,(c.vx:ℚ)*((ujd 2 c.m c.s k0:ℚ)/(mDen:ℚ)) =
   (c.vx:ℚ)*kgI 2 c.m c.s k0:=by
  intro k0
  by_cases hm0:c.m=0
  ·have aS:c.vx=0:=by by_contra hne;simp[hm0,hne] at h3
   simp[aS]
  ·have a8:0<c.m:=Nat.pos_of_ne_zero hm0
   have bV:(c.m == 0)=false:=beq_false_of_ne hm0
   have ab:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[mDen];simp[bV]
   rw[ab,kLC 2 c.m c.s k0 a8]
 have aK: ∀ (k0:ℕ) (α:ℚ),(α=0\/α=1) →
   (c.vx:ℚ)*kgI 2 c.m c.s k0+(c.ua:ℚ)*α <=
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ)) +
   (c.vf2:ℚ)*(α*((2*k0-2:ℕ):ℚ)) +
   (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
   (c.vlc2:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) +
   (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
  have aw: ∀ k0≤K0,
    (c.vx:ℚ)*kgI 2 c.m c.s k0 +
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ))<=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
    (c.vlc2:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) +
    (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
   intro k0 hk0
   have hb:=decide_eq_true_eq.mp ((kLz _ _).mp hpt k0 (by omega))
   have hQ:((c.vx:ℚ)*(ujd 2 c.m c.s k0:ℚ) +
     (max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)) -
      (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) -
      (c.vlc2:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) -
      (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0))*(mDen:ℚ))<=
     (c.unNum:ℚ):=by
    have hZ:((c.vx:ℤ)*ujd 2 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k0-2:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (c.vlc2:ℤ)*((2*k0-2-c.d2:ℕ):ℤ) -
       (if 1<=c.d1/\2<=c.d2 then (c.vres:ℤ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℤ) else 0))*mDen:ℚ)<=
      (c.unNum:ℚ):=by
     exact_mod_cast (by simpa [decide_eq_true_eq] using hb:
      (c.vx:ℤ)*ujd 2 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k0-2:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (c.vlc2:ℤ)*((2*k0-2-c.d2:ℕ):ℤ) -
       (if 1<=c.d1/\2<=c.d2 then (c.vres:ℤ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℤ) else 0))*mDen<=c.unNum)
    push_cast [Int.cast_max] at hZ
    split_ifs at hZ ⊢<;>linarith
   rw[← ao k0]
   have hdiv:=div_le_div_of_nonneg_right hQ a9.le
   rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ a9.ne'] at hdiv
   linarith
  intro k0 α hα
  have hα_max:(c.ua:ℚ)*α-(c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ))-(c.vf2:ℚ)*(α*((2*k0-2:ℕ):ℚ))<=
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)):=by
   rcases hα with rfl|rfl
   ·simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   ·simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0<=K0
  ·linarith [aw k0 hk0]
  ·have aG:K0<=k0:=by omega
   have hbase:=aw K0 le_rfl
   have aq:max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ))<=
     max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*K0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*K0-2:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:((2*K0-1:ℕ):ℚ)<=((2*k0-1:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-1<=2*k0-1)
    have h2:((2*K0-2:ℕ):ℚ)<=((2*k0-2:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-2<=2*k0-2)
    have bx:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
    have cy:=mul_le_mul_of_nonneg_left h2 (show (0:ℚ)<=(c.vf2:ℚ) by positivity)
    linarith only[bx,cy]
   have aI:=kLA 2 c.m c.s K0 k0 (by dsimp[K0];omega) aG
   have bQ:=decide_eq_true_eq.mp hslope
   have bF:(c.vx:ℚ)*(kgI 2 c.m c.s K0-kgI 2 c.m c.s (K0-1))<=
     2*(c.vlc1:ℚ)+2*(c.vlc2:ℚ) +
     (if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ) else 0):=by
    have h1:((c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ)))<=
      (2*(c.vlc1:ℚ)+2*(c.vlc2:ℚ) +
       (if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ) else 0))*(mDen:ℚ):=by
     have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ)<=
       ((2*(c.vlc1:ℤ)+2*(c.vlc2:ℤ) +
        if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℤ)+(c.d2:ℤ))*(c.vres:ℤ) else 0)*mDen:ℚ):=by
      exact_mod_cast (by simpa [decide_eq_true_eq] using bQ)
     push_cast at hZ
     split_ifs at hZ ⊢<;>linarith
    have h2:=div_le_div_of_nonneg_right h1 a9.le
    rw[mul_div_cancel_right₀ _ a9.ne'] at h2
    have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
      (c.vx:ℚ)*(kgI 2 c.m c.s K0-kgI 2 c.m c.s (K0-1)):=by
     rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,ao K0,ao (K0-1),← mul_sub]
    linarith
   have aW:((2*K0-1-c.d1:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)<=((2*k0-1-c.d1:ℕ):ℚ):=by
    exact_mod_cast (by dsimp[K0] at *;omega:(2*K0-1-c.d1)+2*(k0-K0)<=2*k0-1-c.d1)
   have b9:((2*K0-2-c.d2:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)<=((2*k0-2-c.d2:ℕ):ℚ):=by
    exact_mod_cast (by dsimp[K0] at *;omega:(2*K0-2-c.d2)+2*(k0-K0)<=2*k0-2-c.d2)
   have aA:(if 1<=c.d1/\2<=c.d2 then
     (c.vres:ℚ)*(ug0 c.d1 (2*K0-1) c.d2 (2*K0-2):ℚ) +
     2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ)*((k0-K0:ℕ):ℚ) else 0)<=
     (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
    split_ifs with hr
    ·have hre:ug0 c.d1 (2*K0-1) c.d2 (2*K0-2)+2*(c.d1+c.d2)*(k0-K0)<=
       ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):=by
      unfold ug0
      have bA:c.d1≠0:=by omega
      have bC:c.d2≠0:=by omega
      simp only[bA,bC,↓reduceIte]
      have cx:c.d1-(2*K0-1)=0:=by dsimp[K0];omega
      have cm:c.d2-(2*K0-2)=0:=by dsimp[K0];omega
      have cw:c.d1-(2*k0-1)=0:=by dsimp[K0] at aG;omega
      have cv:c.d2-(2*k0-2)=0:=by dsimp[K0] at aG;omega
      rw[cx,cm,cw,cv,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
      have cj:c.d1<=2*K0-2:=by dsimp[K0];omega
      have cF:c.d2<=2*K0-2:=by dsimp[K0];omega
      have cq:c.d1<=2*k0-2:=by omega
      have cB:c.d2<=2*k0-2:=by omega
      have bP:c.d1*c.d2<=c.d2*(2*K0-1)+c.d1*(2*K0-2):=by nlinarith only[cj,cF]
      have bL:c.d1*c.d2<=c.d2*(2*k0-1)+c.d1*(2*k0-2):=by nlinarith only[cq,cB]
      have be:K0<=k0:=aG
      zify [bP,bL,be,show 1<=2*K0 by dsimp[K0];omega,
       show 1<=2*k0 by dsimp[K0] at aG;omega,
       show 2<=2*K0 by dsimp[K0];omega,show 2<=2*k0 by dsimp[K0] at aG;omega]
      ring_nf;linarith
     have bW:(ug0 c.d1 (2*K0-1) c.d2 (2*K0-2):ℚ) +
       2*((c.d1:ℚ)+(c.d2:ℚ))*((k0-K0:ℕ):ℚ)<=
       (ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ):=by exact_mod_cast hre
     have hm:=mul_le_mul_of_nonneg_left bW (show (0:ℚ)<=(c.vres:ℚ) by positivity)
     linarith only[hm]
    ·exact le_rfl
   have aD:(0:ℚ)<=((k0-K0:ℕ):ℚ):=by positivity
   have aX:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have aJ:(0:ℚ)<=(c.vlc1:ℚ):=by positivity
   have aC:(0:ℚ)<=(c.vlc2:ℚ):=by positivity
   have aL:=mul_le_mul_of_nonneg_left aI aX
   have ap:=mul_le_mul_of_nonneg_right bF aD
   have aB:=mul_le_mul_of_nonneg_left aW aJ
   have aH:=mul_le_mul_of_nonneg_left b9 aC
   split_ifs at hbase aA ap ⊢ <;>
    linarith only[hα_max,hbase,aq,aL,ap,aB,aH,aA]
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
 have al:(c.vx:ℚ)*((∑ i:Idx,kgI 2 c.m c.s (k i))/(N:ℚ))<=L cVal:=by
  have bt: ∀ i:Idx,
    (c.vx:ℚ)*kgI 2 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0)<=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vf1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) +
    (c.vf2:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-2:ℕ):ℚ)) +
    (c.vlc1:ℚ)*((2*k i-1-c.d1:ℕ):ℚ)+(c.vlc2:ℚ)*((2*k i-2-c.d2:ℕ):ℚ) +
    (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ) else 0):=
   fun i=> aK (k i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have bj:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=> bt i
  simp only[Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,aF] at bj
  have aN:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by simp[Finset.sum_ite_mem]
  have aV:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-1:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have aP:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-2:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-2:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[aN,aV,aP] at bj
  have bI:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast cH
  have hres_sum:(∑ i:Idx,if 1<=c.d1/\2<=c.d2 then
     (c.vres:ℚ)*(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ) else 0)<=
    (if 1<=c.d1/\2<=c.d2 then
     (c.vres:ℚ)*(((c.d2:ℚ)*(cVal-1)+(c.d1:ℚ)*(cVal-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
      ((c.d2:ℚ)+2*(c.d1:ℚ))) else 0):=by
   split_ifs with hr
   ·rw[← Finset.mul_sum];exact mul_le_mul_of_nonneg_left (bG hr) (by positivity)
   ·simp
  have bo:(c.vx:ℚ)*(∑ i:Idx,kgI 2 c.m c.s (k i))<=(N:ℚ)*L cVal:=by
   have ci:(N:ℚ)*L cVal =
     (N:ℚ)*((c.unNum:ℚ)/(mDen:ℚ))-(c.ua:ℚ)*(A:ℚ) +
     (c.vf1:ℚ)*((cVal-1)*(wY:ℚ)+1) +
     (c.vf2:ℚ)*((cVal-2)*(wY:ℚ)+2) +
     (c.vlc1:ℚ)*((cVal-1-(c.d1:ℚ))*(wY:ℚ)+1) +
     (c.vlc2:ℚ)*((cVal-2-(c.d2:ℚ))*(wY:ℚ)+2) +
     (if 1<=c.d1/\2<=c.d2 then
      (c.vres:ℚ)*(((c.d2:ℚ)*(cVal-1)+(c.d1:ℚ)*(cVal-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
       ((c.d2:ℚ)+2*(c.d1:ℚ))) else 0):=by
    dsimp only[L];split_ifs<;>(field_simp[b7.ne'];try ring)
   rw[ci]
   have h1:=mul_le_mul_of_nonneg_left bI (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left cs (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left cN (show (0:ℚ)<=(c.vf2:ℚ) by positivity)
   have h4:=mul_le_mul_of_nonneg_left bZ (show (0:ℚ)<=(c.vlc1:ℚ) by positivity)
   have h5:=mul_le_mul_of_nonneg_left ch (show (0:ℚ)<=(c.vlc2:ℚ) by positivity)
   linarith
  rw[← mul_div_assoc,div_le_iff₀' b7]
  exact bo
 have aj: ∀ (x y t:ℚ),L ((1-t)*x+t*y)=(1-t)*L x+t*L y:=by
  intro x y t;dsimp only[L];split_ifs<;>ring
 set t:ℚ:=(cVal-(c.cLoNum:ℚ)/(c.cLoDen:ℚ)) /
   ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)-(c.cLoNum:ℚ)/(c.cLoDen:ℚ))
 have bN:0<=t:=div_nonneg (sub_nonneg.mpr bE) (sub_pos.mpr am).le
 have bK:t<=1:=(div_le_one (sub_pos.mpr am)).mpr (sub_le_sub_right bO _)
 have ak:cVal=(1-t)*((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=
  kLF am
 have aR: ∀ (cNum cDen:ℕ) (bu:0<cDen),klt c cNum cDen=true →
   (c.m=0->L ((cNum:ℚ)/(cDen:ℚ))<0)/\
   (0<c.m->L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by
  intro cNum cDen bu hep
  have bl:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast bu
  have bJ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  unfold klt at hep;dsimp only at hep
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
  have aU:L ((cNum:ℚ)/(cDen:ℚ)) =
    ((c.unNum:ℚ)*(N:ℚ)*(cDen:ℚ)+(linZ:ℚ)*(mDen:ℚ))/((N:ℚ)*(mDen:ℚ)*(cDen:ℚ)):=by
   dsimp only[L,linZ]
   split_ifs<;>(push_cast;field_simp[b7.ne',a9.ne',bl.ne'];ring)
  constructor
  ·intro hm0
   have ai:(c.m == 0)=true:=beq_iff_eq.mpr hm0
   rw[if_pos ai] at hep
   have hZ:c.unNum*(N:ℤ)*(cDen:ℤ)+linZ<0:=by
    simpa [linZ,decide_eq_true_eq] using decide_eq_true_eq.mp hep
   have bx:(mDen:ℚ)=1:=by dsimp[mDen];simp[ai]
   rw[aU,bx,mul_one,mul_one]
   exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
  ·intro a8
   have ai:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt a8)
   rw[if_neg (by simp[ai])] at hep
   have hδD:0<c.δDen:=by by_contra h;simp[Nat.ne_of_gt a8,show c.δDen=0 by omega] at h4
   have hδDQ:(0:ℚ)<(c.δDen:ℚ):=by exact_mod_cast hδD
   have hZ:=decide_eq_true_eq.mp hep
   have hv:=klu 2 c.m c.s a8 cNum cDen (by exact_mod_cast bu)
   simp only[Int.cast_natCast] at hv
   have ab:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[mDen];simp[ai]
   have aZ:(kgK c.m cDen:ℚ)=(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by
    unfold kgK;rw[ab];push_cast;ring
   have aT:L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) =
     (((c.unNum:ℚ)*(N:ℚ)*(cDen:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
      (c.vx:ℚ)*(kle 2 c.m c.s cNum cDen:ℚ)) /
     ((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ)):=by
    rw[aU,← hv,aZ];field_simp[b7.ne',a9.ne',bl.ne',bJ.ne']
   rw[aT]
   have bq:(0:ℚ)<(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) = -((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ bq hδDQ]
   have hQ:(((c.unNum:ℤ)*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
     (c.vx:ℤ)*kle 2 c.m c.s cNum cDen:ℚ)*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ))):=by
    have hZ':((c.unNum*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
      (c.vx:ℤ)*kle 2 c.m c.s cNum cDen)*(c.δDen:ℤ) <
      -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*mDen*(8*(wY:ℤ)*(cDen:ℤ))*(cDen:ℤ))):=by
     simpa [linZ,mDen,ai,decide_eq_true_eq] using hZ
    exact_mod_cast hZ'
   push_cast at hQ;linarith
 have c9:=aR c.cLoNum c.cLoDen aO hepLo
 have bM:=aR c.cHiNum c.cHiDen aM hepHi
 constructor
 ·intro hm0
  have aS:c.vx=0:=by by_contra hne;simp[hm0,hne] at h3
  have aQ:L cVal<0:=by rw[ak,aj];exact u0C bN bK (c9.1 hm0) (bM.1 hm0)
  have h0le:(0:ℚ)<=L cVal:=by simpa [aS] using al
  linarith
 ·intro a8
  have ai:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt a8)
  have bf:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt a8,show c.vx=0 by omega] at h4
  have bm:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast bf
  have cg:=u9G 2 c.m c.s a8 bE bO am
  have aQ:L cVal-(c.vx:ℚ)*vquotLbQ 2 c.m c.s cVal < -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=by
   have hlin:(1-t)*(L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))) +
     t*(L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))) <
     -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=
    u0C bN bK (c9.2 a8) (bM.2 a8)
   have bH:L cVal=(1-t)*L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=by
    rw[← aj,← ak]
   have aY:=mul_le_mul_of_nonneg_left cg bm.le
   linarith only[hlin,bH,aY]
  rw[if_neg (by simp[ai])] at hcap
  refine ⟨?_,hcap⟩
  have h1:(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) <
    (c.vx:ℚ)*(vquotLbQ 2 c.m c.s cVal-(∑ i:Idx,kgI 2 c.m c.s (k i))/(N:ℚ)):=by
   linarith only[aQ,al]
  exact lt_of_mul_lt_mul_left h1 bm.le
