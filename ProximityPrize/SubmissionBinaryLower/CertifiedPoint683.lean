import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.ukI
open Polynomial ubi ubw umb ucq
open ubl
open ukM (A)
open u1Q (enabled upper C6F u5v GA1 GA2 GA0)
open usf
open udo
open uke
open u1P
open ubx (Tg ufs)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
private lemma N4 (K0 rB k0 rr0 d:ℕ) (FRw:2*K0-rB<=2*k0-rr0) (hd:d+1<=2*K0-rB):
    (2*K0-1-rB-d)+((2*k0-rr0)-(2*K0-rB))<=2*k0-1-rr0-d:=by omega
private lemma N5 (K0 rB k0 rr0 d:ℕ) (FRw:2*K0-rB<=2*k0-rr0) (hd:d+2<=2*K0-rB):
    (2*K0-2-rB-d)+((2*k0-rr0)-(2*K0-rB))<=2*k0-2-rr0-d:=by omega
private lemma N2 (K0 rB k0 rr0:ℕ) (FRw:2*K0-rB<=2*k0-rr0) (hd:2<=2*K0-rB):
    (2*K0-2-rB)+((2*k0-rr0)-(2*K0-rB))<=2*k0-2-rr0:=by omega
private lemma N0 (K0 rB k0 rr0:ℕ) (FRw:2*K0-rB<=2*k0-rr0) (hd:1<=2*K0-rB):
    (2*K0-1-rB)+((2*k0-rr0)-(2*K0-rB))=2*k0-1-rr0:=by omega
private lemma N1 (K0 rB k0 rr0:ℕ) (FRw:2*K0-rB<=2*k0-rr0) (hd:2<=2*K0-rB):
    (2*K0-2-rB)+((2*k0-rr0)-(2*K0-rB))=2*k0-2-rr0:=by omega
private lemma N6 (a b d:ℕ) (h:a<=b):a-1-d<=b-1-d:=by omega
private lemma N7 (a b d:ℕ) (h:a<=b):a-2-d<=b-2-d:=by omega
private lemma Nr (K0 rB k0 rr0:ℕ) (FRw:2*K0-rB<=2*k0-rr0) (hp0:(2*k0-rr0)-(2*K0-rB)=0):
    2*k0-1-rr0=2*K0-1-rB:=by omega
private lemma Nt (K0 rB k0 rr0:ℕ) (FRw:2*K0-rB<=2*k0-rr0) (hp0:(2*k0-rr0)-(2*K0-rB)=0):
    2*k0-2-rr0=2*K0-2-rB:=by omega
private lemma Nn (P:Prop) [Decidable P] (a b:ℚ):
    (if P then a else 0)*b=if P then a*b else 0:=by split<;>simp
private lemma N8 (un N uZ lin ALb w8 cD vx vq cgD:ℚ)
    (hN:N ≠ 0) (hm:ALb ≠ 0) (hc:cD ≠ 0) (hcg:cgD ≠ 0) (hw:w8 ≠ 0) (hu:uZ=cD*cgD):
    (un*N*uZ+lin*ALb)/(N*ALb*uZ) -vx*(vq/(N*ALb*(w8*cD)*cD))=
    ((un*N*uZ+lin*ALb)*(w8*cD) -vx*vq*cgD)/(N*ALb*(w8*cD)*uZ):=by
  subst hu;field_simp
theorem Rno (c:AX2) (AM9:G1E c=true)
  (AZp AXa:ℚ)
  (hlo:(c.AP8:ℚ)/(c.ANo:ℚ)<=AZp)
  (hhi:AZp<=(c.AIs:ℚ)/(c.AGM:ℚ))
  (A5g:(c.dg:ℚ)<=AXa)
  (A91:AXa<=max (c.dg:ℚ) (AZp-((max (2+(c.d2-c.dg)) (1+(c.d1-c.dg)):ℕ):ℚ)+2/(wY:ℚ)))
  (Az:Finset Idx) (hAz:A<=Az.card)
  (k rr:Idx->ℕ) (A93:∀ i,rr i<=2*k i)
  (hg:(∑ i∈Az,(rr i:ℚ))<=AXa*(wY:ℚ))
  (mZ:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))<=(AZp-1-AXa)*(wY:ℚ)+1)
  (hh2:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))<=(AZp-2-AXa)*(wY:ℚ)+2)
  (Qn:(∑ i:Idx,((ul8.charge c.d2 c.dg c.d1 (rr i):ℕ):ℚ))<=(AXa-(c.dg:ℚ))*(wY:ℚ))
  (Po:(∑ i:Idx,((2*k i-1-rr i-(c.d1-c.dg):ℕ):ℚ))<=
   (AZp-1-AXa-((c.d1-c.dg:ℕ):ℚ))*(wY:ℚ)+1)
  (Pq:(∑ i:Idx,((2*k i-2-rr i-(c.d2-c.dg):ℕ):ℚ))<=
   (AZp-2-AXa-((c.d2-c.dg:ℕ):ℚ))*(wY:ℚ)+2)
  (hrh:1<=c.d1-c.dg/\2<=c.d2-c.dg ->
   (∑ i:Idx,(ug0 (c.d1-c.dg) (2*k i-1-rr i) (c.d2-c.dg) (2*k i-2-rr i):ℚ))<=
    (((c.d2-c.dg:ℕ):ℚ)*(AZp-1-AXa)+((c.d1-c.dg:ℕ):ℚ)*(AZp-2-AXa) -
     ((c.d1-c.dg:ℕ):ℚ)*((c.d2-c.dg:ℕ):ℚ))*(wY:ℚ)+
     (((c.d2-c.dg:ℕ):ℚ)+2*((c.d1-c.dg:ℕ):ℚ)))
  (BAM:c.APQ=true ->
   let ABL:ℕ:=if c.mode==3 then c.AGg-1 else c.AGg
   (∑ i:Idx,(uja c.mode c.dg ABL (k i) (rr i):ℚ))<=
    ((c.dg:ℚ)*(AZp-(ABL:ℚ))+(ABL:ℚ)*AXa)*(wY:ℚ))
  (AGi:c.mode=2 ->
   (∑ i:Idx,((2*k i-2-rr i:ℕ):ℚ))<=(AZp-4-AXa)*(wY:ℚ)+1):
  (c.m=0->False)/\
  (0<c.m ->
   (c.Agy:ℚ)/(c.AYm:ℚ)<
    BF0 2 c.m c.s AZp-(∑ i:Idx,A1f 2 c.m c.s (k i))/(N:ℚ)/\
   Cwu 2 c.m c.s c.AIs c.AGM c.Agy c.AYm 1=true):=by
 unfold G1E at AM9
 dsimp only at AM9
 by_cases h1:(c.ANo==0 || c.AGM==0 || c.dg==0 || c.dg>c.d1 || c.dg>c.d2)=true
 .rw[if_pos h1] at AM9;cases AM9
 rw[if_neg h1] at AM9
 by_cases h2:(!decide ((c.AP8:ℤ)*(c.AGM:ℤ)<(c.AIs:ℤ)*(c.ANo:ℤ)))=true
 .rw[if_pos h2] at AM9;cases AM9
 rw[if_neg h2] at AM9
 by_cases h3:(c.dg % 2 !=0)=true
 .rw[if_pos h3] at AM9;cases AM9
 rw[if_neg h3] at AM9
 by_cases h3b:(c.APQ && (if c.mode==3 then c.AGg<=1 else c.AGg==0))=true
 .rw[if_pos h3b] at AM9;cases AM9
 rw[if_neg h3b] at AM9
 by_cases h4:(c.mode==3 && (!c.APQ || c.AGg==0 || (c.AGg-1) % 2 !=0))=true
 .rw[if_pos h4] at AM9;cases AM9
 rw[if_neg h4] at AM9
 by_cases h5:(c.m==0 && c.vx !=0)=true
 .rw[if_pos h5] at AM9;cases AM9
 rw[if_neg h5] at AM9
 by_cases h6:(c.m !=0 && (c.s<2 || c.vx==0 || c.Agy==0 || c.AYm==0))=true
 .rw[if_pos h6] at AM9;cases AM9
 rw[if_neg h6] at AM9
 by_cases h7:decide (c.Arw<0)=true
 .rw[if_pos h7] at AM9;cases AM9
 rw[if_neg h7] at AM9
 have Pn:0<=c.Arw:=by
  by_contra hlt;push Not at hlt;exact h7 (decide_eq_true hlt)
 have Nz:(c.Arw.toNat:ℤ)=c.Arw:=Int.toNat_of_nonneg Pn
 have D2x:0<c.ANo:=by by_contra h;simp[show c.ANo=0 by clear * - h;omega] at h1
 have Bu3:0<c.AGM:=by by_contra h;simp[show c.AGM=0 by clear * - h;omega] at h1
 have DaW:0<c.dg:=by by_contra h;simp[show c.dg=0 by clear * - h;omega] at h1
 have Mr:c.dg<=c.d1:=by by_contra h;simp[show c.dg>c.d1 by clear * - h;omega] at h1
 have Gpv:c.dg<=c.d2:=by by_contra h;simp[show c.dg>c.d2 by clear * - h;omega] at h1
 have DaB:2*(c.dg/2)=c.dg:=by
  have:c.dg % 2=0:=by by_contra UA;simp[UA] at h3
  clear * - this;omega
 have EHQ:c.APQ=true->0<(if c.mode==3 then c.AGg-1 else c.AGg):=by
  intro hds
  by_cases hm3:c.mode=3
  .have Q9:¬ (c.AGg<=1):=by intro hle;simp[hds,hm3,hle] at h3b
   simp only[hm3,beq_self_eq_true, ↓reduceIte];clear * - Q9;omega
  .have FRq:(c.mode==3)=false:=beq_false_of_ne hm3
   have DS0:c.AGg≠0:=by intro h0;simp[hds,FRq,h0] at h3b
   simp only[FRq,Bool.false_eq_true, ↓reduceIte];clear * - DS0;omega
 have GcD:(c.AP8:ℤ)*c.AGM<(c.AIs:ℤ)*c.ANo:=by
  have h':decide ((c.AP8:ℤ)*c.AGM<(c.AIs:ℤ)*c.ANo)=true:=by
   cases hb:decide ((c.AP8:ℤ)*c.AGM<(c.AIs:ℤ)*c.ANo)
   .simp[hb] at h2
   .rfl
  exact decide_eq_true_eq.mp h'
 have GYP:(0:ℚ)<(c.ANo:ℚ):=by exact_mod_cast D2x
 have FHt:(0:ℚ)<(c.AGM:ℚ):=by exact_mod_cast Bu3
 have DQR:(c.AP8:ℚ)/(c.ANo:ℚ)<(c.AIs:ℚ)/(c.AGM:ℚ):=by
  rw[div_lt_div_iff₀ GYP FHt];exact_mod_cast GcD
 set dh2:ℕ:=c.d2-c.dg
 set dh1:ℕ:=c.d1-c.dg
 set ABL:ℕ:=if c.mode==3 then c.AGg-1 else c.AGg
 set K0:ℕ:=max (if c.APQ then c.AGg else 0) (max c.d1 c.d2)+3
 set Bo5:ℕ:=if c.m==0 then 1 else c.m*c.m
 set ALb:ℤ:=(Bo5:ℤ)
 have Kj:ALb=if c.m==0 then 1 else (c.m:ℤ)*(c.m:ℤ):=by
  dsimp[ALb,Bo5];split_ifs<;>simp
 have GTf:0<ALb:=by
  rw[Kj];split_ifs with hm0
  .norm_num
  .have:0<c.m:=Nat.pos_of_ne_zero (fun h=>by simp[h] at hm0);positivity
 have CMG:(0:ℚ)<(ALb:ℚ):=by exact_mod_cast GTf
 have hNQ:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have BMh:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have EW2:(Fintype.card Idx:ℚ)=(N:ℚ):=
  congrArg (fun n:ℕ=>(n:ℚ)) (show Fintype.card Idx=N from BinaryIRSProfile.card_index)
 have HUi:c.mode=3->2*(ABL/2)=ABL:=by
  intro hm3
  have Axs:(c.AGg-1) % 2=0:=by by_contra UA;simp[hm3,UA] at h4
  have hde:ABL=c.AGg-1:=by dsimp[ABL];simp[hm3]
  clear * - Axs hde;omega
 simp only[Bool.and_eq_true] at AM9
 rcases AM9 with ⟨⟨⟨⟨hslopeA,hslopeB⟩,hpt⟩,⟨hepLoPair,hepHiPair⟩⟩,Abb⟩
 have Cx1:∀ k0:ℕ,(c.vx:ℚ)*((ujd 2 c.m c.s k0:ℚ)/(ALb:ℚ))=
   (c.vx:ℚ)*A1f 2 c.m c.s k0:=by as_aux_lemma=>
  intro k0
  by_cases hm0:c.m=0
  .have D7N:c.vx=0:=by by_contra UA;simp[hm0,UA] at h5
   simp[D7N]
  .have BF6:0<c.m:=Nat.pos_of_ne_zero hm0
   have BZW:(c.m==0)=false:=beq_false_of_ne hm0
   have D0S:(ALb:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by rw[Kj];simp[BZW]
   rw[D0S,Jq9 2 c.m c.s k0 BF6]
 have Erw:∀ k0≤K0,∀ rr0≤2*k0,
   (c.vx:ℚ)*A1f 2 c.m c.s k0+
   max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
    (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ))<=
   (c.Arw:ℚ)/(ALb:ℚ)+
   (c.BGe:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℚ)+
   (c.BF8:ℚ)*((2*k0-1-rr0-dh1:ℕ):ℚ)+
   (c.BHF:ℚ)*((2*k0-2-rr0-dh2:ℕ):ℚ)+
   (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0)+
   (if c.APQ=true then (c.AuP:ℚ)*(uja c.mode c.dg ABL k0 rr0:ℚ) else 0)+
   (if c.mode=2 then (c.BGd:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0):=by as_aux_lemma=>
  intro k0 hk0 rr0 Cs0
  set rkN:ℕ:=FEu 2 c.m c.s k0
  set h1:ℕ:=c.ua-(c.vg*rr0+c.vh1*(2*k0-1-rr0)+c.vh2*(2*k0-2-rr0))
  set DPg:ℕ:=
   c.BGe*(ul8.charge c.d2 c.dg c.d1 (rr0))+
   c.BF8*(2*k0-1-rr0-dh1)+
   c.BHF*(2*k0-2-rr0-dh2)+
   (if decide (1<=dh1/\2<=dh2) && (c.vrh !=0) then
    c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0)+
   (if (c.mode==2) && (c.BGd !=0) then c.BGd*(2*k0-2-rr0) else 0)
  set DbA:ℕ:=
   c.BGe*(ul8.charge c.d2 c.dg c.d1 (rr0))+
   c.BF8*(2*k0-1-rr0-dh1)+
   c.BHF*(2*k0-2-rr0-dh2)+
   (if 1<=dh1/\2<=dh2 then c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0)+
   (if c.APQ=true then c.AuP*uja c.mode c.dg ABL k0 rr0 else 0)+
   (if c.mode=2 then c.BGd*(2*k0-2-rr0) else 0)
  have S0:DPg+(if c.APQ=true then c.AuP*uja c.mode c.dg ABL k0 rr0 else 0)=DbA:=by
   dsimp only[DPg,DbA]
   have Lg:(if decide (1<=dh1/\2<=dh2) && (c.vrh !=0) then
      c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0)=
     (if 1<=dh1/\2<=dh2 then c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0):=by
    by_cases hp:1<=dh1/\2<=dh2
    .by_cases hv:c.vrh=0<;>simp[hp,hv]
    .simp[hp]
   have P6:(if (c.mode==2) && (c.BGd !=0) then c.BGd*(2*k0-2-rr0) else 0)=
     (if c.mode=2 then c.BGd*(2*k0-2-rr0) else 0):=by
    by_cases hp:c.mode=2
    .by_cases hv:c.BGd=0<;>simp[hp,hv]
    .simp[hp]
   rw[Lg,P6];ac_rfl
  have Q6:c.vx*rkN+h1*Bo5<=c.Arw.toNat+DbA*Bo5:=
   ONZ c DaW EHQ DaB hpt k0 hk0 rr0 Cs0
  have hZ:((c.vx:ℤ)*ujd 2 c.m c.s k0+
    (max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(rr0:ℤ) -
      (c.vh1:ℤ)*((2*k0-1-rr0:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-rr0:ℕ):ℤ)) -
     (c.BGe:ℤ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℤ) -
     (c.BF8:ℤ)*((2*k0-1-rr0-dh1:ℕ):ℤ) -
     (c.BHF:ℤ)*((2*k0-2-rr0-dh2:ℕ):ℤ) -
     (if 1<=dh1/\2<=dh2 then (c.vrh:ℤ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℤ) else 0) -
     (if c.APQ=true then (c.AuP:ℤ)*(uja c.mode c.dg ABL k0 rr0:ℤ) else 0) -
     (if c.mode=2 then (c.BGd:ℤ)*((2*k0-2-rr0:ℕ):ℤ) else 0))*ALb:ℚ)<=
    (c.Arw:ℚ):=by
   have Md:(c.vx:ℤ)*(rkN:ℤ)+(h1:ℤ)*ALb<=c.Arw+(DbA:ℤ)*ALb:=by
    have h':((c.vx*rkN+h1*Bo5:ℕ):ℤ)<=((c.Arw.toNat+DbA*Bo5:ℕ):ℤ):=by
     exact_mod_cast Q6
    push_cast at h'
    rwa [Nz] at h'
   have Re:(rkN:ℤ)=ujd 2 c.m c.s k0:=Sjr 2 c.m c.s k0
   have QL:(h1:ℤ)=max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(rr0:ℤ) -
     (c.vh1:ℤ)*((2*k0-1-rr0:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-rr0:ℕ):ℤ)):=by
    dsimp only[h1];rw[SR0];congr 1;push_cast;ring
   have Iuk:(DbA:ℤ)=
     (c.BGe:ℤ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℤ)+
     (c.BF8:ℤ)*((2*k0-1-rr0-dh1:ℕ):ℤ)+
     (c.BHF:ℤ)*((2*k0-2-rr0-dh2:ℕ):ℤ)+
     (if 1<=dh1/\2<=dh2 then (c.vrh:ℤ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℤ) else 0)+
     (if c.APQ=true then (c.AuP:ℤ)*(uja c.mode c.dg ABL k0 rr0:ℤ) else 0)+
     (if c.mode=2 then (c.BGd:ℤ)*((2*k0-2-rr0:ℕ):ℤ) else 0):=by
    simp only[DbA,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero]
   have hb':(c.vx:ℤ)*ujd 2 c.m c.s k0+
     (max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(rr0:ℤ) -
       (c.vh1:ℤ)*((2*k0-1-rr0:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-rr0:ℕ):ℤ)) -
      (c.BGe:ℤ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℤ) -
      (c.BF8:ℤ)*((2*k0-1-rr0-dh1:ℕ):ℤ) -
      (c.BHF:ℤ)*((2*k0-2-rr0-dh2:ℕ):ℤ) -
      (if 1<=dh1/\2<=dh2 then (c.vrh:ℤ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℤ) else 0) -
      (if c.APQ=true then (c.AuP:ℤ)*(uja c.mode c.dg ABL k0 rr0:ℤ) else 0) -
      (if c.mode=2 then (c.BGd:ℤ)*((2*k0-2-rr0:ℕ):ℤ) else 0))*ALb<=c.Arw:=by
    rw[Re,QL,Iuk] at Md
    linarith only[Md]
   exact_mod_cast hb'
  push_cast [Int.cast_max,Int.cast_ite] at hZ
  have hQ:(c.vx:ℚ)*(ujd 2 c.m c.s k0:ℚ)+
    (max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
      (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)) -
     (c.BGe:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℚ) -
     (c.BF8:ℚ)*((2*k0-1-rr0-dh1:ℕ):ℚ) -
     (c.BHF:ℚ)*((2*k0-2-rr0-dh2:ℕ):ℚ) -
     (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0) -
     (if c.APQ=true then (c.AuP:ℚ)*(uja c.mode c.dg ABL k0 rr0:ℚ) else 0) -
     (if c.mode=2 then (c.BGd:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0))*(ALb:ℚ)<=
    (c.Arw:ℚ):=by
   exact hZ
  rw[<-Cx1 k0]
  have hdiv:=div_le_div_of_nonneg_right hQ CMG.le
  rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ CMG.ne'] at hdiv
  linarith only[hdiv]
 have Rf:(c.vx:ℚ)*(A1f 2 c.m c.s K0-A1f 2 c.m c.s (K0-1))<=
   2*(c.BF8:ℚ)+2*(c.BHF:ℚ)+
   (if 1<=dh1/\2<=dh2 then 2*((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ) else 0)+
   (if c.APQ=true then 2*(c.dg:ℚ)*(c.AuP:ℚ) else 0)+
   (if c.mode=2 then 2*(c.BGd:ℚ) else 0):=by as_aux_lemma=>
  have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ)<=
    ((2*(c.BF8:ℤ)+2*(c.BHF:ℤ)+
     (if 1<=dh1/\2<=dh2 then 2*((dh1:ℤ)+(dh2:ℤ))*(c.vrh:ℤ) else 0)+
     (if c.APQ=true then 2*(c.dg:ℤ)*(c.AuP:ℤ) else 0)+
     (if c.mode=2 then 2*(c.BGd:ℤ) else 0))*ALb:ℚ):=by
   exact_mod_cast (by simpa [dh1,dh2,decide_eq_true_eq,beq_iff_eq] using decide_eq_true_eq.mp hslopeA)
  push_cast [Int.cast_ite] at hZ
  have hdiv:=div_le_div_of_nonneg_right (show (c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))<=
    (2*(c.BF8:ℚ)+2*(c.BHF:ℚ)+
     (if 1<=dh1/\2<=dh2 then 2*((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ) else 0)+
     (if c.APQ=true then 2*(c.dg:ℚ)*(c.AuP:ℚ) else 0)+
     (if c.mode=2 then 2*(c.BGd:ℚ) else 0))*(ALb:ℚ) by exact hZ) CMG.le
  rw[mul_div_cancel_right₀ _ CMG.ne'] at hdiv
  have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(ALb:ℚ)=
    (c.vx:ℚ)*(A1f 2 c.m c.s K0-A1f 2 c.m c.s (K0-1)):=by
   rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,Cx1 K0,Cx1 (K0-1),<-mul_sub]
  rwa [h3] at hdiv
 have Rh:(c.vx:ℚ)*(A1f 2 c.m c.s K0-A1f 2 c.m c.s (K0-1))<=
   2*(c.BGe:ℚ)+
   (if c.APQ=true then 2*((c.dg:ℚ)+(ABL:ℚ))*(c.AuP:ℚ) else 0):=by as_aux_lemma=>
  have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ)<=
    ((2*(c.BGe:ℤ)+
     (if c.APQ=true then 2*((c.dg:ℤ)+(ABL:ℤ))*(c.AuP:ℤ) else 0))*ALb:ℚ):=by
   exact_mod_cast (by simpa [ABL,decide_eq_true_eq] using decide_eq_true_eq.mp hslopeB)
  push_cast [Int.cast_ite] at hZ
  have hdiv:=div_le_div_of_nonneg_right (show (c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))<=
    (2*(c.BGe:ℚ)+(if c.APQ=true then 2*((c.dg:ℚ)+(ABL:ℚ))*(c.AuP:ℚ) else 0))*(ALb:ℚ) by
   exact hZ) CMG.le
  rw[mul_div_cancel_right₀ _ CMG.ne'] at hdiv
  have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(ALb:ℚ)=
    (c.vx:ℚ)*(A1f 2 c.m c.s K0-A1f 2 c.m c.s (K0-1)):=by
   rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,Cx1 K0,Cx1 (K0-1),<-mul_sub]
  rwa [h3] at hdiv
 have GWj:∀ (k0 rr0:ℕ) (Cs0:rr0<=2*k0) (α:ℚ),(α=0\/α=1) ->
   (c.vx:ℚ)*A1f 2 c.m c.s k0+(c.ua:ℚ)*α<=
   (c.Arw:ℚ)/(ALb:ℚ)+
   (c.vg:ℚ)*(α*(rr0:ℚ))+(c.vh1:ℚ)*(α*((2*k0-1-rr0:ℕ):ℚ))+(c.vh2:ℚ)*(α*((2*k0-2-rr0:ℕ):ℚ))+
   (c.BGe:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℚ)+
   (c.BF8:ℚ)*((2*k0-1-rr0-dh1:ℕ):ℚ)+
   (c.BHF:ℚ)*((2*k0-2-rr0-dh2:ℕ):ℚ)+
   (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0)+
   (if c.APQ=true then (c.AuP:ℚ)*(uja c.mode c.dg ABL k0 rr0:ℚ) else 0)+
   (if c.mode=2 then (c.BGd:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0):=by as_aux_lemma=>
  intro k0 rr0 Cs0 α hα
  have FnM:(c.ua:ℚ)*α-(c.vg:ℚ)*(α*(rr0:ℚ)) -
    (c.vh1:ℚ)*(α*((2*k0-1-rr0:ℕ):ℚ))-(c.vh2:ℚ)*(α*((2*k0-2-rr0:ℕ):ℚ))<=
    max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
     (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)):=by
   rcases hα with rfl | rfl
   .simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   .simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0<=K0
  .linarith only[FnM,Erw k0 hk0 rr0 Cs0]
  .have hgt:K0<=k0:=by clear * - hk0;omega
   set M:ℕ:=max (dh1+1) (dh2+2)
   have L6:c.dg+M<=2*K0:=by dsimp[M,K0,dh1,dh2];clear * - Mr Gpv;omega
   set rB:ℕ:=
    if rr0<=c.dg then rr0
    else if 2*k0-rr0<=M then 2*K0-(2*k0-rr0)
    else min rr0 (2*K0-M)
   have MT:rB<=2*K0:=by dsimp[rB];clear * - L6 hgt Cs0;split_ifs<;>omega
   have L8:rB<=rr0:=by dsimp[rB];clear * - L6 hgt Cs0;split_ifs<;>omega
   have DEk:2*K0-rB<=2*k0-rr0:=by dsimp[rB];clear * - L6 hgt Cs0;split_ifs<;>omega
   set q:ℕ:=rr0-rB
   set p:ℕ:=(2*k0-rr0)-(2*K0-rB)
   have hpq:p+q=2*(k0-K0):=by clear * - MT L8 DEk hgt Cs0;omega
   have L9:0<p->M<=2*K0-rB:=by dsimp[p,rB];clear * - L6 hgt Cs0;split_ifs<;>omega
   have O2:0<q→c.dg<=rB:=by dsimp[q,rB];clear * - L6 hgt Cs0;split_ifs<;>omega
   have ATm:=Erw K0 le_rfl rB MT
   have GTg:max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
      (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ))<=
     max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rB:ℚ) -
      (c.vh1:ℚ)*((2*K0-1-rB:ℕ):ℚ)-(c.vh2:ℚ)*((2*K0-2-rB:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:(rB:ℚ)<=(rr0:ℚ):=by exact_mod_cast L8
    have h2:((2*K0-1-rB:ℕ):ℚ)<=((2*k0-1-rr0:ℕ):ℚ):=by exact_mod_cast (by clear * - DEk;omega:2*K0-1-rB<=2*k0-1-rr0)
    have h3:((2*K0-2-rB:ℕ):ℚ)<=((2*k0-2-rr0:ℕ):ℚ):=by exact_mod_cast (by clear * - DEk;omega:2*K0-2-rB<=2*k0-2-rr0)
    have hm1:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vg:ℚ) by positivity)
    have hm2:=mul_le_mul_of_nonneg_left h2 (show (0:ℚ)<=(c.vh1:ℚ) by positivity)
    have hm3:=mul_le_mul_of_nonneg_left h3 (show (0:ℚ)<=(c.vh2:ℚ) by positivity)
    linarith only[hm1,hm2,hm3]
   have GVC:=JrA 2 c.m c.s K0 k0 (by dsimp[K0];clear * - Mr Gpv;omega) hgt
   have N9:((k0-K0:ℕ):ℚ)=(p:ℚ)/2+(q:ℚ)/2:=by
    have:(p:ℚ)+(q:ℚ)=2*((k0-K0:ℕ):ℚ):=by exact_mod_cast hpq
    linarith only[this]
   have PR:(ul8.charge c.d2 c.dg c.d1 rB:ℚ)+(q:ℚ)<=
     (ul8.charge c.d2 c.dg c.d1 rr0:ℚ):=by
    exact_mod_cast ul8.Mve c.d2 c.dg c.d1 rB rr0 q L8 rfl O2
   have P7:((2*K0-1-rB-dh1:ℕ):ℚ)+(p:ℚ)<=((2*k0-1-rr0-dh1:ℕ):ℚ):=by
    by_cases hp0:p=0
    .rw[hp0,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*K0) 1 rB,Nat.sub_right_comm (2*k0) 1 rr0];exact N6 _ _ dh1 DEk)
    .have K5:=L9 (Nat.pos_of_ne_zero hp0)
     exact_mod_cast N4 K0 rB k0 rr0 dh1 DEk ((le_max_left _ _).trans K5)
   have P8:((2*K0-2-rB-dh2:ℕ):ℚ)+(p:ℚ)<=((2*k0-2-rr0-dh2:ℕ):ℚ):=by
    by_cases hp0:p=0
    .rw[hp0,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*K0) 2 rB,Nat.sub_right_comm (2*k0) 2 rr0];exact N7 _ _ dh2 DEk)
    .have K5:=L9 (Nat.pos_of_ne_zero hp0)
     exact_mod_cast N5 K0 rB k0 rr0 dh2 DEk ((le_max_right _ _).trans K5)
   have P9:((2*K0-2-rB:ℕ):ℚ)+(p:ℚ)<=((2*k0-2-rr0:ℕ):ℚ):=by
    by_cases hp0:p=0
    .rw[hp0,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*K0) 2 rB,Nat.sub_right_comm (2*k0) 2 rr0];exact Nat.sub_le_sub_right DEk 2)
    .have K5:=L9 (Nat.pos_of_ne_zero hp0)
     exact_mod_cast N2 K0 rB k0 rr0 DEk ((Nat.le_add_left 2 dh2).trans ((le_max_right _ _).trans K5))
   have Mp:(if 1<=dh1/\2<=dh2 then
     (c.vrh:ℚ)*(ug0 dh1 (2*K0-1-rB) dh2 (2*K0-2-rB):ℚ)+
     ((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0)<=
     (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0):=by
    split_ifs with hr
    .by_cases hp0:p=0
     .have h1:2*k0-1-rr0=2*K0-1-rB:=Nr K0 rB k0 rr0 DEk hp0
      have h2:2*k0-2-rr0=2*K0-2-rB:=Nt K0 rB k0 rr0 DEk hp0
      rw[hp0,h1,h2,Nat.cast_zero,mul_zero,add_zero]
     .have K5:=L9 (Nat.pos_of_ne_zero hp0)
      have hre:ug0 dh1 (2*K0-1-rB) dh2 (2*K0-2-rB)+(dh1+dh2)*p<=
        ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):=by
       unfold ug0
       have FKG:dh1≠0:=Nat.ne_of_gt hr.1
       have GcE:dh2≠0:=Nat.ne_of_gt (lt_of_lt_of_le (by decide) hr.2)
       simp only[FKG,GcE,↓reduceIte]
       have hM1:dh1+1<=2*K0 -rB:=(le_max_left _ _).trans K5
       have Mx:dh2+2<=2*K0 -rB:=(le_max_right _ _).trans K5
       have MM:dh1<=2*K0-1-rB:=by rw[Nat.sub_right_comm];exact Nat.le_sub_of_add_le hM1
       have LL:dh2<=2*K0-2-rB:=by rw[Nat.sub_right_comm];exact Nat.le_sub_of_add_le Mx
       have hp1:(2*K0-1-rB)+p=2*k0-1-rr0:=N0 K0 rB k0 rr0 DEk ((Nat.le_add_left 1 dh1).trans hM1)
       have hp2:(2*K0-2-rB)+p=2*k0-2-rr0:=N1 K0 rB k0 rr0 DEk ((Nat.le_add_left 2 dh2).trans Mx)
       have On:dh1<=2*k0-1-rr0:=hp1 ▸ MM.trans (Nat.le_add_right _ _)
       have MN:dh2<=2*k0-2-rr0:=hp2 ▸ LL.trans (Nat.le_add_right _ _)
       have hza:dh1-(2*K0-1-rB)=0:=Nat.sub_eq_zero_of_le MM
       have hzb:dh2-(2*K0-2-rB)=0:=Nat.sub_eq_zero_of_le LL
       have hzc:dh1-(2*k0-1-rr0)=0:=Nat.sub_eq_zero_of_le On
       have hzd:dh2-(2*k0-2-rr0)=0:=Nat.sub_eq_zero_of_le MN
       rw[hza,hzb,hzc,hzd,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
       have B6h:dh1*dh2<=dh2*(2*K0-1-rB)+dh1*(2*K0-2-rB):=
        (Nat.mul_le_mul_left dh1 LL).trans (Nat.le_add_left _ _)
       have CfE:dh1*dh2<=dh2*(2*k0-1-rr0)+dh1*(2*k0-2-rr0):=
        (Nat.mul_le_mul_left dh1 MN).trans (Nat.le_add_left _ _)
       zify [B6h,CfE]
       have Qv:((2*K0-1-rB:ℕ):ℤ)+(p:ℤ)=((2*k0-1-rr0:ℕ):ℤ):=by exact_mod_cast hp1
       have RK:((2*K0-2-rB:ℕ):ℤ)+(p:ℤ)=((2*k0-2-rr0:ℕ):ℤ):=by exact_mod_cast hp2
       have Q8:((dh2:ℤ)*((2*K0-1-rB:ℕ):ℤ)+(dh1:ℤ)*((2*K0-2-rB:ℕ):ℤ)-(dh1:ℤ)*(dh2:ℤ))+
         ((dh1:ℤ)+(dh2:ℤ))*(p:ℤ)=
         (dh2:ℤ)*((2*k0-1-rr0:ℕ):ℤ)+(dh1:ℤ)*((2*k0-2-rr0:ℕ):ℤ)-(dh1:ℤ)*(dh2:ℤ):=by
        linear_combination (dh2:ℤ)*Qv+(dh1:ℤ)*RK
       linarith only[Q8]
      have I8V:(ug0 dh1 (2*K0-1-rB) dh2 (2*K0-2-rB):ℚ)+
        ((dh1:ℚ)+(dh2:ℚ))*(p:ℚ)<=
        (ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ):=by exact_mod_cast hre
      have hmul:=mul_le_mul_of_nonneg_left I8V (show (0:ℚ)<=(c.vrh:ℚ) by positivity)
      linarith only[hmul]
    .exact le_rfl
   have MZ:(if c.APQ=true then
     (c.AuP:ℚ)*(uja c.mode c.dg ABL K0 rB:ℚ)+
     ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(ABL:ℚ))*(q:ℚ))*(c.AuP:ℚ) else 0)<=
     (if c.APQ=true then (c.AuP:ℚ)*(uja c.mode c.dg ABL k0 rr0:ℚ) else 0):=by
    split_ifs with hds
    .have LC:ABL+3<=K0:=by dsimp[K0,ABL];rw[if_pos hds];clear * - hds;split_ifs<;>omega
     have h1:=JiC c.mode c.dg ABL K0 rB DaW (EHQ hds) DaB HUi LC
     have h2:=JiC c.mode c.dg ABL k0 rr0 DaW (EHQ hds) DaB HUi (by clear * - hgt LC;omega)
     rw[h1,h2]
     have B6h:ABL*c.dg<=2*c.dg*K0+ABL*rB:=by nlinarith only[LC]
     have CfE:ABL*c.dg<=2*c.dg*k0+ABL*rr0:=by nlinarith only[LC,hgt]
     have heq:(2*c.dg*K0+ABL*rB-ABL*c.dg)+
       (c.dg*p+(c.dg+ABL)*q)=2*c.dg*k0+ABL*rr0-ABL*c.dg:=by
      zify [B6h,CfE]
      have Rv:(q:ℤ)=(rr0:ℤ)-(rB:ℤ):=by clear * - L8;omega
      have Rd:(p:ℤ)+(q:ℤ)=2*((k0:ℤ)-(K0:ℤ)):=by clear * - hpq hgt;omega
      linear_combination (c.dg:ℤ)*Rd+(ABL:ℤ)*Rv
     have Q7:((2*c.dg*K0+ABL*rB-ABL*c.dg:ℕ):ℚ)+
       ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(ABL:ℚ))*(q:ℚ))=
       ((2*c.dg*k0+ABL*rr0-ABL*c.dg:ℕ):ℚ):=by exact_mod_cast heq
     have hmul:=congrArg ((c.AuP:ℚ)*·) Q7
     linarith only[hmul]
    .exact le_rfl
   have Q0:(0:ℚ)<=(p:ℚ)/2:=by positivity
   have Q1:(0:ℚ)<=(q:ℚ)/2:=by positivity
   have GYn:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have O0:(c.vx:ℚ)*(A1f 2 c.m c.s K0-A1f 2 c.m c.s (K0-1))*((k0-K0:ℕ):ℚ)<=
     (c.BGe:ℚ)*(q:ℚ)+(c.BF8:ℚ)*(p:ℚ)+(c.BHF:ℚ)*(p:ℚ)+
     (if 1<=dh1/\2<=dh2 then ((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0)+
     (if c.APQ=true then ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(ABL:ℚ))*(q:ℚ))*(c.AuP:ℚ) else 0)+
     (if c.mode=2 then (c.BGd:ℚ)*(p:ℚ) else 0):=by
    rw[N9]
    have hA:=mul_le_mul_of_nonneg_right Rf Q0
    have hB:=mul_le_mul_of_nonneg_right Rh Q1
    simp only[add_mul,Nn] at hA hB
    have P5:(if c.APQ=true then 2*(c.dg:ℚ)*(c.AuP:ℚ)*((p:ℚ)/2) else 0)+
      (if c.APQ=true then 2*((c.dg:ℚ)+(ABL:ℚ))*(c.AuP:ℚ)*((q:ℚ)/2) else 0)=
      (if c.APQ=true then ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(ABL:ℚ))*(q:ℚ))*(c.AuP:ℚ) else 0):=by
     split_ifs<;>ring
    have Lg:(if 1<=dh1/\2<=dh2 then 2*((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*((p:ℚ)/2) else 0)=
      (if 1<=dh1/\2<=dh2 then ((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0):=by
     split_ifs<;>ring
    have GYa:(if c.mode=2 then 2*(c.BGd:ℚ)*((p:ℚ)/2) else 0)=
      (if c.mode=2 then (c.BGd:ℚ)*(p:ℚ) else 0):=by
     split_ifs<;>ring
    linarith only[hA,hB,P5,Lg,GYa]
   have GWk:=mul_le_mul_of_nonneg_left GVC GYn
   have h1:=mul_le_mul_of_nonneg_left PR (show (0:ℚ)<=(c.BGe:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left P7 (show (0:ℚ)<=(c.BF8:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left P8 (show (0:ℚ)<=(c.BHF:ℚ) by positivity)
   have h4:(if c.mode=2 then (c.BGd:ℚ)*((2*K0-2-rB:ℕ):ℚ)+(c.BGd:ℚ)*(p:ℚ) else 0)<=
     (if c.mode=2 then (c.BGd:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0):=by
    split_ifs
    .have:=mul_le_mul_of_nonneg_left P9 (show (0:ℚ)<=(c.BGd:ℚ) by positivity);linarith only[this]
    .exact le_rfl
   have ite_sum (P:Prop) [Decidable P] (a b:ℚ):
     (if P then a+b else 0)=(if P then a else 0)+(if P then b else 0):=by
    split<;>simp
   rw[ite_sum] at h4 Mp MZ
   linarith only[FnM,ATm,GTg,GWk,O0,h1,h2,h3,h4,Mp,MZ]
 let L (x y:ℚ):ℚ:=
  (c.Arw:ℚ)/(ALb:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))+
  (c.vg:ℚ)*(y*(wY:ℚ)/(N:ℚ))+
  (c.vh1:ℚ)*(((x-1-y)*(wY:ℚ)+1)/(N:ℚ))+
  (c.vh2:ℚ)*(((x-2-y)*(wY:ℚ)+2)/(N:ℚ))+
  (c.BGe:ℚ)*(((y-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ))+
  (c.BF8:ℚ)*(((x-1-y-(dh1:ℚ))*(wY:ℚ)+1)/(N:ℚ))+
  (c.BHF:ℚ)*(((x-2-y-(dh2:ℚ))*(wY:ℚ)+2)/(N:ℚ))+
  (if 1<=dh1/\2<=dh2 then
   (c.vrh:ℚ)*((((dh2:ℚ)*(x-1-y)+(dh1:ℚ)*(x-2-y)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ)+
    ((dh2:ℚ)+2*(dh1:ℚ)))/(N:ℚ)) else 0)+
  (if c.APQ=true then
   (c.AuP:ℚ)*((((c.dg:ℚ)*(x-(ABL:ℚ))+(ABL:ℚ)*y)*(wY:ℚ))/(N:ℚ)) else 0)+
  (if c.mode=2 then (c.BGd:ℚ)*(((x-4-y)*(wY:ℚ)+1)/(N:ℚ)) else 0)
 have EqU:(c.vx:ℚ)*((∑ i:Idx,A1f 2 c.m c.s (k i))/(N:ℚ))<=L AZp AXa:=by as_aux_lemma=>
  have GcY:∀ i:Idx,
    (c.vx:ℚ)*A1f 2 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0)<=
    (c.Arw:ℚ)/(ALb:ℚ)+
    (c.vg:ℚ)*((if i∈Az then (1:ℚ) else 0)*(rr i:ℚ))+
    (c.vh1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1-rr i:ℕ):ℚ))+
    (c.vh2:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-2-rr i:ℕ):ℚ))+
    (c.BGe:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr i):ℕ):ℚ)+
    (c.BF8:ℚ)*((2*k i-1-rr i-dh1:ℕ):ℚ)+
    (c.BHF:ℚ)*((2*k i-2-rr i-dh2:ℕ):ℚ)+
    (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k i-1-rr i) dh2 (2*k i-2-rr i):ℚ) else 0)+
    (if c.APQ=true then (c.AuP:ℚ)*(uja c.mode c.dg ABL (k i) (rr i):ℚ) else 0)+
    (if c.mode=2 then (c.BGd:ℚ)*((2*k i-2-rr i:ℕ):ℚ) else 0):=
   fun i=>GWj (k i) (rr i) (A93 i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have ACa:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>GcY i
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,EW2] at ACa
  have GWQ:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by simp[Finset.sum_ite_mem]
  have A6X:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*(rr i:ℚ))=∑ i∈Az,(rr i:ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have A9y:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1-rr i:ℕ):ℚ))=
    ∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have A9z:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-2-rr i:ℕ):ℚ))=
    ∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[GWQ,A6X,A9y,A9z] at ACa
  have Gpn:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast hAz
  have Q3:(∑ i:Idx,if 1<=dh1/\2<=dh2 then
     (c.vrh:ℚ)*(ug0 dh1 (2*k i-1-rr i) dh2 (2*k i-2-rr i):ℚ) else 0)<=
    (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(((dh2:ℚ)*(AZp-1-AXa)+(dh1:ℚ)*(AZp-2-AXa) -
     (dh1:ℚ)*(dh2:ℚ))*(wY:ℚ)+((dh2:ℚ)+2*(dh1:ℚ))) else 0):=by
   split_ifs with hr
   .rw[<-Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hrh hr) (by positivity)
   .simp
  have Pe:(∑ i:Idx,if c.APQ=true then
     (c.AuP:ℚ)*(uja c.mode c.dg ABL (k i) (rr i):ℚ) else 0)<=
    (if c.APQ=true then (c.AuP:ℚ)*(((c.dg:ℚ)*(AZp-(ABL:ℚ))+(ABL:ℚ)*AXa)*(wY:ℚ)) else 0):=by
   split_ifs with hds
   .rw[<-Finset.mul_sum];exact mul_le_mul_of_nonneg_left (BAM hds) (by positivity)
   .simp
  have PL:(∑ i:Idx,if c.mode=2 then (c.BGd:ℚ)*((2*k i-2-rr i:ℕ):ℚ) else 0)<=
    (if c.mode=2 then (c.BGd:ℚ)*((AZp-4-AXa)*(wY:ℚ)+1) else 0):=by
   split_ifs with hm2
   .rw[<-Finset.mul_sum];exact mul_le_mul_of_nonneg_left (AGi hm2) (by positivity)
   .simp
  have AZ0:(c.vx:ℚ)*(∑ i:Idx,A1f 2 c.m c.s (k i))<=(N:ℚ)*L AZp AXa:=by
   have hNL:(N:ℚ)*L AZp AXa=
     (N:ℚ)*((c.Arw:ℚ)/(ALb:ℚ))-(c.ua:ℚ)*(A:ℚ)+
     (c.vg:ℚ)*(AXa*(wY:ℚ))+
     (c.vh1:ℚ)*((AZp-1-AXa)*(wY:ℚ)+1)+
     (c.vh2:ℚ)*((AZp-2-AXa)*(wY:ℚ)+2)+
     (c.BGe:ℚ)*((AXa-(c.dg:ℚ))*(wY:ℚ))+
     (c.BF8:ℚ)*((AZp-1-AXa-(dh1:ℚ))*(wY:ℚ)+1)+
     (c.BHF:ℚ)*((AZp-2-AXa-(dh2:ℚ))*(wY:ℚ)+2)+
     (if 1<=dh1/\2<=dh2 then
      (c.vrh:ℚ)*(((dh2:ℚ)*(AZp-1-AXa)+(dh1:ℚ)*(AZp-2-AXa)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ)+
       ((dh2:ℚ)+2*(dh1:ℚ))) else 0)+
     (if c.APQ=true then
      (c.AuP:ℚ)*(((c.dg:ℚ)*(AZp-(ABL:ℚ))+(ABL:ℚ)*AXa)*(wY:ℚ)) else 0)+
     (if c.mode=2 then (c.BGd:ℚ)*((AZp-4-AXa)*(wY:ℚ)+1) else 0):=by
    have Rt:∀ a b:ℚ,(N:ℚ)*(a*(b/(N:ℚ)))=a*b:=fun a b=>by
     rw[<-mul_assoc,mul_comm (N:ℚ) a,mul_assoc,mul_div_cancel₀ _ hNQ.ne']
    dsimp only[L];simp only[mul_add,mul_sub,mul_ite,mul_zero,Rt]
   rw[hNL]
   have ha:=mul_le_mul_of_nonneg_left Gpn (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have h1:=mul_le_mul_of_nonneg_left hg (show (0:ℚ)<=(c.vg:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left mZ (show (0:ℚ)<=(c.vh1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left hh2 (show (0:ℚ)<=(c.vh2:ℚ) by positivity)
   have h4:=mul_le_mul_of_nonneg_left Qn (show (0:ℚ)<=(c.BGe:ℚ) by positivity)
   have h5:=mul_le_mul_of_nonneg_left Po (show (0:ℚ)<=(c.BF8:ℚ) by positivity)
   have h6:=mul_le_mul_of_nonneg_left Pq (show (0:ℚ)<=(c.BHF:ℚ) by positivity)
   linarith only[ACa,ha,h1,h2,h3,h4,h5,h6,Q3,Pe,PL]
  rw[<-mul_div_assoc,div_le_iff₀' hNQ]
  exact AZ0
 have L7:∀ (AbZ AEx DoW CRs:ℕ) (hcD:0<AEx) (Hrw:0<CRs),
   F9Q c AbZ AEx DoW CRs=true ->
   (c.m=0→L ((AbZ:ℚ)/(AEx:ℚ)) ((DoW:ℚ)/(CRs:ℚ))<0)/\
   (0<c.m→L ((AbZ:ℚ)/(AEx:ℚ)) ((DoW:ℚ)/(CRs:ℚ)) -
     (c.vx:ℚ)*BF0 2 c.m c.s ((AbZ:ℚ)/(AEx:ℚ))<
    -(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ))):=by as_aux_lemma=>
  intro AbZ AEx DoW CRs hcD Hrw hep
  have DSw:(0:ℚ)<(AEx:ℚ):=by exact_mod_cast hcD
  have Lo:(0:ℚ)<(CRs:ℚ):=by exact_mod_cast Hrw
  unfold F9Q at hep;dsimp only at hep
  set cZ:ℤ:=(AbZ:ℤ)*(CRs:ℤ)
  set cgZ:ℤ:=(DoW:ℤ)*(AEx:ℤ)
  set uZ:ℤ:=(AEx:ℤ)*(CRs:ℤ)
  set B7A:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*uZ+
   (c.vg:ℤ)*(cgZ*(wY:ℤ))+
   (c.vh1:ℤ)*((cZ-uZ-cgZ)*(wY:ℤ)+uZ)+
   (c.vh2:ℤ)*((cZ-2*uZ-cgZ)*(wY:ℤ)+2*uZ)+
   (c.BGe:ℤ)*((cgZ-(c.dg:ℤ)*uZ)*(wY:ℤ))+
   (c.BF8:ℤ)*((cZ-(1+(dh1:ℤ))*uZ-cgZ)*(wY:ℤ)+uZ)+
   (c.BHF:ℤ)*((cZ-(2+(dh2:ℤ))*uZ-cgZ)*(wY:ℤ)+2*uZ)+
   (if 1<=dh1/\2<=dh2 then
    (c.vrh:ℤ)*(((dh2:ℤ)*(cZ-uZ-cgZ)+(dh1:ℤ)*(cZ-2*uZ-cgZ) -
     (dh1:ℤ)*(dh2:ℤ)*uZ)*(wY:ℤ)+((dh2:ℤ)+2*(dh1:ℤ))*uZ) else 0)+
   (if c.APQ=true then
    (c.AuP:ℤ)*(((c.dg:ℤ)*(cZ-(ABL:ℤ)*uZ)+(ABL:ℤ)*cgZ)*(wY:ℤ)) else 0)+
   (if c.mode=2 then (c.BGd:ℤ)*((cZ-4*uZ-cgZ)*(wY:ℤ)+uZ) else 0)
  have huQ:(uZ:ℚ)=(AEx:ℚ)*(CRs:ℚ):=by dsimp[uZ];push_cast;ring
  have Ets:L ((AbZ:ℚ)/(AEx:ℚ)) ((DoW:ℚ)/(CRs:ℚ))=
    ((c.Arw:ℚ)*(N:ℚ)*(uZ:ℚ)+(B7A:ℚ)*(ALb:ℚ))/((N:ℚ)*(ALb:ℚ)*(uZ:ℚ)):=by as_aux_lemma=>
   have LI:(0:ℚ)<(uZ:ℚ):=by rw[huQ];positivity
   have Mc:(uZ:ℚ)≠0:=LI.ne'
   have BLB:(AbZ:ℚ)/(AEx:ℚ)=(cZ:ℚ)/(uZ:ℚ):=by
    dsimp only[cZ,uZ];push_cast;field_simp[DSw.ne',Lo.ne']
   have L5:(DoW:ℚ)/(CRs:ℚ)=(cgZ:ℚ)/(uZ:ℚ):=by
    dsimp only[cgZ,uZ];push_cast;field_simp[DSw.ne',Lo.ne']
   rw[BLB,L5,eq_div_iff (by positivity)]
   set cQ:ℚ:=(cZ:ℚ);set cgQ:ℚ:=(cgZ:ℚ);set uQ:ℚ:=(uZ:ℚ)
   have K6:(cQ/uQ)*uQ=cQ:=div_mul_cancel₀ cQ Mc
   have K4:(cgQ/uQ)*uQ=cgQ:=div_mul_cancel₀ cgQ Mc
   have hcl:∀ a b:ℚ,(a*(b/(N:ℚ)))*((N:ℚ)*(ALb:ℚ)*uQ)=(a*(b*uQ))*(ALb:ℚ):=fun a b=>by
    rw[mul_assoc a,mul_assoc (N:ℚ),<-mul_assoc (b/(N:ℚ)) (N:ℚ),div_mul_cancel₀ b hNQ.ne'];ring
   have h0:((c.Arw:ℚ)/(ALb:ℚ))*((N:ℚ)*(ALb:ℚ)*uQ)=(c.Arw:ℚ)*(N:ℚ)*uQ:=by
    rw[mul_comm (N:ℚ),mul_assoc (ALb:ℚ),<-mul_assoc _ (ALb:ℚ),div_mul_cancel₀ _ CMG.ne'];ring
   have ha:((c.ua:ℚ)*((A:ℚ)/(N:ℚ)))*((N:ℚ)*(ALb:ℚ)*uQ)=((c.ua:ℚ)*(A:ℚ)*uQ)*(ALb:ℚ):=by
    rw[hcl];ring
   have h1:(cgQ/uQ*(wY:ℚ))*uQ=cgQ*(wY:ℚ):=by rw[mul_right_comm,K4]
   have h2:((cQ/uQ-1-cgQ/uQ)*(wY:ℚ)+1)*uQ=(cQ-uQ-cgQ)*(wY:ℚ)+uQ:=by linear_combination (wY:ℚ)*K6-(wY:ℚ)*K4
   have h3:((cQ/uQ-2-cgQ/uQ)*(wY:ℚ)+2)*uQ=(cQ-2*uQ-cgQ)*(wY:ℚ)+2*uQ:=by linear_combination (wY:ℚ)*K6-(wY:ℚ)*K4
   have h4:((cgQ/uQ-(c.dg:ℚ))*(wY:ℚ))*uQ=(cgQ-(c.dg:ℚ)*uQ)*(wY:ℚ):=by linear_combination (wY:ℚ)*K4
   have h5:((cQ/uQ-1-cgQ/uQ-(dh1:ℚ))*(wY:ℚ)+1)*uQ=(cQ-(1+(dh1:ℚ))*uQ-cgQ)*(wY:ℚ)+uQ:=by linear_combination (wY:ℚ)*K6-(wY:ℚ)*K4
   have h6:((cQ/uQ-2-cgQ/uQ-(dh2:ℚ))*(wY:ℚ)+2)*uQ=(cQ-(2+(dh2:ℚ))*uQ-cgQ)*(wY:ℚ)+2*uQ:=by linear_combination (wY:ℚ)*K6-(wY:ℚ)*K4
   have h7:(((dh2:ℚ)*(cQ/uQ-1-cgQ/uQ)+(dh1:ℚ)*(cQ/uQ-2-cgQ/uQ)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ)+((dh2:ℚ)+2*(dh1:ℚ)))*uQ=
     ((dh2:ℚ)*(cQ-uQ-cgQ)+(dh1:ℚ)*(cQ-2*uQ-cgQ)-(dh1:ℚ)*(dh2:ℚ)*uQ)*(wY:ℚ)+((dh2:ℚ)+2*(dh1:ℚ))*uQ:=by
    linear_combination ((dh2:ℚ)+(dh1:ℚ))*(wY:ℚ)*K6-((dh2:ℚ)+(dh1:ℚ))*(wY:ℚ)*K4
   have h8:(((c.dg:ℚ)*(cQ/uQ-(ABL:ℚ))+(ABL:ℚ)*(cgQ/uQ))*(wY:ℚ))*uQ=
     ((c.dg:ℚ)*(cQ-(ABL:ℚ)*uQ)+(ABL:ℚ)*cgQ)*(wY:ℚ):=by
    linear_combination (c.dg:ℚ)*(wY:ℚ)*K6+(ABL:ℚ)*(wY:ℚ)*K4
   have h9:((cQ/uQ-4-cgQ/uQ)*(wY:ℚ)+1)*uQ=(cQ-4*uQ-cgQ)*(wY:ℚ)+uQ:=by linear_combination (wY:ℚ)*K6-(wY:ℚ)*K4
   have Py:(B7A:ℚ)=
     -(c.ua:ℚ)*(A:ℚ)*uQ+
     (c.vg:ℚ)*(cgQ*(wY:ℚ))+
     (c.vh1:ℚ)*((cQ-uQ-cgQ)*(wY:ℚ)+uQ)+
     (c.vh2:ℚ)*((cQ-2*uQ-cgQ)*(wY:ℚ)+2*uQ)+
     (c.BGe:ℚ)*((cgQ-(c.dg:ℚ)*uQ)*(wY:ℚ))+
     (c.BF8:ℚ)*((cQ-(1+(dh1:ℚ))*uQ-cgQ)*(wY:ℚ)+uQ)+
     (c.BHF:ℚ)*((cQ-(2+(dh2:ℚ))*uQ-cgQ)*(wY:ℚ)+2*uQ)+
     (if 1<=dh1/\2<=dh2 then
      (c.vrh:ℚ)*(((dh2:ℚ)*(cQ-uQ-cgQ)+(dh1:ℚ)*(cQ-2*uQ-cgQ) -
       (dh1:ℚ)*(dh2:ℚ)*uQ)*(wY:ℚ)+((dh2:ℚ)+2*(dh1:ℚ))*uQ) else 0)+
     (if c.APQ=true then
      (c.AuP:ℚ)*(((c.dg:ℚ)*(cQ-(ABL:ℚ)*uQ)+(ABL:ℚ)*cgQ)*(wY:ℚ)) else 0)+
     (if c.mode=2 then (c.BGd:ℚ)*((cQ-4*uQ-cgQ)*(wY:ℚ)+uQ) else 0):=by
    dsimp only[B7A,cQ,cgQ,uQ];simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,
     Int.cast_natCast,Int.cast_ofNat,Int.cast_one,Int.cast_ite,Int.cast_zero]
   dsimp only[L]
   rw[Py]
   have DS1:∀ x y:ℚ,(x+y)*((N:ℚ)*(ALb:ℚ)*uQ)=
     x*((N:ℚ)*(ALb:ℚ)*uQ)+y*((N:ℚ)*(ALb:ℚ)*uQ):=fun _ _=>add_mul _ _ _
   have Q4:∀ x y:ℚ,(x-y)*((N:ℚ)*(ALb:ℚ)*uQ)=
     x*((N:ℚ)*(ALb:ℚ)*uQ)-y*((N:ℚ)*(ALb:ℚ)*uQ):=fun _ _=>sub_mul _ _ _
   have Lw:∀ (P:Prop) [Decidable P] (x:ℚ),
     (if P then x else 0)*((N:ℚ)*(ALb:ℚ)*uQ)=
     if P then x*((N:ℚ)*(ALb:ℚ)*uQ) else 0:=fun P _ x=>by rw[ite_mul,zero_mul]
   have K2:∀ x y:ℚ,(x+y)*(ALb:ℚ)=x*(ALb:ℚ)+y*(ALb:ℚ):=fun _ _=>add_mul _ _ _
   have Ln:∀ (P:Prop) [Decidable P] (x:ℚ),
     (if P then x else 0)*(ALb:ℚ)=if P then x*(ALb:ℚ) else 0:=fun P _ x=>by rw[ite_mul,zero_mul]
   conv_lhs=>
    rw[DS1,DS1,DS1,DS1,DS1,DS1,DS1,DS1,DS1,Q4]
    rw[Lw,Lw,Lw]
    rw[h0,ha,hcl,hcl,hcl,hcl,hcl,hcl,hcl,hcl,hcl]
    rw[h1,h2,h3,h4,h5,h6,h7,h8,h9]
   conv_rhs=>
    rw[K2,K2,K2,K2,K2,K2,K2,K2,K2]
    rw[Ln,Ln,Ln]
   simp only[neg_mul,sub_eq_add_neg,add_assoc]
  constructor
  .intro hm0
   have CAj:(c.m==0)=true:=beq_iff_eq.mpr hm0
   rw[if_pos CAj] at hep
   have hZ:c.Arw*(N:ℤ)*uZ+B7A<0:=by
    have h':=decide_eq_true_eq.mp hep
    simpa [B7A,cZ,cgZ,uZ,dh1,dh2,ABL,decide_eq_true_eq,beq_iff_eq] using h'
   have hm1:(ALb:ℚ)=1:=by rw[Kj];simp[CAj]
   rw[Ets,hm1,mul_one,mul_one]
   have LI:(0:ℚ)<(uZ:ℚ):=by rw[huQ];positivity
   exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
  .intro BF6
   have CAj:(c.m==0)=false:=beq_false_of_ne (Nat.ne_of_gt BF6)
   rw[if_neg (by simp[CAj])] at hep
   have DIi:0<c.AYm:=by by_contra h;simp[Nat.ne_of_gt BF6,show c.AYm=0 by omega] at h6
   have Gcl:(0:ℚ)<(c.AYm:ℚ):=by exact_mod_cast DIi
   have hZ:=decide_eq_true_eq.mp hep
   have hv:=Jsa 2 c.m c.s BF6 AbZ AEx (by exact_mod_cast hcD)
   simp only[Int.cast_natCast] at hv
   have D0S:(ALb:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by rw[Kj];simp[CAj]
   have GYm:(EXO c.m AEx:ℚ)=(N:ℚ)*(ALb:ℚ)*(8*(wY:ℚ)*(AEx:ℚ))*(AEx:ℚ):=by
    unfold EXO;rw[D0S];push_cast;ring
   have LI:(0:ℚ)<(uZ:ℚ):=by rw[huQ];positivity
   have FnL:L ((AbZ:ℚ)/(AEx:ℚ)) ((DoW:ℚ)/(CRs:ℚ)) -
      (c.vx:ℚ)*BF0 2 c.m c.s ((AbZ:ℚ)/(AEx:ℚ))=
     (((c.Arw:ℚ)*(N:ℚ)*(uZ:ℚ)+(B7A:ℚ)*(ALb:ℚ))*(8*(wY:ℚ)*(AEx:ℚ)) -
      (c.vx:ℚ)*(CRM 2 c.m c.s AbZ AEx:ℚ)*(CRs:ℚ))/
     ((N:ℚ)*(ALb:ℚ)*(8*(wY:ℚ)*(AEx:ℚ))*(uZ:ℚ)):=by
    rw[Ets,<-hv,GYm]
    exact N8 _ _ _ _ _ (8*(wY:ℚ)) _ _ _ _ hNQ.ne' CMG.ne' DSw.ne' Lo.ne' (mul_ne_zero (by norm_num) BMh.ne') huQ
   rw[FnL]
   have Fr0:(0:ℚ)<(N:ℚ)*(ALb:ℚ)*(8*(wY:ℚ)*(AEx:ℚ))*(uZ:ℚ):=
    mul_pos (mul_pos (mul_pos hNQ CMG) (mul_pos (mul_pos (by norm_num) BMh) DSw)) LI
   rw[show -(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ))= -((c.vx:ℚ)*(c.Agy:ℚ))/(c.AYm:ℚ) by ring]
   rw[div_lt_div_iff₀ Fr0 Gcl]
   have hZ':((c.Arw*(N:ℤ)*uZ+B7A*ALb)*(8*(wY:ℤ)*(AEx:ℤ)) -
     (c.vx:ℤ)*CRM 2 c.m c.s AbZ AEx*(CRs:ℤ))*(c.AYm:ℤ)<
     -((c.vx:ℤ)*(c.Agy:ℤ)*((N:ℤ)*ALb*(8*(wY:ℤ)*(AEx:ℤ))*uZ)):=by
    rw[Kj]
    simpa [B7A,cZ,cgZ,uZ,dh1,dh2,ABL,CAj,decide_eq_true_eq,beq_iff_eq] using hZ
   have hQ:(((c.Arw:ℚ)*(N:ℚ)*(uZ:ℚ)+(B7A:ℚ)*(ALb:ℚ))*(8*(wY:ℚ)*(AEx:ℚ)) -
     (c.vx:ℚ)*(CRM 2 c.m c.s AbZ AEx:ℚ)*(CRs:ℚ))*(c.AYm:ℚ)<
     -((c.vx:ℚ)*(c.Agy:ℚ)*((N:ℚ)*(ALb:ℚ)*(8*(wY:ℚ)*(AEx:ℚ))*(uZ:ℚ))):=by
    exact_mod_cast hZ'
   rw[neg_mul];exact hQ
 set CjG:ℕ:=max (2+dh2) (1+dh1)
 set cLoQ:ℚ:=(c.AP8:ℚ)/(c.ANo:ℚ)
 set cHiQ:ℚ:=(c.AIs:ℚ)/(c.AGM:ℚ)
 set cgMax:=fun (x:ℚ)=>max (c.dg:ℚ) (x-(CjG:ℚ)+2/(wY:ℚ))
 have M9:∀ (AbZ AEx:ℕ) (hcD:0<AEx),
   let den:=wY*AEx
   let lhs:=wY*AbZ+2*AEx
   let rhs:=(c.dg+CjG)*den
   let pr:ℕ × ℕ:=if lhs<=rhs then (c.dg,1) else (lhs-CjG*den,den)
   0<pr.2/\(pr.1:ℚ)/(pr.2:ℚ)=cgMax ((AbZ:ℚ)/(AEx:ℚ)):=by as_aux_lemma=>
  intro AbZ AEx hcD
  dsimp only[cgMax]
  have DSw:(0:ℚ)<(AEx:ℚ):=by exact_mod_cast hcD
  have HUh:0<wY*AEx:=Nat.mul_pos (by norm_num[wY]) hcD
  split_ifs with hle
  .refine ⟨by norm_num,?_⟩
   rw[Nat.cast_one,div_one]
   symm;apply max_eq_left
   have hQ:(wY:ℚ)*(AbZ:ℚ)+2*(AEx:ℚ)<=((c.dg:ℚ)+(CjG:ℚ))*((wY:ℚ)*(AEx:ℚ)):=by
    exact_mod_cast hle
   have h1:(AbZ:ℚ)/(AEx:ℚ)-(CjG:ℚ)+2/(wY:ℚ)=
     ((wY:ℚ)*(AbZ:ℚ)+2*(AEx:ℚ)-(CjG:ℚ)*((wY:ℚ)*(AEx:ℚ)))/((wY:ℚ)*(AEx:ℚ)):=by
    field_simp[DSw.ne',BMh.ne'];ring
   rw[h1,div_le_iff₀ (by positivity)];linarith only[hQ]
  .refine ⟨HUh,?_⟩
   have Mo:(c.dg+CjG)*(wY*AEx)<wY*AbZ+2*AEx:=Nat.lt_of_not_ge hle
   have AQ2:CjG*(wY*AEx)<=wY*AbZ+2*AEx:=
    (Nat.mul_le_mul_right (wY*AEx) (Nat.le_add_left CjG c.dg)).trans Mo.le
   have hQ:((c.dg:ℚ)+(CjG:ℚ))*((wY:ℚ)*(AEx:ℚ))<(wY:ℚ)*(AbZ:ℚ)+2*(AEx:ℚ):=by
    exact_mod_cast Mo
   have h1:((wY*AbZ+2*AEx-CjG*(wY*AEx):ℕ):ℚ)/((wY*AEx:ℕ):ℚ)=
     (AbZ:ℚ)/(AEx:ℚ)-(CjG:ℚ)+2/(wY:ℚ):=by
    rw[Nat.cast_sub AQ2];push_cast;field_simp[DSw.ne',BMh.ne'];ring
   rw[h1];symm;apply max_eq_right
   have h2:(AbZ:ℚ)/(AEx:ℚ)-(CjG:ℚ)+2/(wY:ℚ)=
     ((wY:ℚ)*(AbZ:ℚ)+2*(AEx:ℚ)-(CjG:ℚ)*((wY:ℚ)*(AEx:ℚ)))/((wY:ℚ)*(AEx:ℚ)):=by
    field_simp[DSw.ne',BMh.ne'];ring
   rw[h2,le_div_iff₀ (by positivity)];linarith only[hQ]
 have Ls:=M9 c.AP8 c.ANo D2x
 have Lq:=M9 c.AIs c.AGM Bu3
 have MP:c.m=0\/0<c.AYm:=by
  by_cases hm0:c.m=0
  .exact Or.inl hm0
  .refine Or.inr ?_;by_contra h;simp[hm0,show c.AYm=0 by omega] at h6
 have ⟨DeS,DeT⟩:=LEx c c.AP8 c.ANo _ _ D2x Ls.1 MP hepLoPair
 have ⟨hep2,hep3⟩:=LEx c c.AIs c.AGM _ _ Bu3 Lq.1 MP hepHiPair
 have hC0:=L7 c.AP8 c.ANo c.dg 1 D2x (by norm_num) DeS
 have hC1:=L7 c.AP8 c.ANo _ _ D2x Ls.1 DeT
 have hC2:=L7 c.AIs c.AGM c.dg 1 Bu3 (by norm_num) hep2
 have M8:=L7 c.AIs c.AGM _ _ Bu3 Lq.1 hep3
 rw[Nat.cast_one,div_one] at hC0 hC2
 rw[Ls.2] at hC1
 rw[Lq.2] at M8
 set t:ℚ:=(AZp-cLoQ)/(cHiQ-cLoQ)
 have ht0:0<=t:=div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr DQR).le
 have ht1:t<=1:=(div_le_one (sub_pos.mpr DQR)).mpr (sub_le_sub_right hhi _)
 have D0R:AZp=(1-t)*cLoQ+t*cHiQ:=by
  have BSg:cHiQ-cLoQ≠0:=(sub_pos.mpr DQR).ne'
  dsimp only[t];field_simp[BSg];ring
 have K8:AXa<=(1-t)*cgMax cLoQ+t*cgMax cHiQ:=by as_aux_lemma=>
  refine A91.trans ?_
  apply max_le
  .have h1:(c.dg:ℚ)<=cgMax cLoQ:=le_max_left _ _
   have h2:(c.dg:ℚ)<=cgMax cHiQ:=le_max_left _ _
   have hm1:=mul_le_mul_of_nonneg_left h1 (by linarith only[ht1]:(0:ℚ)<=1-t)
   have hm2:=mul_le_mul_of_nonneg_left h2 ht0
   linarith only[hm1,hm2]
  .have h1:cLoQ-(CjG:ℚ)+2/(wY:ℚ)<=cgMax cLoQ:=le_max_right _ _
   have h2:cHiQ-(CjG:ℚ)+2/(wY:ℚ)<=cgMax cHiQ:=le_max_right _ _
   have hm1:=mul_le_mul_of_nonneg_left h1 (by linarith only[ht1]:(0:ℚ)<=1-t)
   have hm2:=mul_le_mul_of_nonneg_left h2 ht0
   rw[D0R];linarith only[hm1,hm2]
 have K7:∀ ALm AQK ANG ATB s:ℚ,L ((1-s)*ALm+s*ANG) ((1-s)*AQK+s*ATB)=
   (1-s)*L ALm AQK+s*L ANG ATB:=by as_aux_lemma=>
  intro ALm AQK ANG ATB s
  have hconst:∀ a:ℚ,a=(1-s)*a+s*a:=fun a=>by ring
  have AyQ:∀ jS jO AZK Ahd:ℚ,((1-s)*jS+s*jO)+((1-s)*AZK+s*Ahd)=
    (1-s)*(jS+AZK)+s*(jO+Ahd):=fun _ _ _ _=>by ring
  have K9:∀ jS jO k:ℚ,((1-s)*jS+s*jO)+k=(1-s)*(jS+k)+s*(jO+k):=
   fun _ _ _=>by ring
  have K3:∀ k jS jO:ℚ,k*((1-s)*jS+s*jO)=(1-s)*(k*jS)+s*(k*jO):=
   fun _ _ _=>by ring
  have K2:∀ k jS jO:ℚ,((1-s)*jS+s*jO)*k=(1-s)*(jS*k)+s*(jO*k):=
   fun _ _ _=>by ring
  have hdiv:∀ k jS jO:ℚ,((1-s)*jS+s*jO)/k=(1-s)*(jS/k)+s*(jO/k):=
   fun _ _ _=>by ring
  have FRo:∀ (P:Prop) [Decidable P] (jS jO:ℚ),
    (if P then (1-s)*jS+s*jO else 0)=(1-s)*(if P then jS else 0)+s*(if P then jO else 0):=by
   intro P _ jS jO;split_ifs<;>ring
  have t0:(c.Arw:ℚ)/(ALb:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))=
    (1-s)*((c.Arw:ℚ)/(ALb:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)))+
    s*((c.Arw:ℚ)/(ALb:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))):=hconst _
  have t1:((1-s)*AQK+s*ATB)*(wY:ℚ)/(N:ℚ)=
    (1-s)*(AQK*(wY:ℚ)/(N:ℚ))+s*(ATB*(wY:ℚ)/(N:ℚ)):=by rw[K2,hdiv]
  have t2:(((1-s)*ALm+s*ANG-1-((1-s)*AQK+s*ATB))*(wY:ℚ)+1)/(N:ℚ)=
    (1-s)*(((ALm-1-AQK)*(wY:ℚ)+1)/(N:ℚ))+s*(((ANG-1-ATB)*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*ALm+s*ANG-1-((1-s)*AQK+s*ATB)=(1-s)*(ALm-1-AQK)+s*(ANG-1-ATB) by ring,
    K2,K9,hdiv]
  have t3:(((1-s)*ALm+s*ANG-2-((1-s)*AQK+s*ATB))*(wY:ℚ)+2)/(N:ℚ)=
    (1-s)*(((ALm-2-AQK)*(wY:ℚ)+2)/(N:ℚ))+s*(((ANG-2-ATB)*(wY:ℚ)+2)/(N:ℚ)):=by
   rw[show (1-s)*ALm+s*ANG-2-((1-s)*AQK+s*ATB)=(1-s)*(ALm-2-AQK)+s*(ANG-2-ATB) by ring,
    K2,K9,hdiv]
  have t4:(((1-s)*AQK+s*ATB-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ)=
    (1-s)*(((AQK-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ))+s*(((ATB-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ)):=by
   rw[show (1-s)*AQK+s*ATB-(c.dg:ℚ)=(1-s)*(AQK-(c.dg:ℚ))+s*(ATB-(c.dg:ℚ)) by ring,K2,hdiv]
  have t5:(((1-s)*ALm+s*ANG-1-((1-s)*AQK+s*ATB)-(dh1:ℚ))*(wY:ℚ)+1)/(N:ℚ)=
    (1-s)*(((ALm-1-AQK-(dh1:ℚ))*(wY:ℚ)+1)/(N:ℚ))+
    s*(((ANG-1-ATB-(dh1:ℚ))*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*ALm+s*ANG-1-((1-s)*AQK+s*ATB)-(dh1:ℚ)=
     (1-s)*(ALm-1-AQK-(dh1:ℚ))+s*(ANG-1-ATB-(dh1:ℚ)) by ring,K2,K9,hdiv]
  have t6:(((1-s)*ALm+s*ANG-2-((1-s)*AQK+s*ATB)-(dh2:ℚ))*(wY:ℚ)+2)/(N:ℚ)=
    (1-s)*(((ALm-2-AQK-(dh2:ℚ))*(wY:ℚ)+2)/(N:ℚ))+
    s*(((ANG-2-ATB-(dh2:ℚ))*(wY:ℚ)+2)/(N:ℚ)):=by
   rw[show (1-s)*ALm+s*ANG-2-((1-s)*AQK+s*ATB)-(dh2:ℚ)=
     (1-s)*(ALm-2-AQK-(dh2:ℚ))+s*(ANG-2-ATB-(dh2:ℚ)) by ring,K2,K9,hdiv]
  have t7:((((dh2:ℚ)*((1-s)*ALm+s*ANG-1-((1-s)*AQK+s*ATB))+
     (dh1:ℚ)*((1-s)*ALm+s*ANG-2-((1-s)*AQK+s*ATB))-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ)+
     ((dh2:ℚ)+2*(dh1:ℚ)))/(N:ℚ))=
    (1-s)*((((dh2:ℚ)*(ALm-1-AQK)+(dh1:ℚ)*(ALm-2-AQK)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ)+
     ((dh2:ℚ)+2*(dh1:ℚ)))/(N:ℚ))+
    s*((((dh2:ℚ)*(ANG-1-ATB)+(dh1:ℚ)*(ANG-2-ATB)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ)+
     ((dh2:ℚ)+2*(dh1:ℚ)))/(N:ℚ)):=by
   rw[show (dh2:ℚ)*((1-s)*ALm+s*ANG-1-((1-s)*AQK+s*ATB))+
      (dh1:ℚ)*((1-s)*ALm+s*ANG-2-((1-s)*AQK+s*ATB))-(dh1:ℚ)*(dh2:ℚ)=
     (1-s)*((dh2:ℚ)*(ALm-1-AQK)+(dh1:ℚ)*(ALm-2-AQK)-(dh1:ℚ)*(dh2:ℚ))+
     s*((dh2:ℚ)*(ANG-1-ATB)+(dh1:ℚ)*(ANG-2-ATB)-(dh1:ℚ)*(dh2:ℚ)) by ring,
    K2,K9,hdiv]
  have t8:((((c.dg:ℚ)*((1-s)*ALm+s*ANG-(ABL:ℚ))+
     (ABL:ℚ)*((1-s)*AQK+s*ATB))*(wY:ℚ))/(N:ℚ))=
    (1-s)*((((c.dg:ℚ)*(ALm-(ABL:ℚ))+(ABL:ℚ)*AQK)*(wY:ℚ))/(N:ℚ))+
    s*((((c.dg:ℚ)*(ANG-(ABL:ℚ))+(ABL:ℚ)*ATB)*(wY:ℚ))/(N:ℚ)):=by
   rw[show (c.dg:ℚ)*((1-s)*ALm+s*ANG-(ABL:ℚ))+(ABL:ℚ)*((1-s)*AQK+s*ATB)=
     (1-s)*((c.dg:ℚ)*(ALm-(ABL:ℚ))+(ABL:ℚ)*AQK)+
     s*((c.dg:ℚ)*(ANG-(ABL:ℚ))+(ABL:ℚ)*ATB) by ring,K2,hdiv]
  have t9:(((1-s)*ALm+s*ANG-4-((1-s)*AQK+s*ATB))*(wY:ℚ)+1)/(N:ℚ)=
    (1-s)*(((ALm-4-AQK)*(wY:ℚ)+1)/(N:ℚ))+s*(((ANG-4-ATB)*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*ALm+s*ANG-4-((1-s)*AQK+s*ATB)=(1-s)*(ALm-4-AQK)+s*(ANG-4-ATB) by ring,
    K2,K9,hdiv]
  dsimp only[L]
  conv_lhs=>
   rw[t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
   rw[K3,K3,K3,K3,K3,K3,K3,K3,K3]
   rw[FRo,FRo,FRo]
   rw[AyQ,AyQ,AyQ,AyQ,AyQ,AyQ,AyQ,AyQ,AyQ]
 have NL:∀ B:ℚ,
   L cLoQ (c.dg:ℚ)<B→L cLoQ (cgMax cLoQ)<B ->
   L cHiQ (c.dg:ℚ)<B→L cHiQ (cgMax cHiQ)<B ->
   L AZp AXa<B:=by as_aux_lemma=>
  intro B hb0 hb1 hb2 hb3
  have LR:L AZp ((1-t)*cgMax cLoQ+t*cgMax cHiQ)<B:=by
   rw[D0R,K7];exact u0C ht0 ht1 hb1 hb3
  have LP:L AZp (c.dg:ℚ)<B:=by
   have:(c.dg:ℚ)=(1-t)*(c.dg:ℚ)+t*(c.dg:ℚ):=by ring
   rw[D0R,this,K7];exact u0C ht0 ht1 hb0 hb2
  set yTop:ℚ:=(1-t)*cgMax cLoQ+t*cgMax cHiQ
  by_cases heq:(c.dg:ℚ)=yTop
  .have L5:AXa=(c.dg:ℚ):=le_antisymm (K8.trans heq.ge) A5g
   rwa [L5]
  .have hlt:(c.dg:ℚ)<yTop:=lt_of_le_of_ne (A5g.trans K8) heq
   set u:ℚ:=(AXa-(c.dg:ℚ))/(yTop-(c.dg:ℚ))
   have hu0:0<=u:=div_nonneg (sub_nonneg.mpr A5g) (sub_pos.mpr hlt).le
   have hu1:u<=1:=(div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right K8 _)
   have M5:AXa=(1-u)*(c.dg:ℚ)+u*yTop:=by
    have BSg:yTop-(c.dg:ℚ)≠0:=(sub_pos.mpr hlt).ne'
    dsimp only[u];field_simp[BSg];ring
   have Lx:AZp=(1-u)*AZp+u*AZp:=by ring
   rw[Lx,M5,K7];exact u0C hu0 hu1 LP LR
 constructor
 .intro hm0
  have D7N:c.vx=0:=by by_contra UA;simp[hm0,UA] at h5
  have D2u:L AZp AXa<0:=NL 0 (hC0.1 hm0) (hC1.1 hm0) (hC2.1 hm0) (M8.1 hm0)
  have I7w:(0:ℚ)<=L AZp AXa:=by simpa [D7N] using EqU
  exact (not_lt_of_ge I7w) D2u
 .intro BF6
  have CAj:(c.m==0)=false:=beq_false_of_ne (Nat.ne_of_gt BF6)
  have GYo:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt BF6,show c.vx=0 by clear * - h;omega] at h6
  have Ezc:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast GYo
  have Gp9:=u9G 2 c.m c.s BF6 hlo hhi DQR
  set vLo:ℚ:=BF0 2 c.m c.s cLoQ
  set vHi:ℚ:=BF0 2 c.m c.s cHiQ
  set B:ℚ:= -(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ))
  have LR:L AZp ((1-t)*cgMax cLoQ+t*cgMax cHiQ)-(c.vx:ℚ)*((1-t)*vLo+t*vHi)<B:=by as_aux_lemma=>
   rw[D0R,K7]
   have hcc:=u0C ht0 ht1 (hC1.2 BF6) (M8.2 BF6)
   linarith only[hcc]
  have LP:L AZp (c.dg:ℚ)-(c.vx:ℚ)*((1-t)*vLo+t*vHi)<B:=by as_aux_lemma=>
   have:(c.dg:ℚ)=(1-t)*(c.dg:ℚ)+t*(c.dg:ℚ):=by ring
   rw[D0R,this,K7]
   have hcc:=u0C ht0 ht1 (hC0.2 BF6) (hC2.2 BF6)
   linarith only[hcc]
  have D2u:L AZp AXa-(c.vx:ℚ)*((1-t)*vLo+t*vHi)<B:=by as_aux_lemma=>
   set yTop:ℚ:=(1-t)*cgMax cLoQ+t*cgMax cHiQ
   by_cases heq:(c.dg:ℚ)=yTop
   .have L5:AXa=(c.dg:ℚ):=le_antisymm (K8.trans heq.ge) A5g
    rwa [L5]
   .have hlt:(c.dg:ℚ)<yTop:=lt_of_le_of_ne (A5g.trans K8) heq
    set u:ℚ:=(AXa-(c.dg:ℚ))/(yTop-(c.dg:ℚ))
    have hu0:0<=u:=div_nonneg (sub_nonneg.mpr A5g) (sub_pos.mpr hlt).le
    have hu1:u<=1:=(div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right K8 _)
    have M5:AXa=(1-u)*(c.dg:ℚ)+u*yTop:=by
     have BSg:yTop-(c.dg:ℚ)≠0:=(sub_pos.mpr hlt).ne'
     dsimp only[u];field_simp[BSg];ring
    have Lx:AZp=(1-u)*AZp+u*AZp:=by ring
    rw[Lx,M5,K7]
    have hcc:=u0C hu0 hu1 LP LR
    linarith only[hcc]
  rw[if_neg (by simp[CAj])] at Abb
  refine ⟨?_,Abb⟩
  have h1:(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ))<
    (c.vx:ℚ)*(BF0 2 c.m c.s AZp-(∑ i:Idx,A1f 2 c.m c.s (k i))/(N:ℚ)):=by as_aux_lemma=>
   dsimp only[B,vLo,vHi] at D2u
   have hsm:=mul_le_mul_of_nonneg_left Gp9 Ezc.le
   linarith only[D2u,EqU,hsm]
  exact lt_of_mul_lt_mul_left h1 Ezc.le
