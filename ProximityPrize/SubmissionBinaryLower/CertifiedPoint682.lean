import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
set_option Elab.async false
set_option linter.all false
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
theorem RoZ (c:BQm) (AM9:G1D c=true)
  (AZp:ℚ) (hlo:(c.AP8:ℚ)/(c.ANo:ℚ)<=AZp)
  (hhi:AZp<=(c.AIs:ℚ)/(c.AGM:ℚ))
  (Az:Finset Idx) (hAz:A<=Az.card)
  (k:Idx->ℕ)
  (hf1:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=(AZp-1)*(wY:ℚ)+1)
  (hf2:(∑ i∈Az,((2*k i-2:ℕ):ℚ))<=(AZp-2)*(wY:ℚ)+2)
  (I8N:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=(AZp-1-(c.d1:ℚ))*(wY:ℚ)+1)
  (K7:(∑ i:Idx,((2*k i-2-c.d2:ℕ):ℚ))<=(AZp-2-(c.d2:ℚ))*(wY:ℚ)+2)
  (Bv9:1<=c.d1/\2<=c.d2 ->
   (∑ i:Idx,(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ))<=
    ((c.d2:ℚ)*(AZp-1)+(c.d1:ℚ)*(AZp-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ)+
     ((c.d2:ℚ)+2*(c.d1:ℚ))):
  (c.m=0->False)/\
  (0<c.m ->
   (c.Agy:ℚ)/(c.AYm:ℚ)<
    BF0 2 c.m c.s AZp-(∑ i:Idx,A1f 2 c.m c.s (k i))/(N:ℚ)/\
   Cwu 2 c.m c.s c.AIs c.AGM c.Agy c.AYm 1=true):=by
 unfold G1D at AM9
 dsimp only at AM9
 by_cases h1:(c.ANo==0 || c.AGM==0)=true
 .rw[if_pos h1] at AM9;cases AM9
 rw[if_neg h1] at AM9
 by_cases h2:(!decide ((c.AP8:ℤ)*(c.AGM:ℤ)<(c.AIs:ℤ)*(c.ANo:ℤ)))=true
 .rw[if_pos h2] at AM9;cases AM9
 rw[if_neg h2] at AM9
 by_cases h3:(c.m==0 && c.vx !=0)=true
 .rw[if_pos h3] at AM9;cases AM9
 rw[if_neg h3] at AM9
 by_cases h4:(c.m !=0 && (c.s<2 || c.vx==0 || c.Agy==0 || c.AYm==0))=true
 .rw[if_pos h4] at AM9;cases AM9
 rw[if_neg h4] at AM9
 have D2x:0<c.ANo:=by by_contra h;simp[show c.ANo=0 by omega] at h1
 have Bu3:0<c.AGM:=by by_contra h;simp[show c.AGM=0 by omega] at h1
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
 simp only[Bool.and_eq_true] at AM9
 rcases AM9 with ⟨⟨⟨D11,hpt⟩,⟨hepLo,hepHi⟩⟩,Abb⟩
 set K0:ℕ:=max c.d1 c.d2+3
 set ALb:ℤ:=if c.m==0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 have GTf:0<ALb:=by
  dsimp[ALb];split_ifs with hm0
  .norm_num
  .have:0<c.m:=Nat.pos_of_ne_zero (fun h=>by simp[h] at hm0);positivity
 have CMG:(0:ℚ)<(ALb:ℚ):=by exact_mod_cast GTf
 have hNQ:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have EW2:(Fintype.card Idx:ℚ)=(N:ℚ):=by
  have:Fintype.card Idx=N:=by rw[BinaryIRSProfile.card_index];rfl
  exact_mod_cast this
 have Cx1:∀ k0:ℕ,(c.vx:ℚ)*((ujd 2 c.m c.s k0:ℚ)/(ALb:ℚ))=
   (c.vx:ℚ)*A1f 2 c.m c.s k0:=by
  intro k0
  by_cases hm0:c.m=0
  .have D7N:c.vx=0:=by by_contra UA;simp[hm0,UA] at h3
   simp[D7N]
  .have BF6:0<c.m:=Nat.pos_of_ne_zero hm0
   have BZW:(c.m==0)=false:=beq_false_of_ne hm0
   have D0S:(ALb:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[ALb];simp[BZW]
   rw[D0S,Jq9 2 c.m c.s k0 BF6]
 have GWj:∀ (k0:ℕ) (α:ℚ),(α=0\/α=1) ->
   (c.vx:ℚ)*A1f 2 c.m c.s k0+(c.ua:ℚ)*α<=
   (c.Arw:ℚ)/(ALb:ℚ)+
   (c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ))+
   (c.vf2:ℚ)*(α*((2*k0-2:ℕ):ℚ))+
   (c.Bge:ℚ)*((2*k0-1-c.d1:ℕ):ℚ)+
   (c.C2m:ℚ)*((2*k0-2-c.d2:ℕ):ℚ)+
   (if 1<=c.d1/\2<=c.d2 then (c.BRQ:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
  have Erw:∀ k0≤K0,
    (c.vx:ℚ)*A1f 2 c.m c.s k0+
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ))<=
    (c.Arw:ℚ)/(ALb:ℚ)+
    (c.Bge:ℚ)*((2*k0-1-c.d1:ℕ):ℚ)+
    (c.C2m:ℚ)*((2*k0-2-c.d2:ℕ):ℚ)+
    (if 1<=c.d1/\2<=c.d2 then (c.BRQ:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
   intro k0 hk0
   have hb:=decide_eq_true_eq.mp ((MsO _ _).mp hpt k0 (by omega))
   have hQ:((c.vx:ℚ)*(ujd 2 c.m c.s k0:ℚ)+
     (max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)) -
      (c.Bge:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) -
      (c.C2m:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) -
      (if 1<=c.d1/\2<=c.d2 then (c.BRQ:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0))*(ALb:ℚ))<=
     (c.Arw:ℚ):=by
    have hZ:((c.vx:ℤ)*ujd 2 c.m c.s k0+
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k0-2:ℕ):ℤ)) -
       (c.Bge:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (c.C2m:ℤ)*((2*k0-2-c.d2:ℕ):ℤ) -
       (if 1<=c.d1/\2<=c.d2 then (c.BRQ:ℤ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℤ) else 0))*ALb:ℚ)<=
      (c.Arw:ℚ):=by
     exact_mod_cast (by simpa [decide_eq_true_eq] using hb:
      (c.vx:ℤ)*ujd 2 c.m c.s k0+
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k0-2:ℕ):ℤ)) -
       (c.Bge:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (c.C2m:ℤ)*((2*k0-2-c.d2:ℕ):ℤ) -
       (if 1<=c.d1/\2<=c.d2 then (c.BRQ:ℤ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℤ) else 0))*ALb<=c.Arw)
    push_cast [Int.cast_max] at hZ
    split_ifs at hZ ⊢<;>linarith
   rw[<-Cx1 k0]
   have hdiv:=div_le_div_of_nonneg_right hQ CMG.le
   rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ CMG.ne'] at hdiv
   linarith
  intro k0 α hα
  have FnM:(c.ua:ℚ)*α-(c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ))-(c.vf2:ℚ)*(α*((2*k0-2:ℕ):ℚ))<=
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)):=by
   rcases hα with rfl | rfl
   .simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   .simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0<=K0
  .linarith [Erw k0 hk0]
  .have hgt:K0<=k0:=by omega
   have ATm:=Erw K0 le_rfl
   have GTg:max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ))<=
     max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*K0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*K0-2:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:((2*K0-1:ℕ):ℚ)<=((2*k0-1:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-1<=2*k0-1)
    have h2:((2*K0-2:ℕ):ℚ)<=((2*k0-2:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-2<=2*k0-2)
    have hm1:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
    have hm2:=mul_le_mul_of_nonneg_left h2 (show (0:ℚ)<=(c.vf2:ℚ) by positivity)
    linarith only[hm1,hm2]
   have GVC:=JrA 2 c.m c.s K0 k0 (by dsimp[K0];omega) hgt
   have B6j:=decide_eq_true_eq.mp D11
   have I8Y:(c.vx:ℚ)*(A1f 2 c.m c.s K0-A1f 2 c.m c.s (K0-1))<=
     2*(c.Bge:ℚ)+2*(c.C2m:ℚ)+
     (if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℚ)+(c.d2:ℚ))*(c.BRQ:ℚ) else 0):=by
    have h1:((c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ)))<=
      (2*(c.Bge:ℚ)+2*(c.C2m:ℚ)+
       (if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℚ)+(c.d2:ℚ))*(c.BRQ:ℚ) else 0))*(ALb:ℚ):=by
     have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ)<=
       ((2*(c.Bge:ℤ)+2*(c.C2m:ℤ)+
        if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℤ)+(c.d2:ℤ))*(c.BRQ:ℤ) else 0)*ALb:ℚ):=by
      exact_mod_cast (by simpa [decide_eq_true_eq] using B6j)
     push_cast at hZ
     split_ifs at hZ ⊢<;>linarith
    have h2:=div_le_div_of_nonneg_right h1 CMG.le
    rw[mul_div_cancel_right₀ _ CMG.ne'] at h2
    have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(ALb:ℚ)=
      (c.vx:ℚ)*(A1f 2 c.m c.s K0-A1f 2 c.m c.s (K0-1)):=by
     rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,Cx1 K0,Cx1 (K0-1),<-mul_sub]
    linarith
   have K5:((2*K0-1-c.d1:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)<=((2*k0-1-c.d1:ℕ):ℚ):=by
    exact_mod_cast (by dsimp[K0] at*;omega:(2*K0-1-c.d1)+2*(k0-K0)<=2*k0-1-c.d1)
   have K6:((2*K0-2-c.d2:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)<=((2*k0-2-c.d2:ℕ):ℚ):=by
    exact_mod_cast (by dsimp[K0] at*;omega:(2*K0-2-c.d2)+2*(k0-K0)<=2*k0-2-c.d2)
   have K2:(if 1<=c.d1/\2<=c.d2 then
     (c.BRQ:ℚ)*(ug0 c.d1 (2*K0-1) c.d2 (2*K0-2):ℚ)+
     2*((c.d1:ℚ)+(c.d2:ℚ))*(c.BRQ:ℚ)*((k0-K0:ℕ):ℚ) else 0)<=
     (if 1<=c.d1/\2<=c.d2 then (c.BRQ:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
    split_ifs with hr
    .have hre:ug0 c.d1 (2*K0-1) c.d2 (2*K0-2)+2*(c.d1+c.d2)*(k0-K0)<=
       ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):=by
      unfold ug0
      have FKG:c.d1≠0:=by omega
      have GcE:c.d2≠0:=by omega
      simp only[FKG,GcE,↓reduceIte]
      have hza:c.d1-(2*K0-1)=0:=by dsimp[K0];omega
      have hzb:c.d2-(2*K0-2)=0:=by dsimp[K0];omega
      have hzc:c.d1-(2*k0-1)=0:=by dsimp[K0] at hgt;omega
      have hzd:c.d2-(2*k0-2)=0:=by dsimp[K0] at hgt;omega
      rw[hza,hzb,hzc,hzd,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
      have hK1:c.d1<=2*K0-2:=by dsimp[K0];omega
      have K8:c.d2<=2*K0-2:=by dsimp[K0];omega
      have hk1:c.d1<=2*k0-2:=by omega
      have hk2:c.d2<=2*k0-2:=by omega
      have B6h:c.d1*c.d2<=c.d2*(2*K0-1)+c.d1*(2*K0-2):=by nlinarith only[hK1,K8]
      have CfE:c.d1*c.d2<=c.d2*(2*k0-1)+c.d1*(2*k0-2):=by nlinarith only[hk1,hk2]
      have Ild:K0<=k0:=hgt
      zify [B6h,CfE,Ild,show 1<=2*K0 by dsimp[K0];omega,
       show 1<=2*k0 by dsimp[K0] at hgt;omega,
       show 2<=2*K0 by dsimp[K0];omega,show 2<=2*k0 by dsimp[K0] at hgt;omega]
      ring_nf;linarith
     have I8V:(ug0 c.d1 (2*K0-1) c.d2 (2*K0-2):ℚ)+
       2*((c.d1:ℚ)+(c.d2:ℚ))*((k0-K0:ℕ):ℚ)<=
       (ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ):=by exact_mod_cast hre
     have hm:=mul_le_mul_of_nonneg_left I8V (show (0:ℚ)<=(c.BRQ:ℚ) by positivity)
     linarith only[hm]
    .exact le_rfl
   have Ie5:(0:ℚ)<=((k0-K0:ℕ):ℚ):=by positivity
   have GYn:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have Ie7:(0:ℚ)<=(c.Bge:ℚ):=by positivity
   have K4:(0:ℚ)<=(c.C2m:ℚ):=by positivity
   have GWk:=mul_le_mul_of_nonneg_left GVC GYn
   have GWm:=mul_le_mul_of_nonneg_right I8Y Ie5
   have Ie0:=mul_le_mul_of_nonneg_left K5 Ie7
   have K3:=mul_le_mul_of_nonneg_left K6 K4
   split_ifs at ATm K2 GWm ⊢<;>
    linarith only[FnM,ATm,GTg,GWk,GWm,Ie0,K3,K2]
 let L (x:ℚ):ℚ:=
  (c.Arw:ℚ)/(ALb:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))+
  (c.vf1:ℚ)*(((x-1)*(wY:ℚ)+1)/(N:ℚ))+
  (c.vf2:ℚ)*(((x-2)*(wY:ℚ)+2)/(N:ℚ))+
  (c.Bge:ℚ)*(((x-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ))+
  (c.C2m:ℚ)*(((x-2-(c.d2:ℚ))*(wY:ℚ)+2)/(N:ℚ))+
  (if 1<=c.d1/\2<=c.d2 then
   (c.BRQ:ℚ)*((((c.d2:ℚ)*(x-1)+(c.d1:ℚ)*(x-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ)+
    ((c.d2:ℚ)+2*(c.d1:ℚ)))/(N:ℚ))
   else 0)
 have EqU:(c.vx:ℚ)*((∑ i:Idx,A1f 2 c.m c.s (k i))/(N:ℚ))<=L AZp:=by
  have GcY:∀ i:Idx,
    (c.vx:ℚ)*A1f 2 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0)<=
    (c.Arw:ℚ)/(ALb:ℚ)+
    (c.vf1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ))+
    (c.vf2:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-2:ℕ):ℚ))+
    (c.Bge:ℚ)*((2*k i-1-c.d1:ℕ):ℚ)+(c.C2m:ℚ)*((2*k i-2-c.d2:ℕ):ℚ)+
    (if 1<=c.d1/\2<=c.d2 then (c.BRQ:ℚ)*(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ) else 0):=
   fun i=>GWj (k i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have ACa:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>GcY i
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,EW2] at ACa
  have GWQ:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by simp[Finset.sum_ite_mem]
  have EHR:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ))=
    ∑ i∈Az,((2*k i-1:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have IiU:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-2:ℕ):ℚ))=
    ∑ i∈Az,((2*k i-2:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[GWQ,EHR,IiU] at ACa
  have Gpn:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast hAz
  have Fl4:(∑ i:Idx,if 1<=c.d1/\2<=c.d2 then
     (c.BRQ:ℚ)*(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ) else 0)<=
    (if 1<=c.d1/\2<=c.d2 then
     (c.BRQ:ℚ)*(((c.d2:ℚ)*(AZp-1)+(c.d1:ℚ)*(AZp-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ)+
      ((c.d2:ℚ)+2*(c.d1:ℚ))) else 0):=by
   split_ifs with hr
   .rw[<-Finset.mul_sum];exact mul_le_mul_of_nonneg_left (Bv9 hr) (by positivity)
   .simp
  have AZ0:(c.vx:ℚ)*(∑ i:Idx,A1f 2 c.m c.s (k i))<=(N:ℚ)*L AZp:=by
   have hNL:(N:ℚ)*L AZp=
     (N:ℚ)*((c.Arw:ℚ)/(ALb:ℚ))-(c.ua:ℚ)*(A:ℚ)+
     (c.vf1:ℚ)*((AZp-1)*(wY:ℚ)+1)+
     (c.vf2:ℚ)*((AZp-2)*(wY:ℚ)+2)+
     (c.Bge:ℚ)*((AZp-1-(c.d1:ℚ))*(wY:ℚ)+1)+
     (c.C2m:ℚ)*((AZp-2-(c.d2:ℚ))*(wY:ℚ)+2)+
     (if 1<=c.d1/\2<=c.d2 then
      (c.BRQ:ℚ)*(((c.d2:ℚ)*(AZp-1)+(c.d1:ℚ)*(AZp-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ)+
       ((c.d2:ℚ)+2*(c.d1:ℚ))) else 0):=by
    dsimp only[L];split_ifs<;>(field_simp[hNQ.ne'];try ring)
   rw[hNL]
   have h1:=mul_le_mul_of_nonneg_left Gpn (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left hf1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left hf2 (show (0:ℚ)<=(c.vf2:ℚ) by positivity)
   have h4:=mul_le_mul_of_nonneg_left I8N (show (0:ℚ)<=(c.Bge:ℚ) by positivity)
   have h5:=mul_le_mul_of_nonneg_left K7 (show (0:ℚ)<=(c.C2m:ℚ) by positivity)
   linarith
  rw[<-mul_div_assoc,div_le_iff₀' hNQ]
  exact AZ0
 have GTd:∀ (x y t:ℚ),L ((1-t)*x+t*y)=(1-t)*L x+t*L y:=by
  intro x y t;dsimp only[L];split_ifs<;>ring
 set t:ℚ:=(AZp-(c.AP8:ℚ)/(c.ANo:ℚ))/
   ((c.AIs:ℚ)/(c.AGM:ℚ)-(c.AP8:ℚ)/(c.ANo:ℚ))
 have ht0:0<=t:=div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr DQR).le
 have ht1:t<=1:=(div_le_one (sub_pos.mpr DQR)).mpr (sub_le_sub_right hhi _)
 have D0R:AZp=(1-t)*((c.AP8:ℚ)/(c.ANo:ℚ))+t*((c.AIs:ℚ)/(c.AGM:ℚ)):=
  Mp6 DQR
 have Gb6:∀ (AbZ AEx:ℕ) (hcD:0<AEx),IAw c AbZ AEx=true ->
   (c.m=0→L ((AbZ:ℚ)/(AEx:ℚ))<0)/\
   (0<c.m→L ((AbZ:ℚ)/(AEx:ℚ))-(c.vx:ℚ)*BF0 2 c.m c.s ((AbZ:ℚ)/(AEx:ℚ))<
    -(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ))):=by
  intro AbZ AEx hcD hep
  have DSw:(0:ℚ)<(AEx:ℚ):=by exact_mod_cast hcD
  have BMh:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  unfold IAw at hep;dsimp only at hep
  set B7A:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*(AEx:ℤ)+
   (c.vf1:ℤ)*(((AbZ:ℤ)-(AEx:ℤ))*(wY:ℤ)+(AEx:ℤ))+
   (c.vf2:ℤ)*(((AbZ:ℤ)-2*(AEx:ℤ))*(wY:ℤ)+2*(AEx:ℤ))+
   (c.Bge:ℤ)*(((AbZ:ℤ)-(1+(c.d1:ℤ))*(AEx:ℤ))*(wY:ℤ)+(AEx:ℤ))+
   (c.C2m:ℤ)*(((AbZ:ℤ)-(2+(c.d2:ℤ))*(AEx:ℤ))*(wY:ℤ)+2*(AEx:ℤ))+
   if 1<=c.d1/\2<=c.d2 then
    (c.BRQ:ℤ)*(((c.d2:ℤ)*((AbZ:ℤ)-(AEx:ℤ))+(c.d1:ℤ)*((AbZ:ℤ)-2*(AEx:ℤ)) -
     (c.d1:ℤ)*(c.d2:ℤ)*(AEx:ℤ))*(wY:ℤ)+((c.d2:ℤ)+2*(c.d1:ℤ))*(AEx:ℤ))
   else 0
  have Ets:L ((AbZ:ℚ)/(AEx:ℚ))=
    ((c.Arw:ℚ)*(N:ℚ)*(AEx:ℚ)+(B7A:ℚ)*(ALb:ℚ))/((N:ℚ)*(ALb:ℚ)*(AEx:ℚ)):=by
   dsimp only[L,B7A]
   split_ifs<;>(push_cast;field_simp[hNQ.ne',CMG.ne',DSw.ne'];ring)
  constructor
  .intro hm0
   have CAj:(c.m==0)=true:=beq_iff_eq.mpr hm0
   rw[if_pos CAj] at hep
   have hZ:c.Arw*(N:ℤ)*(AEx:ℤ)+B7A<0:=by
    simpa [B7A,decide_eq_true_eq] using decide_eq_true_eq.mp hep
   have hm1:(ALb:ℚ)=1:=by dsimp[ALb];simp[CAj]
   rw[Ets,hm1,mul_one,mul_one]
   exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
  .intro BF6
   have CAj:(c.m==0)=false:=beq_false_of_ne (Nat.ne_of_gt BF6)
   rw[if_neg (by simp[CAj])] at hep
   have DIi:0<c.AYm:=by by_contra h;simp[Nat.ne_of_gt BF6,show c.AYm=0 by omega] at h4
   have Gcl:(0:ℚ)<(c.AYm:ℚ):=by exact_mod_cast DIi
   have hZ:=decide_eq_true_eq.mp hep
   have hv:=Jsa 2 c.m c.s BF6 AbZ AEx (by exact_mod_cast hcD)
   simp only[Int.cast_natCast] at hv
   have D0S:(ALb:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[ALb];simp[CAj]
   have GYm:(EXO c.m AEx:ℚ)=(N:ℚ)*(ALb:ℚ)*(8*(wY:ℚ)*(AEx:ℚ))*(AEx:ℚ):=by
    unfold EXO;rw[D0S];push_cast;ring
   have FnL:L ((AbZ:ℚ)/(AEx:ℚ))-(c.vx:ℚ)*BF0 2 c.m c.s ((AbZ:ℚ)/(AEx:ℚ))=
     (((c.Arw:ℚ)*(N:ℚ)*(AEx:ℚ)+(B7A:ℚ)*(ALb:ℚ))*(8*(wY:ℚ)*(AEx:ℚ)) -
      (c.vx:ℚ)*(CRM 2 c.m c.s AbZ AEx:ℚ))/
     ((N:ℚ)*(ALb:ℚ)*(8*(wY:ℚ)*(AEx:ℚ))*(AEx:ℚ)):=by
    rw[Ets,<-hv,GYm];field_simp[hNQ.ne',CMG.ne',DSw.ne',BMh.ne']
   rw[FnL]
   have Fr0:(0:ℚ)<(N:ℚ)*(ALb:ℚ)*(8*(wY:ℚ)*(AEx:ℚ))*(AEx:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ))= -((c.vx:ℚ)*(c.Agy:ℚ))/(c.AYm:ℚ) by ring]
   rw[div_lt_div_iff₀ Fr0 Gcl]
   have hQ:(((c.Arw:ℤ)*(N:ℤ)*(AEx:ℤ)+B7A*ALb)*(8*(wY:ℤ)*(AEx:ℤ)) -
     (c.vx:ℤ)*CRM 2 c.m c.s AbZ AEx:ℚ)*(c.AYm:ℚ)<
     -((c.vx:ℚ)*(c.Agy:ℚ)*((N:ℚ)*(ALb:ℚ)*(8*(wY:ℚ)*(AEx:ℚ))*(AEx:ℚ))):=by
    have hZ':((c.Arw*(N:ℤ)*(AEx:ℤ)+B7A*ALb)*(8*(wY:ℤ)*(AEx:ℤ)) -
      (c.vx:ℤ)*CRM 2 c.m c.s AbZ AEx)*(c.AYm:ℤ)<
      -((c.vx:ℤ)*(c.Agy:ℤ)*((N:ℤ)*ALb*(8*(wY:ℤ)*(AEx:ℤ))*(AEx:ℤ))):=by
     simpa [B7A,ALb,CAj,decide_eq_true_eq] using hZ
    exact_mod_cast hZ'
   push_cast at hQ;linarith
 have hLo:=Gb6 c.AP8 c.ANo D2x hepLo
 have hHi:=Gb6 c.AIs c.AGM Bu3 hepHi
 constructor
 .intro hm0
  have D7N:c.vx=0:=by by_contra UA;simp[hm0,UA] at h3
  have D2u:L AZp<0:=by rw[D0R,GTd];exact u0C ht0 ht1 (hLo.1 hm0) (hHi.1 hm0)
  have I7w:(0:ℚ)<=L AZp:=by simpa [D7N] using EqU
  linarith
 .intro BF6
  have CAj:(c.m==0)=false:=beq_false_of_ne (Nat.ne_of_gt BF6)
  have GYo:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt BF6,show c.vx=0 by omega] at h4
  have Ezc:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast GYo
  have Gp9:=u9G 2 c.m c.s BF6 hlo hhi DQR
  have D2u:L AZp-(c.vx:ℚ)*BF0 2 c.m c.s AZp< -(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ)):=by
   have ASi:(1-t)*(L ((c.AP8:ℚ)/(c.ANo:ℚ))-(c.vx:ℚ)*BF0 2 c.m c.s ((c.AP8:ℚ)/(c.ANo:ℚ)))+
     t*(L ((c.AIs:ℚ)/(c.AGM:ℚ))-(c.vx:ℚ)*BF0 2 c.m c.s ((c.AIs:ℚ)/(c.AGM:ℚ)))<
     -(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ)):=
    u0C ht0 ht1 (hLo.2 BF6) (hHi.2 BF6)
   have I71:L AZp=(1-t)*L ((c.AP8:ℚ)/(c.ANo:ℚ))+t*L ((c.AIs:ℚ)/(c.AGM:ℚ)):=by
    rw[<-GTd,<-D0R]
   have Il2:=mul_le_mul_of_nonneg_left Gp9 Ezc.le
   linarith only[ASi,I71,Il2]
  rw[if_neg (by simp[CAj])] at Abb
  refine ⟨?_,Abb⟩
  have h1:(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ))<
    (c.vx:ℚ)*(BF0 2 c.m c.s AZp-(∑ i:Idx,A1f 2 c.m c.s (k i))/(N:ℚ)):=by
   linarith only[D2u,EqU]
  exact lt_of_mul_lt_mul_left h1 Ezc.le
