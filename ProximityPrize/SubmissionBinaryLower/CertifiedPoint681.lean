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
theorem RoW (c:DEz) (AM9:u1l c=true)
  (AZp:ℚ) (hlo:(c.AP8:ℚ)/(c.ANo:ℚ)<=AZp)
  (hhi:AZp<=(c.AIs:ℚ)/(c.AGM:ℚ))
  (Az:Finset Idx) (hAz:A<=Az.card)
  (k:Idx->ℕ)
  (hf1:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=(AZp-1)*(wY:ℚ)+1)
  (I8N:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=(AZp-1-(c.d1:ℚ))*(wY:ℚ)+1)
  (Bv9:2<=c.d1 ->
   (∑ i:Idx,(upu c.d1 c.ApO (k i):ℚ))<=
    ((c.d1:ℚ)*AZp+((max c.ApO (c.d1+1):ℕ):ℚ)*(AZp-1-(c.d1:ℚ)))*(wY:ℚ)+
     ((max c.ApO (c.d1+1):ℕ):ℚ)):
  (c.m=0->False)/\
  (0<c.m ->
   (c.Agy:ℚ)/(c.AYm:ℚ)<
    BF0 1 c.m c.s AZp-(∑ i:Idx,A1f 1 c.m c.s (k i))/(N:ℚ)/\
   Cwu 1 c.m c.s c.AIs c.AGM c.Agy c.AYm 1=true/\
   (c.IiO=true->Cwu 1 c.m c.s c.AIs c.AGM c.Agy c.AYm 2=true)):=by
 unfold u1l at AM9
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
 by_cases h4:(c.m !=0 && (c.s<1 || c.vx==0 || c.Agy==0 || c.AYm==0))=true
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
 set dp:ℕ:=max c.ApO (c.d1+1)
 set K0:ℕ:=dp+3
 set ALb:ℤ:=if c.m==0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 have GTf:0<ALb:=by
  dsimp[ALb];split_ifs with hm0
  .norm_num
  .have:0<c.m:=Nat.pos_of_ne_zero (fun h=>by simp[h] at hm0)
   positivity
 have CMG:(0:ℚ)<(ALb:ℚ):=by exact_mod_cast GTf
 have hNQ:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have EW2:(Fintype.card Idx:ℚ)=(N:ℚ):=by
  have:Fintype.card Idx=N:=by rw[BinaryIRSProfile.card_index];rfl
  exact_mod_cast this
 have Cx1:∀ k0:ℕ,(c.vx:ℚ)*((ujd 1 c.m c.s k0:ℚ)/(ALb:ℚ))=
   (c.vx:ℚ)*A1f 1 c.m c.s k0:=by
  intro k0
  by_cases hm0:c.m=0
  .have D7N:c.vx=0:=by
    by_contra UA;simp[hm0,UA] at h3
   simp[D7N]
  .have BF6:0<c.m:=Nat.pos_of_ne_zero hm0
   have BZW:(c.m==0)=false:=beq_false_of_ne hm0
   have D0S:(ALb:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by
    dsimp[ALb];simp[BZW]
   rw[D0S,Jq9 1 c.m c.s k0 BF6]
 have GWj:∀ (k0:ℕ) (α:ℚ),(α=0\/α=1) ->
   (c.vx:ℚ)*A1f 1 c.m c.s k0+(c.ua:ℚ)*α<=
   (c.Arw:ℚ)/(ALb:ℚ)+
   (c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ))+
   (c.Bge:ℚ)*((2*k0-1-c.d1:ℕ):ℚ)+
   (if 2<=c.d1 then (c.BRQ:ℚ)*(upu c.d1 c.ApO k0:ℚ) else 0):=by
  have Erw:∀ k0≤K0,
    (c.vx:ℚ)*A1f 1 c.m c.s k0+
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ))<=
    (c.Arw:ℚ)/(ALb:ℚ)+
    (c.Bge:ℚ)*((2*k0-1-c.d1:ℕ):ℚ)+
    (if 2<=c.d1 then (c.BRQ:ℚ)*(upu c.d1 c.ApO k0:ℚ) else 0):=by
   intro k0 hk0
   have hb:=decide_eq_true_eq.mp ((MsO _ _).mp hpt k0 (by omega))
   have hQ:((c.vx:ℚ)*(ujd 1 c.m c.s k0:ℚ)+
     (max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)) -
      (c.Bge:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) -
      (if 2<=c.d1 then (c.BRQ:ℚ)*(upu c.d1 c.ApO k0:ℚ) else 0))*(ALb:ℚ))<=
     (c.Arw:ℚ):=by
    have hZ:((c.vx:ℤ)*ujd 1 c.m c.s k0+
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)) -
       (c.Bge:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (if 2<=c.d1 then (c.BRQ:ℤ)*(upu c.d1 c.ApO k0:ℤ) else 0))*ALb:ℚ)<=
      (c.Arw:ℚ):=by
     exact_mod_cast (by simpa [decide_eq_true_eq] using hb:
      (c.vx:ℤ)*ujd 1 c.m c.s k0+
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)) -
       (c.Bge:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (if 2<=c.d1 then (c.BRQ:ℤ)*(upu c.d1 c.ApO k0:ℤ) else 0))*ALb<=c.Arw)
    push_cast [Int.cast_max] at hZ
    split_ifs at hZ ⊢<;>linarith
   rw[<-Cx1 k0]
   have hdiv:=div_le_div_of_nonneg_right hQ CMG.le
   rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ CMG.ne'] at hdiv
   linarith
  intro k0 α hα
  have FnM:(c.ua:ℚ)*α-(c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ))<=
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)):=by
   rcases hα with rfl | rfl
   .simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   .simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0<=K0
  .linarith [Erw k0 hk0]
  .have hgt:K0<=k0:=by omega
   have ATm:=Erw K0 le_rfl
   have GTg:max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ))<=
     max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*K0-1:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:((2*K0-1:ℕ):ℚ)<=((2*k0-1:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-1<=2*k0-1)
    have h2:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
    linarith only[h2]
   have GVC:=JrA 1 c.m c.s K0 k0 (by dsimp[K0];omega) hgt
   have B6j:=decide_eq_true_eq.mp D11
   have I8Y:(c.vx:ℚ)*(A1f 1 c.m c.s K0-A1f 1 c.m c.s (K0-1))<=
     2*(c.Bge:ℚ)+(if 2<=c.d1 then 2*((c.d1:ℚ)+(dp:ℚ))*(c.BRQ:ℚ) else 0):=by
    have h1:((c.vx:ℚ)*((ujd 1 c.m c.s K0:ℚ)-(ujd 1 c.m c.s (K0-1):ℚ)))<=
      (2*(c.Bge:ℚ)+(if 2<=c.d1 then 2*((c.d1:ℚ)+(dp:ℚ))*(c.BRQ:ℚ) else 0))*(ALb:ℚ):=by
     have hZ:((c.vx:ℤ)*(ujd 1 c.m c.s K0-ujd 1 c.m c.s (K0-1)):ℚ)<=
       ((2*(c.Bge:ℤ)+if 2<=c.d1 then 2*((c.d1:ℤ)+(dp:ℤ))*(c.BRQ:ℤ) else 0)*ALb:ℚ):=by
      exact_mod_cast (by simpa [decide_eq_true_eq] using B6j)
     push_cast at hZ
     split_ifs at hZ ⊢<;>linarith
    have h2:=div_le_div_of_nonneg_right h1 CMG.le
    rw[mul_div_cancel_right₀ _ CMG.ne'] at h2
    have h3:(c.vx:ℚ)*((ujd 1 c.m c.s K0:ℚ)-(ujd 1 c.m c.s (K0-1):ℚ))/(ALb:ℚ)=
      (c.vx:ℚ)*(A1f 1 c.m c.s K0-A1f 1 c.m c.s (K0-1)):=by
     rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,Cx1 K0,Cx1 (K0-1),<-mul_sub]
    linarith
   have K3:((2*K0-1-c.d1:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)<=((2*k0-1-c.d1:ℕ):ℚ):=by
    have:(2*K0-1-c.d1)+2*(k0-K0)<=2*k0-1-c.d1:=by dsimp[K0,dp] at*;omega
    exact_mod_cast this
   have K2:(if 2<=c.d1 then (c.BRQ:ℚ)*(upu c.d1 c.ApO K0:ℚ)+
     2*((c.d1:ℚ)+(dp:ℚ))*(c.BRQ:ℚ)*((k0-K0:ℕ):ℚ) else 0)<=
     (if 2<=c.d1 then (c.BRQ:ℚ)*(upu c.d1 c.ApO k0:ℚ) else 0):=by
    split_ifs with hd2
    .have hfn:=SjY c.d1 c.ApO k0 hd2 hgt
     have K4:(upu c.d1 c.ApO K0:ℚ)+
       2*((c.d1:ℚ)+(dp:ℚ))*((k0-K0:ℕ):ℚ)<=(upu c.d1 c.ApO k0:ℚ):=by
      exact_mod_cast hfn
     have hm:=mul_le_mul_of_nonneg_left K4 (show (0:ℚ)<=(c.BRQ:ℚ) by positivity)
     linarith only[hm]
    .exact le_rfl
   have Ie5:(0:ℚ)<=((k0-K0:ℕ):ℚ):=by positivity
   have GYn:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have Ie7:(0:ℚ)<=(c.Bge:ℚ):=by positivity
   have GWk:=mul_le_mul_of_nonneg_left GVC GYn
   have GWm:=mul_le_mul_of_nonneg_right I8Y Ie5
   have Ie0:=mul_le_mul_of_nonneg_left K3 Ie7
   split_ifs at ATm K2 GWm ⊢<;>
    linarith only[FnM,ATm,GTg,GWk,GWm,Ie0,K2]
 have EqU:(c.vx:ℚ)*((∑ i:Idx,A1f 1 c.m c.s (k i))/(N:ℚ))<=
   (c.Arw:ℚ)/(ALb:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))+
   (c.vf1:ℚ)*(((AZp-1)*(wY:ℚ)+1)/(N:ℚ))+
   (c.Bge:ℚ)*(((AZp-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ))+
   (if 2<=c.d1 then
    (c.BRQ:ℚ)*((((c.d1:ℚ)*AZp+(dp:ℚ)*(AZp-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ))/(N:ℚ))
    else 0):=by
  have GcY:∀ i:Idx,
    (c.vx:ℚ)*A1f 1 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0)<=
    (c.Arw:ℚ)/(ALb:ℚ)+
    (c.vf1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ))+
    (c.Bge:ℚ)*((2*k i-1-c.d1:ℕ):ℚ)+
    (if 2<=c.d1 then (c.BRQ:ℚ)*(upu c.d1 c.ApO (k i):ℚ) else 0):=fun i=>
   GWj (k i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have ACa:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>GcY i
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,EW2] at ACa
  have GWQ:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by
   simp[Finset.sum_ite_mem]
  have EHR:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ))=
    ∑ i∈Az,((2*k i-1:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[GWQ,EHR] at ACa
  have Gpn:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast hAz
  have Fl4:(∑ i:Idx,if 2<=c.d1 then (c.BRQ:ℚ)*(upu c.d1 c.ApO (k i):ℚ) else 0)<=
    (if 2<=c.d1 then (c.BRQ:ℚ)*(((c.d1:ℚ)*AZp+(dp:ℚ)*(AZp-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ)) else 0):=by
   split_ifs with hd2
   .rw[<-Finset.mul_sum];exact mul_le_mul_of_nonneg_left (Bv9 hd2) (by positivity)
   .simp
  have AZ0:(c.vx:ℚ)*(∑ i:Idx,A1f 1 c.m c.s (k i))<=
    (N:ℚ)*((c.Arw:ℚ)/(ALb:ℚ))-(c.ua:ℚ)*(A:ℚ)+
    (c.vf1:ℚ)*((AZp-1)*(wY:ℚ)+1)+
    (c.Bge:ℚ)*((AZp-1-(c.d1:ℚ))*(wY:ℚ)+1)+
    (if 2<=c.d1 then (c.BRQ:ℚ)*(((c.d1:ℚ)*AZp+(dp:ℚ)*(AZp-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ)) else 0):=by
   have ha:=mul_le_mul_of_nonneg_left Gpn (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have hb:=mul_le_mul_of_nonneg_left hf1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
   have hc:=mul_le_mul_of_nonneg_left I8N (show (0:ℚ)<=(c.Bge:ℚ) by positivity)
   linarith only[ACa,Fl4,ha,hb,hc]
  have hdiv:=div_le_div_of_nonneg_right AZ0 hNQ.le
  rw[mul_div_assoc] at hdiv
  refine hdiv.trans ?_
  split_ifs<;>(field_simp[hNQ.ne'];linarith)
 let L (x:ℚ):ℚ:=
  (c.Arw:ℚ)/(ALb:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))+
  (c.vf1:ℚ)*(((x-1)*(wY:ℚ)+1)/(N:ℚ))+
  (c.Bge:ℚ)*(((x-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ))+
  (if 2<=c.d1 then
   (c.BRQ:ℚ)*((((c.d1:ℚ)*x+(dp:ℚ)*(x-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ))/(N:ℚ))
   else 0)
 have GTd:∀ (x y t:ℚ),L ((1-t)*x+t*y)=(1-t)*L x+t*L y:=by
  intro x y t;dsimp only[L];split_ifs<;>ring
 set t:ℚ:=(AZp-(c.AP8:ℚ)/(c.ANo:ℚ))/
   ((c.AIs:ℚ)/(c.AGM:ℚ)-(c.AP8:ℚ)/(c.ANo:ℚ))
 have ht0:0<=t:=div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr DQR).le
 have ht1:t<=1:=(div_le_one (sub_pos.mpr DQR)).mpr (sub_le_sub_right hhi _)
 have D0R:AZp=(1-t)*((c.AP8:ℚ)/(c.ANo:ℚ))+t*((c.AIs:ℚ)/(c.AGM:ℚ)):=
  Mp6 DQR
 have Gb6:∀ (AbZ AEx:ℕ) (hcD:0<AEx),IAv c AbZ AEx=true ->
   (c.m=0→L ((AbZ:ℚ)/(AEx:ℚ))<0)/\
   (0<c.m→L ((AbZ:ℚ)/(AEx:ℚ))-(c.vx:ℚ)*BF0 1 c.m c.s ((AbZ:ℚ)/(AEx:ℚ))<
    -(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ))):=by
  intro AbZ AEx hcD hep
  have DSw:(0:ℚ)<(AEx:ℚ):=by exact_mod_cast hcD
  have BMh:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  unfold IAv at hep
  dsimp only at hep
  set B7A:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*(AEx:ℤ)+
   (c.vf1:ℤ)*(((AbZ:ℤ)-(AEx:ℤ))*(wY:ℤ)+(AEx:ℤ))+
   (c.Bge:ℤ)*(((AbZ:ℤ)-(1+(c.d1:ℤ))*(AEx:ℤ))*(wY:ℤ)+(AEx:ℤ))+
   if 2<=c.d1 then
    (c.BRQ:ℤ)*((((c.d1:ℤ)*(AbZ:ℤ)+(dp:ℤ)*((AbZ:ℤ)-(1+(c.d1:ℤ))*(AEx:ℤ)))*(wY:ℤ)+(dp:ℤ)*(AEx:ℤ)))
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
    simpa [B7A,dp,decide_eq_true_eq] using decide_eq_true_eq.mp hep
   have hm1:(ALb:ℚ)=1:=by dsimp[ALb];simp[CAj]
   rw[Ets,hm1,mul_one,mul_one]
   exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
  .intro BF6
   have CAj:(c.m==0)=false:=beq_false_of_ne (Nat.ne_of_gt BF6)
   rw[if_neg (by simp[CAj])] at hep
   have DIi:0<c.AYm:=by by_contra h;simp[Nat.ne_of_gt BF6,show c.AYm=0 by omega] at h4
   have Gcl:(0:ℚ)<(c.AYm:ℚ):=by exact_mod_cast DIi
   have hZ:=decide_eq_true_eq.mp hep
   have hv:=Jsa 1 c.m c.s BF6 AbZ AEx (by exact_mod_cast hcD)
   simp only[Int.cast_natCast] at hv
   have D0S:(ALb:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[ALb];simp[CAj]
   have GYm:(EXO c.m AEx:ℚ)=(N:ℚ)*(ALb:ℚ)*(8*(wY:ℚ)*(AEx:ℚ))*(AEx:ℚ):=by
    unfold EXO;rw[D0S];push_cast;ring
   have FnL:L ((AbZ:ℚ)/(AEx:ℚ))-(c.vx:ℚ)*BF0 1 c.m c.s ((AbZ:ℚ)/(AEx:ℚ))=
     (((c.Arw:ℚ)*(N:ℚ)*(AEx:ℚ)+(B7A:ℚ)*(ALb:ℚ))*(8*(wY:ℚ)*(AEx:ℚ)) -
      (c.vx:ℚ)*(CRM 1 c.m c.s AbZ AEx:ℚ))/
     ((N:ℚ)*(ALb:ℚ)*(8*(wY:ℚ)*(AEx:ℚ))*(AEx:ℚ)):=by
    rw[Ets,<-hv,GYm]
    field_simp[hNQ.ne',CMG.ne',DSw.ne',BMh.ne']
   rw[FnL]
   have Fr0:(0:ℚ)<(N:ℚ)*(ALb:ℚ)*(8*(wY:ℚ)*(AEx:ℚ))*(AEx:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ))= -((c.vx:ℚ)*(c.Agy:ℚ))/(c.AYm:ℚ) by ring]
   rw[div_lt_div_iff₀ Fr0 Gcl]
   have hQ:(((c.Arw:ℤ)*(N:ℤ)*(AEx:ℤ)+B7A*ALb)*(8*(wY:ℤ)*(AEx:ℤ)) -
     (c.vx:ℤ)*CRM 1 c.m c.s AbZ AEx:ℚ)*(c.AYm:ℚ)<
     -((c.vx:ℚ)*(c.Agy:ℚ)*((N:ℚ)*(ALb:ℚ)*(8*(wY:ℚ)*(AEx:ℚ))*(AEx:ℚ))):=by
    have hZ':((c.Arw*(N:ℤ)*(AEx:ℤ)+B7A*ALb)*(8*(wY:ℤ)*(AEx:ℤ)) -
      (c.vx:ℤ)*CRM 1 c.m c.s AbZ AEx)*(c.AYm:ℤ)<
      -((c.vx:ℤ)*(c.Agy:ℤ)*((N:ℤ)*ALb*(8*(wY:ℤ)*(AEx:ℤ))*(AEx:ℤ))):=by
     simpa [B7A,dp,ALb,CAj,decide_eq_true_eq] using hZ
    exact_mod_cast hZ'
   push_cast at hQ;linarith
 have hLo:=Gb6 c.AP8 c.ANo D2x hepLo
 have hHi:=Gb6 c.AIs c.AGM Bu3 hepHi
 constructor
 .intro hm0
  have D7N:c.vx=0:=by by_contra UA;simp[hm0,UA] at h3
  have D2u:L AZp<0:=by
   rw[D0R,GTd];exact u0C ht0 ht1 (hLo.1 hm0) (hHi.1 hm0)
  have I7w:(0:ℚ)<=L AZp:=by simpa [D7N,L] using EqU
  linarith
 .intro BF6
  have CAj:(c.m==0)=false:=beq_false_of_ne (Nat.ne_of_gt BF6)
  have GYo:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt BF6,show c.vx=0 by omega] at h4
  have Ezc:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast GYo
  have Gp9:=u9G 1 c.m c.s BF6 hlo hhi DQR
  have D2u:L AZp-(c.vx:ℚ)*BF0 1 c.m c.s AZp< -(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ)):=by
   have ASi:(1-t)*(L ((c.AP8:ℚ)/(c.ANo:ℚ))-(c.vx:ℚ)*BF0 1 c.m c.s ((c.AP8:ℚ)/(c.ANo:ℚ)))+
     t*(L ((c.AIs:ℚ)/(c.AGM:ℚ))-(c.vx:ℚ)*BF0 1 c.m c.s ((c.AIs:ℚ)/(c.AGM:ℚ)))<
     -(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ)):=
    u0C ht0 ht1 (hLo.2 BF6) (hHi.2 BF6)
   have I71:L AZp=(1-t)*L ((c.AP8:ℚ)/(c.ANo:ℚ))+t*L ((c.AIs:ℚ)/(c.AGM:ℚ)):=by
    rw[<-GTd,<-D0R]
   have Il2:=mul_le_mul_of_nonneg_left Gp9 Ezc.le
   linarith only[ASi,I71,Il2]
  have A5i:(c.Agy:ℚ)/(c.AYm:ℚ)<
    BF0 1 c.m c.s AZp-(∑ i:Idx,A1f 1 c.m c.s (k i))/(N:ℚ):=by
   have h1:(c.vx:ℚ)*((c.Agy:ℚ)/(c.AYm:ℚ))<
     (c.vx:ℚ)*(BF0 1 c.m c.s AZp-(∑ i:Idx,A1f 1 c.m c.s (k i))/(N:ℚ)):=by
    dsimp only[L] at D2u;linarith only[D2u,EqU]
   exact lt_of_mul_lt_mul_left h1 Ezc.le
  rw[if_neg (by simp[CAj])] at Abb
  simp only[Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at Abb
  refine ⟨A5i,Abb.1,fun h2=>?_⟩
  rcases Abb.2 with hno | RI
  .rw[h2] at hno;cases hno
  .exact RI
