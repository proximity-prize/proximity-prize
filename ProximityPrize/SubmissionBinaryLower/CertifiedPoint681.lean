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
lemma uBcw (c:T1Cert)(b:u1l c=true)(a:ℚ)(ap:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=a)(ao:a<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ))(Az:Finset Idx)(a7:A<=Az.card)(k:Idx->ℕ)(a9:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=(a-1)*(wY:ℚ)+1)(aY:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=(a-1-(c.d1:ℚ))*(wY:ℚ)+1)(a1:2<=c.d1 ->
   (∑ i:Idx,(upu c.d1 c.d0Eff (k i):ℚ)) <=
    ((c.d1:ℚ)*a+((max c.d0Eff (c.d1+1):ℕ):ℚ)*(a-1-(c.d1:ℚ)))*(wY:ℚ) +
     ((max c.d0Eff (c.d1+1):ℕ):ℚ)):
  (c.m=0->False) /\
  (0<c.m ->
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 1 c.m c.s a-(∑ i:Idx,rankDiffQ 1 c.m c.s (k i))/(N:ℚ) /\
   checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true /\
   (c.hasCap2=true->checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2=true)):=by
 unfold u1l at b;dsimp only at b
 by_cases h1:(c.cLoDen == 0 || c.cHiDen == 0)=true
 .rw[if_pos h1] at b;cases b
 rw[if_neg h1] at b
 by_cases h2:(!decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)))=true
 .rw[if_pos h2] at b;cases b
 rw[if_neg h2] at b
 by_cases h3:(c.m == 0 && c.vx != 0)=true
 .rw[if_pos h3] at b;cases b
 rw[if_neg h3] at b
 by_cases h4:(c.m != 0 && (c.s<1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true
 .rw[if_pos h4] at b;cases b
 rw[if_neg h4] at b;have ai:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by omega] at h1
 have ah:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by omega] at h1
 have aQ:(c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen:=by
  have h':decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)=true:=by
   cases hb:decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)
   .simp[hb] at h2
   .rfl
  exact decide_eq_true_eq.mp h'
 have aK:(0:ℚ)<(c.cLoDen:ℚ):=by exact_mod_cast ai
 have aJ:(0:ℚ)<(c.cHiDen:ℚ):=by exact_mod_cast ah
 have j:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
  rw[div_lt_div_iff₀ aK aJ];exact_mod_cast aQ
 simp only[Bool.and_eq_true] at b;rcases b with ⟨⟨⟨hslope,hpt⟩,⟨hepLo,hepHi⟩⟩,hcap⟩
 set dp:ℕ:=max c.d0Eff (c.d1+1)
 set K0:ℕ:=dp+3
 set mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 have av:0 < mDen:=by
  dsimp[mDen];split_ifs with hm0
  .norm_num
  .have:0<c.m:=Nat.pos_of_ne_zero (fun h=> by simp[h] at hm0)
   positivity
 have g:(0:ℚ)<(mDen:ℚ):=by exact_mod_cast av
 have n:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have ax:(Fintype.card Idx:ℚ)=(N:ℚ):=by
  have:Fintype.card Idx=N:=by rw[BinaryIRSProfile.card_index];rfl
  exact_mod_cast this
 have p: ∀ k0:ℕ,(c.vx:ℚ)*((ujd 1 c.m c.s k0:ℚ)/(mDen:ℚ)) =
   (c.vx:ℚ)*rankDiffQ 1 c.m c.s k0:=by
  intro k0
  by_cases hm0:c.m=0
  .have r:c.vx=0:=by
    by_contra hne;simp[hm0,hne] at h3
   simp[r]
  .have d:0<c.m:=Nat.pos_of_ne_zero hm0
   have a0:(c.m == 0)=false:=beq_false_of_ne hm0
   have o:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by
    dsimp[mDen];simp[a0]
   rw[o,uAkv 1 c.m c.s k0 d]
 have aF: ∀ (k0:ℕ) (α:ℚ),(α=0\/α=1) ->
   (c.vx:ℚ)*rankDiffQ 1 c.m c.s k0+(c.ua:ℚ)*α <=
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ)) +
   (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
   (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0):=by
  have ad: ∀ k0≤K0,
    (c.vx:ℚ)*rankDiffQ 1 c.m c.s k0 +
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)) <=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
    (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0):=by
   intro k0 hk0;have hb:=decide_eq_true_eq.mp ((uARf _ _).mp hpt k0 (by omega))
   have v:((c.vx:ℚ)*(ujd 1 c.m c.s k0:ℚ) +
     (max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)) -
      (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) -
      (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0))*(mDen:ℚ)) <=
     (c.unNum:ℚ):=by
    have e:((c.vx:ℤ)*ujd 1 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (if 2<=c.d1 then (c.vres:ℤ)*(upu c.d1 c.d0Eff k0:ℤ) else 0))*mDen:ℚ) <=
      (c.unNum:ℚ):=by
     exact_mod_cast (by simpa [decide_eq_true_eq] using hb:
      (c.vx:ℤ)*ujd 1 c.m c.s k0 +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k0-1:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*k0-1-c.d1:ℕ):ℤ) -
       (if 2<=c.d1 then (c.vres:ℤ)*(upu c.d1 c.d0Eff k0:ℤ) else 0))*mDen<=c.unNum)
    push_cast [Int.cast_max] at e
    split_ifs at e ⊢<;>linarith
   rw[<- p k0];have l:=div_le_div_of_nonneg_right v g.le;rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ g.ne'] at l;linarith
  intro k0 α hα
  have aI:(c.ua:ℚ)*α-(c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ)) <=
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)):=by
   rcases hα with rfl | rfl
   .simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   .simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0<=K0
  .linarith [ad k0 hk0]
  .have an:K0<=k0:=by omega
   have ag:=ad K0 le_rfl
   have aw:max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)) <=
     max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*K0-1:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _);refine le_trans ?_ (le_max_right _ _);have h1:((2*K0-1:ℕ):ℚ)<=((2*k0-1:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-1<=2*k0-1)
    have h2:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
    linarith only[h2]
   have aB:=uAkw 1 c.m c.s K0 k0 (by dsimp[K0];omega) an
   have a4:=decide_eq_true_eq.mp hslope
   have a3:(c.vx:ℚ)*(rankDiffQ 1 c.m c.s K0-rankDiffQ 1 c.m c.s (K0-1)) <=
     2*(c.vlc1:ℚ)+(if 2<=c.d1 then 2*((c.d1:ℚ)+(dp:ℚ))*(c.vres:ℚ) else 0):=by
    have h1:((c.vx:ℚ)*((ujd 1 c.m c.s K0:ℚ)-(ujd 1 c.m c.s (K0-1):ℚ))) <=
      (2*(c.vlc1:ℚ)+(if 2<=c.d1 then 2*((c.d1:ℚ)+(dp:ℚ))*(c.vres:ℚ) else 0))*(mDen:ℚ):=by
     have e:((c.vx:ℤ)*(ujd 1 c.m c.s K0-ujd 1 c.m c.s (K0-1)):ℚ) <=
       ((2*(c.vlc1:ℤ)+if 2<=c.d1 then 2*((c.d1:ℤ)+(dp:ℤ))*(c.vres:ℤ) else 0)*mDen:ℚ):=by
      exact_mod_cast (by simpa [decide_eq_true_eq] using a4)
     push_cast at e
     split_ifs at e ⊢<;>linarith
    have h2:=div_le_div_of_nonneg_right h1 g.le;rw[mul_div_cancel_right₀ _ g.ne'] at h2
    have h3:(c.vx:ℚ)*((ujd 1 c.m c.s K0:ℚ)-(ujd 1 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
      (c.vx:ℚ)*(rankDiffQ 1 c.m c.s K0-rankDiffQ 1 c.m c.s (K0-1)):=by
     rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,p K0,p (K0-1),<- mul_sub]
    linarith
   have au:((2*K0-1-c.d1:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)<=((2*k0-1-c.d1:ℕ):ℚ):=by
    have:(2*K0-1-c.d1)+2*(k0-K0)<=2*k0-1-c.d1:=by dsimp[K0,dp] at *;omega
    exact_mod_cast this
   have z:(if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff K0:ℚ) +
     2*((c.d1:ℚ)+(dp:ℚ))*(c.vres:ℚ)*((k0-K0:ℕ):ℚ) else 0) <=
     (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff k0:ℚ) else 0):=by
    split_ifs with hd2
    .have ba:=uDHV c.d1 c.d0Eff k0 hd2 an
     have aX:(upu c.d1 c.d0Eff K0:ℚ) +
       2*((c.d1:ℚ)+(dp:ℚ))*((k0-K0:ℕ):ℚ)<=(upu c.d1 c.d0Eff k0:ℚ):=by
      exact_mod_cast ba
     have hm:=mul_le_mul_of_nonneg_left aX (show (0:ℚ)<=(c.vres:ℚ) by positivity)
     linarith only[hm]
    .exact le_rfl
   have aA:(0:ℚ)<=((k0-K0:ℕ):ℚ):=by positivity
   have aN:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have aC:(0:ℚ)<=(c.vlc1:ℚ):=by positivity
   have aG:=mul_le_mul_of_nonneg_left aB aN;have ac:=mul_le_mul_of_nonneg_right a3 aA;have ay:=mul_le_mul_of_nonneg_left au aC
   split_ifs at ag z ac ⊢ <;>
    linarith only[aI,ag,aw,aG,ac,ay,z]
 have ab:(c.vx:ℚ)*((∑ i:Idx,rankDiffQ 1 c.m c.s (k i))/(N:ℚ)) <=
   (c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
   (c.vf1:ℚ)*(((a-1)*(wY:ℚ)+1)/(N:ℚ)) +
   (c.vlc1:ℚ)*(((a-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
   (if 2<=c.d1 then
    (c.vres:ℚ)*((((c.d1:ℚ)*a+(dp:ℚ)*(a-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ))/(N:ℚ))
    else 0):=by
  have aS: ∀ i:Idx,
    (c.vx:ℚ)*rankDiffQ 1 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0) <=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vf1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) +
    (c.vlc1:ℚ)*((2*k i-1-c.d1:ℕ):ℚ) +
    (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff (k i):ℚ) else 0):=fun i=>
   aF (k i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have hsum:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=> aS i
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,ax] at hsum
  have aD:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by
   simp[Finset.sum_ite_mem]
  have aE:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-1:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[aD,aE] at hsum;have aV:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast a7
  have az:(∑ i:Idx,if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff (k i):ℚ) else 0) <=
    (if 2<=c.d1 then (c.vres:ℚ)*(((c.d1:ℚ)*a+(dp:ℚ)*(a-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ)) else 0):=by
   split_ifs with hd2
   .rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (a1 hd2) (by positivity)
   .simp
  have aR:(c.vx:ℚ)*(∑ i:Idx,rankDiffQ 1 c.m c.s (k i)) <=
    (N:ℚ)*((c.unNum:ℚ)/(mDen:ℚ))-(c.ua:ℚ)*(A:ℚ) +
    (c.vf1:ℚ)*((a-1)*(wY:ℚ)+1) +
    (c.vlc1:ℚ)*((a-1-(c.d1:ℚ))*(wY:ℚ)+1) +
    (if 2<=c.d1 then (c.vres:ℚ)*(((c.d1:ℚ)*a+(dp:ℚ)*(a-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ)) else 0):=by
   have ha:=mul_le_mul_of_nonneg_left aV (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have hb:=mul_le_mul_of_nonneg_left a9 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
   have hc:=mul_le_mul_of_nonneg_left aY (show (0:ℚ)<=(c.vlc1:ℚ) by positivity)
   linarith only[hsum,az,ha,hb,hc]
  have l:=div_le_div_of_nonneg_right aR n.le;rw[mul_div_assoc] at l;refine l.trans ?_;split_ifs<;>(field_simp[n.ne'];linarith)
 let L (x:ℚ):ℚ:=
  (c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
  (c.vf1:ℚ)*(((x-1)*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vlc1:ℚ)*(((x-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
  (if 2<=c.d1 then
   (c.vres:ℚ)*((((c.d1:ℚ)*x+(dp:ℚ)*(x-1-(c.d1:ℚ)))*(wY:ℚ)+(dp:ℚ))/(N:ℚ))
   else 0)
 have w: ∀ (x y t:ℚ),L ((1-t)*x+t*y)=(1-t)*L x+t*L y:=by
  intro x y t;dsimp only[L];split_ifs<;>ring
 set t:ℚ:=(a-(c.cLoNum:ℚ)/(c.cLoDen:ℚ)) /
   ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)-(c.cLoNum:ℚ)/(c.cLoDen:ℚ))
 have aq:0<=t:=div_nonneg (sub_nonneg.mpr ap) (sub_pos.mpr j).le;have ar:t<=1:=(div_le_one (sub_pos.mpr j)).mpr (sub_le_sub_right ao _)
 have aa:a=(1-t)*((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=
  uA3J j
 have ae: ∀ (cNum cDen:ℕ) (hcD:0<cDen),uASZ c cNum cDen=true ->
   (c.m=0→L ((cNum:ℚ)/(cDen:ℚ))<0) /\
   (0<c.m→L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by
  intro cNum cDen hcD hep;have aj:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast hcD
  have a5:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  unfold uASZ at hep;dsimp only at hep
  set linZ:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*(cDen:ℤ) +
   (c.vf1:ℤ)*(((cNum:ℤ)-(cDen:ℤ))*(wY:ℤ)+(cDen:ℤ)) +
   (c.vlc1:ℤ)*(((cNum:ℤ)-(1+(c.d1:ℤ))*(cDen:ℤ))*(wY:ℤ)+(cDen:ℤ)) +
   if 2<=c.d1 then
    (c.vres:ℤ)*((((c.d1:ℤ)*(cNum:ℤ)+(dp:ℤ)*((cNum:ℤ)-(1+(c.d1:ℤ))*(cDen:ℤ)))*(wY:ℤ)+(dp:ℤ)*(cDen:ℤ)))
   else 0
  have af:L ((cNum:ℚ)/(cDen:ℚ)) =
    ((c.unNum:ℚ)*(N:ℚ)*(cDen:ℚ)+(linZ:ℚ)*(mDen:ℚ))/((N:ℚ)*(mDen:ℚ)*(cDen:ℚ)):=by
   dsimp only[L,linZ];split_ifs<;>(push_cast;field_simp[n.ne',g.ne',aj.ne'];ring)
  constructor
  .intro hm0
   have f:(c.m == 0)=true:=beq_iff_eq.mpr hm0;rw[if_pos f] at hep
   have e:c.unNum*(N:ℤ)*(cDen:ℤ)+linZ<0:=by
    simpa [linZ,dp,decide_eq_true_eq] using decide_eq_true_eq.mp hep
   have bb:(mDen:ℚ)=1:=by dsimp[mDen];simp[f]
   rw[af,bb,mul_one,mul_one];exact div_neg_of_neg_of_pos (by exact_mod_cast e) (by positivity)
  .intro d
   have f:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt d);rw[if_neg (by simp[f])] at hep
   have a6:0<c.δDen:=by by_contra h;simp[Nat.ne_of_gt d,show c.δDen=0 by omega] at h4
   have aU:(0:ℚ)<(c.δDen:ℚ):=by exact_mod_cast a6
   have e:=decide_eq_true_eq.mp hep;have hv:=uAnP 1 c.m c.s d cNum cDen (by exact_mod_cast hcD)
   simp only[Int.cast_natCast] at hv;have o:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[mDen];simp[f]
   have aM:(vquotDen c.m cDen:ℚ)=(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by
    unfold vquotDen;rw[o];push_cast;ring
   have aH:L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) =
     (((c.unNum:ℚ)*(N:ℚ)*(cDen:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
      (c.vx:ℚ)*(vquotNum 1 c.m c.s cNum cDen:ℚ)) /
     ((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ)):=by
    rw[af,<- hv,aM];field_simp[n.ne',g.ne',aj.ne',a5.ne']
   rw[aH];have aP:(0:ℚ)<(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) = -((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ aP aU]
   have v:(((c.unNum:ℤ)*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
     (c.vx:ℤ)*vquotNum 1 c.m c.s cNum cDen:ℚ)*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ))):=by
    have a8:((c.unNum*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
      (c.vx:ℤ)*vquotNum 1 c.m c.s cNum cDen)*(c.δDen:ℤ) <
      -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*mDen*(8*(wY:ℤ)*(cDen:ℤ))*(cDen:ℤ))):=by
     simpa [linZ,dp,mDen,f,decide_eq_true_eq] using e
    exact_mod_cast a8
   push_cast at v;linarith
 have am:=ae c.cLoNum c.cLoDen ai hepLo;have al:=ae c.cHiNum c.cHiDen ah hepHi;constructor
 .intro hm0
  have r:c.vx=0:=by by_contra hne;simp[hm0,hne] at h3
  have q:L a<0:=by
   rw[aa,w];exact u0C aq ar (am.1 hm0) (al.1 hm0)
  have bc:(0:ℚ)<=L a:=by simpa [r,L] using ab
  linarith
 .intro d
  have f:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt d);have aO:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt d,show c.vx=0 by omega] at h4
  have ak:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast aO
  have a2:=u9G 1 c.m c.s d ap ao j
  have q:L a-(c.vx:ℚ)*vquotLbQ 1 c.m c.s a < -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=by
   have aZ:(1-t)*(L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))) +
     t*(L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))-(c.vx:ℚ)*vquotLbQ 1 c.m c.s ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))) <
     -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=
    u0C aq ar (am.2 d) (al.2 d)
   have aW:L a=(1-t)*L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=by
    rw[<- w,<- aa]
   have aL:=mul_le_mul_of_nonneg_left a2 ak.le;linarith only[aZ,aW,aL]
  have aT:(c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 1 c.m c.s a-(∑ i:Idx,rankDiffQ 1 c.m c.s (k i))/(N:ℚ):=by
   have h1:(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) <
     (c.vx:ℚ)*(vquotLbQ 1 c.m c.s a-(∑ i:Idx,rankDiffQ 1 c.m c.s (k i))/(N:ℚ)):=by
    dsimp only[L] at q;linarith only[q,ab]
   exact lt_of_mul_lt_mul_left h1 ak.le
  rw[if_neg (by simp[f])] at hcap
  simp only[Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at hcap;refine ⟨aT,hcap.1,fun h2=> ?_⟩
  rcases hcap.2 with hno | hok
  .rw[h2] at hno;cases hno
  .exact hok
