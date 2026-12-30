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
lemma uBcz (c:T2Cert)(b:uAD5 c=true)(a:ℚ)(ap:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=a)(ao:a<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ))(Az:Finset Idx)(bg:A<=Az.card)(k:Idx->ℕ)(bl:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=(a-1)*(wY:ℚ)+1)(bm:(∑ i∈Az,((2*k i-2:ℕ):ℚ))<=(a-2)*(wY:ℚ)+2)(a3:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=(a-1-(c.d1:ℚ))*(wY:ℚ)+1)(a4:(∑ i:Idx,((2*k i-2-c.d2:ℕ):ℚ))<=(a-2-(c.d2:ℚ))*(wY:ℚ)+2)(ba:1<=c.d1/\2<=c.d2 ->
   (∑ i:Idx,(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ)) <=
    ((c.d2:ℚ)*(a-1)+(c.d1:ℚ)*(a-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
     ((c.d2:ℚ)+2*(c.d1:ℚ))):
  (c.m=0->False) /\
  (0<c.m ->
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 2 c.m c.s a-(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ) /\
   checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true):=by
 unfold uAD5 at b;dsimp only at b
 by_cases h1:(c.cLoDen == 0 || c.cHiDen == 0)=true
 .rw[if_pos h1] at b;cases b
 rw[if_neg h1] at b
 by_cases h2:(!decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)))=true
 .rw[if_pos h2] at b;cases b
 rw[if_neg h2] at b
 by_cases h3:(c.m == 0 && c.vx != 0)=true
 .rw[if_pos h3] at b;cases b
 rw[if_neg h3] at b
 by_cases h4:(c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true
 .rw[if_pos h4] at b;cases b
 rw[if_neg h4] at b;have aj:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by omega] at h1
 have ai:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by omega] at h1
 have aU:(c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen:=by
  have h':decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)=true:=by
   cases hb:decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)
   .simp[hb] at h2
   .rfl
  exact decide_eq_true_eq.mp h'
 have aM:(0:ℚ)<(c.cLoDen:ℚ):=by exact_mod_cast aj
 have aL:(0:ℚ)<(c.cHiDen:ℚ):=by exact_mod_cast ai
 have l:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
  rw[div_lt_div_iff₀ aM aL];exact_mod_cast aU
 simp only[Bool.and_eq_true] at b;rcases b with ⟨⟨⟨hslope,hpt⟩,⟨hepLo,hepHi⟩⟩,hcap⟩
 set K0:ℕ:=max c.d1 c.d2+3
 set mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 have au:0 < mDen:=by
  dsimp[mDen];split_ifs with hm0
  .norm_num
  .have:0<c.m:=Nat.pos_of_ne_zero (fun h=> by simp[h] at hm0);positivity
 have g:(0:ℚ)<(mDen:ℚ):=by exact_mod_cast au
 have n:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have aw:(Fintype.card Idx:ℚ)=(N:ℚ):=by
  have:Fintype.card Idx=N:=by rw[BinaryIRSProfile.card_index];rfl
  exact_mod_cast this
 have p: ∀ k0:ℕ,(c.vx:ℚ)*((ujd 2 c.m c.s k0:ℚ)/(mDen:ℚ)) =
   (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0:=by
  intro k0
  by_cases hm0:c.m=0
  .have q:c.vx=0:=by by_contra hne;simp[hm0,hne] at h3
   simp[q]
  .have d:0<c.m:=Nat.pos_of_ne_zero hm0
   have a8:(c.m == 0)=false:=beq_false_of_ne hm0;have o:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[mDen];simp[a8]
   rw[o,uAkv 2 c.m c.s k0 d]
 have aG: ∀ (k0:ℕ) (α:ℚ),(α=0\/α=1) ->
   (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0+(c.ua:ℚ)*α <=
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ)) +
   (c.vf2:ℚ)*(α*((2*k0-2:ℕ):ℚ)) +
   (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
   (c.vlc2:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) +
   (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
  have ac: ∀ k0≤K0,
    (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0 +
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)) <=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) +
    (c.vlc2:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) +
    (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
   intro k0 hk0;have hb:=decide_eq_true_eq.mp ((uARf _ _).mp hpt k0 (by omega))
   have v:((c.vx:ℚ)*(ujd 2 c.m c.s k0:ℚ) +
     (max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)) -
      (c.vlc1:ℚ)*((2*k0-1-c.d1:ℕ):ℚ) -
      (c.vlc2:ℚ)*((2*k0-2-c.d2:ℕ):ℚ) -
      (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0))*(mDen:ℚ)) <=
     (c.unNum:ℚ):=by
    have e:((c.vx:ℤ)*ujd 2 c.m c.s k0 +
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
    push_cast [Int.cast_max] at e
    split_ifs at e ⊢<;>linarith
   rw[<- p k0];have a2:=div_le_div_of_nonneg_right v g.le;rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ g.ne'] at a2;linarith
  intro k0 α hα
  have aJ:(c.ua:ℚ)*α-(c.vf1:ℚ)*(α*((2*k0-1:ℕ):ℚ))-(c.vf2:ℚ)*(α*((2*k0-2:ℕ):ℚ)) <=
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)):=by
   rcases hα with rfl | rfl
   .simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   .simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0<=K0
  .linarith [ac k0 hk0]
  .have j:K0<=k0:=by omega
   have ah:=ac K0 le_rfl
   have av:max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*k0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*k0-2:ℕ):ℚ)) <=
     max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*K0-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*K0-2:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _);refine le_trans ?_ (le_max_right _ _);have h1:((2*K0-1:ℕ):ℚ)<=((2*k0-1:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-1<=2*k0-1)
    have h2:((2*K0-2:ℕ):ℚ)<=((2*k0-2:ℕ):ℚ):=by exact_mod_cast (by omega:2*K0-2<=2*k0-2)
    have r:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
    have bp:=mul_le_mul_of_nonneg_left h2 (show (0:ℚ)<=(c.vf2:ℚ) by positivity)
    linarith only[r,bp]
   have aA:=uAkw 2 c.m c.s K0 k0 (by dsimp[K0];omega) j
   have bd:=decide_eq_true_eq.mp hslope
   have bc:(c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)) <=
     2*(c.vlc1:ℚ)+2*(c.vlc2:ℚ) +
     (if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ) else 0):=by
    have h1:((c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))) <=
      (2*(c.vlc1:ℚ)+2*(c.vlc2:ℚ) +
       (if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ) else 0))*(mDen:ℚ):=by
     have e:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ) <=
       ((2*(c.vlc1:ℤ)+2*(c.vlc2:ℤ) +
        if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℤ)+(c.d2:ℤ))*(c.vres:ℤ) else 0)*mDen:ℚ):=by
      exact_mod_cast (by simpa [decide_eq_true_eq] using bd)
     push_cast at e
     split_ifs at e ⊢<;>linarith
    have h2:=div_le_div_of_nonneg_right h1 g.le;rw[mul_div_cancel_right₀ _ g.ne'] at h2
    have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
      (c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)):=by
     rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,p K0,p (K0-1),<- mul_sub]
    linarith
   have aN:((2*K0-1-c.d1:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)<=((2*k0-1-c.d1:ℕ):ℚ):=by
    exact_mod_cast (by dsimp[K0] at *;omega:(2*K0-1-c.d1)+2*(k0-K0)<=2*k0-1-c.d1)
   have aO:((2*K0-2-c.d2:ℕ):ℚ)+2*((k0-K0:ℕ):ℚ)<=((2*k0-2-c.d2:ℕ):ℚ):=by
    exact_mod_cast (by dsimp[K0] at *;omega:(2*K0-2-c.d2)+2*(k0-K0)<=2*k0-2-c.d2)
   have ad:(if 1<=c.d1/\2<=c.d2 then
     (c.vres:ℚ)*(ug0 c.d1 (2*K0-1) c.d2 (2*K0-2):ℚ) +
     2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ)*((k0-K0:ℕ):ℚ) else 0) <=
     (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ) else 0):=by
    split_ifs with hr
    .have hre:ug0 c.d1 (2*K0-1) c.d2 (2*K0-2)+2*(c.d1+c.d2)*(k0-K0) <=
       ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):=by
      unfold ug0;have aW:c.d1≠0:=by omega
      have aX:c.d2≠0:=by omega
      simp only[aW,aX,↓reduceIte];have bq:c.d1-(2*K0-1)=0:=by dsimp[K0];omega
      have br:c.d2-(2*K0-2)=0:=by dsimp[K0];omega
      have bs:c.d1-(2*k0-1)=0:=by dsimp[K0] at j;omega
      have bt:c.d2-(2*k0-2)=0:=by dsimp[K0] at j;omega
      rw[bq,br,bs,bt,Nat.zero_mul,Nat.add_zero,Nat.add_zero];have bh:c.d1<=2*K0-2:=by dsimp[K0];omega
      have bi:c.d2<=2*K0-2:=by dsimp[K0];omega
      have bn:c.d1<=2*k0-2:=by omega
      have bo:c.d2<=2*k0-2:=by omega
      have a5:c.d1*c.d2<=c.d2*(2*K0-1)+c.d1*(2*K0-2):=by nlinarith only[bh,bi]
      have a6:c.d1*c.d2<=c.d2*(2*k0-1)+c.d1*(2*k0-2):=by nlinarith only[bn,bo]
      have aK:K0<=k0:=j
      zify [a5,a6,aK,show 1<=2*K0 by dsimp[K0];omega,
       show 1<=2*k0 by dsimp[K0] at j;omega,
       show 2<=2*K0 by dsimp[K0];omega,show 2<=2*k0 by dsimp[K0] at j;omega]
      ring_nf;linarith
     have a9:(ug0 c.d1 (2*K0-1) c.d2 (2*K0-2):ℚ) +
       2*((c.d1:ℚ)+(c.d2:ℚ))*((k0-K0:ℕ):ℚ) <=
       (ug0 c.d1 (2*k0-1) c.d2 (2*k0-2):ℚ):=by exact_mod_cast hre
     have hm:=mul_le_mul_of_nonneg_left a9 (show (0:ℚ)<=(c.vres:ℚ) by positivity)
     linarith only[hm]
    .exact le_rfl
   have az:(0:ℚ)<=((k0-K0:ℕ):ℚ):=by positivity
   have aR:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have aB:(0:ℚ)<=(c.vlc1:ℚ):=by positivity
   have aC:(0:ℚ)<=(c.vlc2:ℚ):=by positivity
   have aH:=mul_le_mul_of_nonneg_left aA aR;have ab:=mul_le_mul_of_nonneg_right bc az;have ax:=mul_le_mul_of_nonneg_left aN aB;have ay:=mul_le_mul_of_nonneg_left aO aC
   split_ifs at ah ad ab ⊢ <;>
    linarith only[aJ,ah,av,aH,ab,ax,ay,ad]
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
 have aa:(c.vx:ℚ)*((∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ))<=L a:=by
  have aY: ∀ i:Idx,
    (c.vx:ℚ)*rankDiffQ 2 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0) <=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vf1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) +
    (c.vf2:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-2:ℕ):ℚ)) +
    (c.vlc1:ℚ)*((2*k i-1-c.d1:ℕ):ℚ)+(c.vlc2:ℚ)*((2*k i-2-c.d2:ℕ):ℚ) +
    (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ) else 0):=
   fun i=> aG (k i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have hsum:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=> aY i
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,aw] at hsum
  have aD:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by simp[Finset.sum_ite_mem]
  have aE:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-1:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have aF:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-2:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-2:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[aD,aE,aF] at hsum;have a0:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast bg
  have bu:(∑ i:Idx,if 1<=c.d1/\2<=c.d2 then
     (c.vres:ℚ)*(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ) else 0) <=
    (if 1<=c.d1/\2<=c.d2 then
     (c.vres:ℚ)*(((c.d2:ℚ)*(a-1)+(c.d1:ℚ)*(a-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
      ((c.d2:ℚ)+2*(c.d1:ℚ))) else 0):=by
   split_ifs with hr
   .rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (ba hr) (by positivity)
   .simp
  have aV:(c.vx:ℚ)*(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))<=(N:ℚ)*L a:=by
   have bj:(N:ℚ)*L a =
     (N:ℚ)*((c.unNum:ℚ)/(mDen:ℚ))-(c.ua:ℚ)*(A:ℚ) +
     (c.vf1:ℚ)*((a-1)*(wY:ℚ)+1) +
     (c.vf2:ℚ)*((a-2)*(wY:ℚ)+2) +
     (c.vlc1:ℚ)*((a-1-(c.d1:ℚ))*(wY:ℚ)+1) +
     (c.vlc2:ℚ)*((a-2-(c.d2:ℚ))*(wY:ℚ)+2) +
     (if 1<=c.d1/\2<=c.d2 then
      (c.vres:ℚ)*(((c.d2:ℚ)*(a-1)+(c.d1:ℚ)*(a-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
       ((c.d2:ℚ)+2*(c.d1:ℚ))) else 0):=by
    dsimp only[L];split_ifs<;>(field_simp[n.ne'];try ring)
   rw[bj];have h1:=mul_le_mul_of_nonneg_left a0 (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left bl (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left bm (show (0:ℚ)<=(c.vf2:ℚ) by positivity)
   have h4:=mul_le_mul_of_nonneg_left a3 (show (0:ℚ)<=(c.vlc1:ℚ) by positivity)
   have h5:=mul_le_mul_of_nonneg_left a4 (show (0:ℚ)<=(c.vlc2:ℚ) by positivity)
   linarith
  rw[<- mul_div_assoc,div_le_iff₀' n];exact aV
 have w: ∀ (x y t:ℚ),L ((1-t)*x+t*y)=(1-t)*L x+t*L y:=by
  intro x y t;dsimp only[L];split_ifs<;>ring
 set t:ℚ:=(a-(c.cLoNum:ℚ)/(c.cLoDen:ℚ)) /
   ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)-(c.cLoNum:ℚ)/(c.cLoDen:ℚ))
 have aq:0<=t:=div_nonneg (sub_nonneg.mpr ap) (sub_pos.mpr l).le;have ar:t<=1:=(div_le_one (sub_pos.mpr l)).mpr (sub_le_sub_right ao _)
 have z:a=(1-t)*((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=
  uA3J l
 have ae: ∀ (cNum cDen:ℕ) (hcD:0<cDen),uASa c cNum cDen=true ->
   (c.m=0→L ((cNum:ℚ)/(cDen:ℚ))<0) /\
   (0<c.m→L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by
  intro cNum cDen hcD hep;have ak:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast hcD
  have be:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  unfold uASa at hep;dsimp only at hep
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
  have af:L ((cNum:ℚ)/(cDen:ℚ)) =
    ((c.unNum:ℚ)*(N:ℚ)*(cDen:ℚ)+(linZ:ℚ)*(mDen:ℚ))/((N:ℚ)*(mDen:ℚ)*(cDen:ℚ)):=by
   dsimp only[L,linZ];split_ifs<;>(push_cast;field_simp[n.ne',g.ne',ak.ne'];ring)
  constructor
  .intro hm0
   have f:(c.m == 0)=true:=beq_iff_eq.mpr hm0;rw[if_pos f] at hep
   have e:c.unNum*(N:ℤ)*(cDen:ℤ)+linZ<0:=by
    simpa [linZ,decide_eq_true_eq] using decide_eq_true_eq.mp hep
   have r:(mDen:ℚ)=1:=by dsimp[mDen];simp[f]
   rw[af,r,mul_one,mul_one];exact div_neg_of_neg_of_pos (by exact_mod_cast e) (by positivity)
  .intro d
   have f:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt d);rw[if_neg (by simp[f])] at hep
   have bf:0<c.δDen:=by by_contra h;simp[Nat.ne_of_gt d,show c.δDen=0 by omega] at h4
   have aZ:(0:ℚ)<(c.δDen:ℚ):=by exact_mod_cast bf
   have e:=decide_eq_true_eq.mp hep;have hv:=uAnP 2 c.m c.s d cNum cDen (by exact_mod_cast hcD)
   simp only[Int.cast_natCast] at hv;have o:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[mDen];simp[f]
   have aQ:(vquotDen c.m cDen:ℚ)=(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by
    unfold vquotDen;rw[o];push_cast;ring
   have aI:L ((cNum:ℚ)/(cDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) =
     (((c.unNum:ℚ)*(N:ℚ)*(cDen:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
      (c.vx:ℚ)*(vquotNum 2 c.m c.s cNum cDen:ℚ)) /
     ((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ)):=by
    rw[af,<- hv,aQ];field_simp[n.ne',g.ne',ak.ne',be.ne']
   rw[aI];have aT:(0:ℚ)<(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) = -((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ aT aZ]
   have v:(((c.unNum:ℤ)*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
     (c.vx:ℤ)*vquotNum 2 c.m c.s cNum cDen:ℚ)*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ))):=by
    have bk:((c.unNum*(N:ℤ)*(cDen:ℤ)+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
      (c.vx:ℤ)*vquotNum 2 c.m c.s cNum cDen)*(c.δDen:ℤ) <
      -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*mDen*(8*(wY:ℤ)*(cDen:ℤ))*(cDen:ℤ))):=by
     simpa [linZ,mDen,f,decide_eq_true_eq] using e
    exact_mod_cast bk
   push_cast at v;linarith
 have an:=ae c.cLoNum c.cLoDen aj hepLo;have am:=ae c.cHiNum c.cHiDen ai hepHi;constructor
 .intro hm0
  have q:c.vx=0:=by by_contra hne;simp[hm0,hne] at h3
  have ag:L a<0:=by rw[z,w];exact u0C aq ar (an.1 hm0) (am.1 hm0)
  have bv:(0:ℚ)<=L a:=by simpa [q] using aa
  linarith
 .intro d
  have f:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt d);have aS:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt d,show c.vx=0 by omega] at h4
  have al:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast aS
  have bb:=u9G 2 c.m c.s d ap ao l
  have ag:L a-(c.vx:ℚ)*vquotLbQ 2 c.m c.s a < -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=by
   have a7:(1-t)*(L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))) +
     t*(L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))-(c.vx:ℚ)*vquotLbQ 2 c.m c.s ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))) <
     -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=
    u0C aq ar (an.2 d) (am.2 d)
   have a1:L a=(1-t)*L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=by
    rw[<- w,<- z]
   have aP:=mul_le_mul_of_nonneg_left bb al.le;linarith only[a7,a1,aP]
  rw[if_neg (by simp[f])] at hcap
  refine ⟨?_,hcap⟩
  have h1:(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) <
    (c.vx:ℚ)*(vquotLbQ 2 c.m c.s a-(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ)):=by
   linarith only[ag,aa]
  exact lt_of_mul_lt_mul_left h1 al.le
