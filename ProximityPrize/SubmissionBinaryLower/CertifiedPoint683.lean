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
private lemma t3_sub_add_le1 (a rB c b d:ℕ)(e : 2*a-rB <= 2*c-b)(f : d+1 <= 2*a-rB) :
    (2*a-1-rB-d) + ((2*c-b)-(2*a-rB)) <= 2*c-1-b-d:=by omega
private lemma t3_sub_add_le2 (a rB c b d:ℕ)(e : 2*a-rB <= 2*c-b)(f : d+2 <= 2*a-rB) :
    (2*a-2-rB-d) + ((2*c-b)-(2*a-rB)) <= 2*c-2-b-d:=by omega
private lemma t3_sub_add_le0 (a rB c b:ℕ)(d : 2*a-rB <= 2*c-b)(e : 2 <= 2*a-rB) :
    (2*a-2-rB) + ((2*c-b)-(2*a-rB)) <= 2*c-2-b:=by omega
private lemma t3_sub_add_eq1 (a rB c b:ℕ)(d : 2*a-rB <= 2*c-b)(e : 1 <= 2*a-rB) :
    (2*a-1-rB) + ((2*c-b)-(2*a-rB)) = 2*c-1-b:=by omega
private lemma t3_sub_add_eq2 (a rB c b:ℕ)(d : 2*a-rB <= 2*c-b)(e : 2 <= 2*a-rB) :
    (2*a-2-rB) + ((2*c-b)-(2*a-rB)) = 2*c-2-b:=by omega
private lemma t3_sub_le_sub1 (a b d:ℕ)(h : a <= b) : a-1-d <= b-1-d:=by omega
private lemma t3_sub_le_sub2 (a b d:ℕ)(h : a <= b) : a-2-d <= b-2-d:=by omega
private lemma t3_sub_eq1 (b rB c a:ℕ)(d : 2*b-rB <= 2*c-a)(e : (2*c-a)-(2*b-rB) = 0) :
    2*c-1-a = 2*b-1-rB:=by omega
private lemma t3_sub_eq2 (b rB c a:ℕ)(d : 2*b-rB <= 2*c-a)(e : (2*c-a)-(2*b-rB) = 0) :
    2*c-2-a = 2*b-2-rB:=by omega
private lemma t3_ite_mul (P:Prop) [Decidable P](a b:ℚ) :
    (if P then a else 0) * b = if P then a * b else 0:=by split <;> simp
private lemma t3_sub_eq_aux (un N uZ e a c b g f d:ℚ)(j:N ≠ 0)(l : a ≠ 0)(k : b ≠ 0)(i : d ≠ 0)(m : c ≠ 0)(h : uZ = b * d) :
    (un * N * uZ + e * a) / (N * a * uZ) - g * (f / (N * a * (c * b) * b)) =
    ((un * N * uZ + e * a) * (c * b) - g * f * d) / (N * a * (c * b) * uZ):=by
  subst h;field_simp
lemma uBc1 (c:T3Cert)(j:uAD6 c=true)(e f:ℚ)(bB:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=e)(bA:e<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ))(an:(c.dg:ℚ)<=f)(b3:f<=max (c.dg:ℚ) (e-((max (2+(c.d2-c.dg)) (1+(c.d1-c.dg)):ℕ):ℚ)+2/(wY:ℚ)))(Az:Finset Idx)(cR:A<=Az.card)(k g:Idx->ℕ)(cb: ∀ i,g i<=2*k i)(hg:(∑ i∈Az,(g i:ℚ))<=f*(wY:ℚ))(cW:(∑ i∈Az,((2*k i-1-g i:ℕ):ℚ))<=(e-1-f)*(wY:ℚ)+1)(cX:(∑ i∈Az,((2*k i-2-g i:ℕ):ℚ))<=(e-2-f)*(wY:ℚ)+2)(cC:(∑ i:Idx,((ul8.charge c.d2 c.dg c.d1 (g i):ℕ):ℚ))<=(f-(c.dg:ℚ))*(wY:ℚ))(cl:(∑ i:Idx,((2*k i-1-g i-(c.d1-c.dg):ℕ):ℚ)) <=
   (e-1-f-((c.d1-c.dg:ℕ):ℚ))*(wY:ℚ)+1)(cm:(∑ i:Idx,((2*k i-2-g i-(c.d2-c.dg):ℕ):ℚ)) <=
   (e-2-f-((c.d2-c.dg:ℕ):ℚ))*(wY:ℚ)+2)(c1:1<=c.d1-c.dg/\2<=c.d2-c.dg ->
   (∑ i:Idx,(ug0 (c.d1-c.dg) (2*k i-1-g i) (c.d2-c.dg) (2*k i-2-g i):ℚ)) <=
    (((c.d2-c.dg:ℕ):ℚ)*(e-1-f)+((c.d1-c.dg:ℕ):ℚ)*(e-2-f) -
     ((c.d1-c.dg:ℕ):ℚ)*((c.d2-c.dg:ℕ):ℚ))*(wY:ℚ) +
     (((c.d2-c.dg:ℕ):ℚ)+2*((c.d1-c.dg:ℕ):ℚ)))(cK:c.hasDStar=true ->
   let d:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
   (∑ i:Idx,(uja c.mode c.dg d (k i) (g i):ℚ)) <=
    ((c.dg:ℚ)*(e-(d:ℚ))+(d:ℚ)*f)*(wY:ℚ))
  (hh11:c.mode=2 ->
   (∑ i:Idx,((2*k i-2-g i:ℕ):ℚ))<=(e-4-f)*(wY:ℚ)+1):
  (c.m=0->False) /\
  (0<c.m ->
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    vquotLbQ 2 c.m c.s e-(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ) /\
   checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true):=by
 unfold uAD6 at j
 dsimp only at j
 by_cases h1:(c.cLoDen == 0 || c.cHiDen == 0 || c.dg == 0 || c.dg>c.d1 || c.dg>c.d2)=true
 .rw[if_pos h1] at j;cases j
 rw[if_neg h1] at j
 by_cases h2:(!decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)))=true
 .rw[if_pos h2] at j;cases j
 rw[if_neg h2] at j
 by_cases h3:(c.dg % 2 != 0)=true
 .rw[if_pos h3] at j;cases j
 rw[if_neg h3] at j
 by_cases aL:(c.hasDStar && (if c.mode == 3 then c.dStar<=1 else c.dStar == 0))=true
 .rw[if_pos aL] at j;cases j
 rw[if_neg aL] at j
 by_cases h4:(c.mode == 3 && (!c.hasDStar || c.dStar == 0 || (c.dStar-1) % 2 != 0))=true
 .rw[if_pos h4] at j;cases j
 rw[if_neg h4] at j
 by_cases h5:(c.m == 0 && c.vx != 0)=true
 .rw[if_pos h5] at j;cases j
 rw[if_neg h5] at j
 by_cases h6:(c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true
 .rw[if_pos h6] at j;cases j
 rw[if_neg h6] at j
 by_cases h7:decide (c.unNum<0)=true
 .rw[if_pos h7] at j;cases j
 rw[if_neg h7] at j
 have cc:0<=c.unNum:=by
  by_contra hlt;push Not at hlt;exact h7 (decide_eq_true hlt)
 have bJ:(c.unNum.toNat:ℤ)=c.unNum:=Int.toNat_of_nonneg cc
 have az:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by clear*-h;omega] at h1
 have ay:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by clear*-h;omega] at h1
 have aQ:0<c.dg:=by by_contra h;simp[show c.dg=0 by clear*-h;omega] at h1
 have bt:c.dg<=c.d1:=by by_contra h;simp[show c.dg>c.d1 by clear*-h;omega] at h1
 have bu:c.dg<=c.d2:=by by_contra h;simp[show c.dg>c.d2 by clear*-h;omega] at h1
 have aO:2*(c.dg/2)=c.dg:=by
  have:c.dg % 2=0:=by by_contra hne;simp[hne] at h3
  clear*-this;omega
 have aR:c.hasDStar=true->0<(if c.mode == 3 then c.dStar-1 else c.dStar):=by
  intro hds
  by_cases ai:c.mode=3
  .have cA: ¬ (c.dStar<=1):=by intro aM;simp[hds,ai,aM] at aL
   simp only[ai,beq_self_eq_true,↓reduceIte];clear*-cA;omega
  .have bv:(c.mode == 3)=false:=beq_false_of_ne ai
   have cF:c.dStar≠0:=by intro h0;simp[hds,bv,h0] at aL
   simp only[bv,Bool.false_eq_true,↓reduceIte];clear*-cF;omega
 have ci:(c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen:=by
  have h':decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)=true:=by
   cases hb:decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)
   .simp[hb] at h2
   .rfl
  exact decide_eq_true_eq.mp h'
 have b2:(0:ℚ)<(c.cLoDen:ℚ):=by exact_mod_cast az
 have b1:(0:ℚ)<(c.cHiDen:ℚ):=by exact_mod_cast ay
 have aJ:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
  rw[div_lt_div_iff₀ b2 b1];exact_mod_cast ci
 set dh2:ℕ:=c.d2-c.dg
 set dh1:ℕ:=c.d1-c.dg
 set d:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
 set K0:ℕ:=max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2)+3
 set mDenNat:ℕ:=if c.m == 0 then 1 else c.m*c.m
 set mDen:ℤ:=(mDenNat:ℤ)
 have au:mDen=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ):=by
  dsimp[mDen,mDenNat];split_ifs<;>simp
 have bH:0 < mDen:=by
  rw[au];split_ifs with hm0
  .norm_num
  .have:0<c.m:=Nat.pos_of_ne_zero (fun h=> by simp[h] at hm0);positivity
 have aa:(0:ℚ)<(mDen:ℚ):=by exact_mod_cast bH
 have aC:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have aB:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have bK:(Fintype.card Idx:ℚ)=(N:ℚ):=
  congrArg (fun n:ℕ=>(n:ℚ)) (show Fintype.card Idx=N from BinaryIRSProfile.card_index)
 have bf:c.mode=3->2*(d/2)=d:=by
  intro ai
  have cE:(c.dStar-1) % 2=0:=by by_contra hne;simp[ai,hne] at h4
  have cV:d=c.dStar-1:=by dsimp[d];simp[ai]
  clear*-cE cV;omega
 simp only[Bool.and_eq_true] at j
 rcases j with ⟨⟨⟨⟨hslopeA,hslopeB⟩,hpt⟩,⟨hepLoPair,hepHiPair⟩⟩,hcap⟩
 have ax: ∀ k0:ℕ,(c.vx:ℚ)*((ujd 2 c.m c.s k0:ℚ)/(mDen:ℚ)) =
   (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0:=by as_aux_lemma =>
  intro k0
  by_cases hm0:c.m=0
  .have a6:c.vx=0:=by by_contra hne;simp[hm0,hne] at h5
   simp[a6]
  .have v:0<c.m:=Nat.pos_of_ne_zero hm0
   have cD:(c.m == 0)=false:=beq_false_of_ne hm0
   have hmDen_eq:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by rw[au];simp[cD]
   rw[hmDen_eq,uAkv 2 c.m c.s k0 v]
 have bl: ∀ k0≤K0,∀ rr0≤2*k0,
   (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0 +
   max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
    (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)) <=
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℚ) +
   (c.vlch1:ℚ)*((2*k0-1-rr0-dh1:ℕ):ℚ) +
   (c.vlch2:ℚ)*((2*k0-2-rr0-dh2:ℕ):ℚ) +
   (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0) +
   (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg d k0 rr0:ℚ) else 0) +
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
   (if c.hasDStar=true then c.vrf0*uja c.mode c.dg d k0 rr0 else 0) +
   (if c.mode=2 then c.vh11*(2*k0-2-rr0) else 0)
  have c7:baseSub+(if c.hasDStar=true then c.vrf0*uja c.mode c.dg d k0 rr0 else 0)=subTot:=by
   dsimp only[baseSub,subTot]
   have aU:(if decide (1<=dh1/\2<=dh2) && (c.vrh != 0) then
      c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0) =
     (if 1<=dh1/\2<=dh2 then c.vrh*ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0) else 0):=by
    by_cases hp:1<=dh1/\2<=dh2
    .by_cases hv:c.vrh=0<;>simp[hp,hv]
    .simp[hp]
   have bS:(if (c.mode == 2) && (c.vh11 != 0) then c.vh11*(2*k0-2-rr0) else 0) =
     (if c.mode=2 then c.vh11*(2*k0-2-rr0) else 0):=by
    by_cases hp:c.mode=2
    .by_cases hv:c.vh11=0<;>simp[hp,hv]
    .simp[hp]
   rw[aU,bS];ac_rfl
  have cx:c.vx*rkN+h1*mDenNat<=c.unNum.toNat+subTot*mDenNat:=
   ptOkFast_sound c aQ aR aO hpt k0 hk0 rr0 hrr0
  have z:((c.vx:ℤ)*ujd 2 c.m c.s k0 +
    (max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(rr0:ℤ) -
      (c.vh1:ℤ)*((2*k0-1-rr0:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-rr0:ℕ):ℤ)) -
     (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℤ) -
     (c.vlch1:ℤ)*((2*k0-1-rr0-dh1:ℕ):ℤ) -
     (c.vlch2:ℤ)*((2*k0-2-rr0-dh2:ℕ):ℤ) -
     (if 1<=dh1/\2<=dh2 then (c.vrh:ℤ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℤ) else 0) -
     (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg d k0 rr0:ℤ) else 0) -
     (if c.mode=2 then (c.vh11:ℤ)*((2*k0-2-rr0:ℕ):ℤ) else 0))*mDen:ℚ) <=
    (c.unNum:ℚ):=by
   have bq:(c.vx:ℤ)*(rkN:ℤ)+(h1:ℤ)*mDen<=c.unNum+(subTot:ℤ)*mDen:=by
    have h':((c.vx*rkN+h1*mDenNat:ℕ):ℤ)<=((c.unNum.toNat+subTot*mDenNat:ℕ):ℤ):=by
     exact_mod_cast cx
    push_cast at h'
    rwa [bJ] at h'
   have cL:(rkN:ℤ)=ujd 2 c.m c.s k0:=uDHy 2 c.m c.s k0
   have cB:(h1:ℤ)=max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(rr0:ℤ) -
     (c.vh1:ℤ)*((2*k0-1-rr0:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-rr0:ℕ):ℤ)):=by
    dsimp only[h1];rw[uCZR];congr 1;push_cast;ring
   have cs:(subTot:ℤ) =
     (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℤ) +
     (c.vlch1:ℤ)*((2*k0-1-rr0-dh1:ℕ):ℤ) +
     (c.vlch2:ℤ)*((2*k0-2-rr0-dh2:ℕ):ℤ) +
     (if 1<=dh1/\2<=dh2 then (c.vrh:ℤ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℤ) else 0) +
     (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg d k0 rr0:ℤ) else 0) +
     (if c.mode=2 then (c.vh11:ℤ)*((2*k0-2-rr0:ℕ):ℤ) else 0):=by
    simp only[subTot,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero]
   have cU:(c.vx:ℤ)*ujd 2 c.m c.s k0 +
     (max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(rr0:ℤ) -
       (c.vh1:ℤ)*((2*k0-1-rr0:ℕ):ℤ)-(c.vh2:ℤ)*((2*k0-2-rr0:ℕ):ℤ)) -
      (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℤ) -
      (c.vlch1:ℤ)*((2*k0-1-rr0-dh1:ℕ):ℤ) -
      (c.vlch2:ℤ)*((2*k0-2-rr0-dh2:ℕ):ℤ) -
      (if 1<=dh1/\2<=dh2 then (c.vrh:ℤ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℤ) else 0) -
      (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg d k0 rr0:ℤ) else 0) -
      (if c.mode=2 then (c.vh11:ℤ)*((2*k0-2-rr0:ℕ):ℤ) else 0))*mDen<=c.unNum:=by
    rw[cL,cB,cs] at bq
    linarith only[bq]
   exact_mod_cast cU
  push_cast [Int.cast_max,Int.cast_ite] at z
  have hQ:(c.vx:ℚ)*(ujd 2 c.m c.s k0:ℚ) +
    (max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
      (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)) -
     (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℚ) -
     (c.vlch1:ℚ)*((2*k0-1-rr0-dh1:ℕ):ℚ) -
     (c.vlch2:ℚ)*((2*k0-2-rr0-dh2:ℕ):ℚ) -
     (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0) -
     (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg d k0 rr0:ℚ) else 0) -
     (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0))*(mDen:ℚ) <=
    (c.unNum:ℚ):=by
   exact z
  rw[<- ax k0]
  have o:=div_le_div_of_nonneg_right hQ aa.le
  rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ aa.ne'] at o
  linarith only[o]
 have cN:(c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)) <=
   2*(c.vlch1:ℚ)+2*(c.vlch2:ℚ) +
   (if 1<=dh1/\2<=dh2 then 2*((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ) else 0) +
   (if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ) else 0) +
   (if c.mode=2 then 2*(c.vh11:ℚ) else 0):=by as_aux_lemma =>
  have z:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ) <=
    ((2*(c.vlch1:ℤ)+2*(c.vlch2:ℤ) +
     (if 1<=dh1/\2<=dh2 then 2*((dh1:ℤ)+(dh2:ℤ))*(c.vrh:ℤ) else 0) +
     (if c.hasDStar=true then 2*(c.dg:ℤ)*(c.vrf0:ℤ) else 0) +
     (if c.mode=2 then 2*(c.vh11:ℤ) else 0))*mDen:ℚ):=by
   exact_mod_cast (by simpa [dh1,dh2,decide_eq_true_eq,beq_iff_eq] using decide_eq_true_eq.mp hslopeA)
  push_cast [Int.cast_ite] at z
  have o:=div_le_div_of_nonneg_right (show (c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ)) <=
    (2*(c.vlch1:ℚ)+2*(c.vlch2:ℚ) +
     (if 1<=dh1/\2<=dh2 then 2*((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ) else 0) +
     (if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ) else 0) +
     (if c.mode=2 then 2*(c.vh11:ℚ) else 0))*(mDen:ℚ) by exact z) aa.le
  rw[mul_div_cancel_right₀ _ aa.ne'] at o
  have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
    (c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)):=by
   rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,ax K0,ax (K0-1),<- mul_sub]
  rwa [h3] at o
 have cO:(c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)) <=
   2*(c.vlcg:ℚ) +
   (if c.hasDStar=true then 2*((c.dg:ℚ)+(d:ℚ))*(c.vrf0:ℚ) else 0):=by as_aux_lemma =>
  have z:((c.vx:ℤ)*(ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)):ℚ) <=
    ((2*(c.vlcg:ℤ) +
     (if c.hasDStar=true then 2*((c.dg:ℤ)+(d:ℤ))*(c.vrf0:ℤ) else 0))*mDen:ℚ):=by
   exact_mod_cast (by simpa [d,decide_eq_true_eq] using decide_eq_true_eq.mp hslopeB)
  push_cast [Int.cast_ite] at z
  have o:=div_le_div_of_nonneg_right (show (c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ)) <=
    (2*(c.vlcg:ℚ)+(if c.hasDStar=true then 2*((c.dg:ℚ)+(d:ℚ))*(c.vrf0:ℚ) else 0))*(mDen:ℚ) by
   exact z) aa.le
  rw[mul_div_cancel_right₀ _ aa.ne'] at o
  have h3:(c.vx:ℚ)*((ujd 2 c.m c.s K0:ℚ)-(ujd 2 c.m c.s (K0-1):ℚ))/(mDen:ℚ) =
    (c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1)):=by
   rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,ax K0,ax (K0-1),<- mul_sub]
  rwa [h3] at o
 have bX: ∀ (k0 rr0:ℕ) (hrr0:rr0<=2*k0) (α:ℚ),(α=0\/α=1) ->
   (c.vx:ℚ)*rankDiffQ 2 c.m c.s k0+(c.ua:ℚ)*α <=
   (c.unNum:ℚ)/(mDen:ℚ) +
   (c.vg:ℚ)*(α*(rr0:ℚ))+(c.vh1:ℚ)*(α*((2*k0-1-rr0:ℕ):ℚ))+(c.vh2:ℚ)*(α*((2*k0-2-rr0:ℕ):ℚ)) +
   (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr0):ℕ):ℚ) +
   (c.vlch1:ℚ)*((2*k0-1-rr0-dh1:ℕ):ℚ) +
   (c.vlch2:ℚ)*((2*k0-2-rr0-dh2:ℕ):ℚ) +
   (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0) +
   (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg d k0 rr0:ℚ) else 0) +
   (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0):=by as_aux_lemma =>
  intro k0 rr0 hrr0 α hα
  have bj:(c.ua:ℚ)*α-(c.vg:ℚ)*(α*(rr0:ℚ)) -
    (c.vh1:ℚ)*(α*((2*k0-1-rr0:ℕ):ℚ))-(c.vh2:ℚ)*(α*((2*k0-2-rr0:ℕ):ℚ)) <=
    max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
     (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)):=by
   rcases hα with rfl | rfl
   .simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   .simp only[mul_one,one_mul,le_max_right]
  by_cases hk0:k0<=K0
  .linarith only[bj,bl k0 hk0 rr0 hrr0]
  .have hgt:K0<=k0:=by clear*-hk0;omega
   set M:ℕ:=max (dh1+1) (dh2+2)
   have aA:c.dg+M<=2*K0:=by dsimp[M,K0,dh1,dh2];clear*-bt bu;omega
   set rB:ℕ:=
    if rr0<=c.dg then rr0
    else if 2*k0-rr0<=M then 2*K0-(2*k0-rr0)
    else min rr0 (2*K0-M)
   have bm:rB<=2*K0:=by dsimp[rB];clear*-aA hgt hrr0;split_ifs<;>omega
   have aF:rB<=rr0:=by dsimp[rB];clear*-aA hgt hrr0;split_ifs<;>omega
   have r:2*K0-rB<=2*k0-rr0:=by dsimp[rB];clear*-aA hgt hrr0;split_ifs<;>omega
   set q:ℕ:=rr0-rB
   set p:ℕ:=(2*k0-rr0)-(2*K0-rB)
   have bE:p+q=2*(k0-K0):=by clear*-bm aF r hgt hrr0;omega
   have aG:0<p->M<=2*K0-rB:=by dsimp[p,rB];clear*-aA hgt hrr0;split_ifs<;>omega
   have bN:0<q→c.dg<=rB:=by dsimp[q,rB];clear*-aA hgt hrr0;split_ifs<;>omega
   have hbase:=bl K0 le_rfl rB bm
   have bI:max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rr0:ℚ) -
      (c.vh1:ℚ)*((2*k0-1-rr0:ℕ):ℚ)-(c.vh2:ℚ)*((2*k0-2-rr0:ℕ):ℚ)) <=
     max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(rB:ℚ) -
      (c.vh1:ℚ)*((2*K0-1-rB:ℕ):ℚ)-(c.vh2:ℚ)*((2*K0-2-rB:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:(rB:ℚ)<=(rr0:ℚ):=by exact_mod_cast aF
    have h2:((2*K0-1-rB:ℕ):ℚ)<=((2*k0-1-rr0:ℕ):ℚ):=by exact_mod_cast (by clear*-r;omega:2*K0-1-rB<=2*k0-1-rr0)
    have h3:((2*K0-2-rB:ℕ):ℚ)<=((2*k0-2-rr0:ℕ):ℚ):=by exact_mod_cast (by clear*-r;omega:2*K0-2-rB<=2*k0-2-rr0)
    have ak:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vg:ℚ) by positivity)
    have al:=mul_le_mul_of_nonneg_left h2 (show (0:ℚ)<=(c.vh1:ℚ) by positivity)
    have ai:=mul_le_mul_of_nonneg_left h3 (show (0:ℚ)<=(c.vh2:ℚ) by positivity)
    linarith only[ak,al,ai]
   have bO:=uAkw 2 c.m c.s K0 k0 (by dsimp[K0];clear*-bt bu;omega) hgt
   have bF:((k0-K0:ℕ):ℚ)=(p:ℚ)/2+(q:ℚ)/2:=by
    have:(p:ℚ)+(q:ℚ)=2*((k0-K0:ℕ):ℚ):=by exact_mod_cast bE
    linarith only[this]
   have b8:(ul8.charge c.d2 c.dg c.d1 rB:ℚ)+(q:ℚ) <=
     (ul8.charge c.d2 c.dg c.d1 rr0:ℚ):=by
    exact_mod_cast ul8.uArc c.d2 c.dg c.d1 rB rr0 q aF rfl bN
   have bV:((2*K0-1-rB-dh1:ℕ):ℚ)+(p:ℚ)<=((2*k0-1-rr0-dh1:ℕ):ℚ):=by
    by_cases w:p=0
    .rw[w,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*K0) 1 rB,Nat.sub_right_comm (2*k0) 1 rr0];exact t3_sub_le_sub1 _ _ dh1 r)
    .have af:=aG (Nat.pos_of_ne_zero w)
     exact_mod_cast t3_sub_add_le1 K0 rB k0 rr0 dh1 r ((le_max_left _ _).trans af)
   have bW:((2*K0-2-rB-dh2:ℕ):ℚ)+(p:ℚ)<=((2*k0-2-rr0-dh2:ℕ):ℚ):=by
    by_cases w:p=0
    .rw[w,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*K0) 2 rB,Nat.sub_right_comm (2*k0) 2 rr0];exact t3_sub_le_sub2 _ _ dh2 r)
    .have af:=aG (Nat.pos_of_ne_zero w)
     exact_mod_cast t3_sub_add_le2 K0 rB k0 rr0 dh2 r ((le_max_right _ _).trans af)
   have b6:((2*K0-2-rB:ℕ):ℚ)+(p:ℚ)<=((2*k0-2-rr0:ℕ):ℚ):=by
    by_cases w:p=0
    .rw[w,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*K0) 2 rB,Nat.sub_right_comm (2*k0) 2 rr0];exact Nat.sub_le_sub_right r 2)
    .have af:=aG (Nat.pos_of_ne_zero w)
     exact_mod_cast t3_sub_add_le0 K0 rB k0 rr0 r ((Nat.le_add_left 2 dh2).trans ((le_max_right _ _).trans af))
   have bs:(if 1<=dh1/\2<=dh2 then
     (c.vrh:ℚ)*(ug0 dh1 (2*K0-1-rB) dh2 (2*K0-2-rB):ℚ) +
     ((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0) <=
     (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ) else 0):=by
    split_ifs with hr
    .by_cases w:p=0
     .have h1:2*k0-1-rr0=2*K0-1-rB:=t3_sub_eq1 K0 rB k0 rr0 r w
      have h2:2*k0-2-rr0=2*K0-2-rB:=t3_sub_eq2 K0 rB k0 rr0 r w
      rw[w,h1,h2,Nat.cast_zero,mul_zero,add_zero]
     .have af:=aG (Nat.pos_of_ne_zero w)
      have hre:ug0 dh1 (2*K0-1-rB) dh2 (2*K0-2-rB)+(dh1+dh2)*p <=
        ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):=by
       unfold ug0
       have cj:dh1≠0:=Nat.ne_of_gt hr.1
       have ck:dh2≠0:=Nat.ne_of_gt (lt_of_lt_of_le (by decide) hr.2)
       simp only[cj,ck,↓reduceIte]
       have bx : dh1 + 1 <= 2*K0 - rB:=(le_max_left _ _).trans af
       have bz : dh2 + 2 <= 2*K0 - rB:=(le_max_right _ _).trans af
       have bh:dh1<=2*K0-1-rB:=by rw[Nat.sub_right_comm];exact Nat.le_sub_of_add_le bx
       have aP:dh2<=2*K0-2-rB:=by rw[Nat.sub_right_comm];exact Nat.le_sub_of_add_le bz
       have bC:(2*K0-1-rB)+p=2*k0-1-rr0:=t3_sub_add_eq1 K0 rB k0 rr0 r ((Nat.le_add_left 1 dh1).trans bx)
       have bD:(2*K0-2-rB)+p=2*k0-2-rr0:=t3_sub_add_eq2 K0 rB k0 rr0 r ((Nat.le_add_left 2 dh2).trans bz)
       have bQ:dh1<=2*k0-1-rr0:=bC ▸ bh.trans (Nat.le_add_right _ _)
       have bi:dh2<=2*k0-2-rr0:=bD ▸ aP.trans (Nat.le_add_right _ _)
       have c3:dh1-(2*K0-1-rB)=0:=Nat.sub_eq_zero_of_le bh
       have c4:dh2-(2*K0-2-rB)=0:=Nat.sub_eq_zero_of_le aP
       have c5:dh1-(2*k0-1-rr0)=0:=Nat.sub_eq_zero_of_le bQ
       have c6:dh2-(2*k0-2-rr0)=0:=Nat.sub_eq_zero_of_le bi
       rw[c3,c4,c5,c6,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
       have a3:dh1*dh2<=dh2*(2*K0-1-rB)+dh1*(2*K0-2-rB):=
        (Nat.mul_le_mul_left dh1 aP).trans (Nat.le_add_left _ _)
       have a4:dh1*dh2<=dh2*(2*k0-1-rr0)+dh1*(2*k0-2-rr0):=
        (Nat.mul_le_mul_left dh1 bi).trans (Nat.le_add_left _ _)
       zify [a3,a4]
       have cG:((2*K0-1-rB:ℕ):ℤ)+(p:ℤ)=((2*k0-1-rr0:ℕ):ℤ):=by exact_mod_cast bC
       have cH:((2*K0-2-rB:ℕ):ℤ)+(p:ℤ)=((2*k0-2-rr0:ℕ):ℤ):=by exact_mod_cast bD
       have cz:((dh2:ℤ)*((2*K0-1-rB:ℕ):ℤ)+(dh1:ℤ)*((2*K0-2-rB:ℕ):ℤ)-(dh1:ℤ)*(dh2:ℤ)) +
         ((dh1:ℤ)+(dh2:ℤ))*(p:ℤ) =
         (dh2:ℤ)*((2*k0-1-rr0:ℕ):ℤ)+(dh1:ℤ)*((2*k0-2-rr0:ℕ):ℤ)-(dh1:ℤ)*(dh2:ℤ):=by
        linear_combination (dh2:ℤ)*cG+(dh1:ℤ)*cH
       linarith only[cz]
      have cJ:(ug0 dh1 (2*K0-1-rB) dh2 (2*K0-2-rB):ℚ) +
        ((dh1:ℚ)+(dh2:ℚ))*(p:ℚ) <=
        (ug0 dh1 (2*k0-1-rr0) dh2 (2*k0-2-rr0):ℚ):=by exact_mod_cast hre
      have a5:=mul_le_mul_of_nonneg_left cJ (show (0:ℚ)<=(c.vrh:ℚ) by positivity)
      linarith only[a5]
    .exact le_rfl
   have bn:(if c.hasDStar=true then
     (c.vrf0:ℚ)*(uja c.mode c.dg d K0 rB:ℚ) +
     ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(d:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0) <=
     (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg d k0 rr0:ℚ) else 0):=by
    split_ifs with hds
    .have aH:d+3<=K0:=by dsimp[K0,d];rw[if_pos hds];clear*-hds;split_ifs<;>omega
     have h1:=uAXg c.mode c.dg d K0 rB aQ (aR hds) aO bf aH
     have h2:=uAXg c.mode c.dg d k0 rr0 aQ (aR hds) aO bf (by clear*-hgt aH;omega)
     rw[h1,h2]
     have a3:d*c.dg<=2*c.dg*K0+d*rB:=by nlinarith only[aH]
     have a4:d*c.dg<=2*c.dg*k0+d*rr0:=by nlinarith only[aH,hgt]
     have heq:(2*c.dg*K0+d*rB-d*c.dg) +
       (c.dg*p+(c.dg+d)*q)=2*c.dg*k0+d*rr0-d*c.dg:=by
      zify [a3,a4]
      have c0:(q:ℤ)=(rr0:ℤ)-(rB:ℤ):=by clear*-aF;omega
      have cI:(p:ℤ)+(q:ℤ)=2*((k0:ℤ)-(K0:ℤ)):=by clear*-bE hgt;omega
      linear_combination (c.dg:ℤ)*cI+(d:ℤ)*c0
     have cy:((2*c.dg*K0+d*rB-d*c.dg:ℕ):ℚ) +
       ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(d:ℚ))*(q:ℚ)) =
       ((2*c.dg*k0+d*rr0-d*c.dg:ℕ):ℚ):=by exact_mod_cast heq
     have a5:=congrArg ((c.vrf0:ℚ) * ·) cy
     linarith only[a5]
    .exact le_rfl
   have co:(0:ℚ)<=(p:ℚ)/2:=by positivity
   have cq:(0:ℚ)<=(q:ℚ)/2:=by positivity
   have ce:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have bL:(c.vx:ℚ)*(rankDiffQ 2 c.m c.s K0-rankDiffQ 2 c.m c.s (K0-1))*((k0-K0:ℕ):ℚ) <=
     (c.vlcg:ℚ)*(q:ℚ)+(c.vlch1:ℚ)*(p:ℚ)+(c.vlch2:ℚ)*(p:ℚ) +
     (if 1<=dh1/\2<=dh2 then ((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0) +
     (if c.hasDStar=true then ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(d:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*(p:ℚ) else 0):=by
    rw[bF]
    have hA:=mul_le_mul_of_nonneg_right cN co
    have hB:=mul_le_mul_of_nonneg_right cO cq
    simp only[add_mul,t3_ite_mul] at hA hB
    have bR : (if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ)*((p:ℚ)/2) else 0) +
      (if c.hasDStar=true then 2*((c.dg:ℚ)+(d:ℚ))*(c.vrf0:ℚ)*((q:ℚ)/2) else 0) =
      (if c.hasDStar=true then ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(d:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0):=by
     split_ifs <;> ring
    have aU : (if 1<=dh1/\2<=dh2 then 2*((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*((p:ℚ)/2) else 0) =
      (if 1<=dh1/\2<=dh2 then ((dh1:ℚ)+(dh2:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0):=by
     split_ifs <;> ring
    have b9 : (if c.mode=2 then 2*(c.vh11:ℚ)*((p:ℚ)/2) else 0) =
      (if c.mode=2 then (c.vh11:ℚ)*(p:ℚ) else 0):=by
     split_ifs <;> ring
    linarith only[hA,hB,bR,aU,b9]
   have bY:=mul_le_mul_of_nonneg_left bO ce
   have h1:=mul_le_mul_of_nonneg_left b8 (show (0:ℚ)<=(c.vlcg:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left bV (show (0:ℚ)<=(c.vlch1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left bW (show (0:ℚ)<=(c.vlch2:ℚ) by positivity)
   have h4:(if c.mode=2 then (c.vh11:ℚ)*((2*K0-2-rB:ℕ):ℚ)+(c.vh11:ℚ)*(p:ℚ) else 0) <=
     (if c.mode=2 then (c.vh11:ℚ)*((2*k0-2-rr0:ℕ):ℚ) else 0):=by
    split_ifs
    .have:=mul_le_mul_of_nonneg_left b6 (show (0:ℚ)<=(c.vh11:ℚ) by positivity);linarith only[this]
    .exact le_rfl
   have b0 (P:Prop) [Decidable P] (a b:ℚ) :
     (if P then a+b else 0) = (if P then a else 0)+(if P then b else 0):=by
    split <;> simp
   rw[b0] at h4 bs bn
   linarith only[bj,hbase,bI,bY,bL,h1,h2,h3,h4,bs,bn]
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
   (c.vrf0:ℚ)*((((c.dg:ℚ)*(x-(d:ℚ))+(d:ℚ)*y)*(wY:ℚ))/(N:ℚ)) else 0) +
  (if c.mode=2 then (c.vh11:ℚ)*(((x-4-y)*(wY:ℚ)+1)/(N:ℚ)) else 0)
 have bg:(c.vx:ℚ)*((∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ))<=L e f:=by as_aux_lemma =>
  have cp: ∀ i:Idx,
    (c.vx:ℚ)*rankDiffQ 2 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0) <=
    (c.unNum:ℚ)/(mDen:ℚ) +
    (c.vg:ℚ)*((if i∈Az then (1:ℚ) else 0)*(g i:ℚ)) +
    (c.vh1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1-g i:ℕ):ℚ)) +
    (c.vh2:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-2-g i:ℕ):ℚ)) +
    (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (g i):ℕ):ℚ) +
    (c.vlch1:ℚ)*((2*k i-1-g i-dh1:ℕ):ℚ) +
    (c.vlch2:ℚ)*((2*k i-2-g i-dh2:ℕ):ℚ) +
    (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(ug0 dh1 (2*k i-1-g i) dh2 (2*k i-2-g i):ℚ) else 0) +
    (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg d (k i) (g i):ℚ) else 0) +
    (if c.mode=2 then (c.vh11:ℚ)*((2*k i-2-g i:ℕ):ℚ) else 0):=
   fun i=> bX (k i) (g i) (cb i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have hsum:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=> cp i
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,bK] at hsum
  have bP:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by simp[Finset.sum_ite_mem]
  have b5:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*(g i:ℚ)) = ∑ i∈Az,(g i:ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have bT:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1-g i:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-1-g i:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have bU:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-2-g i:ℕ):ℚ)) =
    ∑ i∈Az,((2*k i-2-g i:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[bP,b5,bT,bU] at hsum
  have cw:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast cR
  have cr:(∑ i:Idx,if 1<=dh1/\2<=dh2 then
     (c.vrh:ℚ)*(ug0 dh1 (2*k i-1-g i) dh2 (2*k i-2-g i):ℚ) else 0) <=
    (if 1<=dh1/\2<=dh2 then (c.vrh:ℚ)*(((dh2:ℚ)*(e-1-f)+(dh1:ℚ)*(e-2-f) -
     (dh1:ℚ)*(dh2:ℚ))*(wY:ℚ)+((dh2:ℚ)+2*(dh1:ℚ))) else 0):=by
   split_ifs with hr
   .rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (c1 hr) (by positivity)
   .simp
  have ca:(∑ i:Idx,if c.hasDStar=true then
     (c.vrf0:ℚ)*(uja c.mode c.dg d (k i) (g i):ℚ) else 0) <=
    (if c.hasDStar=true then (c.vrf0:ℚ)*(((c.dg:ℚ)*(e-(d:ℚ))+(d:ℚ)*f)*(wY:ℚ)) else 0):=by
   split_ifs with hds
   .rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (cK hds) (by positivity)
   .simp
  have b7:(∑ i:Idx,if c.mode=2 then (c.vh11:ℚ)*((2*k i-2-g i:ℕ):ℚ) else 0) <=
    (if c.mode=2 then (c.vh11:ℚ)*((e-4-f)*(wY:ℚ)+1) else 0):=by
   split_ifs with al
   .rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hh11 al) (by positivity)
   .simp
  have hcomb:(c.vx:ℚ)*(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))<=(N:ℚ)*L e f:=by
   have cS:(N:ℚ)*L e f =
     (N:ℚ)*((c.unNum:ℚ)/(mDen:ℚ))-(c.ua:ℚ)*(A:ℚ) +
     (c.vg:ℚ)*(f*(wY:ℚ)) +
     (c.vh1:ℚ)*((e-1-f)*(wY:ℚ)+1) +
     (c.vh2:ℚ)*((e-2-f)*(wY:ℚ)+2) +
     (c.vlcg:ℚ)*((f-(c.dg:ℚ))*(wY:ℚ)) +
     (c.vlch1:ℚ)*((e-1-f-(dh1:ℚ))*(wY:ℚ)+1) +
     (c.vlch2:ℚ)*((e-2-f-(dh2:ℚ))*(wY:ℚ)+2) +
     (if 1<=dh1/\2<=dh2 then
      (c.vrh:ℚ)*(((dh2:ℚ)*(e-1-f)+(dh1:ℚ)*(e-2-f)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ) +
       ((dh2:ℚ)+2*(dh1:ℚ))) else 0) +
     (if c.hasDStar=true then
      (c.vrf0:ℚ)*(((c.dg:ℚ)*(e-(d:ℚ))+(d:ℚ)*f)*(wY:ℚ)) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*((e-4-f)*(wY:ℚ)+1) else 0):=by
    have cY: ∀ a b:ℚ,(N:ℚ)*(a*(b/(N:ℚ)))=a*b:=fun a b=> by
     rw[<- mul_assoc,mul_comm (N:ℚ) a,mul_assoc,mul_div_cancel₀ _ aC.ne']
    dsimp only[L];simp only[mul_add,mul_sub,mul_ite,mul_zero,cY]
   rw[cS]
   have ha:=mul_le_mul_of_nonneg_left cw (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have h1:=mul_le_mul_of_nonneg_left hg (show (0:ℚ)<=(c.vg:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left cW (show (0:ℚ)<=(c.vh1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left cX (show (0:ℚ)<=(c.vh2:ℚ) by positivity)
   have h4:=mul_le_mul_of_nonneg_left cC (show (0:ℚ)<=(c.vlcg:ℚ) by positivity)
   have h5:=mul_le_mul_of_nonneg_left cl (show (0:ℚ)<=(c.vlch1:ℚ) by positivity)
   have h6:=mul_le_mul_of_nonneg_left cm (show (0:ℚ)<=(c.vlch2:ℚ) by positivity)
   linarith only[hsum,ha,h1,h2,h3,h4,h5,h6,cr,ca,b7]
  rw[<- mul_div_assoc,div_le_iff₀' aC]
  exact hcomb
 have aE: ∀ (cNum cDen cgNum cgDen:ℕ) (hcD:0<cDen) (hcgD:0<cgDen),
   uAAA c cNum cDen cgNum cgDen=true ->
   (c.m=0→L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ))<0) /\
   (0<c.m→L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ)) -
     (c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by as_aux_lemma =>
  intro cNum cDen cgNum cgDen hcD hcgD hep
  have ag:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast hcD
  have aW:(0:ℚ)<(cgDen:ℚ):=by exact_mod_cast hcgD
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
   (if 1<=dh1/\2<=dh2 then
    (c.vrh:ℤ)*(((dh2:ℤ)*(cZ-uZ-cgZ)+(dh1:ℤ)*(cZ-2*uZ-cgZ) -
     (dh1:ℤ)*(dh2:ℤ)*uZ)*(wY:ℤ)+((dh2:ℤ)+2*(dh1:ℤ))*uZ) else 0) +
   (if c.hasDStar=true then
    (c.vrf0:ℤ)*(((c.dg:ℤ)*(cZ-(d:ℤ)*uZ)+(d:ℤ)*cgZ)*(wY:ℤ)) else 0) +
   (if c.mode=2 then (c.vh11:ℤ)*((cZ-4*uZ-cgZ)*(wY:ℤ)+uZ) else 0)
  have aN:(uZ:ℚ)=(cDen:ℚ)*(cgDen:ℚ):=by dsimp[uZ];push_cast;ring
  have bp:L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ)) =
    ((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(linZ:ℚ)*(mDen:ℚ))/((N:ℚ)*(mDen:ℚ)*(uZ:ℚ)):=by as_aux_lemma =>
   have aK:(0:ℚ)<(uZ:ℚ):=by rw[aN];positivity
   have bo:(uZ:ℚ)≠0:=aK.ne'
   have ch:(cNum:ℚ)/(cDen:ℚ)=(cZ:ℚ)/(uZ:ℚ):=by
    dsimp only[cZ,uZ];push_cast;field_simp[ag.ne',aW.ne']
   have aw:(cgNum:ℚ)/(cgDen:ℚ)=(cgZ:ℚ)/(uZ:ℚ):=by
    dsimp only[cgZ,uZ];push_cast;field_simp[ag.ne',aW.ne']
   rw[ch,aw,eq_div_iff (by positivity)]
   set cQ:ℚ:=(cZ:ℚ);set cgQ:ℚ:=(cgZ:ℚ);set uQ:ℚ:=(uZ:ℚ)
   have aj : (cQ/uQ)*uQ = cQ:=div_mul_cancel₀ cQ bo
   have ad : (cgQ/uQ)*uQ = cgQ:=div_mul_cancel₀ cgQ bo
   have hcl: ∀ a b:ℚ,(a*(b/(N:ℚ)))*((N:ℚ)*(mDen:ℚ)*uQ)=(a*(b*uQ))*(mDen:ℚ):=fun a b=> by
    rw[mul_assoc a,mul_assoc (N:ℚ),<- mul_assoc (b/(N:ℚ)) (N:ℚ),div_mul_cancel₀ b aC.ne'];ring
   have h0:((c.unNum:ℚ)/(mDen:ℚ))*((N:ℚ)*(mDen:ℚ)*uQ)=(c.unNum:ℚ)*(N:ℚ)*uQ:=by
    rw[mul_comm (N:ℚ),mul_assoc (mDen:ℚ),<- mul_assoc _ (mDen:ℚ),div_mul_cancel₀ _ aa.ne'];ring
   have ha:((c.ua:ℚ)*((A:ℚ)/(N:ℚ)))*((N:ℚ)*(mDen:ℚ)*uQ)=((c.ua:ℚ)*(A:ℚ)*uQ)*(mDen:ℚ):=by
    rw[hcl];ring
   have h1:(cgQ/uQ*(wY:ℚ))*uQ=cgQ*(wY:ℚ):=by rw[mul_right_comm,ad]
   have h2:((cQ/uQ-1-cgQ/uQ)*(wY:ℚ)+1)*uQ=(cQ-uQ-cgQ)*(wY:ℚ)+uQ:=by linear_combination (wY:ℚ)*aj-(wY:ℚ)*ad
   have h3:((cQ/uQ-2-cgQ/uQ)*(wY:ℚ)+2)*uQ=(cQ-2*uQ-cgQ)*(wY:ℚ)+2*uQ:=by linear_combination (wY:ℚ)*aj-(wY:ℚ)*ad
   have h4:((cgQ/uQ-(c.dg:ℚ))*(wY:ℚ))*uQ=(cgQ-(c.dg:ℚ)*uQ)*(wY:ℚ):=by linear_combination (wY:ℚ)*ad
   have h5:((cQ/uQ-1-cgQ/uQ-(dh1:ℚ))*(wY:ℚ)+1)*uQ=(cQ-(1+(dh1:ℚ))*uQ-cgQ)*(wY:ℚ)+uQ:=by linear_combination (wY:ℚ)*aj-(wY:ℚ)*ad
   have h6:((cQ/uQ-2-cgQ/uQ-(dh2:ℚ))*(wY:ℚ)+2)*uQ=(cQ-(2+(dh2:ℚ))*uQ-cgQ)*(wY:ℚ)+2*uQ:=by linear_combination (wY:ℚ)*aj-(wY:ℚ)*ad
   have h7:(((dh2:ℚ)*(cQ/uQ-1-cgQ/uQ)+(dh1:ℚ)*(cQ/uQ-2-cgQ/uQ)-(dh1:ℚ)*(dh2:ℚ))*(wY:ℚ)+((dh2:ℚ)+2*(dh1:ℚ)))*uQ =
     ((dh2:ℚ)*(cQ-uQ-cgQ)+(dh1:ℚ)*(cQ-2*uQ-cgQ)-(dh1:ℚ)*(dh2:ℚ)*uQ)*(wY:ℚ)+((dh2:ℚ)+2*(dh1:ℚ))*uQ:=by
    linear_combination ((dh2:ℚ)+(dh1:ℚ))*(wY:ℚ)*aj-((dh2:ℚ)+(dh1:ℚ))*(wY:ℚ)*ad
   have h8:(((c.dg:ℚ)*(cQ/uQ-(d:ℚ))+(d:ℚ)*(cgQ/uQ))*(wY:ℚ))*uQ =
     ((c.dg:ℚ)*(cQ-(d:ℚ)*uQ)+(d:ℚ)*cgQ)*(wY:ℚ):=by
    linear_combination (c.dg:ℚ)*(wY:ℚ)*aj+(d:ℚ)*(wY:ℚ)*ad
   have h9:((cQ/uQ-4-cgQ/uQ)*(wY:ℚ)+1)*uQ=(cQ-4*uQ-cgQ)*(wY:ℚ)+uQ:=by linear_combination (wY:ℚ)*aj-(wY:ℚ)*ad
   have cn:(linZ:ℚ) =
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
      (c.vrf0:ℚ)*(((c.dg:ℚ)*(cQ-(d:ℚ)*uQ)+(d:ℚ)*cgQ)*(wY:ℚ)) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*((cQ-4*uQ-cgQ)*(wY:ℚ)+uQ) else 0):=by
    dsimp only[linZ,cQ,cgQ,uQ];simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,
     Int.cast_natCast,Int.cast_ofNat,Int.cast_one,Int.cast_ite,Int.cast_zero]
   dsimp only[L]
   rw[cn]
   have ae: ∀ x y:ℚ,(x+y)*((N:ℚ)*(mDen:ℚ)*uQ) =
     x*((N:ℚ)*(mDen:ℚ)*uQ)+y*((N:ℚ)*(mDen:ℚ)*uQ):=fun _ _=> add_mul _ _ _
   have ct: ∀ x y:ℚ,(x-y)*((N:ℚ)*(mDen:ℚ)*uQ) =
     x*((N:ℚ)*(mDen:ℚ)*uQ)-y*((N:ℚ)*(mDen:ℚ)*uQ):=fun _ _=> sub_mul _ _ _
   have aZ: ∀ (P:Prop) [Decidable P] (x:ℚ),
     (if P then x else 0)*((N:ℚ)*(mDen:ℚ)*uQ) =
     if P then x*((N:ℚ)*(mDen:ℚ)*uQ) else 0:=fun P _ x=> by rw[ite_mul,zero_mul]
   have l: ∀ x y:ℚ,(x+y)*(mDen:ℚ)=x*(mDen:ℚ)+y*(mDen:ℚ):=fun _ _=> add_mul _ _ _
   have aV: ∀ (P:Prop) [Decidable P] (x:ℚ),
     (if P then x else 0)*(mDen:ℚ)=if P then x*(mDen:ℚ) else 0:=fun P _ x=> by rw[ite_mul,zero_mul]
   conv_lhs=>
    rw[ae,ae,ae,ae,ae,ae,ae,ae,ae,ct]
    rw[aZ,aZ,aZ]
    rw[h0,ha,hcl,hcl,hcl,hcl,hcl,hcl,hcl,hcl,hcl]
    rw[h1,h2,h3,h4,h5,h6,h7,h8,h9]
   conv_rhs=>
    rw[l,l,l,l,l,l,l,l,l]
    rw[aV,aV,aV]
   simp only[neg_mul,sub_eq_add_neg,add_assoc]
  constructor
  .intro hm0
   have ah:(c.m == 0)=true:=beq_iff_eq.mpr hm0
   rw[if_pos ah] at hep
   have z:c.unNum*(N:ℤ)*uZ+linZ<0:=by
    have h':=decide_eq_true_eq.mp hep
    simpa [linZ,cZ,cgZ,uZ,dh1,dh2,d,decide_eq_true_eq,beq_iff_eq] using h'
   have ak:(mDen:ℚ)=1:=by rw[au];simp[ah]
   rw[bp,ak,mul_one,mul_one]
   have aK:(0:ℚ)<(uZ:ℚ):=by rw[aN];positivity
   exact div_neg_of_neg_of_pos (by exact_mod_cast z) (by positivity)
  .intro v
   have ah:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt v)
   rw[if_neg (by simp[ah])] at hep
   have cP:0<c.δDen:=by by_contra h;simp[Nat.ne_of_gt v,show c.δDen=0 by omega] at h6
   have cu:(0:ℚ)<(c.δDen:ℚ):=by exact_mod_cast cP
   have z:=decide_eq_true_eq.mp hep
   have hv:=uAnP 2 c.m c.s v cNum cDen (by exact_mod_cast hcD)
   simp only[Int.cast_natCast] at hv
   have hmDen_eq:(mDen:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by rw[au];simp[ah]
   have cd:(vquotDen c.m cDen:ℚ)=(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(cDen:ℚ):=by
    unfold vquotDen;rw[hmDen_eq];push_cast;ring
   have aK:(0:ℚ)<(uZ:ℚ):=by rw[aN];positivity
   have bZ:L ((cNum:ℚ)/(cDen:ℚ)) ((cgNum:ℚ)/(cgDen:ℚ)) -
      (c.vx:ℚ)*vquotLbQ 2 c.m c.s ((cNum:ℚ)/(cDen:ℚ)) =
     (((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
      (c.vx:ℚ)*(vquotNum 2 c.m c.s cNum cDen:ℚ)*(cgDen:ℚ)) /
     ((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(uZ:ℚ)):=by
    rw[bp,<- hv,cd]
    exact t3_sub_eq_aux _ _ _ _ _ (8*(wY:ℚ)) _ _ _ _ aC.ne' aa.ne' ag.ne' aW.ne' (mul_ne_zero (by norm_num) aB.ne') aN
   rw[bZ]
   have cg:(0:ℚ)<(N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(uZ:ℚ):=
    mul_pos (mul_pos (mul_pos aC aa) (mul_pos (mul_pos (by norm_num) aB) ag)) aK
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) = -((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ cg cu]
   have cT:((c.unNum*(N:ℤ)*uZ+linZ*mDen)*(8*(wY:ℤ)*(cDen:ℤ)) -
     (c.vx:ℤ)*vquotNum 2 c.m c.s cNum cDen*(cgDen:ℤ))*(c.δDen:ℤ) <
     -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*mDen*(8*(wY:ℤ)*(cDen:ℤ))*uZ)):=by
    rw[au]
    simpa [linZ,cZ,cgZ,uZ,dh1,dh2,d,ah,decide_eq_true_eq,beq_iff_eq] using z
   have hQ:(((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(linZ:ℚ)*(mDen:ℚ))*(8*(wY:ℚ)*(cDen:ℚ)) -
     (c.vx:ℚ)*(vquotNum 2 c.m c.s cNum cDen:ℚ)*(cgDen:ℚ))*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(mDen:ℚ)*(8*(wY:ℚ)*(cDen:ℚ))*(uZ:ℚ))):=by
    exact_mod_cast cT
   rw[neg_mul];exact hQ
 set capCg:ℕ:=max (2+dh2) (1+dh1)
 set cLoQ:ℚ:=(c.cLoNum:ℚ)/(c.cLoDen:ℚ)
 set cHiQ:ℚ:=(c.cHiNum:ℚ)/(c.cHiDen:ℚ)
 set cgMax:=fun (x:ℚ)=> max (c.dg:ℚ) (x-(capCg:ℚ)+2/(wY:ℚ))
 have be: ∀ (cNum cDen:ℕ) (hcD:0<cDen),
   let a7:=wY*cDen
   let lhs:=wY*cNum+2*cDen
   let rhs:=(c.dg+capCg)*a7
   let pr:ℕ × ℕ:=if lhs<=rhs then (c.dg,1) else (lhs-capCg*a7,a7)
   0<pr.2/\(pr.1:ℚ)/(pr.2:ℚ)=cgMax ((cNum:ℚ)/(cDen:ℚ)):=by as_aux_lemma =>
  intro cNum cDen hcD
  dsimp only[cgMax]
  have ag:(0:ℚ)<(cDen:ℚ):=by exact_mod_cast hcD
  have bM:0<wY*cDen:=Nat.mul_pos (by norm_num[wY]) hcD
  split_ifs with aM
  .refine ⟨by norm_num,?_⟩
   rw[Nat.cast_one,div_one]
   symm;apply max_eq_left
   have hQ:(wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ)<=((c.dg:ℚ)+(capCg:ℚ))*((wY:ℚ)*(cDen:ℚ)):=by
    exact_mod_cast aM
   have h1:(cNum:ℚ)/(cDen:ℚ)-(capCg:ℚ)+2/(wY:ℚ) =
     ((wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ)-(capCg:ℚ)*((wY:ℚ)*(cDen:ℚ)))/((wY:ℚ)*(cDen:ℚ)):=by
    field_simp[ag.ne',aB.ne'];ring
   rw[h1,div_le_iff₀ (by positivity)];linarith only[hQ]
  .refine ⟨bM,?_⟩
   have br:(c.dg+capCg)*(wY*cDen)<wY*cNum+2*cDen:=Nat.lt_of_not_ge aM
   have hsub:capCg*(wY*cDen)<=wY*cNum+2*cDen:=
    (Nat.mul_le_mul_right (wY*cDen) (Nat.le_add_left capCg c.dg)).trans br.le
   have hQ:((c.dg:ℚ)+(capCg:ℚ))*((wY:ℚ)*(cDen:ℚ))<(wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ):=by
    exact_mod_cast br
   have h1:((wY*cNum+2*cDen-capCg*(wY*cDen):ℕ):ℚ)/((wY*cDen:ℕ):ℚ) =
     (cNum:ℚ)/(cDen:ℚ)-(capCg:ℚ)+2/(wY:ℚ):=by
    rw[Nat.cast_sub hsub];push_cast;field_simp[ag.ne',aB.ne'];ring
   rw[h1];symm;apply max_eq_right
   have h2:(cNum:ℚ)/(cDen:ℚ)-(capCg:ℚ)+2/(wY:ℚ) =
     ((wY:ℚ)*(cNum:ℚ)+2*(cDen:ℚ)-(capCg:ℚ)*((wY:ℚ)*(cDen:ℚ)))/((wY:ℚ)*(cDen:ℚ)):=by
    field_simp[ag.ne',aB.ne'];ring
   rw[h2,le_div_iff₀ (by positivity)];linarith only[hQ]
 have aY:=be c.cLoNum c.cLoDen az
 have aX:=be c.cHiNum c.cHiDen ay
 have bk:c.m=0\/0<c.δDen:=by
  by_cases hm0:c.m=0
  .exact Or.inl hm0
  .refine Or.inr ?_;by_contra h;simp[hm0,show c.δDen=0 by omega] at h6
 have ⟨hep0,hep1⟩:=uAAAPair_sound c c.cLoNum c.cLoDen _ _ az aY.1 bk hepLoPair
 have ⟨hep2,hep3⟩:=uAAAPair_sound c c.cHiNum c.cHiDen _ _ ay aX.1 bk hepHiPair
 have a8:=aE c.cLoNum c.cLoDen c.dg 1 az (by norm_num) hep0
 have a9:=aE c.cLoNum c.cLoDen _ _ az aY.1 hep1
 have ba:=aE c.cHiNum c.cHiDen c.dg 1 ay (by norm_num) hep2
 have bb:=aE c.cHiNum c.cHiDen _ _ ay aX.1 hep3
 rw[Nat.cast_one,div_one] at a8 ba
 rw[aY.2] at a9
 rw[aX.2] at bb
 set t:ℚ:=(e-cLoQ)/(cHiQ-cLoQ)
 have aq:0<=t:=div_nonneg (sub_nonneg.mpr bB) (sub_pos.mpr aJ).le
 have ar:t<=1:=(div_le_one (sub_pos.mpr aJ)).mpr (sub_le_sub_right bA _)
 have av:e=(1-t)*cLoQ+t*cHiQ:=by
  have hden:cHiQ-cLoQ≠0:=(sub_pos.mpr aJ).ne'
  dsimp only[t];field_simp[hden];ring
 have ao:f<=(1-t)*cgMax cLoQ+t*cgMax cHiQ:=by as_aux_lemma =>
  refine b3.trans ?_
  apply max_le
  .have h1:(c.dg:ℚ)<=cgMax cLoQ:=le_max_left _ _
   have h2:(c.dg:ℚ)<=cgMax cHiQ:=le_max_left _ _
   have ak:=mul_le_mul_of_nonneg_left h1 (by linarith only[ar]:(0:ℚ)<=1-t)
   have al:=mul_le_mul_of_nonneg_left h2 aq
   linarith only[ak,al]
  .have h1:cLoQ-(capCg:ℚ)+2/(wY:ℚ)<=cgMax cLoQ:=le_max_right _ _
   have h2:cHiQ-(capCg:ℚ)+2/(wY:ℚ)<=cgMax cHiQ:=le_max_right _ _
   have ak:=mul_le_mul_of_nonneg_left h1 (by linarith only[ar]:(0:ℚ)<=1-t)
   have al:=mul_le_mul_of_nonneg_left h2 aq
   rw[av];linarith only[ak,al]
 have am: ∀ x₁ y₁ x₂ y₂ s:ℚ,L ((1-s)*x₁+s*x₂) ((1-s)*y₁+s*y₂) =
   (1-s)*L x₁ y₁+s*L x₂ y₂:=by as_aux_lemma =>
  intro x₁ y₁ x₂ y₂ s
  have b4: ∀ a:ℚ,a=(1-s)*a+s*a:=fun a=> by ring
  have ac: ∀ a₁ a₂ b₁ b₂:ℚ,((1-s)*a₁+s*a₂)+((1-s)*b₁+s*b₂) =
    (1-s)*(a₁+b₁)+s*(a₂+b₂):=fun _ _ _ _=> by ring
  have ap: ∀ a₁ a₂ k:ℚ,((1-s)*a₁+s*a₂)+k=(1-s)*(a₁+k)+s*(a₂+k):=
   fun _ _ _=> by ring
  have ab: ∀ k a₁ a₂:ℚ,k*((1-s)*a₁+s*a₂)=(1-s)*(k*a₁)+s*(k*a₂):=
   fun _ _ _=> by ring
  have l: ∀ k a₁ a₂:ℚ,((1-s)*a₁+s*a₂)*k=(1-s)*(a₁*k)+s*(a₂*k):=
   fun _ _ _=> by ring
  have o: ∀ k a₁ a₂:ℚ,((1-s)*a₁+s*a₂)/k=(1-s)*(a₁/k)+s*(a₂/k):=
   fun _ _ _=> by ring
  have a2: ∀ (P:Prop) [Decidable P] (a₁ a₂:ℚ),
    (if P then (1-s)*a₁+s*a₂ else 0)=(1-s)*(if P then a₁ else 0)+s*(if P then a₂ else 0):=by
   intro P _ a₁ a₂;split_ifs<;>ring
  have t0:(c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) =
    (1-s)*((c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))) +
    s*((c.unNum:ℚ)/(mDen:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))):=b4 _
  have t1:((1-s)*y₁+s*y₂)*(wY:ℚ)/(N:ℚ) =
    (1-s)*(y₁*(wY:ℚ)/(N:ℚ))+s*(y₂*(wY:ℚ)/(N:ℚ)):=by rw[l,o]
  have t2:(((1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂))*(wY:ℚ)+1)/(N:ℚ) =
    (1-s)*(((x₁-1-y₁)*(wY:ℚ)+1)/(N:ℚ))+s*(((x₂-1-y₂)*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)=(1-s)*(x₁-1-y₁)+s*(x₂-1-y₂) by ring,
    l,ap,o]
  have t3:(((1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂))*(wY:ℚ)+2)/(N:ℚ) =
    (1-s)*(((x₁-2-y₁)*(wY:ℚ)+2)/(N:ℚ))+s*(((x₂-2-y₂)*(wY:ℚ)+2)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂)=(1-s)*(x₁-2-y₁)+s*(x₂-2-y₂) by ring,
    l,ap,o]
  have t4:(((1-s)*y₁+s*y₂-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ) =
    (1-s)*(((y₁-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ))+s*(((y₂-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ)):=by
   rw[show (1-s)*y₁+s*y₂-(c.dg:ℚ)=(1-s)*(y₁-(c.dg:ℚ))+s*(y₂-(c.dg:ℚ)) by ring,l,o]
  have t5:(((1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)-(dh1:ℚ))*(wY:ℚ)+1)/(N:ℚ) =
    (1-s)*(((x₁-1-y₁-(dh1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
    s*(((x₂-1-y₂-(dh1:ℚ))*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-1-((1-s)*y₁+s*y₂)-(dh1:ℚ) =
     (1-s)*(x₁-1-y₁-(dh1:ℚ))+s*(x₂-1-y₂-(dh1:ℚ)) by ring,l,ap,o]
  have t6:(((1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂)-(dh2:ℚ))*(wY:ℚ)+2)/(N:ℚ) =
    (1-s)*(((x₁-2-y₁-(dh2:ℚ))*(wY:ℚ)+2)/(N:ℚ)) +
    s*(((x₂-2-y₂-(dh2:ℚ))*(wY:ℚ)+2)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-2-((1-s)*y₁+s*y₂)-(dh2:ℚ) =
     (1-s)*(x₁-2-y₁-(dh2:ℚ))+s*(x₂-2-y₂-(dh2:ℚ)) by ring,l,ap,o]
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
    l,ap,o]
  have t8:((((c.dg:ℚ)*((1-s)*x₁+s*x₂-(d:ℚ)) +
     (d:ℚ)*((1-s)*y₁+s*y₂))*(wY:ℚ))/(N:ℚ)) =
    (1-s)*((((c.dg:ℚ)*(x₁-(d:ℚ))+(d:ℚ)*y₁)*(wY:ℚ))/(N:ℚ)) +
    s*((((c.dg:ℚ)*(x₂-(d:ℚ))+(d:ℚ)*y₂)*(wY:ℚ))/(N:ℚ)):=by
   rw[show (c.dg:ℚ)*((1-s)*x₁+s*x₂-(d:ℚ))+(d:ℚ)*((1-s)*y₁+s*y₂) =
     (1-s)*((c.dg:ℚ)*(x₁-(d:ℚ))+(d:ℚ)*y₁) +
     s*((c.dg:ℚ)*(x₂-(d:ℚ))+(d:ℚ)*y₂) by ring,l,o]
  have t9:(((1-s)*x₁+s*x₂-4-((1-s)*y₁+s*y₂))*(wY:ℚ)+1)/(N:ℚ) =
    (1-s)*(((x₁-4-y₁)*(wY:ℚ)+1)/(N:ℚ))+s*(((x₂-4-y₂)*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*x₁+s*x₂-4-((1-s)*y₁+s*y₂)=(1-s)*(x₁-4-y₁)+s*(x₂-4-y₂) by ring,
    l,ap,o]
  dsimp only[L]
  conv_lhs=>
   rw[t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
   rw[ab,ab,ab,ab,ab,ab,ab,ab,ab]
   rw[a2,a2,a2]
   rw[ac,ac,ac,ac,ac,ac,ac,ac,ac]
 have bG: ∀ B:ℚ,
   L cLoQ (c.dg:ℚ)<B→L cLoQ (cgMax cLoQ)<B ->
   L cHiQ (c.dg:ℚ)<B→L cHiQ (cgMax cHiQ)<B ->
   L e f<B:=by as_aux_lemma =>
  intro B hb0 hb1 hb2 hb3
  have aT:L e ((1-t)*cgMax cLoQ+t*cgMax cHiQ)<B:=by
   rw[av,am];exact u0C aq ar hb1 hb3
  have aS:L e (c.dg:ℚ)<B:=by
   have:(c.dg:ℚ)=(1-t)*(c.dg:ℚ)+t*(c.dg:ℚ):=by ring
   rw[av,this,am];exact u0C aq ar hb0 hb2
  set yTop:ℚ:=(1-t)*cgMax cLoQ+t*cgMax cHiQ
  by_cases heq:(c.dg:ℚ)=yTop
  .have aw:f=(c.dg:ℚ):=le_antisymm (ao.trans heq.ge) an
   rwa [aw]
  .have hlt:(c.dg:ℚ)<yTop:=lt_of_le_of_ne (an.trans ao) heq
   set u:ℚ:=(f-(c.dg:ℚ))/(yTop-(c.dg:ℚ))
   have bc:0<=u:=div_nonneg (sub_nonneg.mpr an) (sub_pos.mpr hlt).le
   have bd:u<=1:=(div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ao _)
   have a1:f=(1-u)*(c.dg:ℚ)+u*yTop:=by
    have hden:yTop-(c.dg:ℚ)≠0:=(sub_pos.mpr hlt).ne'
    dsimp only[u];field_simp[hden];ring
   have a0:e=(1-u)*e+u*e:=by ring
   rw[a0,a1,am];exact u0C bc bd aS aT
 constructor
 .intro hm0
  have a6:c.vx=0:=by by_contra hne;simp[hm0,hne] at h5
  have aI:L e f<0:=bG 0 (a8.1 hm0) (a9.1 hm0) (ba.1 hm0) (bb.1 hm0)
  have cv:(0:ℚ)<=L e f:=by simpa [a6] using bg
  exact (not_lt_of_ge cv) aI
 .intro v
  have ah:(c.m == 0)=false:=beq_false_of_ne (Nat.ne_of_gt v)
  have cf:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt v,show c.vx=0 by clear*-h;omega] at h6
  have bw:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast cf
  have cM:=u9G 2 c.m c.s v bB bA aJ
  set vLo:ℚ:=vquotLbQ 2 c.m c.s cLoQ
  set vHi:ℚ:=vquotLbQ 2 c.m c.s cHiQ
  set B:ℚ:=-(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))
  have aT:L e ((1-t)*cgMax cLoQ+t*cgMax cHiQ)-(c.vx:ℚ)*((1-t)*vLo+t*vHi)<B:=by as_aux_lemma =>
   rw[av,am]
   have aD:=u0C aq ar (a9.2 v) (bb.2 v)
   linarith only[aD]
  have aS:L e (c.dg:ℚ)-(c.vx:ℚ)*((1-t)*vLo+t*vHi)<B:=by as_aux_lemma =>
   have:(c.dg:ℚ)=(1-t)*(c.dg:ℚ)+t*(c.dg:ℚ):=by ring
   rw[av,this,am]
   have aD:=u0C aq ar (a8.2 v) (ba.2 v)
   linarith only[aD]
  have aI:L e f-(c.vx:ℚ)*((1-t)*vLo+t*vHi)<B:=by as_aux_lemma =>
   set yTop:ℚ:=(1-t)*cgMax cLoQ+t*cgMax cHiQ
   by_cases heq:(c.dg:ℚ)=yTop
   .have aw:f=(c.dg:ℚ):=le_antisymm (ao.trans heq.ge) an
    rwa [aw]
   .have hlt:(c.dg:ℚ)<yTop:=lt_of_le_of_ne (an.trans ao) heq
    set u:ℚ:=(f-(c.dg:ℚ))/(yTop-(c.dg:ℚ))
    have bc:0<=u:=div_nonneg (sub_nonneg.mpr an) (sub_pos.mpr hlt).le
    have bd:u<=1:=(div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ao _)
    have a1:f=(1-u)*(c.dg:ℚ)+u*yTop:=by
     have hden:yTop-(c.dg:ℚ)≠0:=(sub_pos.mpr hlt).ne'
     dsimp only[u];field_simp[hden];ring
    have a0:e=(1-u)*e+u*e:=by ring
    rw[a0,a1,am]
    have aD:=u0C bc bd aS aT
    linarith only[aD]
  rw[if_neg (by simp[ah])] at hcap
  refine ⟨?_,hcap⟩
  have h1:(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) <
    (c.vx:ℚ)*(vquotLbQ 2 c.m c.s e-(∑ i:Idx,rankDiffQ 2 c.m c.s (k i))/(N:ℚ)):=by as_aux_lemma =>
   dsimp only[B,vLo,vHi] at aI
   have c2:=mul_le_mul_of_nonneg_left cM bw.le
   linarith only[aI,bg,c2]
  exact lt_of_mul_lt_mul_left h1 bw.le
