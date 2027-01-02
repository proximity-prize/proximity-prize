import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.ukI
open Polynomial ubi ubw umb ucq
open ubl
open ukM (A)
open u1Q (enabled upper a8U u5v cMx cMy cMw)
open usf
open Og
open uke
open u1P
open ubx (linePow ufs)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BCHKSSubstitutionVanish uiw Fa
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
private lemma iiM (b rB c a d:ℕ) (e:2*b-rB<=2*c-a) (f:d+1<=2*b-rB):
 (2*b-1-rB-d) + ((2*c-a)-(2*b-rB))<=2*c-1-a-d:=by omega
private lemma iiN (b rB c a d:ℕ) (e:2*b-rB<=2*c-a) (f:d+2<=2*b-rB):
 (2*b-2-rB-d) + ((2*c-a)-(2*b-rB))<=2*c-2-a-d:=by omega
private lemma iiL (b rB c a:ℕ) (d:2*b-rB<=2*c-a) (e:2<=2*b-rB):
 (2*b-2-rB) + ((2*c-a)-(2*b-rB))<=2*c-2-a:=by omega
private lemma iiJ (b rB c a:ℕ) (d:2*b-rB<=2*c-a) (e:1<=2*b-rB):
 (2*b-1-rB) + ((2*c-a)-(2*b-rB))=2*c-1-a:=by omega
private lemma iiK (b rB c a:ℕ) (d:2*b-rB<=2*c-a) (e:2<=2*b-rB):
 (2*b-2-rB) + ((2*c-a)-(2*b-rB))=2*c-2-a:=by omega
private lemma iiO (a b d:ℕ) (h:a<=b):a-1-d<=b-1-d:=by omega
private lemma iiP (a b d:ℕ) (h:a<=b):a-2-d<=b-2-d:=by omega
private lemma iB7 (b rB c a:ℕ) (d:2*b-rB<=2*c-a) (e:(2*c-a)-(2*b-rB)=0):
 2*c-1-a=2*b-1-rB:=by omega
private lemma iB8 (b rB c a:ℕ) (d:2*b-rB<=2*c-a) (e:(2*c-a)-(2*b-rB)=0):
 2*c-2-a=2*b-2-rB:=by omega
private lemma iB6 (P:Prop) [Decidable P] (a b:ℚ):
 (if P then a else 0) * b=if P then a * b else 0:=by split<;>simp
private lemma imR (g N e d a f c j h b:ℚ)
  (m:N≠0) (o:a≠0) (n:c≠0) (k:b≠0) (p:f≠0) (l:e=c * b):
  (g * N * e + d * a)/(N * a * e)-j * (h/(N * a * (f * c) * c))=
  ((g * N * e + d * a) * (f * c)-j * h * b)/(N * a * (f * c) * e):=by
 subst l;field_simp
lemma ln4 (c:aej) (H:cMK c=true)
  (v o:ℚ)
  (y8:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=v)
  (y6:v<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ))
  (wo:(c.dg:ℚ)<=o)
  (x8:o<=max (c.dg:ℚ) (v-((max (2+(c.d2-c.dg)) (1+(c.d1-c.dg)):ℕ):ℚ)+2/(wY:ℚ)))
  (Az:Finset Idx) (us:A<=Az.card)
  (k rr:Idx->ℕ) (yi: ∀ i,rr i<=2*k i)
  (hg:(∑ i∈Az,(rr i:ℚ))<=o*(wY:ℚ))
  (uB:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))<=(v-1-o)*(wY:ℚ)+1)
  (uC:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))<=(v-2-o)*(wY:ℚ)+2)
  (y7:(∑ i:Idx,((ul8.charge c.d2 c.dg c.d1 (rr i):ℕ):ℚ))<=(o-(c.dg:ℚ))*(wY:ℚ))
  (yJ:(∑ i:Idx,((2*k i-1-rr i-(c.d1-c.dg):ℕ):ℚ)) <=
   (v-1-o-((c.d1-c.dg:ℕ):ℚ))*(wY:ℚ)+1)
  (yK:(∑ i:Idx,((2*k i-2-rr i-(c.d2-c.dg):ℕ):ℚ)) <=
   (v-2-o-((c.d2-c.dg:ℕ):ℚ))*(wY:ℚ)+2)
  (uH:1<=c.d1-c.dg/\2<=c.d2-c.dg ->
   (∑ i:Idx,(ug0 (c.d1-c.dg) (2*k i-1-rr i) (c.d2-c.dg) (2*k i-2-rr i):ℚ)) <=
    (((c.d2-c.dg:ℕ):ℚ)*(v-1-o)+((c.d1-c.dg:ℕ):ℚ)*(v-2-o) -
     ((c.d1-c.dg:ℕ):ℚ)*((c.d2-c.dg:ℕ):ℚ))*(wY:ℚ) +
     (((c.d2-c.dg:ℕ):ℚ)+2*((c.d1-c.dg:ℕ):ℚ)))
  (uk:c.hasDStar=true ->
   let d:ℕ:=if c.mode== 3 then c.dStar-1 else c.dStar
   (∑ i:Idx,(uja c.mode c.dg d (k i) (rr i):ℚ)) <=
    ((c.dg:ℚ)*(v-(d:ℚ))+(d:ℚ)*o)*(wY:ℚ))
  (y4:c.mode=2 ->
   (∑ i:Idx,((2*k i-2-rr i:ℕ):ℚ))<=(v-4-o)*(wY:ℚ)+1):
  (c.m=0->False) /\
  (0<c.m ->
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    aqM 2 c.m c.s v-(∑ i:Idx,al3 2 c.m c.s (k i))/(N:ℚ) /\
   a5h 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true):=by
 unfold cMK at H
 dsimp only at H
 by_cases h1:(c.cLoDen== 0 || c.cHiDen== 0 || c.dg== 0 || c.dg>c.d1 || c.dg>c.d2)=true
 ·rw[if_pos h1] at H;cases H
 rw[if_neg h1] at H
 by_cases h2:(!decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)))=true
 ·rw[if_pos h2] at H;cases H
 rw[if_neg h2] at H
 by_cases h3:(c.dg % 2 != 0)=true
 ·rw[if_pos h3] at H;cases H
 rw[if_neg h3] at H
 by_cases x5:(c.hasDStar && (if c.mode== 3 then c.dStar<=1 else c.dStar== 0))=true
 ·rw[if_pos x5] at H;cases H
 rw[if_neg x5] at H
 by_cases h4:(c.mode== 3 && (!c.hasDStar || c.dStar== 0 || (c.dStar-1) % 2 != 0))=true
 ·rw[if_pos h4] at H;cases H
 rw[if_neg h4] at H
 by_cases h5:(c.m== 0 && c.vx != 0)=true
 ·rw[if_pos h5] at H;cases H
 rw[if_neg h5] at H
 by_cases h6:(c.m != 0 && (c.s<2 || c.vx== 0 || c.δNum== 0 || c.δDen== 0))=true
 ·rw[if_pos h6] at H;cases H
 rw[if_neg h6] at H
 by_cases h7:decide (c.unNum<0)=true
 ·rw[if_pos h7] at H;cases H
 rw[if_neg h7] at H
 have yk:0<=c.unNum:=by
  by_contra wO;push Not at wO;exact h7 (decide_eq_true wO)
 have xq:(c.unNum.toNat:ℤ)=c.unNum:=Int.toNat_of_nonneg yk
 have wI:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by clear*-h;omega] at h1
 have wH:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by clear*-h;omega] at h1
 have wK:0<c.dg:=by by_contra h;simp[show c.dg=0 by clear*-h;omega] at h1
 have yt:c.dg<=c.d1:=by by_contra h;simp[show c.dg>c.d1 by clear*-h;omega] at h1
 have yu:c.dg<=c.d2:=by by_contra h;simp[show c.dg>c.d2 by clear*-h;omega] at h1
 have wB:2*(c.dg/2)=c.dg:=by
  have:c.dg % 2=0:=by by_contra xm;simp[xm] at h3
  clear*-this;omega
 have wL:c.hasDStar=true->0<(if c.mode== 3 then c.dStar-1 else c.dStar):=by
  intro wW
  by_cases w8:c.mode=3
  ·have y3: ¬ (c.dStar<=1):=by intro yf;simp[wW,w8,yf] at x5
   simp only[w8,beq_self_eq_true, ↓reduceIte];clear*-y3;omega
  ·have yv:(c.mode== 3)=false:=beq_false_of_ne w8
   have uc:c.dStar≠0:=by intro h0;simp[wW,yv,h0] at x5
   simp only[yv,Bool.false_eq_true, ↓reduceIte];clear*-uc;omega
 have yF:(c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen:=by
  have h':decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)=true:=by
   cases hb:decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)
   ·simp[hb] at h2
   ·rfl
  exact decide_eq_true_eq.mp h'
 have x7:(0:ℚ)<(c.cLoDen:ℚ):=by exact_mod_cast wI
 have x6:(0:ℚ)<(c.cHiDen:ℚ):=by exact_mod_cast wH
 have wV:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
  rw[div_lt_div_iff₀ x7 x6];exact_mod_cast yF
 set g:ℕ:=c.d2-c.dg
 set f:ℕ:=c.d1-c.dg
 set d:ℕ:=if c.mode== 3 then c.dStar-1 else c.dStar
 set E:ℕ:=max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2)+3
 set wf:ℕ:=if c.m== 0 then 1 else c.m*c.m
 set j:ℤ:=(wf:ℤ)
 have Q:j=if c.m== 0 then 1 else (c.m:ℤ)*(c.m:ℤ):=by
  dsimp[j,wf];split_ifs<;>simp
 have xk:0 < j:=by
  rw[Q];split_ifs with wr
  ·norm_num
  ·have:0<c.m:=Nat.pos_of_ne_zero (fun h=>by simp[h] at wr);positivity
 have wc:(0:ℚ)<(j:ℚ):=by exact_mod_cast xk
 have xH:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have w9:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 have xx:(Fintype.card Idx:ℚ)=(N:ℚ):=
  congrArg (fun n:ℕ=>(n:ℚ)) (show Fintype.card Idx=N from BinaryIRSProfile.card_index)
 have wP:c.mode=3->2*(d/2)=d:=by
  intro w8
  have ub:(c.dStar-1) % 2=0:=by by_contra xm;simp[w8,xm] at h4
  have uA:d=c.dStar-1:=by dsimp[d];simp[w8]
  clear*-ub uA;omega
 simp only[Bool.and_eq_true] at H
 rcases H with ⟨⟨⟨⟨xZ,x0⟩,uE⟩,⟨xg,xf⟩⟩,yr⟩
 have wx: ∀ r:ℕ,(c.vx:ℚ)*((ujd 2 c.m c.s r:ℚ)/(j:ℚ))=
   (c.vx:ℚ)*al3 2 c.m c.s r:=by as_aux_lemma=>
  intro r
  by_cases wr:c.m=0
  ·have x3:c.vx=0:=by by_contra xm;simp[wr,xm] at h5
   simp[x3]
  ·have wa:0<c.m:=Nat.pos_of_ne_zero wr
   have y9:(c.m== 0)=false:=beq_false_of_ne wr
   have wC:(j:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by rw[Q];simp[y9]
   rw[wC,fvb 2 c.m c.s r wa]
 have xt: ∀ r ≤E,∀ e ≤2*r,
   (c.vx:ℚ)*al3 2 c.m c.s r +
   max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(e:ℚ) -
    (c.vh1:ℚ)*((2*r-1-e:ℕ):ℚ)-(c.vh2:ℚ)*((2*r-2-e:ℕ):ℚ)) <=
   (c.unNum:ℚ)/(j:ℚ) +
   (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (e):ℕ):ℚ) +
   (c.vlch1:ℚ)*((2*r-1-e-f:ℕ):ℚ) +
   (c.vlch2:ℚ)*((2*r-2-e-g:ℕ):ℚ) +
   (if 1<=f/\2<=g then (c.vrh:ℚ)*(ug0 f (2*r-1-e) g (2*r-2-e):ℚ) else 0) +
   (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg d r e:ℚ) else 0) +
   (if c.mode=2 then (c.vh11:ℚ)*((2*r-2-e:ℕ):ℚ) else 0):=by as_aux_lemma=>
  intro r yd e ws
  set yo:ℕ:=ccf 2 c.m c.s r
  set h1:ℕ:=c.ua-(c.vg*e+c.vh1*(2*r-1-e)+c.vh2*(2*r-2-e))
  set w2:ℕ:=
   c.vlcg*(ul8.charge c.d2 c.dg c.d1 (e)) +
   c.vlch1*(2*r-1-e-f) +
   c.vlch2*(2*r-2-e-g) +
   (if decide (1<=f/\2<=g) && (c.vrh != 0) then
    c.vrh*ug0 f (2*r-1-e) g (2*r-2-e) else 0) +
   (if (c.mode== 2) && (c.vh11 != 0) then c.vh11*(2*r-2-e) else 0)
  set wj:ℕ:=
   c.vlcg*(ul8.charge c.d2 c.dg c.d1 (e)) +
   c.vlch1*(2*r-1-e-f) +
   c.vlch2*(2*r-2-e-g) +
   (if 1<=f/\2<=g then c.vrh*ug0 f (2*r-1-e) g (2*r-2-e) else 0) +
   (if c.hasDStar=true then c.vrf0*uja c.mode c.dg d r e else 0) +
   (if c.mode=2 then c.vh11*(2*r-2-e) else 0)
  have yV:w2+(if c.hasDStar=true then c.vrf0*uja c.mode c.dg d r e else 0)=wj:=by
   dsimp only[w2,wj]
   have wX:(if decide (1<=f/\2<=g) && (c.vrh != 0) then
      c.vrh*ug0 f (2*r-1-e) g (2*r-2-e) else 0)=
     (if 1<=f/\2<=g then c.vrh*ug0 f (2*r-1-e) g (2*r-2-e) else 0):=by
    by_cases hp:1<=f/\2<=g
    ·by_cases hv:c.vrh=0<;>simp[hp,hv]
    ·simp[hp]
   have xN:(if (c.mode== 2) && (c.vh11 != 0) then c.vh11*(2*r-2-e) else 0)=
     (if c.mode=2 then c.vh11*(2*r-2-e) else 0):=by
    by_cases hp:c.mode=2
    ·by_cases hv:c.vh11=0<;>simp[hp,hv]
    ·simp[hp]
   rw[wX,xN];ac_rfl
  have y0:c.vx*yo+h1*wf<=c.unNum.toNat+wj*wf:=
   iiy c wK wL wB uE r yd e ws
  have hZ:((c.vx:ℤ)*ujd 2 c.m c.s r +
    (max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(e:ℤ) -
      (c.vh1:ℤ)*((2*r-1-e:ℕ):ℤ)-(c.vh2:ℤ)*((2*r-2-e:ℕ):ℤ)) -
     (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (e):ℕ):ℤ) -
     (c.vlch1:ℤ)*((2*r-1-e-f:ℕ):ℤ) -
     (c.vlch2:ℤ)*((2*r-2-e-g:ℕ):ℤ) -
     (if 1<=f/\2<=g then (c.vrh:ℤ)*(ug0 f (2*r-1-e) g (2*r-2-e):ℤ) else 0) -
     (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg d r e:ℤ) else 0) -
     (if c.mode=2 then (c.vh11:ℤ)*((2*r-2-e:ℕ):ℤ) else 0))*j:ℚ) <=
    (c.unNum:ℚ):=by
   have xI:(c.vx:ℤ)*(yo:ℤ)+(h1:ℤ)*j<=c.unNum+(wj:ℤ)*j:=by
    have h':((c.vx*yo+h1*wf:ℕ):ℤ)<=((c.unNum.toNat+wj*wf:ℕ):ℤ):=by
     exact_mod_cast y0
    push_cast at h'
    rwa [xq] at h'
   have ul:(yo:ℤ)=ujd 2 c.m c.s r:=mkW 2 c.m c.s r
   have y5:(h1:ℤ)=max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(e:ℤ) -
     (c.vh1:ℤ)*((2*r-1-e:ℕ):ℤ)-(c.vh2:ℤ)*((2*r-2-e:ℕ):ℤ)):=by
    dsimp only[h1];rw[l4W];congr 1;push_cast;ring
   have yQ:(wj:ℤ)=
     (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (e):ℕ):ℤ) +
     (c.vlch1:ℤ)*((2*r-1-e-f:ℕ):ℤ) +
     (c.vlch2:ℤ)*((2*r-2-e-g:ℕ):ℤ) +
     (if 1<=f/\2<=g then (c.vrh:ℤ)*(ug0 f (2*r-1-e) g (2*r-2-e):ℤ) else 0) +
     (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg d r e:ℤ) else 0) +
     (if c.mode=2 then (c.vh11:ℤ)*((2*r-2-e:ℕ):ℤ) else 0):=by
    simp only[wj,Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero]
   have uv:(c.vx:ℤ)*ujd 2 c.m c.s r +
     (max (0:ℤ) ((c.ua:ℤ)-(c.vg:ℤ)*(e:ℤ) -
       (c.vh1:ℤ)*((2*r-1-e:ℕ):ℤ)-(c.vh2:ℤ)*((2*r-2-e:ℕ):ℤ)) -
      (c.vlcg:ℤ)*((ul8.charge c.d2 c.dg c.d1 (e):ℕ):ℤ) -
      (c.vlch1:ℤ)*((2*r-1-e-f:ℕ):ℤ) -
      (c.vlch2:ℤ)*((2*r-2-e-g:ℕ):ℤ) -
      (if 1<=f/\2<=g then (c.vrh:ℤ)*(ug0 f (2*r-1-e) g (2*r-2-e):ℤ) else 0) -
      (if c.hasDStar=true then (c.vrf0:ℤ)*(uja c.mode c.dg d r e:ℤ) else 0) -
      (if c.mode=2 then (c.vh11:ℤ)*((2*r-2-e:ℕ):ℤ) else 0))*j<=c.unNum:=by
    rw[ul,y5,yQ] at xI
    linarith only[xI]
   exact_mod_cast uv
  push_cast [Int.cast_max,Int.cast_ite] at hZ
  have hQ:(c.vx:ℚ)*(ujd 2 c.m c.s r:ℚ) +
    (max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(e:ℚ) -
      (c.vh1:ℚ)*((2*r-1-e:ℕ):ℚ)-(c.vh2:ℚ)*((2*r-2-e:ℕ):ℚ)) -
     (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (e):ℕ):ℚ) -
     (c.vlch1:ℚ)*((2*r-1-e-f:ℕ):ℚ) -
     (c.vlch2:ℚ)*((2*r-2-e-g:ℕ):ℚ) -
     (if 1<=f/\2<=g then (c.vrh:ℚ)*(ug0 f (2*r-1-e) g (2*r-2-e):ℚ) else 0) -
     (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg d r e:ℚ) else 0) -
     (if c.mode=2 then (c.vh11:ℚ)*((2*r-2-e:ℕ):ℚ) else 0))*(j:ℚ) <=
    (c.unNum:ℚ):=by
   exact hZ
  rw[<- wx r]
  have F:=div_le_div_of_nonneg_right hQ wc.le
  rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ wc.ne'] at F
  linarith only[F]
 have un:(c.vx:ℚ)*(al3 2 c.m c.s E-al3 2 c.m c.s (E-1)) <=
   2*(c.vlch1:ℚ)+2*(c.vlch2:ℚ) +
   (if 1<=f/\2<=g then 2*((f:ℚ)+(g:ℚ))*(c.vrh:ℚ) else 0) +
   (if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ) else 0) +
   (if c.mode=2 then 2*(c.vh11:ℚ) else 0):=by as_aux_lemma=>
  have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s E-ujd 2 c.m c.s (E-1)):ℚ) <=
    ((2*(c.vlch1:ℤ)+2*(c.vlch2:ℤ) +
     (if 1<=f/\2<=g then 2*((f:ℤ)+(g:ℤ))*(c.vrh:ℤ) else 0) +
     (if c.hasDStar=true then 2*(c.dg:ℤ)*(c.vrf0:ℤ) else 0) +
     (if c.mode=2 then 2*(c.vh11:ℤ) else 0))*j:ℚ):=by
   exact_mod_cast (by simpa [f,g,decide_eq_true_eq,beq_iff_eq] using decide_eq_true_eq.mp xZ)
  push_cast [Int.cast_ite] at hZ
  have F:=div_le_div_of_nonneg_right (show (c.vx:ℚ)*((ujd 2 c.m c.s E:ℚ)-(ujd 2 c.m c.s (E-1):ℚ)) <=
    (2*(c.vlch1:ℚ)+2*(c.vlch2:ℚ) +
     (if 1<=f/\2<=g then 2*((f:ℚ)+(g:ℚ))*(c.vrh:ℚ) else 0) +
     (if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ) else 0) +
     (if c.mode=2 then 2*(c.vh11:ℚ) else 0))*(j:ℚ) by exact hZ) wc.le
  rw[mul_div_cancel_right₀ _ wc.ne'] at F
  have h3:(c.vx:ℚ)*((ujd 2 c.m c.s E:ℚ)-(ujd 2 c.m c.s (E-1):ℚ))/(j:ℚ)=
    (c.vx:ℚ)*(al3 2 c.m c.s E-al3 2 c.m c.s (E-1)):=by
   rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,wx E,wx (E-1),<- mul_sub]
  rwa [h3] at F
 have uo:(c.vx:ℚ)*(al3 2 c.m c.s E-al3 2 c.m c.s (E-1)) <=
   2*(c.vlcg:ℚ) +
   (if c.hasDStar=true then 2*((c.dg:ℚ)+(d:ℚ))*(c.vrf0:ℚ) else 0):=by as_aux_lemma=>
  have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s E-ujd 2 c.m c.s (E-1)):ℚ) <=
    ((2*(c.vlcg:ℤ) +
     (if c.hasDStar=true then 2*((c.dg:ℤ)+(d:ℤ))*(c.vrf0:ℤ) else 0))*j:ℚ):=by
   exact_mod_cast (by simpa [d,decide_eq_true_eq] using decide_eq_true_eq.mp x0)
  push_cast [Int.cast_ite] at hZ
  have F:=div_le_div_of_nonneg_right (show (c.vx:ℚ)*((ujd 2 c.m c.s E:ℚ)-(ujd 2 c.m c.s (E-1):ℚ)) <=
    (2*(c.vlcg:ℚ)+(if c.hasDStar=true then 2*((c.dg:ℚ)+(d:ℚ))*(c.vrf0:ℚ) else 0))*(j:ℚ) by
   exact hZ) wc.le
  rw[mul_div_cancel_right₀ _ wc.ne'] at F
  have h3:(c.vx:ℚ)*((ujd 2 c.m c.s E:ℚ)-(ujd 2 c.m c.s (E-1):ℚ))/(j:ℚ)=
    (c.vx:ℚ)*(al3 2 c.m c.s E-al3 2 c.m c.s (E-1)):=by
   rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,wx E,wx (E-1),<- mul_sub]
  rwa [h3] at F
 have xW: ∀ (r e:ℕ) (ws:e<=2*r) (α:ℚ),(α=0\/α=1) ->
   (c.vx:ℚ)*al3 2 c.m c.s r+(c.ua:ℚ)*α <=
   (c.unNum:ℚ)/(j:ℚ) +
   (c.vg:ℚ)*(α*(e:ℚ))+(c.vh1:ℚ)*(α*((2*r-1-e:ℕ):ℚ))+(c.vh2:ℚ)*(α*((2*r-2-e:ℕ):ℚ)) +
   (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (e):ℕ):ℚ) +
   (c.vlch1:ℚ)*((2*r-1-e-f:ℕ):ℚ) +
   (c.vlch2:ℚ)*((2*r-2-e-g:ℕ):ℚ) +
   (if 1<=f/\2<=g then (c.vrh:ℚ)*(ug0 f (2*r-1-e) g (2*r-2-e):ℚ) else 0) +
   (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg d r e:ℚ) else 0) +
   (if c.mode=2 then (c.vh11:ℚ)*((2*r-2-e:ℕ):ℚ) else 0):=by as_aux_lemma=>
  intro r e ws α uN
  have xa:(c.ua:ℚ)*α-(c.vg:ℚ)*(α*(e:ℚ)) -
    (c.vh1:ℚ)*(α*((2*r-1-e:ℕ):ℚ))-(c.vh2:ℚ)*(α*((2*r-2-e:ℕ):ℚ)) <=
    max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(e:ℚ) -
     (c.vh1:ℚ)*((2*r-1-e:ℕ):ℚ)-(c.vh2:ℚ)*((2*r-2-e:ℕ):ℚ)):=by
   rcases uN with rfl | rfl
   ·simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   ·simp only[mul_one,one_mul,le_max_right]
  by_cases yd:r<=E
  ·linarith only[xa,xt r yd e ws]
  ·have wN:E<=r:=by clear*-yd;omega
   set M:ℕ:=max (f+1) (g+2)
   have w7:c.dg+M<=2*E:=by dsimp[M,E,f,g];clear*-yt yu;omega
   set T:ℕ:=
    if e<=c.dg then e
    else if 2*r-e<=M then 2*E-(2*r-e)
    else min e (2*E-M)
   have xu:T<=2*E:=by dsimp[T];clear*-w7 wN ws;split_ifs<;>omega
   have wi:T<=e:=by dsimp[T];clear*-w7 wN ws;split_ifs<;>omega
   have I:2*E-T<=2*r-e:=by dsimp[T];clear*-w7 wN ws;split_ifs<;>omega
   set q:ℕ:=e-T
   set p:ℕ:=(2*r-e)-(2*E-T)
   have uh:p+q=2*(r-E):=by clear*-xu wi I wN ws;omega
   have wq:0<p->M<=2*E-T:=by dsimp[p,T];clear*-w7 wN ws;split_ifs<;>omega
   have xB:0<q->c.dg<=T:=by dsimp[q,T];clear*-w7 wN ws;split_ifs<;>omega
   have yD:=xt E le_rfl T xu
   have xl:max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(e:ℚ) -
      (c.vh1:ℚ)*((2*r-1-e:ℕ):ℚ)-(c.vh2:ℚ)*((2*r-2-e:ℕ):ℚ)) <=
     max (0:ℚ) ((c.ua:ℚ)-(c.vg:ℚ)*(T:ℚ) -
      (c.vh1:ℚ)*((2*E-1-T:ℕ):ℚ)-(c.vh2:ℚ)*((2*E-2-T:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:(T:ℚ)<=(e:ℚ):=by exact_mod_cast wi
    have h2:((2*E-1-T:ℕ):ℚ)<=((2*r-1-e:ℕ):ℚ):=by exact_mod_cast (by clear*-I;omega:2*E-1-T<=2*r-1-e)
    have h3:((2*E-2-T:ℕ):ℚ)<=((2*r-2-e:ℕ):ℚ):=by exact_mod_cast (by clear*-I;omega:2*E-2-T<=2*r-2-e)
    have xi:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vg:ℚ) by positivity)
    have xj:=mul_le_mul_of_nonneg_left h2 (show (0:ℚ)<=(c.vh1:ℚ) by positivity)
    have w8:=mul_le_mul_of_nonneg_left h3 (show (0:ℚ)<=(c.vh2:ℚ) by positivity)
    linarith only[xi,xj,w8]
   have xE:=fvc 2 c.m c.s E r (by dsimp[E];clear*-yt yu;omega) wN
   have w0:((r-E:ℕ):ℚ)=(p:ℚ)/2+(q:ℚ)/2:=by
    have:(p:ℚ)+(q:ℚ)=2*((r-E:ℕ):ℚ):=by exact_mod_cast uh
    linarith only[this]
   have ye:(ul8.charge c.d2 c.dg c.d1 T:ℚ)+(q:ℚ) <=
     (ul8.charge c.d2 c.dg c.d1 e:ℚ):=by
    exact_mod_cast ul8.hG1 c.d2 c.dg c.d1 T e q wi rfl xB
   have xR:((2*E-1-T-f:ℕ):ℚ)+(p:ℚ)<=((2*r-1-e-f:ℕ):ℚ):=by
    by_cases wD:p=0
    ·rw[wD,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*E) 1 T,Nat.sub_right_comm (2*r) 1 e];exact iiO _ _ f I)
    ·have wl:=wq (Nat.pos_of_ne_zero wD)
     exact_mod_cast iiM E T r e f I ((le_max_left _ _).trans wl)
   have xS:((2*E-2-T-g:ℕ):ℚ)+(p:ℚ)<=((2*r-2-e-g:ℕ):ℚ):=by
    by_cases wD:p=0
    ·rw[wD,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*E) 2 T,Nat.sub_right_comm (2*r) 2 e];exact iiP _ _ g I)
    ·have wl:=wq (Nat.pos_of_ne_zero wD)
     exact_mod_cast iiN E T r e g I ((le_max_right _ _).trans wl)
   have yb:((2*E-2-T:ℕ):ℚ)+(p:ℚ)<=((2*r-2-e:ℕ):ℚ):=by
    by_cases wD:p=0
    ·rw[wD,Nat.cast_zero,add_zero];exact_mod_cast (by rw[Nat.sub_right_comm (2*E) 2 T,Nat.sub_right_comm (2*r) 2 e];exact Nat.sub_le_sub_right I 2)
    ·have wl:=wq (Nat.pos_of_ne_zero wD)
     exact_mod_cast iiL E T r e I ((Nat.le_add_left 2 g).trans ((le_max_right _ _).trans wl))
   have xX:(if 1<=f/\2<=g then
     (c.vrh:ℚ)*(ug0 f (2*E-1-T) g (2*E-2-T):ℚ) +
     ((f:ℚ)+(g:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0) <=
     (if 1<=f/\2<=g then (c.vrh:ℚ)*(ug0 f (2*r-1-e) g (2*r-2-e):ℚ) else 0):=by
    split_ifs with hr
    ·by_cases wD:p=0
     ·have h1:2*r-1-e=2*E-1-T:=iB7 E T r e I wD
      have h2:2*r-2-e=2*E-2-T:=iB8 E T r e I wD
      rw[wD,h1,h2,Nat.cast_zero,mul_zero,add_zero]
     ·have wl:=wq (Nat.pos_of_ne_zero wD)
      have uG:ug0 f (2*E-1-T) g (2*E-2-T)+(f+g)*p <=
        ug0 f (2*r-1-e) g (2*r-2-e):=by
       unfold ug0
       have yH:f≠0:=Nat.ne_of_gt hr.1
       have yI:g≠0:=Nat.ne_of_gt (lt_of_lt_of_le (by decide) hr.2)
       simp only[yH,yI, ↓reduceIte]
       have yY:f + 1<=2*E-T:=(le_max_left _ _).trans wl
       have yZ:g + 2<=2*E-T:=(le_max_right _ _).trans wl
       have w4:f<=2*E-1-T:=by rw[Nat.sub_right_comm];exact Nat.le_sub_of_add_le yY
       have wJ:g<=2*E-2-T:=by rw[Nat.sub_right_comm];exact Nat.le_sub_of_add_le yZ
       have ud:(2*E-1-T)+p=2*r-1-e:=iiJ E T r e I ((Nat.le_add_left 1 f).trans yY)
       have uf:(2*E-2-T)+p=2*r-2-e:=iiK E T r e I ((Nat.le_add_left 2 g).trans yZ)
       have xK:f<=2*r-1-e:=ud ▸ w4.trans (Nat.le_add_right _ _)
       have w5:g<=2*r-2-e:=uf ▸ wJ.trans (Nat.le_add_right _ _)
       have uJ:f-(2*E-1-T)=0:=Nat.sub_eq_zero_of_le w4
       have uK:g-(2*E-2-T)=0:=Nat.sub_eq_zero_of_le wJ
       have uL:f-(2*r-1-e)=0:=Nat.sub_eq_zero_of_le xK
       have uM:g-(2*r-2-e)=0:=Nat.sub_eq_zero_of_le w5
       rw[uJ,uK,uL,uM,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
       have xT:f*g<=g*(2*E-1-T)+f*(2*E-2-T):=
        (Nat.mul_le_mul_left f wJ).trans (Nat.le_add_left _ _)
       have xU:f*g<=g*(2*r-1-e)+f*(2*r-2-e):=
        (Nat.mul_le_mul_left f w5).trans (Nat.le_add_left _ _)
       zify [xT,xU]
       have ue:((2*E-1-T:ℕ):ℤ)+(p:ℤ)=((2*r-1-e:ℕ):ℤ):=by exact_mod_cast ud
       have ug:((2*E-2-T:ℕ):ℤ)+(p:ℤ)=((2*r-2-e:ℕ):ℤ):=by exact_mod_cast uf
       have y2:((g:ℤ)*((2*E-1-T:ℕ):ℤ)+(f:ℤ)*((2*E-2-T:ℕ):ℤ)-(f:ℤ)*(g:ℤ)) +
         ((f:ℤ)+(g:ℤ))*(p:ℤ)=
         (g:ℤ)*((2*r-1-e:ℕ):ℤ)+(f:ℤ)*((2*r-2-e:ℕ):ℤ)-(f:ℤ)*(g:ℤ):=by
        linear_combination (g:ℤ)*ue+(f:ℤ)*ug
       linarith only[y2]
      have uj:(ug0 f (2*E-1-T) g (2*E-2-T):ℚ) +
        ((f:ℚ)+(g:ℚ))*(p:ℚ) <=
        (ug0 f (2*r-1-e) g (2*r-2-e):ℚ):=by exact_mod_cast uG
      have xV:=mul_le_mul_of_nonneg_left uj (show (0:ℚ)<=(c.vrh:ℚ) by positivity)
      linarith only[xV]
    ·exact le_rfl
   have xv:(if c.hasDStar=true then
     (c.vrf0:ℚ)*(uja c.mode c.dg d E T:ℚ) +
     ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(d:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0) <=
     (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg d r e:ℚ) else 0):=by
    split_ifs with wW
    ·have wR:d+3<=E:=by dsimp[E,d];rw[if_pos wW];clear*-wW;split_ifs<;>omega
     have h1:=flJ c.mode c.dg d E T wK (wL wW) wB wP wR
     have h2:=flJ c.mode c.dg d r e wK (wL wW) wB wP (by clear*-wN wR;omega)
     rw[h1,h2]
     have xT:d*c.dg<=2*c.dg*E+d*T:=by nlinarith only[wR]
     have xU:d*c.dg<=2*c.dg*r+d*e:=by nlinarith only[wR,wN]
     have xh:(2*c.dg*E+d*T-d*c.dg) +
       (c.dg*p+(c.dg+d)*q)=2*c.dg*r+d*e-d*c.dg:=by
      zify [xT,xU]
      have uF:(q:ℤ)=(e:ℤ)-(T:ℤ):=by clear*-wi;omega
      have ui:(p:ℤ)+(q:ℤ)=2*((r:ℤ)-(E:ℤ)):=by clear*-uh wN;omega
      linear_combination (c.dg:ℤ)*ui+(d:ℤ)*uF
     have y1:((2*c.dg*E+d*T-d*c.dg:ℕ):ℚ) +
       ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(d:ℚ))*(q:ℚ))=
       ((2*c.dg*r+d*e-d*c.dg:ℕ):ℚ):=by exact_mod_cast xh
     have xV:=congrArg ((c.vrf0:ℚ) * ·) y1
     linarith only[xV]
    ·exact le_rfl
   have yM:(0:ℚ)<=(p:ℚ)/2:=by positivity
   have yO:(0:ℚ)<=(q:ℚ)/2:=by positivity
   have ym:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have xy:(c.vx:ℚ)*(al3 2 c.m c.s E-al3 2 c.m c.s (E-1))*((r-E:ℕ):ℚ) <=
     (c.vlcg:ℚ)*(q:ℚ)+(c.vlch1:ℚ)*(p:ℚ)+(c.vlch2:ℚ)*(p:ℚ) +
     (if 1<=f/\2<=g then ((f:ℚ)+(g:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0) +
     (if c.hasDStar=true then ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(d:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*(p:ℚ) else 0):=by
    rw[w0]
    have hA:=mul_le_mul_of_nonneg_right un yM
    have hB:=mul_le_mul_of_nonneg_right uo yO
    simp only[add_mul,iB6] at hA hB
    have xL:(if c.hasDStar=true then 2*(c.dg:ℚ)*(c.vrf0:ℚ)*((p:ℚ)/2) else 0) +
      (if c.hasDStar=true then 2*((c.dg:ℚ)+(d:ℚ))*(c.vrf0:ℚ)*((q:ℚ)/2) else 0)=
      (if c.hasDStar=true then ((c.dg:ℚ)*(p:ℚ)+((c.dg:ℚ)+(d:ℚ))*(q:ℚ))*(c.vrf0:ℚ) else 0):=by
     split_ifs<;>ring
    have wX:(if 1<=f/\2<=g then 2*((f:ℚ)+(g:ℚ))*(c.vrh:ℚ)*((p:ℚ)/2) else 0)=
      (if 1<=f/\2<=g then ((f:ℚ)+(g:ℚ))*(c.vrh:ℚ)*(p:ℚ) else 0):=by
     split_ifs<;>ring
    have yg:(if c.mode=2 then 2*(c.vh11:ℚ)*((p:ℚ)/2) else 0)=
      (if c.mode=2 then (c.vh11:ℚ)*(p:ℚ) else 0):=by
     split_ifs<;>ring
    linarith only[hA,hB,xL,wX,yg]
   have xY:=mul_le_mul_of_nonneg_left xE ym
   have h1:=mul_le_mul_of_nonneg_left ye (show (0:ℚ)<=(c.vlcg:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left xR (show (0:ℚ)<=(c.vlch1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left xS (show (0:ℚ)<=(c.vlch2:ℚ) by positivity)
   have h4:(if c.mode=2 then (c.vh11:ℚ)*((2*E-2-T:ℕ):ℚ)+(c.vh11:ℚ)*(p:ℚ) else 0) <=
     (if c.mode=2 then (c.vh11:ℚ)*((2*r-2-e:ℕ):ℚ) else 0):=by
    split_ifs
    ·have:=mul_le_mul_of_nonneg_left yb (show (0:ℚ)<=(c.vh11:ℚ) by positivity);linarith only[this]
    ·exact le_rfl
   have x4 (P:Prop) [Decidable P] (a b:ℚ):
     (if P then a+b else 0)=(if P then a else 0)+(if P then b else 0):=by
    split<;>simp
   rw[x4] at h4 xX xv
   linarith only[xa,yD,xl,xY,xy,h1,h2,h3,h4,xX,xv]
 let L (x y:ℚ):ℚ:=
  (c.unNum:ℚ)/(j:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
  (c.vg:ℚ)*(y*(wY:ℚ)/(N:ℚ)) +
  (c.vh1:ℚ)*(((x-1-y)*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vh2:ℚ)*(((x-2-y)*(wY:ℚ)+2)/(N:ℚ)) +
  (c.vlcg:ℚ)*(((y-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ)) +
  (c.vlch1:ℚ)*(((x-1-y-(f:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vlch2:ℚ)*(((x-2-y-(g:ℚ))*(wY:ℚ)+2)/(N:ℚ)) +
  (if 1<=f/\2<=g then
   (c.vrh:ℚ)*((((g:ℚ)*(x-1-y)+(f:ℚ)*(x-2-y)-(f:ℚ)*(g:ℚ))*(wY:ℚ) +
    ((g:ℚ)+2*(f:ℚ)))/(N:ℚ)) else 0) +
  (if c.hasDStar=true then
   (c.vrf0:ℚ)*((((c.dg:ℚ)*(x-(d:ℚ))+(d:ℚ)*y)*(wY:ℚ))/(N:ℚ)) else 0) +
  (if c.mode=2 then (c.vh11:ℚ)*(((x-4-y)*(wY:ℚ)+1)/(N:ℚ)) else 0)
 have wQ:(c.vx:ℚ)*((∑ i:Idx,al3 2 c.m c.s (k i))/(N:ℚ))<=L v o:=by as_aux_lemma=>
  have yN: ∀ i:Idx,
    (c.vx:ℚ)*al3 2 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0) <=
    (c.unNum:ℚ)/(j:ℚ) +
    (c.vg:ℚ)*((if i∈Az then (1:ℚ) else 0)*(rr i:ℚ)) +
    (c.vh1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1-rr i:ℕ):ℚ)) +
    (c.vh2:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-2-rr i:ℕ):ℚ)) +
    (c.vlcg:ℚ)*((ul8.charge c.d2 c.dg c.d1 (rr i):ℕ):ℚ) +
    (c.vlch1:ℚ)*((2*k i-1-rr i-f:ℕ):ℚ) +
    (c.vlch2:ℚ)*((2*k i-2-rr i-g:ℕ):ℚ) +
    (if 1<=f/\2<=g then (c.vrh:ℚ)*(ug0 f (2*k i-1-rr i) g (2*k i-2-rr i):ℚ) else 0) +
    (if c.hasDStar=true then (c.vrf0:ℚ)*(uja c.mode c.dg d (k i) (rr i):ℚ) else 0) +
    (if c.mode=2 then (c.vh11:ℚ)*((2*k i-2-rr i:ℕ):ℚ) else 0):=
   fun i=>xW (k i) (rr i) (yi i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have x2:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>yN i
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,xx] at x2
  have xF:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by simp[Finset.sum_ite_mem]
  have ya:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*(rr i:ℚ))= ∑ i∈Az,(rr i:ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have xO:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1-rr i:ℕ):ℚ))=
    ∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have xP:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-2-rr i:ℕ):ℚ))=
    ∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[xF,ya,xO,xP] at x2
  have yX:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast us
  have yP:(∑ i:Idx,if 1<=f/\2<=g then
     (c.vrh:ℚ)*(ug0 f (2*k i-1-rr i) g (2*k i-2-rr i):ℚ) else 0) <=
    (if 1<=f/\2<=g then (c.vrh:ℚ)*(((g:ℚ)*(v-1-o)+(f:ℚ)*(v-2-o) -
     (f:ℚ)*(g:ℚ))*(wY:ℚ)+((g:ℚ)+2*(f:ℚ))) else 0):=by
   split_ifs with hr
   ·rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (uH hr) (by positivity)
   ·simp
  have yh:(∑ i:Idx,if c.hasDStar=true then
     (c.vrf0:ℚ)*(uja c.mode c.dg d (k i) (rr i):ℚ) else 0) <=
    (if c.hasDStar=true then (c.vrf0:ℚ)*(((c.dg:ℚ)*(v-(d:ℚ))+(d:ℚ)*o)*(wY:ℚ)) else 0):=by
   split_ifs with wW
   ·rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (uk wW) (by positivity)
   ·simp
  have yc:(∑ i:Idx,if c.mode=2 then (c.vh11:ℚ)*((2*k i-2-rr i:ℕ):ℚ) else 0) <=
    (if c.mode=2 then (c.vh11:ℚ)*((v-4-o)*(wY:ℚ)+1) else 0):=by
   split_ifs with xj
   ·rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (y4 xj) (by positivity)
   ·simp
  have yG:(c.vx:ℚ)*(∑ i:Idx,al3 2 c.m c.s (k i))<=(N:ℚ)*L v o:=by
   have ut:(N:ℚ)*L v o=
     (N:ℚ)*((c.unNum:ℚ)/(j:ℚ))-(c.ua:ℚ)*(A:ℚ) +
     (c.vg:ℚ)*(o*(wY:ℚ)) +
     (c.vh1:ℚ)*((v-1-o)*(wY:ℚ)+1) +
     (c.vh2:ℚ)*((v-2-o)*(wY:ℚ)+2) +
     (c.vlcg:ℚ)*((o-(c.dg:ℚ))*(wY:ℚ)) +
     (c.vlch1:ℚ)*((v-1-o-(f:ℚ))*(wY:ℚ)+1) +
     (c.vlch2:ℚ)*((v-2-o-(g:ℚ))*(wY:ℚ)+2) +
     (if 1<=f/\2<=g then
      (c.vrh:ℚ)*(((g:ℚ)*(v-1-o)+(f:ℚ)*(v-2-o)-(f:ℚ)*(g:ℚ))*(wY:ℚ) +
       ((g:ℚ)+2*(f:ℚ))) else 0) +
     (if c.hasDStar=true then
      (c.vrf0:ℚ)*(((c.dg:ℚ)*(v-(d:ℚ))+(d:ℚ)*o)*(wY:ℚ)) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*((v-4-o)*(wY:ℚ)+1) else 0):=by
    have uD: ∀ a b:ℚ,(N:ℚ)*(a*(b/(N:ℚ)))=a*b:=fun a b=>by
     rw[<- mul_assoc,mul_comm (N:ℚ) a,mul_assoc,mul_div_cancel₀ _ xH.ne']
    dsimp only[L];simp only[mul_add,mul_sub,mul_ite,mul_zero,uD]
   rw[ut]
   have ha:=mul_le_mul_of_nonneg_left yX (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have h1:=mul_le_mul_of_nonneg_left hg (show (0:ℚ)<=(c.vg:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left uB (show (0:ℚ)<=(c.vh1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left uC (show (0:ℚ)<=(c.vh2:ℚ) by positivity)
   have h4:=mul_le_mul_of_nonneg_left y7 (show (0:ℚ)<=(c.vlcg:ℚ) by positivity)
   have h5:=mul_le_mul_of_nonneg_left yJ (show (0:ℚ)<=(c.vlch1:ℚ) by positivity)
   have h6:=mul_le_mul_of_nonneg_left yK (show (0:ℚ)<=(c.vlch2:ℚ) by positivity)
   linarith only[x2,ha,h1,h2,h3,h4,h5,h6,yP,yh,yc]
  rw[<- mul_div_assoc,div_le_iff₀' xH]
  exact yG
 have wg: ∀ (G l wk U:ℕ) (xc:0<l) (ys:0<U),
   cLa c G l wk U=true ->
   (c.m=0->L ((G:ℚ)/(l:ℚ)) ((wk:ℚ)/(U:ℚ))<0) /\
   (0<c.m->L ((G:ℚ)/(l:ℚ)) ((wk:ℚ)/(U:ℚ)) -
     (c.vx:ℚ)*aqM 2 c.m c.s ((G:ℚ)/(l:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by as_aux_lemma=>
  intro G l wk U xc ys xA
  have wE:(0:ℚ)<(l:ℚ):=by exact_mod_cast xc
  have xe:(0:ℚ)<(U:ℚ):=by exact_mod_cast ys
  unfold cLa at xA;dsimp only at xA
  set cZ:ℤ:=(G:ℤ)*(U:ℤ)
  set wt:ℤ:=(wk:ℤ)*(l:ℤ)
  set uZ:ℤ:=(l:ℤ)*(U:ℤ)
  set wz:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*uZ +
   (c.vg:ℤ)*(wt*(wY:ℤ)) +
   (c.vh1:ℤ)*((cZ-uZ-wt)*(wY:ℤ)+uZ) +
   (c.vh2:ℤ)*((cZ-2*uZ-wt)*(wY:ℤ)+2*uZ) +
   (c.vlcg:ℤ)*((wt-(c.dg:ℤ)*uZ)*(wY:ℤ)) +
   (c.vlch1:ℤ)*((cZ-(1+(f:ℤ))*uZ-wt)*(wY:ℤ)+uZ) +
   (c.vlch2:ℤ)*((cZ-(2+(g:ℤ))*uZ-wt)*(wY:ℤ)+2*uZ) +
   (if 1<=f/\2<=g then
    (c.vrh:ℤ)*(((g:ℤ)*(cZ-uZ-wt)+(f:ℤ)*(cZ-2*uZ-wt) -
     (f:ℤ)*(g:ℤ)*uZ)*(wY:ℤ)+((g:ℤ)+2*(f:ℤ))*uZ) else 0) +
   (if c.hasDStar=true then
    (c.vrf0:ℤ)*(((c.dg:ℤ)*(cZ-(d:ℤ)*uZ)+(d:ℤ)*wt)*(wY:ℤ)) else 0) +
   (if c.mode=2 then (c.vh11:ℤ)*((cZ-4*uZ-wt)*(wY:ℤ)+uZ) else 0)
  have yj:(uZ:ℚ)=(l:ℚ)*(U:ℚ):=by dsimp[uZ];push_cast;ring
  have xG:L ((G:ℚ)/(l:ℚ)) ((wk:ℚ)/(U:ℚ))=
    ((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(wz:ℚ)*(j:ℚ))/((N:ℚ)*(j:ℚ)*(uZ:ℚ)):=by as_aux_lemma=>
   have w1:(0:ℚ)<(uZ:ℚ):=by rw[yj];positivity
   have xw:(uZ:ℚ)≠0:=w1.ne'
   have yE:(G:ℚ)/(l:ℚ)=(cZ:ℚ)/(uZ:ℚ):=by
    dsimp only[cZ,uZ];push_cast;field_simp[wE.ne',xe.ne']
   have ww:(wk:ℚ)/(U:ℚ)=(wt:ℚ)/(uZ:ℚ):=by
    dsimp only[wt,uZ];push_cast;field_simp[wE.ne',xe.ne']
   rw[yE,ww,eq_div_iff (by positivity)]
   set cQ:ℚ:=(cZ:ℚ);set R:ℚ:=(wt:ℚ);set K:ℚ:=(uZ:ℚ)
   have xd:(cQ/K)*K=cQ:=div_mul_cancel₀ cQ xw
   have wv:(R/K)*K=R:=div_mul_cancel₀ R xw
   have wM: ∀ a b:ℚ,(a*(b/(N:ℚ)))*((N:ℚ)*(j:ℚ)*K)=(a*(b*K))*(j:ℚ):=fun a b=>by
    rw[mul_assoc a,mul_assoc (N:ℚ),<- mul_assoc (b/(N:ℚ)) (N:ℚ),div_mul_cancel₀ b xH.ne'];ring
   have h0:((c.unNum:ℚ)/(j:ℚ))*((N:ℚ)*(j:ℚ)*K)=(c.unNum:ℚ)*(N:ℚ)*K:=by
    rw[mul_comm (N:ℚ),mul_assoc (j:ℚ),<- mul_assoc _ (j:ℚ),div_mul_cancel₀ _ wc.ne'];ring
   have ha:((c.ua:ℚ)*((A:ℚ)/(N:ℚ)))*((N:ℚ)*(j:ℚ)*K)=((c.ua:ℚ)*(A:ℚ)*K)*(j:ℚ):=by
    rw[wM];ring
   have h1:(R/K*(wY:ℚ))*K=R*(wY:ℚ):=by rw[mul_right_comm,wv]
   have h2:((cQ/K-1-R/K)*(wY:ℚ)+1)*K=(cQ-K-R)*(wY:ℚ)+K:=by linear_combination (wY:ℚ)*xd-(wY:ℚ)*wv
   have h3:((cQ/K-2-R/K)*(wY:ℚ)+2)*K=(cQ-2*K-R)*(wY:ℚ)+2*K:=by linear_combination (wY:ℚ)*xd-(wY:ℚ)*wv
   have h4:((R/K-(c.dg:ℚ))*(wY:ℚ))*K=(R-(c.dg:ℚ)*K)*(wY:ℚ):=by linear_combination (wY:ℚ)*wv
   have h5:((cQ/K-1-R/K-(f:ℚ))*(wY:ℚ)+1)*K=(cQ-(1+(f:ℚ))*K-R)*(wY:ℚ)+K:=by linear_combination (wY:ℚ)*xd-(wY:ℚ)*wv
   have h6:((cQ/K-2-R/K-(g:ℚ))*(wY:ℚ)+2)*K=(cQ-(2+(g:ℚ))*K-R)*(wY:ℚ)+2*K:=by linear_combination (wY:ℚ)*xd-(wY:ℚ)*wv
   have h7:(((g:ℚ)*(cQ/K-1-R/K)+(f:ℚ)*(cQ/K-2-R/K)-(f:ℚ)*(g:ℚ))*(wY:ℚ)+((g:ℚ)+2*(f:ℚ)))*K=
     ((g:ℚ)*(cQ-K-R)+(f:ℚ)*(cQ-2*K-R)-(f:ℚ)*(g:ℚ)*K)*(wY:ℚ)+((g:ℚ)+2*(f:ℚ))*K:=by
    linear_combination ((g:ℚ)+(f:ℚ))*(wY:ℚ)*xd-((g:ℚ)+(f:ℚ))*(wY:ℚ)*wv
   have h8:(((c.dg:ℚ)*(cQ/K-(d:ℚ))+(d:ℚ)*(R/K))*(wY:ℚ))*K=
     ((c.dg:ℚ)*(cQ-(d:ℚ)*K)+(d:ℚ)*R)*(wY:ℚ):=by
    linear_combination (c.dg:ℚ)*(wY:ℚ)*xd+(d:ℚ)*(wY:ℚ)*wv
   have h9:((cQ/K-4-R/K)*(wY:ℚ)+1)*K=(cQ-4*K-R)*(wY:ℚ)+K:=by linear_combination (wY:ℚ)*xd-(wY:ℚ)*wv
   have yL:(wz:ℚ)=
     -(c.ua:ℚ)*(A:ℚ)*K +
     (c.vg:ℚ)*(R*(wY:ℚ)) +
     (c.vh1:ℚ)*((cQ-K-R)*(wY:ℚ)+K) +
     (c.vh2:ℚ)*((cQ-2*K-R)*(wY:ℚ)+2*K) +
     (c.vlcg:ℚ)*((R-(c.dg:ℚ)*K)*(wY:ℚ)) +
     (c.vlch1:ℚ)*((cQ-(1+(f:ℚ))*K-R)*(wY:ℚ)+K) +
     (c.vlch2:ℚ)*((cQ-(2+(g:ℚ))*K-R)*(wY:ℚ)+2*K) +
     (if 1<=f/\2<=g then
      (c.vrh:ℚ)*(((g:ℚ)*(cQ-K-R)+(f:ℚ)*(cQ-2*K-R) -
       (f:ℚ)*(g:ℚ)*K)*(wY:ℚ)+((g:ℚ)+2*(f:ℚ))*K) else 0) +
     (if c.hasDStar=true then
      (c.vrf0:ℚ)*(((c.dg:ℚ)*(cQ-(d:ℚ)*K)+(d:ℚ)*R)*(wY:ℚ)) else 0) +
     (if c.mode=2 then (c.vh11:ℚ)*((cQ-4*K-R)*(wY:ℚ)+K) else 0):=by
    dsimp only[wz,cQ,R,K];simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,
     Int.cast_natCast,Int.cast_ofNat,Int.cast_one,Int.cast_ite,Int.cast_zero]
   dsimp only[L]
   rw[yL]
   have wy: ∀ x y:ℚ,(x+y)*((N:ℚ)*(j:ℚ)*K)=
     x*((N:ℚ)*(j:ℚ)*K)+y*((N:ℚ)*(j:ℚ)*K):=fun _ _=>add_mul _ _ _
   have yR: ∀ x y:ℚ,(x-y)*((N:ℚ)*(j:ℚ)*K)=
     x*((N:ℚ)*(j:ℚ)*K)-y*((N:ℚ)*(j:ℚ)*K):=fun _ _=>sub_mul _ _ _
   have xp: ∀ (P:Prop) [Decidable P] (x:ℚ),
     (if P then x else 0)*((N:ℚ)*(j:ℚ)*K)=
     if P then x*((N:ℚ)*(j:ℚ)*K) else 0:=fun P _ x=>by rw[ite_mul,zero_mul]
   have J: ∀ x y:ℚ,(x+y)*(j:ℚ)=x*(j:ℚ)+y*(j:ℚ):=fun _ _=>add_mul _ _ _
   have wZ: ∀ (P:Prop) [Decidable P] (x:ℚ),
     (if P then x else 0)*(j:ℚ)=if P then x*(j:ℚ) else 0:=fun P _ x=>by rw[ite_mul,zero_mul]
   conv_lhs=>
    rw[wy,wy,wy,wy,wy,wy,wy,wy,wy,yR]
    rw[xp,xp,xp]
    rw[h0,ha,wM,wM,wM,wM,wM,wM,wM,wM,wM]
    rw[h1,h2,h3,h4,h5,h6,h7,h8,h9]
   conv_rhs=>
    rw[J,J,J,J,J,J,J,J,J]
    rw[wZ,wZ,wZ]
   simp only[neg_mul,sub_eq_add_neg,add_assoc]
  constructor
  ·intro wr
   have wG:(c.m== 0)=true:=beq_iff_eq.mpr wr
   rw[if_pos wG] at xA
   have hZ:c.unNum*(N:ℤ)*uZ+wz<0:=by
    have h':=decide_eq_true_eq.mp xA
    simpa [wz,cZ,wt,uZ,f,g,d,decide_eq_true_eq,beq_iff_eq] using h'
   have xi:(j:ℚ)=1:=by rw[Q];simp[wG]
   rw[xG,xi,mul_one,mul_one]
   have w1:(0:ℚ)<(uZ:ℚ):=by rw[yj];positivity
   exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
  ·intro wa
   have wG:(c.m== 0)=false:=beq_false_of_ne (Nat.ne_of_gt wa)
   rw[if_neg (by simp[wG])] at xA
   have uq:0<c.δDen:=by by_contra h;simp[Nat.ne_of_gt wa,show c.δDen=0 by omega] at h6
   have yU:(0:ℚ)<(c.δDen:ℚ):=by exact_mod_cast uq
   have hZ:=decide_eq_true_eq.mp xA
   have hv:=fwL 2 c.m c.s wa G l (by exact_mod_cast xc)
   simp only[Int.cast_natCast] at hv
   have wC:(j:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by rw[Q];simp[wG]
   have yl:(bO8 c.m l:ℚ)=(N:ℚ)*(j:ℚ)*(8*(wY:ℚ)*(l:ℚ))*(l:ℚ):=by
    unfold bO8;rw[wC];push_cast;ring
   have w1:(0:ℚ)<(uZ:ℚ):=by rw[yj];positivity
   have x1:L ((G:ℚ)/(l:ℚ)) ((wk:ℚ)/(U:ℚ)) -
      (c.vx:ℚ)*aqM 2 c.m c.s ((G:ℚ)/(l:ℚ))=
     (((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(wz:ℚ)*(j:ℚ))*(8*(wY:ℚ)*(l:ℚ)) -
      (c.vx:ℚ)*(aS1 2 c.m c.s G l:ℚ)*(U:ℚ)) /
     ((N:ℚ)*(j:ℚ)*(8*(wY:ℚ)*(l:ℚ))*(uZ:ℚ)):=by
    rw[xG,<- hv,yl]
    exact imR _ _ _ _ _ (8*(wY:ℚ)) _ _ _ _ xH.ne' wc.ne' wE.ne' xe.ne' (mul_ne_zero (by norm_num) w9.ne') yj
   rw[x1]
   have yC:(0:ℚ)<(N:ℚ)*(j:ℚ)*(8*(wY:ℚ)*(l:ℚ))*(uZ:ℚ):=
    mul_pos (mul_pos (mul_pos xH wc) (mul_pos (mul_pos (by norm_num) w9) wE)) w1
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))=-((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ yC yU]
   have uu:((c.unNum*(N:ℤ)*uZ+wz*j)*(8*(wY:ℤ)*(l:ℤ)) -
     (c.vx:ℤ)*aS1 2 c.m c.s G l*(U:ℤ))*(c.δDen:ℤ) <
     -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*j*(8*(wY:ℤ)*(l:ℤ))*uZ)):=by
    rw[Q]
    simpa [wz,cZ,wt,uZ,f,g,d,wG,decide_eq_true_eq,beq_iff_eq] using hZ
   have hQ:(((c.unNum:ℚ)*(N:ℚ)*(uZ:ℚ)+(wz:ℚ)*(j:ℚ))*(8*(wY:ℚ)*(l:ℚ)) -
     (c.vx:ℚ)*(aS1 2 c.m c.s G l:ℚ)*(U:ℚ))*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(j:ℚ)*(8*(wY:ℚ)*(l:ℚ))*(uZ:ℚ))):=by
    exact_mod_cast uu
   rw[neg_mul];exact hQ
 set S:ℕ:=max (2+g) (1+f)
 set wb:ℚ:=(c.cLoNum:ℚ)/(c.cLoDen:ℚ)
 set wd:ℚ:=(c.cHiNum:ℚ)/(c.cHiDen:ℚ)
 set O:=fun(x:ℚ)=>max (c.dg:ℚ) (x-(S:ℚ)+2/(wY:ℚ))
 have wF: ∀ (G l:ℕ) (xc:0<l),
   let yx:=wY*l
   let ur:=wY*G+2*l
   let uO:=(c.dg+S)*yx
   let pr:ℕ×ℕ:=if ur<=uO then (c.dg,1) else (ur-S*yx,yx)
   0<pr.2/\(pr.1:ℚ)/(pr.2:ℚ)=O ((G:ℚ)/(l:ℚ)):=by as_aux_lemma=>
  intro G l xc
  dsimp only[O]
  have wE:(0:ℚ)<(l:ℚ):=by exact_mod_cast xc
  have xz:0<wY*l:=Nat.mul_pos (by norm_num[wY]) xc
  split_ifs with yf
  ·refine⟨by norm_num, ?_⟩
   rw[Nat.cast_one,div_one]
   symm;apply max_eq_left
   have hQ:(wY:ℚ)*(G:ℚ)+2*(l:ℚ)<=((c.dg:ℚ)+(S:ℚ))*((wY:ℚ)*(l:ℚ)):=by
    exact_mod_cast yf
   have h1:(G:ℚ)/(l:ℚ)-(S:ℚ)+2/(wY:ℚ)=
     ((wY:ℚ)*(G:ℚ)+2*(l:ℚ)-(S:ℚ)*((wY:ℚ)*(l:ℚ)))/((wY:ℚ)*(l:ℚ)):=by
    field_simp[wE.ne',w9.ne'];ring
   rw[h1,div_le_iff₀ (by positivity)];linarith only[hQ]
  ·refine⟨xz, ?_⟩
   have xM:(c.dg+S)*(wY*l)<wY*G+2*l:=Nat.lt_of_not_ge yf
   have up:S*(wY*l)<=wY*G+2*l:=
    (Nat.mul_le_mul_right (wY*l) (Nat.le_add_left S c.dg)).trans xM.le
   have hQ:((c.dg:ℚ)+(S:ℚ))*((wY:ℚ)*(l:ℚ))<(wY:ℚ)*(G:ℚ)+2*(l:ℚ):=by
    exact_mod_cast xM
   have h1:((wY*G+2*l-S*(wY*l):ℕ):ℚ)/((wY*l:ℕ):ℚ)=
     (G:ℚ)/(l:ℚ)-(S:ℚ)+2/(wY:ℚ):=by
    rw[Nat.cast_sub up];push_cast;field_simp[wE.ne',w9.ne'];ring
   rw[h1];symm;apply max_eq_right
   have h2:(G:ℚ)/(l:ℚ)-(S:ℚ)+2/(wY:ℚ)=
     ((wY:ℚ)*(G:ℚ)+2*(l:ℚ)-(S:ℚ)*((wY:ℚ)*(l:ℚ)))/((wY:ℚ)*(l:ℚ)):=by
    field_simp[wE.ne',w9.ne'];ring
   rw[h2,le_div_iff₀ (by positivity)];linarith only[hQ]
 have xo:=wF c.cLoNum c.cLoDen wI
 have xn:=wF c.cHiNum c.cHiDen wH
 have xb:c.m=0\/0<c.δDen:=by
  by_cases wr:c.m=0
  ·exact Or.inl wr
  ·refine Or.inr ?_;by_contra h;simp[wr,show c.δDen=0 by omega] at h6
 have⟨hep0,hep1⟩:=fE3 c c.cLoNum c.cLoDen _ _ wI xo.1 xb xg
 have⟨hep2,hep3⟩:=fE3 c c.cHiNum c.cHiDen _ _ wH xn.1 xb xf
 have yy:=wg c.cLoNum c.cLoDen c.dg 1 wI (by norm_num) hep0
 have yz:=wg c.cLoNum c.cLoDen _ _ wI xo.1 hep1
 have yA:=wg c.cHiNum c.cHiDen c.dg 1 wH (by norm_num) hep2
 have yB:=wg c.cHiNum c.cHiDen _ _ wH xn.1 hep3
 rw[Nat.cast_one,div_one] at yy yA
 rw[xo.2] at yz
 rw[xn.2] at yB
 set t:ℚ:=(v-wb)/(wd-wb)
 have xC:0<=t:=div_nonneg (sub_nonneg.mpr y8) (sub_pos.mpr wV).le
 have xD:t<=1:=(div_le_one (sub_pos.mpr wV)).mpr (sub_le_sub_right y6 _)
 have we:v=(1-t)*wb+t*wd:=by
  have w6:wd-wb≠0:=(sub_pos.mpr wV).ne'
  dsimp only[t];field_simp[w6];ring
 have wp:o<=(1-t)*O wb+t*O wd:=by as_aux_lemma=>
  refine x8.trans ?_
  apply max_le
  ·have h1:(c.dg:ℚ)<=O wb:=le_max_left _ _
   have h2:(c.dg:ℚ)<=O wd:=le_max_left _ _
   have xi:=mul_le_mul_of_nonneg_left h1 (by linarith only[xD]:(0:ℚ)<=1-t)
   have xj:=mul_le_mul_of_nonneg_left h2 xC
   linarith only[xi,xj]
  ·have h1:wb-(S:ℚ)+2/(wY:ℚ)<=O wb:=le_max_right _ _
   have h2:wd-(S:ℚ)+2/(wY:ℚ)<=O wd:=le_max_right _ _
   have xi:=mul_le_mul_of_nonneg_left h1 (by linarith only[xD]:(0:ℚ)<=1-t)
   have xj:=mul_le_mul_of_nonneg_left h2 xC
   rw[we];linarith only[xi,xj]
 have wn: ∀ C w D z s:ℚ,L ((1-s)*C+s*D) ((1-s)*w+s*z)=
   (1-s)*L C w+s*L D z:=by as_aux_lemma=>
  intro C w D z s
  have x9: ∀ a:ℚ,a=(1-s)*a+s*a:=fun a=>by ring
  have wu: ∀ V W b₁ b₂:ℚ,((1-s)*V+s*W)+((1-s)*b₁+s*b₂)=
    (1-s)*(V+b₁)+s*(W+b₂):=fun _ _ _ _=>by ring
  have wA: ∀ V W k:ℚ,((1-s)*V+s*W)+k=(1-s)*(V+k)+s*(W+k):=
   fun _ _ _=>by ring
  have wh: ∀ k V W:ℚ,k*((1-s)*V+s*W)=(1-s)*(k*V)+s*(k*W):=
   fun _ _ _=>by ring
  have J: ∀ k V W:ℚ,((1-s)*V+s*W)*k=(1-s)*(V*k)+s*(W*k):=
   fun _ _ _=>by ring
  have F: ∀ k V W:ℚ,((1-s)*V+s*W)/k=(1-s)*(V/k)+s*(W/k):=
   fun _ _ _=>by ring
  have xQ: ∀ (P:Prop) [Decidable P] (V W:ℚ),
    (if P then (1-s)*V+s*W else 0)=(1-s)*(if P then V else 0)+s*(if P then W else 0):=by
   intro P _ V W;split_ifs<;>ring
  have t0:(c.unNum:ℚ)/(j:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))=
    (1-s)*((c.unNum:ℚ)/(j:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))) +
    s*((c.unNum:ℚ)/(j:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ))):=x9 _
  have t1:((1-s)*w+s*z)*(wY:ℚ)/(N:ℚ)=
    (1-s)*(w*(wY:ℚ)/(N:ℚ))+s*(z*(wY:ℚ)/(N:ℚ)):=by rw[J,F]
  have t2:(((1-s)*C+s*D-1-((1-s)*w+s*z))*(wY:ℚ)+1)/(N:ℚ)=
    (1-s)*(((C-1-w)*(wY:ℚ)+1)/(N:ℚ))+s*(((D-1-z)*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*C+s*D-1-((1-s)*w+s*z)=(1-s)*(C-1-w)+s*(D-1-z) by ring,
    J,wA,F]
  have t3:(((1-s)*C+s*D-2-((1-s)*w+s*z))*(wY:ℚ)+2)/(N:ℚ)=
    (1-s)*(((C-2-w)*(wY:ℚ)+2)/(N:ℚ))+s*(((D-2-z)*(wY:ℚ)+2)/(N:ℚ)):=by
   rw[show (1-s)*C+s*D-2-((1-s)*w+s*z)=(1-s)*(C-2-w)+s*(D-2-z) by ring,
    J,wA,F]
  have t4:(((1-s)*w+s*z-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ)=
    (1-s)*(((w-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ))+s*(((z-(c.dg:ℚ))*(wY:ℚ))/(N:ℚ)):=by
   rw[show (1-s)*w+s*z-(c.dg:ℚ)=(1-s)*(w-(c.dg:ℚ))+s*(z-(c.dg:ℚ)) by ring,J,F]
  have t5:(((1-s)*C+s*D-1-((1-s)*w+s*z)-(f:ℚ))*(wY:ℚ)+1)/(N:ℚ)=
    (1-s)*(((C-1-w-(f:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
    s*(((D-1-z-(f:ℚ))*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*C+s*D-1-((1-s)*w+s*z)-(f:ℚ)=
     (1-s)*(C-1-w-(f:ℚ))+s*(D-1-z-(f:ℚ)) by ring,J,wA,F]
  have t6:(((1-s)*C+s*D-2-((1-s)*w+s*z)-(g:ℚ))*(wY:ℚ)+2)/(N:ℚ)=
    (1-s)*(((C-2-w-(g:ℚ))*(wY:ℚ)+2)/(N:ℚ)) +
    s*(((D-2-z-(g:ℚ))*(wY:ℚ)+2)/(N:ℚ)):=by
   rw[show (1-s)*C+s*D-2-((1-s)*w+s*z)-(g:ℚ)=
     (1-s)*(C-2-w-(g:ℚ))+s*(D-2-z-(g:ℚ)) by ring,J,wA,F]
  have t7:((((g:ℚ)*((1-s)*C+s*D-1-((1-s)*w+s*z)) +
     (f:ℚ)*((1-s)*C+s*D-2-((1-s)*w+s*z))-(f:ℚ)*(g:ℚ))*(wY:ℚ) +
     ((g:ℚ)+2*(f:ℚ)))/(N:ℚ))=
    (1-s)*((((g:ℚ)*(C-1-w)+(f:ℚ)*(C-2-w)-(f:ℚ)*(g:ℚ))*(wY:ℚ) +
     ((g:ℚ)+2*(f:ℚ)))/(N:ℚ)) +
    s*((((g:ℚ)*(D-1-z)+(f:ℚ)*(D-2-z)-(f:ℚ)*(g:ℚ))*(wY:ℚ) +
     ((g:ℚ)+2*(f:ℚ)))/(N:ℚ)):=by
   rw[show (g:ℚ)*((1-s)*C+s*D-1-((1-s)*w+s*z)) +
      (f:ℚ)*((1-s)*C+s*D-2-((1-s)*w+s*z))-(f:ℚ)*(g:ℚ)=
     (1-s)*((g:ℚ)*(C-1-w)+(f:ℚ)*(C-2-w)-(f:ℚ)*(g:ℚ)) +
     s*((g:ℚ)*(D-1-z)+(f:ℚ)*(D-2-z)-(f:ℚ)*(g:ℚ)) by ring,
    J,wA,F]
  have t8:((((c.dg:ℚ)*((1-s)*C+s*D-(d:ℚ)) +
     (d:ℚ)*((1-s)*w+s*z))*(wY:ℚ))/(N:ℚ))=
    (1-s)*((((c.dg:ℚ)*(C-(d:ℚ))+(d:ℚ)*w)*(wY:ℚ))/(N:ℚ)) +
    s*((((c.dg:ℚ)*(D-(d:ℚ))+(d:ℚ)*z)*(wY:ℚ))/(N:ℚ)):=by
   rw[show (c.dg:ℚ)*((1-s)*C+s*D-(d:ℚ))+(d:ℚ)*((1-s)*w+s*z)=
     (1-s)*((c.dg:ℚ)*(C-(d:ℚ))+(d:ℚ)*w) +
     s*((c.dg:ℚ)*(D-(d:ℚ))+(d:ℚ)*z) by ring,J,F]
  have t9:(((1-s)*C+s*D-4-((1-s)*w+s*z))*(wY:ℚ)+1)/(N:ℚ)=
    (1-s)*(((C-4-w)*(wY:ℚ)+1)/(N:ℚ))+s*(((D-4-z)*(wY:ℚ)+1)/(N:ℚ)):=by
   rw[show (1-s)*C+s*D-4-((1-s)*w+s*z)=(1-s)*(C-4-w)+s*(D-4-z) by ring,
    J,wA,F]
  dsimp only[L]
  conv_lhs=>
   rw[t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
   rw[wh,wh,wh,wh,wh,wh,wh,wh,wh]
   rw[xQ,xQ,xQ]
   rw[wu,wu,wu,wu,wu,wu,wu,wu,wu]
 have w3: ∀ B:ℚ,
   L wb (c.dg:ℚ)<B->L wb (O wb)<B ->
   L wd (c.dg:ℚ)<B->L wd (O wd)<B ->
   L v o<B:=by as_aux_lemma=>
  intro B uw ux uy uz
  have wU:L v ((1-t)*O wb+t*O wd)<B:=by
   rw[we,wn];exact u0C xC xD ux uz
  have wS:L v (c.dg:ℚ)<B:=by
   have:(c.dg:ℚ)=(1-t)*(c.dg:ℚ)+t*(c.dg:ℚ):=by ring
   rw[we,this,wn];exact u0C xC xD uw uy
  set wm:ℚ:=(1-t)*O wb+t*O wd
  by_cases xh:(c.dg:ℚ)=wm
  ·have ww:o=(c.dg:ℚ):=le_antisymm (wp.trans xh.ge) wo
   rwa [ww]
  ·have wO:(c.dg:ℚ)<wm:=lt_of_le_of_ne (wo.trans wp) xh
   set u:ℚ:=(o-(c.dg:ℚ))/(wm-(c.dg:ℚ))
   have yS:0<=u:=div_nonneg (sub_nonneg.mpr wo) (sub_pos.mpr wO).le
   have yT:u<=1:=(div_le_one (sub_pos.mpr wO)).mpr (sub_le_sub_right wp _)
   have xs:o=(1-u)*(c.dg:ℚ)+u*wm:=by
    have w6:wm-(c.dg:ℚ)≠0:=(sub_pos.mpr wO).ne'
    dsimp only[u];field_simp[w6];ring
   have xr:v=(1-u)*v+u*v:=by ring
   rw[xr,xs,wn];exact u0C yS yT wS wU
 constructor
 ·intro wr
  have x3:c.vx=0:=by by_contra xm;simp[wr,xm] at h5
  have wT:L v o<0:=w3 0 (yy.1 wr) (yz.1 wr) (yA.1 wr) (yB.1 wr)
  have yW:(0:ℚ)<=L v o:=by simpa [x3] using wQ
  exact(not_lt_of_ge yW) wT
 ·intro wa
  have wG:(c.m== 0)=false:=beq_false_of_ne (Nat.ne_of_gt wa)
  have yn:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt wa,show c.vx=0 by clear*-h;omega] at h6
  have yw:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast yn
  have um:=u9G 2 c.m c.s wa y8 y6 wV
  set yq:ℚ:=aqM 2 c.m c.s wb
  set yp:ℚ:=aqM 2 c.m c.s wd
  set B:ℚ:= -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))
  have wU:L v ((1-t)*O wb+t*O wd)-(c.vx:ℚ)*((1-t)*yq+t*yp)<B:=by as_aux_lemma=>
   rw[we,wn]
   have xJ:=u0C xC xD (yz.2 wa) (yB.2 wa)
   linarith only[xJ]
  have wS:L v (c.dg:ℚ)-(c.vx:ℚ)*((1-t)*yq+t*yp)<B:=by as_aux_lemma=>
   have:(c.dg:ℚ)=(1-t)*(c.dg:ℚ)+t*(c.dg:ℚ):=by ring
   rw[we,this,wn]
   have xJ:=u0C xC xD (yy.2 wa) (yA.2 wa)
   linarith only[xJ]
  have wT:L v o-(c.vx:ℚ)*((1-t)*yq+t*yp)<B:=by as_aux_lemma=>
   set wm:ℚ:=(1-t)*O wb+t*O wd
   by_cases xh:(c.dg:ℚ)=wm
   ·have ww:o=(c.dg:ℚ):=le_antisymm (wp.trans xh.ge) wo
    rwa [ww]
   ·have wO:(c.dg:ℚ)<wm:=lt_of_le_of_ne (wo.trans wp) xh
    set u:ℚ:=(o-(c.dg:ℚ))/(wm-(c.dg:ℚ))
    have yS:0<=u:=div_nonneg (sub_nonneg.mpr wo) (sub_pos.mpr wO).le
    have yT:u<=1:=(div_le_one (sub_pos.mpr wO)).mpr (sub_le_sub_right wp _)
    have xs:o=(1-u)*(c.dg:ℚ)+u*wm:=by
     have w6:wm-(c.dg:ℚ)≠0:=(sub_pos.mpr wO).ne'
     dsimp only[u];field_simp[w6];ring
    have xr:v=(1-u)*v+u*v:=by ring
    rw[xr,xs,wn]
    have xJ:=u0C yS yT wS wU
    linarith only[xJ]
  rw[if_neg (by simp[wG])] at yr
  refine⟨?_,yr⟩
  have h1:(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) <
    (c.vx:ℚ)*(aqM 2 c.m c.s v-(∑ i:Idx,al3 2 c.m c.s (k i))/(N:ℚ)):=by as_aux_lemma=>
   dsimp only[B,yq,yp] at wT
   have uI:=mul_le_mul_of_nonneg_left um yw.le
   linarith only[wT,wQ,uI]
  exact lt_of_mul_lt_mul_left h1 yw.le
