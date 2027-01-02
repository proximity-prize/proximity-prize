import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
set_option Elab.async false
set_option linter.all false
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
private lemma irG (d1 d2 a b:ℕ) (h1:1<=d1) (h2:2<=d2)
  (q:max d1 d2+3<=a) (l:a<=b):
  ug0 d1 (2*a-1) d2 (2*a-2)+2*(d1+d2)*(b-a)<=ug0 d1 (2*b-1) d2 (2*b-2):=by
 unfold ug0
 have c:d1≠0:=by omega
 have d:d2≠0:=by omega
 simp only[c,d,↓reduceIte]
 have m:d1-(2*a-1)=0:=by omega
 have n:d2-(2*a-2)=0:=by omega
 have o:d1-(2*b-1)=0:=by omega
 have p:d2-(2*b-2)=0:=by omega
 rw[m,n,o,p,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
 have g:d1<=2*a-2:=by omega
 have h:d2<=2*a-2:=by omega
 have j:d1<=2*b-2:=by omega
 have k:d2<=2*b-2:=by omega
 have e:d1*d2<=d2*(2*a-1)+d1*(2*a-2):=by nlinarith only[g,h]
 have f:d1*d2<=d2*(2*b-1)+d1*(2*b-2):=by nlinarith only[j,k]
 zify[e,f,l,show 1<=2*a by omega,show 1<=2*b by omega,show 2<=2*a by omega,show 2<=2*b by omega]
 ring_nf;exact le_rfl
private lemma fSX (N b a h A f g c d e x wY d1 d2:ℚ) (j:N≠0):
  N*(a/b-h*(A/N)+f*(((x-1)*wY+1)/N)+g*(((x-2)*wY+2)/N) +
    c*(((x-1-d1)*wY+1)/N)+d*(((x-2-d2)*wY+2)/N) +
    e*(((d2*(x-1)+d1*(x-2)-d1*d2)*wY+(d2+2*d1))/N))=
  N*(a/b)-h*A+f*((x-1)*wY+1)+g*((x-2)*wY+2) +
    c*((x-1-d1)*wY+1)+d*((x-2-d2)*wY+2) +
    e*((d2*(x-1)+d1*(x-2)-d1*d2)*wY+(d2+2*d1)):=by
 simp only[mul_add,mul_sub,mul_left_comm N,mul_div_cancel₀ _ j]
private lemma f1J (N c b a d k A h j e f g wY d1 d2:ℚ)
  (l:N≠0) (n:c≠0) (m:a≠0):
  d/c-k*(A/N)+h*(((b/a-1)*wY+1)/N)+j*(((b/a-2)*wY+2)/N) +
    e*(((b/a-1-d1)*wY+1)/N)+f*(((b/a-2-d2)*wY+2)/N) +
    g*(((d2*(b/a-1)+d1*(b/a-2)-d1*d2)*wY+(d2+2*d1))/N)=
  (d*N*a + (-k*A*a+h*((b-a)*wY+a)+j*((b-2*a)*wY+2*a) +
    e*((b-(1+d1)*a)*wY+a)+f*((b-(2+d2)*a)*wY+2*a) +
    g*((d2*(b-a)+d1*(b-2*a)-d1*d2*a)*wY+(d2+2*d1)*a))*c) /
  (N*c*a):=by
 field_simp[l,n,m];ring
private lemma iFs (a b n m c w v:ℚ) (f:n≠0) (e:m≠0) (d:c≠0) (g:w≠0):
  a/(n*m*c)-b*(v/(n*m*(8*w*c)*c))=(a*(8*w*c)-b*v)/(n*m*(8*w*c)*c):=by
 field_simp[f,e,d,g]
lemma lo8 (c:avh) (g:cMJ c=true)
  (d:ℚ) (wU:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=d)
  (wP:d<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ))
  (Az:Finset Idx) (w6:A<=Az.card)
  (k:Idx->ℕ)
  (w9:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=(d-1)*(wY:ℚ)+1)
  (xa:(∑ i∈Az,((2*k i-2:ℕ):ℚ))<=(d-2)*(wY:ℚ)+2)
  (wR:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=(d-1-(c.d1:ℚ))*(wY:ℚ)+1)
  (wS:(∑ i:Idx,((2*k i-2-c.d2:ℕ):ℚ))<=(d-2-(c.d2:ℚ))*(wY:ℚ)+2)
  (wX:1<=c.d1/\2<=c.d2 ->
   (∑ i:Idx,(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ)) <=
    ((c.d2:ℚ)*(d-1)+(c.d1:ℚ)*(d-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
     ((c.d2:ℚ)+2*(c.d1:ℚ))):
  (c.m=0->False) /\
  (0<c.m ->
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    aqM 2 c.m c.s d-(∑ i:Idx,al3 2 c.m c.s (k i))/(N:ℚ) /\
   a5h 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true):=by
 unfold cMJ at g
 dsimp only at g
 by_cases V:(c.cLoDen== 0 || c.cHiDen== 0)=true
 ·rw[if_pos V] at g;cases g
 rw[if_neg V] at g
 by_cases h2:(!decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)))=true
 ·rw[if_pos h2] at g;cases g
 rw[if_neg h2] at g
 by_cases h3:(c.m== 0 && c.vx != 0)=true
 ·rw[if_pos h3] at g;cases g
 rw[if_neg h3] at g
 by_cases h4:(c.m != 0 && (c.s<2 || c.vx== 0 || c.δNum== 0 || c.δDen== 0))=true
 ·rw[if_pos h4] at g;cases g
 rw[if_neg h4] at g
 have we:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by omega] at V
 have wd:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by omega] at V
 have wB:(c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen:=by
  have h':decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)=true:=by
   cases hb:decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)
   ·simp[hb] at h2
   ·rfl
  exact decide_eq_true_eq.mp h'
 have wo:(0:ℚ)<(c.cLoDen:ℚ):=by exact_mod_cast we
 have wn:(0:ℚ)<(c.cHiDen:ℚ):=by exact_mod_cast wd
 have z:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
  rw[div_lt_div_iff₀ wo wn];exact_mod_cast wB
 simp only[Bool.and_eq_true] at g
 rcases g with ⟨⟨⟨ws,xc⟩,⟨wE,wD⟩⟩,ww⟩
 set l:ℕ:=max c.d1 c.d2+3
 set b:ℤ:=if c.m== 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 have E:0 < b:=by
  dsimp[b];split_ifs with u
  ·norm_num
  ·have:0<c.m:=Nat.pos_of_ne_zero (fun h=>by simp[h] at u);positivity
 have n:(0:ℚ)<(b:ℚ):=by exact_mod_cast E
 have J:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have K:(Fintype.card Idx:ℚ)=(N:ℚ):=by
  have:Fintype.card Idx=N:=by rw[BinaryIRSProfile.card_index];rfl
  exact_mod_cast this
 have B: ∀ e:ℕ,(c.vx:ℚ)*((ujd 2 c.m c.s e:ℚ)/(b:ℚ))=
   (c.vx:ℚ)*al3 2 c.m c.s e:=by
  intro e
  by_cases u:c.m=0
  ·have wl:c.vx=0:=by by_contra wG;simp[u,wG] at h3
   simp[wl]
  ·have j:0<c.m:=Nat.pos_of_ne_zero u
   have wV:(c.m== 0)=false:=beq_false_of_ne u
   have o:(b:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[b];simp[wV]
   rw[o,fvb 2 c.m c.s e j]
 have wh: ∀ (e:ℕ) (α:ℚ),(α=0\/α=1) ->
   (c.vx:ℚ)*al3 2 c.m c.s e+(c.ua:ℚ)*α <=
   (c.unNum:ℚ)/(b:ℚ) +
   (c.vf1:ℚ)*(α*((2*e-1:ℕ):ℚ)) +
   (c.vf2:ℚ)*(α*((2*e-2:ℕ):ℚ)) +
   (c.vlc1:ℚ)*((2*e-1-c.d1:ℕ):ℚ) +
   (c.vlc2:ℚ)*((2*e-2-c.d2:ℕ):ℚ) +
   (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*e-1) c.d2 (2*e-2):ℚ) else 0):=by
  have H: ∀ e ≤l,
    (c.vx:ℚ)*al3 2 c.m c.s e +
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*e-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*e-2:ℕ):ℚ)) <=
    (c.unNum:ℚ)/(b:ℚ) +
    (c.vlc1:ℚ)*((2*e-1-c.d1:ℕ):ℚ) +
    (c.vlc2:ℚ)*((2*e-2-c.d2:ℕ):ℚ) +
    (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*e-1) c.d2 (2*e-2):ℚ) else 0):=by
   intro e wQ
   have hb:=decide_eq_true_eq.mp ((hCy _ _).mp xc e (by omega))
   have hQ:((c.vx:ℚ)*(ujd 2 c.m c.s e:ℚ) +
     (max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*e-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*e-2:ℕ):ℚ)) -
      (c.vlc1:ℚ)*((2*e-1-c.d1:ℕ):ℚ) -
      (c.vlc2:ℚ)*((2*e-2-c.d2:ℕ):ℚ) -
      (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*e-1) c.d2 (2*e-2):ℚ) else 0))*(b:ℚ)) <=
     (c.unNum:ℚ):=by
    have hZ:((c.vx:ℤ)*ujd 2 c.m c.s e +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*e-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*e-2:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*e-1-c.d1:ℕ):ℤ) -
       (c.vlc2:ℤ)*((2*e-2-c.d2:ℕ):ℤ) -
       (if 1<=c.d1/\2<=c.d2 then (c.vres:ℤ)*(ug0 c.d1 (2*e-1) c.d2 (2*e-2):ℤ) else 0))*b:ℚ) <=
      (c.unNum:ℚ):=by
     exact_mod_cast (by simpa [decide_eq_true_eq] using hb:
      (c.vx:ℤ)*ujd 2 c.m c.s e +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*e-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*e-2:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*e-1-c.d1:ℕ):ℤ) -
       (c.vlc2:ℤ)*((2*e-2-c.d2:ℕ):ℤ) -
       (if 1<=c.d1/\2<=c.d2 then (c.vres:ℤ)*(ug0 c.d1 (2*e-1) c.d2 (2*e-2):ℤ) else 0))*b<=c.unNum)
    push_cast [Int.cast_max] at hZ
    split_ifs at hZ ⊢<;>linarith only[hZ]
   rw[<- B e]
   have wx:=div_le_div_of_nonneg_right hQ n.le
   rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ n.ne'] at wx
   linarith only[wx]
  intro e α xe
  have wm:(c.ua:ℚ)*α-(c.vf1:ℚ)*(α*((2*e-1:ℕ):ℚ))-(c.vf2:ℚ)*(α*((2*e-2:ℕ):ℚ)) <=
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*e-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*e-2:ℕ):ℚ)):=by
   rcases xe with rfl | rfl
   ·simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   ·simp only[mul_one,one_mul,le_max_right]
  by_cases wQ:e<=l
  ·linarith[H e wQ]
  ·have wO:l<=e:=by omega
   have wb:=H l le_rfl
   have G:max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*e-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*e-2:ℕ):ℚ)) <=
     max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*l-1:ℕ):ℚ)-(c.vf2:ℚ)*((2*l-2:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have V:((2*l-1:ℕ):ℚ)<=((2*e-1:ℕ):ℚ):=by exact_mod_cast (by omega:2*l-1<=2*e-1)
    have h2:((2*l-2:ℕ):ℚ)<=((2*e-2:ℕ):ℚ):=by exact_mod_cast (by omega:2*l-2<=2*e-2)
    have wF:=mul_le_mul_of_nonneg_left V (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
    have xb:=mul_le_mul_of_nonneg_left h2 (show (0:ℚ)<=(c.vf2:ℚ) by positivity)
    linarith only[wF,xb]
   have S:=fvc 2 c.m c.s l e (by dsimp[l];omega) wO
   have w1:=decide_eq_true_eq.mp ws
   have w0:(c.vx:ℚ)*(al3 2 c.m c.s l-al3 2 c.m c.s (l-1)) <=
     2*(c.vlc1:ℚ)+2*(c.vlc2:ℚ) +
     (if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ) else 0):=by
    have V:((c.vx:ℚ)*((ujd 2 c.m c.s l:ℚ)-(ujd 2 c.m c.s (l-1):ℚ))) <=
      (2*(c.vlc1:ℚ)+2*(c.vlc2:ℚ) +
       (if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ) else 0))*(b:ℚ):=by
     have hZ:((c.vx:ℤ)*(ujd 2 c.m c.s l-ujd 2 c.m c.s (l-1)):ℚ) <=
       ((2*(c.vlc1:ℤ)+2*(c.vlc2:ℤ) +
        if 1<=c.d1/\2<=c.d2 then 2*((c.d1:ℤ)+(c.d2:ℤ))*(c.vres:ℤ) else 0)*b:ℚ):=by
      exact_mod_cast (by simpa [decide_eq_true_eq] using w1)
     push_cast at hZ
     split_ifs at hZ ⊢<;>linarith only[hZ]
    have h2:=div_le_div_of_nonneg_right V n.le
    rw[mul_div_cancel_right₀ _ n.ne'] at h2
    have h3:(c.vx:ℚ)*((ujd 2 c.m c.s l:ℚ)-(ujd 2 c.m c.s (l-1):ℚ))/(b:ℚ)=
      (c.vx:ℚ)*(al3 2 c.m c.s l-al3 2 c.m c.s (l-1)):=by
     rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,B l,B (l-1),<- mul_sub]
    linarith only[h2,h3]
   have wp:((2*l-1-c.d1:ℕ):ℚ)+2*((e-l:ℕ):ℚ)<=((2*e-1-c.d1:ℕ):ℚ):=by
    exact_mod_cast (by dsimp[l] at *;omega:(2*l-1-c.d1)+2*(e-l)<=2*e-1-c.d1)
   have wq:((2*l-2-c.d2:ℕ):ℚ)+2*((e-l:ℕ):ℚ)<=((2*e-2-c.d2:ℕ):ℚ):=by
    exact_mod_cast (by dsimp[l] at *;omega:(2*l-2-c.d2)+2*(e-l)<=2*e-2-c.d2)
   have I:(if 1<=c.d1/\2<=c.d2 then
     (c.vres:ℚ)*(ug0 c.d1 (2*l-1) c.d2 (2*l-2):ℚ) +
     2*((c.d1:ℚ)+(c.d2:ℚ))*(c.vres:ℚ)*((e-l:ℕ):ℚ) else 0) <=
     (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*e-1) c.d2 (2*e-2):ℚ) else 0):=by
    split_ifs with hr
    ·have xd:ug0 c.d1 (2*l-1) c.d2 (2*l-2)+2*(c.d1+c.d2)*(e-l) <=
       ug0 c.d1 (2*e-1) c.d2 (2*e-2):=irG c.d1 c.d2 l e hr.1 hr.2 le_rfl wO
     have wW:(ug0 c.d1 (2*l-1) c.d2 (2*l-2):ℚ) +
       2*((c.d1:ℚ)+(c.d2:ℚ))*((e-l:ℕ):ℚ) <=
       (ug0 c.d1 (2*e-1) c.d2 (2*e-2):ℚ):=by exact_mod_cast xd
     have hm:=mul_le_mul_of_nonneg_left wW (show (0:ℚ)<=(c.vres:ℚ) by positivity)
     linarith only[hm]
    ·exact le_rfl
   have R:(0:ℚ)<=((e-l:ℕ):ℚ):=by positivity
   have wu:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have T:(0:ℚ)<=(c.vlc1:ℚ):=by positivity
   have U:(0:ℚ)<=(c.vlc2:ℚ):=by positivity
   have wi:=mul_le_mul_of_nonneg_left S wu
   have C:=mul_le_mul_of_nonneg_right w0 R
   have O:=mul_le_mul_of_nonneg_left wp T
   have P:=mul_le_mul_of_nonneg_left wq U
   split_ifs at wb I C ⊢<;>
    linarith only[wm,wb,G,wi,C,O,P,I]
 let L (x:ℚ):ℚ:=
  (c.unNum:ℚ)/(b:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
  (c.vf1:ℚ)*(((x-1)*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vf2:ℚ)*(((x-2)*(wY:ℚ)+2)/(N:ℚ)) +
  (c.vlc1:ℚ)*(((x-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vlc2:ℚ)*(((x-2-(c.d2:ℚ))*(wY:ℚ)+2)/(N:ℚ)) +
  (if 1<=c.d1/\2<=c.d2 then
   (c.vres:ℚ)*((((c.d2:ℚ)*(x-1)+(c.d1:ℚ)*(x-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
    ((c.d2:ℚ)+2*(c.d1:ℚ)))/(N:ℚ))
   else 0)
 have w:(c.vx:ℚ)*((∑ i:Idx,al3 2 c.m c.s (k i))/(N:ℚ))<=L d:=by
  have wH: ∀ i:Idx,
    (c.vx:ℚ)*al3 2 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0) <=
    (c.unNum:ℚ)/(b:ℚ) +
    (c.vf1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) +
    (c.vf2:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-2:ℕ):ℚ)) +
    (c.vlc1:ℚ)*((2*k i-1-c.d1:ℕ):ℚ)+(c.vlc2:ℚ)*((2*k i-2-c.d2:ℕ):ℚ) +
    (if 1<=c.d1/\2<=c.d2 then (c.vres:ℚ)*(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ) else 0):=
   fun i=>wh (k i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have wk:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>wH i
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,K] at wk
  have W:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by simp[Finset.sum_ite_mem]
  have wf:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ))=
    ∑ i∈Az,((2*k i-1:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  have wg:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-2:ℕ):ℚ))=
    ∑ i∈Az,((2*k i-2:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[W,wf,wg] at wk
  have wK:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast w6
  have Q:(∑ i:Idx,if 1<=c.d1/\2<=c.d2 then
     (c.vres:ℚ)*(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ) else 0) <=
    (if 1<=c.d1/\2<=c.d2 then
     (c.vres:ℚ)*(((c.d2:ℚ)*(d-1)+(c.d1:ℚ)*(d-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
      ((c.d2:ℚ)+2*(c.d1:ℚ))) else 0):=by
   split_ifs with hr
   ·rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (wX hr) (by positivity)
   ·simp
  have wC:(c.vx:ℚ)*(∑ i:Idx,al3 2 c.m c.s (k i))<=(N:ℚ)*L d:=by
   have w7:(N:ℚ)*L d=
     (N:ℚ)*((c.unNum:ℚ)/(b:ℚ))-(c.ua:ℚ)*(A:ℚ) +
     (c.vf1:ℚ)*((d-1)*(wY:ℚ)+1) +
     (c.vf2:ℚ)*((d-2)*(wY:ℚ)+2) +
     (c.vlc1:ℚ)*((d-1-(c.d1:ℚ))*(wY:ℚ)+1) +
     (c.vlc2:ℚ)*((d-2-(c.d2:ℚ))*(wY:ℚ)+2) +
     (if 1<=c.d1/\2<=c.d2 then
      (c.vres:ℚ)*(((c.d2:ℚ)*(d-1)+(c.d1:ℚ)*(d-2)-(c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ) +
       ((c.d2:ℚ)+2*(c.d1:ℚ))) else 0):=by
    dsimp only[L]
    by_cases hr:1<=c.d1/\2<=c.d2
    ·simp only[hr,↓reduceIte]
     exact fSX (N:ℚ) (b:ℚ) (c.unNum:ℚ) (c.ua:ℚ) (A:ℚ) (c.vf1:ℚ) (c.vf2:ℚ) (c.vlc1:ℚ) (c.vlc2:ℚ) (c.vres:ℚ) d (wY:ℚ) (c.d1:ℚ) (c.d2:ℚ) J.ne'
    ·simp only[hr,↓reduceIte]
     simpa only[zero_mul,add_zero] using fSX (N:ℚ) (b:ℚ) (c.unNum:ℚ) (c.ua:ℚ) (A:ℚ) (c.vf1:ℚ) (c.vf2:ℚ) (c.vlc1:ℚ) (c.vlc2:ℚ) 0 d (wY:ℚ) (c.d1:ℚ) (c.d2:ℚ) J.ne'
   rw[w7]
   have V:=mul_le_mul_of_nonneg_left wK (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have h2:=mul_le_mul_of_nonneg_left w9 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
   have h3:=mul_le_mul_of_nonneg_left xa (show (0:ℚ)<=(c.vf2:ℚ) by positivity)
   have h4:=mul_le_mul_of_nonneg_left wR (show (0:ℚ)<=(c.vlc1:ℚ) by positivity)
   have h5:=mul_le_mul_of_nonneg_left wS (show (0:ℚ)<=(c.vlc2:ℚ) by positivity)
   linarith only[wk,Q,V,h2,h3,h4,h5]
  rw[<- mul_div_assoc,div_le_iff₀' J]
  exact wC
 have r: ∀ (x y t:ℚ),L ((1-t)*x+t*y)=(1-t)*L x+t*L y:=by
  intro x y t;dsimp only[L];split_ifs<;>ring
 set t:ℚ:=(d-(c.cLoNum:ℚ)/(c.cLoDen:ℚ)) /
   ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)-(c.cLoNum:ℚ)/(c.cLoDen:ℚ))
 have w2:0<=t:=div_nonneg (sub_nonneg.mpr wU) (sub_pos.mpr z).le
 have w3:t<=1:=(div_le_one (sub_pos.mpr z)).mpr (sub_le_sub_right wP _)
 have v:d=(1-t)*((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=
  hzN z
 have F: ∀ (f a:ℕ) (wA:0<a),eef c f a=true ->
   (c.m=0->L ((f:ℚ)/(a:ℚ))<0) /\
   (0<c.m->L ((f:ℚ)/(a:ℚ))-(c.vx:ℚ)*aqM 2 c.m c.s ((f:ℚ)/(a:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by
  intro f a wA M
  have wc:(0:ℚ)<(a:ℚ):=by exact_mod_cast wA
  have w4:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  unfold eef at M;dsimp only at M
  set q:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*(a:ℤ) +
   (c.vf1:ℤ)*(((f:ℤ)-(a:ℤ))*(wY:ℤ)+(a:ℤ)) +
   (c.vf2:ℤ)*(((f:ℤ)-2*(a:ℤ))*(wY:ℤ)+2*(a:ℤ)) +
   (c.vlc1:ℤ)*(((f:ℤ)-(1+(c.d1:ℤ))*(a:ℤ))*(wY:ℤ)+(a:ℤ)) +
   (c.vlc2:ℤ)*(((f:ℤ)-(2+(c.d2:ℤ))*(a:ℤ))*(wY:ℤ)+2*(a:ℤ)) +
   if 1<=c.d1/\2<=c.d2 then
    (c.vres:ℤ)*(((c.d2:ℤ)*((f:ℤ)-(a:ℤ))+(c.d1:ℤ)*((f:ℤ)-2*(a:ℤ)) -
     (c.d1:ℤ)*(c.d2:ℤ)*(a:ℤ))*(wY:ℤ)+((c.d2:ℤ)+2*(c.d1:ℤ))*(a:ℤ))
   else 0
  have wa:L ((f:ℚ)/(a:ℚ))=
    ((c.unNum:ℚ)*(N:ℚ)*(a:ℚ)+(q:ℚ)*(b:ℚ))/((N:ℚ)*(b:ℚ)*(a:ℚ)):=by
   dsimp only[L,q]
   by_cases hr:1<=c.d1/\2<=c.d2
   ·simp only[hr,↓reduceIte];push_cast
    exact f1J (N:ℚ) (b:ℚ) (f:ℚ) (a:ℚ) (c.unNum:ℚ) (c.ua:ℚ) (A:ℚ) (c.vf1:ℚ) (c.vf2:ℚ) (c.vlc1:ℚ) (c.vlc2:ℚ) (c.vres:ℚ) (wY:ℚ) (c.d1:ℚ) (c.d2:ℚ) J.ne' n.ne' wc.ne'
   ·simp only[hr,↓reduceIte];push_cast
    simpa only[zero_mul,add_zero] using f1J (N:ℚ) (b:ℚ) (f:ℚ) (a:ℚ) (c.unNum:ℚ) (c.ua:ℚ) (A:ℚ) (c.vf1:ℚ) (c.vf2:ℚ) (c.vlc1:ℚ) (c.vlc2:ℚ) 0 (wY:ℚ) (c.d1:ℚ) (c.d2:ℚ) J.ne' n.ne' wc.ne'
  constructor
  ·intro u
   have p:(c.m== 0)=true:=beq_iff_eq.mpr u
   rw[if_pos p] at M
   have hZ:c.unNum*(N:ℤ)*(a:ℤ)+q<0:=by
    simpa [q,decide_eq_true_eq] using decide_eq_true_eq.mp M
   have wF:(b:ℚ)=1:=by dsimp[b];simp[p]
   rw[wa,wF,mul_one,mul_one]
   exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
  ·intro j
   have p:(c.m== 0)=false:=beq_false_of_ne (Nat.ne_of_gt j)
   rw[if_neg (by simp[p])] at M
   have w5:0<c.δDen:=by by_contra h;simp[Nat.ne_of_gt j,show c.δDen=0 by omega] at h4
   have wI:(0:ℚ)<(c.δDen:ℚ):=by exact_mod_cast w5
   have hZ:=decide_eq_true_eq.mp M
   have hv:=fwL 2 c.m c.s j f a (by exact_mod_cast wA)
   simp only[Int.cast_natCast] at hv
   have o:(b:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[b];simp[p]
   have wt:(bO8 c.m a:ℚ)=(N:ℚ)*(b:ℚ)*(8*(wY:ℚ)*(a:ℚ))*(a:ℚ):=by
    unfold bO8;rw[o];push_cast;ring
   have wj:L ((f:ℚ)/(a:ℚ))-(c.vx:ℚ)*aqM 2 c.m c.s ((f:ℚ)/(a:ℚ))=
     (((c.unNum:ℚ)*(N:ℚ)*(a:ℚ)+(q:ℚ)*(b:ℚ))*(8*(wY:ℚ)*(a:ℚ)) -
      (c.vx:ℚ)*(aS1 2 c.m c.s f a:ℚ)) /
     ((N:ℚ)*(b:ℚ)*(8*(wY:ℚ)*(a:ℚ))*(a:ℚ)):=by
    rw[wa,<- hv,wt]
    exact iFs _ _ _ _ _ _ _ J.ne' n.ne' wc.ne' w4.ne'
   rw[wj]
   have wz:(0:ℚ)<(N:ℚ)*(b:ℚ)*(8*(wY:ℚ)*(a:ℚ))*(a:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))=-((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ wz wI]
   have hQ:(((c.unNum:ℤ)*(N:ℤ)*(a:ℤ)+q*b)*(8*(wY:ℤ)*(a:ℤ)) -
     (c.vx:ℤ)*aS1 2 c.m c.s f a:ℚ)*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(b:ℚ)*(8*(wY:ℚ)*(a:ℚ))*(a:ℚ))):=by
    have w8:((c.unNum*(N:ℤ)*(a:ℤ)+q*b)*(8*(wY:ℤ)*(a:ℤ)) -
      (c.vx:ℤ)*aS1 2 c.m c.s f a)*(c.δDen:ℤ) <
      -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*b*(8*(wY:ℤ)*(a:ℤ))*(a:ℤ))):=by
     simpa [q,b,p,decide_eq_true_eq] using hZ
    exact_mod_cast w8
   push_cast at hQ;linarith only[hQ]
 have wN:=F c.cLoNum c.cLoDen we wE
 have wL:=F c.cHiNum c.cHiDen wd wD
 constructor
 ·intro u
  have wl:c.vx=0:=by by_contra wG;simp[u,wG] at h3
  have D:L d<0:=by rw[v,r];exact u0C w2 w3 (wN.1 u) (wL.1 u)
  have wJ:(0:ℚ)<=L d:=by simpa [wl] using w
  linarith only[D,wJ]
 ·intro j
  have p:(c.m== 0)=false:=beq_false_of_ne (Nat.ne_of_gt j)
  have wv:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt j,show c.vx=0 by omega] at h4
  have wy:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast wv
  have wZ:=u9G 2 c.m c.s j wU wP z
  have D:L d-(c.vx:ℚ)*aqM 2 c.m c.s d < -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=by
   have wT:(1-t)*(L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))-(c.vx:ℚ)*aqM 2 c.m c.s ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))) +
     t*(L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))-(c.vx:ℚ)*aqM 2 c.m c.s ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))) <
     -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=
    u0C w2 w3 (wN.2 j) (wL.2 j)
   have wM:L d=(1-t)*L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=by
    rw[<- r,<- v]
   have wr:=mul_le_mul_of_nonneg_left wZ wy.le
   linarith only[wT,wM,wr]
  rw[if_neg (by simp[p])] at ww
  refine⟨?_,ww⟩
  have V:(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) <
    (c.vx:ℚ)*(aqM 2 c.m c.s d-(∑ i:Idx,al3 2 c.m c.s (k i))/(N:ℚ)):=by
   linarith only[D,w]
  exact lt_of_mul_lt_mul_left V wy.le
