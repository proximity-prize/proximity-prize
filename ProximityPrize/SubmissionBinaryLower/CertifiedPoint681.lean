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
lemma lo5(c:bnb)(f:u1l c=true)
  (d:ℚ)(wQ:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=d)
  (wM:d<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ))
  (Az:Finset Idx)(w2:A<=Az.card)
  (k:Idx->ℕ)
  (w4:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=(d-1)*(wY:ℚ)+1)
  (wO:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=(d-1-(c.d1:ℚ))*(wY:ℚ)+1)
  (wT:2<=c.d1 ->
   (∑ i:Idx,(upu c.d1 c.d0Eff (k i):ℚ)) <=
    ((c.d1:ℚ)*d+((max c.d0Eff (c.d1+1):ℕ):ℚ)*(d-1-(c.d1:ℚ)))*(wY:ℚ) +
     ((max c.d0Eff (c.d1+1):ℕ):ℚ)):
  (c.m=0->False) /\
  (0<c.m ->
   (c.δNum:ℚ)/(c.δDen:ℚ) <
    aqM 1 c.m c.s d-(∑ i:Idx,al3 1 c.m c.s (k i))/(N:ℚ) /\
   a5h 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1=true /\
   (c.hasCap2=true->a5h 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2=true)):=by
 unfold u1l at f
 dsimp only at f
 by_cases h1:(c.cLoDen== 0 || c.cHiDen== 0)=true
 ·rw[if_pos h1] at f;cases f
 rw[if_neg h1] at f
 by_cases h2:(!decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)))=true
 ·rw[if_pos h2] at f;cases f
 rw[if_neg h2] at f
 by_cases h3:(c.m== 0 && c.vx != 0)=true
 ·rw[if_pos h3] at f;cases f
 rw[if_neg h3] at f
 by_cases h4:(c.m != 0 && (c.s<1 || c.vx== 0 || c.δNum== 0 || c.δDen== 0))=true
 ·rw[if_pos h4] at f;cases f
 rw[if_neg h4] at f
 have wd:0<c.cLoDen:=by by_contra h;simp[show c.cLoDen=0 by omega] at h1
 have wc:0<c.cHiDen:=by by_contra h;simp[show c.cHiDen=0 by omega] at h1
 have wx:(c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen:=by
  have h':decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)=true:=by
   cases hb:decide ((c.cLoNum:ℤ)*c.cHiDen<(c.cHiNum:ℤ)*c.cLoDen)
   ·simp[hb] at h2
   ·rfl
  exact decide_eq_true_eq.mp h'
 have wn:(0:ℚ)<(c.cLoDen:ℚ):=by exact_mod_cast wd
 have wm:(0:ℚ)<(c.cHiDen:ℚ):=by exact_mod_cast wc
 have C:(c.cLoNum:ℚ)/(c.cLoDen:ℚ)<(c.cHiNum:ℚ)/(c.cHiDen:ℚ):=by
  rw[div_lt_div_iff₀ wn wm];exact_mod_cast wx
 simp only[Bool.and_eq_true] at f
 rcases f with ⟨⟨⟨wp,w8⟩,⟨wB,wA⟩⟩,K⟩
 set B:ℕ:=max c.d0Eff (c.d1+1)
 set n:ℕ:=B+3
 set b:ℤ:=if c.m== 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 have I:0 < b:=by
  dsimp[b];split_ifs with u
  ·norm_num
  ·have:0<c.m:=Nat.pos_of_ne_zero (fun h=>by simp[h] at u)
   positivity
 have l:(0:ℚ)<(b:ℚ):=by exact_mod_cast I
 have wl:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have P:(Fintype.card Idx:ℚ)=(N:ℚ):=by
  have:Fintype.card Idx=N:=by rw[BinaryIRSProfile.card_index];rfl
  exact_mod_cast this
 have D: ∀ g:ℕ,(c.vx:ℚ)*((ujd 1 c.m c.s g:ℚ)/(b:ℚ))=
   (c.vx:ℚ)*al3 1 c.m c.s g:=by
  intro g
  by_cases u:c.m=0
  ·have wj:c.vx=0:=by
    by_contra wC;simp[u,wC] at h3
   simp[wj]
  ·have j:0<c.m:=Nat.pos_of_ne_zero u
   have wR:(c.m== 0)=false:=beq_false_of_ne u
   have o:(b:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by
    dsimp[b];simp[wR]
   rw[o,fvb 1 c.m c.s g j]
 have wf: ∀ (g:ℕ)(α:ℚ),(α=0\/α=1) ->
   (c.vx:ℚ)*al3 1 c.m c.s g+(c.ua:ℚ)*α <=
   (c.unNum:ℚ)/(b:ℚ) +
   (c.vf1:ℚ)*(α*((2*g-1:ℕ):ℚ)) +
   (c.vlc1:ℚ)*((2*g-1-c.d1:ℕ):ℚ) +
   (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff g:ℚ) else 0):=by
  have O: ∀ g ≤n,
    (c.vx:ℚ)*al3 1 c.m c.s g +
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*g-1:ℕ):ℚ)) <=
    (c.unNum:ℚ)/(b:ℚ) +
    (c.vlc1:ℚ)*((2*g-1-c.d1:ℕ):ℚ) +
    (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff g:ℚ) else 0):=by
   intro g wN
   have hb:=decide_eq_true_eq.mp ((hCy _ _).mp w8 g (by omega))
   have hQ:((c.vx:ℚ)*(ujd 1 c.m c.s g:ℚ) +
     (max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*g-1:ℕ):ℚ)) -
      (c.vlc1:ℚ)*((2*g-1-c.d1:ℕ):ℚ) -
      (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff g:ℚ) else 0))*(b:ℚ)) <=
     (c.unNum:ℚ):=by
    have hZ:((c.vx:ℤ)*ujd 1 c.m c.s g +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*g-1:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*g-1-c.d1:ℕ):ℤ) -
       (if 2<=c.d1 then (c.vres:ℤ)*(upu c.d1 c.d0Eff g:ℤ) else 0))*b:ℚ) <=
      (c.unNum:ℚ):=by
     exact_mod_cast (by simpa [decide_eq_true_eq] using hb:
      (c.vx:ℤ)*ujd 1 c.m c.s g +
      (max (0:ℤ) ((c.ua:ℤ)-(c.vf1:ℤ)*((2*g-1:ℕ):ℤ)) -
       (c.vlc1:ℤ)*((2*g-1-c.d1:ℕ):ℤ) -
       (if 2<=c.d1 then (c.vres:ℤ)*(upu c.d1 c.d0Eff g:ℤ) else 0))*b<=c.unNum)
    push_cast [Int.cast_max] at hZ
    split_ifs at hZ ⊢<;>linarith
   rw[<- D g]
   have M:=div_le_div_of_nonneg_right hQ l.le
   rw[add_div,mul_div_assoc,mul_div_cancel_right₀ _ l.ne'] at M
   linarith
  intro g α w9
  have wk:(c.ua:ℚ)*α-(c.vf1:ℚ)*(α*((2*g-1:ℕ):ℚ)) <=
    max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*g-1:ℕ):ℚ)):=by
   rcases w9 with rfl | rfl
   ·simp only[mul_zero,zero_mul,sub_zero,le_max_left]
   ·simp only[mul_one,one_mul,le_max_right]
  by_cases wN:g<=n
  ·linarith[O g wN]
  ·have wL:n<=g:=by omega
   have wb:=O n le_rfl
   have J:max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*g-1:ℕ):ℚ)) <=
     max (0:ℚ) ((c.ua:ℚ)-(c.vf1:ℚ)*((2*n-1:ℕ):ℚ)):=by
    apply max_le (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1:((2*n-1:ℕ):ℚ)<=((2*g-1:ℕ):ℚ):=by exact_mod_cast (by omega:2*n-1<=2*g-1)
    have h2:=mul_le_mul_of_nonneg_left h1 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
    linarith only[h2]
   have U:=fvc 1 c.m c.s n g (by dsimp[n];omega) wL
   have wW:=decide_eq_true_eq.mp wp
   have wV:(c.vx:ℚ)*(al3 1 c.m c.s n-al3 1 c.m c.s (n-1)) <=
     2*(c.vlc1:ℚ)+(if 2<=c.d1 then 2*((c.d1:ℚ)+(B:ℚ))*(c.vres:ℚ) else 0):=by
    have h1:((c.vx:ℚ)*((ujd 1 c.m c.s n:ℚ)-(ujd 1 c.m c.s (n-1):ℚ))) <=
      (2*(c.vlc1:ℚ)+(if 2<=c.d1 then 2*((c.d1:ℚ)+(B:ℚ))*(c.vres:ℚ) else 0))*(b:ℚ):=by
     have hZ:((c.vx:ℤ)*(ujd 1 c.m c.s n-ujd 1 c.m c.s (n-1)):ℚ) <=
       ((2*(c.vlc1:ℤ)+if 2<=c.d1 then 2*((c.d1:ℤ)+(B:ℤ))*(c.vres:ℤ) else 0)*b:ℚ):=by
      exact_mod_cast (by simpa [decide_eq_true_eq] using wW)
     push_cast at hZ
     split_ifs at hZ ⊢<;>linarith
    have h2:=div_le_div_of_nonneg_right h1 l.le
    rw[mul_div_cancel_right₀ _ l.ne'] at h2
    have h3:(c.vx:ℚ)*((ujd 1 c.m c.s n:ℚ)-(ujd 1 c.m c.s (n-1):ℚ))/(b:ℚ)=
      (c.vx:ℚ)*(al3 1 c.m c.s n-al3 1 c.m c.s (n-1)):=by
     rw[mul_sub,sub_div,mul_div_assoc,mul_div_assoc,D n,D (n-1),<- mul_sub]
    linarith
   have H:((2*n-1-c.d1:ℕ):ℚ)+2*((g-n:ℕ):ℚ)<=((2*g-1-c.d1:ℕ):ℚ):=by
    have:(2*n-1-c.d1)+2*(g-n)<=2*g-1-c.d1:=by dsimp[n,B] at *;omega
    exact_mod_cast this
   have v:(if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff n:ℚ) +
     2*((c.d1:ℚ)+(B:ℚ))*(c.vres:ℚ)*((g-n:ℕ):ℚ) else 0) <=
     (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff g:ℚ) else 0):=by
    split_ifs with wz
    ·have w5:=mko c.d1 c.d0Eff g wz wL
     have wK:(upu c.d1 c.d0Eff n:ℚ) +
       2*((c.d1:ℚ)+(B:ℚ))*((g-n:ℕ):ℚ)<=(upu c.d1 c.d0Eff g:ℚ):=by
      exact_mod_cast w5
     have hm:=mul_le_mul_of_nonneg_left wK (show (0:ℚ)<=(c.vres:ℚ) by positivity)
     linarith only[hm]
    ·exact le_rfl
   have T:(0:ℚ)<=((g-n:ℕ):ℚ):=by positivity
   have wr:(0:ℚ)<=(c.vx:ℚ):=by positivity
   have V:(0:ℚ)<=(c.vlc1:ℚ):=by positivity
   have wg:=mul_le_mul_of_nonneg_left U wr
   have E:=mul_le_mul_of_nonneg_right wV T
   have R:=mul_le_mul_of_nonneg_left H V
   split_ifs at wb v E ⊢<;>
    linarith only[wk,wb,J,wg,E,R,v]
 have z:(c.vx:ℚ)*((∑ i:Idx,al3 1 c.m c.s (k i))/(N:ℚ)) <=
   (c.unNum:ℚ)/(b:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
   (c.vf1:ℚ)*(((d-1)*(wY:ℚ)+1)/(N:ℚ)) +
   (c.vlc1:ℚ)*(((d-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
   (if 2<=c.d1 then
    (c.vres:ℚ)*((((c.d1:ℚ)*d+(B:ℚ)*(d-1-(c.d1:ℚ)))*(wY:ℚ)+(B:ℚ))/(N:ℚ))
    else 0):=by
  have wD: ∀ i:Idx,
    (c.vx:ℚ)*al3 1 c.m c.s (k i)+(c.ua:ℚ)*(if i∈Az then (1:ℚ) else 0) <=
    (c.unNum:ℚ)/(b:ℚ) +
    (c.vf1:ℚ)*((if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ)) +
    (c.vlc1:ℚ)*((2*k i-1-c.d1:ℕ):ℚ) +
    (if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff (k i):ℚ) else 0):=fun i=>
   wf (k i) (if i∈Az then 1 else 0) (by split_ifs<;>simp)
  have wi:=Finset.sum_le_sum fun i (_:i∈Finset.univ)=>wD i
  simp only[Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   nsmul_eq_mul,P] at wi
  have W:(∑ i:Idx,if i∈Az then (1:ℚ) else 0)=(Az.card:ℚ):=by
   simp[Finset.sum_ite_mem]
  have we:(∑ i:Idx,(if i∈Az then (1:ℚ) else 0)*((2*k i-1:ℕ):ℚ))=
    ∑ i∈Az,((2*k i-1:ℕ):ℚ):=by
   simp only[ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
  rw[W,we] at wi
  have wG:(A:ℚ)<=(Az.card:ℚ):=by exact_mod_cast w2
  have S:(∑ i:Idx,if 2<=c.d1 then (c.vres:ℚ)*(upu c.d1 c.d0Eff (k i):ℚ) else 0) <=
    (if 2<=c.d1 then (c.vres:ℚ)*(((c.d1:ℚ)*d+(B:ℚ)*(d-1-(c.d1:ℚ)))*(wY:ℚ)+(B:ℚ)) else 0):=by
   split_ifs with wz
   ·rw[<- Finset.mul_sum];exact mul_le_mul_of_nonneg_left (wT wz) (by positivity)
   ·simp
  have wy:(c.vx:ℚ)*(∑ i:Idx,al3 1 c.m c.s (k i)) <=
    (N:ℚ)*((c.unNum:ℚ)/(b:ℚ))-(c.ua:ℚ)*(A:ℚ) +
    (c.vf1:ℚ)*((d-1)*(wY:ℚ)+1) +
    (c.vlc1:ℚ)*((d-1-(c.d1:ℚ))*(wY:ℚ)+1) +
    (if 2<=c.d1 then (c.vres:ℚ)*(((c.d1:ℚ)*d+(B:ℚ)*(d-1-(c.d1:ℚ)))*(wY:ℚ)+(B:ℚ)) else 0):=by
   have ha:=mul_le_mul_of_nonneg_left wG (show (0:ℚ)<=(c.ua:ℚ) by positivity)
   have hb:=mul_le_mul_of_nonneg_left w4 (show (0:ℚ)<=(c.vf1:ℚ) by positivity)
   have hc:=mul_le_mul_of_nonneg_left wO (show (0:ℚ)<=(c.vlc1:ℚ) by positivity)
   linarith only[wi,S,ha,hb,hc]
  have M:=div_le_div_of_nonneg_right wy wl.le
  rw[mul_div_assoc] at M
  refine M.trans ?_
  split_ifs<;>(field_simp[wl.ne'];linarith)
 let L (x:ℚ):ℚ:=
  (c.unNum:ℚ)/(b:ℚ)-(c.ua:ℚ)*((A:ℚ)/(N:ℚ)) +
  (c.vf1:ℚ)*(((x-1)*(wY:ℚ)+1)/(N:ℚ)) +
  (c.vlc1:ℚ)*(((x-1-(c.d1:ℚ))*(wY:ℚ)+1)/(N:ℚ)) +
  (if 2<=c.d1 then
   (c.vres:ℚ)*((((c.d1:ℚ)*x+(B:ℚ)*(x-1-(c.d1:ℚ)))*(wY:ℚ)+(B:ℚ))/(N:ℚ))
   else 0)
 have r: ∀ (x y t:ℚ),L ((1-t)*x+t*y)=(1-t)*L x+t*L y:=by
  intro x y t;dsimp only[L];split_ifs<;>ring
 set t:ℚ:=(d-(c.cLoNum:ℚ)/(c.cLoDen:ℚ)) /
   ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)-(c.cLoNum:ℚ)/(c.cLoDen:ℚ))
 have wX:0<=t:=div_nonneg (sub_nonneg.mpr wQ) (sub_pos.mpr C).le
 have wZ:t<=1:=(div_le_one (sub_pos.mpr C)).mpr (sub_le_sub_right wM _)
 have w:d=(1-t)*((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=
  hzN C
 have F: ∀ (e a:ℕ)(ww:0<a),eee c e a=true ->
   (c.m=0->L ((e:ℚ)/(a:ℚ))<0) /\
   (0<c.m->L ((e:ℚ)/(a:ℚ))-(c.vx:ℚ)*aqM 1 c.m c.s ((e:ℚ)/(a:ℚ)) <
    -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))):=by
  intro e a ww Q
  have wt:(0:ℚ)<(a:ℚ):=by exact_mod_cast ww
  have w0:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  unfold eee at Q
  dsimp only at Q
  set q:ℤ:=
   -(c.ua:ℤ)*(A:ℤ)*(a:ℤ) +
   (c.vf1:ℤ)*(((e:ℤ)-(a:ℤ))*(wY:ℤ)+(a:ℤ)) +
   (c.vlc1:ℤ)*(((e:ℤ)-(1+(c.d1:ℤ))*(a:ℤ))*(wY:ℤ)+(a:ℤ)) +
   if 2<=c.d1 then
    (c.vres:ℤ)*((((c.d1:ℤ)*(e:ℤ)+(B:ℤ)*((e:ℤ)-(1+(c.d1:ℤ))*(a:ℤ)))*(wY:ℤ)+(B:ℤ)*(a:ℤ)))
   else 0
  have wa:L ((e:ℚ)/(a:ℚ))=
    ((c.unNum:ℚ)*(N:ℚ)*(a:ℚ)+(q:ℚ)*(b:ℚ))/((N:ℚ)*(b:ℚ)*(a:ℚ)):=by
   dsimp only[L,q]
   split_ifs<;>(push_cast;field_simp[wl.ne',l.ne',wt.ne'];ring)
  constructor
  ·intro u
   have p:(c.m== 0)=true:=beq_iff_eq.mpr u
   rw[if_pos p] at Q
   have hZ:c.unNum*(N:ℤ)*(a:ℤ)+q<0:=by
    simpa [q,B,decide_eq_true_eq] using decide_eq_true_eq.mp Q
   have w6:(b:ℚ)=1:=by dsimp[b];simp[p]
   rw[wa,w6,mul_one,mul_one]
   exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
  ·intro j
   have p:(c.m== 0)=false:=beq_false_of_ne (Nat.ne_of_gt j)
   rw[if_neg (by simp[p])] at Q
   have w1:0<c.δDen:=by by_contra h;simp[Nat.ne_of_gt j,show c.δDen=0 by omega] at h4
   have wF:(0:ℚ)<(c.δDen:ℚ):=by exact_mod_cast w1
   have hZ:=decide_eq_true_eq.mp Q
   have hv:=fwL 1 c.m c.s j e a (by exact_mod_cast ww)
   simp only[Int.cast_natCast] at hv
   have o:(b:ℚ)=(c.m:ℚ)*(c.m:ℚ):=by dsimp[b];simp[p]
   have wq:(bO8 c.m a:ℚ)=(N:ℚ)*(b:ℚ)*(8*(wY:ℚ)*(a:ℚ))*(a:ℚ):=by
    unfold bO8;rw[o];push_cast;ring
   have wh:L ((e:ℚ)/(a:ℚ))-(c.vx:ℚ)*aqM 1 c.m c.s ((e:ℚ)/(a:ℚ))=
     (((c.unNum:ℚ)*(N:ℚ)*(a:ℚ)+(q:ℚ)*(b:ℚ))*(8*(wY:ℚ)*(a:ℚ)) -
      (c.vx:ℚ)*(aS1 1 c.m c.s e a:ℚ)) /
     ((N:ℚ)*(b:ℚ)*(8*(wY:ℚ)*(a:ℚ))*(a:ℚ)):=by
    rw[wa,<- hv,wq]
    field_simp[wl.ne',l.ne',wt.ne',w0.ne']
   rw[wh]
   have wv:(0:ℚ)<(N:ℚ)*(b:ℚ)*(8*(wY:ℚ)*(a:ℚ))*(a:ℚ):=by positivity
   rw[show -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ))=-((c.vx:ℚ)*(c.δNum:ℚ))/(c.δDen:ℚ) by ring]
   rw[div_lt_div_iff₀ wv wF]
   have hQ:(((c.unNum:ℤ)*(N:ℤ)*(a:ℤ)+q*b)*(8*(wY:ℤ)*(a:ℤ)) -
     (c.vx:ℤ)*aS1 1 c.m c.s e a:ℚ)*(c.δDen:ℚ) <
     -((c.vx:ℚ)*(c.δNum:ℚ)*((N:ℚ)*(b:ℚ)*(8*(wY:ℚ)*(a:ℚ))*(a:ℚ))):=by
    have w3:((c.unNum*(N:ℤ)*(a:ℤ)+q*b)*(8*(wY:ℤ)*(a:ℤ)) -
      (c.vx:ℤ)*aS1 1 c.m c.s e a)*(c.δDen:ℤ) <
      -((c.vx:ℤ)*(c.δNum:ℤ)*((N:ℤ)*b*(8*(wY:ℤ)*(a:ℤ))*(a:ℤ))):=by
     simpa [q,B,b,p,decide_eq_true_eq] using hZ
    exact_mod_cast w3
   push_cast at hQ;linarith
 have wJ:=F c.cLoNum c.cLoDen wd wB
 have wH:=F c.cHiNum c.cHiDen wc wA
 constructor
 ·intro u
  have wj:c.vx=0:=by by_contra wC;simp[u,wC] at h3
  have G:L d<0:=by
   rw[w,r];exact u0C wX wZ (wJ.1 u) (wH.1 u)
  have xa:(0:ℚ)<=L d:=by simpa [wj,L] using z
  linarith
 ·intro j
  have p:(c.m== 0)=false:=beq_false_of_ne (Nat.ne_of_gt j)
  have ws:0<c.vx:=by by_contra h;simp[Nat.ne_of_gt j,show c.vx=0 by omega] at h4
  have wu:(0:ℚ)<(c.vx:ℚ):=by exact_mod_cast ws
  have wU:=u9G 1 c.m c.s j wQ wM C
  have G:L d-(c.vx:ℚ)*aqM 1 c.m c.s d < -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=by
   have wP:(1-t)*(L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))-(c.vx:ℚ)*aqM 1 c.m c.s ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))) +
     t*(L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))-(c.vx:ℚ)*aqM 1 c.m c.s ((c.cHiNum:ℚ)/(c.cHiDen:ℚ))) <
     -(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)):=
    u0C wX wZ (wJ.2 j) (wH.2 j)
   have wI:L d=(1-t)*L ((c.cLoNum:ℚ)/(c.cLoDen:ℚ))+t*L ((c.cHiNum:ℚ)/(c.cHiDen:ℚ)):=by
    rw[<- r,<- w]
   have wo:=mul_le_mul_of_nonneg_left wU wu.le
   linarith only[wP,wI,wo]
  have wE:(c.δNum:ℚ)/(c.δDen:ℚ) <
    aqM 1 c.m c.s d-(∑ i:Idx,al3 1 c.m c.s (k i))/(N:ℚ):=by
   have h1:(c.vx:ℚ)*((c.δNum:ℚ)/(c.δDen:ℚ)) <
     (c.vx:ℚ)*(aqM 1 c.m c.s d-(∑ i:Idx,al3 1 c.m c.s (k i))/(N:ℚ)):=by
    dsimp only[L] at G;linarith only[G,z]
   exact lt_of_mul_lt_mul_left h1 wu.le
  rw[if_neg (by simp[p])] at K
  simp only[Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at K
  refine⟨wE,K.1,fun h2=> ?_⟩
  rcases K.2 with wS | w7
  ·rw[h2] at wS;cases wS
  ·exact w7
