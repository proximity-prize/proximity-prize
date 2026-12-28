import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
namespace ubi
open Polynomial
open scoped BigOperators
def Jcl (m s:ℕ):ℕ :=
 ∑ q∈Finset.range (min (s+1) m),
  let mq:=m-q
  mq*(mq+1)/2
   + (if q+1<=s then mq*(mq+1)/2 else 0)
   + (if q+2<=s then (s-1-q)*mq else 0)
def udw (wY W s:ℕ):ℕ :=
 ∑ k∈Finset.range (s+1),
  ∑ r∈Finset.range 2,
   if k+r<=s then
    let cost:=k*(wY-1)+r*wY
    if cost<=W then
     let rem0:=W-cost
     let bmax:=rem0/(2*wY)
     let c0:=rem0/2+1
     (bmax+1)*c0-wY*bmax*(bmax+1)/2
    else 0
   else 0
def uqX (wY:ℕ) (W_q:ℚ) (s:ℕ):ℚ :=
 ∑ k∈Finset.range (s+1),
  ∑ r∈Finset.range 2,
   if k+r<=s then
    let u:=W_q-((k*(wY-1)+r*wY:ℕ):ℚ)
    let u1:=max 0 (u+(wY:ℚ))
    let u0:=max 0 u
    u1*u1/(8*(wY:ℚ))+u0/(2*(wY:ℚ))+1
   else 0
lemma Jot (wY rem:ℕ) (hwY:0<wY) :
  let bmax:=rem/(2*wY)
  let c0:=rem/2+1
  ∑ b∈Finset.range (bmax+1),((rem-2*b*wY)/2+1) =
   (bmax+1)*c0-wY*bmax*(bmax+1)/2:=by
 intro bmax c0
 have ab:∀ b∈Finset.range (bmax+1),
   (rem-2*b*wY)/2+1=c0-b*wY:=by
  intro b hb
  have ak:b<=bmax:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hmul:2*b*wY<=rem:=by
   have h1:b*(2*wY)<=rem/(2*wY)*(2*wY):=Nat.mul_le_mul_right _ ak
   have h2:rem/(2*wY)*(2*wY)<=rem:=Nat.div_mul_le_self rem (2*wY)
   linarith
  have hsub:(rem-2*b*wY)/2=rem/2-b*wY:=by
   have:2*b*wY=2*(b*wY):=by ring
   rw[this]
   omega
  have hle2:b*wY<=rem/2:=by
   have:2*(b*wY)<=rem:=by linarith
   omega
  dsimp[c0];omega
 rw[Finset.sum_congr rfl ab]
 have a9:wY*bmax*(bmax+1)/2<=(bmax+1)*c0:=by
  have h1:bmax*wY<=rem/2:=by
   have h0:2*(bmax*wY)<=rem:=by
    have:=Nat.div_mul_le_self rem (2*wY)
    dsimp[bmax] at *;linarith
   omega
  have h2:wY*bmax*(bmax+1)/2<=bmax*wY*(bmax+1):=by
   have:wY*bmax*(bmax+1)=bmax*wY*(bmax+1):=by ring
   rw[this]
   exact Nat.div_le_self _ 2
  have h3:bmax*wY*(bmax+1)<=(bmax+1)*c0:=by
   dsimp[c0]
   nlinarith
  omega
 have a7:∀ n:ℕ,n<=bmax+1 →
   (∑ b∈Finset.range n,((c0-b*wY:ℕ):ℤ)) =
    (n:ℤ)*c0-(wY:ℤ)*((n*(n-1)/2:ℕ):ℤ):=by
  intro n hn
  induction n with
  | zero => simp
  | succ m ih =>
    rw[Finset.sum_range_succ,ih (by omega)]
    have ai:m*wY<=c0:=by
     have al:m<=bmax:=by omega
     have h0:2*(bmax*wY)<=rem:=by
      have:=Nat.div_mul_le_self rem (2*wY)
      dsimp[bmax] at *;linarith
     have hmw:m*wY<=bmax*wY:=Nat.mul_le_mul_right wY al
     dsimp[c0];omega
    have aj:(m+1)*m/2=m*(m-1)/2+m:=by
     cases m with
     | zero => simp
     | succ k =>
       simp only[Nat.add_sub_cancel]
       rw[show (k+1+1)*(k+1)=(k+1)*k+2*(k+1) by ring]
       omega
    rw[Nat.add_sub_cancel,aj,Nat.cast_sub ai]
    push_cast
    ring
 have a8:((wY*bmax*(bmax+1)/2:ℕ):ℤ) =
   (wY:ℤ)*(((bmax+1)*bmax/2:ℕ):ℤ):=by
  have h1:2∣(bmax+1)*bmax:=by
   rw[mul_comm];exact even_iff_two_dvd.mp (Nat.even_mul_succ_self bmax)
  have h2:wY*bmax*(bmax+1)/2=wY*((bmax+1)*bmax/2):=by
   rw[show wY*bmax*(bmax+1)=wY*((bmax+1)*bmax) by ring]
   exact Nat.mul_div_assoc wY h1
  rw[h2];push_cast;rfl
 have hZ:((∑ b∈Finset.range (bmax+1),(c0-b*wY):ℕ):ℤ) =
   (((bmax+1)*c0-wY*bmax*(bmax+1)/2:ℕ):ℤ):=by
  rw[Nat.cast_sum,a7 (bmax+1) le_rfl,Nat.add_sub_cancel,Nat.cast_sub a9,a8]
  push_cast;ring
 exact_mod_cast hZ
lemma bU (wY rem:ℕ) (ao:0<wY) :
  let bmax:=rem/(2*wY)
  let c0:=rem/2+1
  (((bmax+1)*c0-wY*bmax*(bmax+1)/2:ℕ):ℚ)<=
   ((rem:ℚ)+wY) ^ 2/(8*wY)+(rem:ℚ)/(2*wY)+1:=by
 intro bmax c0
 have hwQ:(0:ℚ)<wY:=by exact_mod_cast ao
 have hdiv:2*wY*bmax+rem % (2*wY)=rem:=Nat.div_add_mod rem (2*wY)
 have hmod_lt:rem % (2*wY)<2*wY:=Nat.mod_lt rem (by omega)
 have a7:wY*bmax*(bmax+1)/2<=(bmax+1)*c0:=by
  have h1:bmax*wY<=rem/2:=by
   have:2*(bmax*wY)<=rem:=by
    rw[show 2*(bmax*wY)=2*wY*bmax by ring]
    exact Nat.mul_div_le rem (2*wY)
   omega
  have h2:wY*bmax*(bmax+1)/2<=bmax*wY*(bmax+1):=by
   rw[show wY*bmax*(bmax+1)=bmax*wY*(bmax+1) by ring]
   exact Nat.div_le_self _ 2
  dsimp[c0];nlinarith
 have ai:2∣wY*bmax*(bmax+1):=by
  obtain ⟨t,ht⟩:=Nat.even_mul_succ_self bmax
  refine ⟨wY*t,?_⟩
  calc
   wY*bmax*(bmax+1)=wY*(bmax*(bmax+1)):=by ring
   _=wY*(t+t):=by rw[ht]
   _=2*(wY*t):=by ring
 have ab:(((bmax+1)*c0-wY*bmax*(bmax+1)/2:ℕ):ℚ) =
   ((bmax:ℚ)+1)*(c0:ℚ)-(wY:ℚ)*(bmax:ℚ)*((bmax:ℚ)+1)/2:=by
  rw[Nat.cast_sub a7]
  have a9:((wY*bmax*(bmax+1)/2:ℕ):ℚ) =
    (wY:ℚ)*(bmax:ℚ)*((bmax:ℚ)+1)/2:=by
   obtain ⟨k,hk⟩:=ai
   rw[hk,Nat.mul_div_right _ (by norm_num)]
   have hkQ:(2:ℚ)*(k:ℚ)=(wY:ℚ)*(bmax:ℚ)*((bmax:ℚ)+1):=by
    exact_mod_cast hk.symm
   linarith
  rw[a9];push_cast;ring
 rw[ab]
 set r:ℚ:=(rem:ℚ)-2*(wY:ℚ)*(bmax:ℚ)
 have hr_lo:0<=r:=by
  have:(2*wY*bmax:ℕ)<=rem:=by omega
  have:(2:ℚ)*wY*bmax<=rem:=by exact_mod_cast this
  dsimp[r];linarith
 have a8:(c0:ℚ)<=(rem:ℚ)/2+1:=by
  have:2*(rem/2)<=rem:=Nat.mul_div_le rem 2
  have hQ:(2:ℚ)*((rem/2:ℕ):ℚ)<=rem:=by exact_mod_cast this
  dsimp[c0];push_cast;linarith
 have hbmax_le:(bmax:ℚ)<=(rem:ℚ)/(2*wY):=by
  rw[le_div_iff₀ (by positivity)]
  have:(2*wY*bmax:ℕ)<=rem:=by omega
  have hQ:(2:ℚ)*wY*bmax<=rem:=by exact_mod_cast this
  linarith
 have hident :
   ((rem:ℚ)+wY) ^ 2/(8*wY)+(rem:ℚ)/(2*wY)+1 -
    (((bmax:ℚ)+1)*((rem:ℚ)/2+1)-(wY:ℚ)*(bmax:ℚ)*((bmax:ℚ)+1)/2) =
   (r-(wY:ℚ)) ^ 2/(8*(wY:ℚ))+((rem:ℚ)/(2*(wY:ℚ))-(bmax:ℚ)):=by
  dsimp[r]
  field_simp
  ring
 have h1:((bmax:ℚ)+1)*(c0:ℚ)<=((bmax:ℚ)+1)*((rem:ℚ)/2+1):=
  mul_le_mul_of_nonneg_left a8 (by positivity)
 have hsq:0<=(r-(wY:ℚ)) ^ 2/(8*(wY:ℚ)):=by positivity
 linarith
theorem JrD (wY W s:ℕ) (W_q:ℚ) (a8:0<wY) (hW:(W:ℚ)<=W_q) :
  (udw wY W s:ℚ)<=uqX wY W_q s:=by
 unfold udw uqX
 rw[Nat.cast_sum]
 apply Finset.sum_le_sum
 intro k _
 rw[Nat.cast_sum]
 apply Finset.sum_le_sum
 intro r _
 split_ifs with hkr
 ·by_cases hcost:k*(wY-1)+r*wY<=W
  ·simp only[hcost,↓reduceIte]
   have ab:=bU wY (W-(k*(wY-1)+r*wY)) a8
   dsimp only at ab
   set cost:=k*(wY-1)+r*wY
   set u:=W_q-(cost:ℚ)
   have a7:((W-cost:ℕ):ℚ)<=u:=by
    rw[Nat.cast_sub hcost];dsimp[u];linarith
   have hrem_nn:(0:ℚ)<=((W-cost:ℕ):ℚ):=Nat.cast_nonneg _
   have aj:((W-cost:ℕ):ℚ)<=max 0 u:=le_max_of_le_right a7
   have hu1:((W-cost:ℕ):ℚ)+wY<=max 0 (u+wY):=
    le_max_of_le_right (by linarith)
   have ai:(0:ℚ)<wY:=by exact_mod_cast a8
   have hsq:(((W-cost:ℕ):ℚ)+wY) ^ 2<=(max 0 (u+wY)) ^ 2:=by
    nlinarith
   have hdiv1:(((W-cost:ℕ):ℚ)+wY) ^ 2/(8*wY)<=
     max 0 (u+wY)*max 0 (u+wY)/(8*wY):=by
    rw[← sq];exact div_le_div_of_nonneg_right hsq (by positivity)
   have hdiv2:((W-cost:ℕ):ℚ)/(2*wY)<=max 0 u/(2*wY):=
    div_le_div_of_nonneg_right aj (by positivity)
   linarith
  ·simp only[hcost,↓reduceIte,Nat.cast_zero]
   have ai:(0:ℚ)<wY:=by exact_mod_cast a8
   have h1:0<=max (0:ℚ) (W_q-((k*(wY-1)+r*wY:ℕ):ℚ)+wY) *
     max 0 (W_q-((k*(wY-1)+r*wY:ℕ):ℚ)+wY)/(8*wY):=by positivity
   have h2:0<=max (0:ℚ) (W_q-((k*(wY-1)+r*wY:ℕ):ℚ))/(2*wY):=by positivity
   linarith
 ·simp
theorem JrE (wY s:ℕ) (ao:0<wY) (a b t:ℚ) (am:0<=t) (ht1:t<=1) :
  uqX wY ((1-t)*a+t*b) s<=
   (1-t)*uqX wY a s+t*uqX wY b s:=by
 have hwQ:(0:ℚ)<wY:=by exact_mod_cast ao
 set t1:=1-t
 have aj:0<=t1:=by dsimp[t1];linarith
 have ab:t1+t=1:=by dsimp[t1];ring
 unfold uqX
 rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
 apply Finset.sum_le_sum;intro k _
 rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
 apply Finset.sum_le_sum;intro r _
 split_ifs with hkr
 ·dsimp only
  set c:ℚ:=((k*(wY-1)+r*wY:ℕ):ℚ)
  have a7:∀ (u v:ℚ),max 0 (t1*u+t*v)<=t1*max 0 u+t*max 0 v:=by
   intro u v;apply max_le
   ·positivity
   ·have:=mul_le_mul_of_nonneg_left (le_max_right 0 u) aj
    have:=mul_le_mul_of_nonneg_left (le_max_right 0 v) am
    linarith
  have a8:∀ (p q:ℚ),(t1*p+t*q) ^ 2<=t1*p ^ 2+t*q ^ 2:=by
   intro p q
   have hdiff:t1*p ^ 2+t*q ^ 2-(t1*p+t*q) ^ 2=t1*t*(p-q) ^ 2:=by
    dsimp[t1];ring
   have:0<=t1*t*(p-q) ^ 2:=by positivity
   linarith
  have al:t1*a+t*b-c=t1*(a-c)+t*(b-c):=by dsimp[t1];ring
  have ap:t1*a+t*b-c+wY=t1*(a-c+wY)+t*(b-c+wY):=by dsimp[t1];ring
  have a9:max 0 (t1*a+t*b-c)<=t1*max 0 (a-c)+t*max 0 (b-c):=by
   rw[al];exact a7 _ _
  have hlin1:max 0 (t1*a+t*b-c+wY)<=t1*max 0 (a-c+wY)+t*max 0 (b-c+wY):=by
   rw[ap];exact a7 _ _
  have ai:max 0 (t1*a+t*b-c+wY)*max 0 (t1*a+t*b-c+wY)<=
    t1*(max 0 (a-c+wY)*max 0 (a-c+wY)) +
    t*(max 0 (b-c+wY)*max 0 (b-c+wY)):=by
   have hm1:0<=max 0 (t1*a+t*b-c+wY):=le_max_left _ _
   have hstep:max 0 (t1*a+t*b-c+wY) ^ 2<=(t1*max 0 (a-c+wY)+t*max 0 (b-c+wY)) ^ 2:=by
    nlinarith
   have hstep2:=a8 (max 0 (a-c+wY)) (max 0 (b-c+wY))
   nlinarith
  have hd1:max 0 (t1*a+t*b-c+wY)*max 0 (t1*a+t*b-c+wY)/(8*wY)<=
    t1*(max 0 (a-c+wY)*max 0 (a-c+wY)/(8*wY)) +
    t*(max 0 (b-c+wY)*max 0 (b-c+wY)/(8*wY)):=by
   have:=div_le_div_of_nonneg_right ai (by positivity:(0:ℚ)<=8*wY)
   linarith [show (t1*(max 0 (a-c+wY)*max 0 (a-c+wY)) +
     t*(max 0 (b-c+wY)*max 0 (b-c+wY)))/(8*wY) =
     t1*(max 0 (a-c+wY)*max 0 (a-c+wY)/(8*wY)) +
     t*(max 0 (b-c+wY)*max 0 (b-c+wY)/(8*wY)) by ring]
  have hd2:max 0 (t1*a+t*b-c)/(2*wY)<=
    t1*(max 0 (a-c)/(2*wY))+t*(max 0 (b-c)/(2*wY)):=by
   have:=div_le_div_of_nonneg_right a9 (by positivity:(0:ℚ)<=2*wY)
   linarith [show (t1*max 0 (a-c)+t*max 0 (b-c))/(2*wY) =
     t1*(max 0 (a-c)/(2*wY))+t*(max 0 (b-c)/(2*wY)) by ring]
  nlinarith [ab]
 ·simp
def bT (m s q:ℕ):ℕ :=
 let mq:=m-q
 mq*(mq+1)/2
  + (if q+1<=s then mq*(mq+1)/2 else 0)
  + (if q+2<=s then (s-1-q)*mq else 0)
lemma bX {m s q:ℕ} (hq:m<=q):bT m s q=0:=by
 unfold bT
 have:m-q=0:=Nat.sub_eq_zero_of_le hq
 simp[this]
lemma bS (m s:ℕ) :
  Jcl m s = ∑ q∈Finset.range (s+1),bT m s q:=by
 unfold Jcl
 apply Finset.sum_subset (Finset.range_mono (Nat.min_le_left (s+1) m))
 intro q hq hnot
 have hm:m<=q:=by
  rw[Finset.mem_range] at hq hnot
  omega
 exact bX hm
lemma u04 (s:ℕ) {n1 n2:ℕ} (h:n1<=n2) :
  Jcl n1 s<=Jcl n2 s:=by
 rw[bS n1,bS n2]
 apply Finset.sum_le_sum
 intro q _
 unfold bT
 dsimp only
 have hsub:n1-q<=n2-q:=Nat.sub_le_sub_right h q
 have htri:(n1-q)*(n1-q+1)/2<=(n2-q)*(n2-q+1)/2:=
  Nat.div_le_div_right (Nat.mul_le_mul hsub (Nat.add_le_add_right hsub 1))
 have hlin:(s-1-q)*(n1-q)<=(s-1-q)*(n2-q):=Nat.mul_le_mul_left _ hsub
 split_ifs<;>omega
lemma Jor (m:ℕ) {s1 s2:ℕ} (h:s1<=s2) :
  Jcl m s1<=Jcl m s2:=by
 rw[bS m s1,bS m s2]
 calc
  ∑ q∈Finset.range (s1+1),bT m s1 q
   <= ∑ q∈Finset.range (s1+1),bT m s2 q:=by
    apply Finset.sum_le_sum
    intro q _
    unfold bT
    dsimp only
    split_ifs<;>try omega
    ·have:s1-1-q<=s2-1-q:=by omega
     have:=Nat.mul_le_mul_right (m-q) this
     omega
  _<= ∑ q∈Finset.range (s2+1),bT m s2 q:=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
section ContactRing
variable {A:Type*} [CommRing A]
abbrev Jas (A:Type*) [CommRing A]:=Polynomial (Polynomial A)
abbrev Jf9 (A:Type*) [CommRing A]:=Polynomial (Jas A)
noncomputable def dXBi (g:Jas A):Jas A:=
 ∑ j∈g.support,monomial j (g.coeff j).derivative
lemma um8 {ι:Type*} {R:Type*} [Semiring R] (s:Finset ι) (f:ι ->R[X]) (n:ℕ) :
  (∑ i∈s,f i).coeff n = ∑ i∈s,(f i).coeff n:=by
 simpa using map_sum (Polynomial.lcoeff R n) f s
lemma udi {ι:Type*} {R:Type*} [Semiring R] (s:Finset ι) (f:ι ->R[X]) (n:ℕ) :
  (∑ i∈s,f i).coeff n = ∑ i∈s,(f i).coeff n:=
 um8 s f n
lemma coeff_dXBi (g:Jas A) (j:ℕ):(dXBi g).coeff j=(g.coeff j).derivative:=by
 classical
 unfold dXBi
 rw[um8]
 by_cases hj:j∈g.support
 ·rw[Finset.sum_eq_single j]
  ·simp
  ·intro k _ a7;simp[a7]
  ·intro hnot;exact absurd hj hnot
 ·have h0:g.coeff j=0:=by simpa [mem_support_iff] using hj
  rw[h0,derivative_zero]
  apply Finset.sum_eq_zero
  intro k hk
  have a7:k≠j:=fun h => hj (h ▸ hk)
  simp[a7]
lemma Jg1 (f g:Jas A):dXBi (f+g)=dXBi f+dXBi g:=by
 ext j i;simp[coeff_dXBi]
lemma dXBi_mul (f g:Jas A):dXBi (f*g)=dXBi f*g+f*dXBi g:=by
 apply Polynomial.ext;intro j
 simp only[coeff_dXBi,coeff_add,coeff_mul,derivative_sum,derivative_mul]
 rw[Finset.sum_add_distrib]
noncomputable def JfU (Q:Jf9 A):Jf9 A:=
 (∑ k∈Q.support,monomial k (dXBi (Q.coeff k))) +
 (∑ k∈Q.support,monomial (k+1) (Q.coeff k).derivative)
lemma uhv (Q:Jf9 A) (k:ℕ) :
  (JfU Q).coeff k =
   dXBi (Q.coeff k)+(if k=0 then 0 else (Q.coeff (k-1)).derivative):=by
 classical
 unfold JfU
 rw[coeff_add,um8,um8]
 congr 1
 ·by_cases hk:k∈Q.support
  ·rw[Finset.sum_eq_single k]
   ·simp
   ·intro j _ a7;simp[a7]
   ·intro hnot;exact absurd hk hnot
  ·have h0:Q.coeff k=0:=by simpa [mem_support_iff] using hk
   rw[h0]
   have a8:dXBi (0:Jas A)=0:=by ext j i;simp[coeff_dXBi]
   rw[a8]
   apply Finset.sum_eq_zero
   intro j hj
   have a7:j≠k:=fun h => hk (h ▸ hj)
   simp[a7]
 ·cases k with
  | zero =>
    simp
  | succ k' =>
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    by_cases hk:k'∈Q.support
    ·rw[Finset.sum_eq_single k']
     ·simp
     ·intro j _ a7;simp[a7]
     ·intro hnot;exact absurd hk hnot
    ·have h0:Q.coeff k'=0:=by simpa [mem_support_iff] using hk
     rw[h0,derivative_zero]
     apply Finset.sum_eq_zero
     intro j hj
     have a7:j≠k':=fun h => hk (h ▸ hj)
     simp[a7]
lemma u37 (P Q:Jf9 A) :
  JfU (P+Q)=JfU P+JfU Q:=by
 ext k j i
 simp only[uhv,coeff_add,Jg1,derivative_add]
 split_ifs<;>(simp;try ring)
lemma urS (P Q:Jf9 A) :
  JfU (P*Q)=JfU P*Q+P*JfU Q:=by
 apply Polynomial.ext;intro k
 simp only[uhv,coeff_add,coeff_mul]
 have a7:dXBi (∑ x∈Finset.antidiagonal k,P.coeff x.1*Q.coeff x.2) =
   (∑ x∈Finset.antidiagonal k,dXBi (P.coeff x.1)*Q.coeff x.2) +
   (∑ x∈Finset.antidiagonal k,P.coeff x.1*dXBi (Q.coeff x.2)):=by
  have hlin:∀ (s:Finset (ℕ × ℕ)) (f:ℕ × ℕ ->Jas A),
    dXBi (∑ x∈s,f x) = ∑ x∈s,dXBi (f x):=by
   intro s f
   classical
   induction s using Finset.induction_on with
   | empty => ext j i;simp[coeff_dXBi]
   | insert a s ha ih => rw[Finset.sum_insert ha,Jg1,ih,Finset.sum_insert ha]
  rw[hlin]
  simp_rw[dXBi_mul]
  rw[Finset.sum_add_distrib]
 rw[a7]
 cases k with
 | zero =>
   simp[Finset.Nat.antidiagonal_zero]
 | succ k' =>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,derivative_sum,derivative_mul]
   rw[Finset.sum_add_distrib]
   have h1 : ∑ x∈Finset.antidiagonal (k'+1),
     (dXBi (P.coeff x.1)+if x.1=0 then 0 else (P.coeff (x.1-1)).derivative)*Q.coeff x.2 =
     (∑ x∈Finset.antidiagonal (k'+1),dXBi (P.coeff x.1)*Q.coeff x.2) +
     (∑ x∈Finset.antidiagonal k',(P.coeff x.1).derivative*Q.coeff x.2):=by
    simp_rw[add_mul]
    rw[Finset.sum_add_distrib]
    congr 1
    rw[Finset.Nat.sum_antidiagonal_succ]
    simp
   have h2 : ∑ x∈Finset.antidiagonal (k'+1),
     P.coeff x.1*(dXBi (Q.coeff x.2)+if x.2=0 then 0 else (Q.coeff (x.2-1)).derivative) =
     (∑ x∈Finset.antidiagonal (k'+1),P.coeff x.1*dXBi (Q.coeff x.2)) +
     (∑ x∈Finset.antidiagonal k',P.coeff x.1*(Q.coeff x.2).derivative):=by
    simp_rw[mul_add]
    rw[Finset.sum_add_distrib]
    congr 1
    rw[Finset.Nat.sum_antidiagonal_succ']
    simp
   rw[h1,h2]
   ring
noncomputable def wdeg (wY:ℕ) (Q:Jf9 A):ℕ :=
 Q.support.sup fun k =>
  (Q.coeff k).support.sup fun j =>
   ((Q.coeff k).coeff j).support.sup fun i =>
    i+j*wY+k*(wY-1)
lemma ug4 (wY W:ℕ) (Q:Jf9 A) :
  wdeg wY Q<=W ↔
   ∀ k j i,((Q.coeff k).coeff j).coeff i≠0->i+j*wY+k*(wY-1)<=W:=by
 unfold wdeg
 simp only[Finset.sup_le_iff,mem_support_iff]
 constructor
 ·intro h k j i hi
  have hj:(Q.coeff k).coeff j≠0:=fun h0 => hi (by simp[h0])
  have hk:Q.coeff k≠0:=fun h0 => hj (by simp[h0])
  exact h k hk j hj i hi
 ·intro h k _ j _ i hi
  exact h k j i hi
theorem JoT (wY:ℕ) (ab:1<=wY) (Q:Jf9 A)
  (ai:JfU Q≠0) :
  wdeg wY (JfU Q)+1<=wdeg wY Q:=by
 have hle:wdeg wY (JfU Q)<=wdeg wY Q-1:=by
  rw[ug4]
  intro k j i hne
  rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative] at hne
  by_cases h1:((Q.coeff k).coeff j).coeff (i+1)*((i:A)+1)≠0
  ·have a8:((Q.coeff k).coeff j).coeff (i+1)≠0:=left_ne_zero_of_mul h1
   have hw:=(ug4 wY (wdeg wY Q) Q).mp le_rfl k j (i+1) a8
   omega
  ·push Not at h1
   rw[h1,zero_add] at hne
   cases k with
   | zero => simp at hne
   | succ k' =>
     simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative] at hne
     rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C] at hne
     have a8:((Q.coeff k').coeff (j+1)).coeff i≠0:=left_ne_zero_of_mul hne
     have hw:=(ug4 wY (wdeg wY Q) Q).mp le_rfl k' (j+1) i a8
     have:i+(j+1)*wY+k'*(wY-1)=i+j*wY+(k'+1)*(wY-1)+1:=by
      zify [ab];ring
     omega
 have hpos:1<=wdeg wY Q:=by
  by_contra h0
  have a9:wdeg wY Q=0:=by omega
  apply ai
  ext k j i
  rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative,coeff_zero]
  have a7:∀ k' j' i',1<=i'+j'*wY+k'*(wY-1) →
    ((Q.coeff k').coeff j').coeff i'=0:=by
   intro k' j' i' hge
   by_contra a8
   have:=(ug4 wY 0 Q).mp (by rw[a9]) k' j' i' a8
   omega
  have hA:((Q.coeff k).coeff j).coeff (i+1)=0:=a7 k j (i+1) (by omega)
  rw[hA,zero_mul,zero_add]
  cases k with
  | zero => simp
  | succ k' =>
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative]
    rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C]
    have hB:((Q.coeff k').coeff (j+1)).coeff i=0:=a7 k' (j+1) i (by nlinarith)
    rw[hB,zero_mul,coeff_zero,coeff_zero]
 omega
theorem wdeg_mul [IsDomain A] (wY:ℕ) {P Q:Jf9 A} (hP:P≠0) (hQ:Q≠0) :
  wdeg wY (P*Q)=wdeg wY P+wdeg wY Q:=by
 apply le_antisymm
 ·rw[ug4]
  intro k j i hne
  rw[coeff_mul,um8,um8] at hne
  obtain ⟨⟨k1,k2⟩,hk12,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
  rw[coeff_mul,um8] at hne1
  obtain ⟨⟨j1,j2⟩,hj12,hne2⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
  rw[coeff_mul] at hne2
  obtain ⟨⟨i1,i2⟩,hi12,a9⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne2
  have aF:((P.coeff k1).coeff j1).coeff i1≠0:=left_ne_zero_of_mul a9
  have hq2:((Q.coeff k2).coeff j2).coeff i2≠0:=right_ne_zero_of_mul a9
  have hwP:=(ug4 wY (wdeg wY P) P).mp le_rfl k1 j1 i1 aF
  have hwQ:=(ug4 wY (wdeg wY Q) Q).mp le_rfl k2 j2 i2 hq2
  have hk:=Finset.mem_antidiagonal.mp hk12
  have hj:=Finset.mem_antidiagonal.mp hj12
  have hi:=Finset.mem_antidiagonal.mp hi12
  have:i+j*wY+k*(wY-1) =
    (i1+j1*wY+k1*(wY-1))+(i2+j2*wY+k2*(wY-1)):=by
   rw[← hk,← hj,← hi];ring
  omega
 ·
  classical
  let supp3 (F:Jf9 A):Finset (ℕ × ℕ × ℕ):=
   F.support.biUnion fun k =>
    (F.coeff k).support.biUnion fun j =>
     ((F.coeff k).coeff j).support.image fun i => (k,j,i)
  have a7:∀ (F:Jf9 A) (k j i:ℕ),
    (k,j,i)∈supp3 F↔((F.coeff k).coeff j).coeff i≠0:=by
   intro F k j i
   simp only[supp3,Finset.mem_biUnion,Finset.mem_image,mem_support_iff,Prod.mk.injEq]
   constructor
   ·rintro ⟨k',_,j',_,i',hi',rfl,rfl,rfl⟩;exact hi'
   ·intro hi
    have hj:(F.coeff k).coeff j≠0:=fun h => hi (by simp[h])
    have hk:F.coeff k≠0:=fun h => hj (by simp[h])
    exact ⟨k,hk,j,hj,i,hi,rfl,rfl,rfl⟩
  have a9:∀ (F:Jf9 A),F≠0->(supp3 F).Nonempty:=by
   intro F hF
   have hk:F.support.Nonempty:=Polynomial.support_nonempty.mpr hF
   obtain ⟨k,hk'⟩:=hk
   have hj:(F.coeff k).support.Nonempty:=
    Polynomial.support_nonempty.mpr (mem_support_iff.mp hk')
   obtain ⟨j,hj'⟩:=hj
   have hi:((F.coeff k).coeff j).support.Nonempty:=
    Polynomial.support_nonempty.mpr (mem_support_iff.mp hj')
   obtain ⟨i,hi'⟩:=hi
   exact ⟨(k,j,i),(a7 F k j i).mpr (mem_support_iff.mp hi')⟩
  let key (p:ℕ × ℕ × ℕ):ℕ × ℕ × ℕ :=
   (p.2.2+p.2.1*wY+p.1*(wY-1),p.1,p.2.1)
  have hkey_inj:∀ p q:ℕ × ℕ × ℕ,key p=key q->p=q:=by
   rintro ⟨k1,j1,i1⟩ ⟨k2,j2,i2⟩ h
   simp only[key,Prod.mk.injEq] at h
   obtain ⟨hw,rfl,rfl⟩:=h
   have:i1=i2:=by omega
   subst this;rfl
  let score (p:ℕ × ℕ × ℕ):ℕ ×ₗ ℕ ×ₗ ℕ :=
   toLex (p.2.2+p.2.1*wY+p.1*(wY-1),toLex (p.1,p.2.1))
  have ai:∀ p q:ℕ × ℕ × ℕ,
    let pq:=(p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)
    (pq.2.2+pq.2.1*wY+pq.1*(wY-1)) =
     (p.2.2+p.2.1*wY+p.1*(wY-1))+(q.2.2+q.2.1*wY+q.1*(wY-1)):=by
   rintro ⟨k1,j1,i1⟩ ⟨k2,j2,i2⟩;dsimp;ring
  obtain ⟨pM,aj,a8⟩:=Finset.exists_max_image (supp3 P) score (a9 P hP)
  obtain ⟨qM,ak,ab⟩:=Finset.exists_max_image (supp3 Q) score (a9 Q hQ)
  have aL:wdeg wY P=pM.2.2+pM.2.1*wY+pM.1*(wY-1):=by
   apply le_antisymm
   ·rw[ug4]
    intro k j i hne
    have aH:=a8 (k,j,i) ((a7 P k j i).mpr hne)
    exact (Prod.Lex.le_iff.mp aH).elim (fun h => le_of_lt h) (fun h => h.1.le)
   ·exact (ug4 wY (wdeg wY P) P).mp le_rfl pM.1 pM.2.1 pM.2.2 ((a7 P _ _ _).mp aj)
  have aM:wdeg wY Q=qM.2.2+qM.2.1*wY+qM.1*(wY-1):=by
   apply le_antisymm
   ·rw[ug4]
    intro k j i hne
    have aH:=ab (k,j,i) ((a7 Q k j i).mpr hne)
    exact (Prod.Lex.le_iff.mp aH).elim (fun h => le_of_lt h) (fun h => h.1.le)
   ·exact (ug4 wY (wdeg wY Q) Q).mp le_rfl qM.1 qM.2.1 qM.2.2 ((a7 Q _ _ _).mp ak)
  have al:(((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2+qM.2.2)≠0:=by
   have am:∀ k1 k2 j1 j2 i1 i2,
     k1+k2=pM.1+qM.1->j1+j2=pM.2.1+qM.2.1->i1+i2=pM.2.2+qM.2.2 →
     ((P.coeff k1).coeff j1).coeff i1*((Q.coeff k2).coeff j2).coeff i2≠0 →
     (k1,j1,i1)=pM/\(k2,j2,i2)=qM:=by
    intro k1 k2 j1 j2 i1 i2 hk hj hi hprod
    have aF:(k1,j1,i1)∈supp3 P:=(a7 P _ _ _).mpr (left_ne_zero_of_mul hprod)
    have hq2:(k2,j2,i2)∈supp3 Q:=(a7 Q _ _ _).mpr (right_ne_zero_of_mul hprod)
    have aB:=a8 (k1,j1,i1) aF
    have aC:=ab (k2,j2,i2) hq2
    have hw1:i1+j1*wY+k1*(wY-1)<=pM.2.2+pM.2.1*wY+pM.1*(wY-1):=
     (Prod.Lex.le_iff.mp aB).elim le_of_lt (fun h => h.1.le)
    have hw2:i2+j2*wY+k2*(wY-1)<=qM.2.2+qM.2.1*wY+qM.1*(wY-1):=
     (Prod.Lex.le_iff.mp aC).elim le_of_lt (fun h => h.1.le)
    have hweq:(i1+j1*wY+k1*(wY-1))+(i2+j2*wY+k2*(wY-1)) =
      (pM.2.2+pM.2.1*wY+pM.1*(wY-1))+(qM.2.2+qM.2.1*wY+qM.1*(wY-1)):=by
     have:(i1+i2)+(j1+j2)*wY+(k1+k2)*(wY-1) =
       (pM.2.2+qM.2.2)+(pM.2.1+qM.2.1)*wY+(pM.1+qM.1)*(wY-1):=by
      rw[hi,hj,hk]
     linarith
    have aD:i1+j1*wY+k1*(wY-1)=pM.2.2+pM.2.1*wY+pM.1*(wY-1):=by omega
    have aJ:i2+j2*wY+k2*(wY-1)=qM.2.2+qM.2.1*wY+qM.1*(wY-1):=by omega
    have aq:toLex (k1,j1)<=toLex (pM.1,pM.2.1):=by
     rcases Prod.Lex.le_iff.mp aB with hlt|⟨_,h2⟩
     ·exfalso;dsimp[score] at hlt;omega
     ·exact h2
    have ap:toLex (k2,j2)<=toLex (qM.1,qM.2.1):=by
     rcases Prod.Lex.le_iff.mp aC with hlt|⟨_,h2⟩
     ·exfalso;dsimp[score] at hlt;omega
     ·exact h2
    have hk1le:k1<=pM.1:=(Prod.Lex.le_iff.mp aq).elim le_of_lt (fun h => h.1.le)
    have hk2le:k2<=qM.1:=(Prod.Lex.le_iff.mp ap).elim le_of_lt (fun h => h.1.le)
    have av:k1=pM.1:=by omega
    have aw:k2=qM.1:=by omega
    have hj1le:j1<=pM.2.1:=by
     rcases Prod.Lex.le_iff.mp aq with hlt|⟨_,h2⟩
     ·exfalso;simp at hlt;omega
     ·exact h2
    have hj2le:j2<=qM.2.1:=by
     rcases Prod.Lex.le_iff.mp ap with hlt|⟨_,h2⟩
     ·exfalso;simp at hlt;omega
     ·exact h2
    have ao:j1=pM.2.1:=by omega
    have aA:j2=qM.2.1:=by omega
    have aI:i1=pM.2.2:=by rw[av,ao] at aD;omega
    have aG:i2=qM.2.2:=by rw[aw,aA] at aJ;omega
    exact ⟨Prod.ext av (Prod.ext ao aI),Prod.ext aw (Prod.ext aA aG)⟩
   rw[coeff_mul,um8,um8]
   rw[Finset.sum_eq_single (pM.1,qM.1)]
   ·rw[coeff_mul,um8]
    rw[Finset.sum_eq_single (pM.2.1,qM.2.1)]
    ·rw[coeff_mul]
     rw[Finset.sum_eq_single (pM.2.2,qM.2.2)]
     ·exact mul_ne_zero ((a7 P _ _ _).mp aj) ((a7 Q _ _ _).mp ak)
     ·intro x hx hne
      by_contra hnz
      have:=am pM.1 qM.1 pM.2.1 qM.2.1 x.1 x.2 rfl rfl (Finset.mem_antidiagonal.mp hx) hnz
      exact hne (Prod.ext (congrArg (fun t => t.2.2) this.1) (congrArg (fun t => t.2.2) this.2))
     ·intro hnot;simp at hnot
    ·intro y hy hne
     rw[coeff_mul]
     apply Finset.sum_eq_zero
     intro x hx
     by_contra hnz
     have:=am pM.1 qM.1 y.1 y.2 x.1 x.2 rfl (Finset.mem_antidiagonal.mp hy) (Finset.mem_antidiagonal.mp hx) hnz
     exact hne (Prod.ext (congrArg (fun t => t.2.1) this.1) (congrArg (fun t => t.2.1) this.2))
    ·intro hnot;simp at hnot
   ·intro z hz hne
    rw[coeff_mul,um8]
    apply Finset.sum_eq_zero
    intro y hy
    rw[coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    by_contra hnz
    have:=am z.1 z.2 y.1 y.2 x.1 x.2 (Finset.mem_antidiagonal.mp hz)
     (Finset.mem_antidiagonal.mp hy) (Finset.mem_antidiagonal.mp hx) hnz
    exact hne (Prod.ext (congrArg (fun t => t.1) this.1) (congrArg (fun t => t.1) this.2))
   ·intro hnot;simp at hnot
  have hlb:=(ug4 wY (wdeg wY (P*Q)) (P*Q)).mp le_rfl
   (pM.1+qM.1) (pM.2.1+qM.2.1) (pM.2.2+qM.2.2) al
  rw[aL,aM]
  have:=ai pM qM
  dsimp at this
  omega
theorem Jp0 [IsDomain A] (wY:ℕ) (a8:1<=wY) {F:Jf9 A} (hF:F≠0) :
  F∣JfU F↔JfU F=0:=by
 constructor
 ·rintro ⟨G,hG⟩
  by_contra hne
  have a7:G≠0:=by
   intro h0;rw[h0,mul_zero] at hG;exact hne hG
  have h1:=JoT wY a8 F hne
  rw[hG,wdeg_mul wY hF a7] at h1
  omega
 ·intro h0;rw[h0];exact dvd_zero F
