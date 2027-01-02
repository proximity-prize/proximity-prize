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
def rankKerD(m s:ℕ):ℕ:=
 ∑ q∈Finset.range (min (s+1) m),
  let a:=m-q
  a*(a+1)/2
   + (if q+1<=s then a*(a+1)/2 else 0)
   + (if q+2<=s then (s-1-q)*a else 0)
def udw(wY W s:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1),
  ∑ r∈Finset.range 2,
   if k+r<=s then
    let b:=k*(wY-1)+r*wY
    if b<=W then
     let c:=W-b
     let a:=c/(2*wY)
     let d:=c/2+1
     (a+1)*d-wY*a*(a+1)/2
    else 0
   else 0
def uqX(wY:ℕ)(a:ℚ)(s:ℕ):ℚ:=
 ∑ k∈Finset.range (s+1),
  ∑ r∈Finset.range 2,
   if k+r<=s then
    let u:=a-((k*(wY-1)+r*wY:ℕ):ℚ)
    let b:=max 0 (u+(wY:ℚ))
    let c:=max 0 u
    b*b/(8*(wY:ℚ))+c/(2*(wY:ℚ))+1
   else 0
lemma eia(wY c:ℕ)(z:0<wY):
  let a:=c/(2*wY)
  let d:=c/2+1
  ∑ b∈Finset.range (a+1),((c-2*b*wY)/2+1)=
   (a+1)*d-wY*a*(a+1)/2:=by
 intro a d
 have h:∀ b∈Finset.range (a+1),
   (c-2*b*wY)/2+1=d-b*wY:=by
  intro b x
  have j:b<=a:=Nat.lt_succ_iff.mp (Finset.mem_range.mp x)
  have t:2*b*wY<=c:=by
   have p:b*(2*wY)<=c/(2*wY)*(2*wY):=Nat.mul_le_mul_right _ j
   have q:c/(2*wY)*(2*wY)<=c:=Nat.div_mul_le_self c (2*wY)
   linarith
  have u:(c-2*b*wY)/2=c/2-b*wY:=by
   have:2*b*wY=2*(b*wY):=by ring
   rw[this]
   omega
  have s:b*wY<=c/2:=by
   have:2*(b*wY)<=c:=by linarith
   omega
  dsimp[d];omega
 rw[Finset.sum_congr rfl h]
 have g:wY*a*(a+1)/2<=(a+1)*d:=by
  have p:a*wY<=c/2:=by
   have v:2*(a*wY)<=c:=by
    have:=Nat.div_mul_le_self c (2*wY)
    dsimp[a] at *;linarith
   omega
  have q:wY*a*(a+1)/2<=a*wY*(a+1):=by
   have:wY*a*(a+1)=a*wY*(a+1):=by ring
   rw[this]
   exact Nat.div_le_self _ 2
  have A:a*wY*(a+1)<=(a+1)*d:=by
   dsimp[d]
   nlinarith
  omega
 have e:∀ n:ℕ,n<=a+1 ->
   (∑ b∈Finset.range n,((d-b*wY:ℕ):ℤ))=
    (n:ℤ)*d-(wY:ℤ)*((n*(n-1)/2:ℕ):ℤ):=by
  intro n B
  induction n with
  | zero=>simp
  | succ m ih=>
    rw[Finset.sum_range_succ,ih (by omega)]
    have l:m*wY<=d:=by
     have r:m<=a:=by omega
     have v:2*(a*wY)<=c:=by
      have:=Nat.div_mul_le_self c (2*wY)
      dsimp[a] at *;linarith
     have y:m*wY<=a*wY:=Nat.mul_le_mul_right wY r
     dsimp[d];omega
    have o:(m+1)*m/2=m*(m-1)/2+m:=by
     cases m with
     | zero=>simp
     | succ k=>
       simp only[Nat.add_sub_cancel]
       rw[show (k+1+1)*(k+1)=(k+1)*k+2*(k+1) by ring]
       omega
    rw[Nat.add_sub_cancel,o,Nat.cast_sub l]
    push_cast
    ring
 have f:((wY*a*(a+1)/2:ℕ):ℤ)=
   (wY:ℤ)*(((a+1)*a/2:ℕ):ℤ):=by
  have p:2∣(a+1)*a:=by
   rw[mul_comm];exact even_iff_two_dvd.mp (Nat.even_mul_succ_self a)
  have q:wY*a*(a+1)/2=wY*((a+1)*a/2):=by
   rw[show wY*a*(a+1)=wY*((a+1)*a) by ring]
   exact Nat.mul_div_assoc wY p
  rw[q];push_cast;rfl
 have w:((∑ b∈Finset.range (a+1),(d-b*wY):ℕ):ℤ)=
   (((a+1)*d-wY*a*(a+1)/2:ℕ):ℤ):=by
  rw[Nat.cast_sum,e (a+1) le_rfl,Nat.add_sub_cancel,Nat.cast_sub g,f]
  push_cast;ring
 exact_mod_cast w
lemma l9O(wY b:ℕ)(o:0<wY):
  let a:=b/(2*wY)
  let d:=b/2+1
  (((a+1)*d-wY*a*(a+1)/2:ℕ):ℚ) <=
   ((b:ℚ)+wY)^2/(8*wY)+(b:ℚ)/(2*wY)+1:=by
 intro a d
 have w:(0:ℚ)<wY:=by exact_mod_cast o
 have p:2*wY*a+b % (2*wY)=b:=Nat.div_add_mod b (2*wY)
 have l:b % (2*wY)<2*wY:=Nat.mod_lt b (by omega)
 have c:wY*a*(a+1)/2<=(a+1)*d:=by
  have q:a*wY<=b/2:=by
   have:2*(a*wY)<=b:=by
    rw[show 2*(a*wY)=2*wY*a by ring]
    exact Nat.mul_div_le b (2*wY)
   omega
  have x:wY*a*(a+1)/2<=a*wY*(a+1):=by
   rw[show wY*a*(a+1)=a*wY*(a+1) by ring]
   exact Nat.div_le_self _ 2
  dsimp[d];nlinarith
 have h:2∣wY*a*(a+1):=by
  obtain⟨t,ht⟩:=Nat.even_mul_succ_self a
  refine⟨wY*t, ?_⟩
  calc
   wY*a*(a+1)=wY*(a*(a+1)):=by ring
   _=wY*(t+t):=by rw[ht]
   _=2*(wY*t):=by ring
 have f:(((a+1)*d-wY*a*(a+1)/2:ℕ):ℚ)=
   ((a:ℚ)+1)*(d:ℚ)-(wY:ℚ)*(a:ℚ)*((a:ℚ)+1)/2:=by
  rw[Nat.cast_sub c]
  have g:((wY*a*(a+1)/2:ℕ):ℚ)=
    (wY:ℚ)*(a:ℚ)*((a:ℚ)+1)/2:=by
   obtain⟨k,hk⟩:=h
   rw[hk,Nat.mul_div_right _ (by norm_num)]
   have u:(2:ℚ)*(k:ℚ)=(wY:ℚ)*(a:ℚ)*((a:ℚ)+1):=by
    exact_mod_cast hk.symm
   linarith
  rw[g];push_cast;ring
 rw[f]
 set r:ℚ:=(b:ℚ)-2*(wY:ℚ)*(a:ℚ)
 have n:0<=r:=by
  have:(2*wY*a:ℕ)<=b:=by omega
  have:(2:ℚ)*wY*a<=b:=by exact_mod_cast this
  dsimp[r];linarith
 have e:(d:ℚ)<=(b:ℚ)/2+1:=by
  have:2*(b/2)<=b:=Nat.mul_div_le b 2
  have s:(2:ℚ)*((b/2:ℕ):ℚ)<=b:=by exact_mod_cast this
  dsimp[d];push_cast;linarith
 have j:(a:ℚ)<=(b:ℚ)/(2*wY):=by
  rw[le_div_iff₀ (by positivity)]
  have:(2*wY*a:ℕ)<=b:=by omega
  have s:(2:ℚ)*wY*a<=b:=by exact_mod_cast this
  linarith
 have m:
   ((b:ℚ)+wY)^2/(8*wY)+(b:ℚ)/(2*wY)+1 -
    (((a:ℚ)+1)*((b:ℚ)/2+1)-(wY:ℚ)*(a:ℚ)*((a:ℚ)+1)/2)=
   (r-(wY:ℚ))^2/(8*(wY:ℚ))+((b:ℚ)/(2*(wY:ℚ))-(a:ℚ)):=by
  dsimp[r]
  field_simp
  ring
 have q:((a:ℚ)+1)*(d:ℚ)<=((a:ℚ)+1)*((b:ℚ)/2+1):=
  mul_le_mul_of_nonneg_left e (by positivity)
 have v:0<=(r-(wY:ℚ))^2/(8*(wY:ℚ)):=by positivity
 linarith
lemma meA(wY W s:ℕ)(c:ℚ)(e:0<wY)(v:(W:ℚ)<=c):
  (udw wY W s:ℚ)<=uqX wY c s:=by
 unfold udw uqX
 rw[Nat.cast_sum]
 apply Finset.sum_le_sum
 intro k _
 rw[Nat.cast_sum]
 apply Finset.sum_le_sum
 intro r _
 split_ifs with o
 ·by_cases b:k*(wY-1)+r*wY<=W
  ·simp only[b, ↓reduceIte]
   have f:=l9O wY (W-(k*(wY-1)+r*wY)) e
   dsimp only at f
   set a:=k*(wY-1)+r*wY
   set u:=c-(a:ℚ)
   have d:((W-a:ℕ):ℚ)<=u:=by
    rw[Nat.cast_sub b];dsimp[u];linarith
   have g:(0:ℚ)<=((W-a:ℕ):ℚ):=Nat.cast_nonneg _
   have m:((W-a:ℕ):ℚ)<=max 0 u:=le_max_of_le_right d
   have p:((W-a:ℕ):ℚ)+wY<=max 0 (u+wY):=
    le_max_of_le_right (by linarith)
   have n:(0:ℚ)<wY:=by exact_mod_cast e
   have l:(((W-a:ℕ):ℚ)+wY)^2<=(max 0 (u+wY))^2:=by
    nlinarith
   have h:(((W-a:ℕ):ℚ)+wY)^2/(8*wY) <=
     max 0 (u+wY)*max 0 (u+wY)/(8*wY):=by
    rw[<- sq];exact div_le_div_of_nonneg_right l (by positivity)
   have j:((W-a:ℕ):ℚ)/(2*wY)<=max 0 u/(2*wY):=
    div_le_div_of_nonneg_right m (by positivity)
   linarith
  ·simp only[b, ↓reduceIte,Nat.cast_zero]
   have n:(0:ℚ)<wY:=by exact_mod_cast e
   have q:0<=max (0:ℚ) (c-((k*(wY-1)+r*wY:ℕ):ℚ)+wY) *
     max 0 (c-((k*(wY-1)+r*wY:ℕ):ℚ)+wY)/(8*wY):=by positivity
   have t:0<=max (0:ℚ) (c-((k*(wY-1)+r*wY:ℕ):ℚ))/(2*wY):=by positivity
   linarith
 ·simp
lemma meB(wY s:ℕ)(A:0<wY)(a b t:ℚ)(x:0<=t)(G:t<=1):
  uqX wY ((1-t)*a+t*b) s <=
   (1-t)*uqX wY a s+t*uqX wY b s:=by
 have H:(0:ℚ)<wY:=by exact_mod_cast A
 set d:=1-t
 have j:0<=d:=by dsimp[d];linarith
 have l:d+t=1:=by dsimp[d];ring
 unfold uqX
 rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
 apply Finset.sum_le_sum;intro k _
 rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
 apply Finset.sum_le_sum;intro r _
 split_ifs with D
 ·dsimp only
  set c:ℚ:=((k*(wY-1)+r*wY:ℕ):ℚ)
  have e:∀ (u v:ℚ),max 0 (d*u+t*v)<=d*max 0 u+t*max 0 v:=by
   intro u v;apply max_le
   ·positivity
   ·have:=mul_le_mul_of_nonneg_left (le_max_right 0 u) j
    have:=mul_le_mul_of_nonneg_left (le_max_right 0 v) x
    linarith
  have f:∀ (p q:ℚ),(d*p+t*q)^2<=d*p^2+t*q^2:=by
   intro p q
   have n:d*p^2+t*q^2-(d*p+t*q)^2=d*t*(p-q)^2:=by
    dsimp[d];ring
   have:0<=d*t*(p-q)^2:=by positivity
   linarith
  have y:d*a+t*b-c=d*(a-c)+t*(b-c):=by dsimp[d];ring
  have z:d*a+t*b-c+wY=d*(a-c+wY)+t*(b-c+wY):=by dsimp[d];ring
  have g:max 0 (d*a+t*b-c)<=d*max 0 (a-c)+t*max 0 (b-c):=by
   rw[y];exact e _ _
  have o:max 0 (d*a+t*b-c+wY)<=d*max 0 (a-c+wY)+t*max 0 (b-c+wY):=by
   rw[z];exact e _ _
  have h:max 0 (d*a+t*b-c+wY)*max 0 (d*a+t*b-c+wY) <=
    d*(max 0 (a-c+wY)*max 0 (a-c+wY)) +
    t*(max 0 (b-c+wY)*max 0 (b-c+wY)):=by
   have E:0<=max 0 (d*a+t*b-c+wY):=le_max_left _ _
   have w:max 0 (d*a+t*b-c+wY)^2<=(d*max 0 (a-c+wY)+t*max 0 (b-c+wY))^2:=by
    nlinarith
   have m:=f (max 0 (a-c+wY)) (max 0 (b-c+wY))
   nlinarith
  have B:max 0 (d*a+t*b-c+wY)*max 0 (d*a+t*b-c+wY)/(8*wY) <=
    d*(max 0 (a-c+wY)*max 0 (a-c+wY)/(8*wY)) +
    t*(max 0 (b-c+wY)*max 0 (b-c+wY)/(8*wY)):=by
   have:=div_le_div_of_nonneg_right h (by positivity:(0:ℚ)<=8*wY)
   linarith[show (d*(max 0 (a-c+wY)*max 0 (a-c+wY)) +
     t*(max 0 (b-c+wY)*max 0 (b-c+wY)))/(8*wY)=
     d*(max 0 (a-c+wY)*max 0 (a-c+wY)/(8*wY)) +
     t*(max 0 (b-c+wY)*max 0 (b-c+wY)/(8*wY)) by ring]
  have C:max 0 (d*a+t*b-c)/(2*wY) <=
    d*(max 0 (a-c)/(2*wY))+t*(max 0 (b-c)/(2*wY)):=by
   have:=div_le_div_of_nonneg_right g (by positivity:(0:ℚ)<=2*wY)
   linarith[show (d*max 0 (a-c)+t*max 0 (b-c))/(2*wY)=
     d*(max 0 (a-c)/(2*wY))+t*(max 0 (b-c)/(2*wY)) by ring]
  nlinarith [l]
 ·simp
def u5K(m s q:ℕ):ℕ:=
 let a:=m-q
 a*(a+1)/2
  + (if q+1<=s then a*(a+1)/2 else 0)
  + (if q+2<=s then (s-1-q)*a else 0)
lemma miy{m s q:ℕ}(a:m<=q):u5K m s q=0:=by
 unfold u5K
 have:m-q=0:=Nat.sub_eq_zero_of_le a
 simp[this]
lemma eht(m s:ℕ):
  rankKerD m s= ∑ q∈Finset.range (s+1),u5K m s q:=by
 unfold rankKerD
 apply Finset.sum_subset (Finset.range_mono (Nat.min_le_left (s+1) m))
 intro q c a
 have b:m<=q:=by
  rw[Finset.mem_range] at c a
  omega
 exact miy b
lemma u04(s:ℕ){n1 b:ℕ}(h:n1<=b):
  rankKerD n1 s<=rankKerD b s:=by
 rw[eht n1,eht b]
 apply Finset.sum_le_sum
 intro q _
 unfold u5K
 dsimp only
 have a:n1-q<=b-q:=Nat.sub_le_sub_right h q
 have d:(n1-q)*(n1-q+1)/2<=(b-q)*(b-q+1)/2:=
  Nat.div_le_div_right (Nat.mul_le_mul a (Nat.add_le_add_right a 1))
 have c:(s-1-q)*(n1-q)<=(s-1-q)*(b-q):=Nat.mul_le_mul_left _ a
 split_ifs<;>omega
lemma cpu(m:ℕ){a b:ℕ}(h:a<=b):
  rankKerD m a<=rankKerD m b:=by
 rw[eht m a,eht m b]
 calc
  ∑ q∈Finset.range (a+1),u5K m a q
   <= ∑ q∈Finset.range (a+1),u5K m b q:=by
    apply Finset.sum_le_sum
    intro q _
    unfold u5K
    dsimp only
    split_ifs<;>try omega
    ·have:a-1-q<=b-1-q:=by omega
     have:=Nat.mul_le_mul_right (m-q) this
     omega
  _ <= ∑ q∈Finset.range (b+1),u5K m b q:=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
section ContactRing
variable {A:Type*} [CommRing A]
abbrev BiPoly(A:Type*) [CommRing A]:=Polynomial (Polynomial A)
abbrev ContactPoly(A:Type*) [CommRing A]:=Polynomial (BiPoly A)
noncomputable def KN (g:BiPoly A):BiPoly A:=
 ∑ j∈g.support,monomial j (g.coeff j).derivative
lemma um8{ι:Type*}{R:Type*} [Semiring R](s:Finset ι)(f:ι->R[X])(n:ℕ):
  (∑ i∈s,f i).coeff n= ∑ i∈s,(f i).coeff n:=by
 simpa using map_sum (Polynomial.lcoeff R n) f s
lemma udi{ι:Type*}{R:Type*} [Semiring R](s:Finset ι)(f:ι->R[X])(n:ℕ):
  (∑ i∈s,f i).coeff n= ∑ i∈s,(f i).coeff n:=
 um8 s f n
lemma coeff_dXBi(g:BiPoly A)(j:ℕ):(KN g).coeff j=(g.coeff j).derivative:=by
 classical
 unfold KN
 rw[um8]
 by_cases c:j∈g.support
 ·rw[Finset.sum_eq_single j]
  ·simp
  ·intro k _ a;simp[a]
  ·intro b;exact absurd c b
 ·have d:g.coeff j=0:=by simpa [mem_support_iff] using c
  rw[d,derivative_zero]
  apply Finset.sum_eq_zero
  intro k e
  have a:k≠j:=fun h=>c (h ▸ e)
  simp[a]
lemma aEX(f g:BiPoly A):KN (f+g)=KN f+KN g:=by
 ext j i;simp[coeff_dXBi]
lemma ar0(f g:BiPoly A):KN (f*g)=KN f*g+f*KN g:=by
 apply Polynomial.ext;intro j
 simp only[coeff_dXBi,coeff_add,coeff_mul,derivative_sum,derivative_mul]
 rw[Finset.sum_add_distrib]
noncomputable def contactDeriv (Q:ContactPoly A):ContactPoly A:=
 (∑ k∈Q.support,monomial k (KN (Q.coeff k))) +
 (∑ k∈Q.support,monomial (k+1) (Q.coeff k).derivative)
lemma uhv(Q:ContactPoly A)(k:ℕ):
  (contactDeriv Q).coeff k=
   KN (Q.coeff k)+(if k=0 then 0 else (Q.coeff (k-1)).derivative):=by
 classical
 unfold contactDeriv
 rw[coeff_add,um8,um8]
 congr 1
 ·by_cases c:k∈Q.support
  ·rw[Finset.sum_eq_single k]
   ·simp
   ·intro j _ a;simp[a]
   ·intro b;exact absurd c b
  ·have d:Q.coeff k=0:=by simpa [mem_support_iff] using c
   rw[d]
   have e:KN (0:BiPoly A)=0:=by ext j i;simp[coeff_dXBi]
   rw[e]
   apply Finset.sum_eq_zero
   intro j f
   have a:j≠k:=fun h=>c (h ▸ f)
   simp[a]
 ·cases k with
  | zero=>
    simp
  | succ k' =>
    simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel]
    by_cases c:k'∈Q.support
    ·rw[Finset.sum_eq_single k']
     ·simp
     ·intro j _ a;simp[a]
     ·intro b;exact absurd c b
    ·have d:Q.coeff k'=0:=by simpa [mem_support_iff] using c
     rw[d,derivative_zero]
     apply Finset.sum_eq_zero
     intro j f
     have a:j≠k':=fun h=>c (h ▸ f)
     simp[a]
lemma u37(P Q:ContactPoly A):
  contactDeriv (P+Q)=contactDeriv P+contactDeriv Q:=by
 ext k j i
 simp only[uhv,coeff_add,aEX,derivative_add]
 split_ifs<;>(simp;try ring)
lemma urS(P Q:ContactPoly A):
  contactDeriv (P*Q)=contactDeriv P*Q+P*contactDeriv Q:=by
 apply Polynomial.ext;intro k
 simp only[uhv,coeff_add,coeff_mul]
 have c:KN (∑ x∈Finset.antidiagonal k,P.coeff x.1*Q.coeff x.2)=
   (∑ x∈Finset.antidiagonal k,KN (P.coeff x.1)*Q.coeff x.2) +
   (∑ x∈Finset.antidiagonal k,P.coeff x.1*KN (Q.coeff x.2)):=by
  have b:∀ (s:Finset (ℕ×ℕ))(f:ℕ×ℕ->BiPoly A),
    KN (∑ x∈s,f x)= ∑ x∈s,KN (f x):=by
   intro s f
   classical
   induction s using Finset.induction_on with
   | empty=>ext j i;simp[coeff_dXBi]
   | insert a s ha ih=>rw[Finset.sum_insert ha,aEX,ih,Finset.sum_insert ha]
  rw[b]
  simp_rw[ar0]
  rw[Finset.sum_add_distrib]
 rw[c]
 cases k with
 | zero=>
   simp[Finset.Nat.antidiagonal_zero]
 | succ k' =>
   simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,derivative_sum,derivative_mul]
   rw[Finset.sum_add_distrib]
   have d: ∑ x∈Finset.antidiagonal (k'+1),
     (KN (P.coeff x.1)+if x.1=0 then 0 else (P.coeff (x.1-1)).derivative)*Q.coeff x.2=
     (∑ x∈Finset.antidiagonal (k'+1),KN (P.coeff x.1)*Q.coeff x.2) +
     (∑ x∈Finset.antidiagonal k',(P.coeff x.1).derivative*Q.coeff x.2):=by
    simp_rw[add_mul]
    rw[Finset.sum_add_distrib]
    congr 1
    rw[Finset.Nat.sum_antidiagonal_succ]
    simp
   have e: ∑ x∈Finset.antidiagonal (k'+1),
     P.coeff x.1*(KN (Q.coeff x.2)+if x.2=0 then 0 else (Q.coeff (x.2-1)).derivative)=
     (∑ x∈Finset.antidiagonal (k'+1),P.coeff x.1*KN (Q.coeff x.2)) +
     (∑ x∈Finset.antidiagonal k',P.coeff x.1*(Q.coeff x.2).derivative):=by
    simp_rw[mul_add]
    rw[Finset.sum_add_distrib]
    congr 1
    rw[Finset.Nat.sum_antidiagonal_succ']
    simp
   rw[d,e]
   ring
noncomputable def wdeg (wY:ℕ)(Q:ContactPoly A):ℕ:=
 Q.support.sup fun k=>
  (Q.coeff k).support.sup fun j=>
   ((Q.coeff k).coeff j).support.sup fun i=>
    i+j*wY+k*(wY-1)
lemma ug4(wY W:ℕ)(Q:ContactPoly A):
  wdeg wY Q<=W ↔
   ∀ k j i,((Q.coeff k).coeff j).coeff i≠0->i+j*wY+k*(wY-1)<=W:=by
 unfold wdeg
 simp only[Finset.sup_le_iff,mem_support_iff]
 constructor
 ·intro h k j i a
  have c:(Q.coeff k).coeff j≠0:=fun b=>a (by simp[b])
  have d:Q.coeff k≠0:=fun b=>c (by simp[b])
  exact h k d j c i a
 ·intro h k _ j _ i a
  exact h k j i a
lemma uAnR(wY:ℕ)(m:1<=wY)(Q:ContactPoly A)
  (h:contactDeriv Q≠0):
  wdeg wY (contactDeriv Q)+1<=wdeg wY Q:=by
 have r:wdeg wY (contactDeriv Q)<=wdeg wY Q-1:=by
  rw[ug4]
  intro k j i b
  rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative] at b
  by_cases g:((Q.coeff k).coeff j).coeff (i+1)*((i:A)+1)≠0
  ·have d:((Q.coeff k).coeff j).coeff (i+1)≠0:=left_ne_zero_of_mul g
   have s:=(ug4 wY (wdeg wY Q) Q).mp le_rfl k j (i+1) d
   omega
  ·push Not at g
   rw[g,zero_add] at b
   cases k with
   | zero=>simp at b
   | succ c=>
     simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,coeff_derivative] at b
     rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C] at b
     have d:((Q.coeff c).coeff (j+1)).coeff i≠0:=left_ne_zero_of_mul b
     have s:=(ug4 wY (wdeg wY Q) Q).mp le_rfl c (j+1) i d
     have:i+(j+1)*wY+c*(wY-1)=i+j*wY+(c+1)*(wY-1)+1:=by
      zify [m];ring
     omega
 have n:1<=wdeg wY Q:=by
  by_contra t
  have l:wdeg wY Q=0:=by omega
  apply h
  ext k j i
  rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative,coeff_zero]
  have a:∀ c f e,1<=e+f*wY+c*(wY-1) ->
    ((Q.coeff c).coeff f).coeff e=0:=by
   intro c f e q
   by_contra d
   have:=(ug4 wY 0 Q).mp (by rw[l]) c f e d
   omega
  have o:((Q.coeff k).coeff j).coeff (i+1)=0:=a k j (i+1) (by omega)
  rw[o,zero_mul,zero_add]
  cases k with
  | zero=>simp
  | succ c=>
    simp only[Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,coeff_derivative]
    rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C]
    have p:((Q.coeff c).coeff (j+1)).coeff i=0:=a c (j+1) i (by nlinarith)
    rw[p,zero_mul,coeff_zero,coeff_zero]
 omega
lemma wdeg_mul[IsDomain A](wY:ℕ){P Q:ContactPoly A}(hP:P≠0)(hQ:Q≠0):
  wdeg wY (P*Q)=wdeg wY P+wdeg wY Q:=by
 apply le_antisymm
 ·rw[ug4]
  intro k j i c
  rw[coeff_mul,um8,um8] at c
  obtain⟨⟨f,g⟩,hk12,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero c
  rw[coeff_mul,um8] at hne1
  obtain⟨⟨d,e⟩,hj12,hne2⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
  rw[coeff_mul] at hne2
  obtain⟨⟨m,n⟩,hi12,o⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne2
  have V:((P.coeff f).coeff d).coeff m≠0:=left_ne_zero_of_mul o
  have W:((Q.coeff g).coeff e).coeff n≠0:=right_ne_zero_of_mul o
  have wo:=(ug4 wY (wdeg wY P) P).mp le_rfl f d m V
  have wp:=(ug4 wY (wdeg wY Q) Q).mp le_rfl g e n W
  have T:=Finset.mem_antidiagonal.mp hk12
  have L:=Finset.mem_antidiagonal.mp hj12
  have K:=Finset.mem_antidiagonal.mp hi12
  have:i+j*wY+k*(wY-1)=
    (m+d*wY+f*(wY-1))+(n+e*wY+g*(wY-1)):=by
   rw[<- T,<- L,<- K];ring
  omega
 ·
  classical
  let b (F:ContactPoly A):Finset (ℕ×ℕ×ℕ):=
   F.support.biUnion fun k=>
    (F.coeff k).support.biUnion fun j=>
     ((F.coeff k).coeff j).support.image fun i=>(k,j,i)
  have a:∀ (F:ContactPoly A)(k j i:ℕ),
    (k,j,i)∈b F↔((F.coeff k).coeff j).coeff i≠0:=by
   intro F k j i
   simp only[b,Finset.mem_biUnion,Finset.mem_image,mem_support_iff,Prod.mk.injEq]
   constructor
   ·rintro⟨k',_,j',_,i',hi',rfl,rfl,rfl⟩;exact hi'
   ·intro K
    have L:(F.coeff k).coeff j≠0:=fun h=>K (by simp[h])
    have T:F.coeff k≠0:=fun h=>L (by simp[h])
    exact⟨k,T,j,L,i,K,rfl,rfl,rfl⟩
  have o:∀ (F:ContactPoly A),F≠0->(b F).Nonempty:=by
   intro F hF
   have T:F.support.Nonempty:=Polynomial.support_nonempty.mpr hF
   obtain⟨k,hk'⟩:=T
   have L:(F.coeff k).support.Nonempty:=
    Polynomial.support_nonempty.mpr (mem_support_iff.mp hk')
   obtain⟨j,hj'⟩:=L
   have K:((F.coeff k).coeff j).support.Nonempty:=
    Polynomial.support_nonempty.mpr (mem_support_iff.mp hj')
   obtain⟨i,hi'⟩:=K
   exact⟨(k,j,i),(a F k j i).mpr (mem_support_iff.mp hi')⟩
  let wc (p:ℕ×ℕ×ℕ):ℕ×ℕ×ℕ:=
   (p.2.2+p.2.1*wY+p.1*(wY-1),p.1,p.2.1)
  have wd:∀ p q:ℕ×ℕ×ℕ,wc p=wc q->p=q:=by
   rintro⟨f,d,m⟩ ⟨g,e,n⟩ h
   simp only[wc,Prod.mk.injEq] at h
   obtain⟨hw,rfl,rfl⟩:=h
   have:m=n:=by omega
   subst this;rfl
  let l (p:ℕ×ℕ×ℕ):ℕ×ₗ ℕ×ₗ ℕ:=
   toLex (p.2.2+p.2.1*wY+p.1*(wY-1),toLex (p.1,p.2.1))
  have s:∀ p q:ℕ×ℕ×ℕ,
    let pq:=(p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)
    (pq.2.2+pq.2.1*wY+pq.1*(wY-1))=
     (p.2.2+p.2.1*wY+p.1*(wY-1))+(q.2.2+q.2.1*wY+q.1*(wY-1)):=by
   rintro⟨f,d,m⟩ ⟨g,e,n⟩;dsimp;ring
  obtain⟨pM,hpM_mem,hpM_max⟩:=Finset.exists_max_image (b P) l (o P hP)
  obtain⟨qM,hqM_mem,hqM_max⟩:=Finset.exists_max_image (b Q) l (o Q hQ)
  have we:wdeg wY P=pM.2.2+pM.2.1*wY+pM.1*(wY-1):=by
   apply le_antisymm
   ·rw[ug4]
    intro k j i c
    have U:=hpM_max (k,j,i) ((a P k j i).mpr c)
    exact(Prod.Lex.le_iff.mp U).elim (fun h=>le_of_lt h) (fun h=>h.1.le)
   ·exact(ug4 wY (wdeg wY P) P).mp le_rfl pM.1 pM.2.1 pM.2.2 ((a P _ _ _).mp hpM_mem)
  have wf:wdeg wY Q=qM.2.2+qM.2.1*wY+qM.1*(wY-1):=by
   apply le_antisymm
   ·rw[ug4]
    intro k j i c
    have U:=hqM_max (k,j,i) ((a Q k j i).mpr c)
    exact(Prod.Lex.le_iff.mp U).elim (fun h=>le_of_lt h) (fun h=>h.1.le)
   ·exact(ug4 wY (wdeg wY Q) Q).mp le_rfl qM.1 qM.2.1 qM.2.2 ((a Q _ _ _).mp hqM_mem)
  have u:(((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2+qM.2.2)≠0:=by
   have w:∀ f g d e m n,
     f+g=pM.1+qM.1->d+e=pM.2.1+qM.2.1->m+n=pM.2.2+qM.2.2 ->
     ((P.coeff f).coeff d).coeff m*((Q.coeff g).coeff e).coeff n≠0 ->
     (f,d,m)=pM/\(g,e,n)=qM:=by
    intro f g d e m n T L K J
    have V:(f,d,m)∈b P:=(a P _ _ _).mpr (left_ne_zero_of_mul J)
    have W:(g,e,n)∈b Q:=(a Q _ _ _).mpr (right_ne_zero_of_mul J)
    have M:=hpM_max (f,d,m) V
    have N:=hqM_max (g,e,n) W
    have wm:m+d*wY+f*(wY-1)<=pM.2.2+pM.2.1*wY+pM.1*(wY-1):=
     (Prod.Lex.le_iff.mp M).elim le_of_lt (fun h=>h.1.le)
    have wn:n+e*wY+g*(wY-1)<=qM.2.2+qM.2.1*wY+qM.1*(wY-1):=
     (Prod.Lex.le_iff.mp N).elim le_of_lt (fun h=>h.1.le)
    have wk:(m+d*wY+f*(wY-1))+(n+e*wY+g*(wY-1))=
      (pM.2.2+pM.2.1*wY+pM.1*(wY-1))+(qM.2.2+qM.2.1*wY+qM.1*(wY-1)):=by
     have:(m+n)+(d+e)*wY+(f+g)*(wY-1)=
       (pM.2.2+qM.2.2)+(pM.2.1+qM.2.1)*wY+(pM.1+qM.1)*(wY-1):=by
      rw[K,L,T]
     linarith
    have wa:m+d*wY+f*(wY-1)=pM.2.2+pM.2.1*wY+pM.1*(wY-1):=by omega
    have wb:n+e*wY+g*(wY-1)=qM.2.2+qM.2.1*wY+qM.1*(wY-1):=by omega
    have G:toLex (f,d)<=toLex (pM.1,pM.2.1):=by
     rcases Prod.Lex.le_iff.mp M with v | ⟨_,O⟩
     ·exfalso;dsimp[l] at v;omega
     ·exact O
    have H:toLex (g,e)<=toLex (qM.1,qM.2.1):=by
     rcases Prod.Lex.le_iff.mp N with v | ⟨_,O⟩
     ·exfalso;dsimp[l] at v;omega
     ·exact O
    have wi:f<=pM.1:=(Prod.Lex.le_iff.mp G).elim le_of_lt (fun h=>h.1.le)
    have wj:g<=qM.1:=(Prod.Lex.le_iff.mp H).elim le_of_lt (fun h=>h.1.le)
    have D:f=pM.1:=by omega
    have E:g=qM.1:=by omega
    have wg:d<=pM.2.1:=by
     rcases Prod.Lex.le_iff.mp G with v | ⟨_,O⟩
     ·exfalso;simp at v;omega
     ·exact O
    have wh:e<=qM.2.1:=by
     rcases Prod.Lex.le_iff.mp H with v | ⟨_,O⟩
     ·exfalso;simp at v;omega
     ·exact O
    have B:d=pM.2.1:=by omega
    have C:e=qM.2.1:=by omega
    have R:m=pM.2.2:=by rw[D,B] at wa;omega
    have S:n=qM.2.2:=by rw[E,C] at wb;omega
    exact⟨Prod.ext D (Prod.ext B R),Prod.ext E (Prod.ext C S)⟩
   rw[coeff_mul,um8,um8]
   rw[Finset.sum_eq_single (pM.1,qM.1)]
   ·rw[coeff_mul,um8]
    rw[Finset.sum_eq_single (pM.2.1,qM.2.1)]
    ·rw[coeff_mul]
     rw[Finset.sum_eq_single (pM.2.2,qM.2.2)]
     ·exact mul_ne_zero ((a P _ _ _).mp hpM_mem) ((a Q _ _ _).mp hqM_mem)
     ·intro x hx c
      by_contra I
      have:=w pM.1 qM.1 pM.2.1 qM.2.1 x.1 x.2 rfl rfl (Finset.mem_antidiagonal.mp hx) I
      exact c (Prod.ext (congrArg (fun t=>t.2.2) this.1) (congrArg (fun t=>t.2.2) this.2))
     ·intro r;simp at r
    ·intro y hy c
     rw[coeff_mul]
     apply Finset.sum_eq_zero
     intro x hx
     by_contra I
     have:=w pM.1 qM.1 y.1 y.2 x.1 x.2 rfl (Finset.mem_antidiagonal.mp hy) (Finset.mem_antidiagonal.mp hx) I
     exact c (Prod.ext (congrArg (fun t=>t.2.1) this.1) (congrArg (fun t=>t.2.1) this.2))
    ·intro r;simp at r
   ·intro z hz c
    rw[coeff_mul,um8]
    apply Finset.sum_eq_zero
    intro y hy
    rw[coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    by_contra I
    have:=w z.1 z.2 y.1 y.2 x.1 x.2 (Finset.mem_antidiagonal.mp hz)
     (Finset.mem_antidiagonal.mp hy) (Finset.mem_antidiagonal.mp hx) I
    exact c (Prod.ext (congrArg (fun t=>t.1) this.1) (congrArg (fun t=>t.1) this.2))
   ·intro r;simp at r
  have wl:=(ug4 wY (wdeg wY (P*Q)) (P*Q)).mp le_rfl
   (pM.1+qM.1) (pM.2.1+qM.2.1) (pM.2.2+qM.2.2) u
  rw[we,wf]
  have:=s pM qM
  dsimp at this
  omega
lemma uAdu[IsDomain A](wY:ℕ)(d:1<=wY){F:ContactPoly A}(f:F≠0):
  F∣contactDeriv F↔contactDeriv F=0:=by
 constructor
 ·rintro⟨G,hG⟩
  by_contra b
  have a:G≠0:=by
   intro c;rw[c,mul_zero] at hG;exact b hG
  have e:=uAnR wY d F b
  rw[hG,wdeg_mul wY f a] at e
  omega
 ·intro c;rw[c];exact dvd_zero F
