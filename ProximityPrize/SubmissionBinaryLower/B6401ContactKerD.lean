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
def rankKerD (m s:ℕ):ℕ :=
 ∑ q∈Finset.range (min (s+1) m),
  let a:=m-q
  a*(a+1)/2
   + (if q+1 <= s then a*(a+1)/2 else 0)
   + (if q+2 <= s then (s-1-q)*a else 0)
def udw (wY W s:ℕ):ℕ :=
 ∑ k∈Finset.range (s+1),
  ∑ r∈Finset.range 2,
   if k+r <= s then
    let b:=k*(wY-1)+r*wY
    if b<=W then
     let c:=W-b;let a:=c/(2*wY);let d:=c/2+1
     (a+1)*d-wY*a*(a+1)/2
    else 0
   else 0
def uqX (wY:ℕ)(a:ℚ)(s:ℕ):ℚ :=
 ∑ k∈Finset.range (s+1),
  ∑ r∈Finset.range 2,
   if k+r <= s then
    let u:=a-((k*(wY-1)+r*wY:ℕ):ℚ);let u1:=max 0 (u+(wY:ℚ));let u0:=max 0 u
    u1*u1/(8*(wY:ℚ))+u0/(2*(wY:ℚ))+1
   else 0
lemma uAXZ (wY c:ℕ)(v:0<wY) :
  let a:=c/(2*wY);let d:=c/2+1
  ∑ b∈Finset.range (a+1),((c-2*b*wY)/2+1) =
   (a+1)*d-wY*a*(a+1)/2:=by
 intro a d
 have h:∀ b∈Finset.range (a+1),
   (c-2*b*wY)/2+1=d-b*wY:=by
  intro b hb;have i:b<=a:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have r:2*b*wY <= c:=by
   have h1:b*(2*wY) <= c/(2*wY)*(2*wY):=Nat.mul_le_mul_right _ i;have h2:c/(2*wY)*(2*wY) <= c:=Nat.div_mul_le_self c (2*wY);linarith
  have s:(c-2*b*wY)/2=c/2-b*wY:=by
   have:2*b*wY=2*(b*wY):=by ring
   rw[this];omega
  have q:b*wY <= c/2:=by
   have:2*(b*wY) <= c:=by linarith
   omega
  dsimp[d];omega
 rw[Finset.sum_congr rfl h]
 have g:wY*a*(a+1)/2<=(a+1)*d:=by
  have h1:a*wY <= c/2:=by
   have h0:2*(a*wY) <= c:=by
    have:=Nat.div_mul_le_self c (2*wY);dsimp[a] at *;linarith
   omega
  have h2:wY*a*(a+1)/2<=a*wY*(a+1):=by
   have:wY*a*(a+1)=a*wY*(a+1):=by ring
   rw[this];exact Nat.div_le_self _ 2
  have h3:a*wY*(a+1)<=(a+1)*d:=by
   dsimp[d];nlinarith
  omega
 have e:∀ n:ℕ,n<=a+1 ->
   (∑ b∈Finset.range n,((d-b*wY:ℕ):ℤ)) =
    (n:ℤ)*d-(wY:ℤ)*((n*(n-1)/2:ℕ):ℤ):=by
  intro n hn
  induction n with
  | zero=>simp
  | succ m ih =>
    rw[Finset.sum_range_succ,ih (by omega)]
    have j:m*wY <= d:=by
     have o:m<=a:=by omega
     have h0:2*(a*wY) <= c:=by
      have:=Nat.div_mul_le_self c (2*wY);dsimp[a] at *;linarith
     have t:m*wY<=a*wY:=Nat.mul_le_mul_right wY o;dsimp[d];omega
    have l:(m+1)*m/2=m*(m-1)/2+m:=by
     cases m with
     | zero=>simp
     | succ k =>
       simp only[Nat.add_sub_cancel];rw[show (k+1+1)*(k+1)=(k+1)*k+2*(k+1) by ring]
       omega
    rw[Nat.add_sub_cancel,l,Nat.cast_sub j]
    push_cast
    ring
 have f:((wY*a*(a+1)/2:ℕ):ℤ) =
   (wY:ℤ)*(((a+1)*a/2:ℕ):ℤ):=by
  have h1:2∣(a+1)*a:=by
   rw[mul_comm];exact even_iff_two_dvd.mp (Nat.even_mul_succ_self a)
  have h2:wY*a*(a+1)/2=wY*((a+1)*a/2):=by
   rw[show wY*a*(a+1)=wY*((a+1)*a) by ring]
   exact Nat.mul_div_assoc wY h1
  rw[h2];push_cast;rfl
 have p:((∑ b∈Finset.range (a+1),(d-b*wY):ℕ):ℤ) =
   (((a+1)*d-wY*a*(a+1)/2:ℕ):ℤ):=by
  rw[Nat.cast_sum,e (a+1) le_rfl,Nat.add_sub_cancel,Nat.cast_sub g,f]
  push_cast;ring
 exact_mod_cast p
lemma uCey (wY b:ℕ)(i:0<wY) :
  let a:=b/(2*wY)
  let c:=b/2+1
  (((a+1)*c-wY*a*(a+1)/2:ℕ):ℚ) <=
   ((b:ℚ)+wY) ^ 2/(8*wY)+(b:ℚ)/(2*wY)+1:=by
 intro a c
 have v:(0:ℚ)<wY:=by exact_mod_cast i
 have p:2*wY*a+b % (2*wY)=b:=Nat.div_add_mod b (2*wY)
 have m:b % (2*wY)<2*wY:=Nat.mod_lt b (by omega)
 have d:wY*a*(a+1)/2<=(a+1)*c:=by
  have h1:a*wY <= b/2:=by
   have:2*(a*wY) <= b:=by
    rw[show 2*(a*wY)=2*wY*a by ring]
    exact Nat.mul_div_le b (2*wY)
   omega
  have h2:wY*a*(a+1)/2<=a*wY*(a+1):=by
   rw[show wY*a*(a+1)=a*wY*(a+1) by ring]
   exact Nat.div_le_self _ 2
  dsimp[c];nlinarith
 have h:2∣wY*a*(a+1):=by
  obtain ⟨t,ht⟩:=Nat.even_mul_succ_self a
  refine ⟨wY*t,?_⟩
  calc
   wY*a*(a+1)=wY*(a*(a+1)):=by ring
   _=wY*(t+t):=by rw[ht]
   _=2*(wY*t):=by ring
 have f:(((a+1)*c-wY*a*(a+1)/2:ℕ):ℚ) =
   ((a:ℚ)+1)*(c:ℚ)-(wY:ℚ)*(a:ℚ)*((a:ℚ)+1)/2:=by
  rw[Nat.cast_sub d]
  have g:((wY*a*(a+1)/2:ℕ):ℚ) =
    (wY:ℚ)*(a:ℚ)*((a:ℚ)+1)/2:=by
   obtain ⟨k,hk⟩:=h
   rw[hk,Nat.mul_div_right _ (by norm_num)]
   have q:(2:ℚ)*(k:ℚ)=(wY:ℚ)*(a:ℚ)*((a:ℚ)+1):=by
    exact_mod_cast hk.symm
   linarith
  rw[g];push_cast;ring
 rw[f]
 set r:ℚ:=(b:ℚ)-2*(wY:ℚ)*(a:ℚ)
 have o:0 <= r:=by
  have:(2*wY*a:ℕ) <= b:=by omega
  have:(2:ℚ)*wY*a <= b:=by exact_mod_cast this
  dsimp[r];linarith
 have e:(c:ℚ)<=(b:ℚ)/2+1:=by
  have:2*(b/2) <= b:=Nat.mul_div_le b 2
  have j:(2:ℚ)*((b/2:ℕ):ℚ) <= b:=by exact_mod_cast this
  dsimp[c];push_cast;linarith
 have l:(a:ℚ)<=(b:ℚ)/(2*wY):=by
  rw[le_div_iff₀ (by positivity)]
  have:(2*wY*a:ℕ) <= b:=by omega
  have j:(2:ℚ)*wY*a <= b:=by exact_mod_cast this
  linarith
 have n :
   ((b:ℚ)+wY) ^ 2/(8*wY)+(b:ℚ)/(2*wY)+1 -
    (((a:ℚ)+1)*((b:ℚ)/2+1)-(wY:ℚ)*(a:ℚ)*((a:ℚ)+1)/2) =
   (r-(wY:ℚ)) ^ 2/(8*(wY:ℚ))+((b:ℚ)/(2*(wY:ℚ))-(a:ℚ)):=by
  dsimp[r]
  field_simp
  ring
 have h1:((a:ℚ)+1)*(c:ℚ)<=((a:ℚ)+1)*((b:ℚ)/2+1) :=
  mul_le_mul_of_nonneg_left e (by positivity)
 have s:0<=(r-(wY:ℚ)) ^ 2/(8*(wY:ℚ)):=by positivity
 linarith
lemma uD07 (wY W s:ℕ)(a:ℚ)(c:0<wY)(n:(W:ℚ)<=a) :
  (udw wY W s:ℚ)<=uqX wY a s:=by
 unfold udw uqX;rw[Nat.cast_sum];apply Finset.sum_le_sum;intro k _;rw[Nat.cast_sum];apply Finset.sum_le_sum;intro r _;split_ifs with hkr
 .by_cases b:k*(wY-1)+r*wY<=W
  .simp only[b,↓reduceIte]
   have e:=uCey wY (W-(k*(wY-1)+r*wY)) c;dsimp only at e
   set cost:=k*(wY-1)+r*wY
   set u:=a-(cost:ℚ)
   have d:((W-cost:ℕ):ℚ)<=u:=by
    rw[Nat.cast_sub b];dsimp[u];linarith
   have i:(0:ℚ)<=((W-cost:ℕ):ℚ):=Nat.cast_nonneg _;have g:((W-cost:ℕ):ℚ) <= max 0 u:=le_max_of_le_right d
   have m:((W-cost:ℕ):ℚ)+wY <= max 0 (u+wY) :=
    le_max_of_le_right (by linarith)
   have h:(0:ℚ)<wY:=by exact_mod_cast c
   have f:(((W-cost:ℕ):ℚ)+wY) ^ 2<=(max 0 (u+wY)) ^ 2:=by
    nlinarith
   have j:(((W-cost:ℕ):ℚ)+wY) ^ 2/(8*wY) <=
     max 0 (u+wY)*max 0 (u+wY)/(8*wY):=by
    rw[<- sq];exact div_le_div_of_nonneg_right f (by positivity)
   have l:((W-cost:ℕ):ℚ)/(2*wY) <= max 0 u/(2*wY) :=
    div_le_div_of_nonneg_right g (by positivity)
   linarith
  .simp only[b,↓reduceIte,Nat.cast_zero]
   have h:(0:ℚ)<wY:=by exact_mod_cast c
   have h1:0 <= max (0:ℚ) (a-((k*(wY-1)+r*wY:ℕ):ℚ)+wY) *
     max 0 (a-((k*(wY-1)+r*wY:ℕ):ℚ)+wY)/(8*wY):=by positivity
   have h2:0 <= max (0:ℚ) (a-((k*(wY-1)+r*wY:ℕ):ℚ))/(2*wY):=by positivity
   linarith
 .simp
lemma uD08 (wY s:ℕ)(n:0<wY)(a b t:ℚ)(j:0<=t)(ac:t<=1) :
  uqX wY ((1-t)*a+t*b) s <=
   (1-t)*uqX wY a s+t*uqX wY b s:=by
 have ad:(0:ℚ)<wY:=by exact_mod_cast n
 set t1:=1-t
 have h:0<=t1:=by dsimp[t1];linarith
 have i:t1+t=1:=by dsimp[t1];ring
 unfold uqX;rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib];apply Finset.sum_le_sum;intro k _
 rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib];apply Finset.sum_le_sum;intro r _
 split_ifs with hkr
 .dsimp only
  set c:ℚ:=((k*(wY-1)+r*wY:ℕ):ℚ)
  have d:∀ (u v:ℚ),max 0 (t1*u+t*v)<=t1*max 0 u+t*max 0 v:=by
   intro u v;apply max_le
   .positivity
   .have:=mul_le_mul_of_nonneg_left (le_max_right 0 u) h
    have:=mul_le_mul_of_nonneg_left (le_max_right 0 v) j;linarith
  have e:∀ (p q:ℚ),(t1*p+t*q) ^ 2<=t1*p ^ 2+t*q ^ 2:=by
   intro p q
   have w:t1*p ^ 2+t*q ^ 2-(t1*p+t*q) ^ 2=t1*t*(p-q) ^ 2:=by
    dsimp[t1];ring
   have:0<=t1*t*(p-q) ^ 2:=by positivity
   linarith
  have l:t1*a+t*b-c=t1*(a-c)+t*(b-c):=by dsimp[t1];ring
  have m:t1*a+t*b-c+wY=t1*(a-c+wY)+t*(b-c+wY):=by dsimp[t1];ring
  have f:max 0 (t1*a+t*b-c)<=t1*max 0 (a-c)+t*max 0 (b-c):=by
   rw[l];exact d _ _
  have x:max 0 (t1*a+t*b-c+wY)<=t1*max 0 (a-c+wY)+t*max 0 (b-c+wY):=by
   rw[m];exact d _ _
  have g:max 0 (t1*a+t*b-c+wY)*max 0 (t1*a+t*b-c+wY) <=
    t1*(max 0 (a-c+wY)*max 0 (a-c+wY)) +
    t*(max 0 (b-c+wY)*max 0 (b-c+wY)):=by
   have ab:0 <= max 0 (t1*a+t*b-c+wY):=le_max_left _ _
   have y:max 0 (t1*a+t*b-c+wY) ^ 2<=(t1*max 0 (a-c+wY)+t*max 0 (b-c+wY)) ^ 2:=by
    nlinarith
   have o:=e (max 0 (a-c+wY)) (max 0 (b-c+wY));nlinarith
  have z:max 0 (t1*a+t*b-c+wY)*max 0 (t1*a+t*b-c+wY)/(8*wY) <=
    t1*(max 0 (a-c+wY)*max 0 (a-c+wY)/(8*wY)) +
    t*(max 0 (b-c+wY)*max 0 (b-c+wY)/(8*wY)):=by
   have:=div_le_div_of_nonneg_right g (by positivity:(0:ℚ)<=8*wY)
   linarith [show (t1*(max 0 (a-c+wY)*max 0 (a-c+wY)) +
     t*(max 0 (b-c+wY)*max 0 (b-c+wY)))/(8*wY) =
     t1*(max 0 (a-c+wY)*max 0 (a-c+wY)/(8*wY)) +
     t*(max 0 (b-c+wY)*max 0 (b-c+wY)/(8*wY)) by ring]
  have aa:max 0 (t1*a+t*b-c)/(2*wY) <=
    t1*(max 0 (a-c)/(2*wY))+t*(max 0 (b-c)/(2*wY)):=by
   have:=div_le_div_of_nonneg_right f (by positivity:(0:ℚ)<=2*wY)
   linarith [show (t1*max 0 (a-c)+t*max 0 (b-c))/(2*wY) =
     t1*(max 0 (a-c)/(2*wY))+t*(max 0 (b-c)/(2*wY)) by ring]
  nlinarith [i]
 .simp
def u5K (m s q:ℕ):ℕ :=
 let a:=m-q
 a*(a+1)/2
  + (if q+1 <= s then a*(a+1)/2 else 0)
  + (if q+2 <= s then (s-1-q)*a else 0)
lemma uDCY {m s q:ℕ}(a:m<=q):u5K m s q=0:=by
 unfold u5K;have:m-q=0:=Nat.sub_eq_zero_of_le a;simp[this]
lemma uAWe (m s:ℕ) :
  rankKerD m s = ∑ q∈Finset.range (s+1),u5K m s q:=by
 unfold rankKerD;apply Finset.sum_subset (Finset.range_mono (Nat.min_le_left (s+1) m));intro q hq hnot
 have a:m<=q:=by
  rw[Finset.mem_range] at hq hnot;omega
 exact uDCY a
lemma u04 (s:ℕ) {n1 a:ℕ}(h:n1<=a) :
  rankKerD n1 s <= rankKerD a s:=by
 rw[uAWe n1,uAWe a];apply Finset.sum_le_sum;intro q _;unfold u5K;dsimp only;have b:n1-q<=a-q:=Nat.sub_le_sub_right h q
 have d:(n1-q)*(n1-q+1)/2<=(a-q)*(a-q+1)/2 :=
  Nat.div_le_div_right (Nat.mul_le_mul b (Nat.add_le_add_right b 1))
 have c:(s-1-q)*(n1-q)<=(s-1-q)*(a-q):=Nat.mul_le_mul_left _ b;split_ifs<;>omega
lemma uAHZ (m:ℕ) {a b:ℕ}(h:a <= b) :
  rankKerD m a <= rankKerD m b:=by
 rw[uAWe m a,uAWe m b]
 calc
  ∑ q∈Finset.range (a+1),u5K m a q
   ≤ ∑ q∈Finset.range (a+1),u5K m b q:=by
    apply Finset.sum_le_sum
    intro q _
    unfold u5K
    dsimp only
    split_ifs<;>try omega
    .have:a-1-q <= b-1-q:=by omega
     have:=Nat.mul_le_mul_right (m-q) this
     omega
  _ <= ∑ q∈Finset.range (b+1),u5K m b q :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
section ContactRing
variable {A:Type*} [CommRing A]
abbrev BiPoly (A:Type*) [CommRing A]:=Polynomial (Polynomial A)
abbrev ContactPoly (A:Type*) [CommRing A]:=Polynomial (BiPoly A)
noncomputable def dXBi (g:BiPoly A):BiPoly A :=
 ∑ j∈g.support,monomial j (g.coeff j).derivative
lemma um8 {ι:Type*} {R:Type*} [Semiring R](s:Finset ι)(f:ι -> R[X])(n:ℕ) :
  (∑ i∈s,f i).coeff n = ∑ i∈s,(f i).coeff n:=by
 simpa using map_sum (Polynomial.lcoeff R n) f s
lemma udi {ι:Type*} {R:Type*} [Semiring R](s:Finset ι)(f:ι -> R[X])(n:ℕ) :
  (∑ i∈s,f i).coeff n = ∑ i∈s,(f i).coeff n :=
 um8 s f n
lemma coeff_dXBi (g:BiPoly A)(j:ℕ):(dXBi g).coeff j=(g.coeff j).derivative:=by
 classical
 unfold dXBi;rw[um8]
 by_cases a:j∈g.support
 .rw[Finset.sum_eq_single j]
  .simp
  .intro k _ hne;simp[hne]
  .intro b;exact absurd a b
 .have h0:g.coeff j=0:=by simpa [mem_support_iff] using a
  rw[h0,derivative_zero];apply Finset.sum_eq_zero;intro k hk;have hne:k≠j:=fun h=>a (h ▸ hk)
  simp[hne]
lemma dXBi_add (f g:BiPoly A):dXBi (f+g)=dXBi f+dXBi g:=by ext j i;simp[coeff_dXBi]
lemma dXBi_mul (f g:BiPoly A):dXBi (f*g)=dXBi f*g+f*dXBi g:=by
 apply Polynomial.ext;intro j
 simp only[coeff_dXBi,coeff_add,coeff_mul,derivative_sum,derivative_mul];rw[Finset.sum_add_distrib]
noncomputable def contactDeriv (Q:ContactPoly A):ContactPoly A :=
 (∑ k∈Q.support,monomial k (dXBi (Q.coeff k))) +
 (∑ k∈Q.support,monomial (k+1) (Q.coeff k).derivative)
lemma uhv (Q:ContactPoly A)(k:ℕ) :
  (contactDeriv Q).coeff k =
   dXBi (Q.coeff k)+(if k=0 then 0 else (Q.coeff (k-1)).derivative):=by
 classical
 unfold contactDeriv;rw[coeff_add,um8,um8];congr 1
 .by_cases a:k∈Q.support
  .rw[Finset.sum_eq_single k]
   .simp
   .intro j _ hne;simp[hne]
   .intro b;exact absurd a b
  .have h0:Q.coeff k=0:=by simpa [mem_support_iff] using a
   rw[h0];have c:dXBi (0:BiPoly A)=0:=by ext j i;simp[coeff_dXBi]
   rw[c];apply Finset.sum_eq_zero;intro j hj;have hne:j≠k:=fun h=>a (h ▸ hj)
   simp[hne]
 .cases k with
  | zero =>
    simp
  | succ k' =>
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    by_cases a:k'∈Q.support
    .rw[Finset.sum_eq_single k']
     .simp
     .intro j _ hne;simp[hne]
     .intro b;exact absurd a b
    .have h0:Q.coeff k'=0:=by simpa [mem_support_iff] using a
     rw[h0,derivative_zero];apply Finset.sum_eq_zero;intro j hj;have hne:j≠k':=fun h=>a (h ▸ hj)
     simp[hne]
lemma u37 (P Q:ContactPoly A) :
  contactDeriv (P+Q)=contactDeriv P+contactDeriv Q:=by
 ext k j i;simp only[uhv,coeff_add,dXBi_add,derivative_add];split_ifs<;>(simp;try ring)
lemma urS (P Q:ContactPoly A) :
  contactDeriv (P*Q)=contactDeriv P*Q+P*contactDeriv Q:=by
 apply Polynomial.ext;intro k
 simp only[uhv,coeff_add,coeff_mul]
 have c:dXBi (∑ x∈Finset.antidiagonal k,P.coeff x.1*Q.coeff x.2) =
   (∑ x∈Finset.antidiagonal k,dXBi (P.coeff x.1)*Q.coeff x.2) +
   (∑ x∈Finset.antidiagonal k,P.coeff x.1*dXBi (Q.coeff x.2)):=by
  have b:∀ (s:Finset (ℕ × ℕ)) (f:ℕ × ℕ -> BiPoly A),
    dXBi (∑ x∈s,f x) = ∑ x∈s,dXBi (f x):=by
   intro s f
   classical
   induction s using Finset.induction_on with
   | empty=>ext j i;simp[coeff_dXBi]
   | insert a s ha ih=>rw[Finset.sum_insert ha,dXBi_add,ih,Finset.sum_insert ha]
  rw[b]
  simp_rw[dXBi_mul]
  rw[Finset.sum_add_distrib]
 rw[c]
 cases k with
 | zero =>
   simp[Finset.Nat.antidiagonal_zero]
 | succ k' =>
   simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,derivative_sum,derivative_mul];rw[Finset.sum_add_distrib]
   have h1 : ∑ x∈Finset.antidiagonal (k'+1),
     (dXBi (P.coeff x.1)+if x.1=0 then 0 else (P.coeff (x.1-1)).derivative)*Q.coeff x.2 =
     (∑ x∈Finset.antidiagonal (k'+1),dXBi (P.coeff x.1)*Q.coeff x.2) +
     (∑ x∈Finset.antidiagonal k',(P.coeff x.1).derivative*Q.coeff x.2):=by
    simp_rw[add_mul]
    rw[Finset.sum_add_distrib];congr 1;rw[Finset.Nat.sum_antidiagonal_succ];simp
   have h2 : ∑ x∈Finset.antidiagonal (k'+1),
     P.coeff x.1*(dXBi (Q.coeff x.2)+if x.2=0 then 0 else (Q.coeff (x.2-1)).derivative) =
     (∑ x∈Finset.antidiagonal (k'+1),P.coeff x.1*dXBi (Q.coeff x.2)) +
     (∑ x∈Finset.antidiagonal k',P.coeff x.1*(Q.coeff x.2).derivative):=by
    simp_rw[mul_add]
    rw[Finset.sum_add_distrib];congr 1;rw[Finset.Nat.sum_antidiagonal_succ'];simp
   rw[h1,h2];ring
noncomputable def wdeg (wY:ℕ)(Q:ContactPoly A):ℕ :=
 Q.support.sup fun k =>
  (Q.coeff k).support.sup fun j =>
   ((Q.coeff k).coeff j).support.sup fun i =>
    i+j*wY+k*(wY-1)
lemma ug4 (wY W:ℕ)(Q:ContactPoly A) :
  wdeg wY Q<=W ↔
   ∀ k j i,((Q.coeff k).coeff j).coeff i≠0 -> i+j*wY+k*(wY-1)<=W:=by
 unfold wdeg;simp only[Finset.sup_le_iff,mem_support_iff];constructor
 .intro h k j i hi
  have a:(Q.coeff k).coeff j≠0:=fun h0=>hi (by simp[h0])
  have b:Q.coeff k≠0:=fun h0=>a (by simp[h0])
  exact h k b j a i hi
 .intro h k _ j _ i hi
  exact h k j i hi
lemma uAnR (wY:ℕ)(e:1<=wY)(Q:ContactPoly A)(c:contactDeriv Q≠0) :
  wdeg wY (contactDeriv Q)+1<=wdeg wY Q:=by
 have l:wdeg wY (contactDeriv Q)<=wdeg wY Q-1:=by
  rw[ug4];intro k j i hne;rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative] at hne
  by_cases h1:((Q.coeff k).coeff j).coeff (i+1)*((i:A)+1)≠0
  .have a:((Q.coeff k).coeff j).coeff (i+1)≠0:=left_ne_zero_of_mul h1
   have hw:=(ug4 wY (wdeg wY Q) Q).mp le_rfl k j (i+1) a;omega
  .push Not at h1
   rw[h1,zero_add] at hne
   cases k with
   | zero=>simp at hne
   | succ k' =>
     simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative] at hne;rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C] at hne
     have a:((Q.coeff k').coeff (j+1)).coeff i≠0:=left_ne_zero_of_mul hne;have hw:=(ug4 wY (wdeg wY Q) Q).mp le_rfl k' (j+1) i a
     have:i+(j+1)*wY+k' * (wY-1)=i+j*wY+(k'+1)*(wY-1)+1:=by
      zify [e];ring
     omega
 have h:1<=wdeg wY Q:=by
  by_contra h0
  have d:wdeg wY Q=0:=by omega
  apply c;ext k j i;rw[uhv,coeff_add,coeff_add,coeff_dXBi,coeff_derivative,coeff_zero]
  have b:∀ k' j' i',1 <= i'+j' * wY+k' * (wY-1) ->
    ((Q.coeff k').coeff j').coeff i'=0:=by
   intro k' j' i' hge
   by_contra a
   have:=(ug4 wY 0 Q).mp (by rw[d]) k' j' i' a
   omega
  have f:((Q.coeff k).coeff j).coeff (i+1)=0:=b k j (i+1) (by omega)
  rw[f,zero_mul,zero_add]
  cases k with
  | zero=>simp
  | succ k' =>
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,coeff_derivative];rw[show ((j:Polynomial A)+1)=C ((j:A)+1) by simp,coeff_mul_C]
    have g:((Q.coeff k').coeff (j+1)).coeff i=0:=b k' (j+1) i (by nlinarith)
    rw[g,zero_mul,coeff_zero,coeff_zero]
 omega
lemma wdeg_mul [IsDomain A](wY:ℕ) {P Q:ContactPoly A}(hP:P≠0)(hQ:Q≠0) :
  wdeg wY (P*Q)=wdeg wY P+wdeg wY Q:=by
 apply le_antisymm
 .rw[ug4]
  intro k j i hne
  rw[coeff_mul,um8,um8] at hne
  obtain ⟨⟨k1,k2⟩,hk12,hne1⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
  rw[coeff_mul,um8] at hne1
  obtain ⟨⟨j1,j2⟩,hj12,hne2⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne1
  rw[coeff_mul] at hne2
  obtain ⟨⟨i1,i2⟩,hi12,hne3⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne2
  have g:((P.coeff k1).coeff j1).coeff i1≠0:=left_ne_zero_of_mul hne3
  have l:((Q.coeff k2).coeff j2).coeff i2≠0:=right_ne_zero_of_mul hne3
  have aw:=(ug4 wY (wdeg wY P) P).mp le_rfl k1 j1 i1 g
  have ax:=(ug4 wY (wdeg wY Q) Q).mp le_rfl k2 j2 i2 l
  have hk:=Finset.mem_antidiagonal.mp hk12
  have hj:=Finset.mem_antidiagonal.mp hj12
  have hi:=Finset.mem_antidiagonal.mp hi12
  have:i+j*wY+k*(wY-1) =
    (i1+j1*wY+k1*(wY-1))+(i2+j2*wY+k2*(wY-1)):=by
   rw[<- hk,<- hj,<- hi];ring
  omega
 ·
  classical
  let b (F:ContactPoly A):Finset (ℕ × ℕ × ℕ) :=
   F.support.biUnion fun k =>
    (F.coeff k).support.biUnion fun j =>
     ((F.coeff k).coeff j).support.image fun i=>(k,j,i)
  have a:∀ (F:ContactPoly A) (k j i:ℕ),
    (k,j,i)∈b F↔((F.coeff k).coeff j).coeff i≠0:=by
   intro F k j i
   simp only[b,Finset.mem_biUnion,Finset.mem_image,mem_support_iff,Prod.mk.injEq]
   constructor
   .rintro ⟨k',_,j',_,i',hi',rfl,rfl,rfl⟩;exact hi'
   .intro hi
    have hj:(F.coeff k).coeff j≠0:=fun h=>hi (by simp[h])
    have hk:F.coeff k≠0:=fun h=>hj (by simp[h])
    exact ⟨k,hk,j,hj,i,hi,rfl,rfl,rfl⟩
  have hne3:∀ (F:ContactPoly A),F≠0 -> (b F).Nonempty:=by
   intro F hF
   have hk:F.support.Nonempty:=Polynomial.support_nonempty.mpr hF
   obtain ⟨k,hk'⟩:=hk
   have hj:(F.coeff k).support.Nonempty :=
    Polynomial.support_nonempty.mpr (mem_support_iff.mp hk')
   obtain ⟨j,hj'⟩:=hj
   have hi:((F.coeff k).coeff j).support.Nonempty :=
    Polynomial.support_nonempty.mpr (mem_support_iff.mp hj')
   obtain ⟨i,hi'⟩:=hi
   exact ⟨(k,j,i),(a F k j i).mpr (mem_support_iff.mp hi')⟩
  let m (p:ℕ × ℕ × ℕ):ℕ × ℕ × ℕ :=
   (p.2.2+p.2.1*wY+p.1*(wY-1),p.1,p.2.1)
  have al:∀ p q:ℕ × ℕ × ℕ,m p=m q -> p=q:=by
   rintro ⟨k1,j1,i1⟩ ⟨k2,j2,i2⟩ h
   simp only[m,Prod.mk.injEq] at h
   obtain ⟨hw,rfl,rfl⟩:=h
   have:i1=i2:=by omega
   subst this;rfl
  let d (p:ℕ × ℕ × ℕ):ℕ ×ₗ ℕ ×ₗ ℕ :=
   toLex (p.2.2+p.2.1*wY+p.1*(wY-1),toLex (p.1,p.2.1))
  have ad:∀ p q:ℕ × ℕ × ℕ,
    let n:=(p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)
    (n.2.2+n.2.1*wY+n.1*(wY-1)) =
     (p.2.2+p.2.1*wY+p.1*(wY-1))+(q.2.2+q.2.1*wY+q.1*(wY-1)):=by
   rintro ⟨k1,j1,i1⟩ ⟨k2,j2,i2⟩;dsimp;ring
  obtain ⟨pM,hpM_mem,hpM_max⟩:=Finset.exists_max_image (b P) d (hne3 P hP)
  obtain ⟨qM,hqM_mem,hqM_max⟩:=Finset.exists_max_image (b Q) d (hne3 Q hQ)
  have aj:wdeg wY P=pM.2.2+pM.2.1*wY+pM.1*(wY-1):=by
   apply le_antisymm
   .rw[ug4]
    intro k j i hne
    have f:=hpM_max (k,j,i) ((a P k j i).mpr hne)
    exact (Prod.Lex.le_iff.mp f).elim (fun h=>le_of_lt h) (fun h=>h.1.le)
   .exact (ug4 wY (wdeg wY P) P).mp le_rfl pM.1 pM.2.1 pM.2.2 ((a P _ _ _).mp hpM_mem)
  have ak:wdeg wY Q=qM.2.2+qM.2.1*wY+qM.1*(wY-1):=by
   apply le_antisymm
   .rw[ug4]
    intro k j i hne
    have f:=hqM_max (k,j,i) ((a Q k j i).mpr hne)
    exact (Prod.Lex.le_iff.mp f).elim (fun h=>le_of_lt h) (fun h=>h.1.le)
   .exact (ug4 wY (wdeg wY Q) Q).mp le_rfl qM.1 qM.2.1 qM.2.2 ((a Q _ _ _).mp hqM_mem)
  have ae:(((P*Q).coeff (pM.1+qM.1)).coeff (pM.2.1+qM.2.1)).coeff (pM.2.2+qM.2.2)≠0:=by
   have e:∀ k1 k2 j1 j2 i1 i2,
     k1+k2=pM.1+qM.1 -> j1+j2=pM.2.1+qM.2.1 -> i1+i2=pM.2.2+qM.2.2 ->
     ((P.coeff k1).coeff j1).coeff i1*((Q.coeff k2).coeff j2).coeff i2≠0 ->
     (k1,j1,i1)=pM/\(k2,j2,i2)=qM:=by
    intro k1 k2 j1 j2 i1 i2 hk hj hi hprod
    have g:(k1,j1,i1)∈b P:=(a P _ _ _).mpr (left_ne_zero_of_mul hprod)
    have l:(k2,j2,i2)∈b Q:=(a Q _ _ _).mpr (right_ne_zero_of_mul hprod)
    have ab:=hpM_max (k1,j1,i1) g
    have ac:=hqM_max (k2,j2,i2) l
    have au:i1+j1*wY+k1*(wY-1)<=pM.2.2+pM.2.1*wY+pM.1*(wY-1) :=
     (Prod.Lex.le_iff.mp ab).elim le_of_lt (fun h=>h.1.le)
    have av:i2+j2*wY+k2*(wY-1)<=qM.2.2+qM.2.1*wY+qM.1*(wY-1) :=
     (Prod.Lex.le_iff.mp ac).elim le_of_lt (fun h=>h.1.le)
    have aq:(i1+j1*wY+k1*(wY-1))+(i2+j2*wY+k2*(wY-1)) =
      (pM.2.2+pM.2.1*wY+pM.1*(wY-1))+(qM.2.2+qM.2.1*wY+qM.1*(wY-1)):=by
     have:(i1+i2)+(j1+j2)*wY+(k1+k2)*(wY-1) =
       (pM.2.2+qM.2.2)+(pM.2.1+qM.2.1)*wY+(pM.1+qM.1)*(wY-1):=by
      rw[hi,hj,hk]
     linarith
    have ah:i1+j1*wY+k1*(wY-1)=pM.2.2+pM.2.1*wY+pM.1*(wY-1):=by omega
    have ai:i2+j2*wY+k2*(wY-1)=qM.2.2+qM.2.1*wY+qM.1*(wY-1):=by omega
    have w:toLex (k1,j1)<=toLex (pM.1,pM.2.1):=by
     rcases Prod.Lex.le_iff.mp ab with hlt | ⟨_,h2⟩
     .exfalso;dsimp[d] at hlt;omega
     .exact h2
    have aa:toLex (k2,j2)<=toLex (qM.1,qM.2.1):=by
     rcases Prod.Lex.le_iff.mp ac with hlt | ⟨_,h2⟩
     .exfalso;dsimp[d] at hlt;omega
     .exact h2
    have ao:k1<=pM.1:=(Prod.Lex.le_iff.mp w).elim le_of_lt (fun h=>h.1.le)
    have ap:k2<=qM.1:=(Prod.Lex.le_iff.mp aa).elim le_of_lt (fun h=>h.1.le)
    have s:k1=pM.1:=by omega
    have v:k2=qM.1:=by omega
    have am:j1<=pM.2.1:=by
     rcases Prod.Lex.le_iff.mp w with hlt | ⟨_,h2⟩
     .exfalso;simp at hlt;omega
     .exact h2
    have an:j2<=qM.2.1:=by
     rcases Prod.Lex.le_iff.mp aa with hlt | ⟨_,h2⟩
     .exfalso;simp at hlt;omega
     .exact h2
    have o:j1=pM.2.1:=by omega
    have r:j2=qM.2.1:=by omega
    have af:i1=pM.2.2:=by rw[s,o] at ah;omega
    have ag:i2=qM.2.2:=by rw[v,r] at ai;omega
    exact ⟨Prod.ext s (Prod.ext o af),Prod.ext v (Prod.ext r ag)⟩
   rw[coeff_mul,um8,um8]
   rw[Finset.sum_eq_single (pM.1,qM.1)]
   .rw[coeff_mul,um8]
    rw[Finset.sum_eq_single (pM.2.1,qM.2.1)]
    .rw[coeff_mul]
     rw[Finset.sum_eq_single (pM.2.2,qM.2.2)]
     .exact mul_ne_zero ((a P _ _ _).mp hpM_mem) ((a Q _ _ _).mp hqM_mem)
     .intro x hx hne
      by_contra hnz
      have:=e pM.1 qM.1 pM.2.1 qM.2.1 x.1 x.2 rfl rfl (Finset.mem_antidiagonal.mp hx) hnz
      exact hne (Prod.ext (congrArg (fun t=>t.2.2) this.1) (congrArg (fun t=>t.2.2) this.2))
     .intro c;simp at c
    .intro y hy hne
     rw[coeff_mul]
     apply Finset.sum_eq_zero
     intro x hx
     by_contra hnz
     have:=e pM.1 qM.1 y.1 y.2 x.1 x.2 rfl (Finset.mem_antidiagonal.mp hy) (Finset.mem_antidiagonal.mp hx) hnz
     exact hne (Prod.ext (congrArg (fun t=>t.2.1) this.1) (congrArg (fun t=>t.2.1) this.2))
    .intro c;simp at c
   .intro z hz hne
    rw[coeff_mul,um8]
    apply Finset.sum_eq_zero
    intro y hy
    rw[coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    by_contra hnz
    have:=e z.1 z.2 y.1 y.2 x.1 x.2 (Finset.mem_antidiagonal.mp hz)
     (Finset.mem_antidiagonal.mp hy) (Finset.mem_antidiagonal.mp hx) hnz
    exact hne (Prod.ext (congrArg (fun t=>t.1) this.1) (congrArg (fun t=>t.1) this.2))
   .intro c;simp at c
  have ar:=(ug4 wY (wdeg wY (P*Q)) (P*Q)).mp le_rfl
   (pM.1+qM.1) (pM.2.1+qM.2.1) (pM.2.2+qM.2.2) ae
  rw[aj,ak]
  have:=ad pM qM
  dsimp at this
  omega
lemma uAdu [IsDomain A](wY:ℕ)(b:1<=wY) {F:ContactPoly A}(c:F≠0) :
  F∣contactDeriv F↔contactDeriv F=0:=by
 constructor
 .rintro ⟨G,hG⟩
  by_contra hne
  have a:G≠0:=by
   intro h0;rw[h0,mul_zero] at hG;exact hne hG
  have h1:=uAnR wY b F hne;rw[hG,wdeg_mul wY c a] at h1;omega
 .intro h0;rw[h0];exact dvd_zero F
