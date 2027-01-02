import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart5
set_option Elab.async false
set_option linter.all false
section UnitGroupOfBinary6407IntSmallCertsPart2
section
section
namespace ProximityPrize.SubmissionBinaryLower.fl3
open u3W Og
abbrev Branch:=Sum iDb iDc
structure Key where
 branch:Branch
 cLoNum:ℕ
 cLoDen:ℕ
 cHiNum:ℕ
 cHiDen:ℕ
 gap:ℕ×ℕ×ℕ×ℕ
 deriving DecidableEq
end ProximityPrize.SubmissionBinaryLower.fl3
end
section
open ProximityPrize.SubmissionBinaryLower fl3 u3W
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace hD4
end hD4
end
namespace ProximityPrize.SubmissionBinaryLower.ul8
open Polynomial ubi NQ ukp utP
open scoped BigOperators
set_option maxHeartbeats 600000
local notation (priority:=high) "X" => Polynomial.X
def charge(d₂ dg d₁ r:ℕ):ℕ:=
 if d₂=8/\dg=8/\d₁=9 then max (r-dg) (r%2) else r-dg
theorem hGY(d₂ dg d₁ r:ℕ)(h:dg<=r):
  charge d₂ dg d₁ r=r-dg:=by
 unfold charge
 split_ifs with a
 ·rw[max_eq_left]
  have b:=a.2.1
  rcases eq_or_lt_of_le h with c | d
  ·omega
  ·omega
 ·rfl
theorem hG1(d₂ dg d₁ a b c:ℕ)(g:a<=b)(h:c=b-a)
  (d:0< c->dg<=a):
  charge d₂ dg d₁ a+c<=charge d₂ dg d₁ b:=by
 by_cases zero:c=0
 ·have f:a=b:=by omega
  rw[zero,add_zero,f]
 ·have e:=d (Nat.pos_of_ne_zero zero)
  rw[hGY _ _ _ _ e,hGY _ _ _ _ (e.trans g)]
  omega
private theorem lr8{F:Type*} [Field F](x y:F)(p:F[X])
  (a:p.eval x≠0):
  aoq x y (C p:BiPoly F)=0:=by
 by_contra! d
 have b:=um7 x y (C p:BiPoly F)
 have h:=b 0 0 (by simpa using Nat.pos_of_ne_zero d)
 have c:((tU x y (C p:BiPoly F)).coeff 0).coeff 0=p.eval x:=by
  unfold tU
  rw[Polynomial.map_C,Polynomial.C_comp,Polynomial.coeff_C_zero]
  change (p.comp (C x+Polynomial.X)).coeff 0=p.eval x
  rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp]
  simp
 exact a (c ▸ h)
theorem lZ1{F J:Type*} [Field F] [CharP F 2] [Fintype J] [DecidableEq J]
  (w:ℕ)(x:J ↪ F)(y:J->F)(k:J→ℕ)(p:F[X])(d:BiPoly F)
  (z:p≠0)(e:d≠0)
  (q: ∀ j i,(d.coeff j).coeff i≠0->i%2=0/\j%2=0):
  let g:=C p*d
  let r (i:J):=min (2*k i) (aoq (x i) (y i) g)
  (∑ i,max (r i-g.natDegree) (r i%2))<=wdegBi w g-g.natDegree*w:=by
 intro g r
 have D:g≠0:=mul_ne_zero (C_ne_zero.mpr z) e
 have A:g.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr D
 have c i:=fmx (x i) (y i) d q
 have o i (_:i∈(Finset.univ:Finset J)):
   (X-C (x i))^max (r i-g.natDegree) (r i%2)∣g.leadingCoeff:=by
  rcases le_total (r i-g.natDegree) (r i%2) with h | h
  ·rw[max_eq_right h]
   by_cases n:r i%2=0
   ·rw[n,pow_zero]
    exact one_dvd _
   ·have s:p.eval (x i)=0:=by
     by_contra l
     have B:=lr8 (x i) (y i) p l
     have f:=cP1 (x i) (y i) (C_ne_zero.mpr z) e
     change aoq (x i) (y i) g=_ at f
     rw[B,zero_add] at f
     unfold r at n
     rw[f] at n
     have m:=c i
     omega
    have v:r i%2=1:=by omega
    rw[v,pow_one]
    change X-C (x i)∣(C p*d).leadingCoeff
    rw[leadingCoeff_mul,leadingCoeff_C]
    exact dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr s) _
  ·rw[max_eq_left h]
   apply u8C (x i) (y i) g _ _ rfl
   intro a b t
   exact um7 _ _ _ a b (t.trans_le (Nat.min_le_right _ _))
 have E:g.leadingCoeff.natDegree<=wdegBi w g-g.natDegree*w:=by
  have u:=leadingCoeff_ne_zero.mpr A
  have h:=(uoe w _ g).mp le_rfl g.natDegree _ u
  omega
 exact(uxL x Finset.univ g.leadingCoeff A _ o).trans E
end ProximityPrize.SubmissionBinaryLower.ul8
namespace ProximityPrize.SubmissionBinaryLower.u1Q
open ubi
open ubl
open ubx (A)
open scoped BigOperators
set_option maxHeartbeats 1000000
def upper(w cap s:ℕ)(z:ℚ):ℚ:=
 ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2,
  if k+r<=s then∑b∈Finset.range (cap/(2*w)+1),
   max 0 ((z-((k*(w-1)+r*w+2*b*w:ℕ):ℚ))/2+1)
  else 0
theorem cMy(w cap W s:ℕ)(z:ℚ)(n:0< w)
  (m:W<=cap)(o:(W:ℚ)<=z):(udw w W s:ℚ)<=upper w cap s z:=by
 unfold udw upper
 rw[Nat.cast_sum]
 apply Finset.sum_le_sum
 intro k _
 rw[Nat.cast_sum]
 apply Finset.sum_le_sum
 intro r _
 split_ifs with j
 ·set c:=k*(w-1)+r*w
  by_cases h:c<=W
  ·simp only[h, ↓reduceIte]
   rw[<-eia w (W-c) n,Nat.cast_sum]
   have a:Finset.range ((W-c)/(2*w)+1)⊆Finset.range (cap/(2*w)+1):=
    Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right ((Nat.sub_le _ _).trans m)))
   refine(Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg a (by
    intro i _ _
    exact le_max_left _ _))
   intro b l
   have f:b<=(W-c)/(2*w):=Nat.lt_succ_iff.mp (Finset.mem_range.mp l)
   have g:2*b*w<=W-c:=by
    rw[show 2*b*w=b*(2*w) by ring]
    exact(Nat.mul_le_mul_right _ f).trans (Nat.div_mul_le_self _ _)
   have d:=Nat.div_mul_le_self (W-c-2*b*w) 2
   have e:(((W-c-2*b*w)/2:ℕ):ℚ)*2<=((W-c-2*b*w:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sub g,Nat.cast_sub h] at e
   push_cast at e
   apply le_max_of_le_right
   push_cast
   linarith only[e,o]
  ·simp only[h, ↓reduceIte,Nat.cast_zero]
   exact Finset.sum_nonneg (fun _ _=>le_max_left _ _)
 ·simp
private theorem lXq(c x y t:ℚ)(h0:0<=t)(h1:t<=1):
  max 0 ((((1-t)*x+t*y)-c)/2+1) <=
   (1-t)*max 0 ((x-c)/2+1)+t*max 0 ((y-c)/2+1):=by
 have d:0<=1-t:=by linarith
 apply max_le
 ·positivity
 ·have a:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((x-c)/2+1)) d
  have b:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((y-c)/2+1)) h0
  nlinarith only[a,b]
theorem meR(w cap s:ℕ)(x y t:ℚ)(h0:0<=t)(h1:t<=1):
  upper w cap s ((1-t)*x+t*y)<=(1-t)*upper w cap s x+t*upper w cap s y:=by
 unfold upper
 simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 apply Finset.sum_le_sum
 intro r _
 split_ifs
 ·simp only[Finset.mul_sum,<-Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _=>lXq _ x y t h0 h1)
 ·simp
def cR2(w cap s:ℕ)(z a:ℤ):ℤ:=
 4*w*a*(∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2,
  if k+r<=s then∑b∈Finset.range (cap/(2*w)+1),
   max 0 (z-((k*(w-1)+r*w+2*b*w:ℕ):ℤ)*a+2*a)
  else 0)
theorem meO(w cap s:ℕ)(z c:ℤ)(f:0< w)(e:0< c):
  (cR2 w cap s z c:ℚ)/((8*(w:ℤ)*c*c:ℤ):ℚ)=upper w cap s ((z:ℚ)/c):=by
 have d:(0:ℚ)< c:=by exact_mod_cast e
 have g:(0:ℚ)< w:=by exact_mod_cast f
 unfold cR2 upper
 push_cast
 rw[show ∀ a:ℚ,4*(w:ℚ)*(c:ℚ)*a/(8*w*c*c)=a/(2*(c:ℚ)) from by
  intro a
  field_simp[d.ne',g.ne']
<;>ring]
 simp only[Finset.sum_div]
 apply Finset.sum_congr rfl
 intro k _
 apply Finset.sum_congr rfl
 intro r _
 split_ifs
 ·rw[Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw[<-max_div_div_right (by positivity:(0:ℚ)<=2*(c:ℚ)),zero_div]
  congr 1
  field_simp[d.ne']
<;>ring
 ·simp
def a8U(w cap s:ℕ)(z:ℚ):=max 1 (upper w cap s z)
def u5v(w cap s:ℕ)(z a:ℤ):=
 max (8*(w:ℤ)*a*a) (cR2 w cap s z a)
theorem cMx(w cap s:ℕ)(x y t:ℚ)(h0:0<=t)(h1:t<=1):
  a8U w cap s ((1-t)*x+t*y)<=(1-t)*a8U w cap s x+t*a8U w cap s y:=by
 unfold a8U
 have c:=sub_nonneg.mpr h1
 apply max_le
 ·have a:=mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s x)) c
  have b:=mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s y)) h0
  nlinarith only[a,b]
 ·have a:=mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s x)) c
  have b:=mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s y)) h0
  linarith only[meR w cap s x y t h0 h1,a,b]
theorem cMw(w cap s:ℕ)(z a:ℤ)(d:0< w)(c:0< a):
  (u5v w cap s z a:ℚ)/((8*(w:ℤ)*a*a:ℤ):ℚ)=a8U w cap s ((z:ℚ)/a):=by
 have b:0<((8*(w:ℤ)*a*a:ℤ):ℚ):=by positivity
 unfold u5v a8U
 rw[Int.cast_max,<-max_div_div_right b.le,div_self b.ne',meO w cap s z a d c]
def enabled(d m s:ℕ):Bool:=decide (d=2/\m=8/\s=6)
end ProximityPrize.SubmissionBinaryLower.u1Q
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace uke
open ubl ubi usf umb Og
open scoped BigOperators
lemma hzN{a b x:ℚ}(h:a<b):
  x=(1-(x-a)/(b-a))*a+((x-a)/(b-a))*b:=by
 have c:b-a≠0:=(sub_pos.mpr h).ne'
 field_simp[c];ring
lemma u0C{t a b B:ℚ}(d:0<=t)(h:t<=1)(f:a<B)(g:b<B):
  (1-t)*a+t*b<B:=by
 by_cases e:t=0
 ·subst e;linarith
 ·have c:0<t:=lt_of_le_of_ne d (Ne.symm e)
  have j:(1-t)*a<=(1-t)*B:=mul_le_mul_of_nonneg_left f.le (by linarith)
  have k:t*b<t*B:=mul_lt_mul_of_pos_left g c
  linarith
lemma djB{m s₁ s₂:ℕ}(h:s₁<=s₂):rankKerD m s₁<=rankKerD m s₂:=by
 unfold rankKerD
 have b:Finset.range (min (s₁+1) m)⊆Finset.range (min (s₂+1) m):=
  Finset.range_mono (by omega)
 calc
  ∑ q∈Finset.range (min (s₁+1) m),_
   <= ∑ q∈Finset.range (min (s₁+1) m),
     ((m-q)*(m-q+1)/2 +
      (if q+1<=s₂ then (m-q)*(m-q+1)/2 else 0) +
      if q+2<=s₂ then (s₂-1-q)*(m-q) else 0):=by
    apply Finset.sum_le_sum;intro q _
    have a:(s₁-1-q)*(m-q)<=(s₂-1-q)*(m-q):=
     Nat.mul_le_mul_right _ (by omega)
    apply Nat.add_le_add
    ·apply Nat.add_le_add le_rfl
     by_cases c:q+1<=s₁
     ·rw[if_pos c,if_pos (by omega)]
     ·rw[if_neg c];exact Nat.zero_le _
    ·by_cases d:q+2<=s₁
     ·rw[if_pos d,if_pos (by omega)];exact a
     ·rw[if_neg d];exact Nat.zero_le _
  _ <= ∑ q∈Finset.range (min (s₂+1) m),_:=
    Finset.sum_le_sum_of_subset_of_nonneg b (fun _ _ _=>Nat.zero_le _)
def djA(m s:ℕ):ℕ:=
 ∑ q∈Finset.range (min (s+1) (m+1)),
  ((m+1-q)+(if q+1<=s then (m+1-q) else 0) +
   (if q+2<=s then (s-1-q) else 0))
lemma fvd(m s:ℕ):
  rankKerD (m+1) s=rankKerD m s+djA m s:=by
 unfold rankKerD djA
 by_cases l:s+1<=m
 ·have f:min (s+1) (m+1)=s+1:=min_eq_left (by omega)
  have g:min (s+1) m=s+1:=min_eq_left l
  rw[f,g,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro q j
  have k:q < m:=by simp only[Finset.mem_range] at j;omega
  have d:(m+1-q)*(m+1-q+1)/2=(m-q)*(m-q+1)/2+(m+1-q):=by
   have a:m+1-q=(m-q)+1:=by omega
   rw[a]
   have c:((m-q)+1)*((m-q)+1+1)=(m-q)*((m-q)+1)+2*((m-q)+1):=by ring
   rw[c,Nat.add_mul_div_left _ _ (by norm_num)]
  have b:(s-1-q)*(m+1-q)=(s-1-q)*(m-q)+(s-1-q):=by
   have a:m+1-q=(m-q)+1:=by omega
   rw[a,Nat.mul_succ]
  simp only[d,b]
  split_ifs<;>omega
 ·have f:min (s+1) (m+1)=m+1:=min_eq_right (by omega)
  have g:min (s+1) m=m:=min_eq_right (by omega)
  rw[f,g,Finset.sum_range_succ,Finset.sum_range_succ]
  have e:
    (∑ q∈Finset.range m,
     ((m+1-q)*(m+1-q+1)/2 +
      (if q+1<=s then (m+1-q)*(m+1-q+1)/2 else 0) +
      if q+2<=s then (s-1-q)*(m+1-q) else 0)) =
    (∑ q∈Finset.range m,
     ((m-q)*(m-q+1)/2 +
      (if q+1<=s then (m-q)*(m-q+1)/2 else 0) +
      if q+2<=s then (s-1-q)*(m-q) else 0)) +
    (∑ q∈Finset.range m,
     ((m+1-q)+(if q+1<=s then (m+1-q) else 0) +
      if q+2<=s then (s-1-q) else 0)):=by
   rw[<- Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro q j
   have k:q < m:=Finset.mem_range.mp j
   have d:(m+1-q)*(m+1-q+1)/2=(m-q)*(m-q+1)/2+(m+1-q):=by
    have a:m+1-q=(m-q)+1:=by omega
    rw[a]
    have c:((m-q)+1)*((m-q)+1+1)=(m-q)*((m-q)+1)+2*((m-q)+1):=by ring
    rw[c,Nat.add_mul_div_left _ _ (by norm_num)]
   have b:(s-1-q)*(m+1-q)=(s-1-q)*(m-q)+(s-1-q):=by
    have a:m+1-q=(m-q)+1:=by omega
    rw[a,Nat.mul_succ]
   simp only[d,b]
   split_ifs<;>omega
  rw[e]
  have h:m+1-m=1:=by omega
  simp only[h,Nat.mul_one,show 1*(1+1)/2=1 by rfl]
  split_ifs<;>omega
lemma miw(m s:ℕ):djA m s<=djA (m+1) s:=by
 unfold djA
 have a:Finset.range (min (s+1) (m+1))⊆Finset.range (min (s+1) (m+2)):=
  Finset.range_mono (by omega)
 calc
  ∑ q∈Finset.range (min (s+1) (m+1)),_
   <= ∑ q∈Finset.range (min (s+1) (m+1)),
     ((m+2-q)+(if q+1<=s then (m+2-q) else 0) +
      if q+2<=s then (s-1-q) else 0):=by
    apply Finset.sum_le_sum;intro q _
    split_ifs<;>omega
  _ <= ∑ q∈Finset.range (min (s+1) (m+2)),_:=
    Finset.sum_le_sum_of_subset_of_nonneg a (fun _ _ _=>Nat.zero_le _)
lemma cL4{a b s:ℕ}(h:a<=b):rankKerD a s<=rankKerD b s:=by
 induction h with
 | refl=>exact le_rfl
 | @step n _ ih=>
  rw[fvd]
  omega
lemma miz(m s:ℕ):
  2*rankKerD (m+1) s<=rankKerD m s+rankKerD (m+2) s:=by
 have a:=fvd m s
 have b:=fvd (m+1) s
 have c:=miw m s
 rw[show m+2=(m+1)+1 from rfl,b,a]
 omega
theorem fvc(d m s a k:ℕ)(A:1<=a)(E:a<=k):
  al3 d m s k <=
   al3 d m s a+(al3 d m s a-al3 d m s (a-1))*((k-a:ℕ):ℚ):=by
 have b: ∀ j:ℕ,
   (rankKerD (m-j) (s-d):ℤ)-(rankKerD (m-(j+1)) (s-d):ℤ) >=
   (rankKerD (m-(j+1)) (s-d):ℤ)-(rankKerD (m-(j+2)) (s-d):ℤ):=by
  intro j
  by_cases D:j+2<=m
  ·have g:m-(j+1)=(m-(j+2))+1:=by omega
   have h:m-j=(m-(j+2))+2:=by omega
   rw[g,h]
   have x:=miz (m-(j+2)) (s-d)
   omega
  ·by_cases B:j+1<=m
   ·have q:m-(j+2)=0:=by omega
    have g:m-(j+1)=0:=by omega
    have h:m-j=1:=by omega
    rw[q,g,h]
    have v:rankKerD 0 (s-d)<=rankKerD 1 (s-d):=cL4 (by omega)
    omega
   ·have q:m-(j+2)=0:=by omega
    have g:m-(j+1)=0:=by omega
    have h:m-j=0:=by omega
    rw[q,g,h]
 have c: ∀ t:ℕ,
   (rankKerD (m-(a+t)) (s-d):ℤ)-(rankKerD (m-(a+t+1)) (s-d):ℤ) <=
   (rankKerD (m-(a-1)) (s-d):ℤ)-(rankKerD (m-a) (s-d):ℤ):=by
  intro t
  induction t with
  | zero=>
   have z:a=(a-1)+1:=by omega
   have r:a+1=(a-1)+2:=by omega
   simpa only [Nat.add_zero,<- z,<- r] using b (a-1)
  | succ t ih=>
   have g:=b (a+t)
   have h:a+(t+1)=a+t+1:=by omega
   have y:a+t+1+1=a+t+2:=by omega
   rw[h,y];omega
 have o: ∀ t:ℕ,
   (rankKerD (m-a) (s-d):ℤ)-(rankKerD (m-(a+t)) (s-d):ℤ) <=
   (t:ℤ)*((rankKerD (m-(a-1)) (s-d):ℤ)-(rankKerD (m-a) (s-d):ℤ)):=by
  intro t
  induction t with
  | zero=>simp
  | succ t ih=>
   have G:=c t
   have g:a+(t+1)=a+t+1:=by omega
   rw[g];push_cast;linarith
 have l:a+(k-a)=k:=by omega
 have w:=o (k-a)
 rw[l] at w
 have C:((rankKerD (m-a) (s-d):ℚ)-(rankKerD (m-k) (s-d):ℚ)) <=
   ((k-a:ℕ):ℚ)*((rankKerD (m-(a-1)) (s-d):ℚ)-(rankKerD (m-a) (s-d):ℚ)):=by
  exact_mod_cast w
 unfold al3
 by_cases p:m=0
 ·subst p;simp
 ·have n:rankKerD (m-k) (s-d)<=rankKerD m s:=
   (cL4 (Nat.sub_le m k)).trans (djB (Nat.sub_le s d))
  have f:rankKerD (m-a) (s-d)<=rankKerD m s:=
   (cL4 (Nat.sub_le m a)).trans (djB (Nat.sub_le s d))
  have e:rankKerD (m-(a-1)) (s-d)<=rankKerD m s:=
   (cL4 (Nat.sub_le m (a-1))).trans (djB (Nat.sub_le s d))
  rw[Nat.cast_sub n,Nat.cast_sub f,Nat.cast_sub e]
  have u:(0:ℚ)<(m:ℚ)*(m:ℚ):=by
   have:(0:ℚ)<(m:ℚ):=by exact_mod_cast Nat.pos_of_ne_zero p
   positivity
  rw[show (((rankKerD m s:ℚ)-(rankKerD (m-a) (s-d):ℚ))/((m:ℚ)*(m:ℚ)) +
    (((rankKerD m s:ℚ)-(rankKerD (m-a) (s-d):ℚ))/((m:ℚ)*(m:ℚ)) -
     ((rankKerD m s:ℚ)-(rankKerD (m-(a-1)) (s-d):ℚ))/((m:ℚ)*(m:ℚ))) *
    ((k-a:ℕ):ℚ)) =
    (((rankKerD m s:ℚ)-(rankKerD (m-a) (s-d):ℚ)) +
     ((rankKerD (m-(a-1)) (s-d):ℚ)-(rankKerD (m-a) (s-d):ℚ))*((k-a:ℕ):ℚ)) /
    ((m:ℚ)*(m:ℚ)) by ring]
  exact div_le_div_of_nonneg_right (by linarith) u.le
theorem ei0(b m dg p:ℕ)(f:0<b)(g:0<dg)
  (G:2*b<=m):
  uk7 b m dg p 2=dg*m+b*p-2*b*dg:=by
 have A:b≠0:=Nat.ne_of_gt f
 have B:dg≠0:=Nat.ne_of_gt g
 unfold uk7
 simp only[A,B, ↓reduceIte]
 suffices w:((u3n b m dg p 2).take (b*dg)).sum=2*b*dg by
  rw[w]
 set L:=u3n b m dg p 2
 have h:L.Perm ((List.range b).flatMap (fun i=>List.replicate dg (ayi m 2 i)) ++
   (List.range dg).flatMap (fun j=>List.replicate b (ayi p 2 j))):=
  List.mergeSort_perm _ _
 have e: ∀ x∈L,x<=2:=by
  intro x y
  have z:=h.subset y
  simp only[List.mem_append,List.mem_flatMap,List.mem_range,List.mem_replicate] at z
  rcases z with ⟨i,_,_,rfl⟩ | ⟨j,_,_,rfl⟩<;>(unfold ayi;omega)
 have d:(List.range b).flatMap (fun i=>List.replicate dg (ayi m 2 i)) =
   List.replicate (b*dg) 2:=by
  have o: ∀ i∈List.range b,List.replicate dg (ayi m 2 i)=List.replicate dg 2:=by
   intro i D
   have E:i<b:=List.mem_range.mp D
   congr 1;unfold ayi;omega
  rw[List.flatMap_congr o]
  have u: ∀ n:ℕ,(List.range n).flatMap (fun _=>List.replicate dg 2)=List.replicate (n*dg) 2:=by
   intro n
   induction n with
   | zero=>simp
   | succ n ih=>
    rw[List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
     List.append_nil,ih,<- List.replicate_add]
    congr 1;ring
  exact u b
 have r:b*dg<=L.length:=by
  rw[h.length_eq,List.length_append,d,List.length_replicate]
  omega
 have c:(L.take (b*dg)).length=b*dg:=by
  rw[List.length_take];omega
 have H:(L.take (b*dg)).sum<=2*b*dg:=by
  have q: ∀ x∈L.take (b*dg),x<=2:=fun x y=>e x (List.mem_of_mem_take y)
  have k: ∀ (l:List ℕ),(∀ x∈l,x<=2)->l.sum<=2*l.length:=by
   intro l C
   induction l with
   | nil=>simp
   | cons a t ih=>
    simp only[List.sum_cons,List.length_cons]
    have I:a<=2:=C a (by simp)
    have J:t.sum<=2*t.length:=ih (fun x y=>C x (by simp[y]))
    omega
  have:=k (L.take (b*dg)) q
  rw[c] at this;linarith
 have v:(List.replicate (b*dg) 2).Sublist
   ((List.range b).flatMap (fun i=>List.replicate dg (ayi m 2 i)) ++
    (List.range dg).flatMap (fun j=>List.replicate b (ayi p 2 j))):=by
  rw[d]
  exact List.sublist_append_left _ _
 have s:=hTm v
 rw[List.length_replicate,List.sum_replicate,smul_eq_mul] at s
 change b*dg*2<=(L.take (b*dg)).sum at s
 linarith
def aRm(n:ℕ):ℕ:=n*(n+1)*(n+2)/6
def cTW(a b n:ℕ):ℕ:=
 a*b*n+n*(n-1)*(2*n-1)/6-(a+b)*(n*(n-1)/2)
def uun(m s:ℕ):ℕ:=
 let a:=min (s+1) m
 let b:=min s m
 let c:=min (s-1) m
 (aRm m-aRm (m-a))+(aRm m-aRm (m-b))+cTW (s-1) m c
lemma fvY(n:ℕ):2∣n*(n+1):=by
 obtain⟨k,hk⟩:=Nat.even_mul_succ_self n
 exact⟨k,by omega⟩
lemma mqT(n:ℕ):6∣n*(n+1)*(n+2):=by
 induction n with
 | zero=>exact⟨0,rfl⟩
 | succ n ih=>
  obtain⟨a,ha⟩:=ih
  obtain⟨b,hb⟩:=fvY (n+1)
  refine⟨a+b, ?_⟩
  have c:(n+1)*(n+2)*(n+3)=n*(n+1)*(n+2)+3*((n+1)*(n+2)):=by ring
  linarith
lemma ehW(n:ℕ):6*aRm n=n*(n+1)*(n+2):=
 Nat.mul_div_cancel' (mqT n)
lemma hTi{a b:ℕ}(h:a<=b):aRm a<=aRm b:=by
 have d:=ehW a
 have e:=ehW b
 have c:a*(a+1)*(a+2)<=b*(b+1)*(b+2):=
  Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)
 omega
lemma mKj(n:ℕ):aRm (n+1)=aRm n+(n+1)*(n+2)/2:=by
 have b:=ehW n
 have c:6*aRm (n+1)=(n+1)*(n+2)*(n+3):=by
  simpa [add_assoc] using ehW (n+1)
 have d:2*((n+1)*(n+2)/2)=(n+1)*(n+2):=by
  simpa [add_assoc] using Nat.mul_div_cancel' (fvY (n+1))
 have a:(n+1)*(n+2)*(n+3)=n*(n+1)*(n+2)+3*((n+1)*(n+2)):=by ring
 linarith
lemma hTp(m n:ℕ)(g:n<=m):
  (∑ q∈Finset.range n,(m-q)*(m-q+1)/2)=aRm m-aRm (m-n):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,ih (by omega)]
  have b:m-n=(m-(n+1))+1:=by omega
  have a:m-(n+1)+2=m-n+1:=by omega
  have f:aRm (m-n)=aRm (m-(n+1))+(m-n)*(m-n+1)/2:=by
   have e:=mKj (m-(n+1))
   rwa [<- b,a] at e
  have c:aRm (m-n)<=aRm m:=hTi (by omega)
  have d:aRm (m-(n+1))<=aRm m:=hTi (by omega)
  omega
lemma hSv(n:ℕ):6∣n*(n-1)*(2*n-1):=by
 induction n with
 | zero=>exact⟨0,rfl⟩
 | succ n ih=>
  cases n with
  | zero=>exact⟨0,rfl⟩
  | succ k=>
   obtain⟨a,ha⟩:=ih
   refine⟨a+(k+1)*(k+1), ?_⟩
   have b:2*(k+2)-1=2*k+3:=by omega
   have c:2*(k+1)-1=2*k+1:=by omega
   simp only[Nat.add_sub_cancel] at ha ⊢
   rw[b]
   rw[c] at ha
   have d:(k+2)*(k+1)*(2*k+3)=(k+1)*k*(2*k+1)+6*((k+1)*(k+1)):=by ring
   linarith
lemma hUb(n:ℕ):2∣n*(n-1):=by
 cases n with
 | zero=>exact⟨0,rfl⟩
 | succ k=>
  simp only[Nat.add_sub_cancel]
  rw[mul_comm]
  exact fvY k
lemma mJs(a b n:ℕ)(t:n<=a)(u:n<=b):
  (∑ q∈Finset.range n,(a-q)*(b-q))=cTW a b n:=by
 have s:((∑ q∈Finset.range n,(a-q)*(b-q):ℕ):ℤ) =
   ((a*b*n+n*(n-1)*(2*n-1)/6:ℕ):ℤ) -
   (((a+b)*(n*(n-1)/2):ℕ):ℤ):=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[Finset.sum_range_succ,Nat.cast_add,ih (by omega) (by omega)]
   have g:6*(n*(n-1)*(2*n-1)/6)=n*(n-1)*(2*n-1):=
    Nat.mul_div_cancel' (hSv n)
   have h:6*((n+1)*n*(2*(n+1)-1)/6)=(n+1)*n*(2*(n+1)-1):=by
    simpa only [Nat.add_sub_cancel] using Nat.mul_div_cancel' (hSv (n+1))
   have e:2*(n*(n-1)/2)=n*(n-1):=Nat.mul_div_cancel' (hUb n)
   have f:2*((n+1)*n/2)=(n+1)*n:=by
    simpa only [Nat.add_sub_cancel] using Nat.mul_div_cancel' (hUb (n+1))
   have d:(n+1)*n*(2*(n+1)-1)/6=n*(n-1)*(2*n-1)/6+n*n:=by
    cases n with
    | zero=>simp
    | succ k=>
     have m:2*(k+2)-1=2*k+3:=by omega
     have o:2*(k+1)-1=2*k+1:=by omega
     simp only[Nat.add_sub_cancel] at g h ⊢
     rw[m] at h ⊢
     rw[o] at g ⊢
     have j:(k+2)*(k+1)*(2*k+3)=(k+1)*k*(2*k+1)+6*((k+1)*(k+1)):=by ring
     linarith only[g,h,j]
   have c:(n+1)*n/2=n*(n-1)/2+n:=by
    cases n with
    | zero=>simp
    | succ k=>
     have j:(k+2)*(k+1)=(k+1)*k+2*(k+1):=by ring
     simp only[Nat.add_sub_cancel] at e f ⊢
     linarith only[e,f,j]
   simp only[Nat.add_sub_cancel]
   rw[d,c,
    show (((a-n)*(b-n):ℕ):ℤ)=((a:ℤ)-(n:ℤ))*((b:ℤ)-(n:ℤ)) by
     rw[Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]]
   push_cast;ring
 have r:(a+b)*(n*(n-1)/2)<=a*b*n+n*(n-1)*(2*n-1)/6:=by
  have l:(0:ℤ)<=((∑ q∈Finset.range n,(a-q)*(b-q):ℕ):ℤ):=Nat.cast_nonneg _
  rw[s] at l
  exact_mod_cast sub_nonneg.mp l
 unfold cTW
 have p:((∑ q∈Finset.range n,(a-q)*(b-q):ℕ):ℤ) =
   ((a*b*n+n*(n-1)*(2*n-1)/6-(a+b)*(n*(n-1)/2):ℕ):ℤ):=by
  rw[Nat.cast_sub r];exact s
 exact_mod_cast p
theorem u8M(m s:ℕ):uun m s=rankKerD m s:=by
 unfold uun rankKerD
 simp only[Finset.sum_add_distrib]
 have g:(∑ q∈Finset.range (min (s+1) m),(m-q)*(m-q+1)/2) =
   aRm m-aRm (m-min (s+1) m):=hTp m (min (s+1) m) (min_le_right _ _)
 have h:(∑ q∈Finset.range (min (s+1) m),
   if q+1<=s then (m-q)*(m-q+1)/2 else 0) =
   aRm m-aRm (m-min s m):=by
  have b:Finset.range (min s m)⊆Finset.range (min (s+1) m):=
   Finset.range_mono (min_le_min_right m (Nat.le_succ s))
  rw[<- Finset.sum_subset b]
  ·rw[<- hTp m (min s m) (min_le_right _ _)]
   apply Finset.sum_congr rfl;intro q c
   have d:q < min s m:=Finset.mem_range.mp c
   rw[if_pos (by omega)]
  ·intro q c a
   have d:q < min (s+1) m:=Finset.mem_range.mp c
   have e:min s m<=q:=by by_contra f;exact a (Finset.mem_range.mpr (by omega))
   rw[if_neg (by omega)]
 have j:(∑ q∈Finset.range (min (s+1) m),
   if q+2<=s then (s-1-q)*(m-q) else 0) =
   cTW (s-1) m (min (s-1) m):=by
  have b:Finset.range (min (s-1) m)⊆Finset.range (min (s+1) m):=
   Finset.range_mono (min_le_min_right m (by omega))
  rw[<- Finset.sum_subset b]
  ·rw[<- mJs (s-1) m (min (s-1) m) (min_le_left _ _) (min_le_right _ _)]
   apply Finset.sum_congr rfl;intro q c
   have d:q < min (s-1) m:=Finset.mem_range.mp c
   rw[if_pos (by omega)]
  ·intro q c a
   have d:q < min (s+1) m:=Finset.mem_range.mp c
   have e:min (s-1) m<=q:=by by_contra f;exact a (Finset.mem_range.mpr (by omega))
   rw[if_neg (by omega)]
 rw[g,h,j]
end uke
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace uke
open ubl ubi usf umb Og
open scoped BigOperators
def ujd(d m s k:ℕ):ℤ:=
 if m == 0 then 0 else (uun m s:ℤ)-(uun (m-k) (s-d):ℤ)
lemma fvb(d m s k:ℕ)(c:0 < m):
  (ujd d m s k:ℚ)/((m:ℚ)*(m:ℚ))=al3 d m s k:=by
 have a:(m == 0)=false:=by simp[Nat.ne_of_gt c]
 have b:rankKerD (m-k) (s-d)<=rankKerD m s:=
  (cL4 (Nat.sub_le m k)).trans (djB (Nat.sub_le s d))
 unfold ujd al3
 simp only[a,Bool.false_eq_true, ↓reduceIte,u8M,Int.cast_sub,Int.cast_natCast,Nat.cast_sub b]
def utt(a b dg c:ℕ):ℕ:=
 if a == 0 then dg*b
 else if dg == 0 then a*c
 else
  let k:=a*dg
  let f:=dg*min a (b/2)+a*min dg (c/2)
  let e:=(if b % 2 == 1 && b/2<a then dg else 0) +
   (if c % 2 == 1 && c/2<dg then a else 0)
  let d:=min k f
  let g:=min (k-d) e
  dg*b+a*c-(2*d+g)
lemma mHO(m i:ℕ):
  ayi m 2 i=if i < m/2 then 2 else if i=m/2/\m % 2=1 then 1 else 0:=by
 unfold ayi;split_ifs<;>omega
lemma hJo(d m r:ℕ):
  let L:=(List.range d).flatMap fun i=>List.replicate r (ayi m 2 i)
  L.length=d*r /\
  L.count 2=r*min d (m/2) /\
  L.count 1=(if m % 2=1/\m/2<d then r else 0) /\
  (∀ a,a≠0->a≠1->a≠2->L.count a=0):=by
 induction d with
 | zero=>simp
 | succ d ih=>
  rcases ih with ⟨n,q,p,s⟩
  simp only[List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
   List.append_nil,List.length_append,List.length_replicate,List.count_append,
   List.count_replicate]
  rw[n,q,p]
  have e:=mHO m d
  refine⟨by ring, ?_, ?_, ?_⟩
  ·rw[e]
   by_cases b:d < m/2
   ·simp only[b, ↓reduceIte,beq_self_eq_true]
    rw[show min (d+1) (m/2)=min d (m/2)+1 by
     rw[Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]]
    ring
   ·have o:min (d+1) (m/2)=min d (m/2):=by
     rw[Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
    rw[o]
    by_cases c:d=m/2/\m % 2=1
    ·simp[b,c]
    ·simp[b,c]
  ·rw[e]
   by_cases b:d < m/2
   ·have f: ¬ (m % 2=1/\m/2<d):=by omega
    have g: ¬ (m % 2=1/\m/2<=d):=by omega
    simp[b,f,g]
   ·by_cases c:d=m/2/\m % 2=1
    ·have f: ¬ (m % 2=1/\m/2<d):=by omega
     have g:m % 2=1/\m/2<=d:=by omega
     simp[b,c,f,g]
    ·have l:(m % 2=1/\m/2<=d)↔(m % 2=1/\m/2<d):=by omega
     simp[b,c,l]
  ·intro a h j k
   rw[s a h j k,zero_add,e]
   have t:(0 == a)=false:=beq_false_of_ne (Ne.symm h)
   have f:(1 == a)=false:=beq_false_of_ne (Ne.symm j)
   have g:(2 == a)=false:=beq_false_of_ne (Ne.symm k)
   by_cases b:d < m/2
   ·simp[b,g]
   ·by_cases c:d=m/2/\m % 2=1
    ·simp[b,c,f]
    ·simp[b,c,t]
theorem cpc(c f dg g:ℕ):
  utt c f dg g=uk7 c f dg g 2:=by
 unfold utt uk7
 by_cases o:c=0
 ·subst o;simp
 by_cases s:dg=0
 ·subst s;simp[o]
 have v:(c == 0)=false:=beq_false_of_ne o
 have w:(dg == 0)=false:=beq_false_of_ne s
 simp only[v,w,Bool.false_eq_true, ↓reduceIte,o,s]
 congr 1
 unfold u3n
 set p:=(List.range c).flatMap fun i=>List.replicate dg (ayi f 2 i)
 set q:=(List.range dg).flatMap fun j=>List.replicate c (ayi g 2 j)
 set H:=dg*min c (f/2)+c*min dg (g/2)
 set I:=(if f % 2 == 1 && f/2<c then dg else 0) +
    (if g % 2 == 1 && g/2<dg then c else 0)
 set L:=(p ++ q).count 0
 set S:=List.replicate H 2 ++ List.replicate I 1 ++ List.replicate L 0
 have t:=hJo c f dg
 have u:=hJo dg g c
 have A:p.count 2=dg*min c (f/2):=t.2.1
 have z:p.count 1=(if f % 2=1/\f/2<c then dg else 0):=t.2.2.1
 have B: ∀ a,a≠0->a≠1->a≠2->p.count a=0:=t.2.2.2
 have D:q.count 2=c*min dg (g/2):=u.2.1
 have C:q.count 1=(if g % 2=1/\g/2<dg then c else 0):=u.2.2.1
 have E: ∀ a,a≠0->a≠1->a≠2->q.count a=0:=u.2.2.2
 have n:I=(if f % 2=1/\f/2<c then dg else 0) +
   (if g % 2=1/\g/2<dg then c else 0):=by
  dsimp[I];simp only[Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
 have d:(p ++ q).Perm S:=by
  rw[List.perm_iff_count]
  intro a
  simp only[S,List.count_append,List.count_replicate]
  by_cases k:a=0
  ·subst k;simp[L,List.count_append]
  by_cases l:a=1
  ·subst l;simp[z,C,n]
  by_cases m:a=2
  ·subst m;simp[A,D,H]
  ·simp[B a k l m,E a k l m,Ne.symm k,Ne.symm l,Ne.symm m]
 have r:S.Pairwise (· >= ·):=by
  dsimp only[S]
  rw[List.pairwise_append,List.pairwise_append]
  refine⟨⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
     List.pairwise_replicate.mpr (Or.inr le_rfl),
     fun x J y K=>by rw[(List.mem_replicate.mp J).2,(List.mem_replicate.mp K).2];omega⟩,
    List.pairwise_replicate.mpr (Or.inr le_rfl),
    fun x J y K=>by
     rw[(List.mem_replicate.mp K).2]
     rcases List.mem_append.mp J with h | h
     ·rw[(List.mem_replicate.mp h).2];omega
     ·rw[(List.mem_replicate.mp h).2];omega⟩
 have e:(p ++ q).mergeSort (· >= ·)=S:=
  ((List.mergeSort_perm (p ++ q) (· >= ·)).trans d).eq_of_pairwise
   (fun a b _ _ M N=>le_antisymm N M)
   (List.pairwise_mergeSort' (· >= ·) (p ++ q)) r
 rw[e]
 dsimp only[S]
 rw[List.append_assoc,List.take_append,List.take_replicate,List.length_replicate,
   List.take_append,List.take_replicate,List.length_replicate,List.take_replicate,
   List.sum_append,List.sum_append,List.sum_replicate,List.sum_replicate,List.sum_replicate]
 simp only[smul_eq_mul,mul_zero,add_zero,mul_one]
 have G:c*dg-H=c*dg-min (c*dg) H:=by omega
 rw[G];ring
def utu(d0 d1 k:ℕ):ℕ:=
 if k == 0 then 0
 else
  let d:=max d0 (d1+1)
  let c:=d1/2
  if c == 0 then 0
  else
   let a:=utt d (4*k+2) c (2*k-1)-2*c
   let b:=ug0 d0 (2*k-1) d1 (2*k-1)+(d-d0)*(2*k-1-d1)
   max a b
def fvq(d1 k:ℕ):ℕ:=
 ((List.range (d1+2)).map (fun a=>utu a d1 k)).foldl Nat.min (utu 0 d1 k)
def upu(d1 a k:ℕ):ℕ:=
 if a == d1+1 then fvq d1 k else utu a d1 k
lemma hRb(d0 d1 k:ℕ)(t:2<=d1)(v:max d0 (d1+1)+3<=k):
  utu d0 d1 k =
   max (d1/2*(4*k+2)+max d0 (d1+1)*(2*k-1)-2*max d0 (d1+1)*(d1/2)-2*(d1/2))
    ((d1+max d0 (d1+1))*(2*k-1)-max d0 (d1+1)*d1):=by
 set a:=max d0 (d1+1)
 set e:=d1/2
 have o:d1+1<=a:=le_max_right _ _
 have b:d0<=a:=le_max_left _ _
 have n:2*a+5<=2*k-1:=by omega
 have r:(k == 0)=false:=by simp;omega
 have j:(d1/2 == 0)=false:=by simp;omega
 unfold utu
 simp only[r,Bool.false_eq_true, ↓reduceIte,j,cpc]
 change max (uk7 a (4*k+2) e (2*k-1) 2-2*e)
   (ug0 d0 (2*k-1) d1 (2*k-1)+(a-d0)*(2*k-1-d1)) =
  max (e*(4*k+2)+a*(2*k-1)-2*a*e-2*e)
   ((d1+a)*(2*k-1)-a*d1)
 have l:uk7 a (4*k+2) e (2*k-1) 2 =
   e*(4*k+2)+a*(2*k-1)-2*a*e:=
  ei0 a (4*k+2) e (2*k-1) (by omega) (by dsimp[e];omega) (by omega)
 have m:ug0 d0 (2*k-1) d1 (2*k-1)+(a-d0)*(2*k-1-d1) =
   (d1+a)*(2*k-1)-a*d1:=by
  unfold ug0
  by_cases h:d0=0
  ·subst h
   have u:a=d1+1:=by dsimp[a];omega
   simp only[↓reduceIte,Nat.sub_zero]
   have s:d1<=2*k-1:=by omega
   have d:a*d1<=(d1+a)*(2*k-1):=Nat.mul_le_mul (Nat.le_add_left a d1) s
   zify [s,d]
   ring
  ·have f:d1≠0:=by omega
   simp only[h,f, ↓reduceIte]
   have p:d0-(2*k-1)=0:=by omega
   have q:d1-(2*k-1)=0:=by omega
   rw[p,q,Nat.zero_mul,Nat.add_zero]
   have c:d1<=2*k-1:=by omega
   have g:d0*d1<=d1*(2*k-1)+d0*(2*k-1):=
    (Nat.mul_le_mul_left d0 c).trans (Nat.le_add_left _ _)
   have d:a*d1<=(d1+a)*(2*k-1):=Nat.mul_le_mul (Nat.le_add_left a d1) c
   zify [g,b,c,d]
   ring
 rw[l,m]
lemma fvr(d0 d1 k:ℕ)(p:2<=d1)(z:max d0 (d1+1)+3<=k):
  utu d0 d1 (max d0 (d1+1)+3)+2*(d1+max d0 (d1+1))*(k-(max d0 (d1+1)+3)) <=
   utu d0 d1 k:=by
 set a:=max d0 (d1+1)
 set d:=a+3
 set b:=d1/2
 have w:d1+1<=a:=le_max_right _ _
 have v:d=a+3:=rfl
 change utu d0 d1 d+2*(d1+a)*(k-d)<=utu d0 d1 k
 have e:2*a+5<=2*d-1:=by omega
 have h:2*a+5<=2*k-1:=by omega
 rw[hRb d0 d1 d p le_rfl,hRb d0 d1 k p z]
 have y:2*b<=d1:=Nat.mul_div_le d1 2
 have r:1<=b:=by dsimp[b];omega
 have c : ∀ m,2*a+5<=2*m-1 ->
   2*a*b<=b*(4*m+2)+a*(2*m-1)/\2*b<=b*(4*m+2)+a*(2*m-1)-2*a*b:=by
  intro m A
  have x:2*a+2<=4*m+2:=by omega
  have C:2*a*b+2*b<=b*(4*m+2):=by
   have:=Nat.mul_le_mul_left b x
   linarith only[this]
  exact⟨by omega,by omega⟩
 have n:a*d1<=(d1+a)*(2*d-1):=Nat.mul_le_mul (Nat.le_add_left a d1) (by omega)
 have s:a*d1<=(d1+a)*(2*k-1):=Nat.mul_le_mul (Nat.le_add_left a d1) (by omega)
 have j:d<=k:=z
 have g:((d1+a)*(2*d-1)-a*d1)+2*(d1+a)*(k-d)=(d1+a)*(2*k-1)-a*d1:=by
  zify [n,s,j,show 1<=2*d by omega,show 1<=2*k by omega];ring
 by_cases o:2*b=d1
 ·have f : ∀ m,2*a+5<=2*m-1 ->
    b*(4*m+2)+a*(2*m-1)-2*a*b-2*b=(d1+a)*(2*m-1)-a*d1+d1:=by
   intro m A
   have B:a*d1<=(d1+a)*(2*m-1):=Nat.mul_le_mul (Nat.le_add_left a d1) (by omega)
   obtain⟨h2,h3⟩ := c m A
   zify [B,h2,h3,show 1<=2*m by omega]
   rw [<- o];push_cast;ring
  rw [f d e,f k h,
      Nat.max_eq_left (Nat.le_add_right _ _),Nat.max_eq_left (Nat.le_add_right _ _)]
  omega
 ·have u:d1=2*b+1:=by omega
  have t:b*(4*d+2)+a*(2*d-1)-2*a*b-2*b<=(d1+a)*(2*d-1)-a*d1:=by
   obtain⟨h2,h3⟩ := c d e
   zify [n,h2,h3,show 1<=2*d by omega]
   have q:(d1:ℤ)=2*(b:ℤ)+1:=by exact_mod_cast u
   have l:(2*(b:ℤ)+a+1)<=2*(d:ℤ):=by omega
   rw [q];linarith only[l]
  rw[Nat.max_eq_right t]
  exact le_trans (le_of_eq g) (le_max_right _ _)
lemma mko(d1 d k:ℕ)(j:2<=d1)(w:max d (d1+1)+3<=k):
  upu d1 d (max d (d1+1)+3) +
   2*(d1+max d (d1+1))*(k-(max d (d1+1)+3)) <=
   upu d1 d k:=by
 unfold upu
 by_cases o:d=d1+1
 ·subst o
  simp only[beq_self_eq_true, ↓reduceIte]
  unfold fvq
  have h: ∀ (f g:ℕ→ℕ)(c:ℕ)(l:List ℕ)(a b:ℕ),
    a+c<=b->(∀ x∈l,f x+c<=g x) ->
    (l.map f).foldl Nat.min a+c<=(l.map g).foldl Nat.min b:=by
   intro f g c l
   induction l with
   | nil=>intro a b n _;simpa using n
   | cons x xs ih=>
    intro a b n p
    simp only[List.map_cons,List.foldl_cons]
    apply ih
    ·have A:=p x (by simp)
     change min a (f x)+c<=min b (g x)
     omega
    ·intro y z;exact p y (by simp[z])
  have e:max (d1+1) (d1+1)=d1+1:=max_self _
  apply h
  ·have m:=fvr 0 d1 k j (by omega)
   have t:max 0 (d1+1)=d1+1:=by omega
   rw[t] at m;rw[e];exact m
  ·intro r s
   have q:r<d1+2:=List.mem_range.mp s
   have u:max r (d1+1)=d1+1:=by omega
   have m:=fvr r d1 k j (by omega)
   rw[u] at m;rw[e];exact m
 ·have v:(d == d1+1)=false:=beq_false_of_ne o
  simp only[v,Bool.false_eq_true, ↓reduceIte]
  exact fvr d d1 k j w
structure bnb where
 d1:ℕ
 d0Eff:ℕ
 cLoNum:ℕ
 cLoDen:ℕ
 cHiNum:ℕ
 cHiDen:ℕ
 m:ℕ
 s:ℕ
 ua:ℕ
 vf1:ℕ
 vlc1:ℕ
 vres:ℕ
 vx:ℕ
 unNum:ℤ
 δNum:ℕ
 δDen:ℕ
 eVp:aax
 hasCap2:Bool
 c5T:aax
 deriving Repr
end uke
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace uke
open ubl ubi usf umb Og
open scoped BigOperators
structure avh where
 d1:ℕ
 d2:ℕ
 cLoNum:ℕ
 cLoDen:ℕ
 cHiNum:ℕ
 cHiDen:ℕ
 m:ℕ
 s:ℕ
 ua:ℕ
 vf1:ℕ
 vf2:ℕ
 vlc1:ℕ
 vlc2:ℕ
 vres:ℕ
 vx:ℕ
 unNum:ℤ
 δNum:ℕ
 δDen:ℕ
 cap:aax
 deriving Repr
def uja(mode dg a k d:ℕ):ℕ:=
 if k == 0 then 0
 else if mode == 3 then
  let f:=a/2
  let e:=dg/2
  let b (g:ℕ):ℕ:=
   let c:=d-g
   let m:=(2*utt f (2*k+2) e c-2*dg)+a*g
   let h:=ug0 0 (2*k-2) dg c+a*(c-dg)
   let n:=((List.range (a+1)).map (fun j=>
    ug0 j (2*k-2) dg c+(a-j)*(c-dg))).foldl Nat.min h+a*g
   max m n
  ((List.range (d+1)).filter (fun g=>(d-g) % 2 == 0)).foldl
   (fun l g=>Nat.min l (b g)) (b d)
 else if mode == 1 || mode == 2 then
  let m:=utt a (4*k+4) (dg/2) d-2*dg
  let h:=ug0 0 (2*k-2) dg d+a*(d-dg)
  let n:=((List.range (a+1)).map (fun j=>
   ug0 j (2*k-2) dg d+(a-j)*(d-dg))).foldl Nat.min h
  max m n
 else
  utt a (4*k+4) (dg/2) d-2*dg
end uke
end ProximityPrize.SubmissionBinaryLower
end
end
end UnitGroupOfBinary6407IntSmallCertsPart2
section UnitGroupOfGridRouting6407
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace uke
open ubl ubi usf umb Og
open scoped BigOperators
lemma flJ(mode dg c k d:ℕ)
  (o:0<dg)(p:0<c)
  (e:2*(dg/2)=dg)(m:mode=3->2*(c/2)=c)
  (q:c+3<=k):
  uja mode dg c k d=2*dg*k+c*d-c*dg:=by
 have I:(k == 0)=false:=by simp;omega
 have G:0<dg/2:=by omega
 have W:c+4<=2*k-2:=by omega
 have N: ∀ (h:ℕ),
   ((List.range (c+1)).map (fun j=>
    ug0 j (2*k-2) dg h+(c-j)*(h-dg))).foldl Nat.min
     (ug0 0 (2*k-2) dg h+c*(h-dg)) <=
   2*dg*k+c*h-c*dg:=by
  intro h
  have T: ∀ (l:List ℕ)(r x:ℕ),x∈l->l.foldl Nat.min r<=x:=by
   intro l
   induction l with
   | nil=>intro _ _ v;cases v
   | cons a t ih=>
    intro r x v
    simp only[List.foldl_cons,List.mem_cons] at v ⊢
    rcases v with rfl | i
    ·have J: ∀ (K:List ℕ)(z:ℕ),K.foldl Nat.min z<=z:=by
      intro K;induction K with
      | nil=>intro _;exact le_rfl
      | cons b bs ih'=>intro z;simp only[List.foldl_cons];exact(ih' _).trans (Nat.min_le_left _ _)
     exact(J t _).trans (Nat.min_le_right _ _)
    ·exact ih _ x i
  have V:ug0 c (2*k-2) dg h+(c-c)*(h-dg) ∈
    (List.range (c+1)).map (fun j=>
     ug0 j (2*k-2) dg h+(c-j)*(h-dg)):=
   List.mem_map.mpr ⟨c,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩
  refine(T _ _ _ V).trans ?_
  simp only[Nat.sub_self,Nat.zero_mul,Nat.add_zero]
  unfold ug0
  have B:c≠0:=by omega
  have A:dg≠0:=by omega
  simp only[B,A, ↓reduceIte]
  have P:c-(2*k-2)=0:=by omega
  rw[P,Nat.zero_mul,Nat.add_zero]
  have u:c*dg<=dg*(2*k-2)+c*h:=by nlinarith only[W]
  have w:c*dg<=2*dg*k+c*h:=by nlinarith only[q]
  zify [u,w,show 2<=2*k by omega];linarith only[o]
 have O:uk7 c (4*k+4) (dg/2) d 2-2*dg =
   2*dg*k+c*d-c*dg:=by
  rw[ei0 c (4*k+4) (dg/2) d p G (by omega)]
  have u:2*c*(dg/2)<=(dg/2)*(4*k+4)+c*d:=by nlinarith only[q,G]
  have w:2*dg<=(dg/2)*(4*k+4)+c*d-2*c*(dg/2):=by
   zify [u];nlinarith only[q,e]
  have y:c*dg<=2*dg*k+c*d:=by nlinarith only[q]
  zify [u,w,y];nlinarith only[e]
 unfold uja
 simp only[I,Bool.false_eq_true, ↓reduceIte,cpc]
 by_cases D:mode=3
 ·subst D
  simp only[beq_self_eq_true, ↓reduceIte]
  have H:2*(c/2)=c:=m rfl
  have U:0<c/2:=by omega
  have F: ∀ g ≤d,
    (2*uk7 (c/2) (2*k+2) (dg/2) (d-g) 2-2*dg)+c*g =
    2*dg*k+c*d-c*dg:=by
   intro g n
   rw[ei0 (c/2) (2*k+2) (dg/2) (d-g)
    U G (by omega)]
   have u:2*(c/2)*(dg/2)<=(dg/2)*(2*k+2)+(c/2)*(d-g):=by nlinarith only[q,H,G]
   have w:2*dg<=2*((dg/2)*(2*k+2)+(c/2)*(d-g)-2*(c/2)*(dg/2)):=by
    zify [u];nlinarith only[q,H,e]
   have y:c*dg<=2*dg*k+c*d:=by nlinarith only[q]
   zify [u,w,y,n];nlinarith only[H,e]
  have M: ∀ g ≤d,
    max ((2*uk7 (c/2) (2*k+2) (dg/2) (d-g) 2-2*dg)+c*g)
     (((List.range (c+1)).map (fun j=>
      ug0 j (2*k-2) dg (d-g)+(c-j)*(d-g-dg))).foldl Nat.min
       (ug0 0 (2*k-2) dg (d-g)+c*(d-g-dg))+c*g) =
    2*dg*k+c*d-c*dg:=by
   intro g n
   rw[F g n]
   apply Nat.max_eq_left
   have E:=N (d-g)
   have y:c*dg<=2*dg*k+c*(d-g):=by nlinarith only[q]
   have Q:c*dg<=2*dg*k+c*d:=by nlinarith only[q]
   zify [y,Q,n] at E ⊢;linarith only[E]
  have S: ∀ (l:List ℕ)(f:ℕ→ℕ)(C:ℕ),
    (∀ x∈l,f x=C)->l.foldl (fun s x=>Nat.min s (f x)) C=C:=by
   intro l f C L
   induction l with
   | nil=>rfl
   | cons a t ih=>
    simp only[List.foldl_cons,L a (by simp),Nat.min_self]
    exact ih (fun x v=>L x (by simp[v]))
  show ((List.range (d+1)).filter (fun g=>(d-g) % 2 == 0)).foldl
   (fun s g=>Nat.min s (max ((2*uk7 (c/2) (2*k+2) (dg/2) (d-g) 2-2*dg)+c*g)
     (((List.range (c+1)).map (fun j=>
      ug0 j (2*k-2) dg (d-g)+(c-j)*(d-g-dg))).foldl Nat.min
       (ug0 0 (2*k-2) dg (d-g)+c*(d-g-dg))+c*g)))
   (max ((2*uk7 (c/2) (2*k+2) (dg/2) (d-d) 2-2*dg)+c*d)
     (((List.range (c+1)).map (fun j=>
      ug0 j (2*k-2) dg (d-d)+(c-j)*(d-d-dg))).foldl Nat.min
       (ug0 0 (2*k-2) dg (d-d)+c*(d-d-dg))+c*d))=_
  rw[M d le_rfl]
  apply S
  intro g n
  exact M g (Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp n).1))
 ·have R:(mode == 3)=false:=beq_false_of_ne D
  simp only[R,Bool.false_eq_true, ↓reduceIte]
  split_ifs
  ·rw[O];exact Nat.max_eq_left (N d)
  ·exact O
structure aej where
 d2:ℕ
 dg:ℕ
 d1:ℕ
 hasDStar:Bool
 dStar:ℕ
 mode:ℕ
 cLoNum:ℕ
 cLoDen:ℕ
 cHiNum:ℕ
 cHiDen:ℕ
 m:ℕ
 s:ℕ
 ua:ℕ
 vg:ℕ
 vh1:ℕ
 vh2:ℕ
 vlcg:ℕ
 vlch1:ℕ
 vlch2:ℕ
 vrh:ℕ
 vrf0:ℕ
 vx:ℕ
 vh11:ℕ
 unNum:ℤ
 δNum:ℕ
 δDen:ℕ
 cap:aax
 deriving Repr
noncomputable def cU4 (n:ℕ)(p:ℕ->Bool):Bool:=
 Nat.rec true (fun k a=>p k && a) n
lemma hCy(n:ℕ)(p:ℕ->Bool):
  cU4 n p=true↔∀ i<n,p i=true:=by
 induction n with
 | zero=>simp[cU4]
 | succ n ih=>
  change (p n && cU4 n p)=true↔∀ i<n+1,p i=true
  simp only[Bool.and_eq_true,ih]
  constructor
  ·rintro⟨hn,hlt⟩ i a
   rcases Nat.lt_succ_iff_lt_or_eq.mp a with h | rfl
   ·exact hlt i h
   ·exact hn
  ·intro h
   exact⟨h n (Nat.lt_succ_self n),fun i a=>h i (Nat.lt_succ_of_lt a)⟩
def ccf(d m s k:ℕ):ℕ:=
 if m == 0 then 0 else uun m s-uun (m-k) (s-d)
lemma mkW(d m s k:ℕ):
  (ccf d m s k:ℤ)=ujd d m s k:=by
 unfold ccf ujd
 by_cases c:m=0
 ·simp[c]
 ·have b:(m == 0)=false:=beq_false_of_ne c
  simp only[b,Bool.false_eq_true, ↓reduceIte]
  have a:uun (m-k) (s-d)<=uun m s:=by
   rw[u8M,u8M]
   exact(cL4 (Nat.sub_le m k)).trans (djB (Nat.sub_le s d))
  exact Nat.cast_sub a
lemma l4W(a b:ℕ):
  ((a-b:ℕ):ℤ)=max (0:ℤ) ((a:ℤ)-(b:ℤ)):=by
 by_cases h:b<=a
 ·rw[Nat.cast_sub h,max_eq_right (by omega)]
 ·rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left (by omega)]
lemma lWV(n c a d k b:ℕ)(r:b<=2*k):
  n-(c*b+a*(2*k-1-b)+d*(2*k-2-b)) <=
   n-max (min c a*(2*k-1)) (min c (a+d)*(2*k-2)):=by
 have o:min c a*(2*k-1)<=c*b+a*(2*k-1-b):=by
  by_cases q:b<=2*k-1
  ·have e:b+(2*k-1-b)=2*k-1:=by omega
   have l:min c a*b<=c*b:=Nat.mul_le_mul_right b (Nat.min_le_left _ _)
   have m:min c a*(2*k-1-b)<=a*(2*k-1-b):=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
   conv_lhs=>rw[<- e,mul_add]
   exact Nat.add_le_add l m
  ·have f:2*k-1<=b:=by omega
   calc
    min c a*(2*k-1)<=c*(2*k-1):=Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    _<=c*b:=Nat.mul_le_mul_left c f
    _<=c*b+a*(2*k-1-b):=Nat.le_add_right _ _
 have p:min c (a+d)*(2*k-2)<=c*b+a*(2*k-1-b)+d*(2*k-2-b):=by
  have h:c*b+(a+d)*(2*k-2-b) <=
    c*b+a*(2*k-1-b)+d*(2*k-2-b):=by
   have j:2*k-2-b<=2*k-1-b:=by omega
   have s:=Nat.mul_le_mul_left a j
   rw[add_mul];omega
  refine le_trans ?_ h
  by_cases q:b<=2*k-2
  ·have e:b+(2*k-2-b)=2*k-2:=by omega
   have l:min c (a+d)*b<=c*b:=Nat.mul_le_mul_right b (Nat.min_le_left _ _)
   have m:min c (a+d)*(2*k-2-b)<=(a+d)*(2*k-2-b):=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
   conv_lhs=>rw[<- e,mul_add]
   exact Nat.add_le_add l m
  ·have f:2*k-2<=b:=by omega
   calc
    min c (a+d)*(2*k-2)<=c*(2*k-2):=Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    _<=c*b:=Nat.mul_le_mul_left c f
    _<=c*b+(a+d)*(2*k-2-b):=Nat.le_add_right _ _
 have g:max (min c a*(2*k-1)) (min c (a+d)*(2*k-2)) <=
   c*b+a*(2*k-1-b)+d*(2*k-2-b):=
  max_le (o.trans (Nat.le_add_right _ _)) p
 exact Nat.sub_le_sub_left g n
end uke
end ProximityPrize.SubmissionBinaryLower
end
section
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace uke
open ubl ubi usf umb Og
open scoped BigOperators
structure nuH where
 cLoNum:ℕ
 cLoDen:ℕ
 cHiNum:ℕ
 cHiDen:ℕ
 m:ℕ
 s:ℕ
 ua:ℕ
 vq:ℕ
 vg1:ℕ
 vh1:ℕ
 vu:ℕ
 vlcq:ℕ
 vlcg1:ℕ
 vlch1:ℕ
 vrq:ℕ
 vx:ℕ
 vrf0q:ℕ
 vrf0g1:ℕ
 unNum:ℤ
 δNum:ℕ
 δDen:ℕ
 cap:aax
 deriving Repr
end uke
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.lfb
open ubl
open u3W Og fl3 lY u1R
open hD4
set_option maxHeartbeats 2400000
end ProximityPrize.SubmissionBinaryLower.lfb
end
end UnitGroupOfGridRouting6407
section UnitQuotRows67
namespace ProximityPrize.SubmissionBinaryLower.uz0
open ubi u1Q
def row(n a d:ℕ):ℕ :=
 let t:=min n (a/d+1)
 t*a-(t*(t-1)/2)*d
theorem jb5(n a d:ℕ)(j:0 < d) :
    (row n a d:ℤ) = ∑ i∈Finset.range n,max 0 ((a:ℤ) - ↑(i*d)):=by
  let t:=min n (a/d+1)
  have b (i:ℕ)(e:i∈Finset.range t):i*d<=a:=by
    apply(Nat.le_div_iff_mul_le j).mp
    exact Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.mem_range.mp e) (min_le_right _ _))
  have c:t*(t-1)/2*d<=t*a:=by
    rw [<- Finset.sum_range_id,Finset.sum_mul]
    simpa using Finset.sum_le_sum (s:=Finset.range t) (g:=fun _=>a) b
  change ((t*a-t*(t-1)/2*d:ℕ):ℤ)=_
  rw [Int.natCast_sub c, <- Finset.sum_range_id,Finset.sum_mul]
  calc
    _ = ∑ i∈Finset.range t,((a:ℤ) - ↑(i*d)):=by
        rw [Finset.sum_sub_distrib]
        simp
    _ = ∑ i∈Finset.range t,max 0 ((a:ℤ) - ↑(i*d)):=by
        apply Finset.sum_congr rfl
        intro i e
        rw [max_eq_right (sub_nonneg.mpr (Int.ofNat_le.mpr (b i e)))]
    _=_:=by
        apply Finset.sum_subset (Finset.range_mono (min_le_left _ _))
        intro i e k
        have f:a < i*d:=by
          by_contra! h
          exact k (Finset.mem_range.mpr (lt_min (Finset.mem_range.mp e)
            (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le j).mpr h))))
        exact max_eq_left (sub_nonpos.mpr (Int.ofNat_le.mpr f.le))
def fold(f:ℕ->ℕ):ℕ->ℕ
 | 0=>0
 | n+1=>fold f n+f n
theorem fold_eq(f:ℕ->ℕ)(n:ℕ):fold f n = ∑ i∈Finset.range n,f i:=by
 induction n with
 | zero=>simp [fold]
 | succ n ih=>rw [fold,ih,Finset.sum_range_succ]
def sharp(w cap s:ℕ)(z b:ℤ):ℤ :=
 let D:=b.toNat
 let d:=(z+2*b).toNat
 let c (k r:ℕ):=(k*(w-1)+r*w)*D
 let a (k r:ℕ):=row (cap/(2*w)+1) (d-c k r) (2*w*D)
 4*w*b*(fold (fun k=>a k 0+if k < s then a k 1 else 0) (s+1):ℕ)
theorem iOZ(w cap s:ℕ)(z a:ℤ)(j:0 < w)(f:0 < a) :
  sharp w cap s z a=cR2 w cap s z a:=by
 have d:0 < 2*w*a.toNat:=by
  have:0 < a.toNat:=by omega
  positivity
 have c (k r:ℕ) :
   (row (cap/(2*w)+1) ((z+2*a).toNat-(k*(w-1)+r*w)*a.toNat) (2*w*a.toNat):ℤ)
   = ∑ b∈Finset.range (cap/(2*w)+1),max 0 (z-↑(k*(w-1)+r*w+2*b*w)*a+2*a):=by
  rw [jb5 _ _ _ d]
  apply Finset.sum_congr rfl
  intro b _
  have e:z-↑(k*(w-1)+r*w+2*b*w)*a+2*a =
    z+2*a - ↑((k*(w-1)+r*w)*a.toNat) - ↑(b*(2*w*a.toNat)):=by
   rw [Int.natCast_add,Int.natCast_mul (k*(w-1)+r*w),Int.natCast_mul b,
     Int.natCast_mul (2*w),Int.toNat_of_nonneg f.le]
   push_cast
   ring
  rw [e]
  omega
 unfold sharp cR2
 dsimp only
 rw [fold_eq,Nat.cast_sum]
 congr 1
 apply Finset.sum_congr rfl
 intro k g
 have h:k<=s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp g)
 rw [Finset.sum_range_succ,Finset.sum_range_one,Nat.cast_add,Nat.add_zero k,
   if_pos h,c]
 split<;>rename_i q
 ·rw [if_pos (show k+1<=s by omega),c]
 ·rw [if_neg (show ¬ k+1<=s by omega),Nat.cast_zero]
end ProximityPrize.SubmissionBinaryLower.uz0
namespace ProximityPrize.SubmissionBinaryLower.uz0
open ubi
def bm0(w W u:ℕ):ℕ :=
 if u<=W then
  let t:=W-u
  let b:=t/(2*w)
  (b+1)*(t/2+1)-w*b*(b+1)/2
 else 0
def bsi(w W s:ℕ):ℕ :=
  fold (fun k=>bm0 w W (k*(w-1)) +
    if k < s then bm0 w W (k*(w-1)+w) else 0) (s+1)
theorem dh3(w W s:ℕ):bsi w W s=udw w W s:=by
 unfold bsi udw
 rw [fold_eq]
 apply Finset.sum_congr rfl
 intro k a
 have h:k<=s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp a)
 rw [Finset.sum_range_succ,Finset.sum_range_one,Nat.add_zero k,if_pos h,
  zero_mul,add_zero,one_mul]
 rfl
