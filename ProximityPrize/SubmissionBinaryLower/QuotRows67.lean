import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart5
set_option Elab.async false
set_option linter.all false
section UnitGroupOfBinary6407IntSmallCertsPart2
section
section
namespace ProximityPrize.SubmissionBinaryLower.uAYO
open u3W udo
abbrev Branch:=Sum T4ABranch T4BBranch
structure Key where
 branch:Branch
 cLoNum:ℕ
 cLoDen:ℕ
 cHiNum:ℕ
 cHiDen:ℕ
 gap:ℕ×ℕ×ℕ×ℕ
 deriving DecidableEq
end ProximityPrize.SubmissionBinaryLower.uAYO
end
section
open ProximityPrize.SubmissionBinaryLower uAYO u3W
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace uAoF
end uAoF
end
namespace ProximityPrize.SubmissionBinaryLower.ul8
open Polynomial ubi ucn ukp utP
open scoped BigOperators
set_option maxHeartbeats 600000
local notation (priority := high) "X" => Polynomial.X
def charge (d₂ a d₁ r:ℕ):ℕ:=
 if d₂=8∧a=8∧d₁=9 then max (r-a) (r%2) else r-a
lemma uArb (d₂ a d₁ r:ℕ)(h:a≤ r):
  charge d₂ a d₁ r=r-a:=by unfold charge;split_ifs with shape;{rw[max_eq_left];have b:=shape.2.1;rcases eq_or_lt_of_le h with he | hl;{omega};{omega}};{rfl}
lemma uArc (d₂ d d₁ a b c:ℕ)(i:a≤ b)(j:c=b-a)(g:0< c→d≤ a):
  charge d₂ d d₁ a+c≤ charge d₂ d d₁ b:=by
 by_cases e:c=0
 .have h:a=b:=by omega
  rw[e,add_zero,h]
 .have f:=g (Nat.pos_of_ne_zero e)
  rw[uArb _ _ _ _ f,uArb _ _ _ _ (f.trans i)];omega
private lemma uBhn {F:Type*} [Field F](x y:F)(p:F[X])(a:p.eval x≠0):
  biMult x y (C p:BiPoly F)=0:=by
 by_contra! nz
 have b:=um7 x y (C p:BiPoly F);have h:=b 0 0 (by simpa using Nat.pos_of_ne_zero nz)
 have c:((shiftBi x y (C p:BiPoly F)).coeff 0).coeff 0=p.eval x:=by
  unfold shiftBi;rw[Polynomial.map_C,Polynomial.C_comp,Polynomial.coeff_C_zero];change (p.comp (C x+Polynomial.X)).coeff 0=p.eval x;rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp];simp
 exact a (c ▸ h)
lemma uCSG {F J:Type*} [Field F] [CharP F 2] [Fintype J] [DecidableEq J](w:ℕ)(x:J ↪ F)(y:J→F)(k:J→ℕ)(p:F[X])(c:BiPoly F)(l:p≠0)(f:c≠0)(o: ∀ j i,(c.coeff j).coeff i≠0→i%2=0∧j%2=0):
  let g:=C p*c;let r (i:J):=min (2*k i) (biMult (x i) (y i) g)
  (∑ i,max (r i-g.natDegree) (r i%2))≤wdegBi w g-g.natDegree*w:=by
 intro g r;have z:g≠0:=mul_ne_zero (C_ne_zero.mpr l) f;have lc:g.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr z;have m i:=uAZ6 (x i) (y i) c o
 have n i (_:i∈(Finset.univ:Finset J)):
   (X-C (x i))^max (r i-g.natDegree) (r i%2)∣g.leadingCoeff:=by
  rcases le_total (r i-g.natDegree) (r i%2) with h | h
  .rw[max_eq_right h]
   by_cases e:r i%2=0
   .rw[e,pow_zero]
    exact one_dvd _
   .have q:p.eval (x i)=0:=by
     by_contra nonroot
     have t:=uBhn (x i) (y i) p nonroot;have d:=biMult_mul (x i) (y i) (C_ne_zero.mpr l) f;change biMult (x i) (y i) g=_ at d;rw[t,zero_add] at d;unfold r at e;rw[d] at e;have v:=m i;omega
    have one:r i%2=1:=by omega
    rw[one,pow_one];change X-C (x i)∣(C p*c).leadingCoeff;rw[leadingCoeff_mul,leadingCoeff_C];exact dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr q) _
  .rw[max_eq_left h]
   apply u8C (x i) (y i) g _ _ rfl;intro a b hab;exact um7 _ _ _ a b (hab.trans_le (Nat.min_le_right _ _))
 have wd:g.leadingCoeff.natDegree≤ wdegBi w g-g.natDegree*w:=by
  have s:=leadingCoeff_ne_zero.mpr lc;have h:=(uoe w _ g).mp le_rfl g.natDegree _ s;omega
 exact (uxL x Finset.univ g.leadingCoeff lc _ n).trans wd
end ProximityPrize.SubmissionBinaryLower.ul8
namespace ProximityPrize.SubmissionBinaryLower.u1Q
open ubi
open ubl
open ubx (A)
open scoped BigOperators
set_option maxHeartbeats 1000000
def upper (w cap s:ℕ)(z:ℚ):ℚ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,
  if k+r≤ s then ∑ b∈Finset.range (cap/(2*w)+1),
   max 0 ((z-((k*(w-1)+r*w+2*b*w:ℕ):ℚ))/2+1)
  else 0
lemma uACc (w cap W s:ℕ)(z:ℚ)(j:0< w)(g:W≤ cap)(l:(W:ℚ)≤ z):(udw w W s:ℚ)≤ upper w cap s z:=by
 unfold udw upper;rw[Nat.cast_sum];apply Finset.sum_le_sum;intro k _;rw[Nat.cast_sum];apply Finset.sum_le_sum;intro r _;split_ifs with span
 .set c:=k*(w-1)+r*w
  by_cases h:c≤ W
  .simp only[h,↓reduceIte]
   rw[←uAXZ w (W-c) j,Nat.cast_sum]
   have d:Finset.range ((W-c)/(2*w)+1) ⊆ Finset.range (cap/(2*w)+1):=
    Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right ((Nat.sub_le _ _).trans g)))
   refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg d (by
    intro i _ _;exact le_max_left _ _))
   intro b hb;have e:b≤(W-c)/(2*w):=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
   have f:2*b*w≤ W-c:=by
    rw[show 2*b*w=b*(2*w) by ring]
    exact (Nat.mul_le_mul_right _ e).trans (Nat.div_mul_le_self _ _)
   have div:=Nat.div_mul_le_self (W-c-2*b*w) 2;have a:(((W-c-2*b*w)/2:ℕ):ℚ)*2≤((W-c-2*b*w:ℕ):ℚ):=by exact_mod_cast div
   rw[Nat.cast_sub f,Nat.cast_sub h] at a
   push_cast at a
   apply le_max_of_le_right
   push_cast
   linarith only[a,l]
  .simp only[h,↓reduceIte,Nat.cast_zero]
   exact Finset.sum_nonneg (fun _ _=> le_max_left _ _)
 .simp
private lemma uCNx (c x y t:ℚ)(h0:0≤ t)(h1:t≤1):
  max 0 ((((1-t)*x+t*y)-c)/2+1) ≤
   (1-t)*max 0 ((x-c)/2+1)+t*max 0 ((y-c)/2+1):=by
 have d:0≤1-t:=by linarith
 apply max_le
 .positivity
 .have a:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((x-c)/2+1)) d
  have b:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((y-c)/2+1)) h0;nlinarith only[a,b]
lemma uD0Y (w cap s:ℕ)(x y t:ℚ)(h0:0≤ t)(h1:t≤1):
  upper w cap s ((1-t)*x+t*y)≤(1-t)*upper w cap s x+t*upper w cap s y:=by unfold upper;simp only[Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_le_sum;intro k _;apply Finset.sum_le_sum;intro r _;split_ifs;{simp only[Finset.mul_sum,←Finset.sum_add_distrib];exact Finset.sum_le_sum (fun _ _=> uCNx _ x y t h0 h1)};{simp}
def upperNum (w cap s:ℕ)(z a:ℤ):ℤ:=
 4*w*a*(∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,
  if k+r≤ s then ∑ b∈Finset.range (cap/(2*w)+1),
   max 0 (z-((k*(w-1)+r*w+2*b*w:ℕ):ℤ)*a+2*a)
  else 0)
lemma uD0V (w cap s:ℕ)(z c:ℤ)(f:0< w)(e:0< c):
  (upperNum w cap s z c:ℚ)/((8*(w:ℤ)*c*c:ℤ):ℚ)=upper w cap s ((z:ℚ)/c):=by
 have d:(0:ℚ)< c:=by exact_mod_cast e
 have g:(0:ℚ)< w:=by exact_mod_cast f
 unfold upperNum upper
 push_cast
 rw[show ∀ a:ℚ,4*(w:ℚ)*(c:ℚ)*a/(8*w*c*c)=a/(2*(c:ℚ)) from by
  intro a;field_simp[d.ne',g.ne']
  <;> ring]
 simp only[Finset.sum_div];apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro r _;split_ifs
 .rw[Finset.sum_div]
  apply Finset.sum_congr rfl;intro b _;rw[←max_div_div_right (by positivity:(0:ℚ)≤2*(c:ℚ)),zero_div]
  congr 1;field_simp[d.ne']
  <;> ring
 .simp
def upperSafe (w cap s:ℕ)(z:ℚ):=max 1 (upper w cap s z)
def u5v (w cap s:ℕ)(z a:ℤ):=
 max (8*(w:ℤ)*a*a) (upperNum w cap s z a)
lemma uACb (w cap s:ℕ)(x y t:ℚ)(h0:0≤ t)(h1:t≤1):
  upperSafe w cap s ((1-t)*x+t*y)≤(1-t)*upperSafe w cap s x+t*upperSafe w cap s y:=by unfold upperSafe;have c:=sub_nonneg.mpr h1;apply max_le;{have a:=mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s x)) c;have b:=mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s y)) h0;nlinarith only[a,b]};{have a:=mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s x)) c;have b:=mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s y)) h0;linarith only[uD0Y w cap s x y t h0 h1,a,b]}
lemma uACa (w cap s:ℕ)(z a:ℤ)(d:0< w)(c:0< a):
  (u5v w cap s z a:ℚ)/((8*(w:ℤ)*a*a:ℤ):ℚ)=upperSafe w cap s ((z:ℚ)/a):=by
 have b:0<((8*(w:ℤ)*a*a:ℤ):ℚ):=by positivity
 unfold u5v upperSafe;rw[Int.cast_max,←max_div_div_right b.le,div_self b.ne',uD0V w cap s z a d c]
def enabled (d m s:ℕ):Bool:=decide (d=2∧m=8∧s=6)
end ProximityPrize.SubmissionBinaryLower.u1Q
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace uke
open ubl ubi usf umb udo
open scoped BigOperators
lemma uA3J {a b x:ℚ}(h:a<b):
  x=(1-(x-a)/(b-a))*a+((x-a)/(b-a))*b:=by
 have c:b-a≠0:=(sub_pos.mpr h).ne';field_simp[c];ring
lemma u0C {t a b B:ℚ}(d:0≤t)(g:t≤1)(e:a<B)(f:b<B):
  (1-t)*a+t*b<B:=by by_cases h:t=0;{subst h;linarith};{have c:0<t:=lt_of_le_of_ne d (Ne.symm h);have h1:(1-t)*a≤(1-t)*B:=mul_le_mul_of_nonneg_left e.le (by linarith);have h2:t*b<t*B:=mul_lt_mul_of_pos_left f c;linarith}
lemma uAHa {m s₁ s₂:ℕ}(h:s₁≤s₂):rankKerD m s₁≤rankKerD m s₂:=by
 unfold rankKerD
 have b:Finset.range (min (s₁+1) m) ⊆ Finset.range (min (s₂+1) m):=
  Finset.range_mono (by omega)
 calc
  ∑ q∈Finset.range (min (s₁+1) m),_
   ≤ ∑ q∈Finset.range (min (s₁+1) m),
     ((m-q)*(m-q+1)/2 +
      (if q+1≤s₂ then (m-q)*(m-q+1)/2 else 0) +
      if q+2≤s₂ then (s₂-1-q)*(m-q) else 0):=by
    apply Finset.sum_le_sum;intro q _
    have a:(s₁-1-q)*(m-q)≤(s₂-1-q)*(m-q):=
     Nat.mul_le_mul_right _ (by omega)
    apply Nat.add_le_add
    .apply Nat.add_le_add le_rfl
     by_cases h1:q+1≤s₁
     .rw[if_pos h1,if_pos (by omega)]
     .rw[if_neg h1];exact Nat.zero_le _
    .by_cases h2:q+2≤s₁
     .rw[if_pos h2,if_pos (by omega)];exact a
     .rw[if_neg h2];exact Nat.zero_le _
  _ ≤ ∑ q∈Finset.range (min (s₂+1) m),_:=
    Finset.sum_le_sum_of_subset_of_nonneg b (fun _ _ _=> Nat.zero_le _)
def uAHY (m s:ℕ):ℕ:=
 ∑ q∈Finset.range (min (s+1) (m+1)),
  ((m+1-q)+(if q+1≤s then (m+1-q) else 0) +
   (if q+2≤s then (s-1-q) else 0))
lemma uAkx (m s:ℕ):
  rankKerD (m+1) s=rankKerD m s+uAHY m s:=by
 unfold rankKerD uAHY
 by_cases h:s+1≤m
 .have h1:min (s+1) (m+1)=s+1:=min_eq_left (by omega)
  have h2:min (s+1) m=s+1:=min_eq_left h;rw[h1,h2,← Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro q hq
  have g:q < m:=by simp only[Finset.mem_range] at hq;omega
  have d:(m+1-q)*(m+1-q+1)/2=(m-q)*(m-q+1)/2+(m+1-q):=by
   have a:m+1-q=(m-q)+1:=by omega
   rw[a];have c:((m-q)+1)*((m-q)+1+1)=(m-q)*((m-q)+1)+2*((m-q)+1):=by ring
   rw[c,Nat.add_mul_div_left _ _ (by norm_num)]
  have b:(s-1-q)*(m+1-q)=(s-1-q)*(m-q)+(s-1-q):=by
   have a:m+1-q=(m-q)+1:=by omega
   rw[a,Nat.mul_succ]
  simp only[d,b];split_ifs<;>omega
 .have h1:min (s+1) (m+1)=m+1:=min_eq_right (by omega)
  have h2:min (s+1) m=m:=min_eq_right (by omega)
  rw[h1,h2,Finset.sum_range_succ,Finset.sum_range_succ]
  have e:
    (∑ q∈Finset.range m,
     ((m+1-q)*(m+1-q+1)/2 +
      (if q+1≤s then (m+1-q)*(m+1-q+1)/2 else 0) +
      if q+2≤s then (s-1-q)*(m+1-q) else 0)) =
    (∑ q∈Finset.range m,
     ((m-q)*(m-q+1)/2 +
      (if q+1≤s then (m-q)*(m-q+1)/2 else 0) +
      if q+2≤s then (s-1-q)*(m-q) else 0)) +
    (∑ q∈Finset.range m,
     ((m+1-q)+(if q+1≤s then (m+1-q) else 0) +
      if q+2≤s then (s-1-q) else 0)):=by
   rw[← Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro q hq
   have g:q < m:=Finset.mem_range.mp hq
   have d:(m+1-q)*(m+1-q+1)/2=(m-q)*(m-q+1)/2+(m+1-q):=by
    have a:m+1-q=(m-q)+1:=by omega
    rw[a];have c:((m-q)+1)*((m-q)+1+1)=(m-q)*((m-q)+1)+2*((m-q)+1):=by ring
    rw[c,Nat.add_mul_div_left _ _ (by norm_num)]
   have b:(s-1-q)*(m+1-q)=(s-1-q)*(m-q)+(s-1-q):=by
    have a:m+1-q=(m-q)+1:=by omega
    rw[a,Nat.mul_succ]
   simp only[d,b];split_ifs<;>omega
  rw[e];have f:m+1-m=1:=by omega
  simp only[f,Nat.mul_one,show 1*(1+1)/2=1 by rfl]
  split_ifs<;>omega
lemma uDCX (m s:ℕ):uAHY m s≤uAHY (m+1) s:=by
 unfold uAHY
 have a:Finset.range (min (s+1) (m+1)) ⊆ Finset.range (min (s+1) (m+2)):=
  Finset.range_mono (by omega)
 calc
  ∑ q∈Finset.range (min (s+1) (m+1)),_
   ≤ ∑ q∈Finset.range (min (s+1) (m+1)),
     ((m+2-q)+(if q+1≤s then (m+2-q) else 0) +
      if q+2≤s then (s-1-q) else 0):=by
    apply Finset.sum_le_sum;intro q _
    split_ifs<;>omega
  _ ≤ ∑ q∈Finset.range (min (s+1) (m+2)),_:=
    Finset.sum_le_sum_of_subset_of_nonneg a (fun _ _ _=> Nat.zero_le _)
lemma uABm {a b s:ℕ}(h:a≤b):rankKerD a s≤rankKerD b s:=by
 induction h with
 | refl=> exact le_rfl
 | @step n _ ih=>
  rw[uAkx];omega
lemma uDCZ (m s:ℕ):
  2*rankKerD (m+1) s≤rankKerD m s+rankKerD (m+2) s:=by
 have h1:=uAkx m s;have h2:=uAkx (m+1) s;have h3:=uDCX m s;rw[show m+2=(m+1)+1 from rfl,h2,h1];omega
lemma uAkw (d m s a k:ℕ)(v:1≤a)(z:a≤k):
  rankDiffQ d m s k ≤
   rankDiffQ d m s a+(rankDiffQ d m s a-rankDiffQ d m s (a-1))*((k-a:ℕ):ℚ):=by
 have b: ∀ j:ℕ,
   (rankKerD (m-j) (s-d):ℤ)-(rankKerD (m-(j+1)) (s-d):ℤ) ≥
   (rankKerD (m-(j+1)) (s-d):ℤ)-(rankKerD (m-(j+2)) (s-d):ℤ):=by
  intro j
  by_cases y:j+2≤m
  .have h1:m-(j+1)=(m-(j+2))+1:=by omega
   have h2:m-j=(m-(j+2))+2:=by omega
   rw[h1,h2];have r:=uDCZ (m-(j+2)) (s-d);omega
  .by_cases w:j+1≤m
   .have h0:m-(j+2)=0:=by omega
    have h1:m-(j+1)=0:=by omega
    have h2:m-j=1:=by omega
    rw[h0,h1,h2];have q:rankKerD 0 (s-d)≤rankKerD 1 (s-d):=uABm (by omega)
    omega
   .have h0:m-(j+2)=0:=by omega
    have h1:m-(j+1)=0:=by omega
    have h2:m-j=0:=by omega
    rw[h0,h1,h2]
 have f: ∀ t:ℕ,
   (rankKerD (m-(a+t)) (s-d):ℤ)-(rankKerD (m-(a+t+1)) (s-d):ℤ) ≤
   (rankKerD (m-(a-1)) (s-d):ℤ)-(rankKerD (m-a) (s-d):ℤ):=by
  intro t
  induction t with
  | zero=>
   have hK:a=(a-1)+1:=by omega
   have o:a+1=(a-1)+2:=by omega
   simpa only[Nat.add_zero,← hK,← o] using b (a-1)
  | succ t ih=>
   have h1:=b (a+t);have h2:a+(t+1)=a+t+1:=by omega
   have h3:a+t+1+1=a+t+2:=by omega
   rw[h2,h3];omega
 have n: ∀ t:ℕ,
   (rankKerD (m-a) (s-d):ℤ)-(rankKerD (m-(a+t)) (s-d):ℤ) ≤
   (t:ℤ)*((rankKerD (m-(a-1)) (s-d):ℤ)-(rankKerD (m-a) (s-d):ℤ)):=by
  intro t
  induction t with
  | zero=> simp
  | succ t ih=>
   have hs:=f t;have h1:a+(t+1)=a+t+1:=by omega
   rw[h1];push_cast;linarith
 have i:a+(k-a)=k:=by omega
 have e:=n (k-a);rw[i] at e
 have x:((rankKerD (m-a) (s-d):ℚ)-(rankKerD (m-k) (s-d):ℚ)) ≤
   ((k-a:ℕ):ℚ)*((rankKerD (m-(a-1)) (s-d):ℚ)-(rankKerD (m-a) (s-d):ℚ)):=by
  exact_mod_cast e
 unfold rankDiffQ
 by_cases c:m=0
 .subst c;simp
 .have l:rankKerD (m-k) (s-d)≤rankKerD m s:=
   (uABm (Nat.sub_le m k)).trans (uAHa (Nat.sub_le s d))
  have h:rankKerD (m-a) (s-d)≤rankKerD m s:=
   (uABm (Nat.sub_le m a)).trans (uAHa (Nat.sub_le s d))
  have g:rankKerD (m-(a-1)) (s-d)≤rankKerD m s:=
   (uABm (Nat.sub_le m (a-1))).trans (uAHa (Nat.sub_le s d))
  rw[Nat.cast_sub l,Nat.cast_sub h,Nat.cast_sub g]
  have p:(0:ℚ)<(m:ℚ)*(m:ℚ):=by
   have:(0:ℚ)<(m:ℚ):=by exact_mod_cast Nat.pos_of_ne_zero c
   positivity
  rw[show (((rankKerD m s:ℚ)-(rankKerD (m-a) (s-d):ℚ))/((m:ℚ)*(m:ℚ)) +
    (((rankKerD m s:ℚ)-(rankKerD (m-a) (s-d):ℚ))/((m:ℚ)*(m:ℚ)) -
     ((rankKerD m s:ℚ)-(rankKerD (m-(a-1)) (s-d):ℚ))/((m:ℚ)*(m:ℚ))) *
    ((k-a:ℕ):ℚ)) =
    (((rankKerD m s:ℚ)-(rankKerD (m-a) (s-d):ℚ)) +
     ((rankKerD (m-(a-1)) (s-d):ℚ)-(rankKerD (m-a) (s-d):ℚ))*((k-a:ℕ):ℚ)) /
    ((m:ℚ)*(m:ℚ)) by ring]
  exact div_le_div_of_nonneg_right (by linarith) p.le
lemma uAlE (b d c e:ℕ)(p:0<b)(q:0<c)(ac:2*b≤d):
  uk7 b d c e 2=c*d+b*e-2*b*c:=by
 have ae:b≠0:=Nat.ne_of_gt p;have af:c≠0:=Nat.ne_of_gt q;unfold uk7;simp only[ae,af,↓reduceIte]
 suffices z:((u3n b d c e 2).take (b*c)).sum=2*b*c by
  rw[z]
 set L:=u3n b d c e 2
 have g:L.Perm ((List.range b).flatMap (fun i=> List.replicate c (stepGain d 2 i)) ++
   (List.range c).flatMap (fun j=> List.replicate b (stepGain e 2 j))):=
  List.mergeSort_perm _ _
 have o: ∀ x∈L,x≤2:=by
  intro x hx;have k:=g.subset hx;simp only[List.mem_append,List.mem_flatMap,List.mem_range,List.mem_replicate] at k;rcases k with ⟨i,_,_,rfl⟩ | ⟨j,_,_,rfl⟩<;>(unfold stepGain;omega)
 have f:(List.range b).flatMap (fun i=> List.replicate c (stepGain d 2 i)) =
   List.replicate (b*c) 2:=by
  have s: ∀ i∈List.range b,List.replicate c (stepGain d 2 i)=List.replicate c 2:=by
   intro i hi;have ab:i<b:=List.mem_range.mp hi;congr 1;unfold stepGain;omega
  rw[List.flatMap_congr s]
  have w: ∀ n:ℕ,(List.range n).flatMap (fun _=> List.replicate c 2)=List.replicate (n*c) 2:=by
   intro n
   induction n with
   | zero=> simp
   | succ n ih=>
    rw[List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
     List.append_nil,ih,← List.replicate_add]
    congr 1;ring
  exact w b
 have aa:b*c≤L.length:=by
  rw[g.length_eq,List.length_append,f,List.length_replicate];omega
 have m:(L.take (b*c)).length=b*c:=by
  rw[List.length_take];omega
 have ad:(L.take (b*c)).sum≤2*b*c:=by
  have v: ∀ x∈L.take (b*c),x≤2:=fun x hx=> o x (List.mem_of_mem_take hx)
  have r: ∀ (l:List ℕ),(∀ x∈l,x≤2)→l.sum≤2*l.length:=by
   intro l hl
   induction l with
   | nil=> simp
   | cons a t ih=>
    simp only[List.sum_cons,List.length_cons];have ha:a≤2:=hl a (by simp)
    have ht:t.sum≤2*t.length:=ih (fun x hx=> hl x (by simp[hx]))
    omega
  have:=r (L.take (b*c)) v;rw[m] at this;linarith
 have y:(List.replicate (b*c) 2).Sublist
   ((List.range b).flatMap (fun i=> List.replicate c (stepGain d 2 i)) ++
    (List.range c).flatMap (fun j=> List.replicate b (stepGain e 2 j))):=by
  rw[f];exact List.sublist_append_left _ _
 have h:=uBOm y;rw[List.length_replicate,List.sum_replicate,smul_eq_mul] at h;change b*c*2≤(L.take (b*c)).sum at h;linarith
def sumTri (n:ℕ):ℕ:=n*(n+1)*(n+2)/6
def sumProd (a b n:ℕ):ℕ:=
 a*b*n+n*(n-1)*(2*n-1)/6-(a+b)*(n*(n-1)/2)
def uun (m s:ℕ):ℕ:=
 let n0:=min (s+1) m;let n1:=min s m;let a:=min (s-1) m
 (sumTri m-sumTri (m-n0))+(sumTri m-sumTri (m-n1))+sumProd (s-1) m a
lemma uAm9 (n:ℕ):2∣n*(n+1):=by obtain ⟨k,hk⟩:=Nat.even_mul_succ_self n;exact ⟨k,by omega⟩
lemma uDPl (n:ℕ):6∣n*(n+1)*(n+2):=by
 induction n with
 | zero=> exact ⟨0,rfl⟩
 | succ n ih=>
  obtain ⟨a,ha⟩:=ih;obtain ⟨b,hb⟩:=uAm9 (n+1);refine ⟨a+b,?_⟩;have h1:(n+1)*(n+2)*(n+3)=n*(n+1)*(n+2)+3*((n+1)*(n+2)):=by ring
  linarith
lemma uAXI (n:ℕ):6*sumTri n=n*(n+1)*(n+2):=
 Nat.mul_div_cancel' (uDPl n)
lemma uBOi {a b:ℕ}(h:a≤b):sumTri a≤sumTri b:=by
 have d:=uAXI a;have e:=uAXI b
 have c:a*(a+1)*(a+2)≤b*(b+1)*(b+2):=
  Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)
 omega
lemma uDgz (n:ℕ):sumTri (n+1)=sumTri n+(n+1)*(n+2)/2:=by
 have h1:=uAXI n
 have h2:6*sumTri (n+1)=(n+1)*(n+2)*(n+3):=by
  simpa [add_assoc] using uAXI (n+1)
 have h3:2*((n+1)*(n+2)/2)=(n+1)*(n+2):=by
  simpa [add_assoc] using Nat.mul_div_cancel' (uAm9 (n+1))
 have a:(n+1)*(n+2)*(n+3)=n*(n+1)*(n+2)+3*((n+1)*(n+2)):=by ring
 linarith
lemma uBOp (m n:ℕ)(e:n≤m):
  (∑ q∈Finset.range n,(m-q)*(m-q+1)/2)=sumTri m-sumTri (m-n):=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,ih (by omega)]
  have b:m-n=(m-(n+1))+1:=by omega
  have a:m-(n+1)+2=m-n+1:=by omega
  have f:sumTri (m-n)=sumTri (m-(n+1))+(m-n)*(m-n+1)/2:=by
   have h0:=uDgz (m-(n+1));rwa[←b,a] at h0
  have c:sumTri (m-n)≤sumTri m:=uBOi (by omega)
  have d:sumTri (m-(n+1))≤sumTri m:=uBOi (by omega)
  omega
lemma uBGO (n:ℕ):6∣n*(n-1)*(2*n-1):=by
 induction n with
 | zero=> exact ⟨0,rfl⟩
 | succ n ih=>
  cases n with
  | zero=> exact ⟨0,rfl⟩
  | succ k=>
   obtain ⟨a,ha⟩:=ih;refine ⟨a+(k+1)*(k+1),?_⟩;have b:2*(k+2)-1=2*k+3:=by omega
   have c:2*(k+1)-1=2*k+1:=by omega
   simp only[Nat.add_sub_cancel] at ha ⊢;rw[b];rw[c] at ha;have d:(k+2)*(k+1)*(2*k+3)=(k+1)*k*(2*k+1)+6*((k+1)*(k+1)):=by ring
   linarith
lemma uBPn (n:ℕ):2∣n*(n-1):=by
 cases n with
 | zero=> exact ⟨0,rfl⟩
 | succ k=>
  simp only[Nat.add_sub_cancel];rw[mul_comm];exact uAm9 k
lemma uDg6 (a b n:ℕ)(s:n≤a)(t:n≤b):
  (∑ q∈Finset.range n,(a-q)*(b-q))=sumProd a b n:=by
 have i:((∑ q∈Finset.range n,(a-q)*(b-q):ℕ):ℤ) =
   ((a*b*n+n*(n-1)*(2*n-1)/6:ℕ):ℤ) -
   (((a+b)*(n*(n-1)/2):ℕ):ℤ):=by
  induction n with
  | zero=> simp
  | succ n ih=>
   rw[Finset.sum_range_succ,Nat.cast_add,ih (by omega) (by omega)]
   have c:6*(n*(n-1)*(2*n-1)/6)=n*(n-1)*(2*n-1):=
    Nat.mul_div_cancel' (uBGO n)
   have d:6*((n+1)*n*(2*(n+1)-1)/6)=(n+1)*n*(2*(n+1)-1):=by
    simpa only[Nat.add_sub_cancel] using Nat.mul_div_cancel' (uBGO (n+1))
   have f:2*(n*(n-1)/2)=n*(n-1):=Nat.mul_div_cancel' (uBPn n)
   have g:2*((n+1)*n/2)=(n+1)*n:=by
    simpa only[Nat.add_sub_cancel] using Nat.mul_div_cancel' (uBPn (n+1))
   have l:(n+1)*n*(2*(n+1)-1)/6=n*(n-1)*(2*n-1)/6+n*n:=by
    cases n with
    | zero=> simp
    | succ k=>
     have m:2*(k+2)-1=2*k+3:=by omega
     have o:2*(k+1)-1=2*k+1:=by omega
     simp only[Nat.add_sub_cancel] at c d ⊢;rw[m] at d ⊢;rw[o] at c ⊢;have e:(k+2)*(k+1)*(2*k+3)=(k+1)*k*(2*k+1)+6*((k+1)*(k+1)):=by ring
     linarith only[c,d,e]
   have j:(n+1)*n/2=n*(n-1)/2+n:=by
    cases n with
    | zero=> simp
    | succ k=>
     have e:(k+2)*(k+1)=(k+1)*k+2*(k+1):=by ring
     simp only[Nat.add_sub_cancel] at f g ⊢;linarith only[f,g,e]
   simp only[Nat.add_sub_cancel]
   rw[l,j,
    show (((a-n)*(b-n):ℕ):ℤ)=((a:ℤ)-(n:ℤ))*((b:ℤ)-(n:ℤ)) by
     rw[Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]]
   push_cast;ring
 have r:(a+b)*(n*(n-1)/2)≤a*b*n+n*(n-1)*(2*n-1)/6:=by
  have h:(0:ℤ)≤((∑ q∈Finset.range n,(a-q)*(b-q):ℕ):ℤ):=Nat.cast_nonneg _;rw[i] at h;exact_mod_cast sub_nonneg.mp h
 unfold sumProd
 have p:((∑ q∈Finset.range n,(a-q)*(b-q):ℕ):ℤ) =
   ((a*b*n+n*(n-1)*(2*n-1)/6-(a+b)*(n*(n-1)/2):ℕ):ℤ):=by
  rw[Nat.cast_sub r];exact i
 exact_mod_cast p
lemma u8M (m s:ℕ):uun m s=rankKerD m s:=by
 unfold uun rankKerD;simp only[Finset.sum_add_distrib]
 have h1:(∑ q∈Finset.range (min (s+1) m),(m-q)*(m-q+1)/2) =
   sumTri m-sumTri (m-min (s+1) m):=uBOp m (min (s+1) m) (min_le_right _ _)
 have h2:(∑ q∈Finset.range (min (s+1) m),
   if q+1≤s then (m-q)*(m-q+1)/2 else 0) =
   sumTri m-sumTri (m-min s m):=by
  have a:Finset.range (min s m) ⊆ Finset.range (min (s+1) m):=
   Finset.range_mono (min_le_min_right m (Nat.le_succ s))
  rw[← Finset.sum_subset a]
  .rw[← uBOp m (min s m) (min_le_right _ _)]
   apply Finset.sum_congr rfl;intro q hq
   have b:q < min s m:=Finset.mem_range.mp hq;rw[if_pos (by omega)]
  .intro q hq hnot
   have b:q < min (s+1) m:=Finset.mem_range.mp hq;have c:min s m≤q:=by by_contra hlt;exact hnot (Finset.mem_range.mpr (by omega))
   rw[if_neg (by omega)]
 have h3:(∑ q∈Finset.range (min (s+1) m),
   if q+2≤s then (s-1-q)*(m-q) else 0) =
   sumProd (s-1) m (min (s-1) m):=by
  have a:Finset.range (min (s-1) m) ⊆ Finset.range (min (s+1) m):=
   Finset.range_mono (min_le_min_right m (by omega))
  rw[← Finset.sum_subset a]
  .rw[← uDg6 (s-1) m (min (s-1) m) (min_le_left _ _) (min_le_right _ _)]
   apply Finset.sum_congr rfl;intro q hq
   have b:q < min (s-1) m:=Finset.mem_range.mp hq;rw[if_pos (by omega)]
  .intro q hq hnot
   have b:q < min (s+1) m:=Finset.mem_range.mp hq;have c:min (s-1) m≤q:=by by_contra hlt;exact hnot (Finset.mem_range.mpr (by omega))
   rw[if_neg (by omega)]
 rw[h1,h2,h3]
end uke
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace uke
open ubl ubi usf umb udo
open scoped BigOperators
def ujd (d m s k:ℕ):ℤ:=
 if m == 0 then 0 else (uun m s:ℤ)-(uun (m-k) (s-d):ℤ)
lemma uAkv (d m s k:ℕ)(c:0 < m):
  (ujd d m s k:ℚ)/((m:ℚ)*(m:ℚ))=rankDiffQ d m s k:=by
 have a:(m == 0)=false:=by simp[Nat.ne_of_gt c]
 have b:rankKerD (m-k) (s-d)≤rankKerD m s:=
  (uABm (Nat.sub_le m k)).trans (uAHa (Nat.sub_le s d))
 unfold ujd rankDiffQ;simp only[a,Bool.false_eq_true,↓reduceIte,u8M,Int.cast_sub,Int.cast_natCast,Nat.cast_sub b]
def utt (a c b d:ℕ):ℕ:=
 if a == 0 then b*c
 else if b == 0 then a*d
 else
  let k:=a*b;let g:=b*min a (c/2)+a*min b (d/2)
  let f:=(if c % 2 == 1 && c/2<a then b else 0) +
       (if d % 2 == 1 && d/2<b then a else 0)
  let e:=min k g;let h:=min (k-e) f
  b*c+a*d-(2*e+h)
lemma uDeM (m i:ℕ):
  stepGain m 2 i=if i < m/2 then 2 else if i=m/2∧m % 2=1 then 1 else 0:=by
 unfold stepGain;split_ifs<;>omega
lemma uAu8 (d m r:ℕ):
  let L:=(List.range d).flatMap fun i=> List.replicate r (stepGain m 2 i)
  L.length=d*r ∧
  L.count 2=r*min d (m/2) ∧
  L.count 1=(if m % 2=1∧m/2<d then r else 0) ∧
  (∀ a,a≠0→a≠1→a≠2→L.count a=0):=by
 induction d with
 | zero=> simp
 | succ d ih=>
  rcases ih with ⟨hlen,hc2,hc1,hco⟩
  simp only[List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
   List.append_nil,List.length_append,List.length_replicate,List.count_append,
   List.count_replicate]
  rw[hlen,hc2,hc1];have e:=uDeM m d;refine ⟨by ring,?_,?_,?_⟩
  .rw[e]
   by_cases b:d < m/2
   .simp only[b,↓reduceIte,beq_self_eq_true]
    rw[show min (d+1) (m/2)=min d (m/2)+1 by
     rw[Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]]
    ring
   .have g:min (d+1) (m/2)=min d (m/2):=by
     rw[Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
    rw[g]
    by_cases c:d=m/2∧m % 2=1
    .simp[b,c]
    .simp[b,c]
  .rw[e]
   by_cases b:d < m/2
   .have h1: ¬ (m % 2=1∧m/2<d):=by omega
    have h2: ¬ (m % 2=1∧m/2≤d):=by omega
    simp[b,h1,h2]
   .by_cases c:d=m/2∧m % 2=1
    .have h1: ¬ (m % 2=1∧m/2<d):=by omega
     have h2:m % 2=1∧m/2≤d:=by omega
     simp[b,c,h1,h2]
    .have f:(m % 2=1∧m/2≤d)↔(m % 2=1∧m/2<d):=by omega
     simp[b,c,f]
  .intro a ha0 ha1 ha2
   rw[hco a ha0 ha1 ha2,zero_add,e];have h0:(0 == a)=false:=beq_false_of_ne (Ne.symm ha0);have h1:(1 == a)=false:=beq_false_of_ne (Ne.symm ha1);have h2:(2 == a)=false:=beq_false_of_ne (Ne.symm ha2)
   by_cases b:d < m/2
   .simp[b,h2]
   .by_cases c:d=m/2∧m % 2=1
    .simp[b,c,h1]
    .simp[b,c,h0]
lemma uABq (c e d f:ℕ):
  utt c e d f=uk7 c e d f 2:=by
 unfold utt uk7
 by_cases m:c=0
 .subst m;simp
 by_cases n:d=0
 .subst n;simp[m]
 have v:(c == 0)=false:=beq_false_of_ne m
 have w:(d == 0)=false:=beq_false_of_ne n
 simp only[v,w,Bool.false_eq_true,↓reduceIte,m,n]
 congr 1
 unfold u3n
 set gf:=(List.range c).flatMap fun i=> List.replicate d (stepGain e 2 i)
 set gg:=(List.range d).flatMap fun j=> List.replicate c (stepGain f 2 j)
 set c2:=d*min c (e/2)+c*min d (f/2)
 set c1:=(if e % 2 == 1 && e/2<c then d else 0) +
      (if f % 2 == 1 && f/2<d then c else 0)
 set c0:=(gf ++ gg).count 0
 set S:=List.replicate c2 2 ++ List.replicate c1 1 ++ List.replicate c0 0
 have o:=uAu8 c e d
 have p:=uAu8 d f c
 have aa:gf.count 2=d*min c (e/2):=o.2.1
 have z:gf.count 1=(if e % 2=1∧e/2<c then d else 0):=o.2.2.1
 have ab: ∀ a,a≠0→a≠1→a≠2→gf.count a=0:=o.2.2.2
 have ad:gg.count 2=c*min d (f/2):=p.2.1
 have ac:gg.count 1=(if f % 2=1∧f/2<d then c else 0):=p.2.2.1
 have ae: ∀ a,a≠0→a≠1→a≠2→gg.count a=0:=p.2.2.2
 have s:c1=(if e % 2=1∧e/2<c then d else 0) +
   (if f % 2=1∧f/2<d then c else 0):=by
  dsimp[c1];simp only[Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
 have q:(gf ++ gg).Perm S:=by
  rw[List.perm_iff_count]
  intro a
  simp only[S,List.count_append,List.count_replicate]
  by_cases g:a=0
  .subst g;simp[c0,List.count_append]
  by_cases k:a=1
  .subst k;simp[z,ac,s]
  by_cases l:a=2
  .subst l;simp[aa,ad,c2]
  .simp[ab a g k l,ae a g k l,Ne.symm g,Ne.symm k,Ne.symm l]
 have t:S.Pairwise (· ≥ ·):=by
  dsimp only[S]
  rw[List.pairwise_append,List.pairwise_append]
  refine ⟨⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
       List.pairwise_replicate.mpr (Or.inr le_rfl),
       fun x hx y hy=> by rw[(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2];omega⟩,
      List.pairwise_replicate.mpr (Or.inr le_rfl),
      fun x hx y hy=> by
       rw[(List.mem_replicate.mp hy).2]
       rcases List.mem_append.mp hx with h | h
       .rw[(List.mem_replicate.mp h).2];omega
       .rw[(List.mem_replicate.mp h).2];omega⟩
 have r:(gf ++ gg).mergeSort (· ≥ ·)=S:=
  ((List.mergeSort_perm (gf ++ gg) (· ≥ ·)).trans q).eq_of_pairwise
   (fun a b _ _ h1 h2=> le_antisymm h2 h1)
   (List.pairwise_mergeSort' (· ≥ ·) (gf ++ gg)) t
 rw[r]
 dsimp only[S]
 rw[List.append_assoc,List.take_append,List.take_replicate,List.length_replicate,
   List.take_append,List.take_replicate,List.length_replicate,List.take_replicate,
   List.sum_append,List.sum_append,List.sum_replicate,List.sum_replicate,List.sum_replicate]
 simp only[smul_eq_mul,mul_zero,add_zero,mul_one]
 have af:c*d-c2=c*d-min (c*d) c2:=by omega
 rw[af];ring
def utu (b a k:ℕ):ℕ:=
 if k == 0 then 0
 else
  let d:=max b (a+1);let c:=a/2
  if c == 0 then 0
  else
   let e:=utt d (4*k+2) c (2*k-1)-2*c;let f:=ug0 b (2*k-1) a (2*k-1)+(d-b)*(2*k-1-a)
   max e f
def uAlF (a k:ℕ):ℕ:=
 ((List.range (a+2)).map (fun d0=> utu d0 a k)).foldl Nat.min (utu 0 a k)
def upu (a b k:ℕ):ℕ:=
 if b == a+1 then uAlF a k else utu b a k
lemma uBEk (b a k:ℕ)(q:2≤a)(r:max b (a+1)+3≤k):
  utu b a k =
   max (a/2*(4*k+2)+max b (a+1)*(2*k-1)-2*max b (a+1)*(a/2)-2*(a/2))
    ((a+max b (a+1))*(2*k-1)-max b (a+1)*a):=by
 set dp:=max b (a+1)
 set dg:=a/2
 have p:a+1≤dp:=le_max_right _ _;have e:b≤dp:=le_max_left _ _;have o:2*dp+5≤2*k-1:=by omega
 have n:(k == 0)=false:=by simp;omega
 have h:(a/2 == 0)=false:=by simp;omega
 unfold utu;simp only[n,Bool.false_eq_true,↓reduceIte,h,uABq]
 change max (uk7 dp (4*k+2) dg (2*k-1) 2-2*dg)
   (ug0 b (2*k-1) a (2*k-1)+(dp-b)*(2*k-1-a)) =
  max (dg*(4*k+2)+dp*(2*k-1)-2*dp*dg-2*dg)
   ((a+dp)*(2*k-1)-dp*a)
 have i:uk7 dp (4*k+2) dg (2*k-1) 2 =
   dg*(4*k+2)+dp*(2*k-1)-2*dp*dg:=
  uAlE dp (4*k+2) dg (2*k-1) (by omega) (by dsimp[dg];omega) (by omega)
 have j:ug0 b (2*k-1) a (2*k-1)+(dp-b)*(2*k-1-a) =
   (a+dp)*(2*k-1)-dp*a:=by
  unfold ug0
  by_cases s:b=0
  .subst s
   have t:dp=a+1:=by dsimp[dp];omega
   simp only[↓reduceIte,Nat.sub_zero];have h1:a≤2*k-1:=by omega
   have d:dp*a≤(a+dp)*(2*k-1):=Nat.mul_le_mul (Nat.le_add_left dp a) h1
   zify [h1,d]
   ring
  .have f:a≠0:=by omega
   simp only[s,f,↓reduceIte];have l:b-(2*k-1)=0:=by omega
   have m:a-(2*k-1)=0:=by omega
   rw[l,m,Nat.zero_mul,Nat.add_zero];have c:a≤2*k-1:=by omega
   have g:b*a≤a*(2*k-1)+b*(2*k-1):=
    (Nat.mul_le_mul_left b c).trans (Nat.le_add_left _ _)
   have d:dp*a≤(a+dp)*(2*k-1):=Nat.mul_le_mul (Nat.le_add_left dp a) c
   zify [g,e,c,d]
   ring
 rw[i,j]
lemma uAlG (b a k:ℕ)(g:2≤a)(h:max b (a+1)+3≤k):
  utu b a (max b (a+1)+3)+2*(a+max b (a+1))*(k-(max b (a+1)+3)) ≤
   utu b a k:=by
 set dp:=max b (a+1)
 set K0:=dp+3
 set dg:=a/2
 have x:a+1≤dp:=le_max_right _ _;have w:K0=dp+3:=rfl;change utu b a K0+2*(a+dp)*(k-K0)≤utu b a k;have d:2*dp+5≤2*K0-1:=by omega
 have j:2*dp+5≤2*k-1:=by omega
 rw[uBEk b a K0 g le_rfl,uBEk b a k g h];have y:2*dg≤a:=Nat.mul_div_le a 2;have v:1≤dg:=by dsimp[dg];omega
 have c : ∀ m,2*dp+5 ≤ 2*m-1 →
   2*dp*dg ≤ dg*(4*m+2)+dp*(2*m-1) ∧ 2*dg ≤ dg*(4*m+2)+dp*(2*m-1)-2*dp*dg:=by
  intro m hm;have t : 2*dp+2 ≤ 4*m+2:=by omega
  have z : 2*dp*dg + 2*dg ≤ dg*(4*m+2):=by
   have:=Nat.mul_le_mul_left dg t;linarith only[this]
  exact ⟨by omega,by omega⟩
 have f:dp*a ≤ (a+dp)*(2*K0-1):=Nat.mul_le_mul (Nat.le_add_left dp a) (by omega)
 have q:dp*a ≤ (a+dp)*(2*k-1):=Nat.mul_le_mul (Nat.le_add_left dp a) (by omega)
 have l:K0 ≤ k:=h
 have i : ((a+dp)*(2*K0-1)-dp*a)+2*(a+dp)*(k-K0) = (a+dp)*(2*k-1)-dp*a:=by
  zify [f,q,l,show 1≤2*K0 by omega,show 1≤2*k by omega];ring
 by_cases o:2*dg=a
 .have e : ∀ m,2*dp+5 ≤ 2*m-1 →
    dg*(4*m+2)+dp*(2*m-1)-2*dp*dg-2*dg = (a+dp)*(2*m-1)-dp*a+a:=by
   intro m hm;have h1:dp*a ≤ (a+dp)*(2*m-1):=Nat.mul_le_mul (Nat.le_add_left dp a) (by omega)
   obtain ⟨h2,h3⟩:=c m hm
   zify [h1,h2,h3,show 1≤2*m by omega]
   rw[←o];push_cast;ring
  rw[e K0 d,e k j,
      Nat.max_eq_left (Nat.le_add_right _ _),Nat.max_eq_left (Nat.le_add_right _ _)]
  omega
 .have s:a=2*dg+1:=by omega
  have r:dg*(4*K0+2)+dp*(2*K0-1)-2*dp*dg-2*dg ≤ (a+dp)*(2*K0-1)-dp*a:=by
   obtain ⟨h2,h3⟩:=c K0 d
   zify [f,h2,h3,show 1≤2*K0 by omega]
   have p : (a:ℤ) = 2*(dg:ℤ)+1:=by exact_mod_cast s
   have n : (2*(dg:ℤ)+dp+1) ≤ 2*(K0:ℤ):=by omega
   rw[p];linarith only[n]
  rw[Nat.max_eq_right r];exact le_trans (le_of_eq i) (le_max_right _ _)
lemma uDHV (d e k:ℕ)(h:2≤d)(q:max e (d+1)+3≤k):
  upu d e (max e (d+1)+3) +
   2*(d+max e (d+1))*(k-(max e (d+1)+3)) ≤
   upu d e k:=by
 unfold upu
 by_cases j:e=d+1
 .subst j
  simp only[beq_self_eq_true,↓reduceIte];unfold uAlF
  have m: ∀ (f g:ℕ→ℕ) (c:ℕ) (l:List ℕ) (a b:ℕ),
    a+c≤b→(∀ x∈l,f x+c≤g x) →
    (l.map f).foldl Nat.min a+c≤(l.map g).foldl Nat.min b:=by
   intro f g c l
   induction l with
   | nil=> intro a b hab _;simpa using hab
   | cons x xs ih=>
    intro a b hab hfg;simp only[List.map_cons,List.foldl_cons];apply ih
    .have s:=hfg x (by simp)
     change min a (f x)+c≤min b (g x);omega
    .intro y hy;exact hfg y (by simp[hy])
  have i:max (d+1) (d+1)=d+1:=max_self _;apply m
  .have h0:=uAlG 0 d k h (by omega)
   have n:max 0 (d+1)=d+1:=by omega
   rw[n] at h0;rw[i];exact h0
  .intro t hd0
   have r:t<d+2:=List.mem_range.mp hd0;have o:max t (d+1)=d+1:=by omega
   have h0:=uAlG t d k h (by omega)
   rw[o] at h0;rw[i];exact h0
 .have p:(e == d+1)=false:=beq_false_of_ne j
  simp only[p,Bool.false_eq_true,↓reduceIte];exact uAlG e d k h q
structure T1Cert where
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
 cap1:CapWitness
 hasCap2:Bool
 cap2:CapWitness
 deriving Repr
end uke
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace uke
open ubl ubi usf umb udo
open scoped BigOperators
structure T2Cert where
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
 cap:CapWitness
 deriving Repr
def uja (mode a b k c:ℕ):ℕ:=
 if k == 0 then 0
 else if mode == 3 then
  let i:=b/2;let h:=a/2
  let g (rq:ℕ):ℕ:=
   let d:=c-rq;let f:=(2*utt i (2*k+2) h d-2*a)+b*rq;let e:=ug0 0 (2*k-2) a d+b*(d-a)
   let j:=((List.range (b+1)).map (fun d0=>
    ug0 d0 (2*k-2) a d+(b-d0)*(d-a))).foldl Nat.min e+b*rq
   max f j
  ((List.range (c+1)).filter (fun rq=> (c-rq) % 2 == 0)).foldl
   (fun acc rq=> Nat.min acc (g rq)) (g c)
 else if mode == 1 || mode == 2 then
  let f:=utt b (4*k+4) (a/2) c-2*a;let e:=ug0 0 (2*k-2) a c+b*(c-a)
  let j:=((List.range (b+1)).map (fun d0=>
   ug0 d0 (2*k-2) a c+(b-d0)*(c-a))).foldl Nat.min e
  max f j
 else
  utt b (4*k+4) (a/2) c-2*a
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
open ubl ubi usf umb udo
open scoped BigOperators
lemma uAXg (mode d c k e:ℕ)(r:0<d)(s:0<c)(h:2*(d/2)=d)(q:mode=3→2*(c/2)=c)(g:c+3≤k):
  uja mode d c k e=2*d*k+c*e-c*d:=by
 have y:(k == 0)=false:=by simp;omega
 have i:0<d/2:=by omega
 have hq:c+4≤2*k-2:=by omega
 have o: ∀ (rre:ℕ),
   ((List.range (c+1)).map (fun d0=>
    ug0 d0 (2*k-2) d rre+(c-d0)*(rre-d))).foldl Nat.min
     (ug0 0 (2*k-2) d rre+c*(rre-d)) ≤
   2*d*k+c*rre-c*d:=by
  intro rre
  have hf: ∀ (l:List ℕ) (init x:ℕ),x∈l→l.foldl Nat.min init≤x:=by
   intro l
   induction l with
   | nil=> intro _ _ hx;cases hx
   | cons a t ih=>
    intro init x hx;simp only[List.foldl_cons,List.mem_cons] at hx ⊢;rcases hx with rfl | ht
    .have aa: ∀ (l':List ℕ) (z:ℕ),l'.foldl Nat.min z≤z:=by
      intro l';induction l' with
      | nil=> intro _;exact le_rfl
      | cons b bs ih'=> intro z;simp only[List.foldl_cons];exact (ih' _).trans (Nat.min_le_left _ _)
     exact (aa t _).trans (Nat.min_le_right _ _)
    .exact ih _ x ht
  have hm:ug0 c (2*k-2) d rre+(c-c)*(rre-d) ∈
    (List.range (c+1)).map (fun d0=>
     ug0 d0 (2*k-2) d rre+(c-d0)*(rre-d)):=
   List.mem_map.mpr ⟨c,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩
  refine (hf _ _ _ hm).trans ?_;simp only[Nat.sub_self,Nat.zero_mul,Nat.add_zero];unfold ug0;have w:c≠0:=by omega
  have v:d≠0:=by omega
  simp only[w,v,↓reduceIte];have h0:c-(2*k-2)=0:=by omega
  rw[h0,Nat.zero_mul,Nat.add_zero];have h1:c*d≤d*(2*k-2)+c*rre:=by nlinarith only[hq]
  have h2:c*d≤2*d*k+c*rre:=by nlinarith only[g]
  zify [h1,h2,show 2≤2*k by omega];linarith only[r]
 have p:uk7 c (4*k+4) (d/2) e 2-2*d =
   2*d*k+c*e-c*d:=by
  rw[uAlE c (4*k+4) (d/2) e s i (by omega)]
  have h1:2*c*(d/2)≤(d/2)*(4*k+4)+c*e:=by nlinarith only[g,i]
  have h2:2*d≤(d/2)*(4*k+4)+c*e-2*c*(d/2):=by
   zify [h1];nlinarith only[g,h]
  have h3:c*d≤2*d*k+c*e:=by nlinarith only[g]
  zify [h1,h2,h3];nlinarith only[h]
 unfold uja;simp only[y,Bool.false_eq_true,↓reduceIte,uABq]
 by_cases j:mode=3
 .subst j
  simp only[beq_self_eq_true,↓reduceIte];have hd:2*(c/2)=c:=q rfl;have hh:0<c/2:=by omega
  have hw: ∀ rq≤e,
    (2*uk7 (c/2) (2*k+2) (d/2) (e-rq) 2-2*d)+c*rq =
    2*d*k+c*e-c*d:=by
   intro rq hrq
   rw[uAlE (c/2) (2*k+2) (d/2) (e-rq)
    hh i (by omega)]
   have h1:2*(c/2)*(d/2)≤(d/2)*(2*k+2)+(c/2)*(e-rq):=by nlinarith only[g,hd,i]
   have h2:2*d≤2*((d/2)*(2*k+2)+(c/2)*(e-rq)-2*(c/2)*(d/2)):=by
    zify [h1];nlinarith only[g,hd,h]
   have h3:c*d≤2*d*k+c*e:=by nlinarith only[g]
   zify [h1,h2,h3,hrq];nlinarith only[hd,h]
  have n: ∀ rq≤e,
    max ((2*uk7 (c/2) (2*k+2) (d/2) (e-rq) 2-2*d)+c*rq)
     (((List.range (c+1)).map (fun d0=>
      ug0 d0 (2*k-2) d (e-rq)+(c-d0)*(e-rq-d))).foldl Nat.min
       (ug0 0 (2*k-2) d (e-rq)+c*(e-rq-d))+c*rq) =
    2*d*k+c*e-c*d:=by
   intro rq hrq;rw[hw rq hrq];apply Nat.max_eq_left;have m:=o (e-rq);have h3:c*d≤2*d*k+c*(e-rq):=by nlinarith only[g]
   have h4:c*d≤2*d*k+c*e:=by nlinarith only[g]
   zify [h3,h4,hrq] at m ⊢;linarith only[m]
  have hc: ∀ (l:List ℕ) (f:ℕ→ℕ) (C:ℕ),
    (∀ x∈l,f x=C)→l.foldl (fun acc x=> Nat.min acc (f x)) C=C:=by
   intro l f C hC
   induction l with
   | nil=> rfl
   | cons a t ih=>
    simp only[List.foldl_cons,hC a (by simp),Nat.min_self]
    exact ih (fun x hx=> hC x (by simp[hx]))
  show ((List.range (e+1)).filter (fun rq=> (e-rq) % 2 == 0)).foldl
   (fun acc rq=> Nat.min acc (max ((2*uk7 (c/2) (2*k+2) (d/2) (e-rq) 2-2*d)+c*rq)
     (((List.range (c+1)).map (fun d0=>
      ug0 d0 (2*k-2) d (e-rq)+(c-d0)*(e-rq-d))).foldl Nat.min
       (ug0 0 (2*k-2) d (e-rq)+c*(e-rq-d))+c*rq)))
   (max ((2*uk7 (c/2) (2*k+2) (d/2) (e-e) 2-2*d)+c*e)
     (((List.range (c+1)).map (fun d0=>
      ug0 d0 (2*k-2) d (e-e)+(c-d0)*(e-e-d))).foldl Nat.min
       (ug0 0 (2*k-2) d (e-e)+c*(e-e-d))+c*e))=_
  rw[n e le_rfl];apply hc;intro rq hrq;exact n rq (Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hrq).1))
 .have hb:(mode == 3)=false:=beq_false_of_ne j
  simp only[hb,Bool.false_eq_true,↓reduceIte];split_ifs
  .rw[p];exact Nat.max_eq_left (o e)
  .exact p
structure T3Cert where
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
 cap:CapWitness
 deriving Repr
noncomputable def allNat (n:ℕ)(p:ℕ→Bool):Bool:=
 Nat.rec true (fun k value=>p k && value) n
lemma uARf (n:ℕ)(p:ℕ→Bool):
  allNat n p=true↔∀ i<n,p i=true:=by
 induction n with
 | zero=> simp[allNat]
 | succ n ih=>
  change (p n && allNat n p)=true↔∀ i<n+1,p i=true;simp only[Bool.and_eq_true,ih];constructor
  .rintro ⟨hn,hlt⟩ i hi
   rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
   .exact hlt i h
   .exact hn
  .intro h
   exact ⟨h n (Nat.lt_succ_self n),fun i hi=> h i (Nat.lt_succ_of_lt hi)⟩
def rkDiffNat (d m s k:ℕ):ℕ:=
 if m == 0 then 0 else uun m s-uun (m-k) (s-d)
lemma uDHy (d m s k:ℕ):
  (rkDiffNat d m s k:ℤ)=ujd d m s k:=by
 unfold rkDiffNat ujd
 by_cases a:m=0
 .simp[a]
 .have c:(m == 0)=false:=beq_false_of_ne a
  simp only[c,Bool.false_eq_true,↓reduceIte]
  have b:uun (m-k) (s-d)≤uun m s:=by
   rw[u8M,u8M];exact (uABm (Nat.sub_le m k)).trans (uAHa (Nat.sub_le s d))
  exact Nat.cast_sub b
lemma uCZR (a b:ℕ):
  ((a-b:ℕ):ℤ)=max (0:ℤ) ((a:ℤ)-(b:ℤ)):=by by_cases h:b≤a;{rw[Nat.cast_sub h,max_eq_right (by omega)]};{rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left (by omega)]}
lemma uCNK (ua b c d k a:ℕ)(l:a≤2*k):
  ua-(b*a+c*(2*k-1-a)+d*(2*k-2-a)) ≤
   ua-max (min b c*(2*k-1)) (min b (c+d)*(2*k-2)):=by
 have h1:min b c*(2*k-1)≤b*a+c*(2*k-1-a):=by
  by_cases m:a≤2*k-1
  .have e:a+(2*k-1-a)=2*k-1:=by omega
   have ha:min b c*a≤b*a:=Nat.mul_le_mul_right a (Nat.min_le_left _ _)
   have g:min b c*(2*k-1-a)≤c*(2*k-1-a):=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
   conv_lhs=> rw[← e,mul_add]
   exact Nat.add_le_add ha g
  .have f:2*k-1≤a:=by omega
   calc
    min b c*(2*k-1)≤b*(2*k-1):=Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    _≤b*a:=Nat.mul_le_mul_left b f
    _≤b*a+c*(2*k-1-a):=Nat.le_add_right _ _
 have h2:min b (c+d)*(2*k-2)≤b*a+c*(2*k-1-a)+d*(2*k-2-a):=by
  have i:b*a+(c+d)*(2*k-2-a) ≤
    b*a+c*(2*k-1-a)+d*(2*k-2-a):=by
   have j:2*k-2-a≤2*k-1-a:=by omega
   have n:=Nat.mul_le_mul_left c j
   rw[add_mul];omega
  refine le_trans ?_ i
  by_cases m:a≤2*k-2
  .have e:a+(2*k-2-a)=2*k-2:=by omega
   have ha:min b (c+d)*a≤b*a:=Nat.mul_le_mul_right a (Nat.min_le_left _ _)
   have g:min b (c+d)*(2*k-2-a)≤(c+d)*(2*k-2-a):=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
   conv_lhs=> rw[← e,mul_add]
   exact Nat.add_le_add ha g
  .have f:2*k-2≤a:=by omega
   calc
    min b (c+d)*(2*k-2)≤b*(2*k-2):=Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    _≤b*a:=Nat.mul_le_mul_left b f
    _≤b*a+(c+d)*(2*k-2-a):=Nat.le_add_right _ _
 have h:max (min b c*(2*k-1)) (min b (c+d)*(2*k-2)) ≤
   b*a+c*(2*k-1-a)+d*(2*k-2-a):=
  max_le (h1.trans (Nat.le_add_right _ _)) h2
 exact Nat.sub_le_sub_left h ua
end uke
end ProximityPrize.SubmissionBinaryLower
end
section
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace uke
open ubl ubi usf umb udo
open scoped BigOperators
structure T3_2BCert where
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
 cap:CapWitness
 deriving Repr
end uke
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.uBQt
open ubl
open u3W udo uAYO ubY u1R
open uAoF
set_option maxHeartbeats 2400000
end ProximityPrize.SubmissionBinaryLower.uBQt
end
end UnitGroupOfGridRouting6407

section UnitQuotRows67
namespace ProximityPrize.SubmissionBinaryLower.uz0
open ubi u1Q

/-- A truncated arithmetic progression.  The last retained term can be zero. -/
def row (n a d:ℕ) : ℕ :=
  let t:=min n (a / d + 1)
  t * a - (t * (t - 1) / 2) * d

lemma row_eq (n a d:ℕ)(c : 0 < d) :
    (row n a d:ℤ) = ∑ i ∈ Finset.range n,max 0 ((a:ℤ) - ↑(i*d)):=by
  let t:=min n (a / d + 1)
  have b (i:ℕ) (hi:i ∈ Finset.range t) : i*d ≤ a:=by
    apply (Nat.le_div_iff_mul_le c).mp
    exact Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right _ _))
  have bound:t * (t-1) / 2 * d ≤ t*a:=by
    rw[←Finset.sum_range_id,Finset.sum_mul]
    simpa using Finset.sum_le_sum (s:=Finset.range t) (g:=fun _=>a) b
  change ((t*a-t*(t-1)/2*d:ℕ) : ℤ) = _
  rw[Int.natCast_sub bound,← Finset.sum_range_id,Finset.sum_mul]
  calc
    _ = ∑ i ∈ Finset.range t,((a:ℤ) - ↑(i*d)):=by
        rw[Finset.sum_sub_distrib]
        simp
    _ = ∑ i ∈ Finset.range t,max 0 ((a:ℤ) - ↑(i*d)):=by
        apply Finset.sum_congr rfl
        intro i hi
        rw[max_eq_right (sub_nonneg.mpr (Int.ofNat_le.mpr (b i hi)))]
    _ = _:=by
        apply Finset.sum_subset (Finset.range_mono (min_le_left _ _))
        intro i hi hn
        have big:a < i*d:=by
          by_contra! h
          exact hn (Finset.mem_range.mpr (lt_min (Finset.mem_range.mp hi)
            (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le c).mpr h))))
        exact max_eq_left (sub_nonpos.mpr (Int.ofNat_le.mpr big.le))

def fold (f:ℕ → ℕ) : ℕ → ℕ
  | 0=>0
  | n+1=>fold f n + f n

lemma fold_eq (f:ℕ → ℕ)(n:ℕ) : fold f n = ∑ i ∈ Finset.range n,f i:=by
  induction n with
  | zero=>simp[fold]
  | succ n ih=>rw[fold,ih,Finset.sum_range_succ]

def sharp (w cap s:ℕ)(z a:ℤ) : ℤ :=
  let D:=a.toNat;let d:=(z+2*a).toNat;let c (k r:ℕ):=(k*(w-1)+r*w)*D;let b (k r:ℕ):=row (cap/(2*w)+1) (d-c k r) (2*w*D)
  4*w*a*(fold (fun k=>b k 0 + if k < s then b k 1 else 0) (s+1) : ℕ)

lemma sharp_eq (w cap s:ℕ)(z a:ℤ)(g : 0 < w)(f : 0 < a) :
    sharp w cap s z a = upperNum w cap s z a:=by
  have d : 0 < 2*w*a.toNat:=by
    have : 0 < a.toNat:=by omega
    positivity
  have c (k r:ℕ) :
      (row (cap/(2*w)+1) ((z+2*a).toNat-(k*(w-1)+r*w)*a.toNat) (2*w*a.toNat) : ℤ)
      = ∑ b ∈ Finset.range (cap/(2*w)+1),max 0 (z-↑(k*(w-1)+r*w+2*b*w)*a+2*a):=by
    rw[row_eq _ _ _ d];apply Finset.sum_congr rfl;intro b _
    have e:z-↑(k*(w-1)+r*w+2*b*w)*a+2*a =
        z+2*a - ↑((k*(w-1)+r*w)*a.toNat) - ↑(b*(2*w*a.toNat)):=by
      rw[Int.natCast_add,Int.natCast_mul (k*(w-1)+r*w),Int.natCast_mul b,
          Int.natCast_mul (2*w),Int.toNat_of_nonneg f.le]
      push_cast
      ring
    rw[e];omega
  unfold sharp upperNum;dsimp only;rw[fold_eq,Nat.cast_sum];congr 1;apply Finset.sum_congr rfl;intro k hk;have h:k ≤ s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw[Finset.sum_range_succ,Finset.sum_range_one,Nat.cast_add,Nat.add_zero k,
      if_pos h,c]
  split <;> rename_i q
  .rw[if_pos (show k+1 ≤ s by omega),c]
  .rw[if_neg (show ¬ k+1 ≤ s by omega),Nat.cast_zero]

end ProximityPrize.SubmissionBinaryLower.uz0

namespace ProximityPrize.SubmissionBinaryLower.uz0
open ubi
def exactAt (w W u:ℕ) : ℕ :=
  if u ≤ W then
    let t:=W-u;let b:=t/(2*w)
    (b+1)*(t/2+1)-w*b*(b+1)/2
  else 0

def exactCount (w W s:ℕ) : ℕ :=
  fold (fun k=>exactAt w W (k*(w-1)) +
    if k < s then exactAt w W (k*(w-1)+w) else 0) (s+1)

lemma uAEt (w W s:ℕ) : exactCount w W s = udw w W s:=by
  unfold exactCount udw;rw[fold_eq];apply Finset.sum_congr rfl;intro k hk;have h:k ≤ s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw[Finset.sum_range_succ,Finset.sum_range_one,Nat.add_zero k,if_pos h,
      zero_mul,add_zero,one_mul]
  rfl

