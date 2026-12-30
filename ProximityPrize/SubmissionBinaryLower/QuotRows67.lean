import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart5
set_option Elab.async false
set_option linter.all false
section UnitGroupOfBinary6407IntSmallCertsPart2
section
section
namespace ProximityPrize.SubmissionBinaryLower.uAYO
open u3W udo
abbrev Branch:=Sum Ogb Ogc
structure Key where
 branch:Branch
 AP8:ℕ
 ANo:ℕ
 AIs:ℕ
 AGM:ℕ
 O1:ℕ×ℕ×ℕ×ℕ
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
def charge (AHT dg AHl r:ℕ):ℕ:=
 if AHT=8∧dg=8∧AHl=9 then max (r-dg) (r%2) else r-dg
theorem Mvd (AHT dg AHl r:ℕ) (h:dg≤r):
  charge AHT dg AHl r=r-dg:=by
 unfold charge
 split_ifs with shape
 ·rw[max_eq_left]
  have hd:=shape.2.1
  rcases eq_or_lt_of_le h with he | hl
  ·omega
  ·omega
 ·rfl
theorem Mve (AHT dg AHl AE9 AIo step:ℕ) (hr:AE9≤AIo) (hc:step=AIo-AE9)
  (MM:0<step→dg≤AE9):
  charge AHT dg AHl AE9+step≤charge AHT dg AHl AIo:=by
 by_cases zero:step=0
 ·have eq:AE9=AIo:=by omega
  rw[zero,add_zero,eq]
 ·have lo:=MM (Nat.pos_of_ne_zero zero)
  rw[Mvd _ _ _ _ lo,Mvd _ _ _ _ (lo.trans hr)]
  omega
private theorem N6 {F:Type*} [Field F] (x y:F) (p:F[X])
  (K2:p.eval x≠0):
  BIh x y (C p:Nd F)=0:=by
 by_contra! nz
 have low:=um7 x y (C p:Nd F)
 have h:=low 0 0 (by simpa using Nat.pos_of_ne_zero nz)
 have eq:((VZ x y (C p:Nd F)).coeff 0).coeff 0=p.eval x:=by
  unfold VZ
  rw[Polynomial.map_C,Polynomial.C_comp,Polynomial.coeff_C_zero]
  change (p.comp (C x+Polynomial.X)).coeff 0=p.eval x
  rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp]
  simp
 exact K2 (eq ▸ h)
theorem SN2 {F J:Type*} [Field F] [CharP F 2] [Fintype J] [DecidableEq J]
  (w:ℕ) (x:J ↪ F) (y:J→F) (k:J→ℕ) (p:F[X]) (BGU:Nd F)
  (hp:p≠0) (L6:BGU≠0)
  (even:∀ j i,(BGU.coeff j).coeff i≠0→i%2=0∧j%2=0):
  let g:=C p*BGU
  let r (i:J):=min (2*k i) (BIh (x i) (y i) g)
  (∑ i,max (r i-g.natDegree) (r i%2))≤Arr w g-g.natDegree*w:=by
 intro g r
 have hg:g≠0:=mul_ne_zero (C_ne_zero.mpr hp) L6
 have lc:g.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr hg
 have squareOrder i:=JiY (x i) (y i) BGU even
 have jJ i (_:i∈(Finset.univ:Finset J)):
   (X-C (x i))^max (r i-g.natDegree) (r i%2)∣g.leadingCoeff:=by
  rcases le_total (r i-g.natDegree) (r i%2) with h | h
  ·rw[max_eq_right h]
   by_cases par:r i%2=0
   ·rw[par,pow_zero]
    exact one_dvd _
   ·have root:p.eval (x i)=0:=by
     by_contra K2
     have hc:=N6 (x i) (y i) p K2
     have hmul:=GSr (x i) (y i) (C_ne_zero.mpr hp) L6
     change BIh (x i) (y i) g=_ at hmul
     rw[hc,zero_add] at hmul
     unfold r at par
     rw[hmul] at par
     have Nn:=squareOrder i
     omega
    have one:r i%2=1:=by omega
    rw[one,pow_one]
    change X-C (x i)∣(C p*BGU).leadingCoeff
    rw[leadingCoeff_mul,leadingCoeff_C]
    exact dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr root) _
  ·rw[max_eq_left h]
   apply u8C (x i) (y i) g _ _ rfl
   intro a b hab
   exact um7 _ _ _ a b (hab.trans_le (Nat.min_le_right _ _))
 have wd:g.leadingCoeff.natDegree≤Arr w g-g.natDegree*w:=by
  have hnz:=leadingCoeff_ne_zero.mpr lc
  have h:=(uoe w _ g).mp le_rfl g.natDegree _ hnz
  omega
 exact (uxL x Finset.univ g.leadingCoeff lc _ jJ).trans wd
end ProximityPrize.SubmissionBinaryLower.ul8
namespace ProximityPrize.SubmissionBinaryLower.u1Q
open ubi
open ubl
open ubx (A)
open scoped BigOperators
set_option maxHeartbeats 1000000
def upper (w Kw s:ℕ) (z:ℚ):ℚ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,
  if k+r≤s then ∑ b∈Finset.range (Kw/(2*w)+1),
   max 0 ((z-((k*(w-1)+r*w+2*b*w:ℕ):ℚ))/2+1)
  else 0
theorem GA2 (w Kw W s:ℕ) (z:ℚ) (hw:0<w)
  (hc:W≤Kw) (hz:(W:ℚ)≤z):(udw w W s:ℚ)≤upper w Kw s z:=by
 unfold udw upper
 rw[Nat.cast_sum]
 apply Finset.sum_le_sum
 intro k _
 rw[Nat.cast_sum]
 apply Finset.sum_le_sum
 intro r _
 split_ifs with span
 ·set c:=k*(w-1)+r*w
  by_cases h:c≤W
  ·simp only[h,↓reduceIte]
   rw[←ID2 w (W-c) hw,Nat.cast_sum]
   have extend:Finset.range ((W-c)/(2*w)+1) ⊆ Finset.range (Kw/(2*w)+1):=
    Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right ((Nat.sub_le _ _).trans hc)))
   refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg extend (by
    intro i _ _
    exact le_max_left _ _))
   intro b hb
   have hb':b≤(W-c)/(2*w):=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
   have hbw:2*b*w≤W-c:=by
    rw[show 2*b*w=b*(2*w) by ring]
    exact (Nat.mul_le_mul_right _ hb').trans (Nat.div_mul_le_self _ _)
   have div:=Nat.div_mul_le_self (W-c-2*b*w) 2
   have dq:(((W-c-2*b*w)/2:ℕ):ℚ)*2≤((W-c-2*b*w:ℕ):ℚ):=by exact_mod_cast div
   rw[Nat.cast_sub hbw,Nat.cast_sub h] at dq
   push_cast at dq
   apply le_max_of_le_right
   push_cast
   linarith only[dq,hz]
  ·simp only[h,↓reduceIte,Nat.cast_zero]
   exact Finset.sum_nonneg (fun _ _=>le_max_left _ _)
 ·simp
private theorem N7 (c x y t:ℚ) (h0:0≤t) (h1:t≤1):
  max 0 ((((1-t)*x+t*y)-c)/2+1)≤
   (1-t)*max 0 ((x-c)/2+1)+t*max 0 ((y-c)/2+1):=by
 have nh:0≤1-t:=by linarith
 apply max_le
 ·positivity
 ·have hx:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((x-c)/2+1)) nh
  have hy:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((y-c)/2+1)) h0
  nlinarith only[hx,hy]
theorem SeI (w Kw s:ℕ) (x y t:ℚ) (h0:0≤t) (h1:t≤1):
  upper w Kw s ((1-t)*x+t*y)≤(1-t)*upper w Kw s x+t*upper w Kw s y:=by
 unfold upper
 simp only[Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 apply Finset.sum_le_sum
 intro r _
 split_ifs
 ·simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _=>N7 _ x y t h0 h1)
 ·simp
def GVX (w Kw s:ℕ) (z den:ℤ):ℤ:=
 4*w*den*(∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,
  if k+r≤s then ∑ b∈Finset.range (Kw/(2*w)+1),
   max 0 (z-((k*(w-1)+r*w+2*b*w:ℕ):ℤ)*den+2*den)
  else 0)
theorem SeF (w Kw s:ℕ) (z den:ℤ) (hw:0<w) (hd:0<den):
  (GVX w Kw s z den:ℚ)/((8*(w:ℤ)*den*den:ℤ):ℚ)=upper w Kw s ((z:ℚ)/den):=by
 have hq:(0:ℚ)<den:=by exact_mod_cast hd
 have qw:(0:ℚ)<w:=by exact_mod_cast hw
 unfold GVX upper
 push_cast
 rw[show ∀ a:ℚ,4*(w:ℚ)*(den:ℚ)*a/(8*w*den*den)=a/(2*(den:ℚ)) from by
  intro a
  field_simp[hq.ne',qw.ne']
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
  rw[←max_div_div_right (by positivity:(0:ℚ)≤2*(den:ℚ)),zero_div]
  congr 1
  field_simp[hq.ne']
  <;>ring
 ·simp
def C6F (w Kw s:ℕ) (z:ℚ):=max 1 (upper w Kw s z)
def u5v (w Kw s:ℕ) (z den:ℤ):=
 max (8*(w:ℤ)*den*den) (GVX w Kw s z den)
theorem GA1 (w Kw s:ℕ) (x y t:ℚ) (h0:0≤t) (h1:t≤1):
  C6F w Kw s ((1-t)*x+t*y)≤(1-t)*C6F w Kw s x+t*C6F w Kw s y:=by
 unfold C6F
 have hn:=sub_nonneg.mpr h1
 apply max_le
 ·have a:=mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w Kw s x)) hn
  have b:=mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w Kw s y)) h0
  nlinarith only[a,b]
 ·have a:=mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w Kw s x)) hn
  have b:=mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w Kw s y)) h0
  linarith only[SeI w Kw s x y t h0 h1,a,b]
theorem GA0 (w Kw s:ℕ) (z den:ℤ) (hw:0<w) (hd:0<den):
  (u5v w Kw s z den:ℚ)/((8*(w:ℤ)*den*den:ℤ):ℚ)=C6F w Kw s ((z:ℚ)/den):=by
 have pos:0<((8*(w:ℤ)*den*den:ℤ):ℚ):=by positivity
 unfold u5v C6F
 rw[Int.cast_max,←max_div_div_right pos.le,div_self pos.ne',SeF w Kw s z den hw hd]
def enabled (d m s:ℕ):Bool:=decide (d=2∧m=8∧s=6)
end ProximityPrize.SubmissionBinaryLower.u1Q
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace uke
open ubl ubi usf umb udo
open scoped BigOperators
lemma Mp6 {a b x:ℚ} (h:a<b):
  x=(1-(x-a)/(b-a))*a+((x-a)/(b-a))*b:=by
 have UA:b-a≠0:=(sub_pos.mpr h).ne'
 field_simp[UA];ring
lemma u0C {t a b B:ℚ} (ht0:0≤t) (ht1:t≤1) (ha:a<B) (hb:b<B):
  (1-t)*a+t*b<B:=by
 by_cases ht:t=0
 ·subst ht;linarith
 ·have MP:0<t:=lt_of_le_of_ne ht0 (Ne.symm ht)
  have h1:(1-t)*a≤(1-t)*B:=mul_le_mul_of_nonneg_left ha.le (by linarith)
  have h2:t*b<t*B:=mul_lt_mul_of_pos_left hb MP
  linarith
lemma G3v {m BDH BRP:ℕ} (h:BDH≤BRP):Qc m BDH≤Qc m BRP:=by
 unfold Qc
 have AQ2:Finset.range (min (BDH+1) m) ⊆ Finset.range (min (BRP+1) m):=
  Finset.range_mono (by omega)
 calc
  ∑ q∈Finset.range (min (BDH+1) m),_
   ≤∑ q∈Finset.range (min (BDH+1) m),
     ((m-q)*(m-q+1)/2+
      (if q+1≤BRP then (m-q)*(m-q+1)/2 else 0)+
      if q+2≤BRP then (BRP-1-q)*(m-q) else 0):=by
    apply Finset.sum_le_sum;intro q _
    have hmul:(BDH-1-q)*(m-q)≤(BRP-1-q)*(m-q):=
     Nat.mul_le_mul_right _ (by omega)
    apply Nat.add_le_add
    ·apply Nat.add_le_add le_rfl
     by_cases h1:q+1≤BDH
     ·rw[if_pos h1,if_pos (by omega)]
     ·rw[if_neg h1];exact Nat.zero_le _
    ·by_cases h2:q+2≤BDH
     ·rw[if_pos h2,if_pos (by omega)];exact hmul
     ·rw[if_neg h2];exact Nat.zero_le _
  _≤∑ q∈Finset.range (min (BRP+1) m),_:=
    Finset.sum_le_sum_of_subset_of_nonneg AQ2 (fun _ _ _=>Nat.zero_le _)
def G3u (m s:ℕ):ℕ:=
 ∑ q∈Finset.range (min (s+1) (m+1)),
  ((m+1-q)+(if q+1≤s then (m+1-q) else 0)+
   (if q+2≤s then (s-1-q) else 0))
lemma JrB (m s:ℕ):
  Qc (m+1) s=Qc m s+G3u m s:=by
 unfold Qc G3u
 by_cases hsm:s+1≤m
 ·have h1:min (s+1) (m+1)=s+1:=min_eq_left (by omega)
  have h2:min (s+1) m=s+1:=min_eq_left hsm
  rw[h1,h2,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro q hq
  have NL:q<m:=by simp only[Finset.mem_range] at hq;omega
  have A5C:(m+1-q)*(m+1-q+1)/2=(m-q)*(m-q+1)/2+(m+1-q):=by
   have heq:m+1-q=(m-q)+1:=by omega
   rw[heq]
   have Drr:((m-q)+1)*((m-q)+1+1)=(m-q)*((m-q)+1)+2*((m-q)+1):=by ring
   rw[Drr,Nat.add_mul_div_left _ _ (by norm_num)]
  have ASi:(s-1-q)*(m+1-q)=(s-1-q)*(m-q)+(s-1-q):=by
   have heq:m+1-q=(m-q)+1:=by omega
   rw[heq,Nat.mul_succ]
  simp only[A5C,ASi]
  split_ifs<;>omega
 ·have h1:min (s+1) (m+1)=m+1:=min_eq_right (by omega)
  have h2:min (s+1) m=m:=min_eq_right (by omega)
  rw[h1,h2,Finset.sum_range_succ,Finset.sum_range_succ]
  have ACa:
    (∑ q∈Finset.range m,
     ((m+1-q)*(m+1-q+1)/2+
      (if q+1≤s then (m+1-q)*(m+1-q+1)/2 else 0)+
      if q+2≤s then (s-1-q)*(m+1-q) else 0))=
    (∑ q∈Finset.range m,
     ((m-q)*(m-q+1)/2+
      (if q+1≤s then (m-q)*(m-q+1)/2 else 0)+
      if q+2≤s then (s-1-q)*(m-q) else 0))+
    (∑ q∈Finset.range m,
     ((m+1-q)+(if q+1≤s then (m+1-q) else 0)+
      if q+2≤s then (s-1-q) else 0)):=by
   rw[← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro q hq
   have NL:q<m:=Finset.mem_range.mp hq
   have A5C:(m+1-q)*(m+1-q+1)/2=(m-q)*(m-q+1)/2+(m+1-q):=by
    have heq:m+1-q=(m-q)+1:=by omega
    rw[heq]
    have Drr:((m-q)+1)*((m-q)+1+1)=(m-q)*((m-q)+1)+2*((m-q)+1):=by ring
    rw[Drr,Nat.add_mul_div_left _ _ (by norm_num)]
   have ASi:(s-1-q)*(m+1-q)=(s-1-q)*(m-q)+(s-1-q):=by
    have heq:m+1-q=(m-q)+1:=by omega
    rw[heq,Nat.mul_succ]
   simp only[A5C,ASi]
   split_ifs<;>omega
  rw[ACa]
  have hm1:m+1-m=1:=by omega
  simp only[hm1,Nat.mul_one,show 1*(1+1)/2=1 by rfl]
  split_ifs<;>omega
lemma ShN (m s:ℕ):G3u m s≤G3u (m+1) s:=by
 unfold G3u
 have AQ2:Finset.range (min (s+1) (m+1)) ⊆ Finset.range (min (s+1) (m+2)):=
  Finset.range_mono (by omega)
 calc
  ∑ q∈Finset.range (min (s+1) (m+1)),_
   ≤∑ q∈Finset.range (min (s+1) (m+1)),
     ((m+2-q)+(if q+1≤s then (m+2-q) else 0)+
      if q+2≤s then (s-1-q) else 0):=by
    apply Finset.sum_le_sum;intro q _
    split_ifs<;>omega
  _≤∑ q∈Finset.range (min (s+1) (m+2)),_:=
    Finset.sum_le_sum_of_subset_of_nonneg AQ2 (fun _ _ _=>Nat.zero_le _)
lemma GAY {m₁ m₂ s:ℕ} (h:m₁≤m₂):Qc m₁ s≤Qc m₂ s:=by
 induction h with
 | refl=>exact le_rfl
 | @step n _ ih=>
  rw[JrB]
  omega
lemma ShP (m s:ℕ):
  2*Qc (m+1) s≤Qc m s+Qc (m+2) s:=by
 have h1:=JrB m s
 have h2:=JrB (m+1) s
 have h3:=ShN m s
 rw[show m+2=(m+1)+1 from rfl,h2,h1]
 omega
theorem JrA (d m s K0 k:ℕ) (hK0:1≤K0) (hk:K0≤k):
  A1f d m s k≤
   A1f d m s K0+(A1f d m s K0-A1f d m s (K0-1))*((k-K0:ℕ):ℚ):=by
 have K6:∀ j:ℕ,
   (Qc (m-j) (s-d):ℤ)-(Qc (m-(j+1)) (s-d):ℤ)≥
   (Qc (m-(j+1)) (s-d):ℤ)-(Qc (m-(j+2)) (s-d):ℤ):=by
  intro j
  by_cases hj:j+2≤m
  ·have h1:m-(j+1)=(m-(j+2))+1:=by omega
   have h2:m-j=(m-(j+2))+2:=by omega
   rw[h1,h2]
   have O2:=ShP (m-(j+2)) (s-d)
   omega
  ·by_cases hj1:j+1≤m
   ·have h0:m-(j+2)=0:=by omega
    have h1:m-(j+1)=0:=by omega
    have h2:m-j=1:=by omega
    rw[h0,h1,h2]
    have Fr6:Qc 0 (s-d)≤Qc 1 (s-d):=GAY (by omega)
    omega
   ·have h0:m-(j+2)=0:=by omega
    have h1:m-(j+1)=0:=by omega
    have h2:m-j=0:=by omega
    rw[h0,h1,h2]
 have Lg:∀ t:ℕ,
   (Qc (m-(K0+t)) (s-d):ℤ)-(Qc (m-(K0+t+1)) (s-d):ℤ)≤
   (Qc (m-(K0-1)) (s-d):ℤ)-(Qc (m-K0) (s-d):ℤ):=by
  intro t
  induction t with
  | zero=>
   have hK:K0=(K0-1)+1:=by omega
   have hK1:K0+1=(K0-1)+2:=by omega
   simpa only [Nat.add_zero,← hK,← hK1] using K6 (K0-1)
  | succ t ih=>
   have h1:=K6 (K0+t)
   have h2:K0+(t+1)=K0+t+1:=by omega
   have h3:K0+t+1+1=K0+t+2:=by omega
   rw[h2,h3];omega
 have N2:∀ t:ℕ,
   (Qc (m-K0) (s-d):ℤ)-(Qc (m-(K0+t)) (s-d):ℤ)≤
   (t:ℤ)*((Qc (m-(K0-1)) (s-d):ℤ)-(Qc (m-K0) (s-d):ℤ)):=by
  intro t
  induction t with
  | zero=>simp
  | succ t ih=>
   have hs:=Lg t
   have h1:K0+(t+1)=K0+t+1:=by omega
   rw[h1];push_cast;linarith
 have GcO:K0+(k-K0)=k:=by omega
 have hZ:=N2 (k-K0)
 rw[GcO] at hZ
 have hQ:((Qc (m-K0) (s-d):ℚ)-(Qc (m-k) (s-d):ℚ))≤
   ((k-K0:ℕ):ℚ)*((Qc (m-(K0-1)) (s-d):ℚ)-(Qc (m-K0) (s-d):ℚ)):=by
  exact_mod_cast hZ
 unfold A1f
 by_cases hm0:m=0
 ·subst hm0;simp
 ·have MN:Qc (m-k) (s-d)≤Qc m s:=
   (GAY (Nat.sub_le m k)).trans (G3v (Nat.sub_le s d))
  have M8:Qc (m-K0) (s-d)≤Qc m s:=
   (GAY (Nat.sub_le m K0)).trans (G3v (Nat.sub_le s d))
  have Lo:Qc (m-(K0-1)) (s-d)≤Qc m s:=
   (GAY (Nat.sub_le m (K0-1))).trans (G3v (Nat.sub_le s d))
  rw[Nat.cast_sub MN,Nat.cast_sub M8,Nat.cast_sub Lo]
  have hm2:(0:ℚ)<(m:ℚ)*(m:ℚ):=by
   have:(0:ℚ)<(m:ℚ):=by exact_mod_cast Nat.pos_of_ne_zero hm0
   positivity
  rw[show (((Qc m s:ℚ)-(Qc (m-K0) (s-d):ℚ))/((m:ℚ)*(m:ℚ))+
    (((Qc m s:ℚ)-(Qc (m-K0) (s-d):ℚ))/((m:ℚ)*(m:ℚ)) -
     ((Qc m s:ℚ)-(Qc (m-(K0-1)) (s-d):ℚ))/((m:ℚ)*(m:ℚ)))*
    ((k-K0:ℕ):ℚ))=
    (((Qc m s:ℚ)-(Qc (m-K0) (s-d):ℚ))+
     ((Qc (m-(K0-1)) (s-d):ℚ)-(Qc (m-K0) (s-d):ℚ))*((k-K0:ℕ):ℚ))/
    ((m:ℚ)*(m:ℚ)) by ring]
  exact div_le_div_of_nonneg_right (by linarith) hm2.le
theorem IEl (df mf dg mg:ℕ) (Ln:0<df) (DaW:0<dg)
  (hmf:2*df≤mf):
  uk7 df mf dg mg 2=dg*mf+df*mg-2*df*dg:=by
 have hdf:df≠0:=Nat.ne_of_gt Ln
 have hdg:dg≠0:=Nat.ne_of_gt DaW
 unfold uk7
 simp only[hdf,hdg,↓reduceIte]
 suffices DS1:((u3n df mf dg mg 2).take (df*dg)).sum=2*df*dg by
  rw[DS1]
 set L:=u3n df mf dg mg 2
 have C7T:L.Perm ((List.range df).flatMap (fun i=>List.replicate dg (Ba3 mf 2 i))++
   (List.range dg).flatMap (fun j=>List.replicate df (Ba3 mg 2 j))):=
  List.mergeSort_perm _ _
 have LL:∀ x∈L,x≤2:=by
  intro x hx
  have hx':=C7T.subset hx
  simp only[List.mem_append,List.mem_flatMap,List.mem_range,List.mem_replicate] at hx'
  rcases hx' with ⟨i,_,_,rfl⟩ | ⟨j,_,_,rfl⟩<;>(unfold Ba3;omega)
 have L5:(List.range df).flatMap (fun i=>List.replicate dg (Ba3 mf 2 i))=
   List.replicate (df*dg) 2:=by
  have A96:∀ i∈List.range df,List.replicate dg (Ba3 mf 2 i)=List.replicate dg 2:=by
   intro i hi
   have hi':i<df:=List.mem_range.mp hi
   congr 1;unfold Ba3;omega
  rw[List.flatMap_congr A96]
  have Hr7:∀ n:ℕ,(List.range n).flatMap (fun _=>List.replicate dg 2)=List.replicate (n*dg) 2:=by
   intro n
   induction n with
   | zero=>simp
   | succ n ih=>
    rw[List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
     List.append_nil,ih,← List.replicate_add]
    congr 1;ring
  exact Hr7 df
 have Nr:df*dg≤L.length:=by
  rw[C7T.length_eq,List.length_append,L5,List.length_replicate]
  omega
 have LC:(L.take (df*dg)).length=df*dg:=by
  rw[List.length_take];omega
 have hup:(L.take (df*dg)).sum≤2*df*dg:=by
  have A3f:∀ x∈L.take (df*dg),x≤2:=fun x hx=>LL x (List.mem_of_mem_take hx)
  have Iia:∀ (l:List ℕ),(∀ x∈l,x≤2)→l.sum≤2*l.length:=by
   intro l hl
   induction l with
   | nil=>simp
   | cons a t ih=>
    simp only[List.sum_cons,List.length_cons]
    have ha:a≤2:=hl a (by simp)
    have ht:t.sum≤2*t.length:=ih (fun x hx=>hl x (by simp[hx]))
    omega
  have:=Iia (L.take (df*dg)) A3f
  rw[LC] at this;linarith
 have AQ2:(List.replicate (df*dg) 2).Sublist
   ((List.range df).flatMap (fun i=>List.replicate dg (Ba3 mf 2 i))++
    (List.range dg).flatMap (fun j=>List.replicate df (Ba3 mg 2 j))):=by
  rw[L5]
  exact List.sublist_append_left _ _
 have hlo:=M55 AQ2
 rw[List.length_replicate,List.sum_replicate,smul_eq_mul] at hlo
 change df*dg*2≤(L.take (df*dg)).sum at hlo
 linarith
def CMM (n:ℕ):ℕ:=n*(n+1)*(n+2)/6
def GW2 (a b n:ℕ):ℕ:=
 a*b*n+n*(n-1)*(2*n-1)/6-(a+b)*(n*(n-1)/2)
def uun (m s:ℕ):ℕ:=
 let n0:=min (s+1) m
 let n1:=min s m
 let n2:=min (s-1) m
 (CMM m-CMM (m-n0))+(CMM m-CMM (m-n1))+GW2 (s-1) m n2
lemma Jrv (n:ℕ):2∣n*(n+1):=by
 obtain ⟨k,hk⟩:=Nat.even_mul_succ_self n
 exact ⟨k,by omega⟩
lemma SmR (n:ℕ):6∣n*(n+1)*(n+2):=by
 induction n with
 | zero=>exact ⟨0,rfl⟩
 | succ n ih=>
  obtain ⟨a,ha⟩:=ih
  obtain ⟨b,hb⟩:=Jrv (n+1)
  refine ⟨a+b,?_⟩
  have h1:(n+1)*(n+2)*(n+3)=n*(n+1)*(n+2)+3*((n+1)*(n+2)):=by ring
  linarith
lemma IDq (n:ℕ):6*CMM n=n*(n+1)*(n+2):=
 Nat.mul_div_cancel' (SmR n)
lemma M53 {a b:ℕ} (h:a≤b):CMM a≤CMM b:=by
 have ha:=IDq a
 have hb:=IDq b
 have hle:a*(a+1)*(a+2)≤b*(b+1)*(b+2):=
  Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)
 omega
lemma S1V (n:ℕ):CMM (n+1)=CMM n+(n+1)*(n+2)/2:=by
 have h1:=IDq n
 have h2:6*CMM (n+1)=(n+1)*(n+2)*(n+3):=by
  simpa [add_assoc] using IDq (n+1)
 have h3:2*((n+1)*(n+2)/2)=(n+1)*(n+2):=by
  simpa [add_assoc] using Nat.mul_div_cancel' (Jrv (n+1))
 have hid:(n+1)*(n+2)*(n+3)=n*(n+1)*(n+2)+3*((n+1)*(n+2)):=by ring
 linarith
lemma M58 (m n:ℕ) (hn:n≤m):
  (∑ q∈Finset.range n,(m-q)*(m-q+1)/2)=CMM m-CMM (m-n):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,ih (by omega)]
  have A96:m-n=(m-(n+1))+1:=by omega
  have LXT:m-(n+1)+2=m-n+1:=by omega
  have hst:CMM (m-n)=CMM (m-(n+1))+(m-n)*(m-n+1)/2:=by
   have h0:=S1V (m-(n+1))
   rwa [← A96,LXT] at h0
  have Nz:CMM (m-n)≤CMM m:=M53 (by omega)
  have O0:CMM (m-(n+1))≤CMM m:=M53 (by omega)
  omega
lemma M5M (n:ℕ):6∣n*(n-1)*(2*n-1):=by
 induction n with
 | zero=>exact ⟨0,rfl⟩
 | succ n ih=>
  cases n with
  | zero=>exact ⟨0,rfl⟩
  | succ k=>
   obtain ⟨a,ha⟩:=ih
   refine ⟨a+(k+1)*(k+1),?_⟩
   have h2a:2*(k+2)-1=2*k+3:=by omega
   have h2b:2*(k+1)-1=2*k+1:=by omega
   simp only[Nat.add_sub_cancel] at ha ⊢
   rw[h2a]
   rw[h2b] at ha
   have hid:(k+2)*(k+1)*(2*k+3)=(k+1)*k*(2*k+1)+6*((k+1)*(k+1)):=by ring
   linarith
lemma M6l (n:ℕ):2∣n*(n-1):=by
 cases n with
 | zero=>exact ⟨0,rfl⟩
 | succ k=>
  simp only[Nat.add_sub_cancel]
  rw[mul_comm]
  exact Jrv k
lemma S0h (a b n:ℕ) (ha:n≤a) (hb:n≤b):
  (∑ q∈Finset.range n,(a-q)*(b-q))=GW2 a b n:=by
 have hZ:((∑ q∈Finset.range n,(a-q)*(b-q):ℕ):ℤ)=
   ((a*b*n+n*(n-1)*(2*n-1)/6:ℕ):ℤ) -
   (((a+b)*(n*(n-1)/2):ℕ):ℤ):=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[Finset.sum_range_succ,Nat.cast_add,ih (by omega) (by omega)]
   have FRx:6*(n*(n-1)*(2*n-1)/6)=n*(n-1)*(2*n-1):=
    Nat.mul_div_cancel' (M5M n)
   have DeV:6*((n+1)*n*(2*(n+1)-1)/6)=(n+1)*n*(2*(n+1)-1):=by
    simpa only [Nat.add_sub_cancel] using Nat.mul_div_cancel' (M5M (n+1))
   have Hek:2*(n*(n-1)/2)=n*(n-1):=Nat.mul_div_cancel' (M6l n)
   have IuO:2*((n+1)*n/2)=(n+1)*n:=by
    simpa only [Nat.add_sub_cancel] using Nat.mul_div_cancel' (M6l (n+1))
   have LR:(n+1)*n*(2*(n+1)-1)/6=n*(n-1)*(2*n-1)/6+n*n:=by
    cases n with
    | zero=>simp
    | succ k=>
     have h2a:2*(k+2)-1=2*k+3:=by omega
     have h2b:2*(k+1)-1=2*k+1:=by omega
     simp only[Nat.add_sub_cancel] at FRx DeV ⊢
     rw[h2a] at DeV ⊢
     rw[h2b] at FRx ⊢
     have hid:(k+2)*(k+1)*(2*k+3)=(k+1)*k*(2*k+1)+6*((k+1)*(k+1)):=by ring
     linarith only[FRx,DeV,hid]
   have L8:(n+1)*n/2=n*(n-1)/2+n:=by
    cases n with
    | zero=>simp
    | succ k=>
     have hid:(k+2)*(k+1)=(k+1)*k+2*(k+1):=by ring
     simp only[Nat.add_sub_cancel] at Hek IuO ⊢
     linarith only[Hek,IuO,hid]
   simp only[Nat.add_sub_cancel]
   rw[LR,L8,
    show (((a-n)*(b-n):ℕ):ℤ)=((a:ℤ)-(n:ℤ))*((b:ℤ)-(n:ℤ)) by
     rw[Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]]
   push_cast;ring
 have hle:(a+b)*(n*(n-1)/2)≤a*b*n+n*(n-1)*(2*n-1)/6:=by
  have hnn:(0:ℤ)≤((∑ q∈Finset.range n,(a-q)*(b-q):ℕ):ℤ):=Nat.cast_nonneg _
  rw[hZ] at hnn
  exact_mod_cast sub_nonneg.mp hnn
 unfold GW2
 have hZ':((∑ q∈Finset.range n,(a-q)*(b-q):ℕ):ℤ)=
   ((a*b*n+n*(n-1)*(2*n-1)/6-(a+b)*(n*(n-1)/2):ℕ):ℤ):=by
  rw[Nat.cast_sub hle];exact hZ
 exact_mod_cast hZ'
theorem u8M (m s:ℕ):uun m s=Qc m s:=by
 unfold uun Qc
 simp only[Finset.sum_add_distrib]
 have h1:(∑ q∈Finset.range (min (s+1) m),(m-q)*(m-q+1)/2)=
   CMM m-CMM (m-min (s+1) m):=M58 m (min (s+1) m) (min_le_right _ _)
 have h2:(∑ q∈Finset.range (min (s+1) m),
   if q+1≤s then (m-q)*(m-q+1)/2 else 0)=
   CMM m-CMM (m-min s m):=by
  have AQ2:Finset.range (min s m) ⊆ Finset.range (min (s+1) m):=
   Finset.range_mono (min_le_min_right m (Nat.le_succ s))
  rw[← Finset.sum_subset AQ2]
  ·rw[← M58 m (min s m) (min_le_right _ _)]
   apply Finset.sum_congr rfl;intro q hq
   have hql:q<min s m:=Finset.mem_range.mp hq
   rw[if_pos (by omega)]
  ·intro q hq hnot
   have hql:q<min (s+1) m:=Finset.mem_range.mp hq
   have hge:min s m≤q:=by by_contra hlt;exact hnot (Finset.mem_range.mpr (by omega))
   rw[if_neg (by omega)]
 have h3:(∑ q∈Finset.range (min (s+1) m),
   if q+2≤s then (s-1-q)*(m-q) else 0)=
   GW2 (s-1) m (min (s-1) m):=by
  have AQ2:Finset.range (min (s-1) m) ⊆ Finset.range (min (s+1) m):=
   Finset.range_mono (min_le_min_right m (by omega))
  rw[← Finset.sum_subset AQ2]
  ·rw[← S0h (s-1) m (min (s-1) m) (min_le_left _ _) (min_le_right _ _)]
   apply Finset.sum_congr rfl;intro q hq
   have hql:q<min (s-1) m:=Finset.mem_range.mp hq
   rw[if_pos (by omega)]
  ·intro q hq hnot
   have hql:q<min (s+1) m:=Finset.mem_range.mp hq
   have hge:min (s-1) m≤q:=by by_contra hlt;exact hnot (Finset.mem_range.mpr (by omega))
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
 if m==0 then 0 else (uun m s:ℤ)-(uun (m-k) (s-d):ℤ)
lemma Jq9 (d m s k:ℕ) (hm:0<m):
  (ujd d m s k:ℚ)/((m:ℚ)*(m:ℚ))=A1f d m s k:=by
 have BZW:(m==0)=false:=by simp[Nat.ne_of_gt hm]
 have hle:Qc (m-k) (s-d)≤Qc m s:=
  (GAY (Nat.sub_le m k)).trans (G3v (Nat.sub_le s d))
 unfold ujd A1f
 simp only[BZW,Bool.false_eq_true,↓reduceIte,u8M,Int.cast_sub,Int.cast_natCast,Nat.cast_sub hle]
def utt (df mf dg mg:ℕ):ℕ:=
 if df==0 then dg*mf
 else if dg==0 then df*mg
 else
  let k:=df*dg
  let c2:=dg*min df (mf/2)+df*min dg (mg/2)
  let c1:=(if mf % 2==1 && mf/2<df then dg else 0)+
       (if mg % 2==1 && mg/2<dg then df else 0)
  let t2:=min k c2
  let t1:=min (k-t2) c1
  dg*mf+df*mg-(2*t2+t1)
lemma Syy (m i:ℕ):
  Ba3 m 2 i=if i<m/2 then 2 else if i=m/2∧m % 2=1 then 1 else 0:=by
 unfold Ba3;split_ifs<;>omega
lemma MxY (d m r:ℕ):
  let L:=(List.range d).flatMap fun i=>List.replicate r (Ba3 m 2 i)
  L.length=d*r∧
  L.count 2=r*min d (m/2)∧
  L.count 1=(if m % 2=1∧m/2<d then r else 0)∧
  (∀ a,a≠0→a≠1→a≠2→L.count a=0):=by
 induction d with
 | zero=>simp
 | succ d ih=>
  rcases ih with ⟨hlen,hc2,hc1,hco⟩
  simp only[List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
   List.append_nil,List.length_append,List.length_replicate,List.count_append,
   List.count_replicate]
  rw[hlen,hc2,hc1]
  have hsg:=Syy m d
  refine ⟨by ring,?_,?_,?_⟩
  ·rw[hsg]
   by_cases hlt:d<m/2
   ·simp only[hlt,↓reduceIte,beq_self_eq_true]
    rw[show min (d+1) (m/2)=min d (m/2)+1 by
     rw[Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]]
    ring
   ·have AVb:min (d+1) (m/2)=min d (m/2):=by
     rw[Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
    rw[AVb]
    by_cases heq:d=m/2∧m % 2=1
    ·simp[hlt,heq]
    ·simp[hlt,heq]
  ·rw[hsg]
   by_cases hlt:d<m/2
   ·have h1:¬ (m % 2=1∧m/2<d):=by omega
    have h2:¬ (m % 2=1∧m/2≤d):=by omega
    simp[hlt,h1,h2]
   ·by_cases heq:d=m/2∧m % 2=1
    ·have h1:¬ (m % 2=1∧m/2<d):=by omega
     have h2:m % 2=1∧m/2≤d:=by omega
     simp[hlt,heq,h1,h2]
    ·have N1:(m % 2=1∧m/2≤d)↔(m % 2=1∧m/2<d):=by omega
     simp[hlt,heq,N1]
  ·intro a ha0 ha1 ha2
   rw[hco a ha0 ha1 ha2,zero_add,hsg]
   have h0:(0==a)=false:=beq_false_of_ne (Ne.symm ha0)
   have h1:(1==a)=false:=beq_false_of_ne (Ne.symm ha1)
   have h2:(2==a)=false:=beq_false_of_ne (Ne.symm ha2)
   by_cases hlt:d<m/2
   ·simp[hlt,h2]
   ·by_cases heq:d=m/2∧m % 2=1
    ·simp[hlt,heq,h1]
    ·simp[hlt,heq,h0]
theorem FWn (df mf dg mg:ℕ):
  utt df mf dg mg=uk7 df mf dg mg 2:=by
 unfold utt uk7
 by_cases hdf:df=0
 ·subst hdf;simp
 by_cases hdg:dg=0
 ·subst hdg;simp[hdf]
 have MT:(df==0)=false:=beq_false_of_ne hdf
 have MZ:(dg==0)=false:=beq_false_of_ne hdg
 simp only[MT,MZ,Bool.false_eq_true,↓reduceIte,hdf,hdg]
 congr 1
 unfold u3n
 set gf:=(List.range df).flatMap fun i=>List.replicate dg (Ba3 mf 2 i)
 set gg:=(List.range dg).flatMap fun j=>List.replicate df (Ba3 mg 2 j)
 set c2:=dg*min df (mf/2)+df*min dg (mg/2)
 set c1:=(if mf % 2==1 && mf/2<df then dg else 0)+
      (if mg % 2==1 && mg/2<dg then df else 0)
 set c0:=(gf++gg).count 0
 set S:=List.replicate c2 2++List.replicate c1 1++List.replicate c0 0
 have K5:=MxY df mf dg
 have hgg:=MxY dg mg df
 have Mo:gf.count 2=dg*min df (mf/2):=K5.2.1
 have Md:gf.count 1=(if mf % 2=1∧mf/2<df then dg else 0):=K5.2.2.1
 have Mp:∀ a,a≠0→a≠1→a≠2→gf.count a=0:=K5.2.2.2
 have Mx:gg.count 2=df*min dg (mg/2):=hgg.2.1
 have Mr:gg.count 1=(if mg % 2=1∧mg/2<dg then df else 0):=hgg.2.2.1
 have N0:∀ a,a≠0→a≠1→a≠2→gg.count a=0:=hgg.2.2.2
 have Lx:c1=(if mf % 2=1∧mf/2<df then dg else 0)+
   (if mg % 2=1∧mg/2<dg then df else 0):=by
  dsimp[c1];simp only[Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
 have L9:(gf++gg).Perm S:=by
  rw[List.perm_iff_count]
  intro a
  simp only[S,List.count_append,List.count_replicate]
  by_cases ha0:a=0
  ·subst ha0;simp[c0,List.count_append]
  by_cases ha1:a=1
  ·subst ha1;simp[Md,Mr,Lx]
  by_cases ha2:a=2
  ·subst ha2;simp[Mo,Mx,c2]
  ·simp[Mp a ha0 ha1 ha2,N0 a ha0 ha1 ha2,Ne.symm ha0,Ne.symm ha1,Ne.symm ha2]
 have M9:S.Pairwise (·≥·):=by
  dsimp only[S]
  rw[List.pairwise_append,List.pairwise_append]
  refine ⟨⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
       List.pairwise_replicate.mpr (Or.inr le_rfl),
       fun x hx y hy=>by rw[(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2];omega⟩,
      List.pairwise_replicate.mpr (Or.inr le_rfl),
      fun x hx y hy=>by
       rw[(List.mem_replicate.mp hy).2]
       rcases List.mem_append.mp hx with h | h
       ·rw[(List.mem_replicate.mp h).2];omega
       ·rw[(List.mem_replicate.mp h).2];omega⟩
 have LP:(gf++gg).mergeSort (·≥·)=S:=
  ((List.mergeSort_perm (gf++gg) (·≥·)).trans L9).eq_of_pairwise
   (fun a b _ _ h1 h2=>le_antisymm h2 h1)
   (List.pairwise_mergeSort' (·≥·) (gf++gg)) M9
 rw[LP]
 dsimp only[S]
 rw[List.append_assoc,List.take_append,List.take_replicate,List.length_replicate,
   List.take_append,List.take_replicate,List.length_replicate,List.take_replicate,
   List.sum_append,List.sum_append,List.sum_replicate,List.sum_replicate,List.sum_replicate]
 simp only[smul_eq_mul,mul_zero,add_zero,mul_one]
 have AQ2:df*dg-c2=df*dg-min (df*dg) c2:=by omega
 rw[AQ2];ring
def utu (d0 d1 k:ℕ):ℕ:=
 if k==0 then 0
 else
  let dp:=max d0 (d1+1)
  let dg:=d1/2
  if dg==0 then 0
  else
   let N8:=utt dp (4*k+2) dg (2*k-1)-2*dg
   let N9:=ug0 d0 (2*k-1) d1 (2*k-1)+(dp-d0)*(2*k-1-d1)
   max N8 N9
def JrM (d1 k:ℕ):ℕ:=
 ((List.range (d1+2)).map (fun d0=>utu d0 d1 k)).foldl Nat.min (utu 0 d1 k)
def upu (d1 ApO k:ℕ):ℕ:=
 if ApO==d1+1 then JrM d1 k else utu ApO d1 k
lemma M4K (d0 d1 k:ℕ) (hd1:2≤d1) (hk:max d0 (d1+1)+3≤k):
  utu d0 d1 k=
   max (d1/2*(4*k+2)+max d0 (d1+1)*(2*k-1)-2*max d0 (d1+1)*(d1/2)-2*(d1/2))
    ((d1+max d0 (d1+1))*(2*k-1)-max d0 (d1+1)*d1):=by
 set dp:=max d0 (d1+1)
 set dg:=d1/2
 have M5:d1+1≤dp:=le_max_right _ _
 have L7:d0≤dp:=le_max_left _ _
 have Kj:2*dp+5≤2*k-1:=by omega
 have hk0:(k==0)=false:=by simp;omega
 have EMw:(d1/2==0)=false:=by simp;omega
 unfold utu
 simp only[hk0,Bool.false_eq_true,↓reduceIte,EMw,FWn]
 change max (uk7 dp (4*k+2) dg (2*k-1) 2-2*dg)
   (ug0 d0 (2*k-1) d1 (2*k-1)+(dp-d0)*(2*k-1-d1))=
  max (dg*(4*k+2)+dp*(2*k-1)-2*dp*dg-2*dg)
   ((d1+dp)*(2*k-1)-dp*d1)
 have C9k:uk7 dp (4*k+2) dg (2*k-1) 2=
   dg*(4*k+2)+dp*(2*k-1)-2*dp*dg:=
  IEl dp (4*k+2) dg (2*k-1) (by omega) (by dsimp[dg];omega) (by omega)
 have N5:ug0 d0 (2*k-1) d1 (2*k-1)+(dp-d0)*(2*k-1-d1)=
   (d1+dp)*(2*k-1)-dp*d1:=by
  unfold ug0
  by_cases hd0:d0=0
  ·subst hd0
   have hdp:dp=d1+1:=by dsimp[dp];omega
   simp only[↓reduceIte,Nat.sub_zero]
   have h1:d1≤2*k-1:=by omega
   have K4:dp*d1≤(d1+dp)*(2*k-1):=Nat.mul_le_mul (Nat.le_add_left dp d1) h1
   zify [h1,K4]
   ring
  ·have FKG:d1≠0:=by omega
   simp only[hd0,FKG,↓reduceIte]
   have h0a:d0-(2*k-1)=0:=by omega
   have h1a:d1-(2*k-1)=0:=by omega
   rw[h0a,h1a,Nat.zero_mul,Nat.add_zero]
   have K3:d1≤2*k-1:=by omega
   have EZw:d0*d1≤d1*(2*k-1)+d0*(2*k-1):=
    (Nat.mul_le_mul_left d0 K3).trans (Nat.le_add_left _ _)
   have K4:dp*d1≤(d1+dp)*(2*k-1):=Nat.mul_le_mul (Nat.le_add_left dp d1) K3
   zify [EZw,L7,K3,K4]
   ring
 rw[C9k,N5]
lemma JrN (d0 d1 k:ℕ) (hd1:2≤d1) (hk:max d0 (d1+1)+3≤k):
  utu d0 d1 (max d0 (d1+1)+3)+2*(d1+max d0 (d1+1))*(k-(max d0 (d1+1)+3))≤
   utu d0 d1 k:=by
 set dp:=max d0 (d1+1)
 set K0:=dp+3
 set dg:=d1/2
 have M5:d1+1≤dp:=le_max_right _ _
 have Nt:K0=dp+3:=rfl
 change utu d0 d1 K0+2*(d1+dp)*(k-K0)≤utu d0 d1 k
 have K8:2*dp+5≤2*K0-1:=by omega
 have Kj:2*dp+5≤2*k-1:=by omega
 rw[M4K d0 d1 K0 hd1 le_rfl,M4K d0 d1 k hd1 hk]
 have I7x:2*dg≤d1:=Nat.mul_div_le d1 2
 have DaW:1≤dg:=by dsimp[dg];omega
 have K7:∀ m,2*dp+5≤2*m-1→
   2*dp*dg≤dg*(4*m+2)+dp*(2*m-1)∧2*dg≤dg*(4*m+2)+dp*(2*m-1)-2*dp*dg:=by
  intro m hm
  have h2m:2*dp+2≤4*m+2:=by omega
  have h2a:2*dp*dg+2*dg≤dg*(4*m+2):=by
   have:=Nat.mul_le_mul_left dg h2m
   linarith only[this]
  exact ⟨by omega,by omega⟩
 have B6h:dp*d1≤(d1+dp)*(2*K0-1):=Nat.mul_le_mul (Nat.le_add_left dp d1) (by omega)
 have CfE:dp*d1≤(d1+dp)*(2*k-1):=Nat.mul_le_mul (Nat.le_add_left dp d1) (by omega)
 have Ild:K0≤k:=hk
 have Lq:((d1+dp)*(2*K0-1)-dp*d1)+2*(d1+dp)*(k-K0)=(d1+dp)*(2*k-1)-dp*d1:=by
  zify [B6h,CfE,Ild,show 1≤2*K0 by omega,show 1≤2*k by omega];ring
 by_cases Dbn:2*dg=d1
 ·have K9:∀ m,2*dp+5≤2*m-1→
    dg*(4*m+2)+dp*(2*m-1)-2*dp*dg-2*dg=(d1+dp)*(2*m-1)-dp*d1+d1:=by
   intro m hm
   have h1:dp*d1≤(d1+dp)*(2*m-1):=Nat.mul_le_mul (Nat.le_add_left dp d1) (by omega)
   obtain ⟨h2,h3⟩:=K7 m hm
   zify [h1,h2,h3,show 1≤2*m by omega]
   rw [← Dbn];push_cast;ring
  rw [K9 K0 K8,K9 k Kj,
      Nat.max_eq_left (Nat.le_add_right _ _),Nat.max_eq_left (Nat.le_add_right _ _)]
  omega
 ·have A1z:d1=2*dg+1:=by omega
  have N4:dg*(4*K0+2)+dp*(2*K0-1)-2*dp*dg-2*dg≤(d1+dp)*(2*K0-1)-dp*d1:=by
   obtain ⟨h2,h3⟩:=K7 K0 K8
   zify [B6h,h2,h3,show 1≤2*K0 by omega]
   have I8E:(d1:ℤ)=2*(dg:ℤ)+1:=by exact_mod_cast A1z
   have hbound:(2*(dg:ℤ)+dp+1)≤2*(K0:ℤ):=by omega
   rw [I8E];linarith only[hbound]
  rw[Nat.max_eq_right N4]
  exact le_trans (le_of_eq Lq) (le_max_right _ _)
lemma SjY (d1 ApO k:ℕ) (hd1:2≤d1) (hk:max ApO (d1+1)+3≤k):
  upu d1 ApO (max ApO (d1+1)+3)+
   2*(d1+max ApO (d1+1))*(k-(max ApO (d1+1)+3))≤
   upu d1 ApO k:=by
 unfold upu
 by_cases heq:ApO=d1+1
 ·subst heq
  simp only[beq_self_eq_true,↓reduceIte]
  unfold JrM
  have LI:∀ (f g:ℕ→ℕ) (c:ℕ) (l:List ℕ) (a b:ℕ),
    a+c≤b→(∀ x∈l,f x+c≤g x)→
    (l.map f).foldl Nat.min a+c≤(l.map g).foldl Nat.min b:=by
   intro f g c l
   induction l with
   | nil=>intro a b hab _;simpa using hab
   | cons x xs ih=>
    intro a b hab hfg
    simp only[List.map_cons,List.foldl_cons]
    apply ih
    ·have hx:=hfg x (by simp)
     change min a (f x)+c≤min b (g x)
     omega
    ·intro y hy;exact hfg y (by simp[hy])
  have HaC:max (d1+1) (d1+1)=d1+1:=max_self _
  apply LI
  ·have h0:=JrN 0 d1 k hd1 (by omega)
   have hm0:max 0 (d1+1)=d1+1:=by omega
   rw[hm0] at h0;rw[HaC];exact h0
  ·intro d0 hd0
   have FHu:d0<d1+2:=List.mem_range.mp hd0
   have hmd:max d0 (d1+1)=d1+1:=by omega
   have h0:=JrN d0 d1 k hd1 (by omega)
   rw[hmd] at h0;rw[HaC];exact h0
 ·have UA:(ApO==d1+1)=false:=beq_false_of_ne heq
  simp only[UA,Bool.false_eq_true,↓reduceIte]
  exact JrN ApO d1 k hd1 hk
structure DEz where
 d1:ℕ
 ApO:ℕ
 AP8:ℕ
 ANo:ℕ
 AIs:ℕ
 AGM:ℕ
 m:ℕ
 s:ℕ
 ua:ℕ
 vf1:ℕ
 Bge:ℕ
 BRQ:ℕ
 vx:ℕ
 Arw:ℤ
 Agy:ℕ
 AYm:ℕ
 FzO:AQc
 IiO:Bool
 ELx:AQc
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
structure BQm where
 d1:ℕ
 d2:ℕ
 AP8:ℕ
 ANo:ℕ
 AIs:ℕ
 AGM:ℕ
 m:ℕ
 s:ℕ
 ua:ℕ
 vf1:ℕ
 vf2:ℕ
 Bge:ℕ
 C2m:ℕ
 BRQ:ℕ
 vx:ℕ
 Arw:ℤ
 Agy:ℕ
 AYm:ℕ
 Kw:AQc
 deriving Repr
def uja (mode dg ABL k rr:ℕ):ℕ:=
 if k==0 then 0
 else if mode==3 then
  let Lw:=ABL/2
  let Ls:=dg/2
  let evalRq (rq:ℕ):ℕ:=
   let rre:=rr-rq
   let vk:=(2*utt Lw (2*k+2) Ls rre-2*dg)+ABL*rq
   let vp0:=ug0 0 (2*k-2) dg rre+ABL*(rre-dg)
   let vp:=((List.range (ABL+1)).map (fun d0=>
    ug0 d0 (2*k-2) dg rre+(ABL-d0)*(rre-dg))).foldl Nat.min vp0+ABL*rq
   max vk vp
  ((List.range (rr+1)).filter (fun rq=>(rr-rq) % 2==0)).foldl
   (fun acc rq=>Nat.min acc (evalRq rq)) (evalRq rr)
 else if mode==1 || mode==2 then
  let vk:=utt ABL (4*k+4) (dg/2) rr-2*dg
  let vp0:=ug0 0 (2*k-2) dg rr+ABL*(rr-dg)
  let vp:=((List.range (ABL+1)).map (fun d0=>
   ug0 d0 (2*k-2) dg rr+(ABL-d0)*(rr-dg))).foldl Nat.min vp0
  max vk vp
 else
  utt ABL (4*k+4) (dg/2) rr-2*dg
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
lemma JiC (mode dg ABL k rr:ℕ)
  (DaW:0<dg) (EHQ:0<ABL)
  (DaB:2*(dg/2)=dg) (HUi:mode=3→2*(ABL/2)=ABL)
  (hk:ABL+3≤k):
  uja mode dg ABL k rr=2*dg*k+ABL*rr-ABL*dg:=by
 have hk0:(k==0)=false:=by simp;omega
 have hg:0<dg/2:=by omega
 have hq:ABL+4≤2*k-2:=by omega
 have hp:∀ (rre:ℕ),
   ((List.range (ABL+1)).map (fun d0=>
    ug0 d0 (2*k-2) dg rre+(ABL-d0)*(rre-dg))).foldl Nat.min
     (ug0 0 (2*k-2) dg rre+ABL*(rre-dg))≤
   2*dg*k+ABL*rre-ABL*dg:=by
  intro rre
  have hf:∀ (l:List ℕ) (init x:ℕ),x∈l→l.foldl Nat.min init≤x:=by
   intro l
   induction l with
   | nil=>intro _ _ hx;cases hx
   | cons a t ih=>
    intro init x hx
    simp only[List.foldl_cons,List.mem_cons] at hx ⊢
    rcases hx with rfl | ht
    ·have hle:∀ (l':List ℕ) (z:ℕ),l'.foldl Nat.min z≤z:=by
      intro l';induction l' with
      | nil=>intro _;exact le_rfl
      | cons b bs ih'=>intro z;simp only[List.foldl_cons];exact (ih' _).trans (Nat.min_le_left _ _)
     exact (hle t _).trans (Nat.min_le_right _ _)
    ·exact ih _ x ht
  have hm:ug0 ABL (2*k-2) dg rre+(ABL-ABL)*(rre-dg)∈
    (List.range (ABL+1)).map (fun d0=>
     ug0 d0 (2*k-2) dg rre+(ABL-d0)*(rre-dg)):=
   List.mem_map.mpr ⟨ABL,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩
  refine (hf _ _ _ hm).trans ?_
  simp only[Nat.sub_self,Nat.zero_mul,Nat.add_zero]
  unfold ug0
  have Mc:ABL≠0:=by omega
  have EMw:dg≠0:=by omega
  simp only[Mc,EMw,↓reduceIte]
  have h0:ABL-(2*k-2)=0:=by omega
  rw[h0,Nat.zero_mul,Nat.add_zero]
  have h1:ABL*dg≤dg*(2*k-2)+ABL*rre:=by nlinarith only[hq]
  have h2:ABL*dg≤2*dg*k+ABL*rre:=by nlinarith only[hk]
  zify [h1,h2,show 2≤2*k by omega];linarith only[DaW]
 have hv:uk7 ABL (4*k+4) (dg/2) rr 2-2*dg=
   2*dg*k+ABL*rr-ABL*dg:=by
  rw[IEl ABL (4*k+4) (dg/2) rr EHQ hg (by omega)]
  have h1:2*ABL*(dg/2)≤(dg/2)*(4*k+4)+ABL*rr:=by nlinarith only[hk,hg]
  have h2:2*dg≤(dg/2)*(4*k+4)+ABL*rr-2*ABL*(dg/2):=by
   zify [h1];nlinarith only[hk,DaB]
  have h3:ABL*dg≤2*dg*k+ABL*rr:=by nlinarith only[hk]
  zify [h1,h2,h3];nlinarith only[DaB]
 unfold uja
 simp only[hk0,Bool.false_eq_true,↓reduceIte,FWn]
 by_cases hm3:mode=3
 ·subst hm3
  simp only[beq_self_eq_true,↓reduceIte]
  have hd:2*(ABL/2)=ABL:=HUi rfl
  have hh:0<ABL/2:=by omega
  have hw:∀ rq≤rr,
    (2*uk7 (ABL/2) (2*k+2) (dg/2) (rr-rq) 2-2*dg)+ABL*rq=
    2*dg*k+ABL*rr-ABL*dg:=by
   intro rq hrq
   rw[IEl (ABL/2) (2*k+2) (dg/2) (rr-rq)
    hh hg (by omega)]
   have h1:2*(ABL/2)*(dg/2)≤(dg/2)*(2*k+2)+(ABL/2)*(rr-rq):=by nlinarith only[hk,hd,hg]
   have h2:2*dg≤2*((dg/2)*(2*k+2)+(ABL/2)*(rr-rq)-2*(ABL/2)*(dg/2)):=by
    zify [h1];nlinarith only[hk,hd,DaB]
   have h3:ABL*dg≤2*dg*k+ABL*rr:=by nlinarith only[hk]
   zify [h1,h2,h3,hrq];nlinarith only[hd,DaB]
  have he:∀ rq≤rr,
    max ((2*uk7 (ABL/2) (2*k+2) (dg/2) (rr-rq) 2-2*dg)+ABL*rq)
     (((List.range (ABL+1)).map (fun d0=>
      ug0 d0 (2*k-2) dg (rr-rq)+(ABL-d0)*(rr-rq-dg))).foldl Nat.min
       (ug0 0 (2*k-2) dg (rr-rq)+ABL*(rr-rq-dg))+ABL*rq)=
    2*dg*k+ABL*rr-ABL*dg:=by
   intro rq hrq
   rw[hw rq hrq]
   apply Nat.max_eq_left
   have hvp:=hp (rr-rq)
   have h3:ABL*dg≤2*dg*k+ABL*(rr-rq):=by nlinarith only[hk]
   have h4:ABL*dg≤2*dg*k+ABL*rr:=by nlinarith only[hk]
   zify [h3,h4,hrq] at hvp ⊢;linarith only[hvp]
  have hc:∀ (l:List ℕ) (f:ℕ→ℕ) (C:ℕ),
    (∀ x∈l,f x=C)→l.foldl (fun acc x=>Nat.min acc (f x)) C=C:=by
   intro l f C hC
   induction l with
   | nil=>rfl
   | cons a t ih=>
    simp only[List.foldl_cons,hC a (by simp),Nat.min_self]
    exact ih (fun x hx=>hC x (by simp[hx]))
  show ((List.range (rr+1)).filter (fun rq=>(rr-rq) % 2==0)).foldl
   (fun acc rq=>Nat.min acc (max ((2*uk7 (ABL/2) (2*k+2) (dg/2) (rr-rq) 2-2*dg)+ABL*rq)
     (((List.range (ABL+1)).map (fun d0=>
      ug0 d0 (2*k-2) dg (rr-rq)+(ABL-d0)*(rr-rq-dg))).foldl Nat.min
       (ug0 0 (2*k-2) dg (rr-rq)+ABL*(rr-rq-dg))+ABL*rq)))
   (max ((2*uk7 (ABL/2) (2*k+2) (dg/2) (rr-rr) 2-2*dg)+ABL*rr)
     (((List.range (ABL+1)).map (fun d0=>
      ug0 d0 (2*k-2) dg (rr-rr)+(ABL-d0)*(rr-rr-dg))).foldl Nat.min
       (ug0 0 (2*k-2) dg (rr-rr)+ABL*(rr-rr-dg))+ABL*rr))=_
  rw[he rr le_rfl]
  apply hc
  intro rq hrq
  exact he rq (Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hrq).1))
 ·have hb:(mode==3)=false:=beq_false_of_ne hm3
  simp only[hb,Bool.false_eq_true,↓reduceIte]
  split_ifs
  ·rw[hv];exact Nat.max_eq_left (hp rr)
  ·exact hv
structure AX2 where
 d2:ℕ
 dg:ℕ
 d1:ℕ
 APQ:Bool
 AGg:ℕ
 mode:ℕ
 AP8:ℕ
 ANo:ℕ
 AIs:ℕ
 AGM:ℕ
 m:ℕ
 s:ℕ
 ua:ℕ
 vg:ℕ
 vh1:ℕ
 vh2:ℕ
 BGe:ℕ
 BF8:ℕ
 BHF:ℕ
 vrh:ℕ
 AuP:ℕ
 vx:ℕ
 BGd:ℕ
 Arw:ℤ
 Agy:ℕ
 AYm:ℕ
 Kw:AQc
 deriving Repr
noncomputable def GXo (n:ℕ) (p:ℕ→Bool):Bool:=
 Nat.rec true (fun k value=>p k && value) n
lemma MsO (n:ℕ) (p:ℕ→Bool):
  GXo n p=true↔∀ i<n,p i=true:=by
 induction n with
 | zero=>simp[GXo]
 | succ n ih=>
  change (p n && GXo n p)=true↔∀ i<n+1,p i=true
  simp only[Bool.and_eq_true,ih]
  constructor
  ·rintro ⟨hn,hlt⟩ i hi
   rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
   ·exact hlt i h
   ·exact hn
  ·intro h
   exact ⟨h n (Nat.lt_succ_self n),fun i hi=>h i (Nat.lt_succ_of_lt hi)⟩
def FEu (d m s k:ℕ):ℕ:=
 if m==0 then 0 else uun m s-uun (m-k) (s-d)
lemma Sjr (d m s k:ℕ):
  (FEu d m s k:ℤ)=ujd d m s k:=by
 unfold FEu ujd
 by_cases hm:m=0
 ·simp[hm]
 ·have hmb:(m==0)=false:=beq_false_of_ne hm
  simp only[hmb,Bool.false_eq_true,↓reduceIte]
  have hle:uun (m-k) (s-d)≤uun m s:=by
   rw[u8M,u8M]
   exact (GAY (Nat.sub_le m k)).trans (G3v (Nat.sub_le s d))
  exact Nat.cast_sub hle
lemma SR0 (a b:ℕ):
  ((a-b:ℕ):ℤ)=max (0:ℤ) ((a:ℤ)-(b:ℤ)):=by
 by_cases h:b≤a
 ·rw[Nat.cast_sub h,max_eq_right (by omega)]
 ·rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left (by omega)]
lemma SLD (ua vg vh1 vh2 k rr:ℕ) (hrr:rr≤2*k):
  ua-(vg*rr+vh1*(2*k-1-rr)+vh2*(2*k-2-rr))≤
   ua-max (min vg vh1*(2*k-1)) (min vg (vh1+vh2)*(2*k-2)):=by
 have h1:min vg vh1*(2*k-1)≤vg*rr+vh1*(2*k-1-rr):=by
  by_cases hr:rr≤2*k-1
  ·have ACa:rr+(2*k-1-rr)=2*k-1:=by omega
   have ha:min vg vh1*rr≤vg*rr:=Nat.mul_le_mul_right rr (Nat.min_le_left _ _)
   have hb:min vg vh1*(2*k-1-rr)≤vh1*(2*k-1-rr):=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
   conv_lhs=>rw[← ACa,mul_add]
   exact Nat.add_le_add ha hb
  ·have hle:2*k-1≤rr:=by omega
   calc
    min vg vh1*(2*k-1)≤vg*(2*k-1):=Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    _≤vg*rr:=Nat.mul_le_mul_left vg hle
    _≤vg*rr+vh1*(2*k-1-rr):=Nat.le_add_right _ _
 have h2:min vg (vh1+vh2)*(2*k-2)≤vg*rr+vh1*(2*k-1-rr)+vh2*(2*k-2-rr):=by
  have Drq:vg*rr+(vh1+vh2)*(2*k-2-rr)≤
    vg*rr+vh1*(2*k-1-rr)+vh2*(2*k-2-rr):=by
   have AQ2:2*k-2-rr≤2*k-1-rr:=by omega
   have hm:=Nat.mul_le_mul_left vh1 AQ2
   rw[add_mul];omega
  refine le_trans ?_ Drq
  by_cases hr:rr≤2*k-2
  ·have ACa:rr+(2*k-2-rr)=2*k-2:=by omega
   have ha:min vg (vh1+vh2)*rr≤vg*rr:=Nat.mul_le_mul_right rr (Nat.min_le_left _ _)
   have hb:min vg (vh1+vh2)*(2*k-2-rr)≤(vh1+vh2)*(2*k-2-rr):=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
   conv_lhs=>rw[← ACa,mul_add]
   exact Nat.add_le_add ha hb
  ·have hle:2*k-2≤rr:=by omega
   calc
    min vg (vh1+vh2)*(2*k-2)≤vg*(2*k-2):=Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    _≤vg*rr:=Nat.mul_le_mul_left vg hle
    _≤vg*rr+(vh1+vh2)*(2*k-2-rr):=Nat.le_add_right _ _
 have CfF:max (min vg vh1*(2*k-1)) (min vg (vh1+vh2)*(2*k-2))≤
   vg*rr+vh1*(2*k-1-rr)+vh2*(2*k-2-rr):=
  max_le (h1.trans (Nat.le_add_right _ _)) h2
 exact Nat.sub_le_sub_left CfF ua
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
structure TGA where
 AP8:ℕ
 ANo:ℕ
 AIs:ℕ
 AGM:ℕ
 m:ℕ
 s:ℕ
 ua:ℕ
 vq:ℕ
 vg1:ℕ
 vh1:ℕ
 vu:ℕ
 TGz:ℕ
 TGw:ℕ
 BF8:ℕ
 vrq:ℕ
 vx:ℕ
 TGx:ℕ
 TGq:ℕ
 Arw:ℤ
 Agy:ℕ
 AYm:ℕ
 Kw:AQc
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

/--A truncated Ibj progression.  The last Cia term can be zero. -/
def row (n a d:ℕ):ℕ:=
  let t:=min n (a/d+1)
  t*a -(t*(t -1)/2)*d

theorem O4C (n a d:ℕ) (hd:0<d):
    (row n a d:ℤ)=∑ i∈Finset.range n,max 0 ((a:ℤ) -↑(i*d)):=by
  let t:=min n (a/d+1)
  have small (i:ℕ) (hi:i∈Finset.range t):i*d≤a:=by
    apply (Nat.le_div_iff_mul_le hd).mp
    exact Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right _ _))
  have bound:t*(t-1)/2*d≤t*a:=by
    rw [← Finset.sum_range_id,Finset.sum_mul]
    simpa using Finset.sum_le_sum (s:=Finset.range t) (g:=fun _=>a) small
  change ((t*a-t*(t-1)/2*d:ℕ):ℤ)=_
  rw [Int.natCast_sub bound,← Finset.sum_range_id,Finset.sum_mul]
  calc
    _=∑ i∈Finset.range t,((a:ℤ) -↑(i*d)):=by
        rw [Finset.sum_sub_distrib]
        simp
    _=∑ i∈Finset.range t,max 0 ((a:ℤ) -↑(i*d)):=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [max_eq_right (sub_nonneg.mpr (Int.ofNat_le.mpr (small i hi)))]
    _=_:=by
        apply Finset.sum_subset (Finset.range_mono (min_le_left _ _))
        intro i hi hn
        have Qm:a< i*d:=by
          by_contra! h
          exact hn (Finset.mem_range.mpr (lt_min (Finset.mem_range.mp hi)
            (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr h))))
        exact max_eq_left (sub_nonpos.mpr (Int.ofNat_le.mpr Qm.le))

def fold (f:ℕ→ℕ):ℕ→ℕ
  | 0=>0
  | n+1=>fold f n+f n

theorem fold_eq (f:ℕ→ℕ) (n:ℕ):fold f n=∑ i∈Finset.range n,f i:=by
  induction n with
  | zero=>simp [fold]
  | succ n ih=>rw [fold,ih,Finset.sum_range_succ]

def WW (w Kw s:ℕ) (z den:ℤ):ℤ:=
  let D:=den.toNat
  let DJ7:=(z+2*den).toNat
  let cost (k r:ℕ):=(k*(w-1)+r*w)*D
  let part (k r:ℕ):=row (Kw/(2*w)+1) (DJ7-cost k r) (2*w*D)
  4*w*den*(fold (fun k=>part k 0+if k<s then part k 1 else 0) (s+1):ℕ)

theorem Oo4 (w Kw s:ℕ) (z den:ℤ) (hw:0<w) (hd:0<den):
    WW w Kw s z den=GVX w Kw s z den:=by
  have EMn:0<2*w*den.toNat:=by
    have:0<den.toNat:=by omega
    positivity
  have step (k r:ℕ):
      (row (Kw/(2*w)+1) ((z+2*den).toNat-(k*(w-1)+r*w)*den.toNat) (2*w*den.toNat):ℤ)
      =∑ b∈Finset.range (Kw/(2*w)+1),max 0 (z-↑(k*(w-1)+r*w+2*b*w)*den+2*den):=by
    rw [O4C _ _ _ EMn]
    apply Finset.sum_congr rfl
    intro b _
    have e:z-↑(k*(w-1)+r*w+2*b*w)*den+2*den=
        z+2*den -↑((k*(w-1)+r*w)*den.toNat) -↑(b*(2*w*den.toNat)):=by
      rw [Int.natCast_add,Int.natCast_mul (k*(w-1)+r*w),Int.natCast_mul b,
          Int.natCast_mul (2*w),Int.toNat_of_nonneg hd.le]
      push_cast
      ring
    rw [e]
    omega
  unfold WW GVX
  dsimp only
  rw [fold_eq,Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have h:k≤s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.sum_range_succ,Finset.sum_range_one,Nat.cast_add,Nat.add_zero k,
      if_pos h,step]
  split<;>rename_i q
  · rw [if_pos (show k+1≤s by omega),step]
  · rw [if_neg (show ¬ k+1≤s by omega),Nat.cast_zero]

end ProximityPrize.SubmissionBinaryLower.uz0

namespace ProximityPrize.SubmissionBinaryLower.uz0
open ubi
def DaM (w W u:ℕ):ℕ:=
  if u≤W then
    let t:=W-u
    let b:=t/(2*w)
    (b+1)*(t/2+1)-w*b*(b+1)/2
  else 0

def DZW (w W s:ℕ):ℕ:=
  fold (fun k=>DaM w W (k*(w-1))+
    if k<s then DaM w W (k*(w-1)+w) else 0) (s+1)

theorem G2O (w W s:ℕ):DZW w W s=udw w W s:=by
  unfold DZW udw
  rw [fold_eq]
  apply Finset.sum_congr rfl
  intro k hk
  have h:k≤s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.sum_range_succ,Finset.sum_range_one,Nat.add_zero k,if_pos h,
      zero_mul,add_zero,one_mul]
  rfl

end ProximityPrize.SubmissionBinaryLower.uz0
end UnitQuotRows67
