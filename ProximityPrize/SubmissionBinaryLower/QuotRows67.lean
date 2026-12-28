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
local notation (priority:=high) "X" => Polynomial.X
def charge (d₂ dg d₁ r:ℕ):ℕ:=
 if d₂=8/\dg=8/\d₁=9 then max (r-dg) (r%2) else r-dg
theorem jvS (d₂ dg d₁ r:ℕ) (h:dg<=r):
  charge d₂ dg d₁ r=r-dg:=by
 unfold charge
 split_ifs with shape
 ·rw[max_eq_left]
  have hd:=shape.2.1
  rcases eq_or_lt_of_le h with he|hl
  ·omega
  ·omega
 ·rfl
theorem kLE (d₂ dg d₁ r₀ r₁ step:ℕ) (hr:r₀<=r₁) (hc:step=r₁-r₀)
  (a9:0< step->dg<=r₀):
  charge d₂ dg d₁ r₀+step<=charge d₂ dg d₁ r₁:=by
 by_cases zero:step=0
 ·have eq:r₀=r₁:=by omega
  rw[zero,add_zero,eq]
 ·have lo:=a9 (Nat.pos_of_ne_zero zero)
  rw[jvS _ _ _ _ lo,jvS _ _ _ _ (lo.trans hr)]
  omega
private theorem a7 {F:Type*} [Field F] (x y:F) (p:F[X])
  (nonroot:p.eval x≠0):
  biMult x y (C p:Jas F)=0:=by
 by_contra! nz
 have low:=um7 x y (C p:Jas F)
 have h:=low 0 0 (by simpa using Nat.pos_of_ne_zero nz)
 have eq:((YKV x y (C p:Jas F)).coeff 0).coeff 0=p.eval x:=by
  unfold YKV
  rw[Polynomial.map_C,Polynomial.C_comp,Polynomial.coeff_C_zero]
  change (p.comp (C x+Polynomial.X)).coeff 0=p.eval x
  rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp]
  simp
 exact nonroot (eq ▸ h)
theorem kLG {F J:Type*} [Field F] [CharP F 2] [Fintype J] [DecidableEq J]
  (w:ℕ) (x:J ↪ F) (y:J->F) (k:J->ℕ) (p:F[X]) (g₀:Jas F)
  (hp:p≠0) (hg₀:g₀≠0)
  (even: ∀ j i,(g₀.coeff j).coeff i≠0->i%2=0/\j%2=0):
  let g:=C p*g₀
  let r (i:J):=min (2*k i) (biMult (x i) (y i) g)
  (∑ i,max (r i-g.natDegree) (r i%2))<=wdegBi w g-g.natDegree*w:=by
 intro g r
 have hg:g≠0:=mul_ne_zero (C_ne_zero.mpr hp) hg₀
 have lc:g.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr hg
 have squareOrder i:=uAZ6 (x i) (y i) g₀ even
 have point i (_:i∈(Finset.univ:Finset J)):
   (X-C (x i))^max (r i-g.natDegree) (r i%2)∣g.leadingCoeff:=by
  rcases le_total (r i-g.natDegree) (r i%2) with h|h
  ·rw[max_eq_right h]
   by_cases par:r i%2=0
   ·rw[par,pow_zero]
    exact one_dvd _
   ·have root:p.eval (x i)=0:=by
     by_contra nonroot
     have hc:=a7 (x i) (y i) p nonroot
     have hmul:=biMult_mul (x i) (y i) (C_ne_zero.mpr hp) hg₀
     change biMult (x i) (y i) g=_ at hmul
     rw[hc,zero_add] at hmul
     unfold r at par
     rw[hmul] at par
     have evenOrder:=squareOrder i
     omega
    have one:r i%2=1:=by omega
    rw[one,pow_one]
    change X-C (x i)∣(C p*g₀).leadingCoeff
    rw[leadingCoeff_mul,leadingCoeff_C]
    exact dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr root) _
  ·rw[max_eq_left h]
   apply u8C (x i) (y i) g _ _ rfl
   intro a b hab
   exact um7 _ _ _ a b (hab.trans_le (Nat.min_le_right _ _))
 have wd:g.leadingCoeff.natDegree<=wdegBi w g-g.natDegree*w:=by
  have a9:=leadingCoeff_ne_zero.mpr lc
  have h:=(uoe w _ g).mp le_rfl g.natDegree _ a9
  omega
 exact (uxL x Finset.univ g.leadingCoeff lc _ point).trans wd
end ProximityPrize.SubmissionBinaryLower.ul8
namespace ProximityPrize.SubmissionBinaryLower.u1Q
open ubi
open ubl
open ubx (A)
open scoped BigOperators
set_option maxHeartbeats 1000000
def upper (w cap s:ℕ) (z:ℚ):ℚ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,
  if k+r<=s then ∑ b∈Finset.range (cap/(2*w)+1),
   max 0 ((z-((k*(w-1)+r*w+2*b*w:ℕ):ℚ))/2+1)
  else 0
theorem uACc (w cap W s:ℕ) (z:ℚ) (hw:0< w)
  (hc:W<=cap) (hz:(W:ℚ)<=z):(udw w W s:ℚ)<=upper w cap s z:=by
 unfold udw upper
 rw[Nat.cast_sum]
 apply Finset.sum_le_sum
 intro k _
 rw[Nat.cast_sum]
 apply Finset.sum_le_sum
 intro r _
 split_ifs with span
 ·set c:=k*(w-1)+r*w
  by_cases h:c<=W
  ·simp only[h,↓reduceIte]
   rw[←Jot w (W-c) hw,Nat.cast_sum]
   have extend:Finset.range ((W-c)/(2*w)+1) ⊆ Finset.range (cap/(2*w)+1):=
    Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right ((Nat.sub_le _ _).trans hc)))
   refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg extend (by
    intro i _ _
    exact le_max_left _ _))
   intro b hb
   have hb':b<=(W-c)/(2*w):=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
   have a9:2*b*w<=W-c:=by
    rw[show 2*b*w=b*(2*w) by ring]
    exact (Nat.mul_le_mul_right _ hb').trans (Nat.div_mul_le_self _ _)
   have div:=Nat.div_mul_le_self (W-c-2*b*w) 2
   have dq:(((W-c-2*b*w)/2:ℕ):ℚ)*2<=((W-c-2*b*w:ℕ):ℚ):=by exact_mod_cast div
   rw[Nat.cast_sub a9,Nat.cast_sub h] at dq
   push_cast at dq
   apply le_max_of_le_right
   push_cast
   linarith only[dq,hz]
  ·simp only[h,↓reduceIte,Nat.cast_zero]
   exact Finset.sum_nonneg (fun _ _=> le_max_left _ _)
 ·simp
private theorem a8 (c x y t:ℚ) (h0:0<=t) (h1:t<=1):
  max 0 ((((1-t)*x+t*y)-c)/2+1)<=
   (1-t)*max 0 ((x-c)/2+1)+t*max 0 ((y-c)/2+1):=by
 have nh:0<=1-t:=by linarith
 apply max_le
 ·positivity
 ·have hx:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((x-c)/2+1)) nh
  have hy:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((y-c)/2+1)) h0
  nlinarith only[hx,hy]
theorem jvZ (w cap s:ℕ) (x y t:ℚ) (h0:0<=t) (h1:t<=1):
  upper w cap s ((1-t)*x+t*y)<=(1-t)*upper w cap s x+t*upper w cap s y:=by
 unfold upper
 simp only[Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 apply Finset.sum_le_sum
 intro r _
 split_ifs
 ·simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _=> a8 _ x y t h0 h1)
 ·simp
def jvw (w cap s:ℕ) (z den:ℤ):ℤ:=
 4*w*den*(∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,
  if k+r<=s then ∑ b∈Finset.range (cap/(2*w)+1),
   max 0 (z-((k*(w-1)+r*w+2*b*w:ℕ):ℤ)*den+2*den)
  else 0)
theorem jw0 (w cap s:ℕ) (z den:ℤ) (hw:0< w) (hd:0< den):
  (jvw w cap s z den:ℚ)/((8*(w:ℤ)*den*den:ℤ):ℚ)=upper w cap s ((z:ℚ)/den):=by
 have hq:(0:ℚ)< den:=by exact_mod_cast hd
 have qw:(0:ℚ)< w:=by exact_mod_cast hw
 unfold jvw upper
 push_cast
 rw[show ∀ a:ℚ,4*(w:ℚ)*(den:ℚ)*a/(8*w*den*den)=a/(2*(den:ℚ)) from by
  intro a
  field_simp[hq.ne',qw.ne']
  <;> ring]
 simp only[Finset.sum_div]
 apply Finset.sum_congr rfl
 intro k _
 apply Finset.sum_congr rfl
 intro r _
 split_ifs
 ·rw[Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw[←max_div_div_right (by positivity:(0:ℚ)<=2*(den:ℚ)),zero_div]
  congr 1
  field_simp[hq.ne']
  <;> ring
 ·simp
def upperSafe (w cap s:ℕ) (z:ℚ):=max 1 (upper w cap s z)
def u5v (w cap s:ℕ) (z den:ℤ):=
 max (8*(w:ℤ)*den*den) (jvw w cap s z den)
theorem uACb (w cap s:ℕ) (x y t:ℚ) (h0:0<=t) (h1:t<=1):
  upperSafe w cap s ((1-t)*x+t*y)<=(1-t)*upperSafe w cap s x+t*upperSafe w cap s y:=by
 unfold upperSafe
 have hn:=sub_nonneg.mpr h1
 apply max_le
 ·have a:=mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s x)) hn
  have b:=mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s y)) h0
  nlinarith only[a,b]
 ·have a:=mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s x)) hn
  have b:=mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s y)) h0
  linarith only[jvZ w cap s x y t h0 h1,a,b]
theorem uACa (w cap s:ℕ) (z den:ℤ) (hw:0< w) (hd:0< den):
  (u5v w cap s z den:ℚ)/((8*(w:ℤ)*den*den:ℤ):ℚ)=upperSafe w cap s ((z:ℚ)/den):=by
 have pos:0<((8*(w:ℤ)*den*den:ℤ):ℚ):=by positivity
 unfold u5v upperSafe
 rw[Int.cast_max,←max_div_div_right pos.le,div_self pos.ne',jw0 w cap s z den hw hd]
def enabled (d m s:ℕ):Bool:=decide (d=2/\m=8/\s=6)
end ProximityPrize.SubmissionBinaryLower.u1Q
section
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower
namespace uke
open ubl ubi usf umb udo
open scoped BigOperators
lemma kLF {a b x:ℚ} (h:a<b):
  x=(1-(x-a)/(b-a))*a+((x-a)/(b-a))*b:=by
 have a9:b-a≠0:=(sub_pos.mpr h).ne'
 field_simp[a9];ring
lemma u0C {t a b B:ℚ} (ab:0<=t) (ht1:t<=1) (ha:a<B) (hb:b<B):
  (1-t)*a+t*b<B:=by
 by_cases ht:t=0
 ·subst ht;linarith
 ·have a9:0<t:=lt_of_le_of_ne ab (Ne.symm ht)
  have h1:(1-t)*a<=(1-t)*B:=mul_le_mul_of_nonneg_left ha.le (by linarith)
  have h2:t*b<t*B:=mul_lt_mul_of_pos_left hb a9
  linarith
lemma jvz {m s₁ s₂:ℕ} (h:s₁<=s₂):Jcl m s₁<=Jcl m s₂:=by
 unfold Jcl
 have hsub:Finset.range (min (s₁+1) m) ⊆ Finset.range (min (s₂+1) m):=
  Finset.range_mono (by omega)
 calc
  ∑ q∈Finset.range (min (s₁+1) m),_
   <= ∑ q∈Finset.range (min (s₁+1) m),
     ((m-q)*(m-q+1)/2 +
      (if q+1<=s₂ then (m-q)*(m-q+1)/2 else 0) +
      if q+2<=s₂ then (s₂-1-q)*(m-q) else 0):=by
    apply Finset.sum_le_sum;intro q _
    have hmul:(s₁-1-q)*(m-q)<=(s₂-1-q)*(m-q):=
     Nat.mul_le_mul_right _ (by omega)
    apply Nat.add_le_add
    ·apply Nat.add_le_add le_rfl
     by_cases h1:q+1<=s₁
     ·rw[if_pos h1,if_pos (by omega)]
     ·rw[if_neg h1];exact Nat.zero_le _
    ·by_cases h2:q+2<=s₁
     ·rw[if_pos h2,if_pos (by omega)];exact hmul
     ·rw[if_neg h2];exact Nat.zero_le _
  _<= ∑ q∈Finset.range (min (s₂+1) m),_:=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> Nat.zero_le _)
def jvM (m s:ℕ):ℕ:=
 ∑ q∈Finset.range (min (s+1) (m+1)),
  ((m+1-q)+(if q+1<=s then (m+1-q) else 0) +
   (if q+2<=s then (s-1-q) else 0))
lemma jvO (m s:ℕ):
  Jcl (m+1) s=Jcl m s+jvM m s:=by
 unfold Jcl jvM
 by_cases hsm:s+1<=m
 ·have h1:min (s+1) (m+1)=s+1:=min_eq_left (by omega)
  have h2:min (s+1) m=s+1:=min_eq_left hsm
  rw[h1,h2,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro q hq
  have ak:q < m:=by simp only[Finset.mem_range] at hq;omega
  have ab:(m+1-q)*(m+1-q+1)/2=(m-q)*(m-q+1)/2+(m+1-q):=by
   have a9:m+1-q=(m-q)+1:=by omega
   rw[a9]
   have ai:((m-q)+1)*((m-q)+1+1)=(m-q)*((m-q)+1)+2*((m-q)+1):=by ring
   rw[ai,Nat.add_mul_div_left _ _ (by norm_num)]
  have hlin:(s-1-q)*(m+1-q)=(s-1-q)*(m-q)+(s-1-q):=by
   have a9:m+1-q=(m-q)+1:=by omega
   rw[a9,Nat.mul_succ]
  simp only[ab,hlin]
  split_ifs<;>omega
 ·have h1:min (s+1) (m+1)=m+1:=min_eq_right (by omega)
  have h2:min (s+1) m=m:=min_eq_right (by omega)
  rw[h1,h2,Finset.sum_range_succ,Finset.sum_range_succ]
  have aj:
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
   rw[← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro q hq
   have ak:q < m:=Finset.mem_range.mp hq
   have ab:(m+1-q)*(m+1-q+1)/2=(m-q)*(m-q+1)/2+(m+1-q):=by
    have a9:m+1-q=(m-q)+1:=by omega
    rw[a9]
    have ai:((m-q)+1)*((m-q)+1+1)=(m-q)*((m-q)+1)+2*((m-q)+1):=by ring
    rw[ai,Nat.add_mul_div_left _ _ (by norm_num)]
   have hlin:(s-1-q)*(m+1-q)=(s-1-q)*(m-q)+(s-1-q):=by
    have a9:m+1-q=(m-q)+1:=by omega
    rw[a9,Nat.mul_succ]
   simp only[ab,hlin]
   split_ifs<;>omega
  rw[aj]
  have al:m+1-m=1:=by omega
  simp only[al,Nat.mul_one,show 1*(1+1)/2=1 by rfl]
  split_ifs<;>omega
lemma jw1 (m s:ℕ):jvM m s<=jvM (m+1) s:=by
 unfold jvM
 have hsub:Finset.range (min (s+1) (m+1)) ⊆ Finset.range (min (s+1) (m+2)):=
  Finset.range_mono (by omega)
 calc
  ∑ q∈Finset.range (min (s+1) (m+1)),_
   <= ∑ q∈Finset.range (min (s+1) (m+1)),
     ((m+2-q)+(if q+1<=s then (m+2-q) else 0) +
      if q+2<=s then (s-1-q) else 0):=by
    apply Finset.sum_le_sum;intro q _
    split_ifs<;>omega
  _<= ∑ q∈Finset.range (min (s+1) (m+2)),_:=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> Nat.zero_le _)
lemma jvy {m₁ m₂ s:ℕ} (h:m₁<=m₂):Jcl m₁ s<=Jcl m₂ s:=by
 induction h with
 | refl=> exact le_rfl
 | @step n _ ih=>
  rw[jvO]
  omega
lemma jw2 (m s:ℕ):
  2*Jcl (m+1) s<=Jcl m s+Jcl (m+2) s:=by
 have h1:=jvO m s
 have h2:=jvO (m+1) s
 have h3:=jw1 m s
 rw[show m+2=(m+1)+1 from rfl,h2,h1]
 omega
theorem kLA (d m s K0 k:ℕ) (hK0:1<=K0) (hk:K0<=k):
  kgI d m s k<=
   kgI d m s K0+(kgI d m s K0-kgI d m s (K0-1))*((k-K0:ℕ):ℚ):=by
 have a9: ∀ j:ℕ,
   (Jcl (m-j) (s-d):ℤ)-(Jcl (m-(j+1)) (s-d):ℤ)>=
   (Jcl (m-(j+1)) (s-d):ℤ)-(Jcl (m-(j+2)) (s-d):ℤ):=by
  intro j
  by_cases hj:j+2<=m
  ·have h1:m-(j+1)=(m-(j+2))+1:=by omega
   have h2:m-j=(m-(j+2))+2:=by omega
   rw[h1,h2]
   have hcvx:=jw2 (m-(j+2)) (s-d)
   omega
  ·by_cases hj1:j+1<=m
   ·have h0:m-(j+2)=0:=by omega
    have h1:m-(j+1)=0:=by omega
    have h2:m-j=1:=by omega
    rw[h0,h1,h2]
    have hmono:Jcl 0 (s-d)<=Jcl 1 (s-d):=jvy (by omega)
    omega
   ·have h0:m-(j+2)=0:=by omega
    have h1:m-(j+1)=0:=by omega
    have h2:m-j=0:=by omega
    rw[h0,h1,h2]
 have ab: ∀ t:ℕ,
   (Jcl (m-(K0+t)) (s-d):ℤ)-(Jcl (m-(K0+t+1)) (s-d):ℤ)<=
   (Jcl (m-(K0-1)) (s-d):ℤ)-(Jcl (m-K0) (s-d):ℤ):=by
  intro t
  induction t with
  | zero=>
   have hK:K0=(K0-1)+1:=by omega
   have aq:K0+1=(K0-1)+2:=by omega
   simpa only [Nat.add_zero,← hK,← aq] using a9 (K0-1)
  | succ t ih=>
   have h1:=a9 (K0+t)
   have h2:K0+(t+1)=K0+t+1:=by omega
   have h3:K0+t+1+1=K0+t+2:=by omega
   rw[h2,h3];omega
 have am: ∀ t:ℕ,
   (Jcl (m-K0) (s-d):ℤ)-(Jcl (m-(K0+t)) (s-d):ℤ)<=
   (t:ℤ)*((Jcl (m-(K0-1)) (s-d):ℤ)-(Jcl (m-K0) (s-d):ℤ)):=by
  intro t
  induction t with
  | zero=> simp
  | succ t ih=>
   have hs:=ab t
   have h1:K0+(t+1)=K0+t+1:=by omega
   rw[h1];push_cast;linarith
 have al:K0+(k-K0)=k:=by omega
 have hZ:=am (k-K0)
 rw[al] at hZ
 have hQ:((Jcl (m-K0) (s-d):ℚ)-(Jcl (m-k) (s-d):ℚ))<=
   ((k-K0:ℕ):ℚ)*((Jcl (m-(K0-1)) (s-d):ℚ)-(Jcl (m-K0) (s-d):ℚ)):=by
  exact_mod_cast hZ
 unfold kgI
 by_cases hm0:m=0
 ·subst hm0;simp
 ·have ak:Jcl (m-k) (s-d)<=Jcl m s:=
   (jvy (Nat.sub_le m k)).trans (jvz (Nat.sub_le s d))
  have aj:Jcl (m-K0) (s-d)<=Jcl m s:=
   (jvy (Nat.sub_le m K0)).trans (jvz (Nat.sub_le s d))
  have ai:Jcl (m-(K0-1)) (s-d)<=Jcl m s:=
   (jvy (Nat.sub_le m (K0-1))).trans (jvz (Nat.sub_le s d))
  rw[Nat.cast_sub ak,Nat.cast_sub aj,Nat.cast_sub ai]
  have ao:(0:ℚ)<(m:ℚ)*(m:ℚ):=by
   have:(0:ℚ)<(m:ℚ):=by exact_mod_cast Nat.pos_of_ne_zero hm0
   positivity
  rw[show (((Jcl m s:ℚ)-(Jcl (m-K0) (s-d):ℚ))/((m:ℚ)*(m:ℚ)) +
    (((Jcl m s:ℚ)-(Jcl (m-K0) (s-d):ℚ))/((m:ℚ)*(m:ℚ)) -
     ((Jcl m s:ℚ)-(Jcl (m-(K0-1)) (s-d):ℚ))/((m:ℚ)*(m:ℚ))) *
    ((k-K0:ℕ):ℚ)) =
    (((Jcl m s:ℚ)-(Jcl (m-K0) (s-d):ℚ)) +
     ((Jcl (m-(K0-1)) (s-d):ℚ)-(Jcl (m-K0) (s-d):ℚ))*((k-K0:ℕ):ℚ)) /
    ((m:ℚ)*(m:ℚ)) by ring]
  exact div_le_div_of_nonneg_right (by linarith) ao.le
theorem jvP (df mf dg mg:ℕ) (am:0<df) (aj:0<dg)
  (hmf:2*df<=mf):
  uk7 df mf dg mg 2=dg*mf+df*mg-2*df*dg:=by
 have aB:df≠0:=Nat.ne_of_gt am
 have aA:dg≠0:=Nat.ne_of_gt aj
 unfold uk7
 simp only[aB,aA,↓reduceIte]
 suffices htop:((u3n df mf dg mg 2).take (df*dg)).sum=2*df*dg by
  rw[htop]
 set L:=u3n df mf dg mg 2
 have al:L.Perm ((List.range df).flatMap (fun i=> List.replicate dg (YMu mf 2 i)) ++
   (List.range dg).flatMap (fun j=> List.replicate df (YMu mg 2 j))):=
  List.mergeSort_perm _ _
 have ai: ∀ x∈L,x<=2:=by
  intro x hx
  have hx':=al.subset hx
  simp only[List.mem_append,List.mem_flatMap,List.mem_range,List.mem_replicate] at hx'
  rcases hx' with ⟨i,_,_,rfl⟩|⟨j,_,_,rfl⟩<;>(unfold YMu;omega)
 have ab:(List.range df).flatMap (fun i=> List.replicate dg (YMu mf 2 i)) =
   List.replicate (df*dg) 2:=by
  have ao: ∀ i∈List.range df,List.replicate dg (YMu mf 2 i)=List.replicate dg 2:=by
   intro i hi
   have hi':i<df:=List.mem_range.mp hi
   congr 1;unfold YMu;omega
  rw[List.flatMap_congr ao]
  have aw: ∀ n:ℕ,(List.range n).flatMap (fun _=> List.replicate dg 2)=List.replicate (n*dg) 2:=by
   intro n
   induction n with
   | zero=> simp
   | succ n ih=>
    rw[List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
     List.append_nil,ih,← List.replicate_add]
    congr 1;ring
  exact aw df
 have hlen_ge:df*dg<=L.length:=by
  rw[al.length_eq,List.length_append,ab,List.length_replicate]
  omega
 have a9:(L.take (df*dg)).length=df*dg:=by
  rw[List.length_take];omega
 have hup:(L.take (df*dg)).sum<=2*df*dg:=by
  have aq: ∀ x∈L.take (df*dg),x<=2:=fun x hx=> ai x (List.mem_of_mem_take hx)
  have ak: ∀ (l:List ℕ),(∀ x∈l,x<=2)->l.sum<=2*l.length:=by
   intro l hl
   induction l with
   | nil=> simp
   | cons a t ih=>
    simp only[List.sum_cons,List.length_cons]
    have ha:a<=2:=hl a (by simp)
    have ht:t.sum<=2*t.length:=ih (fun x hx=> hl x (by simp[hx]))
    omega
  have:=ak (L.take (df*dg)) aq
  rw[a9] at this;linarith
 have hsub:(List.replicate (df*dg) 2).Sublist
   ((List.range df).flatMap (fun i=> List.replicate dg (YMu mf 2 i)) ++
    (List.range dg).flatMap (fun j=> List.replicate df (YMu mg 2 j))):=by
  rw[ab]
  exact List.sublist_append_left _ _
 have ap:=YN5 hsub
 rw[List.length_replicate,List.sum_replicate,smul_eq_mul] at ap
 change df*dg*2<=(L.take (df*dg)).sum at ap
 linarith
def jvv (n:ℕ):ℕ:=n*(n+1)*(n+2)/6
def jvx (a b n:ℕ):ℕ:=
 a*b*n+n*(n-1)*(2*n-1)/6-(a+b)*(n*(n-1)/2)
def uun (m s:ℕ):ℕ:=
 let n0:=min (s+1) m
 let n1:=min s m
 let n2:=min (s-1) m
 (jvv m-jvv (m-n0))+(jvv m-jvv (m-n1))+jvx (s-1) m n2
lemma jvQ (n:ℕ):2∣n*(n+1):=by
 obtain ⟨k,hk⟩:=Nat.even_mul_succ_self n
 exact ⟨k,by omega⟩
lemma jw3 (n:ℕ):6∣n*(n+1)*(n+2):=by
 induction n with
 | zero=> exact ⟨0,rfl⟩
 | succ n ih=>
  obtain ⟨a,ha⟩:=ih
  obtain ⟨b,hb⟩:=jvQ (n+1)
  refine ⟨a+b,?_⟩
  have h1:(n+1)*(n+2)*(n+3)=n*(n+1)*(n+2)+3*((n+1)*(n+2)):=by ring
  linarith
lemma jvN (n:ℕ):6*jvv n=n*(n+1)*(n+2):=
 Nat.mul_div_cancel' (jw3 n)
lemma jvT {a b:ℕ} (h:a<=b):jvv a<=jvv b:=by
 have ha:=jvN a
 have hb:=jvN b
 have hle:a*(a+1)*(a+2)<=b*(b+1)*(b+2):=
  Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)
 omega
lemma jw4 (n:ℕ):jvv (n+1)=jvv n+(n+1)*(n+2)/2:=by
 have h1:=jvN n
 have h2:6*jvv (n+1)=(n+1)*(n+2)*(n+3):=by
  simpa [add_assoc] using jvN (n+1)
 have h3:2*((n+1)*(n+2)/2)=(n+1)*(n+2):=by
  simpa [add_assoc] using Nat.mul_div_cancel' (jvQ (n+1))
 have hid:(n+1)*(n+2)*(n+3)=n*(n+1)*(n+2)+3*((n+1)*(n+2)):=by ring
 linarith
lemma jvU (m n:ℕ) (hn:n<=m):
  (∑ q∈Finset.range n,(m-q)*(m-q+1)/2)=jvv m-jvv (m-n):=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,ih (by omega)]
  have ab:m-n=(m-(n+1))+1:=by omega
  have a9:m-(n+1)+2=m-n+1:=by omega
  have hst:jvv (m-n)=jvv (m-(n+1))+(m-n)*(m-n+1)/2:=by
   have h0:=jw4 (m-(n+1))
   rwa [← ab,a9] at h0
  have hmono1:jvv (m-n)<=jvv m:=jvT (by omega)
  have hmono2:jvv (m-(n+1))<=jvv m:=jvT (by omega)
  omega
lemma jvV (n:ℕ):6∣n*(n-1)*(2*n-1):=by
 induction n with
 | zero=> exact ⟨0,rfl⟩
 | succ n ih=>
  cases n with
  | zero=> exact ⟨0,rfl⟩
  | succ k=>
   obtain ⟨a,ha⟩:=ih
   refine ⟨a+(k+1)*(k+1),?_⟩
   have ab:2*(k+2)-1=2*k+3:=by omega
   have a9:2*(k+1)-1=2*k+1:=by omega
   simp only[Nat.add_sub_cancel] at ha ⊢
   rw[ab]
   rw[a9] at ha
   have hid:(k+2)*(k+1)*(2*k+3)=(k+1)*k*(2*k+1)+6*((k+1)*(k+1)):=by ring
   linarith
lemma jvW (n:ℕ):2∣n*(n-1):=by
 cases n with
 | zero=> exact ⟨0,rfl⟩
 | succ k=>
  simp only[Nat.add_sub_cancel]
  rw[mul_comm]
  exact jvQ k
lemma jw5 (a b n:ℕ) (ha:n<=a) (hb:n<=b):
  (∑ q∈Finset.range n,(a-q)*(b-q))=jvx a b n:=by
 have hZ:((∑ q∈Finset.range n,(a-q)*(b-q):ℕ):ℤ) =
   ((a*b*n+n*(n-1)*(2*n-1)/6:ℕ):ℤ) -
   (((a+b)*(n*(n-1)/2):ℕ):ℤ):=by
  induction n with
  | zero=> simp
  | succ n ih=>
   rw[Finset.sum_range_succ,Nat.cast_add,ih (by omega) (by omega)]
   have ai:6*(n*(n-1)*(2*n-1)/6)=n*(n-1)*(2*n-1):=
    Nat.mul_div_cancel' (jvV n)
   have aj:6*((n+1)*n*(2*(n+1)-1)/6)=(n+1)*n*(2*(n+1)-1):=by
    simpa only [Nat.add_sub_cancel] using Nat.mul_div_cancel' (jvV (n+1))
   have ak:2*(n*(n-1)/2)=n*(n-1):=Nat.mul_div_cancel' (jvW n)
   have al:2*((n+1)*n/2)=(n+1)*n:=by
    simpa only [Nat.add_sub_cancel] using Nat.mul_div_cancel' (jvW (n+1))
   have ab:(n+1)*n*(2*(n+1)-1)/6=n*(n-1)*(2*n-1)/6+n*n:=by
    cases n with
    | zero=> simp
    | succ k=>
     have aq:2*(k+2)-1=2*k+3:=by omega
     have ap:2*(k+1)-1=2*k+1:=by omega
     simp only[Nat.add_sub_cancel] at ai aj ⊢
     rw[aq] at aj ⊢
     rw[ap] at ai ⊢
     have av:(k+2)*(k+1)*(2*k+3)=(k+1)*k*(2*k+1)+6*((k+1)*(k+1)):=by ring
     linarith
   have a9:(n+1)*n/2=n*(n-1)/2+n:=by
    cases n with
    | zero=> simp
    | succ k=>
     have av:(k+2)*(k+1)=(k+1)*k+2*(k+1):=by ring
     simp only[Nat.add_sub_cancel] at ak al ⊢
     linarith
   simp only[Nat.add_sub_cancel]
   rw[ab,a9,
    show (((a-n)*(b-n):ℕ):ℤ)=((a:ℤ)-(n:ℤ))*((b:ℤ)-(n:ℤ)) by
     rw[Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]]
   push_cast;ring
 have ao:(a+b)*(n*(n-1)/2)<=a*b*n+n*(n-1)*(2*n-1)/6:=by
  have am:(0:ℤ)<=((∑ q∈Finset.range n,(a-q)*(b-q):ℕ):ℤ):=Nat.cast_nonneg _
  rw[hZ] at am
  exact_mod_cast sub_nonneg.mp am
 unfold jvx
 have hZ':((∑ q∈Finset.range n,(a-q)*(b-q):ℕ):ℤ) =
   ((a*b*n+n*(n-1)*(2*n-1)/6-(a+b)*(n*(n-1)/2):ℕ):ℤ):=by
  rw[Nat.cast_sub ao];exact hZ
 exact_mod_cast hZ'
theorem u8M (m s:ℕ):uun m s=Jcl m s:=by
 unfold uun Jcl
 simp only[Finset.sum_add_distrib]
 have h1:(∑ q∈Finset.range (min (s+1) m),(m-q)*(m-q+1)/2) =
   jvv m-jvv (m-min (s+1) m):=jvU m (min (s+1) m) (min_le_right _ _)
 have h2:(∑ q∈Finset.range (min (s+1) m),
   if q+1<=s then (m-q)*(m-q+1)/2 else 0) =
   jvv m-jvv (m-min s m):=by
  have hsub:Finset.range (min s m) ⊆ Finset.range (min (s+1) m):=
   Finset.range_mono (min_le_min_right m (Nat.le_succ s))
  rw[← Finset.sum_subset hsub]
  ·rw[← jvU m (min s m) (min_le_right _ _)]
   apply Finset.sum_congr rfl;intro q hq
   have a9:q < min s m:=Finset.mem_range.mp hq
   rw[if_pos (by omega)]
  ·intro q hq hnot
   have a9:q < min (s+1) m:=Finset.mem_range.mp hq
   have ab:min s m<=q:=by by_contra hlt;exact hnot (Finset.mem_range.mpr (by omega))
   rw[if_neg (by omega)]
 have h3:(∑ q∈Finset.range (min (s+1) m),
   if q+2<=s then (s-1-q)*(m-q) else 0) =
   jvx (s-1) m (min (s-1) m):=by
  have hsub:Finset.range (min (s-1) m) ⊆ Finset.range (min (s+1) m):=
   Finset.range_mono (min_le_min_right m (by omega))
  rw[← Finset.sum_subset hsub]
  ·rw[← jw5 (s-1) m (min (s-1) m) (min_le_left _ _) (min_le_right _ _)]
   apply Finset.sum_congr rfl;intro q hq
   have a9:q < min (s-1) m:=Finset.mem_range.mp hq
   rw[if_pos (by omega)]
  ·intro q hq hnot
   have a9:q < min (s+1) m:=Finset.mem_range.mp hq
   have ab:min (s-1) m<=q:=by by_contra hlt;exact hnot (Finset.mem_range.mpr (by omega))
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
lemma kLC (d m s k:ℕ) (hm:0 < m):
  (ujd d m s k:ℚ)/((m:ℚ)*(m:ℚ))=kgI d m s k:=by
 have a9:(m == 0)=false:=by simp[Nat.ne_of_gt hm]
 have ab:Jcl (m-k) (s-d)<=Jcl m s:=
  (jvy (Nat.sub_le m k)).trans (jvz (Nat.sub_le s d))
 unfold ujd kgI
 simp only[a9,Bool.false_eq_true,↓reduceIte,u8M,Int.cast_sub,Int.cast_natCast,Nat.cast_sub ab]
def utt (df mf dg mg:ℕ):ℕ:=
 if df == 0 then dg*mf
 else if dg == 0 then df*mg
 else
  let k:=df*dg
  let c2:=dg*min df (mf/2)+df*min dg (mg/2)
  let c1:=(if mf % 2 == 1 && mf/2<df then dg else 0) +
   (if mg % 2 == 1 && mg/2<dg then df else 0)
  let t2:=min k c2
  let t1:=min (k-t2) c1
  dg*mf+df*mg-(2*t2+t1)
lemma jw6 (m i:ℕ):
  YMu m 2 i=if i < m/2 then 2 else if i=m/2/\m % 2=1 then 1 else 0:=by
 unfold YMu;split_ifs<;>omega
lemma jvX (d m r:ℕ):
  let L:=(List.range d).flatMap fun i=> List.replicate r (YMu m 2 i)
  L.length=d*r/\
  L.count 2=r*min d (m/2)/\
  L.count 1=(if m % 2=1/\m/2<d then r else 0)/\
  (∀ a,a≠0->a≠1->a≠2->L.count a=0):=by
 induction d with
 | zero=> simp
 | succ d ih=>
  rcases ih with ⟨hlen,hc2,hc1,hco⟩
  simp only[List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
   List.append_nil,List.length_append,List.length_replicate,List.count_append,
   List.count_replicate]
  rw[hlen,hc2,hc1]
  have a9:=jw6 m d
  refine ⟨by ring,?_,?_,?_⟩
  ·rw[a9]
   by_cases hlt:d < m/2
   ·simp only[hlt,↓reduceIte,beq_self_eq_true]
    rw[show min (d+1) (m/2)=min d (m/2)+1 by
     rw[Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]]
    ring
   ·have ab:min (d+1) (m/2)=min d (m/2):=by
     rw[Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
    rw[ab]
    by_cases heq:d=m/2/\m % 2=1
    ·simp[hlt,heq]
    ·simp[hlt,heq]
  ·rw[a9]
   by_cases hlt:d < m/2
   ·have h1: ¬ (m % 2=1/\m/2<d):=by omega
    have h2: ¬ (m % 2=1/\m/2<=d):=by omega
    simp[hlt,h1,h2]
   ·by_cases heq:d=m/2/\m % 2=1
    ·have h1: ¬ (m % 2=1/\m/2<d):=by omega
     have h2:m % 2=1/\m/2<=d:=by omega
     simp[hlt,heq,h1,h2]
    ·have ai:(m % 2=1/\m/2<=d)↔(m % 2=1/\m/2<d):=by omega
     simp[hlt,heq,ai]
  ·intro a ha0 ha1 ha2
   rw[hco a ha0 ha1 ha2,zero_add,a9]
   have h0:(0 == a)=false:=beq_false_of_ne (Ne.symm ha0)
   have h1:(1 == a)=false:=beq_false_of_ne (Ne.symm ha1)
   have h2:(2 == a)=false:=beq_false_of_ne (Ne.symm ha2)
   by_cases hlt:d < m/2
   ·simp[hlt,h2]
   ·by_cases heq:d=m/2/\m % 2=1
    ·simp[hlt,heq,h1]
    ·simp[hlt,heq,h0]
theorem kLw (df mf dg mg:ℕ):
  utt df mf dg mg=uk7 df mf dg mg 2:=by
 unfold utt uk7
 by_cases hdf:df=0
 ·subst hdf;simp
 by_cases hdg:dg=0
 ·subst hdg;simp[hdf]
 have aw:(df == 0)=false:=beq_false_of_ne hdf
 have av:(dg == 0)=false:=beq_false_of_ne hdg
 simp only[aw,av,Bool.false_eq_true,↓reduceIte,hdf,hdg]
 congr 1
 unfold u3n
 set gf:=(List.range df).flatMap fun i=> List.replicate dg (YMu mf 2 i)
 set gg:=(List.range dg).flatMap fun j=> List.replicate df (YMu mg 2 j)
 set c2:=dg*min df (mf/2)+df*min dg (mg/2)
 set c1:=(if mf % 2 == 1 && mf/2<df then dg else 0) +
      (if mg % 2 == 1 && mg/2<dg then df else 0)
 set c0:=(gf ++ gg).count 0
 set S:=List.replicate c2 2 ++ List.replicate c1 1 ++ List.replicate c0 0
 have ak:=jvX df mf dg
 have al:=jvX dg mg df
 have aq:gf.count 2=dg*min df (mf/2):=ak.2.1
 have ap:gf.count 1=(if mf % 2=1/\mf/2<df then dg else 0):=ak.2.2.1
 have aA: ∀ a,a≠0->a≠1->a≠2->gf.count a=0:=ak.2.2.2
 have ao:gg.count 2=df*min dg (mg/2):=al.2.1
 have aB:gg.count 1=(if mg % 2=1/\mg/2<dg then df else 0):=al.2.2.1
 have am: ∀ a,a≠0->a≠1->a≠2->gg.count a=0:=al.2.2.2
 have ai:c1=(if mf % 2=1/\mf/2<df then dg else 0) +
   (if mg % 2=1/\mg/2<dg then df else 0):=by
  dsimp[c1];simp only[Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
 have a9:(gf ++ gg).Perm S:=by
  rw[List.perm_iff_count]
  intro a
  simp only[S,List.count_append,List.count_replicate]
  by_cases ha0:a=0
  ·subst ha0;simp[c0,List.count_append]
  by_cases ha1:a=1
  ·subst ha1;simp[ap,aB,ai]
  by_cases ha2:a=2
  ·subst ha2;simp[aq,ao,c2]
  ·simp[aA a ha0 ha1 ha2,am a ha0 ha1 ha2,Ne.symm ha0,Ne.symm ha1,Ne.symm ha2]
 have aj:S.Pairwise (· >= ·):=by
  dsimp only[S]
  rw[List.pairwise_append,List.pairwise_append]
  refine ⟨⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
       List.pairwise_replicate.mpr (Or.inr le_rfl),
       fun x hx y hy=> by rw[(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2];omega⟩,
      List.pairwise_replicate.mpr (Or.inr le_rfl),
      fun x hx y hy=> by
       rw[(List.mem_replicate.mp hy).2]
       rcases List.mem_append.mp hx with h|h
       ·rw[(List.mem_replicate.mp h).2];omega
       ·rw[(List.mem_replicate.mp h).2];omega⟩
 have ab:(gf ++ gg).mergeSort (· >= ·)=S:=
  ((List.mergeSort_perm (gf ++ gg) (· >= ·)).trans a9).eq_of_pairwise
   (fun a b _ _ h1 h2=> le_antisymm h2 h1)
   (List.pairwise_mergeSort' (· >= ·) (gf ++ gg)) aj
 rw[ab]
 dsimp only[S]
 rw[List.append_assoc,List.take_append,List.take_replicate,List.length_replicate,
   List.take_append,List.take_replicate,List.length_replicate,List.take_replicate,
   List.sum_append,List.sum_append,List.sum_replicate,List.sum_replicate,List.sum_replicate]
 simp only[smul_eq_mul,mul_zero,add_zero,mul_one]
 have hsub:df*dg-c2=df*dg-min (df*dg) c2:=by omega
 rw[hsub];ring
def utu (d0 d1 k:ℕ):ℕ:=
 if k == 0 then 0
 else
  let dp:=max d0 (d1+1)
  let dg:=d1/2
  if dg == 0 then 0
  else
   let vKer:=utt dp (4*k+2) dg (2*k-1)-2*dg
   let vPln:=ug0 d0 (2*k-1) d1 (2*k-1)+(dp-d0)*(2*k-1-d1)
   max vKer vPln
def kLD (d1 k:ℕ):ℕ:=
 ((List.range (d1+2)).map (fun d0=> utu d0 d1 k)).foldl Nat.min (utu 0 d1 k)
def upu (d1 d0Eff k:ℕ):ℕ:=
 if d0Eff == d1+1 then kLD d1 k else utu d0Eff d1 k
lemma jvY (d0 d1 k:ℕ) (hd1:2<=d1) (hk:max d0 (d1+1)+3<=k):
  utu d0 d1 k =
   max (d1/2*(4*k+2)+max d0 (d1+1)*(2*k-1)-2*max d0 (d1+1)*(d1/2)-2*(d1/2))
    ((d1+max d0 (d1+1))*(2*k-1)-max d0 (d1+1)*d1):=by
 set dp:=max d0 (d1+1)
 set dg:=d1/2
 have hdp_ge:d1+1<=dp:=le_max_right _ _
 have a9:d0<=dp:=le_max_left _ _
 have h2k_ge:2*dp+5<=2*k-1:=by omega
 have aw:(k == 0)=false:=by simp;omega
 have al:(d1/2 == 0)=false:=by simp;omega
 unfold utu
 simp only[aw,Bool.false_eq_true,↓reduceIte,al,kLw]
 change max (uk7 dp (4*k+2) dg (2*k-1) 2-2*dg)
   (ug0 d0 (2*k-1) d1 (2*k-1)+(dp-d0)*(2*k-1-d1)) =
  max (dg*(4*k+2)+dp*(2*k-1)-2*dp*dg-2*dg)
   ((d1+dp)*(2*k-1)-dp*d1)
 have ao:uk7 dp (4*k+2) dg (2*k-1) 2 =
   dg*(4*k+2)+dp*(2*k-1)-2*dp*dg:=
  jvP dp (4*k+2) dg (2*k-1) (by omega) (by dsimp[dg];omega) (by omega)
 have am:ug0 d0 (2*k-1) d1 (2*k-1)+(dp-d0)*(2*k-1-d1) =
   (d1+dp)*(2*k-1)-dp*d1:=by
  unfold ug0
  by_cases hd0:d0=0
  ·subst hd0
   have hdp:dp=d1+1:=by dsimp[dp];omega
   simp only[↓reduceIte,Nat.sub_zero]
   have h1:d1<=2*k-1:=by omega
   have ab:dp*d1<=(d1+dp)*(2*k-1):=by nlinarith
   zify [h1,ab]
   ring
  ·have aj:d1≠0:=by omega
   simp only[hd0,aj,↓reduceIte]
   have aA:d0-(2*k-1)=0:=by omega
   have av:d1-(2*k-1)=0:=by omega
   rw[aA,av,Nat.zero_mul,Nat.add_zero]
   have ak:d0*d1<=d1*(2*k-1)+d0*(2*k-1):=by nlinarith
   have ai:d1<=2*k-1:=by omega
   have ab:dp*d1<=(d1+dp)*(2*k-1):=by nlinarith
   zify [ak,a9,ai,ab]
   ring
 rw[ao,am]
lemma jvR (d0 d1 k:ℕ) (am:2<=d1) (hk:max d0 (d1+1)+3<=k):
  utu d0 d1 (max d0 (d1+1)+3)+2*(d1+max d0 (d1+1))*(k-(max d0 (d1+1)+3))<=
   utu d0 d1 k:=by
 set dp:=max d0 (d1+1)
 set K0:=dp+3
 set dg:=d1/2
 have hdp_ge:d1+1<=dp:=le_max_right _ _
 have hK0_eq:K0=dp+3:=rfl
 change utu d0 d1 K0+2*(d1+dp)*(k-K0)<=utu d0 d1 k
 have h2K0_ge:2*dp+5<=2*K0-1:=by omega
 have h2k_ge:2*dp+5<=2*k-1:=by omega
 rw[jvY d0 d1 K0 am le_rfl,jvY d0 d1 k am hk]
 have h2dg:2*dg<=d1:=Nat.mul_div_le d1 2
 have hdg_pos:1<=dg:=by dsimp[dg];omega
 by_cases heven:2*dg=d1
 ·have aj:dg*(4*K0+2)+dp*(2*K0-1)-2*dp*dg-2*dg =
    (d1+dp)*(2*K0-1)-dp*d1+d1:=by
   have h1:dp*d1<=(d1+dp)*(2*K0-1):=by nlinarith
   have h2:2*dp*dg<=dg*(4*K0+2)+dp*(2*K0-1):=by nlinarith
   have h3:2*dg<=dg*(4*K0+2)+dp*(2*K0-1)-2*dp*dg:=by
    zify [h2];nlinarith
   zify [h1,h2,h3,show 1<=2*K0 by omega];nlinarith
  have ak:dg*(4*k+2)+dp*(2*k-1)-2*dp*dg-2*dg =
    (d1+dp)*(2*k-1)-dp*d1+d1:=by
   have h1:dp*d1<=(d1+dp)*(2*k-1):=by nlinarith
   have h2:2*dp*dg<=dg*(4*k+2)+dp*(2*k-1):=by nlinarith
   have h3:2*dg<=dg*(4*k+2)+dp*(2*k-1)-2*dp*dg:=by
    zify [h2];nlinarith
   zify [h1,h2,h3,show 1<=2*k by omega];nlinarith
  rw[aj,ak]
  have aB:max ((d1+dp)*(2*K0-1)-dp*d1+d1) ((d1+dp)*(2*K0-1)-dp*d1) =
    (d1+dp)*(2*K0-1)-dp*d1+d1:=Nat.max_eq_left (by omega)
  have aA:max ((d1+dp)*(2*k-1)-dp*d1+d1) ((d1+dp)*(2*k-1)-dp*d1) =
    (d1+dp)*(2*k-1)-dp*d1+d1:=Nat.max_eq_left (by omega)
  rw[aB,aA]
  have ab:dp*d1<=(d1+dp)*(2*K0-1):=by nlinarith
  have ai:dp*d1<=(d1+dp)*(2*k-1):=by nlinarith
  have a9:K0<=k:=hk
  zify [ab,ai,a9,show 1<=2*K0 by omega,show 1<=2*k by omega];ring_nf;linarith
 ·have hodd:d1=2*dg+1:=by omega
  have ap:dg*(4*K0+2)+dp*(2*K0-1)-2*dp*dg-2*dg<=
    (d1+dp)*(2*K0-1)-dp*d1:=by
   have h1:dp*d1<=(d1+dp)*(2*K0-1):=by nlinarith
   have h2:2*dp*dg<=dg*(4*K0+2)+dp*(2*K0-1):=by nlinarith
   have h3:2*dg<=dg*(4*K0+2)+dp*(2*K0-1)-2*dp*dg:=by
    zify [h2];nlinarith
   zify [h1,h2,h3,show 1<=2*K0 by omega];nlinarith
  rw[Nat.max_eq_right ap]
  refine le_trans ?_ (le_max_right _ _)
  change ((d1+dp)*(2*K0-1)-dp*d1)+2*(d1+dp)*(k-K0)<=(d1+dp)*(2*k-1)-dp*d1
  have ab:dp*d1<=(d1+dp)*(2*K0-1):=by nlinarith
  have ai:dp*d1<=(d1+dp)*(2*k-1):=by nlinarith
  have a9:K0<=k:=hk
  zify [ab,ai,a9,show 1<=2*K0 by omega,show 1<=2*k by omega];ring_nf;linarith
lemma kLH (d1 d0Eff k:ℕ) (ai:2<=d1) (hk:max d0Eff (d1+1)+3<=k):
  upu d1 d0Eff (max d0Eff (d1+1)+3) +
   2*(d1+max d0Eff (d1+1))*(k-(max d0Eff (d1+1)+3))<=
   upu d1 d0Eff k:=by
 unfold upu
 by_cases heq:d0Eff=d1+1
 ·subst heq
  simp only[beq_self_eq_true,↓reduceIte]
  unfold kLD
  have ab: ∀ (f g:ℕ->ℕ) (c:ℕ) (l:List ℕ) (a b:ℕ),
    a+c<=b->(∀ x∈l,f x+c<=g x) →
    (l.map f).foldl Nat.min a+c<=(l.map g).foldl Nat.min b:=by
   intro f g c l
   induction l with
   | nil=> intro a b hab _;simpa using hab
   | cons x xs ih=>
    intro a b hab hfg
    simp only[List.map_cons,List.foldl_cons]
    apply ih
    ·have hx:=hfg x (by simp)
     change min a (f x)+c<=min b (g x)
     omega
    ·intro y hy;exact hfg y (by simp[hy])
  have a9:max (d1+1) (d1+1)=d1+1:=max_self _
  apply ab
  ·have h0:=jvR 0 d1 k ai (by omega)
   have al:max 0 (d1+1)=d1+1:=by omega
   rw[al] at h0;rw[a9];exact h0
  ·intro d0 hd0
   have hd0_le:d0<d1+2:=List.mem_range.mp hd0
   have am:max d0 (d1+1)=d1+1:=by omega
   have h0:=jvR d0 d1 k ai (by omega)
   rw[am] at h0;rw[a9];exact h0
 ·have ak:(d0Eff == d1+1)=false:=beq_false_of_ne heq
  simp only[ak,Bool.false_eq_true,↓reduceIte]
  exact jvR d0Eff d1 k ai hk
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
def uja (mode dg dStarEff k rr:ℕ):ℕ:=
 if k == 0 then 0
 else if mode == 3 then
  let halfDs:=dStarEff/2
  let halfDg:=dg/2
  let evalRq (rq:ℕ):ℕ:=
   let rre:=rr-rq
   let vk:=(2*utt halfDs (2*k+2) halfDg rre-2*dg)+dStarEff*rq
   let vp0:=ug0 0 (2*k-2) dg rre+dStarEff*(rre-dg)
   let vp:=((List.range (dStarEff+1)).map (fun d0=>
    ug0 d0 (2*k-2) dg rre+(dStarEff-d0)*(rre-dg))).foldl Nat.min vp0+dStarEff*rq
   max vk vp
  ((List.range (rr+1)).filter (fun rq=> (rr-rq) % 2 == 0)).foldl
   (fun acc rq=> Nat.min acc (evalRq rq)) (evalRq rr)
 else if mode == 1 || mode == 2 then
  let vk:=utt dStarEff (4*k+4) (dg/2) rr-2*dg
  let vp0:=ug0 0 (2*k-2) dg rr+dStarEff*(rr-dg)
  let vp:=((List.range (dStarEff+1)).map (fun d0=>
   ug0 d0 (2*k-2) dg rr+(dStarEff-d0)*(rr-dg))).foldl Nat.min vp0
  max vk vp
 else
  utt dStarEff (4*k+4) (dg/2) rr-2*dg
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
lemma kLy (mode dg dStarEff k rr:ℕ)
  (aq:0<dg) (al:0<dStarEff)
  (hdg_even:2*(dg/2)=dg) (ap:mode=3->2*(dStarEff/2)=dStarEff)
  (hk:dStarEff+3<=k):
  uja mode dg dStarEff k rr=2*dg*k+dStarEff*rr-dStarEff*dg:=by
 have aF:(k == 0)=false:=by simp;omega
 have a9:0<dg/2:=by omega
 have h2km2:dStarEff+4<=2*k-2:=by omega
 have ao: ∀ (rre:ℕ),
   ((List.range (dStarEff+1)).map (fun d0=>
    ug0 d0 (2*k-2) dg rre+(dStarEff-d0)*(rre-dg))).foldl Nat.min
     (ug0 0 (2*k-2) dg rre+dStarEff*(rre-dg))<=
   2*dg*k+dStarEff*rre-dStarEff*dg:=by
  intro rre
  have ai: ∀ (l:List ℕ) (init x:ℕ),x∈l->l.foldl Nat.min init<=x:=by
   intro l
   induction l with
   | nil=> intro _ _ hx;cases hx
   | cons a t ih=>
    intro init x hx
    simp only[List.foldl_cons,List.mem_cons] at hx ⊢
    rcases hx with rfl|ht
    ·have aI: ∀ (l':List ℕ) (z:ℕ),l'.foldl Nat.min z<=z:=by
      intro l';induction l' with
      | nil=> intro _;exact le_rfl
      | cons b bs ih'=> intro z;simp only[List.foldl_cons];exact (ih' _).trans (Nat.min_le_left _ _)
     exact (aI t _).trans (Nat.min_le_right _ _)
    ·exact ih _ x ht
  have aC:ug0 dStarEff (2*k-2) dg rre+(dStarEff-dStarEff)*(rre-dg) ∈
    (List.range (dStarEff+1)).map (fun d0=>
     ug0 d0 (2*k-2) dg rre+(dStarEff-d0)*(rre-dg)):=
   List.mem_map.mpr ⟨dStarEff,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩
  refine (ai _ _ _ aC).trans ?_
  simp only[Nat.sub_self,Nat.zero_mul,Nat.add_zero]
  unfold ug0
  have aD:dStarEff≠0:=Nat.ne_of_gt al
  have aA:dg≠0:=Nat.ne_of_gt aq
  simp only[aD,aA,↓reduceIte]
  have h0:dStarEff-(2*k-2)=0:=by omega
  rw[h0,Nat.zero_mul,Nat.add_zero]
  have h1:dStarEff*dg<=dg*(2*k-2)+dStarEff*rre:=by nlinarith
  have h2:dStarEff*dg<=2*dg*k+dStarEff*rre:=by nlinarith
  zify [h1,h2,show 2<=2*k by omega];nlinarith
 have am:uk7 dStarEff (4*k+4) (dg/2) rr 2-2*dg =
   2*dg*k+dStarEff*rr-dStarEff*dg:=by
  rw[jvP dStarEff (4*k+4) (dg/2) rr al a9 (by omega)]
  have h1:2*dStarEff*(dg/2)<=(dg/2)*(4*k+4)+dStarEff*rr:=by nlinarith
  have h2:2*dg<=(dg/2)*(4*k+4)+dStarEff*rr-2*dStarEff*(dg/2):=by
   zify [h1];nlinarith
  have h3:dStarEff*dg<=2*dg*k+dStarEff*rr:=by nlinarith
  zify [h1,h2,h3];nlinarith
 unfold uja
 simp only[aF,Bool.false_eq_true,↓reduceIte,kLw]
 by_cases hm3:mode=3
 ·subst hm3
  simp only[beq_self_eq_true,↓reduceIte]
  have hds2:2*(dStarEff/2)=dStarEff:=ap rfl
  have ab:0<dStarEff/2:=by omega
  have av: ∀ rq≤rr,
    (2*uk7 (dStarEff/2) (2*k+2) (dg/2) (rr-rq) 2-2*dg)+dStarEff*rq =
    2*dg*k+dStarEff*rr-dStarEff*dg:=by
   intro rq hrq
   rw[jvP (dStarEff/2) (2*k+2) (dg/2) (rr-rq)
    ab a9 (by omega)]
   have h1:2*(dStarEff/2)*(dg/2)<=(dg/2)*(2*k+2)+(dStarEff/2)*(rr-rq):=by nlinarith
   have h2:2*dg<=2*((dg/2)*(2*k+2)+(dStarEff/2)*(rr-rq)-2*(dStarEff/2)*(dg/2)):=by
    zify [h1];nlinarith
   have h3:dStarEff*dg<=2*dg*k+dStarEff*rr:=by nlinarith
   zify [h1,h2,h3,hrq];nlinarith
  have aj: ∀ rq≤rr,
    max ((2*uk7 (dStarEff/2) (2*k+2) (dg/2) (rr-rq) 2-2*dg)+dStarEff*rq)
     (((List.range (dStarEff+1)).map (fun d0=>
      ug0 d0 (2*k-2) dg (rr-rq)+(dStarEff-d0)*(rr-rq-dg))).foldl Nat.min
       (ug0 0 (2*k-2) dg (rr-rq)+dStarEff*(rr-rq-dg))+dStarEff*rq) =
    2*dg*k+dStarEff*rr-dStarEff*dg:=by
   intro rq hrq
   rw[av rq hrq]
   apply Nat.max_eq_left
   have aG:=ao (rr-rq)
   have h3:dStarEff*dg<=2*dg*k+dStarEff*(rr-rq):=by nlinarith
   have h4:dStarEff*dg<=2*dg*k+dStarEff*rr:=by nlinarith
   zify [h3,h4,hrq] at aG ⊢;nlinarith
  have ak: ∀ (l:List ℕ) (f:ℕ->ℕ) (C:ℕ),
    (∀ x∈l,f x=C)->l.foldl (fun acc x=> Nat.min acc (f x)) C=C:=by
   intro l f C hC
   induction l with
   | nil=> rfl
   | cons a t ih=>
    simp only[List.foldl_cons,hC a (by simp),Nat.min_self]
    exact ih (fun x hx=> hC x (by simp[hx]))
  show ((List.range (rr+1)).filter (fun rq=> (rr-rq) % 2 == 0)).foldl
   (fun acc rq=> Nat.min acc (max ((2*uk7 (dStarEff/2) (2*k+2) (dg/2) (rr-rq) 2-2*dg)+dStarEff*rq)
     (((List.range (dStarEff+1)).map (fun d0=>
      ug0 d0 (2*k-2) dg (rr-rq)+(dStarEff-d0)*(rr-rq-dg))).foldl Nat.min
       (ug0 0 (2*k-2) dg (rr-rq)+dStarEff*(rr-rq-dg))+dStarEff*rq)))
   (max ((2*uk7 (dStarEff/2) (2*k+2) (dg/2) (rr-rr) 2-2*dg)+dStarEff*rr)
     (((List.range (dStarEff+1)).map (fun d0=>
      ug0 d0 (2*k-2) dg (rr-rr)+(dStarEff-d0)*(rr-rr-dg))).foldl Nat.min
       (ug0 0 (2*k-2) dg (rr-rr)+dStarEff*(rr-rr-dg))+dStarEff*rr))=_
  rw[aj rr le_rfl]
  apply ak
  intro rq hrq
  exact aj rq (Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hrq).1))
 ·have aB:(mode == 3)=false:=beq_false_of_ne hm3
  simp only[aB,Bool.false_eq_true,↓reduceIte]
  split_ifs
  ·rw[am];exact Nat.max_eq_left (ao rr)
  ·exact am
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
noncomputable def kLq (n:ℕ) (p:ℕ->Bool):Bool:=
 Nat.rec true (fun k value=>p k && value) n
lemma kLz (n:ℕ) (p:ℕ->Bool):
  kLq n p=true↔∀ i<n,p i=true:=by
 induction n with
 | zero=> simp[kLq]
 | succ n ih=>
  change (p n && kLq n p)=true↔∀ i<n+1,p i=true
  simp only[Bool.and_eq_true,ih]
  constructor
  ·rintro ⟨hn,hlt⟩ i hi
   rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
   ·exact hlt i h
   ·exact hn
  ·intro h
   exact ⟨h n (Nat.lt_succ_self n),fun i hi=> h i (Nat.lt_succ_of_lt hi)⟩
def kLo (d m s k:ℕ):ℕ:=
 if m == 0 then 0 else uun m s-uun (m-k) (s-d)
lemma kLI (d m s k:ℕ):
  (kLo d m s k:ℤ)=ujd d m s k:=by
 unfold kLo ujd
 by_cases hm:m=0
 ·simp[hm]
 ·have a9:(m == 0)=false:=beq_false_of_ne hm
  simp only[a9,Bool.false_eq_true,↓reduceIte]
  have ab:uun (m-k) (s-d)<=uun m s:=by
   rw[u8M,u8M]
   exact (jvy (Nat.sub_le m k)).trans (jvz (Nat.sub_le s d))
  exact Nat.cast_sub ab
lemma kLJ (a b:ℕ):
  ((a-b:ℕ):ℤ)=max (0:ℤ) ((a:ℤ)-(b:ℤ)):=by
 by_cases h:b<=a
 ·rw[Nat.cast_sub h,max_eq_right (by omega)]
 ·rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left (by omega)]
lemma kLK (ua vg vh1 vh2 k rr:ℕ) (hrr:rr<=2*k):
  ua-(vg*rr+vh1*(2*k-1-rr)+vh2*(2*k-2-rr))<=
   ua-max (min vg vh1*(2*k-1)) (min vg (vh1+vh2)*(2*k-2)):=by
 have h1:min vg vh1*(2*k-1)<=vg*rr+vh1*(2*k-1-rr):=by
  by_cases hr:rr<=2*k-1
  ·have a9:rr+(2*k-1-rr)=2*k-1:=by omega
   have ha:min vg vh1*rr<=vg*rr:=Nat.mul_le_mul_right rr (Nat.min_le_left _ _)
   have hb:min vg vh1*(2*k-1-rr)<=vh1*(2*k-1-rr):=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
   conv_lhs=> rw[← a9,mul_add]
   exact Nat.add_le_add ha hb
  ·have ab:2*k-1<=rr:=by omega
   calc
    min vg vh1*(2*k-1)<=vg*(2*k-1):=Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    _<=vg*rr:=Nat.mul_le_mul_left vg ab
    _<=vg*rr+vh1*(2*k-1-rr):=Nat.le_add_right _ _
 have h2:min vg (vh1+vh2)*(2*k-2)<=vg*rr+vh1*(2*k-1-rr)+vh2*(2*k-2-rr):=by
  have ai:vg*rr+(vh1+vh2)*(2*k-2-rr)<=
    vg*rr+vh1*(2*k-1-rr)+vh2*(2*k-2-rr):=by
   have hsub:2*k-2-rr<=2*k-1-rr:=by omega
   have hm:=Nat.mul_le_mul_left vh1 hsub
   rw[add_mul];omega
  refine le_trans ?_ ai
  by_cases hr:rr<=2*k-2
  ·have a9:rr+(2*k-2-rr)=2*k-2:=by omega
   have ha:min vg (vh1+vh2)*rr<=vg*rr:=Nat.mul_le_mul_right rr (Nat.min_le_left _ _)
   have hb:min vg (vh1+vh2)*(2*k-2-rr)<=(vh1+vh2)*(2*k-2-rr):=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
   conv_lhs=> rw[← a9,mul_add]
   exact Nat.add_le_add ha hb
  ·have ab:2*k-2<=rr:=by omega
   calc
    min vg (vh1+vh2)*(2*k-2)<=vg*(2*k-2):=Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    _<=vg*rr:=Nat.mul_le_mul_left vg ab
    _<=vg*rr+(vh1+vh2)*(2*k-2-rr):=Nat.le_add_right _ _
 have aj:max (min vg vh1*(2*k-1)) (min vg (vh1+vh2)*(2*k-2))<=
   vg*rr+vh1*(2*k-1-rr)+vh2*(2*k-2-rr):=
  max_le (h1.trans (Nat.le_add_right _ _)) h2
 exact Nat.sub_le_sub_left aj ua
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
def row (n a d:ℕ):ℕ :=
 let t:=min n (a / d+1)
 t*a - (t*(t - 1) / 2)*d
theorem row_eq (n a d:ℕ) (hd:0 < d) :
  (row n a d:ℤ) = ∑ i ∈ Finset.range n,max 0 ((a:ℤ) - ↑(i*d)):=by
 let t:=min n (a / d+1)
 have small (i:ℕ) (hi:i ∈ Finset.range t):i*d<=a:=by
  apply (Nat.le_div_iff_mul_le hd).mp
  exact Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right _ _))
 have bound:t*(t-1) / 2*d<=t*a:=by
  rw [← Finset.sum_range_id,Finset.sum_mul]
  simpa using Finset.sum_le_sum (s:=Finset.range t) (g:=fun _ => a) small
 change ((t*a-t*(t-1)/2*d:ℕ):ℤ)=_
 rw [Int.natCast_sub bound,← Finset.sum_range_id,Finset.sum_mul]
 calc
  _ = ∑ i ∈ Finset.range t,((a:ℤ) - ↑(i*d)):=by
    rw [Finset.sum_sub_distrib]
    simp
  _ = ∑ i ∈ Finset.range t,max 0 ((a:ℤ) - ↑(i*d)):=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [max_eq_right (sub_nonneg.mpr (Int.ofNat_le.mpr (small i hi)))]
  _=_:=by
    apply Finset.sum_subset (Finset.range_mono (min_le_left _ _))
    intro i hi hn
    have big:a < i*d:=by
     by_contra! h
     exact hn (Finset.mem_range.mpr (lt_min (Finset.mem_range.mp hi)
      (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr h))))
    exact max_eq_left (sub_nonpos.mpr (Int.ofNat_le.mpr big.le))
def fold (f:ℕ -> ℕ):ℕ -> ℕ
  | 0 => 0
  | n+1 => fold f n+f n
theorem fold_eq (f:ℕ -> ℕ) (n:ℕ):fold f n = ∑ i ∈ Finset.range n,f i:=by
  induction n with
  | zero => simp [fold]
  | succ n ih => rw [fold,ih,Finset.sum_range_succ]
def sharp (w cap s:ℕ) (z den:ℤ):ℤ :=
 let D:=den.toNat
 let topZ:=(z+2*den).toNat
 let cost (k r:ℕ):=(k*(w-1)+r*w)*D
 let part (k r:ℕ):=row (cap/(2*w)+1) (topZ-cost k r) (2*w*D)
 4*w*den*(fold (fun k => part k 0+if k < s then part k 1 else 0) (s+1):ℕ)
theorem sharp_eq (w cap s:ℕ) (z den:ℤ) (hw:0 < w) (hd:0 < den) :
  sharp w cap s z den=jvw w cap s z den:=by
 have dpos:0 < 2*w*den.toNat:=by
  have:0 < den.toNat:=by omega
  positivity
 have step (k r:ℕ) :
   (row (cap/(2*w)+1) ((z+2*den).toNat-(k*(w-1)+r*w)*den.toNat) (2*w*den.toNat):ℤ)
   = ∑ b ∈ Finset.range (cap/(2*w)+1),max 0 (z-↑(k*(w-1)+r*w+2*b*w)*den+2*den):=by
  rw [row_eq _ _ _ dpos]
  apply Finset.sum_congr rfl
  intro b _
  have e:z-↑(k*(w-1)+r*w+2*b*w)*den+2*den =
    z+2*den - ↑((k*(w-1)+r*w)*den.toNat) - ↑(b*(2*w*den.toNat)):=by
   rw [Int.natCast_add,Int.natCast_mul (k*(w-1)+r*w),Int.natCast_mul b,
     Int.natCast_mul (2*w),Int.toNat_of_nonneg hd.le]
   push_cast
   ring
  rw [e]
  omega
 unfold sharp jvw
 dsimp only
 rw [fold_eq,Nat.cast_sum]
 congr 1
 apply Finset.sum_congr rfl
 intro k hk
 have h:k<=s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
 rw [Finset.sum_range_succ,Finset.sum_range_one,Nat.cast_add,Nat.add_zero k,
   if_pos h,step]
 split <;> rename_i q
 ·rw [if_pos (show k+1<=s by omega),step]
 ·rw [if_neg (show ¬ k+1<=s by omega),Nat.cast_zero]
end ProximityPrize.SubmissionBinaryLower.uz0
namespace ProximityPrize.SubmissionBinaryLower.uz0
open ubi
def exactAt (w W u:ℕ):ℕ :=
 if u<=W then
  let t:=W-u
  let b:=t/(2*w)
  (b+1)*(t/2+1)-w*b*(b+1)/2
 else 0
def exactCount (w W s:ℕ):ℕ :=
 fold (fun k => exactAt w W (k*(w-1)) +
  if k < s then exactAt w W (k*(w-1)+w) else 0) (s+1)
theorem uAEt (w W s:ℕ):exactCount w W s=udw w W s:=by
 unfold exactCount udw
 rw [fold_eq]
 apply Finset.sum_congr rfl
 intro k hk
 have h:k<=s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
 rw [Finset.sum_range_succ,Finset.sum_range_one,Nat.add_zero k,if_pos h,
   zero_mul,add_zero,one_mul]
 rfl
end ProximityPrize.SubmissionBinaryLower.uz0
end UnitQuotRows67
