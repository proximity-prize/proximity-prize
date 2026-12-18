import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart5
set_option Elab.async false
section
section
/-! The 237 published Table 4 parameter regions are independent of the
choice of surplus witness. A cover selects a region in one of the five
gap intervals, or the single interval that covers all gaps. -/
namespace ProximityPrize.SubmissionBinaryLower.B6407GridProfile
open B6407T4Rows B6407IntFarkas
abbrev Branch:=Sum T4ABranch T4BBranch
structure Key where
 branch:Branch
 cLoNum:ℕ
 cLoDen:ℕ
 cHiNum:ℕ
 cHiDen:ℕ
 gap:ℕ×ℕ×ℕ×ℕ
 deriving DecidableEq
def hi (k:Key):ℚ:=k.cHiNum/k.cHiDen
end ProximityPrize.SubmissionBinaryLower.B6407GridProfile
end
section
open ProximityPrize.SubmissionBinaryLower B6407GridProfile B6407T4Rows
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace Native6407Grid
end Native6407Grid
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407ParityT3
open Polynomial B6401ContactKerD B6401KerDOrders B6401KerD2 B6401SmallAlg
open scoped BigOperators
set_option maxHeartbeats 600000
local notation (priority := high) "X" => Polynomial.X
/-- Strengthen the leading-coefficient charge in the degree-eight gcd branch. -/
def charge (d₂ dg d₁ r:ℕ):ℕ:=
 if d₂=8∧dg=8∧d₁=9 then max (r-dg) (r%2) else r-dg
theorem charge_eq_sub_of_ge (d₂ dg d₁ r:ℕ) (h:dg≤ r):
  charge d₂ dg d₁ r=r-dg:=by
 unfold charge
 split_ifs with shape
 ·rw [max_eq_left]
  have hd:=shape.2.1
  rcases eq_or_lt_of_le h with he | hl
  ·omega
  ·omega
 ·rfl
theorem charge_grows (d₂ dg d₁ r₀ r₁ step:ℕ) (hr:r₀≤ r₁) (hc:step=r₁-r₀)
  (hinge:0< step→dg≤ r₀):
  charge d₂ dg d₁ r₀+step≤ charge d₂ dg d₁ r₁:=by
 by_cases zero:step=0
 ·have eq:r₀=r₁:=by omega
  rw [zero,add_zero,eq]
 ·have lo:=hinge (Nat.pos_of_ne_zero zero)
  rw [charge_eq_sub_of_ge _ _ _ _ lo,charge_eq_sub_of_ge _ _ _ _ (lo.trans hr)]
  omega
private theorem content_zero_order {F:Type*} [Field F] (x y:F) (p:F[X])
  (nonroot:p.eval x≠0):
  biMult x y (C p:BiPoly F)=0:=by
 by_contra! nz
 have low:=biMultGE_biMult x y (C p:BiPoly F)
 have h:=low 0 0 (by simpa using Nat.pos_of_ne_zero nz)
 have eq:((shiftBi x y (C p:BiPoly F)).coeff 0).coeff 0=p.eval x:=by
  unfold shiftBi
  rw [Polynomial.map_C,Polynomial.C_comp,Polynomial.coeff_C_zero]
  change (p.comp (C x+Polynomial.X)).coeff 0=p.eval x
  rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp]
  simp
 exact nonroot (eq ▸ h)
/-- The same leading coefficient pays for the excess order and for odd fitted multiplicities. -/
theorem leading_budget {F J:Type*} [Field F] [CharP F 2] [Fintype J] [DecidableEq J]
  (w:ℕ) (x:J ↪ F) (y:J→F) (k:J→ℕ) (p:F[X]) (g₀:BiPoly F)
  (hp:p≠0) (hg₀:g₀≠0)
  (even: ∀ j i,(g₀.coeff j).coeff i≠0→i%2=0∧j%2=0):
  let g:=C p*g₀
  let r (i:J):=min (2*k i) (biMult (x i) (y i) g)
  (∑ i,max (r i-g.natDegree) (r i%2))≤wdegBi w g-g.natDegree*w:=by
 intro g r
 have hg:g≠0:=mul_ne_zero (C_ne_zero.mpr hp) hg₀
 have lc:g.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr hg
 have squareOrder i:=biMult_even_of_in_X2_Y2 (x i) (y i) g₀ even
 have point i (_:i∈(Finset.univ:Finset J)):
   (X-C (x i))^max (r i-g.natDegree) (r i%2) ∣ g.leadingCoeff:=by
  rcases le_total (r i-g.natDegree) (r i%2) with h | h
  ·rw [max_eq_right h]
   by_cases par:r i%2=0
   ·rw [par,pow_zero]
    exact one_dvd _
   ·have root:p.eval (x i)=0:=by
     by_contra nonroot
     have hc:=content_zero_order (x i) (y i) p nonroot
     have hmul:=biMult_mul (x i) (y i) (C_ne_zero.mpr hp) hg₀
     change biMult (x i) (y i) g=_ at hmul
     rw [hc,zero_add] at hmul
     unfold r at par
     rw [hmul] at par
     have evenOrder:=squareOrder i
     omega
    have one:r i%2=1:=by omega
    rw [one,pow_one]
    change X-C (x i) ∣ (C p*g₀).leadingCoeff
    rw [leadingCoeff_mul,leadingCoeff_C]
    exact dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr root) _
  ·rw [max_eq_left h]
   apply pow_dvd_leadingCoeff_of_biMultGE (x i) (y i) g _ _ rfl
   intro a b hab
   exact biMultGE_biMult _ _ _ a b (hab.trans_le (Nat.min_le_right _ _))
 have wd:g.leadingCoeff.natDegree≤ wdegBi w g-g.natDegree*w:=by
  have hnz:=leadingCoeff_ne_zero.mpr lc
  have h:=(wdegBi_le_iff w _ g).mp le_rfl g.natDegree _ hnz
  omega
 exact (sum_ord_univariate_le x Finset.univ g.leadingCoeff lc _ point).trans wd
end ProximityPrize.SubmissionBinaryLower.B6407ParityT3
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407SharpQuotient
open B6401ContactKerD
open B6401Params
open B6407HybridP64 (A)
open scoped BigOperators
set_option maxHeartbeats 1000000
/-- A convex cofactor dimension majorant retaining the individual parity blocks.
The global weight bounds the range of even ordinate indices. -/
def upper (w cap s:ℕ) (z:ℚ):ℚ:=
 ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2,
  if k+r≤ s then ∑ b∈Finset.range (cap/(2*w)+1),
   max 0 ((z-((k*(w-1)+r*w+2*b*w:ℕ):ℚ))/2+1)
  else 0
theorem upper_sound (w cap W s:ℕ) (z:ℚ) (hw:0< w)
  (hc:W≤ cap) (hz:(W:ℚ)≤ z):(varsKerDExact w W s:ℚ)≤ upper w cap s z:=by
 unfold varsKerDExact upper
 rw [Nat.cast_sum]
 apply Finset.sum_le_sum
 intro k _
 rw [Nat.cast_sum]
 apply Finset.sum_le_sum
 intro r _
 split_ifs with span
 ·set c:=k*(w-1)+r*w
  by_cases h:c≤ W
  ·simp only [h, ↓reduceIte]
   rw [←sum_parity_block_eq w (W-c) hw,Nat.cast_sum]
   have extend:Finset.range ((W-c)/(2*w)+1) ⊆ Finset.range (cap/(2*w)+1):=
    Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right ((Nat.sub_le _ _).trans hc)))
   refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg extend (by
    intro i _ _
    exact le_max_left _ _))
   intro b hb
   have hb':b≤(W-c)/(2*w):=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
   have hbw:2*b*w≤ W-c:=by
    rw [show 2*b*w=b*(2*w) by ring]
    exact (Nat.mul_le_mul_right _ hb').trans (Nat.div_mul_le_self _ _)
   have div:=Nat.div_mul_le_self (W-c-2*b*w) 2
   have dq:(((W-c-2*b*w)/2:ℕ):ℚ)*2≤((W-c-2*b*w:ℕ):ℚ):=by exact_mod_cast div
   rw [Nat.cast_sub hbw,Nat.cast_sub h] at dq
   push_cast at dq
   apply le_max_of_le_right
   push_cast
   linarith only [dq,hz]
  ·simp only [h, ↓reduceIte,Nat.cast_zero]
   exact Finset.sum_nonneg (fun _ _=> le_max_left _ _)
 ·simp
private theorem hinge_convex (c x y t:ℚ) (h0:0≤ t) (h1:t≤1):
  max 0 ((((1-t)*x+t*y)-c)/2+1) ≤
   (1-t)*max 0 ((x-c)/2+1)+t*max 0 ((y-c)/2+1):=by
 have nh:0≤1-t:=by linarith
 apply max_le
 ·positivity
 ·have hx:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((x-c)/2+1)) nh
  have hy:=mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((y-c)/2+1)) h0
  nlinarith only [hx,hy]
theorem upper_convex (w cap s:ℕ) (x y t:ℚ) (h0:0≤ t) (h1:t≤1):
  upper w cap s ((1-t)*x+t*y)≤(1-t)*upper w cap s x+t*upper w cap s y:=by
 unfold upper
 simp only [Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro k _
 apply Finset.sum_le_sum
 intro r _
 split_ifs
 ·simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _=> hinge_convex _ x y t h0 h1)
 ·simp
def upperNum (w cap s:ℕ) (z den:ℤ):ℤ:=
 4*w*den*(∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2,
  if k+r≤ s then ∑ b∈Finset.range (cap/(2*w)+1),
   max 0 (z-((k*(w-1)+r*w+2*b*w:ℕ):ℤ)*den+2*den)
  else 0)
theorem upperNum_eq (w cap s:ℕ) (z den:ℤ) (hw:0< w) (hd:0< den):
  (upperNum w cap s z den:ℚ)/((8*(w:ℤ)*den*den:ℤ):ℚ)=upper w cap s ((z:ℚ)/den):=by
 have hq:(0:ℚ)< den:=by exact_mod_cast hd
 have qw:(0:ℚ)< w:=by exact_mod_cast hw
 unfold upperNum upper
 push_cast
 rw [show ∀ a:ℚ,4*(w:ℚ)*(den:ℚ)*a/(8*w*den*den)=a/(2*(den:ℚ)) from by
  intro a
  field_simp [hq.ne',qw.ne']
  <;> ring]
 simp only [Finset.sum_div]
 apply Finset.sum_congr rfl
 intro k _
 apply Finset.sum_congr rfl
 intro r _
 split_ifs
 ·rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw [←max_div_div_right (by positivity:(0:ℚ)≤2*(den:ℚ)),zero_div]
  congr 1
  field_simp [hq.ne']
  <;> ring
 ·simp
def upperSafe (w cap s:ℕ) (z:ℚ):=max 1 (upper w cap s z)
def upperSafeNum (w cap s:ℕ) (z den:ℤ):=
 max (8*(w:ℤ)*den*den) (upperNum w cap s z den)
theorem upperSafe_convex (w cap s:ℕ) (x y t:ℚ) (h0:0≤ t) (h1:t≤1):
  upperSafe w cap s ((1-t)*x+t*y)≤(1-t)*upperSafe w cap s x+t*upperSafe w cap s y:=by
 unfold upperSafe
 have hn:=sub_nonneg.mpr h1
 apply max_le
 ·have a:=mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s x)) hn
  have b:=mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s y)) h0
  nlinarith only [a,b]
 ·have a:=mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s x)) hn
  have b:=mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s y)) h0
  linarith only [upper_convex w cap s x y t h0 h1,a,b]
theorem upperSafeNum_eq (w cap s:ℕ) (z den:ℤ) (hw:0< w) (hd:0< den):
  (upperSafeNum w cap s z den:ℚ)/((8*(w:ℤ)*den*den:ℤ):ℚ)=upperSafe w cap s ((z:ℚ)/den):=by
 have pos:0<((8*(w:ℤ)*den*den:ℤ):ℚ):=by positivity
 unfold upperSafeNum upperSafe
 rw [Int.cast_max,←max_div_div_right pos.le,div_self pos.ne',upperNum_eq w cap s z den hw hd]
def enabled (d m s:ℕ):Bool:=decide (d=2∧m=8∧s=6)
end ProximityPrize.SubmissionBinaryLower.B6407SharpQuotient
end
section
section
set_option maxHeartbeats 2400000
/-!
# Pure-`Int` Kernel-`decide` Verifiers for Tables 1, 2, 3, and 3-2B (`B6407IntSmallCerts`)
Every checker in this module uses ONLY exact `Int`/`Nat` arithmetic (ZERO `ℚ`, ZERO `Nat.gcd`)
so that all 2,088 certificates across Tables 1, 2, 3, and 3-2B verify instantaneously via kernel
`decide` (zero `native_decide`, standard axioms only!).
Soundness theorems bridge directly to:
- `B6407SharpQuotient.vquotLbQ d m s c` (via `B6407SharpQuotient.vquotNum`/`vquotDen` and `B6407SharpQuotient.vquotLbQ_ge_secant`),
- `rankDiffQ d m s k` (with proved global convexity `rankKerD_convex` handling ALL unbounded `k : ℕ`!),
- `checkCapWitness` (already proved sound in `B6407IntFarkas`).
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6407IntSmallCerts
open B6401Params B6401ContactKerD B6407FarkasVerifier B6401ResultantOrd B6407IntFarkas
open scoped BigOperators
/-! ### Part 0: Global convexity of `rankKerD` in `m` and exact `resOrdWeighted` large-`mf` closed form -/
lemma linear_interp_eq {a b x:ℚ} (h:a < b):
  x=(1 - (x - a)/(b - a))*a+((x - a)/(b - a))*b:=by
 have hne:b - a≠0:=(sub_pos.mpr h).ne'
 field_simp [hne];ring
lemma resOrdExact_4_2_grow (a0 d0 p q2 r:ℕ)
  (ha:0 < p+r→5≤a0) (hd:0 < q2+r→2≤d0):
  resOrdExact 4 (a0 - 1) 2 d0+2*p+4*q2+6*r ≤
   resOrdExact 4 (a0+p+r - 1) 2 (d0+q2+r):=by
 unfold resOrdExact;simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
 by_cases hpr:p+r=0
 ·by_cases hqr:q2+r=0
  ·have:p=0∧q2=0∧r=0:=by omega
   rcases this with ⟨rfl,rfl,rfl⟩;simp
  ·have hd2:=hd (Nat.pos_of_ne_zero hqr)
   have:p=0∧r=0:=by omega
   rcases this with ⟨rfl,rfl⟩
   rw [show 2 - d0=0 by omega,show 2 - (d0+q2+0)=0 by omega]
   simp only [mul_zero,add_zero];omega
 ·have ha5:=ha (Nat.pos_of_ne_zero hpr)
  by_cases hqr:q2+r=0
  ·have:q2=0∧r=0:=by omega
   rcases this with ⟨rfl,rfl⟩
   rw [show 4 - (a0 - 1)=0 by omega,show 4 - (a0+p+0 - 1)=0 by omega]
   simp only [zero_mul,add_zero];omega
  ·have hd2:=hd (Nat.pos_of_ne_zero hqr)
   rw [show 4 - (a0 - 1)=0 by omega,show 4 - (a0+p+r - 1)=0 by omega]
   simp only [zero_mul,add_zero];omega
lemma convex_comb_lt {t a b B:ℚ} (ht0:0≤t) (ht1:t≤1) (ha:a < B) (hb:b < B):
  (1 - t)*a+t*b < B:=by
 by_cases ht:t=0
 ·subst ht;linarith
 ·have htpos:0 < t:=lt_of_le_of_ne ht0 (Ne.symm ht)
  have h1:(1 - t)*a≤(1 - t)*B:=mul_le_mul_of_nonneg_left ha.le (by linarith)
  have h2:t*b < t*B:=mul_lt_mul_of_pos_left hb htpos
  linarith
lemma rankKerD_mono_s {m s₁ s₂:ℕ} (h:s₁≤s₂):rankKerD m s₁≤rankKerD m s₂:=by
 unfold rankKerD
 have hsub:Finset.range (min (s₁+1) m) ⊆ Finset.range (min (s₂+1) m):=
  Finset.range_mono (by omega)
 calc
  ∑ q∈Finset.range (min (s₁+1) m),_
   ≤ ∑ q∈Finset.range (min (s₁+1) m),
     ((m - q)*(m - q+1)/2 +
      (if q+1≤s₂ then (m - q)*(m - q+1)/2 else 0) +
      if q+2≤s₂ then (s₂ - 1 - q)*(m - q) else 0):=by
    apply Finset.sum_le_sum;intro q _
    have hmul:(s₁ - 1 - q)*(m - q)≤(s₂ - 1 - q)*(m - q):=
     Nat.mul_le_mul_right _ (by omega)
    apply Nat.add_le_add
    ·apply Nat.add_le_add le_rfl
     by_cases h1:q+1≤s₁
     ·rw [if_pos h1,if_pos (by omega)]
     ·rw [if_neg h1];exact Nat.zero_le _
    ·by_cases h2:q+2≤s₁
     ·rw [if_pos h2,if_pos (by omega)];exact hmul
     ·rw [if_neg h2];exact Nat.zero_le _
  _ ≤ ∑ q∈Finset.range (min (s₂+1) m),_:=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> Nat.zero_le _)
/-- Exact first difference `rankKerD (m + 1) s - rankKerD m s` in `ℕ`. -/
def rankKerDStep (m s:ℕ):ℕ:=
 ∑ q∈Finset.range (min (s+1) (m+1)),
  ((m+1 - q)+(if q+1≤s then (m+1 - q) else 0) +
   (if q+2≤s then (s - 1 - q) else 0))
lemma rankKerD_succ_eq (m s:ℕ):
  rankKerD (m+1) s=rankKerD m s+rankKerDStep m s:=by
 unfold rankKerD rankKerDStep
 by_cases hsm:s+1≤m
 ·have h1:min (s+1) (m+1)=s+1:=min_eq_left (by omega)
  have h2:min (s+1) m=s+1:=min_eq_left hsm
  rw [h1,h2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro q hq
  have hqm:q < m:=by simp only [Finset.mem_range] at hq;omega
  have htri:(m+1 - q)*(m+1 - q+1)/2=(m - q)*(m - q+1)/2+(m+1 - q):=by
   have heq:m+1 - q=(m - q)+1:=by omega
   rw [heq]
   have hnum:((m - q)+1)*((m - q)+1+1)=(m - q)*((m - q)+1)+2*((m - q)+1):=by ring
   rw [hnum,Nat.add_mul_div_left _ _ (by norm_num)]
  have hlin:(s - 1 - q)*(m+1 - q)=(s - 1 - q)*(m - q)+(s - 1 - q):=by
   have heq:m+1 - q=(m - q)+1:=by omega
   rw [heq,Nat.mul_succ]
  simp only [htri,hlin]
  split_ifs <;> omega
 ·have h1:min (s+1) (m+1)=m+1:=min_eq_right (by omega)
  have h2:min (s+1) m=m:=min_eq_right (by omega)
  rw [h1,h2,Finset.sum_range_succ,Finset.sum_range_succ]
  have hsum:
    (∑ q∈Finset.range m,
     ((m+1 - q)*(m+1 - q+1)/2 +
      (if q+1≤s then (m+1 - q)*(m+1 - q+1)/2 else 0) +
      if q+2≤s then (s - 1 - q)*(m+1 - q) else 0)) =
    (∑ q∈Finset.range m,
     ((m - q)*(m - q+1)/2 +
      (if q+1≤s then (m - q)*(m - q+1)/2 else 0) +
      if q+2≤s then (s - 1 - q)*(m - q) else 0)) +
    (∑ q∈Finset.range m,
     ((m+1 - q)+(if q+1≤s then (m+1 - q) else 0) +
      if q+2≤s then (s - 1 - q) else 0)):=by
   rw [← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl;intro q hq
   have hqm:q < m:=Finset.mem_range.mp hq
   have htri:(m+1 - q)*(m+1 - q+1)/2=(m - q)*(m - q+1)/2+(m+1 - q):=by
    have heq:m+1 - q=(m - q)+1:=by omega
    rw [heq]
    have hnum:((m - q)+1)*((m - q)+1+1)=(m - q)*((m - q)+1)+2*((m - q)+1):=by ring
    rw [hnum,Nat.add_mul_div_left _ _ (by norm_num)]
   have hlin:(s - 1 - q)*(m+1 - q)=(s - 1 - q)*(m - q)+(s - 1 - q):=by
    have heq:m+1 - q=(m - q)+1:=by omega
    rw [heq,Nat.mul_succ]
   simp only [htri,hlin]
   split_ifs <;> omega
  rw [hsum]
  have hm1:m+1 - m=1:=by omega
  simp only [hm1,Nat.mul_one,show 1*(1+1)/2=1 by rfl]
  split_ifs <;> omega
lemma rankKerDStep_mono (m s:ℕ):rankKerDStep m s≤rankKerDStep (m+1) s:=by
 unfold rankKerDStep
 have hsub:Finset.range (min (s+1) (m+1)) ⊆ Finset.range (min (s+1) (m+2)):=
  Finset.range_mono (by omega)
 calc
  ∑ q∈Finset.range (min (s+1) (m+1)),_
   ≤ ∑ q∈Finset.range (min (s+1) (m+1)),
     ((m+2 - q)+(if q+1≤s then (m+2 - q) else 0) +
      if q+2≤s then (s - 1 - q) else 0):=by
    apply Finset.sum_le_sum;intro q _
    split_ifs <;> omega
  _ ≤ ∑ q∈Finset.range (min (s+1) (m+2)),_:=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=> Nat.zero_le _)
/-- Monotonicity of `rankKerD m s` in `m`. -/
lemma rankKerD_mono_m {m₁ m₂ s:ℕ} (h:m₁≤m₂):rankKerD m₁ s≤rankKerD m₂ s:=by
 induction h with
 | refl=> exact le_rfl
 | @step n _ ih=>
  rw [rankKerD_succ_eq]
  omega
/-- Global discrete convexity of `m ↦ rankKerD m s`: second difference is `≥ 0`! -/
lemma rankKerD_second_diff (m s:ℕ):
  2*rankKerD (m+1) s≤rankKerD m s+rankKerD (m+2) s:=by
 have h1:=rankKerD_succ_eq m s
 have h2:=rankKerD_succ_eq (m+1) s
 have h3:=rankKerDStep_mono m s
 rw [show m+2=(m+1)+1 from rfl,h2,h1]
 omega
/-- Global concavity of `k ↦ rankDiffQ d m s k` for all `k ≥ K0 ≥ 1`! -/
theorem rankDiffQ_le_linear_tail (d m s K0 k:ℕ) (hK0:1≤K0) (hk:K0≤k):
  rankDiffQ d m s k ≤
   rankDiffQ d m s K0+(rankDiffQ d m s K0 - rankDiffQ d m s (K0 - 1))*((k - K0:ℕ):ℚ):=by
 have hstep_dec: ∀ j:ℕ,
   (rankKerD (m - j) (s - d):ℤ) - (rankKerD (m - (j+1)) (s - d):ℤ) ≥
   (rankKerD (m - (j+1)) (s - d):ℤ) - (rankKerD (m - (j+2)) (s - d):ℤ):=by
  intro j
  by_cases hj:j+2≤m
  ·have h1:m - (j+1)=(m - (j+2))+1:=by omega
   have h2:m - j=(m - (j+2))+2:=by omega
   rw [h1,h2]
   have hcvx:=rankKerD_second_diff (m - (j+2)) (s - d)
   omega
  ·by_cases hj1:j+1≤m
   ·have h0:m - (j+2)=0:=by omega
    have h1:m - (j+1)=0:=by omega
    have h2:m - j=1:=by omega
    rw [h0,h1,h2]
    have hmono:rankKerD 0 (s - d)≤rankKerD 1 (s - d):=rankKerD_mono_m (by omega)
    omega
   ·have h0:m - (j+2)=0:=by omega
    have h1:m - (j+1)=0:=by omega
    have h2:m - j=0:=by omega
    rw [h0,h1,h2]
 -- By induction on t = k - K0, rankKerD(m - (K0 + t)) ≥ rankKerD(m - K0) - t * (rankKerD(m - (K0-1)) - rankKerD(m - K0))
 have hstep_le: ∀ t:ℕ,
   (rankKerD (m - (K0+t)) (s - d):ℤ) - (rankKerD (m - (K0+t+1)) (s - d):ℤ) ≤
   (rankKerD (m - (K0 - 1)) (s - d):ℤ) - (rankKerD (m - K0) (s - d):ℤ):=by
  intro t
  induction t with
  | zero=>
   have hK:K0=(K0 - 1)+1:=by omega
   have hK1:K0+1=(K0 - 1)+2:=by omega
   simpa only [Nat.add_zero, ← hK, ← hK1] using hstep_dec (K0 - 1)
  | succ t ih=>
   have h1:=hstep_dec (K0+t)
   have h2:K0+(t+1)=K0+t+1:=by omega
   have h3:K0+t+1+1=K0+t+2:=by omega
   rw [h2,h3];omega
 have hind: ∀ t:ℕ,
   (rankKerD (m - K0) (s - d):ℤ) - (rankKerD (m - (K0+t)) (s - d):ℤ) ≤
   (t:ℤ)*((rankKerD (m - (K0 - 1)) (s - d):ℤ) - (rankKerD (m - K0) (s - d):ℤ)):=by
  intro t
  induction t with
  | zero=> simp
  | succ t ih=>
   have hs:=hstep_le t
   have h1:K0+(t+1)=K0+t+1:=by omega
   rw [h1];push_cast;linarith
 have hk_eq:K0+(k - K0)=k:=by omega
 have hZ:=hind (k - K0)
 rw [hk_eq] at hZ
 have hQ:((rankKerD (m - K0) (s - d):ℚ) - (rankKerD (m - k) (s - d):ℚ)) ≤
   ((k - K0:ℕ):ℚ)*((rankKerD (m - (K0 - 1)) (s - d):ℚ) - (rankKerD (m - K0) (s - d):ℚ)):=by
  exact_mod_cast hZ
 unfold rankDiffQ
 by_cases hm0:m=0
 ·subst hm0;simp
 ·have hle_k:rankKerD (m - k) (s - d)≤rankKerD m s:=
   (rankKerD_mono_m (Nat.sub_le m k)).trans (rankKerD_mono_s (Nat.sub_le s d))
  have hle_K0:rankKerD (m - K0) (s - d)≤rankKerD m s:=
   (rankKerD_mono_m (Nat.sub_le m K0)).trans (rankKerD_mono_s (Nat.sub_le s d))
  have hle_K0m:rankKerD (m - (K0 - 1)) (s - d)≤rankKerD m s:=
   (rankKerD_mono_m (Nat.sub_le m (K0 - 1))).trans (rankKerD_mono_s (Nat.sub_le s d))
  rw [Nat.cast_sub hle_k,Nat.cast_sub hle_K0,Nat.cast_sub hle_K0m]
  have hm2:(0:ℚ) < (m:ℚ)*(m:ℚ):=by
   have:(0:ℚ) < (m:ℚ):=by exact_mod_cast Nat.pos_of_ne_zero hm0
   positivity
  rw [show (((rankKerD m s:ℚ) - (rankKerD (m - K0) (s - d):ℚ))/((m:ℚ)*(m:ℚ)) +
    (((rankKerD m s:ℚ) - (rankKerD (m - K0) (s - d):ℚ))/((m:ℚ)*(m:ℚ)) -
     ((rankKerD m s:ℚ) - (rankKerD (m - (K0 - 1)) (s - d):ℚ))/((m:ℚ)*(m:ℚ))) *
    ((k - K0:ℕ):ℚ)) =
    (((rankKerD m s:ℚ) - (rankKerD (m - K0) (s - d):ℚ)) +
     ((rankKerD (m - (K0 - 1)) (s - d):ℚ) - (rankKerD (m - K0) (s - d):ℚ))*((k - K0:ℕ):ℚ)) /
    ((m:ℚ)*(m:ℚ)) by ring]
  exact div_le_div_of_nonneg_right (by linarith) hm2.le
/-- Exact closed form of `resOrdWeighted df mf dg mg 2` whenever `0 < df`, `0 < dg`, and `2 * df ≤ mf`!
All `df * dg` gains from `f` equal `2`, and EVERY gain in `allGainsSorted` is `≤ 2`, so the top
`df * dg` gains sum to `2 * df * dg`! -/
theorem resOrdWeighted_eq_of_two_mul_le (df mf dg mg:ℕ) (hdf_pos:0 < df) (hdg_pos:0 < dg)
  (hmf:2*df≤mf):
  resOrdWeighted df mf dg mg 2=dg*mf+df*mg - 2*df*dg:=by
 have hdf:df≠0:=Nat.ne_of_gt hdf_pos
 have hdg:dg≠0:=Nat.ne_of_gt hdg_pos
 unfold resOrdWeighted
 simp only [hdf,hdg, ↓reduceIte]
 suffices htop:((allGainsSorted df mf dg mg 2).take (df*dg)).sum=2*df*dg by
  rw [htop]
 set L:=allGainsSorted df mf dg mg 2
 have hperm:L.Perm ((List.range df).flatMap (fun i=> List.replicate dg (stepGain mf 2 i)) ++
   (List.range dg).flatMap (fun j=> List.replicate df (stepGain mg 2 j))):=
  List.mergeSort_perm _ _
 have hle2_all: ∀ x∈L,x≤2:=by
  intro x hx
  have hx':=hperm.subset hx
  simp only [List.mem_append,List.mem_flatMap,List.mem_range,List.mem_replicate] at hx'
  rcases hx' with ⟨i,_,_,rfl⟩ | ⟨j,_,_,rfl⟩ <;> (unfold stepGain;omega)
 have hgf_eq:(List.range df).flatMap (fun i=> List.replicate dg (stepGain mf 2 i)) =
   List.replicate (df*dg) 2:=by
  have hstep: ∀ i∈List.range df,List.replicate dg (stepGain mf 2 i)=List.replicate dg 2:=by
   intro i hi
   have hi':i < df:=List.mem_range.mp hi
   congr 1;unfold stepGain;omega
  rw [List.flatMap_congr hstep]
  have hrep: ∀ n:ℕ,(List.range n).flatMap (fun _=> List.replicate dg 2)=List.replicate (n*dg) 2:=by
   intro n
   induction n with
   | zero=> simp
   | succ n ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
     List.append_nil,ih, ← List.replicate_add]
    congr 1;ring
  exact hrep df
 have hlen_ge:df*dg≤L.length:=by
  rw [hperm.length_eq,List.length_append,hgf_eq,List.length_replicate]
  omega
 have htake_len:(L.take (df*dg)).length=df*dg:=by
  rw [List.length_take];omega
 -- Upper bound: every element of L.take (df * dg) is ≤ 2, so sum ≤ 2 * df * dg
 have hup:(L.take (df*dg)).sum≤2*df*dg:=by
  have hall: ∀ x∈L.take (df*dg),x≤2:=fun x hx=> hle2_all x (List.mem_of_mem_take hx)
  have hsum_le: ∀ (l:List ℕ),(∀ x∈l,x≤2)→l.sum≤2*l.length:=by
   intro l hl
   induction l with
   | nil=> simp
   | cons a t ih=>
    simp only [List.sum_cons,List.length_cons]
    have ha:a≤2:=hl a (by simp)
    have ht:t.sum≤2*t.length:=ih (fun x hx=> hl x (by simp [hx]))
    omega
  have:=hsum_le (L.take (df*dg)) hall
  rw [htake_len] at this;linarith
 -- Lower bound: `List.replicate (df * dg) 2` is a sublist of the unsorted list, so by `sum_sublist_le_sum_take_sorted`!
 have hsub:(List.replicate (df*dg) 2).Sublist
   ((List.range df).flatMap (fun i=> List.replicate dg (stepGain mf 2 i)) ++
    (List.range dg).flatMap (fun j=> List.replicate df (stepGain mg 2 j))):=by
  rw [hgf_eq]
  exact List.sublist_append_left _ _
 have hlo:=sum_sublist_le_sum_take_sorted hsub
 rw [List.length_replicate,List.sum_replicate,smul_eq_mul] at hlo
 change df*dg*2≤(L.take (df*dg)).sum at hlo
 linarith
/-- `O(1)` pure-`ℕ` closed form of `rankKerD m s` (zero `Finset.sum`), so kernel `decide` reduces
Table 3's double loops in milliseconds instead of expanding `Finset.sum` 1M+ times! -/
def sumTri (n:ℕ):ℕ:=n*(n+1)*(n+2)/6
def sumProd (a b n:ℕ):ℕ:=
 a*b*n+n*(n - 1)*(2*n - 1)/6 - (a+b)*(n*(n - 1)/2)
def rankKerDFast (m s:ℕ):ℕ:=
 let n0:=min (s+1) m
 let n1:=min s m
 let n2:=min (s - 1) m
 (sumTri m - sumTri (m - n0))+(sumTri m - sumTri (m - n1))+sumProd (s - 1) m n2
lemma two_dvd_mul_succ (n:ℕ):2 ∣ n*(n+1):=by
 obtain ⟨k,hk⟩:=Nat.even_mul_succ_self n
 exact ⟨k,by omega⟩
lemma six_dvd_tri (n:ℕ):6 ∣ n*(n+1)*(n+2):=by
 induction n with
 | zero=> exact ⟨0,rfl⟩
 | succ n ih=>
  obtain ⟨a,ha⟩:=ih
  obtain ⟨b,hb⟩:=two_dvd_mul_succ (n+1)
  refine ⟨a+b, ?_⟩
  have h1:(n+1)*(n+2)*(n+3)=n*(n+1)*(n+2)+3*((n+1)*(n+2)):=by ring
  linarith
lemma six_mul_sumTri (n:ℕ):6*sumTri n=n*(n+1)*(n+2):=
 Nat.mul_div_cancel' (six_dvd_tri n)
lemma sumTri_mono {a b:ℕ} (h:a≤b):sumTri a≤sumTri b:=by
 have ha:=six_mul_sumTri a
 have hb:=six_mul_sumTri b
 have hle:a*(a+1)*(a+2)≤b*(b+1)*(b+2):=
  Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)
 omega
lemma sumTri_succ (n:ℕ):sumTri (n+1)=sumTri n+(n+1)*(n+2)/2:=by
 have h1:=six_mul_sumTri n
 have h2:6*sumTri (n+1)=(n+1)*(n+2)*(n+3):=by
  simpa [add_assoc] using six_mul_sumTri (n+1)
 have h3:2*((n+1)*(n+2)/2)=(n+1)*(n+2):=by
  simpa [add_assoc] using Nat.mul_div_cancel' (two_dvd_mul_succ (n+1))
 have hid:(n+1)*(n+2)*(n+3)=n*(n+1)*(n+2)+3*((n+1)*(n+2)):=by ring
 linarith
lemma sum_tri_range (m n:ℕ) (hn:n≤m):
  (∑ q∈Finset.range n,(m - q)*(m - q+1)/2)=sumTri m - sumTri (m - n):=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw [Finset.sum_range_succ,ih (by omega)]
  have hstep:m - n=(m - (n+1))+1:=by omega
  have hstep2:m - (n+1)+2=m - n+1:=by omega
  have hst:sumTri (m - n)=sumTri (m - (n+1))+(m - n)*(m - n+1)/2:=by
   have h0:=sumTri_succ (m - (n+1))
   rwa [← hstep,hstep2] at h0
  have hmono1:sumTri (m - n)≤sumTri m:=sumTri_mono (by omega)
  have hmono2:sumTri (m - (n+1))≤sumTri m:=sumTri_mono (by omega)
  omega
lemma six_dvd_sqsum (n:ℕ):6 ∣ n*(n - 1)*(2*n - 1):=by
 induction n with
 | zero=> exact ⟨0,rfl⟩
 | succ n ih=>
  cases n with
  | zero=> exact ⟨0,rfl⟩
  | succ k=>
   obtain ⟨a,ha⟩:=ih
   refine ⟨a+(k+1)*(k+1), ?_⟩
   have h2a:2*(k+2) - 1=2*k+3:=by omega
   have h2b:2*(k+1) - 1=2*k+1:=by omega
   simp only [Nat.add_sub_cancel] at ha ⊢
   rw [h2a]
   rw [h2b] at ha
   have hid:(k+2)*(k+1)*(2*k+3)=(k+1)*k*(2*k+1)+6*((k+1)*(k+1)):=by ring
   linarith
lemma two_dvd_linsum (n:ℕ):2 ∣ n*(n - 1):=by
 cases n with
 | zero=> exact ⟨0,rfl⟩
 | succ k=>
  simp only [Nat.add_sub_cancel]
  rw [mul_comm]
  exact two_dvd_mul_succ k
lemma sum_prod_range (a b n:ℕ) (ha:n≤a) (hb:n≤b):
  (∑ q∈Finset.range n,(a - q)*(b - q))=sumProd a b n:=by
 have hZ:((∑ q∈Finset.range n,(a - q)*(b - q):ℕ):ℤ) =
   ((a*b*n+n*(n - 1)*(2*n - 1)/6:ℕ):ℤ) -
   (((a+b)*(n*(n - 1)/2):ℕ):ℤ):=by
  induction n with
  | zero=> simp
  | succ n ih=>
   rw [Finset.sum_range_succ,Nat.cast_add,ih (by omega) (by omega)]
   have hsq0:6*(n*(n - 1)*(2*n - 1)/6)=n*(n - 1)*(2*n - 1):=
    Nat.mul_div_cancel' (six_dvd_sqsum n)
   have hsq1:6*((n+1)*n*(2*(n+1) - 1)/6)=(n+1)*n*(2*(n+1) - 1):=by
    simpa only [Nat.add_sub_cancel] using Nat.mul_div_cancel' (six_dvd_sqsum (n+1))
   have hlin0:2*(n*(n - 1)/2)=n*(n - 1):=Nat.mul_div_cancel' (two_dvd_linsum n)
   have hlin1:2*((n+1)*n/2)=(n+1)*n:=by
    simpa only [Nat.add_sub_cancel] using Nat.mul_div_cancel' (two_dvd_linsum (n+1))
   have hsq_step:(n+1)*n*(2*(n+1) - 1)/6=n*(n - 1)*(2*n - 1)/6+n*n:=by
    cases n with
    | zero=> simp
    | succ k=>
     have h2a:2*(k+2) - 1=2*k+3:=by omega
     have h2b:2*(k+1) - 1=2*k+1:=by omega
     simp only [Nat.add_sub_cancel] at hsq0 hsq1 ⊢
     rw [h2a] at hsq1 ⊢
     rw [h2b] at hsq0 ⊢
     have hid:(k+2)*(k+1)*(2*k+3)=(k+1)*k*(2*k+1)+6*((k+1)*(k+1)):=by ring
     linarith
   have hlin_step:(n+1)*n/2=n*(n - 1)/2+n:=by
    cases n with
    | zero=> simp
    | succ k=>
     have hid:(k+2)*(k+1)=(k+1)*k+2*(k+1):=by ring
     simp only [Nat.add_sub_cancel] at hlin0 hlin1 ⊢
     linarith
   simp only [Nat.add_sub_cancel]
   rw [hsq_step,hlin_step,
    show (((a - n)*(b - n):ℕ):ℤ)=((a:ℤ) - (n:ℤ))*((b:ℤ) - (n:ℤ)) by
     rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]]
   push_cast;ring
 have hle:(a+b)*(n*(n - 1)/2)≤a*b*n+n*(n - 1)*(2*n - 1)/6:=by
  have hnn:(0:ℤ)≤((∑ q∈Finset.range n,(a - q)*(b - q):ℕ):ℤ):=Nat.cast_nonneg _
  rw [hZ] at hnn
  exact_mod_cast sub_nonneg.mp hnn
 unfold sumProd
 have hZ':((∑ q∈Finset.range n,(a - q)*(b - q):ℕ):ℤ) =
   ((a*b*n+n*(n - 1)*(2*n - 1)/6 - (a+b)*(n*(n - 1)/2):ℕ):ℤ):=by
  rw [Nat.cast_sub hle];exact hZ
 exact_mod_cast hZ'
theorem rankKerDFast_eq (m s:ℕ):rankKerDFast m s=rankKerD m s:=by
 unfold rankKerDFast rankKerD
 simp only [Finset.sum_add_distrib]
 have h1:(∑ q∈Finset.range (min (s+1) m),(m - q)*(m - q+1)/2) =
   sumTri m - sumTri (m - min (s+1) m):=sum_tri_range m (min (s+1) m) (min_le_right _ _)
 have h2:(∑ q∈Finset.range (min (s+1) m),
   if q+1≤s then (m - q)*(m - q+1)/2 else 0) =
   sumTri m - sumTri (m - min s m):=by
  have hsub:Finset.range (min s m) ⊆ Finset.range (min (s+1) m):=
   Finset.range_mono (min_le_min_right m (Nat.le_succ s))
  rw [← Finset.sum_subset hsub]
  ·rw [← sum_tri_range m (min s m) (min_le_right _ _)]
   apply Finset.sum_congr rfl;intro q hq
   have hql:q < min s m:=Finset.mem_range.mp hq
   rw [if_pos (by omega)]
  ·intro q hq hnot
   have hql:q < min (s+1) m:=Finset.mem_range.mp hq
   have hge:min s m≤q:=by by_contra hlt;exact hnot (Finset.mem_range.mpr (by omega))
   rw [if_neg (by omega)]
 have h3:(∑ q∈Finset.range (min (s+1) m),
   if q+2≤s then (s - 1 - q)*(m - q) else 0) =
   sumProd (s - 1) m (min (s - 1) m):=by
  have hsub:Finset.range (min (s - 1) m) ⊆ Finset.range (min (s+1) m):=
   Finset.range_mono (min_le_min_right m (by omega))
  rw [← Finset.sum_subset hsub]
  ·rw [← sum_prod_range (s - 1) m (min (s - 1) m) (min_le_left _ _) (min_le_right _ _)]
   apply Finset.sum_congr rfl;intro q hq
   have hql:q < min (s - 1) m:=Finset.mem_range.mp hq
   rw [if_pos (by omega)]
  ·intro q hq hnot
   have hql:q < min (s+1) m:=Finset.mem_range.mp hq
   have hge:min (s - 1) m≤q:=by by_contra hlt;exact hnot (Finset.mem_range.mpr (by omega))
   rw [if_neg (by omega)]
 rw [h1,h2,h3]
end B6407IntSmallCerts
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
/-!
# Pure-`Int` Kernel-`decide` Verifiers for Tables 1, 2, 3, and 3-2B (`B6407IntSmallCerts`)
Every checker in this module uses ONLY exact `Int`/`Nat` arithmetic (ZERO `ℚ`, ZERO `Nat.gcd`)
so that all 2,088 certificates across Tables 1, 2, 3, and 3-2B verify instantaneously via kernel
`decide` (zero `native_decide`, standard axioms only!).
Soundness theorems bridge directly to:
- `B6407SharpQuotient.vquotLbQ d m s c` (via `B6407SharpQuotient.vquotNum`/`vquotDen` and `B6407SharpQuotient.vquotLbQ_ge_secant`),
- `rankDiffQ d m s k` (with proved global convexity `rankKerD_convex` handling ALL unbounded `k : ℕ`!),
- `checkCapWitness` (already proved sound in `B6407IntFarkas`).
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6407IntSmallCerts
open B6401Params B6401ContactKerD B6407FarkasVerifier B6401ResultantOrd B6407IntFarkas
open scoped BigOperators
/-- Exact integer numerator of `rankDiffQ d m s k` over `mDen = if m == 0 then 1 else m * m`. -/
def rankDiffNum (d m s k:ℕ):ℤ:=
 if m == 0 then 0 else (rankKerDFast m s:ℤ) - (rankKerDFast (m - k) (s - d):ℤ)
lemma rankDiffNum_div_eq (d m s k:ℕ) (hm:0 < m):
  (rankDiffNum d m s k:ℚ)/((m:ℚ)*(m:ℚ))=rankDiffQ d m s k:=by
 have hmne:(m == 0)=false:=by simp [Nat.ne_of_gt hm]
 have hle:rankKerD (m - k) (s - d)≤rankKerD m s:=
  (rankKerD_mono_m (Nat.sub_le m k)).trans (rankKerD_mono_s (Nat.sub_le s d))
 unfold rankDiffNum rankDiffQ
 simp only [hmne,Bool.false_eq_true, ↓reduceIte,rankKerDFast_eq,Int.cast_sub,Int.cast_natCast,Nat.cast_sub hle]
/-- Exact `O(1)` pure-`ℕ` equivalent of `resOrdWeighted df mf dg mg 2` (zero `List.mergeSort`),
so kernel `decide` reduces all Table 1 and Table 3 certificates in milliseconds! -/
def resOrdWeighted2Fast (df mf dg mg:ℕ):ℕ:=
 if df == 0 then dg*mf
 else if dg == 0 then df*mg
 else
  let k:=df*dg
  let c2:=dg*min df (mf/2)+df*min dg (mg/2)
  let c1:=(if mf % 2 == 1 && mf/2 < df then dg else 0) +
       (if mg % 2 == 1 && mg/2 < dg then df else 0)
  let t2:=min k c2
  let t1:=min (k - t2) c1
  dg*mf+df*mg - (2*t2+t1)
lemma stepGain_two_eq (m i:ℕ):
  stepGain m 2 i=if i < m/2 then 2 else if i=m/2∧m % 2=1 then 1 else 0:=by
 unfold stepGain;split_ifs <;> omega
lemma flatMap_stepGain2_counts (d m r:ℕ):
  let L:=(List.range d).flatMap fun i=> List.replicate r (stepGain m 2 i)
  L.length=d*r ∧
  L.count 2=r*min d (m/2) ∧
  L.count 1=(if m % 2=1∧m/2 < d then r else 0) ∧
  (∀ a,a≠0→a≠1→a≠2→L.count a=0):=by
 induction d with
 | zero=> simp
 | succ d ih=>
  rcases ih with ⟨hlen,hc2,hc1,hco⟩
  simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
   List.append_nil,List.length_append,List.length_replicate,List.count_append,
   List.count_replicate]
  rw [hlen,hc2,hc1]
  have hsg:=stepGain_two_eq m d
  refine ⟨by ring, ?_, ?_, ?_⟩
  ·rw [hsg]
   by_cases hlt:d < m/2
   ·simp only [hlt, ↓reduceIte,beq_self_eq_true]
    rw [show min (d+1) (m/2)=min d (m/2)+1 by
     rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]]
    ring
   ·have hmin:min (d+1) (m/2)=min d (m/2):=by
     rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
    rw [hmin]
    by_cases heq:d=m/2∧m % 2=1
    ·simp [hlt,heq]
    ·simp [hlt,heq]
  ·rw [hsg]
   by_cases hlt:d < m/2
   ·have h1: ¬ (m % 2=1∧m/2 < d):=by omega
    have h2: ¬ (m % 2=1∧m/2≤d):=by omega
    simp [hlt,h1,h2]
   ·by_cases heq:d=m/2∧m % 2=1
    ·have h1: ¬ (m % 2=1∧m/2 < d):=by omega
     have h2:m % 2=1∧m/2≤d:=by omega
     simp [hlt,heq,h1,h2]
    ·have hiff:(m % 2=1∧m/2≤d)↔(m % 2=1∧m/2 < d):=by omega
     simp [hlt,heq,hiff]
  ·intro a ha0 ha1 ha2
   rw [hco a ha0 ha1 ha2,zero_add,hsg]
   have h0:(0 == a)=false:=beq_false_of_ne (Ne.symm ha0)
   have h1:(1 == a)=false:=beq_false_of_ne (Ne.symm ha1)
   have h2:(2 == a)=false:=beq_false_of_ne (Ne.symm ha2)
   by_cases hlt:d < m/2
   ·simp [hlt,h2]
   ·by_cases heq:d=m/2∧m % 2=1
    ·simp [hlt,heq,h1]
    ·simp [hlt,heq,h0]
theorem resOrdWeighted2Fast_eq (df mf dg mg:ℕ):
  resOrdWeighted2Fast df mf dg mg=resOrdWeighted df mf dg mg 2:=by
 unfold resOrdWeighted2Fast resOrdWeighted
 by_cases hdf:df=0
 ·subst hdf;simp
 by_cases hdg:dg=0
 ·subst hdg;simp [hdf]
 have hdfB:(df == 0)=false:=beq_false_of_ne hdf
 have hdgB:(dg == 0)=false:=beq_false_of_ne hdg
 simp only [hdfB,hdgB,Bool.false_eq_true, ↓reduceIte,hdf,hdg]
 congr 1
 unfold allGainsSorted
 set gf:=(List.range df).flatMap fun i=> List.replicate dg (stepGain mf 2 i)
 set gg:=(List.range dg).flatMap fun j=> List.replicate df (stepGain mg 2 j)
 set c2:=dg*min df (mf/2)+df*min dg (mg/2)
 set c1:=(if mf % 2 == 1 && mf/2 < df then dg else 0) +
      (if mg % 2 == 1 && mg/2 < dg then df else 0)
 set c0:=(gf ++ gg).count 0
 set S:=List.replicate c2 2 ++ List.replicate c1 1 ++ List.replicate c0 0
 have hgf:=flatMap_stepGain2_counts df mf dg
 have hgg:=flatMap_stepGain2_counts dg mg df
 have hgf2:gf.count 2=dg*min df (mf/2):=hgf.2.1
 have hgf1:gf.count 1=(if mf % 2=1∧mf/2 < df then dg else 0):=hgf.2.2.1
 have hgfo: ∀ a,a≠0→a≠1→a≠2→gf.count a=0:=hgf.2.2.2
 have hgg2:gg.count 2=df*min dg (mg/2):=hgg.2.1
 have hgg1:gg.count 1=(if mg % 2=1∧mg/2 < dg then df else 0):=hgg.2.2.1
 have hggo: ∀ a,a≠0→a≠1→a≠2→gg.count a=0:=hgg.2.2.2
 have hc1_eq:c1=(if mf % 2=1∧mf/2 < df then dg else 0) +
   (if mg % 2=1∧mg/2 < dg then df else 0):=by
  dsimp [c1];simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
 have hperm_raw:(gf ++ gg).Perm S:=by
  rw [List.perm_iff_count]
  intro a
  simp only [S,List.count_append,List.count_replicate]
  by_cases ha0:a=0
  ·subst ha0;simp [c0,List.count_append]
  by_cases ha1:a=1
  ·subst ha1;simp [hgf1,hgg1,hc1_eq]
  by_cases ha2:a=2
  ·subst ha2;simp [hgf2,hgg2,c2]
  ·simp [hgfo a ha0 ha1 ha2,hggo a ha0 ha1 ha2,Ne.symm ha0,Ne.symm ha1,Ne.symm ha2]
 have hS_pw:S.Pairwise (· ≥ ·):=by
  dsimp only [S]
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
       List.pairwise_replicate.mpr (Or.inr le_rfl),
       fun x hx y hy=> by rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2];omega⟩,
      List.pairwise_replicate.mpr (Or.inr le_rfl),
      fun x hx y hy=> by
       rw [(List.mem_replicate.mp hy).2]
       rcases List.mem_append.mp hx with h | h
       ·rw [(List.mem_replicate.mp h).2];omega
       ·rw [(List.mem_replicate.mp h).2];omega⟩
 have hsort_eq:(gf ++ gg).mergeSort (· ≥ ·)=S:=
  ((List.mergeSort_perm (gf ++ gg) (· ≥ ·)).trans hperm_raw).eq_of_pairwise
   (fun a b _ _ h1 h2=> le_antisymm h2 h1)
   (List.pairwise_mergeSort' (· ≥ ·) (gf ++ gg)) hS_pw
 rw [hsort_eq]
 dsimp only [S]
 rw [List.append_assoc,List.take_append,List.take_replicate,List.length_replicate,
   List.take_append,List.take_replicate,List.length_replicate,List.take_replicate,
   List.sum_append,List.sum_append,List.sum_replicate,List.sum_replicate,List.sum_replicate]
 simp only [smul_eq_mul,mul_zero,add_zero,mul_one]
 have hsub:df*dg - c2=df*dg - min (df*dg) c2:=by omega
 rw [hsub];ring
/-! ### Part 1: Exact `resYKerD1` helper matching `gen_exact_master_6401.py` bit-for-bit -/
def resYKerD1Ord (d0 d1 k:ℕ):ℕ:=
 if k == 0 then 0
 else
  let dp:=max d0 (d1+1)
  let dg:=d1/2
  if dg == 0 then 0
  else
   let vKer:=resOrdWeighted2Fast dp (4*k+2) dg (2*k - 1) - 2*dg
   let vPln:=resOrdExact d0 (2*k - 1) d1 (2*k - 1)+(dp - d0)*(2*k - 1 - d1)
   max vKer vPln
def resYKerD1MinLe (d1 k:ℕ):ℕ:=
 ((List.range (d1+2)).map (fun d0=> resYKerD1Ord d0 d1 k)).foldl Nat.min (resYKerD1Ord 0 d1 k)
def resYKerD1Fn (d1 d0Eff k:ℕ):ℕ:=
 if d0Eff == d1+1 then resYKerD1MinLe d1 k else resYKerD1Ord d0Eff d1 k
lemma resYKerD1Ord_large (d0 d1 k:ℕ) (hd1:2≤d1) (hk:max d0 (d1+1)+3≤k):
  resYKerD1Ord d0 d1 k =
   max (d1/2*(4*k+2)+max d0 (d1+1)*(2*k - 1) - 2*max d0 (d1+1)*(d1/2) - 2*(d1/2))
    ((d1+max d0 (d1+1))*(2*k - 1) - max d0 (d1+1)*d1):=by
 set dp:=max d0 (d1+1)
 set dg:=d1/2
 have hdp_ge:d1+1≤dp:=le_max_right _ _
 have hd0_le_dp:d0≤dp:=le_max_left _ _
 have h2k_ge:2*dp+5≤2*k - 1:=by omega
 have hk0:(k == 0)=false:=by simp;omega
 have hdg0:(d1/2 == 0)=false:=by simp;omega
 unfold resYKerD1Ord
 simp only [hk0,Bool.false_eq_true, ↓reduceIte,hdg0,resOrdWeighted2Fast_eq]
 change max (resOrdWeighted dp (4*k+2) dg (2*k - 1) 2 - 2*dg)
   (resOrdExact d0 (2*k - 1) d1 (2*k - 1)+(dp - d0)*(2*k - 1 - d1)) =
  max (dg*(4*k+2)+dp*(2*k - 1) - 2*dp*dg - 2*dg)
   ((d1+dp)*(2*k - 1) - dp*d1)
 have hker:resOrdWeighted dp (4*k+2) dg (2*k - 1) 2 =
   dg*(4*k+2)+dp*(2*k - 1) - 2*dp*dg:=
  resOrdWeighted_eq_of_two_mul_le dp (4*k+2) dg (2*k - 1) (by omega) (by dsimp [dg];omega) (by omega)
 have hpln:resOrdExact d0 (2*k - 1) d1 (2*k - 1)+(dp - d0)*(2*k - 1 - d1) =
   (d1+dp)*(2*k - 1) - dp*d1:=by
  unfold resOrdExact
  by_cases hd0:d0=0
  ·subst hd0
   have hdp:dp=d1+1:=by dsimp [dp];omega
   simp only [↓reduceIte,Nat.sub_zero]
   have h1:d1≤2*k - 1:=by omega
   have hsub4:dp*d1≤(d1+dp)*(2*k - 1):=by nlinarith
   zify [h1,hsub4]
   ring
  ·have hd1ne:d1≠0:=by omega
   simp only [hd0,hd1ne, ↓reduceIte]
   have h0a:d0 - (2*k - 1)=0:=by omega
   have h1a:d1 - (2*k - 1)=0:=by omega
   rw [h0a,h1a,Nat.zero_mul,Nat.add_zero]
   have hsub1:d0*d1≤d1*(2*k - 1)+d0*(2*k - 1):=by nlinarith
   have hsub3:d1≤2*k - 1:=by omega
   have hsub4:dp*d1≤(d1+dp)*(2*k - 1):=by nlinarith
   zify [hsub1,hd0_le_dp,hsub3,hsub4]
   ring
 rw [hker,hpln]
lemma resYKerD1Ord_ge_tail (d0 d1 k:ℕ) (hd1:2≤d1) (hk:max d0 (d1+1)+3≤k):
  resYKerD1Ord d0 d1 (max d0 (d1+1)+3)+2*(d1+max d0 (d1+1))*(k - (max d0 (d1+1)+3)) ≤
   resYKerD1Ord d0 d1 k:=by
 set dp:=max d0 (d1+1)
 set K0:=dp+3
 set dg:=d1/2
 have hdp_ge:d1+1≤dp:=le_max_right _ _
 have hK0_eq:K0=dp+3:=rfl
 change resYKerD1Ord d0 d1 K0+2*(d1+dp)*(k - K0)≤resYKerD1Ord d0 d1 k
 have h2K0_ge:2*dp+5≤2*K0 - 1:=by omega
 have h2k_ge:2*dp+5≤2*k - 1:=by omega
 rw [resYKerD1Ord_large d0 d1 K0 hd1 le_rfl,resYKerD1Ord_large d0 d1 k hd1 hk]
 have h2dg:2*dg≤d1:=Nat.mul_div_le d1 2
 have hdg_pos:1≤dg:=by dsimp [dg];omega
 by_cases heven:2*dg=d1
 ·have hK_ker:dg*(4*K0+2)+dp*(2*K0 - 1) - 2*dp*dg - 2*dg =
    (d1+dp)*(2*K0 - 1) - dp*d1+d1:=by
   have h1:dp*d1≤(d1+dp)*(2*K0 - 1):=by nlinarith
   have h2:2*dp*dg≤dg*(4*K0+2)+dp*(2*K0 - 1):=by nlinarith
   have h3:2*dg≤dg*(4*K0+2)+dp*(2*K0 - 1) - 2*dp*dg:=by
    zify [h2];nlinarith
   zify [h1,h2,h3,show 1≤2*K0 by omega];nlinarith
  have hk_ker:dg*(4*k+2)+dp*(2*k - 1) - 2*dp*dg - 2*dg =
    (d1+dp)*(2*k - 1) - dp*d1+d1:=by
   have h1:dp*d1≤(d1+dp)*(2*k - 1):=by nlinarith
   have h2:2*dp*dg≤dg*(4*k+2)+dp*(2*k - 1):=by nlinarith
   have h3:2*dg≤dg*(4*k+2)+dp*(2*k - 1) - 2*dp*dg:=by
    zify [h2];nlinarith
   zify [h1,h2,h3,show 1≤2*k by omega];nlinarith
  rw [hK_ker,hk_ker]
  have hm1:max ((d1+dp)*(2*K0 - 1) - dp*d1+d1) ((d1+dp)*(2*K0 - 1) - dp*d1) =
    (d1+dp)*(2*K0 - 1) - dp*d1+d1:=Nat.max_eq_left (by omega)
  have hm2:max ((d1+dp)*(2*k - 1) - dp*d1+d1) ((d1+dp)*(2*k - 1) - dp*d1) =
    (d1+dp)*(2*k - 1) - dp*d1+d1:=Nat.max_eq_left (by omega)
  rw [hm1,hm2]
  have hle1:dp*d1≤(d1+dp)*(2*K0 - 1):=by nlinarith
  have hle2:dp*d1≤(d1+dp)*(2*k - 1):=by nlinarith
  have hK0_le:K0≤k:=hk
  zify [hle1,hle2,hK0_le,show 1≤2*K0 by omega,show 1≤2*k by omega];ring_nf;linarith
 ·have hodd:d1=2*dg+1:=by omega
  have hleK:dg*(4*K0+2)+dp*(2*K0 - 1) - 2*dp*dg - 2*dg ≤
    (d1+dp)*(2*K0 - 1) - dp*d1:=by
   have h1:dp*d1≤(d1+dp)*(2*K0 - 1):=by nlinarith
   have h2:2*dp*dg≤dg*(4*K0+2)+dp*(2*K0 - 1):=by nlinarith
   have h3:2*dg≤dg*(4*K0+2)+dp*(2*K0 - 1) - 2*dp*dg:=by
    zify [h2];nlinarith
   zify [h1,h2,h3,show 1≤2*K0 by omega];nlinarith
  rw [Nat.max_eq_right hleK]
  refine le_trans ?_ (le_max_right _ _)
  change ((d1+dp)*(2*K0 - 1) - dp*d1)+2*(d1+dp)*(k - K0)≤(d1+dp)*(2*k - 1) - dp*d1
  have hle1:dp*d1≤(d1+dp)*(2*K0 - 1):=by nlinarith
  have hle2:dp*d1≤(d1+dp)*(2*k - 1):=by nlinarith
  have hK0_le:K0≤k:=hk
  zify [hle1,hle2,hK0_le,show 1≤2*K0 by omega,show 1≤2*k by omega];ring_nf;linarith
lemma resYKerD1Fn_ge_tail (d1 d0Eff k:ℕ) (hd1:2≤d1) (hk:max d0Eff (d1+1)+3≤k):
  resYKerD1Fn d1 d0Eff (max d0Eff (d1+1)+3) +
   2*(d1+max d0Eff (d1+1))*(k - (max d0Eff (d1+1)+3)) ≤
   resYKerD1Fn d1 d0Eff k:=by
 unfold resYKerD1Fn
 by_cases heq:d0Eff=d1+1
 ·subst heq
  simp only [beq_self_eq_true, ↓reduceIte]
  unfold resYKerD1MinLe
  have hfold_le: ∀ (f g:ℕ→ℕ) (c:ℕ) (l:List ℕ) (a b:ℕ),
    a+c≤b→(∀ x∈l,f x+c≤g x) →
    (l.map f).foldl Nat.min a+c≤(l.map g).foldl Nat.min b:=by
   intro f g c l
   induction l with
   | nil=> intro a b hab _;simpa using hab
   | cons x xs ih=>
    intro a b hab hfg
    simp only [List.map_cons,List.foldl_cons]
    apply ih
    ·have hx:=hfg x (by simp)
     change min a (f x)+c≤min b (g x)
     omega
    ·intro y hy;exact hfg y (by simp [hy])
  have hdp_eq:max (d1+1) (d1+1)=d1+1:=max_self _
  apply hfold_le
  ·have h0:=resYKerD1Ord_ge_tail 0 d1 k hd1 (by omega)
   have hm0:max 0 (d1+1)=d1+1:=by omega
   rw [hm0] at h0;rw [hdp_eq];exact h0
  ·intro d0 hd0
   have hd0_le:d0 < d1+2:=List.mem_range.mp hd0
   have hmd:max d0 (d1+1)=d1+1:=by omega
   have h0:=resYKerD1Ord_ge_tail d0 d1 k hd1 (by omega)
   rw [hmd] at h0;rw [hdp_eq];exact h0
 ·have hne:(d0Eff == d1+1)=false:=beq_false_of_ne heq
  simp only [hne,Bool.false_eq_true, ↓reduceIte]
  exact resYKerD1Ord_ge_tail d0Eff d1 k hd1 hk
/-! ### Part 2: Table 1 (`deg_R = 1` outside Table 4) pure-`Int` checker & soundness -/
/-- Exact integer certificate for one Table 1 bin `[cLo, cHi]` at `(d1, d0Eff)`.
`m = 0` means the bin is infeasible (contradiction); `m > 0` proves surplus `> δNum / δDen`
and attaches `CapWitness` `cap1` (`q₀ = 1`) and, when `cLo < 13`, `cap2` (`q₀ = 2`). -/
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
end B6407IntSmallCerts
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 2400000
/-!
# Pure-`Int` Kernel-`decide` Verifiers for Tables 1, 2, 3, and 3-2B (`B6407IntSmallCerts`)
Every checker in this module uses ONLY exact `Int`/`Nat` arithmetic (ZERO `ℚ`, ZERO `Nat.gcd`)
so that all 2,088 certificates across Tables 1, 2, 3, and 3-2B verify instantaneously via kernel
`decide` (zero `native_decide`, standard axioms only!).
Soundness theorems bridge directly to:
- `B6407SharpQuotient.vquotLbQ d m s c` (via `B6407SharpQuotient.vquotNum`/`vquotDen` and `B6407SharpQuotient.vquotLbQ_ge_secant`),
- `rankDiffQ d m s k` (with proved global convexity `rankKerD_convex` handling ALL unbounded `k : ℕ`!),
- `checkCapWitness` (already proved sound in `B6407IntFarkas`).
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6407IntSmallCerts
open B6401Params B6401ContactKerD B6407FarkasVerifier B6401ResultantOrd B6407IntFarkas
open scoped BigOperators
/-! ### Part 3: Table 2 (`deg_R = 2`, `gcd(f_1, f_2) = 1`) pure-`Int` checker & soundness -/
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
/-! ### Part 4: Table 3 (`deg_R = 2`, `gcd(f_1, f_2) = g` non-constant) pure-`Int` checker & soundness -/
/-- Mode tag for Table 3 certificates:
- `0` = `"std"`, `1` = `"vpln"`, `2` = `"h11"`, `3` = `"2A"`. -/
def t3Vrf0Ord (mode dg dStarEff k rr:ℕ):ℕ:=
 if k == 0 then 0
 else if mode == 3 then
  let halfDs:=dStarEff/2
  let halfDg:=dg/2
  let evalRq (rq:ℕ):ℕ:=
   let rre:=rr - rq
   let vk:=(2*resOrdWeighted2Fast halfDs (2*k+2) halfDg rre - 2*dg)+dStarEff*rq
   let vp0:=resOrdExact 0 (2*k - 2) dg rre+dStarEff*(rre - dg)
   let vp:=((List.range (dStarEff+1)).map (fun d0=>
    resOrdExact d0 (2*k - 2) dg rre+(dStarEff - d0)*(rre - dg))).foldl Nat.min vp0+dStarEff*rq
   max vk vp
  ((List.range (rr+1)).filter (fun rq=> (rr - rq) % 2 == 0)).foldl
   (fun acc rq=> Nat.min acc (evalRq rq)) (evalRq rr)
 else if mode == 1 || mode == 2 then
  let vk:=resOrdWeighted2Fast dStarEff (4*k+4) (dg/2) rr - 2*dg
  let vp0:=resOrdExact 0 (2*k - 2) dg rr+dStarEff*(rr - dg)
  let vp:=((List.range (dStarEff+1)).map (fun d0=>
   resOrdExact d0 (2*k - 2) dg rr+(dStarEff - d0)*(rr - dg))).foldl Nat.min vp0
  max vk vp
 else
  resOrdWeighted2Fast dStarEff (4*k+4) (dg/2) rr - 2*dg
end B6407IntSmallCerts
end ProximityPrize.SubmissionBinaryLower
end
end
