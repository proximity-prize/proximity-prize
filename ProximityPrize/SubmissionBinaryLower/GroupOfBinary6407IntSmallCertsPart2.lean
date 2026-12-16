import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart23
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK
import ProximityPrize.SubmissionBinaryLower.B6401T4Grid
import ProximityPrize.SubmissionBinaryLower.B6401SmallAlg
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import Mathlib.Tactic

-- Source unit Native6407Grid.lean
section UnitOfNative6407Grid
set_option Elab.async false

-- merged module GridProfile6407
section Merged_GridProfile6407
set_option Elab.async false

/-! The 237 published Table 4 parameter regions are independent of the
choice of surplus witness. A cover selects a region in one of the five
gap intervals, or the single interval that covers all gaps. -/
namespace ProximityPrize.SubmissionBinaryLower.B6407GridProfile
open B6407T4Rows B6407IntFarkas
set_option autoImplicit false
abbrev Branch := Sum T4ABranch T4BBranch
structure Key where
  branch : Branch
  cLoNum : ℕ
  cLoDen : ℕ
  cHiNum : ℕ
  cHiDen : ℕ
  gap : ℕ×ℕ×ℕ×ℕ
  deriving DecidableEq

def lo (k : Key) : ℚ := k.cLoNum/k.cLoDen
def hi (k : Key) : ℚ := k.cHiNum/k.cHiDen
def single : ℕ×ℕ×ℕ×ℕ := (0,1,1,1)
def coversGap (k : Key) (r : Fin 5) : Prop := k.gap=B6401T4Grid.std5Bounds r ∨ k.gap=single

instance (k : Key) (r : Fin 5) : Decidable (coversGap k r) := inferInstanceAs (Decidable (_ ∨ _))

def covered {n : ℕ} (key : Fin n → Key) (tag : Branch) (r : Fin 5) (finish : ℚ) :
    (current : ℚ) → List (Fin n) → Bool
  | t, [] => decide (finish≤ t)
  | t, i::is => decide ((key i).branch=tag ∧ coversGap (key i) r ∧
      0<(key i).cLoDen ∧ 0<(key i).cHiDen ∧ lo (key i)≤ t ∧ t≤ hi (key i)) &&
      covered key tag r finish (hi (key i)) is

theorem sound {n : ℕ} (key : Fin n → Key) (tag : Branch) (r : Fin 5) (finish start c : ℚ)
    (ids : List (Fin n)) (h : covered key tag r finish start ids=true) (valid : c≤ finish) (inRange : start< c) :
    ∃ i : Fin n,(key i).branch=tag ∧ coversGap (key i) r ∧ 0<(key i).cLoDen ∧ 0<(key i).cHiDen ∧
      lo (key i)≤ c ∧ c≤ hi (key i) := by
  induction ids generalizing start with
  | nil => simp only [covered,decide_eq_true_eq] at h; linarith
  | cons i ids ih =>
    simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hit : c≤ hi (key i)
    · exact ⟨i,h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2.1.trans inRange.le,hit⟩
    · exact ih (hi (key i)) h.2 (lt_of_not_ge hit)


end ProximityPrize.SubmissionBinaryLower.B6407GridProfile

end Merged_GridProfile6407

-- merged module Native6407Grid
section Merged_Native6407Grid
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6407GridProfile B6407T4Rows
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace Native6407Grid
def first : ℚ := (5*1048575-1)/1048575
def tag (i : Fin 120) : Branch := match i.val with
  | 0 => .inl (.det)
  | 1 => .inl (.p0Zero)
  | 2 => .inl (.p0 false false true false)
  | 3 => .inl (.p0 false true true false)
  | 4 => .inl (.p0 true false false false)
  | 5 => .inl (.p0 true false false true)
  | 6 => .inl (.p0 true false true false)
  | 7 => .inl (.p0 true false true true)
  | 8 => .inl (.p0 true true false false)
  | 9 => .inl (.p0 true true false true)
  | 10 => .inl (.p0 true true true false)
  | 11 => .inl (.p0 true true true true)
  | 12 => .inl (.b1c1 false false 0)
  | 13 => .inl (.b1c1 false false 1)
  | 14 => .inl (.b1c1 false false 2)
  | 15 => .inl (.b1c1 false false 3)
  | 16 => .inl (.b1c1 false false 4)
  | 17 => .inl (.b1c1 false false 5)
  | 18 => .inl (.b1c1 false true 0)
  | 19 => .inl (.b1c1 false true 1)
  | 20 => .inl (.b1c1 false true 2)
  | 21 => .inl (.b1c1 false true 3)
  | 22 => .inl (.b1c1 false true 4)
  | 23 => .inl (.b1c1 false true 5)
  | 24 => .inl (.b1c1 true false 0)
  | 25 => .inl (.b1c1 true false 1)
  | 26 => .inl (.b1c1 true false 2)
  | 27 => .inl (.b1c1 true false 3)
  | 28 => .inl (.b1c1 true false 4)
  | 29 => .inl (.b1c1 true false 5)
  | 30 => .inl (.b1c1 true true 0)
  | 31 => .inl (.b1c1 true true 1)
  | 32 => .inl (.b1c1 true true 2)
  | 33 => .inl (.b1c1 true true 3)
  | 34 => .inl (.b1c1 true true 4)
  | 35 => .inl (.b1c1 true true 5)
  | 36 => .inr ⟨false,false,0,0⟩
  | 37 => .inr ⟨false,false,0,1⟩
  | 38 => .inr ⟨false,false,0,2⟩
  | 39 => .inr ⟨false,false,0,3⟩
  | 40 => .inr ⟨false,false,0,4⟩
  | 41 => .inr ⟨false,false,0,5⟩
  | 42 => .inr ⟨false,false,0,6⟩
  | 43 => .inr ⟨false,false,1,0⟩
  | 44 => .inr ⟨false,false,1,1⟩
  | 45 => .inr ⟨false,false,1,2⟩
  | 46 => .inr ⟨false,false,1,3⟩
  | 47 => .inr ⟨false,false,1,4⟩
  | 48 => .inr ⟨false,false,1,5⟩
  | 49 => .inr ⟨false,false,1,6⟩
  | 50 => .inr ⟨false,false,2,0⟩
  | 51 => .inr ⟨false,false,2,1⟩
  | 52 => .inr ⟨false,false,2,2⟩
  | 53 => .inr ⟨false,false,2,3⟩
  | 54 => .inr ⟨false,false,2,4⟩
  | 55 => .inr ⟨false,false,2,5⟩
  | 56 => .inr ⟨false,false,2,6⟩
  | 57 => .inr ⟨false,true,0,0⟩
  | 58 => .inr ⟨false,true,0,1⟩
  | 59 => .inr ⟨false,true,0,2⟩
  | 60 => .inr ⟨false,true,0,3⟩
  | 61 => .inr ⟨false,true,0,4⟩
  | 62 => .inr ⟨false,true,0,5⟩
  | 63 => .inr ⟨false,true,0,6⟩
  | 64 => .inr ⟨false,true,1,0⟩
  | 65 => .inr ⟨false,true,1,1⟩
  | 66 => .inr ⟨false,true,1,2⟩
  | 67 => .inr ⟨false,true,1,3⟩
  | 68 => .inr ⟨false,true,1,4⟩
  | 69 => .inr ⟨false,true,1,5⟩
  | 70 => .inr ⟨false,true,1,6⟩
  | 71 => .inr ⟨false,true,2,0⟩
  | 72 => .inr ⟨false,true,2,1⟩
  | 73 => .inr ⟨false,true,2,2⟩
  | 74 => .inr ⟨false,true,2,3⟩
  | 75 => .inr ⟨false,true,2,4⟩
  | 76 => .inr ⟨false,true,2,5⟩
  | 77 => .inr ⟨false,true,2,6⟩
  | 78 => .inr ⟨true,false,0,0⟩
  | 79 => .inr ⟨true,false,0,1⟩
  | 80 => .inr ⟨true,false,0,2⟩
  | 81 => .inr ⟨true,false,0,3⟩
  | 82 => .inr ⟨true,false,0,4⟩
  | 83 => .inr ⟨true,false,0,5⟩
  | 84 => .inr ⟨true,false,0,6⟩
  | 85 => .inr ⟨true,false,1,0⟩
  | 86 => .inr ⟨true,false,1,1⟩
  | 87 => .inr ⟨true,false,1,2⟩
  | 88 => .inr ⟨true,false,1,3⟩
  | 89 => .inr ⟨true,false,1,4⟩
  | 90 => .inr ⟨true,false,1,5⟩
  | 91 => .inr ⟨true,false,1,6⟩
  | 92 => .inr ⟨true,false,2,0⟩
  | 93 => .inr ⟨true,false,2,1⟩
  | 94 => .inr ⟨true,false,2,2⟩
  | 95 => .inr ⟨true,false,2,3⟩
  | 96 => .inr ⟨true,false,2,4⟩
  | 97 => .inr ⟨true,false,2,5⟩
  | 98 => .inr ⟨true,false,2,6⟩
  | 99 => .inr ⟨true,true,0,0⟩
  | 100 => .inr ⟨true,true,0,1⟩
  | 101 => .inr ⟨true,true,0,2⟩
  | 102 => .inr ⟨true,true,0,3⟩
  | 103 => .inr ⟨true,true,0,4⟩
  | 104 => .inr ⟨true,true,0,5⟩
  | 105 => .inr ⟨true,true,0,6⟩
  | 106 => .inr ⟨true,true,1,0⟩
  | 107 => .inr ⟨true,true,1,1⟩
  | 108 => .inr ⟨true,true,1,2⟩
  | 109 => .inr ⟨true,true,1,3⟩
  | 110 => .inr ⟨true,true,1,4⟩
  | 111 => .inr ⟨true,true,1,5⟩
  | 112 => .inr ⟨true,true,1,6⟩
  | 113 => .inr ⟨true,true,2,0⟩
  | 114 => .inr ⟨true,true,2,1⟩
  | 115 => .inr ⟨true,true,2,2⟩
  | 116 => .inr ⟨true,true,2,3⟩
  | 117 => .inr ⟨true,true,2,4⟩
  | 118 => .inr ⟨true,true,2,5⟩
  | _ => .inr ⟨true,true,2,6⟩




end Native6407Grid

end Merged_Native6407Grid
end UnitOfNative6407Grid

-- Source unit ParityT36407.lean
section UnitOfParityT36407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ParityT3
open Polynomial B6401ContactKerD B6401KerDOrders B6401KerD2 B6401SmallAlg
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
local notation (priority := high) "X" => Polynomial.X

/-- Strengthen the leading-coefficient charge in the degree-eight gcd branch. -/
def charge (d₂ dg d₁ r : ℕ) : ℕ :=
  if d₂=8 ∧ dg=8 ∧ d₁=9 then max (r-dg) (r%2) else r-dg

theorem charge_eq_sub_of_ge (d₂ dg d₁ r : ℕ) (h : dg≤ r) :
    charge d₂ dg d₁ r = r-dg := by
  unfold charge
  split_ifs with shape
  · rw [max_eq_left]
    have hd := shape.2.1
    rcases eq_or_lt_of_le h with he | hl
    · omega
    · omega
  · rfl

theorem charge_grows (d₂ dg d₁ r₀ r₁ step : ℕ) (hr : r₀≤ r₁) (hc : step=r₁-r₀)
    (hinge : 0< step → dg≤ r₀) :
    charge d₂ dg d₁ r₀+step≤ charge d₂ dg d₁ r₁ := by
  by_cases zero : step=0
  · have eq : r₀=r₁ := by omega
    rw [zero,add_zero,eq]
  · have lo := hinge (Nat.pos_of_ne_zero zero)
    rw [charge_eq_sub_of_ge _ _ _ _ lo,charge_eq_sub_of_ge _ _ _ _ (lo.trans hr)]
    omega

private theorem content_zero_order {F : Type*} [Field F] (x y : F) (p : F[X])
    (nonroot : p.eval x≠0) :
    biMult x y (C p : BiPoly F)=0 := by
  by_contra! nz
  have low := biMultGE_biMult x y (C p : BiPoly F)
  have h := low 0 0 (by simpa using Nat.pos_of_ne_zero nz)
  have eq : ((shiftBi x y (C p : BiPoly F)).coeff 0).coeff 0=p.eval x := by
    unfold shiftBi
    rw [Polynomial.map_C,Polynomial.C_comp,Polynomial.coeff_C_zero]
    change (p.comp (C x+Polynomial.X)).coeff 0=p.eval x
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp]
    simp
  exact nonroot (eq ▸ h)

/-- The same leading coefficient pays for the excess order and for odd fitted multiplicities. -/
theorem leading_budget {F J : Type*} [Field F] [CharP F 2] [Fintype J] [DecidableEq J]
    (w : ℕ) (x : J ↪ F) (y : J → F) (k : J → ℕ) (p : F[X]) (g₀ : BiPoly F)
    (hp : p≠0) (hg₀ : g₀≠0)
    (even : ∀ j i, (g₀.coeff j).coeff i≠0 → i%2=0 ∧ j%2=0) :
    let g := C p*g₀
    let r (i : J) := min (2*k i) (biMult (x i) (y i) g)
    (∑ i, max (r i-g.natDegree) (r i%2)) ≤ wdegBi w g-g.natDegree*w := by
  intro g r
  have hg : g≠0 := mul_ne_zero (C_ne_zero.mpr hp) hg₀
  have lc : g.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hg
  have squareOrder i := biMult_even_of_in_X2_Y2 (x i) (y i) g₀ even
  have point i (_ : i∈(Finset.univ : Finset J)) :
      (X-C (x i))^max (r i-g.natDegree) (r i%2) ∣ g.leadingCoeff := by
    rcases le_total (r i-g.natDegree) (r i%2) with h | h
    · rw [max_eq_right h]
      by_cases par : r i%2=0
      · rw [par,pow_zero]
        exact one_dvd _
      · have root : p.eval (x i)=0 := by
          by_contra nonroot
          have hc := content_zero_order (x i) (y i) p nonroot
          have hmul := biMult_mul (x i) (y i) (C_ne_zero.mpr hp) hg₀
          change biMult (x i) (y i) g = _ at hmul
          rw [hc,zero_add] at hmul
          unfold r at par
          rw [hmul] at par
          have evenOrder := squareOrder i
          omega
        have one : r i%2=1 := by omega
        rw [one,pow_one]
        change X-C (x i) ∣ (C p*g₀).leadingCoeff
        rw [leadingCoeff_mul,leadingCoeff_C]
        exact dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr root) _
    · rw [max_eq_left h]
      apply pow_dvd_leadingCoeff_of_biMultGE (x i) (y i) g _ _ rfl
      intro a b hab
      exact biMultGE_biMult _ _ _ a b (hab.trans_le (Nat.min_le_right _ _))
  have wd : g.leadingCoeff.natDegree≤ wdegBi w g-g.natDegree*w := by
    have hnz := leadingCoeff_ne_zero.mpr lc
    have h := (wdegBi_le_iff w _ g).mp le_rfl g.natDegree _ hnz
    omega
  exact (sum_ord_univariate_le x Finset.univ g.leadingCoeff lc _ point).trans wd

end ProximityPrize.SubmissionBinaryLower.B6407ParityT3
end UnitOfParityT36407

-- Source unit SharpQuotient6407.lean
section UnitOfSharpQuotient6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SharpQuotient
open B6401ContactKerD
open B6401Params hiding A
open B6407HybridP64 (A)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A convex cofactor dimension majorant retaining the individual parity blocks.
The global weight bounds the range of even ordinate indices. -/
def upper (w cap s : ℕ) (z : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (s+1), ∑ r ∈ Finset.range 2,
    if k+r≤ s then ∑ b ∈ Finset.range (cap/(2*w)+1),
      max 0 ((z-((k*(w-1)+r*w+2*b*w : ℕ):ℚ))/2+1)
    else 0

theorem upper_sound (w cap W s : ℕ) (z : ℚ) (hw : 0< w)
    (hc : W≤ cap) (hz : (W:ℚ)≤ z) : (varsKerDExact w W s:ℚ)≤ upper w cap s z := by
  unfold varsKerDExact upper
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro r _
  split_ifs with span
  · set c := k*(w-1)+r*w
    by_cases h : c≤ W
    · simp only [h, ↓reduceIte]
      rw [←sum_parity_block_eq w (W-c) hw,Nat.cast_sum]
      have extend : Finset.range ((W-c)/(2*w)+1) ⊆ Finset.range (cap/(2*w)+1) :=
        Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right ((Nat.sub_le _ _).trans hc)))
      refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg extend (by
        intro i _ _
        exact le_max_left _ _))
      intro b hb
      have hb' : b≤(W-c)/(2*w) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hbw : 2*b*w≤ W-c := by
        rw [show 2*b*w=b*(2*w) by ring]
        exact (Nat.mul_le_mul_right _ hb').trans (Nat.div_mul_le_self _ _)
      have div := Nat.div_mul_le_self (W-c-2*b*w) 2
      have dq : (((W-c-2*b*w)/2 : ℕ):ℚ)*2≤((W-c-2*b*w:ℕ):ℚ) := by exact_mod_cast div
      rw [Nat.cast_sub hbw,Nat.cast_sub h] at dq
      push_cast at dq
      apply le_max_of_le_right
      push_cast
      linarith only [dq,hz]
    · simp only [h, ↓reduceIte,Nat.cast_zero]
      exact Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  · simp

private theorem hinge_convex (c x y t : ℚ) (h0 : 0≤ t) (h1 : t≤1) :
    max 0 ((((1-t)*x+t*y)-c)/2+1) ≤
      (1-t)*max 0 ((x-c)/2+1)+t*max 0 ((y-c)/2+1) := by
  have nh : 0≤1-t := by linarith
  apply max_le
  · positivity
  · have hx := mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((x-c)/2+1)) nh
    have hy := mul_le_mul_of_nonneg_left (le_max_right (0:ℚ) ((y-c)/2+1)) h0
    nlinarith only [hx,hy]

theorem upper_convex (w cap s : ℕ) (x y t : ℚ) (h0 : 0≤ t) (h1 : t≤1) :
    upper w cap s ((1-t)*x+t*y) ≤ (1-t)*upper w cap s x+t*upper w cap s y := by
  unfold upper
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro r _
  split_ifs
  · simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun _ _ => hinge_convex _ x y t h0 h1)
  · simp

def upperNum (w cap s : ℕ) (z den : ℤ) : ℤ :=
  4*w*den*(∑ k ∈ Finset.range (s+1), ∑ r ∈ Finset.range 2,
    if k+r≤ s then ∑ b ∈ Finset.range (cap/(2*w)+1),
      max 0 (z-((k*(w-1)+r*w+2*b*w : ℕ):ℤ)*den+2*den)
    else 0)

theorem upperNum_eq (w cap s : ℕ) (z den : ℤ) (hw : 0< w) (hd : 0< den) :
    (upperNum w cap s z den:ℚ)/((8*(w:ℤ)*den*den:ℤ):ℚ) = upper w cap s ((z:ℚ)/den) := by
  have hq : (0:ℚ)< den := by exact_mod_cast hd
  have qw : (0:ℚ)< w := by exact_mod_cast hw
  unfold upperNum upper
  push_cast
  rw [show ∀ a : ℚ, 4*(w:ℚ)*(den:ℚ)*a/(8*w*den*den)=a/(2*(den:ℚ)) from by
    intro a
    field_simp [hq.ne',qw.ne']
    <;> ring]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro r _
  split_ifs
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [←max_div_div_right (by positivity : (0:ℚ)≤2*(den:ℚ)),zero_div]
    congr 1
    field_simp [hq.ne']
    <;> ring
  · simp

def upperSafe (w cap s : ℕ) (z : ℚ) := max 1 (upper w cap s z)

def upperSafeNum (w cap s : ℕ) (z den : ℤ) :=
  max (8*(w:ℤ)*den*den) (upperNum w cap s z den)

theorem upperSafe_convex (w cap s : ℕ) (x y t : ℚ) (h0 : 0≤ t) (h1 : t≤1) :
    upperSafe w cap s ((1-t)*x+t*y) ≤ (1-t)*upperSafe w cap s x+t*upperSafe w cap s y := by
  unfold upperSafe
  have hn := sub_nonneg.mpr h1
  apply max_le
  · have a := mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s x)) hn
    have b := mul_le_mul_of_nonneg_left (le_max_left (1:ℚ) (upper w cap s y)) h0
    nlinarith only [a,b]
  · have a := mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s x)) hn
    have b := mul_le_mul_of_nonneg_left (le_max_right (1:ℚ) (upper w cap s y)) h0
    linarith only [upper_convex w cap s x y t h0 h1,a,b]

theorem upperSafeNum_eq (w cap s : ℕ) (z den : ℤ) (hw : 0< w) (hd : 0< den) :
    (upperSafeNum w cap s z den:ℚ)/((8*(w:ℤ)*den*den:ℤ):ℚ) = upperSafe w cap s ((z:ℚ)/den) := by
  have pos : 0<((8*(w:ℤ)*den*den:ℤ):ℚ) := by positivity
  unfold upperSafeNum upperSafe
  rw [Int.cast_max,←max_div_div_right pos.le,div_self pos.ne',upperNum_eq w cap s z den hw hd]

def enabled (d m s : ℕ) : Bool := decide (d=2 ∧ m=8 ∧ s=6)

def vquotLbQ (d m s : ℕ) (c : ℚ) : ℚ :=
  if enabled d m s then
    let W := 2*A*m-1
    ((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-c*wY))/((N:ℚ)*m*m)
  else B6407FarkasVerifier.vquotLbQ d m s c

def vquotNum (d m s : ℕ) (cNum cDen : ℤ) : ℤ :=
  if enabled d m s then
    let W := 2*A*m-1
    (varsKerDExact wY W s:ℤ)*(8*(wY:ℤ)*cDen*cDen)-
      upperSafeNum wY W (s-d) ((W:ℤ)*cDen-cNum*wY) cDen
  else B6407IntFarkas.vquotNum d m s cNum cDen

theorem vquotLbQ_ge_secant (d m s : ℕ) (hm : 0< m) {lo hi c : ℚ}
    (hlo : lo≤ c) (hhi : c≤ hi) (hlt : lo< hi) :
    let t := (c-lo)/(hi-lo)
    (1-t)*vquotLbQ d m s lo+t*vquotLbQ d m s hi ≤ vquotLbQ d m s c := by
  intro t
  unfold vquotLbQ
  split_ifs
  · let W := 2*A*m-1
    let D : ℚ := (N:ℚ)*m*m
    have npos : (0:ℚ)< N := by decide
    have mpos : (0:ℚ)< m := by exact_mod_cast hm
    have dpos : 0< D := by dsimp [D]; positivity
    have hden : 0< hi-lo := sub_pos.mpr hlt
    have ht0 : 0≤ t := div_nonneg (sub_nonneg.mpr hlo) hden.le
    have ht1 : t≤1 := (div_le_one hden).mpr (sub_le_sub_right hhi lo)
    have hx : c=(1-t)*lo+t*hi := by dsimp [t]; field_simp [hden.ne']; ring
    have hW : ((W:ℚ)-c*wY)=(1-t)*((W:ℚ)-lo*wY)+t*((W:ℚ)-hi*wY) := by
      rw [hx]
      ring
    have hconv := upperSafe_convex wY W (s-d) ((W:ℚ)-lo*wY) ((W:ℚ)-hi*wY) t ht0 ht1
    rw [←hW] at hconv
    change (1-t)*(((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-lo*wY))/D)+
      t*(((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-hi*wY))/D)≤_
    rw [show ∀ v l r : ℚ, (1-t)*((v-l)/D)+t*((v-r)/D)=(v-((1-t)*l+t*r))/D from
      fun _ _ _ => by ring]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hconv _) dpos.le
  · exact B6407FarkasVerifier.vquotLbQ_ge_secant d m s hm hlo hhi hlt

theorem vquotLbQ_le_exact (d m s WF : ℕ) (hm : 0< m) (hW : WF≤2*A*m-1)
    {c : ℚ} (hc : c*wY≤ WF) :
    vquotLbQ d m s c ≤
      ((varsKerDExact wY (2*A*m-1) s-varsKerDExact wY (2*A*m-1-WF) (s-d):ℕ):ℚ)/
        ((N:ℚ)*m*m) := by
  unfold vquotLbQ
  split_ifs
  · let W := 2*A*m-1
    have sub_le : ((W-WF:ℕ):ℚ)≤(W:ℚ)-c*wY := by rw [Nat.cast_sub hW]; linarith only [hc]
    have hup := upper_sound wY W (W-WF) (s-d) ((W:ℚ)-c*wY) (by decide) (Nat.sub_le _ _) sub_le
    have exact_cast : (varsKerDExact wY W s:ℚ)-(varsKerDExact wY (W-WF) (s-d):ℚ) ≤
        ((varsKerDExact wY W s-varsKerDExact wY (W-WF) (s-d):ℕ):ℚ) := by
      by_cases h : varsKerDExact wY (W-WF) (s-d)≤ varsKerDExact wY W s
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
        exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)
    exact div_le_div_of_nonneg_right ((sub_le_sub_left (hup.trans (le_max_right (1:ℚ) _)) _).trans exact_cast) (by positivity)
  · exact B6407FarkasVerifier.vquotLbQ_le_exact d m s WF hm hW hc

theorem vquotNum_div_eq (d m s : ℕ) (hm : 0< m) (cNum cDen : ℤ) (hDen : 0< cDen) :
    (vquotNum d m s cNum cDen:ℚ)/(B6407IntFarkas.vquotDen m cDen:ℚ)=
      vquotLbQ d m s ((cNum:ℚ)/cDen) := by
  unfold vquotNum vquotLbQ
  split_ifs
  · unfold B6407IntFarkas.vquotDen
    dsimp only
    let W := 2*A*m-1
    have den : (0:ℚ)< cDen := by exact_mod_cast hDen
    have wm : (0:ℚ)< wY := by decide
    have nm : (0:ℚ)< N := by decide
    have mm : (0:ℚ)< m := by exact_mod_cast hm
    have hz : (W:ℚ)-(cNum:ℚ)/cDen*wY =
        ((((W:ℤ)*cDen-cNum*wY:ℤ):ℚ))/cDen := by
      push_cast
      field_simp [den.ne']
    change _=((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-(cNum:ℚ)/cDen*wY))/_
    rw [hz,←upperSafeNum_eq wY W (s-d) _ cDen (by decide) hDen]
    push_cast
    field_simp [den.ne',wm.ne',nm.ne',mm.ne']
    ring
  · exact B6407IntFarkas.vquotNum_div_eq d m s hm cNum cDen hDen


end ProximityPrize.SubmissionBinaryLower.B6407SharpQuotient
end UnitOfSharpQuotient6407

-- Source unit Binary6407IntSmallCertsPart2.lean
section UnitOfBinary6407IntSmallCertsPart2
set_option Elab.async false

-- merged module Binary6407IntSmallCertsPart0
section Merged_Binary6407IntSmallCertsPart0

set_option Elab.async false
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

lemma linear_interp_eq {a b x : ℚ} (h : a < b) :
    x = (1 - (x - a) / (b - a)) * a + ((x - a) / (b - a)) * b := by
  have hne : b - a ≠ 0 := (sub_pos.mpr h).ne'
  field_simp [hne]; ring

lemma resOrdExact_4_2_grow (a0 d0 p q2 r : ℕ)
    (ha : 0 < p + r → 5 ≤ a0) (hd : 0 < q2 + r → 2 ≤ d0) :
    resOrdExact 4 (a0 - 1) 2 d0 + 2 * p + 4 * q2 + 6 * r ≤
      resOrdExact 4 (a0 + p + r - 1) 2 (d0 + q2 + r) := by
  unfold resOrdExact; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
  by_cases hpr : p + r = 0
  · by_cases hqr : q2 + r = 0
    · have : p = 0 ∧ q2 = 0 ∧ r = 0 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩; simp
    · have hd2 := hd (Nat.pos_of_ne_zero hqr)
      have : p = 0 ∧ r = 0 := by omega
      rcases this with ⟨rfl, rfl⟩
      rw [show 2 - d0 = 0 by omega, show 2 - (d0 + q2 + 0) = 0 by omega]
      simp only [mul_zero, add_zero]; omega
  · have ha5 := ha (Nat.pos_of_ne_zero hpr)
    by_cases hqr : q2 + r = 0
    · have : q2 = 0 ∧ r = 0 := by omega
      rcases this with ⟨rfl, rfl⟩
      rw [show 4 - (a0 - 1) = 0 by omega, show 4 - (a0 + p + 0 - 1) = 0 by omega]
      simp only [zero_mul, add_zero]; omega
    · have hd2 := hd (Nat.pos_of_ne_zero hqr)
      rw [show 4 - (a0 - 1) = 0 by omega, show 4 - (a0 + p + r - 1) = 0 by omega]
      simp only [zero_mul, add_zero]; omega

lemma convex_comb_lt {t a b B : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a < B) (hb : b < B) :
    (1 - t) * a + t * b < B := by
  by_cases ht : t = 0
  · subst ht; linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have h1 : (1 - t) * a ≤ (1 - t) * B := mul_le_mul_of_nonneg_left ha.le (by linarith)
    have h2 : t * b < t * B := mul_lt_mul_of_pos_left hb htpos
    linarith

lemma rankKerD_mono_s {m s₁ s₂ : ℕ} (h : s₁ ≤ s₂) : rankKerD m s₁ ≤ rankKerD m s₂ := by
  unfold rankKerD
  have hsub : Finset.range (min (s₁ + 1) m) ⊆ Finset.range (min (s₂ + 1) m) :=
    Finset.range_mono (by omega)
  calc ∑ q ∈ Finset.range (min (s₁ + 1) m), _
      ≤ ∑ q ∈ Finset.range (min (s₁ + 1) m),
          ((m - q) * (m - q + 1) / 2 +
            (if q + 1 ≤ s₂ then (m - q) * (m - q + 1) / 2 else 0) +
            if q + 2 ≤ s₂ then (s₂ - 1 - q) * (m - q) else 0) := by
        apply Finset.sum_le_sum; intro q _
        have hmul : (s₁ - 1 - q) * (m - q) ≤ (s₂ - 1 - q) * (m - q) :=
          Nat.mul_le_mul_right _ (by omega)
        apply Nat.add_le_add
        · apply Nat.add_le_add le_rfl
          by_cases h1 : q + 1 ≤ s₁
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1]; exact Nat.zero_le _
        · by_cases h2 : q + 2 ≤ s₁
          · rw [if_pos h2, if_pos (by omega)]; exact hmul
          · rw [if_neg h2]; exact Nat.zero_le _
    _ ≤ ∑ q ∈ Finset.range (min (s₂ + 1) m), _ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- Exact first difference `rankKerD (m + 1) s - rankKerD m s` in `ℕ`. -/
def rankKerDStep (m s : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (min (s + 1) (m + 1)),
    ((m + 1 - q) + (if q + 1 ≤ s then (m + 1 - q) else 0) +
      (if q + 2 ≤ s then (s - 1 - q) else 0))

lemma rankKerD_succ_eq (m s : ℕ) :
    rankKerD (m + 1) s = rankKerD m s + rankKerDStep m s := by
  unfold rankKerD rankKerDStep
  by_cases hsm : s + 1 ≤ m
  · have h1 : min (s + 1) (m + 1) = s + 1 := min_eq_left (by omega)
    have h2 : min (s + 1) m = s + 1 := min_eq_left hsm
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q hq
    have hqm : q < m := by simp only [Finset.mem_range] at hq; omega
    have htri : (m + 1 - q) * (m + 1 - q + 1) / 2 = (m - q) * (m - q + 1) / 2 + (m + 1 - q) := by
      have heq : m + 1 - q = (m - q) + 1 := by omega
      rw [heq]
      have hnum : ((m - q) + 1) * ((m - q) + 1 + 1) = (m - q) * ((m - q) + 1) + 2 * ((m - q) + 1) := by ring
      rw [hnum, Nat.add_mul_div_left _ _ (by norm_num)]
    have hlin : (s - 1 - q) * (m + 1 - q) = (s - 1 - q) * (m - q) + (s - 1 - q) := by
      have heq : m + 1 - q = (m - q) + 1 := by omega
      rw [heq, Nat.mul_succ]
    simp only [htri, hlin]
    split_ifs <;> omega
  · have h1 : min (s + 1) (m + 1) = m + 1 := min_eq_right (by omega)
    have h2 : min (s + 1) m = m := min_eq_right (by omega)
    rw [h1, h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum :
        (∑ q ∈ Finset.range m,
          ((m + 1 - q) * (m + 1 - q + 1) / 2 +
            (if q + 1 ≤ s then (m + 1 - q) * (m + 1 - q + 1) / 2 else 0) +
            if q + 2 ≤ s then (s - 1 - q) * (m + 1 - q) else 0)) =
        (∑ q ∈ Finset.range m,
          ((m - q) * (m - q + 1) / 2 +
            (if q + 1 ≤ s then (m - q) * (m - q + 1) / 2 else 0) +
            if q + 2 ≤ s then (s - 1 - q) * (m - q) else 0)) +
        (∑ q ∈ Finset.range m,
          ((m + 1 - q) + (if q + 1 ≤ s then (m + 1 - q) else 0) +
            if q + 2 ≤ s then (s - 1 - q) else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro q hq
      have hqm : q < m := Finset.mem_range.mp hq
      have htri : (m + 1 - q) * (m + 1 - q + 1) / 2 = (m - q) * (m - q + 1) / 2 + (m + 1 - q) := by
        have heq : m + 1 - q = (m - q) + 1 := by omega
        rw [heq]
        have hnum : ((m - q) + 1) * ((m - q) + 1 + 1) = (m - q) * ((m - q) + 1) + 2 * ((m - q) + 1) := by ring
        rw [hnum, Nat.add_mul_div_left _ _ (by norm_num)]
      have hlin : (s - 1 - q) * (m + 1 - q) = (s - 1 - q) * (m - q) + (s - 1 - q) := by
        have heq : m + 1 - q = (m - q) + 1 := by omega
        rw [heq, Nat.mul_succ]
      simp only [htri, hlin]
      split_ifs <;> omega
    rw [hsum]
    have hm1 : m + 1 - m = 1 := by omega
    simp only [hm1, Nat.mul_one, show 1 * (1 + 1) / 2 = 1 by rfl]
    split_ifs <;> omega

lemma rankKerDStep_mono (m s : ℕ) : rankKerDStep m s ≤ rankKerDStep (m + 1) s := by
  unfold rankKerDStep
  have hsub : Finset.range (min (s + 1) (m + 1)) ⊆ Finset.range (min (s + 1) (m + 2)) :=
    Finset.range_mono (by omega)
  calc ∑ q ∈ Finset.range (min (s + 1) (m + 1)), _
      ≤ ∑ q ∈ Finset.range (min (s + 1) (m + 1)),
          ((m + 2 - q) + (if q + 1 ≤ s then (m + 2 - q) else 0) +
            if q + 2 ≤ s then (s - 1 - q) else 0) := by
        apply Finset.sum_le_sum; intro q _
        split_ifs <;> omega
    _ ≤ ∑ q ∈ Finset.range (min (s + 1) (m + 2)), _ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

/-- Monotonicity of `rankKerD m s` in `m`. -/
lemma rankKerD_mono_m {m₁ m₂ s : ℕ} (h : m₁ ≤ m₂) : rankKerD m₁ s ≤ rankKerD m₂ s := by
  induction h with
  | refl => exact le_rfl
  | @step n _ ih =>
    rw [rankKerD_succ_eq]
    omega

/-- Global discrete convexity of `m ↦ rankKerD m s`: second difference is `≥ 0`! -/
lemma rankKerD_second_diff (m s : ℕ) :
    2 * rankKerD (m + 1) s ≤ rankKerD m s + rankKerD (m + 2) s := by
  have h1 := rankKerD_succ_eq m s
  have h2 := rankKerD_succ_eq (m + 1) s
  have h3 := rankKerDStep_mono m s
  rw [show m + 2 = (m + 1) + 1 from rfl, h2, h1]
  omega

/-- Global concavity of `k ↦ rankDiffQ d m s k` for all `k ≥ K0 ≥ 1`! -/
theorem rankDiffQ_le_linear_tail (d m s K0 k : ℕ) (hK0 : 1 ≤ K0) (hk : K0 ≤ k) :
    rankDiffQ d m s k ≤
      rankDiffQ d m s K0 + (rankDiffQ d m s K0 - rankDiffQ d m s (K0 - 1)) * ((k - K0 : ℕ) : ℚ) := by
  have hstep_dec : ∀ j : ℕ,
      (rankKerD (m - j) (s - d) : ℤ) - (rankKerD (m - (j + 1)) (s - d) : ℤ) ≥
      (rankKerD (m - (j + 1)) (s - d) : ℤ) - (rankKerD (m - (j + 2)) (s - d) : ℤ) := by
    intro j
    by_cases hj : j + 2 ≤ m
    · have h1 : m - (j + 1) = (m - (j + 2)) + 1 := by omega
      have h2 : m - j = (m - (j + 2)) + 2 := by omega
      rw [h1, h2]
      have hcvx := rankKerD_second_diff (m - (j + 2)) (s - d)
      omega
    · by_cases hj1 : j + 1 ≤ m
      · have h0 : m - (j + 2) = 0 := by omega
        have h1 : m - (j + 1) = 0 := by omega
        have h2 : m - j = 1 := by omega
        rw [h0, h1, h2]
        have hmono : rankKerD 0 (s - d) ≤ rankKerD 1 (s - d) := rankKerD_mono_m (by omega)
        omega
      · have h0 : m - (j + 2) = 0 := by omega
        have h1 : m - (j + 1) = 0 := by omega
        have h2 : m - j = 0 := by omega
        rw [h0, h1, h2]
  -- By induction on t = k - K0, rankKerD(m - (K0 + t)) ≥ rankKerD(m - K0) - t * (rankKerD(m - (K0-1)) - rankKerD(m - K0))
  have hstep_le : ∀ t : ℕ,
      (rankKerD (m - (K0 + t)) (s - d) : ℤ) - (rankKerD (m - (K0 + t + 1)) (s - d) : ℤ) ≤
      (rankKerD (m - (K0 - 1)) (s - d) : ℤ) - (rankKerD (m - K0) (s - d) : ℤ) := by
    intro t
    induction t with
    | zero =>
      have hK : K0 = (K0 - 1) + 1 := by omega
      have hK1 : K0 + 1 = (K0 - 1) + 2 := by omega
      simpa only [Nat.add_zero, ← hK, ← hK1] using hstep_dec (K0 - 1)
    | succ t ih =>
      have h1 := hstep_dec (K0 + t)
      have h2 : K0 + (t + 1) = K0 + t + 1 := by omega
      have h3 : K0 + t + 1 + 1 = K0 + t + 2 := by omega
      rw [h2, h3]; omega
  have hind : ∀ t : ℕ,
      (rankKerD (m - K0) (s - d) : ℤ) - (rankKerD (m - (K0 + t)) (s - d) : ℤ) ≤
      (t : ℤ) * ((rankKerD (m - (K0 - 1)) (s - d) : ℤ) - (rankKerD (m - K0) (s - d) : ℤ)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hs := hstep_le t
      have h1 : K0 + (t + 1) = K0 + t + 1 := by omega
      rw [h1]; push_cast; linarith
  have hk_eq : K0 + (k - K0) = k := by omega
  have hZ := hind (k - K0)
  rw [hk_eq] at hZ
  have hQ : ((rankKerD (m - K0) (s - d) : ℚ) - (rankKerD (m - k) (s - d) : ℚ)) ≤
      ((k - K0 : ℕ) : ℚ) * ((rankKerD (m - (K0 - 1)) (s - d) : ℚ) - (rankKerD (m - K0) (s - d) : ℚ)) := by
    exact_mod_cast hZ
  unfold rankDiffQ
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hle_k : rankKerD (m - k) (s - d) ≤ rankKerD m s :=
      (rankKerD_mono_m (Nat.sub_le m k)).trans (rankKerD_mono_s (Nat.sub_le s d))
    have hle_K0 : rankKerD (m - K0) (s - d) ≤ rankKerD m s :=
      (rankKerD_mono_m (Nat.sub_le m K0)).trans (rankKerD_mono_s (Nat.sub_le s d))
    have hle_K0m : rankKerD (m - (K0 - 1)) (s - d) ≤ rankKerD m s :=
      (rankKerD_mono_m (Nat.sub_le m (K0 - 1))).trans (rankKerD_mono_s (Nat.sub_le s d))
    rw [Nat.cast_sub hle_k, Nat.cast_sub hle_K0, Nat.cast_sub hle_K0m]
    have hm2 : (0 : ℚ) < (m : ℚ) * (m : ℚ) := by
      have : (0 : ℚ) < (m : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      positivity
    rw [show (((rankKerD m s : ℚ) - (rankKerD (m - K0) (s - d) : ℚ)) / ((m : ℚ) * (m : ℚ)) +
        (((rankKerD m s : ℚ) - (rankKerD (m - K0) (s - d) : ℚ)) / ((m : ℚ) * (m : ℚ)) -
          ((rankKerD m s : ℚ) - (rankKerD (m - (K0 - 1)) (s - d) : ℚ)) / ((m : ℚ) * (m : ℚ))) *
        ((k - K0 : ℕ) : ℚ)) =
        (((rankKerD m s : ℚ) - (rankKerD (m - K0) (s - d) : ℚ)) +
          ((rankKerD (m - (K0 - 1)) (s - d) : ℚ) - (rankKerD (m - K0) (s - d) : ℚ)) * ((k - K0 : ℕ) : ℚ)) /
        ((m : ℚ) * (m : ℚ)) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hm2.le

/-- Exact closed form of `resOrdWeighted df mf dg mg 2` whenever `0 < df`, `0 < dg`, and `2 * df ≤ mf`!
All `df * dg` gains from `f` equal `2`, and EVERY gain in `allGainsSorted` is `≤ 2`, so the top
`df * dg` gains sum to `2 * df * dg`! -/
theorem resOrdWeighted_eq_of_two_mul_le (df mf dg mg : ℕ) (hdf_pos : 0 < df) (hdg_pos : 0 < dg)
    (hmf : 2 * df ≤ mf) :
    resOrdWeighted df mf dg mg 2 = dg * mf + df * mg - 2 * df * dg := by
  have hdf : df ≠ 0 := Nat.ne_of_gt hdf_pos
  have hdg : dg ≠ 0 := Nat.ne_of_gt hdg_pos
  unfold resOrdWeighted
  simp only [hdf, hdg, ↓reduceIte]
  suffices htop : ((allGainsSorted df mf dg mg 2).take (df * dg)).sum = 2 * df * dg by
    rw [htop]
  set L := allGainsSorted df mf dg mg 2
  have hperm : L.Perm ((List.range df).flatMap (fun i => List.replicate dg (stepGain mf 2 i)) ++
      (List.range dg).flatMap (fun j => List.replicate df (stepGain mg 2 j))) :=
    List.mergeSort_perm _ _
  have hle2_all : ∀ x ∈ L, x ≤ 2 := by
    intro x hx
    have hx' := hperm.subset hx
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_replicate] at hx'
    rcases hx' with ⟨i, _, _, rfl⟩ | ⟨j, _, _, rfl⟩ <;> (unfold stepGain; omega)
  have hgf_eq : (List.range df).flatMap (fun i => List.replicate dg (stepGain mf 2 i)) =
      List.replicate (df * dg) 2 := by
    have hstep : ∀ i ∈ List.range df, List.replicate dg (stepGain mf 2 i) = List.replicate dg 2 := by
      intro i hi
      have hi' : i < df := List.mem_range.mp hi
      congr 1; unfold stepGain; omega
    rw [List.flatMap_congr hstep]
    have hrep : ∀ n : ℕ, (List.range n).flatMap (fun _ => List.replicate dg 2) = List.replicate (n * dg) 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, ih, ← List.replicate_add]
        congr 1; ring
    exact hrep df
  have hlen_ge : df * dg ≤ L.length := by
    rw [hperm.length_eq, List.length_append, hgf_eq, List.length_replicate]
    omega
  have htake_len : (L.take (df * dg)).length = df * dg := by
    rw [List.length_take]; omega
  -- Upper bound: every element of L.take (df * dg) is ≤ 2, so sum ≤ 2 * df * dg
  have hup : (L.take (df * dg)).sum ≤ 2 * df * dg := by
    have hall : ∀ x ∈ L.take (df * dg), x ≤ 2 := fun x hx => hle2_all x (List.mem_of_mem_take hx)
    have hsum_le : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 2) → l.sum ≤ 2 * l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have ha : a ≤ 2 := hl a (by simp)
        have ht : t.sum ≤ 2 * t.length := ih (fun x hx => hl x (by simp [hx]))
        omega
    have := hsum_le (L.take (df * dg)) hall
    rw [htake_len] at this; linarith
  -- Lower bound: `List.replicate (df * dg) 2` is a sublist of the unsorted list, so by `sum_sublist_le_sum_take_sorted`!
  have hsub : (List.replicate (df * dg) 2).Sublist
      ((List.range df).flatMap (fun i => List.replicate dg (stepGain mf 2 i)) ++
        (List.range dg).flatMap (fun j => List.replicate df (stepGain mg 2 j))) := by
    rw [hgf_eq]
    exact List.sublist_append_left _ _
  have hlo := sum_sublist_le_sum_take_sorted hsub
  rw [List.length_replicate, List.sum_replicate, smul_eq_mul] at hlo
  change df * dg * 2 ≤ (L.take (df * dg)).sum at hlo
  linarith

/-- `O(1)` pure-`ℕ` closed form of `rankKerD m s` (zero `Finset.sum`), so kernel `decide` reduces
Table 3's double loops in milliseconds instead of expanding `Finset.sum` 1M+ times! -/
def sumTri (n : ℕ) : ℕ := n * (n + 1) * (n + 2) / 6

def sumProd (a b n : ℕ) : ℕ :=
  a * b * n + n * (n - 1) * (2 * n - 1) / 6 - (a + b) * (n * (n - 1) / 2)

def rankKerDFast (m s : ℕ) : ℕ :=
  let n0 := min (s + 1) m
  let n1 := min s m
  let n2 := min (s - 1) m
  (sumTri m - sumTri (m - n0)) + (sumTri m - sumTri (m - n1)) + sumProd (s - 1) m n2

lemma two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  exact ⟨k, by omega⟩

lemma six_dvd_tri (n : ℕ) : 6 ∣ n * (n + 1) * (n + 2) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := two_dvd_mul_succ (n + 1)
    refine ⟨a + b, ?_⟩
    have h1 : (n + 1) * (n + 2) * (n + 3) = n * (n + 1) * (n + 2) + 3 * ((n + 1) * (n + 2)) := by ring
    linarith

lemma six_mul_sumTri (n : ℕ) : 6 * sumTri n = n * (n + 1) * (n + 2) :=
  Nat.mul_div_cancel' (six_dvd_tri n)

lemma sumTri_mono {a b : ℕ} (h : a ≤ b) : sumTri a ≤ sumTri b := by
  have ha := six_mul_sumTri a
  have hb := six_mul_sumTri b
  have hle : a * (a + 1) * (a + 2) ≤ b * (b + 1) * (b + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul h (by omega)) (by omega)
  omega

lemma sumTri_succ (n : ℕ) : sumTri (n + 1) = sumTri n + (n + 1) * (n + 2) / 2 := by
  have h1 := six_mul_sumTri n
  have h2 : 6 * sumTri (n + 1) = (n + 1) * (n + 2) * (n + 3) := by
    simpa [add_assoc] using six_mul_sumTri (n + 1)
  have h3 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := by
    simpa [add_assoc] using Nat.mul_div_cancel' (two_dvd_mul_succ (n + 1))
  have hid : (n + 1) * (n + 2) * (n + 3) = n * (n + 1) * (n + 2) + 3 * ((n + 1) * (n + 2)) := by ring
  linarith

lemma sum_tri_range (m n : ℕ) (hn : n ≤ m) :
    (∑ q ∈ Finset.range n, (m - q) * (m - q + 1) / 2) = sumTri m - sumTri (m - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hstep : m - n = (m - (n + 1)) + 1 := by omega
    have hstep2 : m - (n + 1) + 2 = m - n + 1 := by omega
    have hst : sumTri (m - n) = sumTri (m - (n + 1)) + (m - n) * (m - n + 1) / 2 := by
      have h0 := sumTri_succ (m - (n + 1))
      rwa [← hstep, hstep2] at h0
    have hmono1 : sumTri (m - n) ≤ sumTri m := sumTri_mono (by omega)
    have hmono2 : sumTri (m - (n + 1)) ≤ sumTri m := sumTri_mono (by omega)
    omega

lemma six_dvd_sqsum (n : ℕ) : 6 ∣ n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨0, rfl⟩
    | succ k =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨a + (k + 1) * (k + 1), ?_⟩
      have h2a : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
      have h2b : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      simp only [Nat.add_sub_cancel] at ha ⊢
      rw [h2a]
      rw [h2b] at ha
      have hid : (k + 2) * (k + 1) * (2 * k + 3) = (k + 1) * k * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) := by ring
      linarith

lemma two_dvd_linsum (n : ℕ) : 2 ∣ n * (n - 1) := by
  cases n with
  | zero => exact ⟨0, rfl⟩
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [mul_comm]
    exact two_dvd_mul_succ k

lemma sum_prod_range (a b n : ℕ) (ha : n ≤ a) (hb : n ≤ b) :
    (∑ q ∈ Finset.range n, (a - q) * (b - q)) = sumProd a b n := by
  have hZ : ((∑ q ∈ Finset.range n, (a - q) * (b - q) : ℕ) : ℤ) =
      ((a * b * n + n * (n - 1) * (2 * n - 1) / 6 : ℕ) : ℤ) -
      (((a + b) * (n * (n - 1) / 2) : ℕ) : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, ih (by omega) (by omega)]
      have hsq0 : 6 * (n * (n - 1) * (2 * n - 1) / 6) = n * (n - 1) * (2 * n - 1) :=
        Nat.mul_div_cancel' (six_dvd_sqsum n)
      have hsq1 : 6 * ((n + 1) * n * (2 * (n + 1) - 1) / 6) = (n + 1) * n * (2 * (n + 1) - 1) := by
        simpa only [Nat.add_sub_cancel] using Nat.mul_div_cancel' (six_dvd_sqsum (n + 1))
      have hlin0 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' (two_dvd_linsum n)
      have hlin1 : 2 * ((n + 1) * n / 2) = (n + 1) * n := by
        simpa only [Nat.add_sub_cancel] using Nat.mul_div_cancel' (two_dvd_linsum (n + 1))
      have hsq_step : (n + 1) * n * (2 * (n + 1) - 1) / 6 = n * (n - 1) * (2 * n - 1) / 6 + n * n := by
        cases n with
        | zero => simp
        | succ k =>
          have h2a : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
          have h2b : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          simp only [Nat.add_sub_cancel] at hsq0 hsq1 ⊢
          rw [h2a] at hsq1 ⊢
          rw [h2b] at hsq0 ⊢
          have hid : (k + 2) * (k + 1) * (2 * k + 3) = (k + 1) * k * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) := by ring
          linarith
      have hlin_step : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
        cases n with
        | zero => simp
        | succ k =>
          have hid : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          simp only [Nat.add_sub_cancel] at hlin0 hlin1 ⊢
          linarith
      simp only [Nat.add_sub_cancel]
      rw [hsq_step, hlin_step,
        show (((a - n) * (b - n) : ℕ) : ℤ) = ((a : ℤ) - (n : ℤ)) * ((b : ℤ) - (n : ℤ)) by
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]]
      push_cast; ring
  have hle : (a + b) * (n * (n - 1) / 2) ≤ a * b * n + n * (n - 1) * (2 * n - 1) / 6 := by
    have hnn : (0 : ℤ) ≤ ((∑ q ∈ Finset.range n, (a - q) * (b - q) : ℕ) : ℤ) := Nat.cast_nonneg _
    rw [hZ] at hnn
    exact_mod_cast sub_nonneg.mp hnn
  unfold sumProd
  have hZ' : ((∑ q ∈ Finset.range n, (a - q) * (b - q) : ℕ) : ℤ) =
      ((a * b * n + n * (n - 1) * (2 * n - 1) / 6 - (a + b) * (n * (n - 1) / 2) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]; exact hZ
  exact_mod_cast hZ'

theorem rankKerDFast_eq (m s : ℕ) : rankKerDFast m s = rankKerD m s := by
  unfold rankKerDFast rankKerD
  simp only [Finset.sum_add_distrib]
  have h1 : (∑ q ∈ Finset.range (min (s + 1) m), (m - q) * (m - q + 1) / 2) =
      sumTri m - sumTri (m - min (s + 1) m) := sum_tri_range m (min (s + 1) m) (min_le_right _ _)
  have h2 : (∑ q ∈ Finset.range (min (s + 1) m),
      if q + 1 ≤ s then (m - q) * (m - q + 1) / 2 else 0) =
      sumTri m - sumTri (m - min s m) := by
    have hsub : Finset.range (min s m) ⊆ Finset.range (min (s + 1) m) :=
      Finset.range_mono (min_le_min_right m (Nat.le_succ s))
    rw [← Finset.sum_subset hsub]
    · rw [← sum_tri_range m (min s m) (min_le_right _ _)]
      apply Finset.sum_congr rfl; intro q hq
      have hql : q < min s m := Finset.mem_range.mp hq
      rw [if_pos (by omega)]
    · intro q hq hnot
      have hql : q < min (s + 1) m := Finset.mem_range.mp hq
      have hge : min s m ≤ q := by by_contra hlt; exact hnot (Finset.mem_range.mpr (by omega))
      rw [if_neg (by omega)]
  have h3 : (∑ q ∈ Finset.range (min (s + 1) m),
      if q + 2 ≤ s then (s - 1 - q) * (m - q) else 0) =
      sumProd (s - 1) m (min (s - 1) m) := by
    have hsub : Finset.range (min (s - 1) m) ⊆ Finset.range (min (s + 1) m) :=
      Finset.range_mono (min_le_min_right m (by omega))
    rw [← Finset.sum_subset hsub]
    · rw [← sum_prod_range (s - 1) m (min (s - 1) m) (min_le_left _ _) (min_le_right _ _)]
      apply Finset.sum_congr rfl; intro q hq
      have hql : q < min (s - 1) m := Finset.mem_range.mp hq
      rw [if_pos (by omega)]
    · intro q hq hnot
      have hql : q < min (s + 1) m := Finset.mem_range.mp hq
      have hge : min (s - 1) m ≤ q := by by_contra hlt; exact hnot (Finset.mem_range.mpr (by omega))
      rw [if_neg (by omega)]
  rw [h1, h2, h3]

end B6407IntSmallCerts
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407IntSmallCertsPart0

-- merged module Binary6407IntSmallCertsPart1
section Merged_Binary6407IntSmallCertsPart1

set_option Elab.async false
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
def rankDiffNum (d m s k : ℕ) : ℤ :=
  if m == 0 then 0 else (rankKerDFast m s : ℤ) - (rankKerDFast (m - k) (s - d) : ℤ)

lemma rankDiffNum_div_eq (d m s k : ℕ) (hm : 0 < m) :
    (rankDiffNum d m s k : ℚ) / ((m : ℚ) * (m : ℚ)) = rankDiffQ d m s k := by
  have hmne : (m == 0) = false := by simp [Nat.ne_of_gt hm]
  have hle : rankKerD (m - k) (s - d) ≤ rankKerD m s :=
    (rankKerD_mono_m (Nat.sub_le m k)).trans (rankKerD_mono_s (Nat.sub_le s d))
  unfold rankDiffNum rankDiffQ
  simp only [hmne, Bool.false_eq_true, ↓reduceIte, rankKerDFast_eq, Int.cast_sub, Int.cast_natCast, Nat.cast_sub hle]

/-- Exact `O(1)` pure-`ℕ` equivalent of `resOrdWeighted df mf dg mg 2` (zero `List.mergeSort`),
so kernel `decide` reduces all Table 1 and Table 3 certificates in milliseconds! -/
def resOrdWeighted2Fast (df mf dg mg : ℕ) : ℕ :=
  if df == 0 then dg * mf
  else if dg == 0 then df * mg
  else
    let k := df * dg
    let c2 := dg * min df (mf / 2) + df * min dg (mg / 2)
    let c1 := (if mf % 2 == 1 && mf / 2 < df then dg else 0) +
              (if mg % 2 == 1 && mg / 2 < dg then df else 0)
    let t2 := min k c2
    let t1 := min (k - t2) c1
    dg * mf + df * mg - (2 * t2 + t1)

lemma stepGain_two_eq (m i : ℕ) :
    stepGain m 2 i = if i < m / 2 then 2 else if i = m / 2 ∧ m % 2 = 1 then 1 else 0 := by
  unfold stepGain; split_ifs <;> omega

lemma flatMap_stepGain2_counts (d m r : ℕ) :
    let L := (List.range d).flatMap fun i => List.replicate r (stepGain m 2 i)
    L.length = d * r ∧
    L.count 2 = r * min d (m / 2) ∧
    L.count 1 = (if m % 2 = 1 ∧ m / 2 < d then r else 0) ∧
    (∀ a, a ≠ 0 → a ≠ 1 → a ≠ 2 → L.count a = 0) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases ih with ⟨hlen, hc2, hc1, hco⟩
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_replicate, List.count_append,
      List.count_replicate]
    rw [hlen, hc2, hc1]
    have hsg := stepGain_two_eq m d
    refine ⟨by ring, ?_, ?_, ?_⟩
    · rw [hsg]
      by_cases hlt : d < m / 2
      · simp only [hlt, ↓reduceIte, beq_self_eq_true]
        rw [show min (d + 1) (m / 2) = min d (m / 2) + 1 by
          rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]]
        ring
      · have hmin : min (d + 1) (m / 2) = min d (m / 2) := by
          rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
        rw [hmin]
        by_cases heq : d = m / 2 ∧ m % 2 = 1
        · simp [hlt, heq]
        · simp [hlt, heq]
    · rw [hsg]
      by_cases hlt : d < m / 2
      · have h1 : ¬ (m % 2 = 1 ∧ m / 2 < d) := by omega
        have h2 : ¬ (m % 2 = 1 ∧ m / 2 ≤ d) := by omega
        simp [hlt, h1, h2]
      · by_cases heq : d = m / 2 ∧ m % 2 = 1
        · have h1 : ¬ (m % 2 = 1 ∧ m / 2 < d) := by omega
          have h2 : m % 2 = 1 ∧ m / 2 ≤ d := by omega
          simp [hlt, heq, h1, h2]
        · have hiff : (m % 2 = 1 ∧ m / 2 ≤ d) ↔ (m % 2 = 1 ∧ m / 2 < d) := by omega
          simp [hlt, heq, hiff]
    · intro a ha0 ha1 ha2
      rw [hco a ha0 ha1 ha2, zero_add, hsg]
      have h0 : (0 == a) = false := beq_false_of_ne (Ne.symm ha0)
      have h1 : (1 == a) = false := beq_false_of_ne (Ne.symm ha1)
      have h2 : (2 == a) = false := beq_false_of_ne (Ne.symm ha2)
      by_cases hlt : d < m / 2
      · simp [hlt, h2]
      · by_cases heq : d = m / 2 ∧ m % 2 = 1
        · simp [hlt, heq, h1]
        · simp [hlt, heq, h0]

theorem resOrdWeighted2Fast_eq (df mf dg mg : ℕ) :
    resOrdWeighted2Fast df mf dg mg = resOrdWeighted df mf dg mg 2 := by
  unfold resOrdWeighted2Fast resOrdWeighted
  by_cases hdf : df = 0
  · subst hdf; simp
  by_cases hdg : dg = 0
  · subst hdg; simp [hdf]
  have hdfB : (df == 0) = false := beq_false_of_ne hdf
  have hdgB : (dg == 0) = false := beq_false_of_ne hdg
  simp only [hdfB, hdgB, Bool.false_eq_true, ↓reduceIte, hdf, hdg]
  congr 1
  unfold allGainsSorted
  set gf := (List.range df).flatMap fun i => List.replicate dg (stepGain mf 2 i)
  set gg := (List.range dg).flatMap fun j => List.replicate df (stepGain mg 2 j)
  set c2 := dg * min df (mf / 2) + df * min dg (mg / 2)
  set c1 := (if mf % 2 == 1 && mf / 2 < df then dg else 0) +
            (if mg % 2 == 1 && mg / 2 < dg then df else 0)
  set c0 := (gf ++ gg).count 0
  set S := List.replicate c2 2 ++ List.replicate c1 1 ++ List.replicate c0 0
  have hgf := flatMap_stepGain2_counts df mf dg
  have hgg := flatMap_stepGain2_counts dg mg df
  have hgf2 : gf.count 2 = dg * min df (mf / 2) := hgf.2.1
  have hgf1 : gf.count 1 = (if mf % 2 = 1 ∧ mf / 2 < df then dg else 0) := hgf.2.2.1
  have hgfo : ∀ a, a ≠ 0 → a ≠ 1 → a ≠ 2 → gf.count a = 0 := hgf.2.2.2
  have hgg2 : gg.count 2 = df * min dg (mg / 2) := hgg.2.1
  have hgg1 : gg.count 1 = (if mg % 2 = 1 ∧ mg / 2 < dg then df else 0) := hgg.2.2.1
  have hggo : ∀ a, a ≠ 0 → a ≠ 1 → a ≠ 2 → gg.count a = 0 := hgg.2.2.2
  have hc1_eq : c1 = (if mf % 2 = 1 ∧ mf / 2 < df then dg else 0) +
      (if mg % 2 = 1 ∧ mg / 2 < dg then df else 0) := by
    dsimp [c1]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  have hperm_raw : (gf ++ gg).Perm S := by
    rw [List.perm_iff_count]
    intro a
    simp only [S, List.count_append, List.count_replicate]
    by_cases ha0 : a = 0
    · subst ha0; simp [c0, List.count_append]
    by_cases ha1 : a = 1
    · subst ha1; simp [hgf1, hgg1, hc1_eq]
    by_cases ha2 : a = 2
    · subst ha2; simp [hgf2, hgg2, c2]
    · simp [hgfo a ha0 ha1 ha2, hggo a ha0 ha1 ha2, Ne.symm ha0, Ne.symm ha1, Ne.symm ha2]
  have hS_pw : S.Pairwise (· ≥ ·) := by
    dsimp only [S]
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
             List.pairwise_replicate.mpr (Or.inr le_rfl),
             fun x hx y hy => by rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]; omega⟩,
            List.pairwise_replicate.mpr (Or.inr le_rfl),
            fun x hx y hy => by
              rw [(List.mem_replicate.mp hy).2]
              rcases List.mem_append.mp hx with h | h
              · rw [(List.mem_replicate.mp h).2]; omega
              · rw [(List.mem_replicate.mp h).2]; omega⟩
  have hsort_eq : (gf ++ gg).mergeSort (· ≥ ·) = S :=
    ((List.mergeSort_perm (gf ++ gg) (· ≥ ·)).trans hperm_raw).eq_of_pairwise
      (fun a b _ _ h1 h2 => le_antisymm h2 h1)
      (List.pairwise_mergeSort' (· ≥ ·) (gf ++ gg)) hS_pw
  rw [hsort_eq]
  dsimp only [S]
  rw [List.append_assoc, List.take_append, List.take_replicate, List.length_replicate,
      List.take_append, List.take_replicate, List.length_replicate, List.take_replicate,
      List.sum_append, List.sum_append, List.sum_replicate, List.sum_replicate, List.sum_replicate]
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
  have hsub : df * dg - c2 = df * dg - min (df * dg) c2 := by omega
  rw [hsub]; ring

/-! ### Part 1: Exact `resYKerD1` helper matching `gen_exact_master_6401.py` bit-for-bit -/

def resYKerD1Ord (d0 d1 k : ℕ) : ℕ :=
  if k == 0 then 0
  else
    let dp := max d0 (d1 + 1)
    let dg := d1 / 2
    if dg == 0 then 0
    else
      let vKer := resOrdWeighted2Fast dp (4 * k + 2) dg (2 * k - 1) - 2 * dg
      let vPln := resOrdExact d0 (2 * k - 1) d1 (2 * k - 1) + (dp - d0) * (2 * k - 1 - d1)
      max vKer vPln

def resYKerD1MinLe (d1 k : ℕ) : ℕ :=
  ((List.range (d1 + 2)).map (fun d0 => resYKerD1Ord d0 d1 k)).foldl Nat.min (resYKerD1Ord 0 d1 k)

def resYKerD1Fn (d1 d0Eff k : ℕ) : ℕ :=
  if d0Eff == d1 + 1 then resYKerD1MinLe d1 k else resYKerD1Ord d0Eff d1 k

lemma resYKerD1Ord_large (d0 d1 k : ℕ) (hd1 : 2 ≤ d1) (hk : max d0 (d1 + 1) + 3 ≤ k) :
    resYKerD1Ord d0 d1 k =
      max (d1 / 2 * (4 * k + 2) + max d0 (d1 + 1) * (2 * k - 1) - 2 * max d0 (d1 + 1) * (d1 / 2) - 2 * (d1 / 2))
        ((d1 + max d0 (d1 + 1)) * (2 * k - 1) - max d0 (d1 + 1) * d1) := by
  set dp := max d0 (d1 + 1)
  set dg := d1 / 2
  have hdp_ge : d1 + 1 ≤ dp := le_max_right _ _
  have hd0_le_dp : d0 ≤ dp := le_max_left _ _
  have h2k_ge : 2 * dp + 5 ≤ 2 * k - 1 := by omega
  have hk0 : (k == 0) = false := by simp; omega
  have hdg0 : (d1 / 2 == 0) = false := by simp; omega
  unfold resYKerD1Ord
  simp only [hk0, Bool.false_eq_true, ↓reduceIte, hdg0, resOrdWeighted2Fast_eq]
  change max (resOrdWeighted dp (4 * k + 2) dg (2 * k - 1) 2 - 2 * dg)
      (resOrdExact d0 (2 * k - 1) d1 (2 * k - 1) + (dp - d0) * (2 * k - 1 - d1)) =
    max (dg * (4 * k + 2) + dp * (2 * k - 1) - 2 * dp * dg - 2 * dg)
      ((d1 + dp) * (2 * k - 1) - dp * d1)
  have hker : resOrdWeighted dp (4 * k + 2) dg (2 * k - 1) 2 =
      dg * (4 * k + 2) + dp * (2 * k - 1) - 2 * dp * dg :=
    resOrdWeighted_eq_of_two_mul_le dp (4 * k + 2) dg (2 * k - 1) (by omega) (by dsimp [dg]; omega) (by omega)
  have hpln : resOrdExact d0 (2 * k - 1) d1 (2 * k - 1) + (dp - d0) * (2 * k - 1 - d1) =
      (d1 + dp) * (2 * k - 1) - dp * d1 := by
    unfold resOrdExact
    by_cases hd0 : d0 = 0
    · subst hd0
      have hdp : dp = d1 + 1 := by dsimp [dp]; omega
      simp only [↓reduceIte, Nat.sub_zero]
      have h1 : d1 ≤ 2 * k - 1 := by omega
      have hsub4 : dp * d1 ≤ (d1 + dp) * (2 * k - 1) := by nlinarith
      zify [h1, hsub4]
      ring
    · have hd1ne : d1 ≠ 0 := by omega
      simp only [hd0, hd1ne, ↓reduceIte]
      have h0a : d0 - (2 * k - 1) = 0 := by omega
      have h1a : d1 - (2 * k - 1) = 0 := by omega
      rw [h0a, h1a, Nat.zero_mul, Nat.add_zero]
      have hsub1 : d0 * d1 ≤ d1 * (2 * k - 1) + d0 * (2 * k - 1) := by nlinarith
      have hsub3 : d1 ≤ 2 * k - 1 := by omega
      have hsub4 : dp * d1 ≤ (d1 + dp) * (2 * k - 1) := by nlinarith
      zify [hsub1, hd0_le_dp, hsub3, hsub4]
      ring
  rw [hker, hpln]

lemma resYKerD1Ord_ge_tail (d0 d1 k : ℕ) (hd1 : 2 ≤ d1) (hk : max d0 (d1 + 1) + 3 ≤ k) :
    resYKerD1Ord d0 d1 (max d0 (d1 + 1) + 3) + 2 * (d1 + max d0 (d1 + 1)) * (k - (max d0 (d1 + 1) + 3)) ≤
      resYKerD1Ord d0 d1 k := by
  set dp := max d0 (d1 + 1)
  set K0 := dp + 3
  set dg := d1 / 2
  have hdp_ge : d1 + 1 ≤ dp := le_max_right _ _
  have hK0_eq : K0 = dp + 3 := rfl
  change resYKerD1Ord d0 d1 K0 + 2 * (d1 + dp) * (k - K0) ≤ resYKerD1Ord d0 d1 k
  have h2K0_ge : 2 * dp + 5 ≤ 2 * K0 - 1 := by omega
  have h2k_ge : 2 * dp + 5 ≤ 2 * k - 1 := by omega
  rw [resYKerD1Ord_large d0 d1 K0 hd1 le_rfl, resYKerD1Ord_large d0 d1 k hd1 hk]
  have h2dg : 2 * dg ≤ d1 := Nat.mul_div_le d1 2
  have hdg_pos : 1 ≤ dg := by dsimp [dg]; omega
  by_cases heven : 2 * dg = d1
  · have hK_ker : dg * (4 * K0 + 2) + dp * (2 * K0 - 1) - 2 * dp * dg - 2 * dg =
        (d1 + dp) * (2 * K0 - 1) - dp * d1 + d1 := by
      have h1 : dp * d1 ≤ (d1 + dp) * (2 * K0 - 1) := by nlinarith
      have h2 : 2 * dp * dg ≤ dg * (4 * K0 + 2) + dp * (2 * K0 - 1) := by nlinarith
      have h3 : 2 * dg ≤ dg * (4 * K0 + 2) + dp * (2 * K0 - 1) - 2 * dp * dg := by
        zify [h2]; nlinarith
      zify [h1, h2, h3, show 1 ≤ 2 * K0 by omega]; nlinarith
    have hk_ker : dg * (4 * k + 2) + dp * (2 * k - 1) - 2 * dp * dg - 2 * dg =
        (d1 + dp) * (2 * k - 1) - dp * d1 + d1 := by
      have h1 : dp * d1 ≤ (d1 + dp) * (2 * k - 1) := by nlinarith
      have h2 : 2 * dp * dg ≤ dg * (4 * k + 2) + dp * (2 * k - 1) := by nlinarith
      have h3 : 2 * dg ≤ dg * (4 * k + 2) + dp * (2 * k - 1) - 2 * dp * dg := by
        zify [h2]; nlinarith
      zify [h1, h2, h3, show 1 ≤ 2 * k by omega]; nlinarith
    rw [hK_ker, hk_ker]
    have hm1 : max ((d1 + dp) * (2 * K0 - 1) - dp * d1 + d1) ((d1 + dp) * (2 * K0 - 1) - dp * d1) =
        (d1 + dp) * (2 * K0 - 1) - dp * d1 + d1 := Nat.max_eq_left (by omega)
    have hm2 : max ((d1 + dp) * (2 * k - 1) - dp * d1 + d1) ((d1 + dp) * (2 * k - 1) - dp * d1) =
        (d1 + dp) * (2 * k - 1) - dp * d1 + d1 := Nat.max_eq_left (by omega)
    rw [hm1, hm2]
    have hle1 : dp * d1 ≤ (d1 + dp) * (2 * K0 - 1) := by nlinarith
    have hle2 : dp * d1 ≤ (d1 + dp) * (2 * k - 1) := by nlinarith
    have hK0_le : K0 ≤ k := hk
    zify [hle1, hle2, hK0_le, show 1 ≤ 2 * K0 by omega, show 1 ≤ 2 * k by omega]; ring_nf; linarith
  · have hodd : d1 = 2 * dg + 1 := by omega
    have hleK : dg * (4 * K0 + 2) + dp * (2 * K0 - 1) - 2 * dp * dg - 2 * dg ≤
        (d1 + dp) * (2 * K0 - 1) - dp * d1 := by
      have h1 : dp * d1 ≤ (d1 + dp) * (2 * K0 - 1) := by nlinarith
      have h2 : 2 * dp * dg ≤ dg * (4 * K0 + 2) + dp * (2 * K0 - 1) := by nlinarith
      have h3 : 2 * dg ≤ dg * (4 * K0 + 2) + dp * (2 * K0 - 1) - 2 * dp * dg := by
        zify [h2]; nlinarith
      zify [h1, h2, h3, show 1 ≤ 2 * K0 by omega]; nlinarith
    rw [Nat.max_eq_right hleK]
    refine le_trans ?_ (le_max_right _ _)
    change ((d1 + dp) * (2 * K0 - 1) - dp * d1) + 2 * (d1 + dp) * (k - K0) ≤ (d1 + dp) * (2 * k - 1) - dp * d1
    have hle1 : dp * d1 ≤ (d1 + dp) * (2 * K0 - 1) := by nlinarith
    have hle2 : dp * d1 ≤ (d1 + dp) * (2 * k - 1) := by nlinarith
    have hK0_le : K0 ≤ k := hk
    zify [hle1, hle2, hK0_le, show 1 ≤ 2 * K0 by omega, show 1 ≤ 2 * k by omega]; ring_nf; linarith

lemma resYKerD1Fn_ge_tail (d1 d0Eff k : ℕ) (hd1 : 2 ≤ d1) (hk : max d0Eff (d1 + 1) + 3 ≤ k) :
    resYKerD1Fn d1 d0Eff (max d0Eff (d1 + 1) + 3) +
      2 * (d1 + max d0Eff (d1 + 1)) * (k - (max d0Eff (d1 + 1) + 3)) ≤
      resYKerD1Fn d1 d0Eff k := by
  unfold resYKerD1Fn
  by_cases heq : d0Eff = d1 + 1
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    unfold resYKerD1MinLe
    have hfold_le : ∀ (f g : ℕ → ℕ) (c : ℕ) (l : List ℕ) (a b : ℕ),
        a + c ≤ b → (∀ x ∈ l, f x + c ≤ g x) →
        (l.map f).foldl Nat.min a + c ≤ (l.map g).foldl Nat.min b := by
      intro f g c l
      induction l with
      | nil => intro a b hab _; simpa using hab
      | cons x xs ih =>
        intro a b hab hfg
        simp only [List.map_cons, List.foldl_cons]
        apply ih
        · have hx := hfg x (by simp)
          change min a (f x) + c ≤ min b (g x)
          omega
        · intro y hy; exact hfg y (by simp [hy])
    have hdp_eq : max (d1 + 1) (d1 + 1) = d1 + 1 := max_self _
    apply hfold_le
    · have h0 := resYKerD1Ord_ge_tail 0 d1 k hd1 (by omega)
      have hm0 : max 0 (d1 + 1) = d1 + 1 := by omega
      rw [hm0] at h0; rw [hdp_eq]; exact h0
    · intro d0 hd0
      have hd0_le : d0 < d1 + 2 := List.mem_range.mp hd0
      have hmd : max d0 (d1 + 1) = d1 + 1 := by omega
      have h0 := resYKerD1Ord_ge_tail d0 d1 k hd1 (by omega)
      rw [hmd] at h0; rw [hdp_eq]; exact h0
  · have hne : (d0Eff == d1 + 1) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact resYKerD1Ord_ge_tail d0Eff d1 k hd1 hk

/-! ### Part 2: Table 1 (`deg_R = 1` outside Table 4) pure-`Int` checker & soundness -/

/-- Exact integer certificate for one Table 1 bin `[cLo, cHi]` at `(d1, d0Eff)`.
`m = 0` means the bin is infeasible (contradiction); `m > 0` proves surplus `> δNum / δDen`
and attaches `CapWitness` `cap1` (`q₀ = 1`) and, when `cLo < 13`, `cap2` (`q₀ = 2`). -/
structure T1Cert where
  d1 : ℕ
  d0Eff : ℕ
  cLoNum : ℕ
  cLoDen : ℕ
  cHiNum : ℕ
  cHiDen : ℕ
  m : ℕ
  s : ℕ
  ua : ℕ
  vf1 : ℕ
  vlc1 : ℕ
  vres : ℕ
  vx : ℕ
  unNum : ℤ
  δNum : ℕ
  δDen : ℕ
  cap1 : CapWitness
  hasCap2 : Bool
  cap2 : CapWitness
  deriving Repr

/-- Pure-`Int` endpoint check for Table 1 at `c = cNum / cDen`:
Verifies `un_req - ua * B6407HybridP64.A/N + vf1 * ((c-1)*wY + 1)/N + vlc1 * ((c-1-d1)*wY + 1)/N +
  (if d1 ≥ 2 then vres * ((d1*c + dp*(c-1-d1))*wY + dp)/N else 0) - vx * B6407SharpQuotient.vquotLbQ(1, m, s, c)
  ≤ -vx * δNum / δDen` (strict `< 0` when `m = 0`). -/
def checkT1Endpoint (c : T1Cert) (cNum cDen : ℕ) : Bool :=
  let dp : ℕ := max c.d0Eff (c.d1 + 1)
  let hasRes : Bool := decide (2 ≤ c.d1)
  let mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
  -- Common denominator without vquot: N * mDen * cDen
  -- Linear numerator over N * cDen (independent of m):
  let cZ : ℤ := (cNum : ℤ)
  let dZ : ℤ := (cDen : ℤ)
  let linNum : ℤ :=
    -(c.ua : ℤ) * (B6407HybridP64.A : ℤ) * dZ +
    (c.vf1 : ℤ) * ((cZ - dZ) * (wY : ℤ) + dZ) +
    (c.vlc1 : ℤ) * ((cZ - (1 + (c.d1 : ℤ)) * dZ) * (wY : ℤ) + dZ) +
    if hasRes then
      (c.vres : ℤ) * (((c.d1 : ℤ) * cZ + (dp : ℤ) * (cZ - (1 + (c.d1 : ℤ)) * dZ)) * (wY : ℤ) + (dp : ℤ) * dZ)
    else 0
  if c.m == 0 then
    -- mDen = 1, vx = 0: check unNum * N * cDen + linNum < 0
    c.unNum * (N : ℤ) * dZ + linNum < 0
  else
    -- B6407SharpQuotient.vquotLbQ = vN / (N * mDen * 8 * wY * cDen^2)
    let vN : ℤ := B6407SharpQuotient.vquotNum 1 c.m c.s cZ dZ
    let scale : ℤ := 8 * (wY : ℤ) * dZ
    -- objNum over D = N * mDen * 8 * wY * dZ^2:
    let objNum : ℤ :=
      (c.unNum * (N : ℤ) * dZ + linNum * mDen) * scale - (c.vx : ℤ) * vN
    let D : ℤ := (N : ℤ) * mDen * scale * dZ
    -- Strict: objNum * δDen < -(vx * δNum) * D
    objNum * (c.δDen : ℤ) < -((c.vx : ℤ) * (c.δNum : ℤ) * D)

def checkT1Cert (c : T1Cert) : Bool :=
  if c.cLoDen == 0 || c.cHiDen == 0 then false
  else if !decide ((c.cLoNum : ℤ) * (c.cHiDen : ℤ) < (c.cHiNum : ℤ) * (c.cLoDen : ℤ)) then false
  else if c.m == 0 && c.vx != 0 then false
  else if c.m != 0 && (c.s < 1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
  else
    let dp : ℕ := max c.d0Eff (c.d1 + 1)
    let K0 : ℕ := dp + 3
    let hasRes : Bool := decide (2 ≤ c.d1)
    let mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
    -- Slope check: -vx * (rks[K0] - rks[K0-1]) + 2*vlc1 + (if hasRes then 2*(d1+dp)*vres else 0) ≥ 0
    let slopeNum : ℤ := rankDiffNum 1 c.m c.s K0 - rankDiffNum 1 c.m c.s (K0 - 1)
    let slopeOk : Bool :=
      (c.vx : ℤ) * slopeNum ≤
        (2 * (c.vlc1 : ℤ) + if hasRes then 2 * ((c.d1 : ℤ) + (dp : ℤ)) * (c.vres : ℤ) else 0) * mDen
    -- Pointwise check for all k ∈ 0..K0:
    let ptOk : Bool :=
      (List.range (K0 + 1)).all fun k =>
        let rkN : ℤ := rankDiffNum 1 c.m c.s k
        let h1 : ℤ := max 0 ((c.ua : ℤ) - (c.vf1 : ℤ) * ((2 * k - 1 : ℕ) : ℤ))
        let resTerm : ℤ := if hasRes then (c.vres : ℤ) * (resYKerD1Fn c.d1 c.d0Eff k : ℤ) else 0
        let lhs : ℤ :=
          (c.vx : ℤ) * rkN + (h1 - (c.vlc1 : ℤ) * ((2 * k - 1 - c.d1 : ℕ) : ℤ) - resTerm) * mDen
        lhs ≤ c.unNum
    let epOk : Bool :=
      checkT1Endpoint c c.cLoNum c.cLoDen && checkT1Endpoint c c.cHiNum c.cHiDen
    let capOk : Bool :=
      if c.m == 0 then true
      else
        checkCapWitness 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 1 1 c.cap1 &&
        (!c.hasCap2 || checkCapWitness 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 1 2 c.cap2)
    slopeOk && ptOk && epOk && capOk

/-- Soundness of `checkT1Cert`: for ANY point-order profile `k : Idx → ℕ` and bad set `Az ⊆ univ`
with `B6407HybridP64.A ≤ Az.card` satisfying the three Table 1 algebraic sum bounds at `c ∈ [cLo, cHi]`:
- if `c.m = 0`, derives `False`;
- if `0 < c.m`, proves exact quotient-interpolation surplus `> δNum / δDen` AND `checkCapWitness`! -/
theorem checkT1Cert_sound (c : T1Cert) (hchk : checkT1Cert c = true)
    (cVal : ℚ) (hlo : (c.cLoNum : ℚ) / (c.cLoDen : ℚ) ≤ cVal)
    (hhi : cVal ≤ (c.cHiNum : ℚ) / (c.cHiDen : ℚ))
    (Az : Finset Idx) (hAz : B6407HybridP64.A ≤ Az.card)
    (k : Idx → ℕ)
    (hf1 : (∑ i ∈ Az, ((2 * k i - 1 : ℕ) : ℚ)) ≤ (cVal - 1) * (wY : ℚ) + 1)
    (hlc1 : (∑ i : Idx, ((2 * k i - 1 - c.d1 : ℕ) : ℚ)) ≤ (cVal - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1)
    (hres : 2 ≤ c.d1 →
      (∑ i : Idx, (resYKerD1Fn c.d1 c.d0Eff (k i) : ℚ)) ≤
        ((c.d1 : ℚ) * cVal + ((max c.d0Eff (c.d1 + 1) : ℕ) : ℚ) * (cVal - 1 - (c.d1 : ℚ))) * (wY : ℚ) +
          ((max c.d0Eff (c.d1 + 1) : ℕ) : ℚ)) :
    (c.m = 0 → False) ∧
    (0 < c.m →
      (c.δNum : ℚ) / (c.δDen : ℚ) <
        B6407SharpQuotient.vquotLbQ 1 c.m c.s cVal - (∑ i : Idx, rankDiffQ 1 c.m c.s (k i)) / (N : ℚ) ∧
      checkCapWitness 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 1 1 c.cap1 = true ∧
      (c.hasCap2 = true → checkCapWitness 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 1 2 c.cap2 = true)) := by
  unfold checkT1Cert at hchk
  dsimp only at hchk
  by_cases h1 : (c.cLoDen == 0 || c.cHiDen == 0) = true
  · rw [if_pos h1] at hchk; cases hchk
  rw [if_neg h1] at hchk
  by_cases h2 : (!decide ((c.cLoNum : ℤ) * (c.cHiDen : ℤ) < (c.cHiNum : ℤ) * (c.cLoDen : ℤ))) = true
  · rw [if_pos h2] at hchk; cases hchk
  rw [if_neg h2] at hchk
  by_cases h3 : (c.m == 0 && c.vx != 0) = true
  · rw [if_pos h3] at hchk; cases hchk
  rw [if_neg h3] at hchk
  by_cases h4 : (c.m != 0 && (c.s < 1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0)) = true
  · rw [if_pos h4] at hchk; cases hchk
  rw [if_neg h4] at hchk
  have hcLoD : 0 < c.cLoDen := by by_contra h; simp [show c.cLoDen = 0 by omega] at h1
  have hcHiD : 0 < c.cHiDen := by by_contra h; simp [show c.cHiDen = 0 by omega] at h1
  have hcltZ : (c.cLoNum : ℤ) * c.cHiDen < (c.cHiNum : ℤ) * c.cLoDen := by
    have h' : decide ((c.cLoNum : ℤ) * c.cHiDen < (c.cHiNum : ℤ) * c.cLoDen) = true := by
      cases hb : decide ((c.cLoNum : ℤ) * c.cHiDen < (c.cHiNum : ℤ) * c.cLoDen)
      · simp [hb] at h2
      · rfl
    exact decide_eq_true_eq.mp h'
  have hcLoDQ : (0 : ℚ) < (c.cLoDen : ℚ) := by exact_mod_cast hcLoD
  have hcHiDQ : (0 : ℚ) < (c.cHiDen : ℚ) := by exact_mod_cast hcHiD
  have hcltQ : (c.cLoNum : ℚ) / (c.cLoDen : ℚ) < (c.cHiNum : ℚ) / (c.cHiDen : ℚ) := by
    rw [div_lt_div_iff₀ hcLoDQ hcHiDQ]; exact_mod_cast hcltZ
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hslope, hpt⟩, ⟨hepLo, hepHi⟩⟩, hcap⟩
  set dp : ℕ := max c.d0Eff (c.d1 + 1)
  set K0 : ℕ := dp + 3
  set mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
  have hmDen_pos : 0 < mDen := by
    dsimp [mDen]; split_ifs with hm0
    · norm_num
    · have : 0 < c.m := Nat.pos_of_ne_zero (fun h => by simp [h] at hm0)
      positivity
  have hmDenQ : (0 : ℚ) < (mDen : ℚ) := by exact_mod_cast hmDen_pos
  have hNQ : (0 : ℚ) < (N : ℚ) := by norm_num [N]
  have hcardIdx : (Fintype.card Idx : ℚ) = (N : ℚ) := by
    have : Fintype.card Idx = N := by simp [Idx, N]
    exact_mod_cast this
  -- Step 1: Pointwise bound for EVERY k0 : ℕ (both k0 ≤ K0 and k0 > K0)!
  have hrk_eq : ∀ k0 : ℕ, (c.vx : ℚ) * ((rankDiffNum 1 c.m c.s k0 : ℚ) / (mDen : ℚ)) =
      (c.vx : ℚ) * rankDiffQ 1 c.m c.s k0 := by
    intro k0
    by_cases hm0 : c.m = 0
    · have hvx0 : c.vx = 0 := by
        by_contra hne; simp [hm0, hne] at h3
      simp [hvx0]
    · have hmpos : 0 < c.m := Nat.pos_of_ne_zero hm0
      have hmne : (c.m == 0) = false := beq_false_of_ne hm0
      have hmDen_eq : (mDen : ℚ) = (c.m : ℚ) * (c.m : ℚ) := by
        dsimp [mDen]; simp [hmne]
      rw [hmDen_eq, rankDiffNum_div_eq 1 c.m c.s k0 hmpos]
  have hpt_all : ∀ (k0 : ℕ) (α : ℚ), (α = 0 ∨ α = 1) →
      (c.vx : ℚ) * rankDiffQ 1 c.m c.s k0 + (c.ua : ℚ) * α ≤
      (c.unNum : ℚ) / (mDen : ℚ) +
      (c.vf1 : ℚ) * (α * ((2 * k0 - 1 : ℕ) : ℚ)) +
      (c.vlc1 : ℚ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) +
      (if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff k0 : ℚ) else 0) := by
    have hpt_le : ∀ k0 ≤ K0,
        (c.vx : ℚ) * rankDiffQ 1 c.m c.s k0 +
        max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ)) ≤
        (c.unNum : ℚ) / (mDen : ℚ) +
        (c.vlc1 : ℚ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) +
        (if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff k0 : ℚ) else 0) := by
      intro k0 hk0
      have hmem : k0 ∈ List.range (K0 + 1) := List.mem_range.mpr (by omega)
      have hb := decide_eq_true_eq.mp (List.all_eq_true.mp hpt k0 hmem)
      have hQ : ((c.vx : ℚ) * (rankDiffNum 1 c.m c.s k0 : ℚ) +
          (max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ)) -
            (c.vlc1 : ℚ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) -
            (if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff k0 : ℚ) else 0)) * (mDen : ℚ)) ≤
          (c.unNum : ℚ) := by
        have hZ : ((c.vx : ℤ) * rankDiffNum 1 c.m c.s k0 +
            (max (0 : ℤ) ((c.ua : ℤ) - (c.vf1 : ℤ) * ((2 * k0 - 1 : ℕ) : ℤ)) -
              (c.vlc1 : ℤ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℤ) -
              (if 2 ≤ c.d1 then (c.vres : ℤ) * (resYKerD1Fn c.d1 c.d0Eff k0 : ℤ) else 0)) * mDen : ℚ) ≤
            (c.unNum : ℚ) := by
          exact_mod_cast (by simpa [decide_eq_true_eq] using hb :
            (c.vx : ℤ) * rankDiffNum 1 c.m c.s k0 +
            (max (0 : ℤ) ((c.ua : ℤ) - (c.vf1 : ℤ) * ((2 * k0 - 1 : ℕ) : ℤ)) -
              (c.vlc1 : ℤ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℤ) -
              (if 2 ≤ c.d1 then (c.vres : ℤ) * (resYKerD1Fn c.d1 c.d0Eff k0 : ℤ) else 0)) * mDen ≤ c.unNum)
        push_cast [Int.cast_max] at hZ
        split_ifs at hZ ⊢ <;> linarith
      rw [← hrk_eq k0]
      have hdiv := div_le_div_of_nonneg_right hQ hmDenQ.le
      rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
      linarith
    intro k0 α hα
    have hα_max : (c.ua : ℚ) * α - (c.vf1 : ℚ) * (α * ((2 * k0 - 1 : ℕ) : ℚ)) ≤
        max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ)) := by
      rcases hα with rfl | rfl
      · simp only [mul_zero, zero_mul, sub_zero, le_max_left]
      · simp only [mul_one, one_mul, le_max_right]
    by_cases hk0 : k0 ≤ K0
    · linarith [hpt_le k0 hk0]
    · have hgt : K0 ≤ k0 := by omega
      have hbase := hpt_le K0 le_rfl
      have hmax_mono : max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ)) ≤
          max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * K0 - 1 : ℕ) : ℚ)) := by
        apply max_le (le_max_left _ _)
        refine le_trans ?_ (le_max_right _ _)
        have h1 : ((2 * K0 - 1 : ℕ) : ℚ) ≤ ((2 * k0 - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * K0 - 1 ≤ 2 * k0 - 1)
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ (c.vf1 : ℚ) by positivity)
        linarith only [h2]
      have htail_rk := rankDiffQ_le_linear_tail 1 c.m c.s K0 k0 (by dsimp [K0]; omega) hgt
      have hslZ := decide_eq_true_eq.mp hslope
      have hslQ : (c.vx : ℚ) * (rankDiffQ 1 c.m c.s K0 - rankDiffQ 1 c.m c.s (K0 - 1)) ≤
          2 * (c.vlc1 : ℚ) + (if 2 ≤ c.d1 then 2 * ((c.d1 : ℚ) + (dp : ℚ)) * (c.vres : ℚ) else 0) := by
        have h1 : ((c.vx : ℚ) * ((rankDiffNum 1 c.m c.s K0 : ℚ) - (rankDiffNum 1 c.m c.s (K0 - 1) : ℚ))) ≤
            (2 * (c.vlc1 : ℚ) + (if 2 ≤ c.d1 then 2 * ((c.d1 : ℚ) + (dp : ℚ)) * (c.vres : ℚ) else 0)) * (mDen : ℚ) := by
          have hZ : ((c.vx : ℤ) * (rankDiffNum 1 c.m c.s K0 - rankDiffNum 1 c.m c.s (K0 - 1)) : ℚ) ≤
              ((2 * (c.vlc1 : ℤ) + if 2 ≤ c.d1 then 2 * ((c.d1 : ℤ) + (dp : ℤ)) * (c.vres : ℤ) else 0) * mDen : ℚ) := by
            exact_mod_cast (by simpa [decide_eq_true_eq] using hslZ)
          push_cast at hZ
          split_ifs at hZ ⊢ <;> linarith
        have h2 := div_le_div_of_nonneg_right h1 hmDenQ.le
        rw [mul_div_cancel_right₀ _ hmDenQ.ne'] at h2
        have h3 : (c.vx : ℚ) * ((rankDiffNum 1 c.m c.s K0 : ℚ) - (rankDiffNum 1 c.m c.s (K0 - 1) : ℚ)) / (mDen : ℚ) =
            (c.vx : ℚ) * (rankDiffQ 1 c.m c.s K0 - rankDiffQ 1 c.m c.s (K0 - 1)) := by
          rw [mul_sub, sub_div, mul_div_assoc, mul_div_assoc, hrk_eq K0, hrk_eq (K0 - 1), ← mul_sub]
        linarith
      have hlc1_tail : ((2 * K0 - 1 - c.d1 : ℕ) : ℚ) + 2 * ((k0 - K0 : ℕ) : ℚ) ≤ ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) := by
        have : (2 * K0 - 1 - c.d1) + 2 * (k0 - K0) ≤ 2 * k0 - 1 - c.d1 := by dsimp [K0, dp] at *; omega
        exact_mod_cast this
      have hres_tail : (if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff K0 : ℚ) +
          2 * ((c.d1 : ℚ) + (dp : ℚ)) * (c.vres : ℚ) * ((k0 - K0 : ℕ) : ℚ) else 0) ≤
          (if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff k0 : ℚ) else 0) := by
        split_ifs with hd2
        · have hfn := resYKerD1Fn_ge_tail c.d1 c.d0Eff k0 hd2 hgt
          have hfnQ : (resYKerD1Fn c.d1 c.d0Eff K0 : ℚ) +
              2 * ((c.d1 : ℚ) + (dp : ℚ)) * ((k0 - K0 : ℕ) : ℚ) ≤ (resYKerD1Fn c.d1 c.d0Eff k0 : ℚ) := by
            exact_mod_cast hfn
          have hm := mul_le_mul_of_nonneg_left hfnQ (show (0 : ℚ) ≤ (c.vres : ℚ) by positivity)
          linarith only [hm]
        · exact le_rfl
      have hstep_nn : (0 : ℚ) ≤ ((k0 - K0 : ℕ) : ℚ) := by positivity
      have hvx_nn : (0 : ℚ) ≤ (c.vx : ℚ) := by positivity
      have hvlc1_nn : (0 : ℚ) ≤ (c.vlc1 : ℚ) := by positivity
      have hrk_mul := mul_le_mul_of_nonneg_left htail_rk hvx_nn
      have hsl_mul := mul_le_mul_of_nonneg_right hslQ hstep_nn
      have hlc1_mul := mul_le_mul_of_nonneg_left hlc1_tail hvlc1_nn
      split_ifs at hbase hres_tail hsl_mul ⊢ <;>
        linarith only [hα_max, hbase, hmax_mono, hrk_mul, hsl_mul, hlc1_mul, hres_tail]
  -- Step 2: Sum hpt_all over all i : Idx and divide by N!
  have hsum_all : (c.vx : ℚ) * ((∑ i : Idx, rankDiffQ 1 c.m c.s (k i)) / (N : ℚ)) ≤
      (c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ)) +
      (c.vf1 : ℚ) * (((cVal - 1) * (wY : ℚ) + 1) / (N : ℚ)) +
      (c.vlc1 : ℚ) * (((cVal - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1) / (N : ℚ)) +
      (if 2 ≤ c.d1 then
        (c.vres : ℚ) * ((((c.d1 : ℚ) * cVal + (dp : ℚ) * (cVal - 1 - (c.d1 : ℚ))) * (wY : ℚ) + (dp : ℚ)) / (N : ℚ))
       else 0) := by
    have hpt_i : ∀ i : Idx,
        (c.vx : ℚ) * rankDiffQ 1 c.m c.s (k i) + (c.ua : ℚ) * (if i ∈ Az then (1 : ℚ) else 0) ≤
        (c.unNum : ℚ) / (mDen : ℚ) +
        (c.vf1 : ℚ) * ((if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 1 : ℕ) : ℚ)) +
        (c.vlc1 : ℚ) * ((2 * k i - 1 - c.d1 : ℕ) : ℚ) +
        (if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff (k i) : ℚ) else 0) := fun i =>
      hpt_all (k i) (if i ∈ Az then 1 else 0) (by split_ifs <;> simp)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt_i i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcardIdx] at hsum
    have hAz_sum : (∑ i : Idx, if i ∈ Az then (1 : ℚ) else 0) = (Az.card : ℚ) := by
      simp [Finset.sum_ite_mem]
    have hf1_sum : (∑ i : Idx, (if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 1 : ℕ) : ℚ)) =
        ∑ i ∈ Az, ((2 * k i - 1 : ℕ) : ℚ) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hAz_sum, hf1_sum] at hsum
    have hAzQ : (B6407HybridP64.A : ℚ) ≤ (Az.card : ℚ) := by exact_mod_cast hAz
    have hres_sum : (∑ i : Idx, if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff (k i) : ℚ) else 0) ≤
        (if 2 ≤ c.d1 then (c.vres : ℚ) * (((c.d1 : ℚ) * cVal + (dp : ℚ) * (cVal - 1 - (c.d1 : ℚ))) * (wY : ℚ) + (dp : ℚ)) else 0) := by
      split_ifs with hd2
      · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hres hd2) (by positivity)
      · simp
    have hcomb : (c.vx : ℚ) * (∑ i : Idx, rankDiffQ 1 c.m c.s (k i)) ≤
        (N : ℚ) * ((c.unNum : ℚ) / (mDen : ℚ)) - (c.ua : ℚ) * (B6407HybridP64.A : ℚ) +
        (c.vf1 : ℚ) * ((cVal - 1) * (wY : ℚ) + 1) +
        (c.vlc1 : ℚ) * ((cVal - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1) +
        (if 2 ≤ c.d1 then (c.vres : ℚ) * (((c.d1 : ℚ) * cVal + (dp : ℚ) * (cVal - 1 - (c.d1 : ℚ))) * (wY : ℚ) + (dp : ℚ)) else 0) := by
      have ha := mul_le_mul_of_nonneg_left hAzQ (show (0 : ℚ) ≤ (c.ua : ℚ) by positivity)
      have hb := mul_le_mul_of_nonneg_left hf1 (show (0 : ℚ) ≤ (c.vf1 : ℚ) by positivity)
      have hc := mul_le_mul_of_nonneg_left hlc1 (show (0 : ℚ) ≤ (c.vlc1 : ℚ) by positivity)
      linarith only [hsum, hres_sum, ha, hb, hc]
    have hdiv := div_le_div_of_nonneg_right hcomb hNQ.le
    rw [mul_div_assoc] at hdiv
    refine hdiv.trans ?_
    split_ifs <;> (field_simp [hNQ.ne']; linarith)
  -- Step 3: Decode BOTH endpoint checks + affine/concave interpolation to cVal!
  let L (x : ℚ) : ℚ :=
    (c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ)) +
    (c.vf1 : ℚ) * (((x - 1) * (wY : ℚ) + 1) / (N : ℚ)) +
    (c.vlc1 : ℚ) * (((x - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1) / (N : ℚ)) +
    (if 2 ≤ c.d1 then
      (c.vres : ℚ) * ((((c.d1 : ℚ) * x + (dp : ℚ) * (x - 1 - (c.d1 : ℚ))) * (wY : ℚ) + (dp : ℚ)) / (N : ℚ))
     else 0)
  have hL_affine : ∀ (x y t : ℚ), L ((1 - t) * x + t * y) = (1 - t) * L x + t * L y := by
    intro x y t; dsimp only [L]; split_ifs <;> ring
  set t : ℚ := (cVal - (c.cLoNum : ℚ) / (c.cLoDen : ℚ)) /
      ((c.cHiNum : ℚ) / (c.cHiDen : ℚ) - (c.cLoNum : ℚ) / (c.cLoDen : ℚ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hcltQ).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hcltQ)).mpr (sub_le_sub_right hhi _)
  have hcVal_eq : cVal = (1 - t) * ((c.cLoNum : ℚ) / (c.cLoDen : ℚ)) + t * ((c.cHiNum : ℚ) / (c.cHiDen : ℚ)) :=
    linear_interp_eq hcltQ
  have hL_ep : ∀ (cNum cDen : ℕ) (hcD : 0 < cDen), checkT1Endpoint c cNum cDen = true →
      (c.m = 0 → L ((cNum : ℚ) / (cDen : ℚ)) < 0) ∧
      (0 < c.m → L ((cNum : ℚ) / (cDen : ℚ)) - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 1 c.m c.s ((cNum : ℚ) / (cDen : ℚ)) <
        -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ))) := by
    intro cNum cDen hcD hep
    have hcDQ : (0 : ℚ) < (cDen : ℚ) := by exact_mod_cast hcD
    have hwYQ : (0 : ℚ) < (wY : ℚ) := by norm_num [wY, D]
    unfold checkT1Endpoint at hep
    dsimp only at hep
    set linZ : ℤ :=
      -(c.ua : ℤ) * (B6407HybridP64.A : ℤ) * (cDen : ℤ) +
      (c.vf1 : ℤ) * (((cNum : ℤ) - (cDen : ℤ)) * (wY : ℤ) + (cDen : ℤ)) +
      (c.vlc1 : ℤ) * (((cNum : ℤ) - (1 + (c.d1 : ℤ)) * (cDen : ℤ)) * (wY : ℤ) + (cDen : ℤ)) +
      if 2 ≤ c.d1 then
        (c.vres : ℤ) * ((((c.d1 : ℤ) * (cNum : ℤ) + (dp : ℤ) * ((cNum : ℤ) - (1 + (c.d1 : ℤ)) * (cDen : ℤ))) * (wY : ℤ) + (dp : ℤ) * (cDen : ℤ)))
      else 0
    have hL_eq : L ((cNum : ℚ) / (cDen : ℚ)) =
        ((c.unNum : ℚ) * (N : ℚ) * (cDen : ℚ) + (linZ : ℚ) * (mDen : ℚ)) / ((N : ℚ) * (mDen : ℚ) * (cDen : ℚ)) := by
      dsimp only [L, linZ]
      split_ifs <;> (push_cast; field_simp [hNQ.ne', hmDenQ.ne', hcDQ.ne']; ring)
    constructor
    · intro hm0
      have hm0b : (c.m == 0) = true := beq_iff_eq.mpr hm0
      rw [if_pos hm0b] at hep
      have hZ : c.unNum * (N : ℤ) * (cDen : ℤ) + linZ < 0 := by
        simpa [linZ, dp, decide_eq_true_eq] using decide_eq_true_eq.mp hep
      have hm1 : (mDen : ℚ) = 1 := by dsimp [mDen]; simp [hm0b]
      rw [hL_eq, hm1, mul_one, mul_one]
      exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
    · intro hmpos
      have hm0b : (c.m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmpos)
      rw [if_neg (by simp [hm0b])] at hep
      have hδD : 0 < c.δDen := by by_contra h; simp [Nat.ne_of_gt hmpos, show c.δDen = 0 by omega] at h4
      have hδDQ : (0 : ℚ) < (c.δDen : ℚ) := by exact_mod_cast hδD
      have hZ := decide_eq_true_eq.mp hep
      have hv := B6407SharpQuotient.vquotNum_div_eq 1 c.m c.s hmpos cNum cDen (by exact_mod_cast hcD)
      simp only [Int.cast_natCast] at hv
      have hmDen_eq : (mDen : ℚ) = (c.m : ℚ) * (c.m : ℚ) := by dsimp [mDen]; simp [hm0b]
      have hvD_eq : (vquotDen c.m cDen : ℚ) = (N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ) := by
        unfold vquotDen; rw [hmDen_eq]; push_cast; ring
      have hsub_eq : L ((cNum : ℚ) / (cDen : ℚ)) - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 1 c.m c.s ((cNum : ℚ) / (cDen : ℚ)) =
          (((c.unNum : ℚ) * (N : ℚ) * (cDen : ℚ) + (linZ : ℚ) * (mDen : ℚ)) * (8 * (wY : ℚ) * (cDen : ℚ)) -
            (c.vx : ℚ) * (B6407SharpQuotient.vquotNum 1 c.m c.s cNum cDen : ℚ)) /
          ((N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ)) := by
        rw [hL_eq, ← hv, hvD_eq]
        field_simp [hNQ.ne', hmDenQ.ne', hcDQ.ne', hwYQ.ne']
      rw [hsub_eq]
      have hDpos : (0 : ℚ) < (N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ) := by positivity
      rw [show -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) = -((c.vx : ℚ) * (c.δNum : ℚ)) / (c.δDen : ℚ) by ring]
      rw [div_lt_div_iff₀ hDpos hδDQ]
      have hQ : (((c.unNum : ℤ) * (N : ℤ) * (cDen : ℤ) + linZ * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
          (c.vx : ℤ) * B6407SharpQuotient.vquotNum 1 c.m c.s cNum cDen : ℚ) * (c.δDen : ℚ) <
          -((c.vx : ℚ) * (c.δNum : ℚ) * ((N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ))) := by
        have hZ' : ((c.unNum * (N : ℤ) * (cDen : ℤ) + linZ * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
            (c.vx : ℤ) * B6407SharpQuotient.vquotNum 1 c.m c.s cNum cDen) * (c.δDen : ℤ) <
            -((c.vx : ℤ) * (c.δNum : ℤ) * ((N : ℤ) * mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * (cDen : ℤ))) := by
          simpa [linZ, dp, mDen, hm0b, decide_eq_true_eq] using hZ
        exact_mod_cast hZ'
      push_cast at hQ; linarith
  have hLo := hL_ep c.cLoNum c.cLoDen hcLoD hepLo
  have hHi := hL_ep c.cHiNum c.cHiDen hcHiD hepHi
  constructor
  · intro hm0
    have hvx0 : c.vx = 0 := by by_contra hne; simp [hm0, hne] at h3
    have hL_lt : L cVal < 0 := by
      rw [hcVal_eq, hL_affine]; exact convex_comb_lt ht0 ht1 (hLo.1 hm0) (hHi.1 hm0)
    have h0le : (0 : ℚ) ≤ L cVal := by simpa [hvx0, L] using hsum_all
    linarith
  · intro hmpos
    have hm0b : (c.m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmpos)
    have hvxpos : 0 < c.vx := by by_contra h; simp [Nat.ne_of_gt hmpos, show c.vx = 0 by omega] at h4
    have hvxQ : (0 : ℚ) < (c.vx : ℚ) := by exact_mod_cast hvxpos
    have hsec := B6407SharpQuotient.vquotLbQ_ge_secant 1 c.m c.s hmpos hlo hhi hcltQ
    have hL_lt : L cVal - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 1 c.m c.s cVal < -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) := by
      have hlin : (1 - t) * (L ((c.cLoNum : ℚ) / (c.cLoDen : ℚ)) - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 1 c.m c.s ((c.cLoNum : ℚ) / (c.cLoDen : ℚ))) +
          t * (L ((c.cHiNum : ℚ) / (c.cHiDen : ℚ)) - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 1 c.m c.s ((c.cHiNum : ℚ) / (c.cHiDen : ℚ))) <
          -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) :=
        convex_comb_lt ht0 ht1 (hLo.2 hmpos) (hHi.2 hmpos)
      have hL_c : L cVal = (1 - t) * L ((c.cLoNum : ℚ) / (c.cLoDen : ℚ)) + t * L ((c.cHiNum : ℚ) / (c.cHiDen : ℚ)) := by
        rw [← hL_affine, ← hcVal_eq]
      have hsec_m := mul_le_mul_of_nonneg_left hsec hvxQ.le
      linarith only [hlin, hL_c, hsec_m]
    have hsurp : (c.δNum : ℚ) / (c.δDen : ℚ) <
        B6407SharpQuotient.vquotLbQ 1 c.m c.s cVal - (∑ i : Idx, rankDiffQ 1 c.m c.s (k i)) / (N : ℚ) := by
      have h1 : (c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) <
          (c.vx : ℚ) * (B6407SharpQuotient.vquotLbQ 1 c.m c.s cVal - (∑ i : Idx, rankDiffQ 1 c.m c.s (k i)) / (N : ℚ)) := by
        dsimp only [L] at hL_lt; linarith only [hL_lt, hsum_all]
      exact lt_of_mul_lt_mul_left h1 hvxQ.le
    rw [if_neg (by simp [hm0b])] at hcap
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcap
    refine ⟨hsurp, hcap.1, fun h2 => ?_⟩
    rcases hcap.2 with hno | hok
    · rw [h2] at hno; cases hno
    · exact hok

end B6407IntSmallCerts
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407IntSmallCertsPart1

-- merged module Binary6407IntSmallCertsPart2
section Merged_Binary6407IntSmallCertsPart2

set_option Elab.async false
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
  d1 : ℕ
  d2 : ℕ
  cLoNum : ℕ
  cLoDen : ℕ
  cHiNum : ℕ
  cHiDen : ℕ
  m : ℕ
  s : ℕ
  ua : ℕ
  vf1 : ℕ
  vf2 : ℕ
  vlc1 : ℕ
  vlc2 : ℕ
  vres : ℕ
  vx : ℕ
  unNum : ℤ
  δNum : ℕ
  δDen : ℕ
  cap : CapWitness
  deriving Repr

def checkT2Endpoint (c : T2Cert) (cNum cDen : ℕ) : Bool :=
  let hasRes : Bool := decide (1 ≤ c.d1 ∧ 2 ≤ c.d2)
  let mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
  let cZ : ℤ := (cNum : ℤ)
  let dZ : ℤ := (cDen : ℤ)
  let d1Z : ℤ := (c.d1 : ℤ)
  let d2Z : ℤ := (c.d2 : ℤ)
  let linNum : ℤ :=
    -(c.ua : ℤ) * (B6407HybridP64.A : ℤ) * dZ +
    (c.vf1 : ℤ) * ((cZ - dZ) * (wY : ℤ) + dZ) +
    (c.vf2 : ℤ) * ((cZ - 2 * dZ) * (wY : ℤ) + 2 * dZ) +
    (c.vlc1 : ℤ) * ((cZ - (1 + d1Z) * dZ) * (wY : ℤ) + dZ) +
    (c.vlc2 : ℤ) * ((cZ - (2 + d2Z) * dZ) * (wY : ℤ) + 2 * dZ) +
    if hasRes then
      (c.vres : ℤ) * ((d2Z * (cZ - dZ) + d1Z * (cZ - 2 * dZ) - d1Z * d2Z * dZ) * (wY : ℤ) + (d2Z + 2 * d1Z) * dZ)
    else 0
  if c.m == 0 then
    c.unNum * (N : ℤ) * dZ + linNum < 0
  else
    let vN : ℤ := B6407SharpQuotient.vquotNum 2 c.m c.s cZ dZ
    let scale : ℤ := 8 * (wY : ℤ) * dZ
    let objNum : ℤ := (c.unNum * (N : ℤ) * dZ + linNum * mDen) * scale - (c.vx : ℤ) * vN
    let D : ℤ := (N : ℤ) * mDen * scale * dZ
    objNum * (c.δDen : ℤ) < -((c.vx : ℤ) * (c.δNum : ℤ) * D)

def checkT2Cert (c : T2Cert) : Bool :=
  if c.cLoDen == 0 || c.cHiDen == 0 then false
  else if !decide ((c.cLoNum : ℤ) * (c.cHiDen : ℤ) < (c.cHiNum : ℤ) * (c.cLoDen : ℤ)) then false
  else if c.m == 0 && c.vx != 0 then false
  else if c.m != 0 && (c.s < 2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
  else
    let K0 : ℕ := max c.d1 c.d2 + 3
    let hasRes : Bool := decide (1 ≤ c.d1 ∧ 2 ≤ c.d2)
    let mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
    let slopeNum : ℤ := rankDiffNum 2 c.m c.s K0 - rankDiffNum 2 c.m c.s (K0 - 1)
    let slopeOk : Bool :=
      (c.vx : ℤ) * slopeNum ≤
        (2 * (c.vlc1 : ℤ) + 2 * (c.vlc2 : ℤ) +
          if hasRes then 2 * ((c.d1 : ℤ) + (c.d2 : ℤ)) * (c.vres : ℤ) else 0) * mDen
    let ptOk : Bool :=
      (List.range (K0 + 1)).all fun k =>
        let rkN : ℤ := rankDiffNum 2 c.m c.s k
        let h1 : ℤ := max 0 ((c.ua : ℤ) - (c.vf1 : ℤ) * ((2 * k - 1 : ℕ) : ℤ) - (c.vf2 : ℤ) * ((2 * k - 2 : ℕ) : ℤ))
        let resTerm : ℤ := if hasRes then (c.vres : ℤ) * (resOrdExact c.d1 (2 * k - 1) c.d2 (2 * k - 2) : ℤ) else 0
        let lhs : ℤ :=
          (c.vx : ℤ) * rkN +
            (h1 - (c.vlc1 : ℤ) * ((2 * k - 1 - c.d1 : ℕ) : ℤ) -
              (c.vlc2 : ℤ) * ((2 * k - 2 - c.d2 : ℕ) : ℤ) - resTerm) * mDen
        lhs ≤ c.unNum
    let epOk : Bool :=
      checkT2Endpoint c c.cLoNum c.cLoDen && checkT2Endpoint c c.cHiNum c.cHiDen
    let capOk : Bool :=
      if c.m == 0 then true
      else checkCapWitness 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 1 1 c.cap
    slopeOk && ptOk && epOk && capOk

theorem checkT2Cert_sound (c : T2Cert) (hchk : checkT2Cert c = true)
    (cVal : ℚ) (hlo : (c.cLoNum : ℚ) / (c.cLoDen : ℚ) ≤ cVal)
    (hhi : cVal ≤ (c.cHiNum : ℚ) / (c.cHiDen : ℚ))
    (Az : Finset Idx) (hAz : B6407HybridP64.A ≤ Az.card)
    (k : Idx → ℕ)
    (hf1 : (∑ i ∈ Az, ((2 * k i - 1 : ℕ) : ℚ)) ≤ (cVal - 1) * (wY : ℚ) + 1)
    (hf2 : (∑ i ∈ Az, ((2 * k i - 2 : ℕ) : ℚ)) ≤ (cVal - 2) * (wY : ℚ) + 2)
    (hlc1 : (∑ i : Idx, ((2 * k i - 1 - c.d1 : ℕ) : ℚ)) ≤ (cVal - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1)
    (hlc2 : (∑ i : Idx, ((2 * k i - 2 - c.d2 : ℕ) : ℚ)) ≤ (cVal - 2 - (c.d2 : ℚ)) * (wY : ℚ) + 2)
    (hres : 1 ≤ c.d1 ∧ 2 ≤ c.d2 →
      (∑ i : Idx, (resOrdExact c.d1 (2 * k i - 1) c.d2 (2 * k i - 2) : ℚ)) ≤
        ((c.d2 : ℚ) * (cVal - 1) + (c.d1 : ℚ) * (cVal - 2) - (c.d1 : ℚ) * (c.d2 : ℚ)) * (wY : ℚ) +
          ((c.d2 : ℚ) + 2 * (c.d1 : ℚ))) :
    (c.m = 0 → False) ∧
    (0 < c.m →
      (c.δNum : ℚ) / (c.δDen : ℚ) <
        B6407SharpQuotient.vquotLbQ 2 c.m c.s cVal - (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ) ∧
      checkCapWitness 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 1 1 c.cap = true) := by
  unfold checkT2Cert at hchk
  dsimp only at hchk
  by_cases h1 : (c.cLoDen == 0 || c.cHiDen == 0) = true
  · rw [if_pos h1] at hchk; cases hchk
  rw [if_neg h1] at hchk
  by_cases h2 : (!decide ((c.cLoNum : ℤ) * (c.cHiDen : ℤ) < (c.cHiNum : ℤ) * (c.cLoDen : ℤ))) = true
  · rw [if_pos h2] at hchk; cases hchk
  rw [if_neg h2] at hchk
  by_cases h3 : (c.m == 0 && c.vx != 0) = true
  · rw [if_pos h3] at hchk; cases hchk
  rw [if_neg h3] at hchk
  by_cases h4 : (c.m != 0 && (c.s < 2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0)) = true
  · rw [if_pos h4] at hchk; cases hchk
  rw [if_neg h4] at hchk
  have hcLoD : 0 < c.cLoDen := by by_contra h; simp [show c.cLoDen = 0 by omega] at h1
  have hcHiD : 0 < c.cHiDen := by by_contra h; simp [show c.cHiDen = 0 by omega] at h1
  have hcltZ : (c.cLoNum : ℤ) * c.cHiDen < (c.cHiNum : ℤ) * c.cLoDen := by
    have h' : decide ((c.cLoNum : ℤ) * c.cHiDen < (c.cHiNum : ℤ) * c.cLoDen) = true := by
      cases hb : decide ((c.cLoNum : ℤ) * c.cHiDen < (c.cHiNum : ℤ) * c.cLoDen)
      · simp [hb] at h2
      · rfl
    exact decide_eq_true_eq.mp h'
  have hcLoDQ : (0 : ℚ) < (c.cLoDen : ℚ) := by exact_mod_cast hcLoD
  have hcHiDQ : (0 : ℚ) < (c.cHiDen : ℚ) := by exact_mod_cast hcHiD
  have hcltQ : (c.cLoNum : ℚ) / (c.cLoDen : ℚ) < (c.cHiNum : ℚ) / (c.cHiDen : ℚ) := by
    rw [div_lt_div_iff₀ hcLoDQ hcHiDQ]; exact_mod_cast hcltZ
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hslope, hpt⟩, ⟨hepLo, hepHi⟩⟩, hcap⟩
  set K0 : ℕ := max c.d1 c.d2 + 3
  set mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
  have hmDen_pos : 0 < mDen := by
    dsimp [mDen]; split_ifs with hm0
    · norm_num
    · have : 0 < c.m := Nat.pos_of_ne_zero (fun h => by simp [h] at hm0); positivity
  have hmDenQ : (0 : ℚ) < (mDen : ℚ) := by exact_mod_cast hmDen_pos
  have hNQ : (0 : ℚ) < (N : ℚ) := by norm_num [N]
  have hcardIdx : (Fintype.card Idx : ℚ) = (N : ℚ) := by
    have : Fintype.card Idx = N := by simp [Idx, N]
    exact_mod_cast this
  have hrk_eq : ∀ k0 : ℕ, (c.vx : ℚ) * ((rankDiffNum 2 c.m c.s k0 : ℚ) / (mDen : ℚ)) =
      (c.vx : ℚ) * rankDiffQ 2 c.m c.s k0 := by
    intro k0
    by_cases hm0 : c.m = 0
    · have hvx0 : c.vx = 0 := by by_contra hne; simp [hm0, hne] at h3
      simp [hvx0]
    · have hmpos : 0 < c.m := Nat.pos_of_ne_zero hm0
      have hmne : (c.m == 0) = false := beq_false_of_ne hm0
      have hmDen_eq : (mDen : ℚ) = (c.m : ℚ) * (c.m : ℚ) := by dsimp [mDen]; simp [hmne]
      rw [hmDen_eq, rankDiffNum_div_eq 2 c.m c.s k0 hmpos]
  have hpt_all : ∀ (k0 : ℕ) (α : ℚ), (α = 0 ∨ α = 1) →
      (c.vx : ℚ) * rankDiffQ 2 c.m c.s k0 + (c.ua : ℚ) * α ≤
      (c.unNum : ℚ) / (mDen : ℚ) +
      (c.vf1 : ℚ) * (α * ((2 * k0 - 1 : ℕ) : ℚ)) +
      (c.vf2 : ℚ) * (α * ((2 * k0 - 2 : ℕ) : ℚ)) +
      (c.vlc1 : ℚ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) +
      (c.vlc2 : ℚ) * ((2 * k0 - 2 - c.d2 : ℕ) : ℚ) +
      (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℚ) * (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℚ) else 0) := by
    have hpt_le : ∀ k0 ≤ K0,
        (c.vx : ℚ) * rankDiffQ 2 c.m c.s k0 +
        max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ) - (c.vf2 : ℚ) * ((2 * k0 - 2 : ℕ) : ℚ)) ≤
        (c.unNum : ℚ) / (mDen : ℚ) +
        (c.vlc1 : ℚ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) +
        (c.vlc2 : ℚ) * ((2 * k0 - 2 - c.d2 : ℕ) : ℚ) +
        (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℚ) * (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℚ) else 0) := by
      intro k0 hk0
      have hmem : k0 ∈ List.range (K0 + 1) := List.mem_range.mpr (by omega)
      have hb := decide_eq_true_eq.mp (List.all_eq_true.mp hpt k0 hmem)
      have hQ : ((c.vx : ℚ) * (rankDiffNum 2 c.m c.s k0 : ℚ) +
          (max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ) - (c.vf2 : ℚ) * ((2 * k0 - 2 : ℕ) : ℚ)) -
            (c.vlc1 : ℚ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) -
            (c.vlc2 : ℚ) * ((2 * k0 - 2 - c.d2 : ℕ) : ℚ) -
            (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℚ) * (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℚ) else 0)) * (mDen : ℚ)) ≤
          (c.unNum : ℚ) := by
        have hZ : ((c.vx : ℤ) * rankDiffNum 2 c.m c.s k0 +
            (max (0 : ℤ) ((c.ua : ℤ) - (c.vf1 : ℤ) * ((2 * k0 - 1 : ℕ) : ℤ) - (c.vf2 : ℤ) * ((2 * k0 - 2 : ℕ) : ℤ)) -
              (c.vlc1 : ℤ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℤ) -
              (c.vlc2 : ℤ) * ((2 * k0 - 2 - c.d2 : ℕ) : ℤ) -
              (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℤ) * (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℤ) else 0)) * mDen : ℚ) ≤
            (c.unNum : ℚ) := by
          exact_mod_cast (by simpa [decide_eq_true_eq] using hb :
            (c.vx : ℤ) * rankDiffNum 2 c.m c.s k0 +
            (max (0 : ℤ) ((c.ua : ℤ) - (c.vf1 : ℤ) * ((2 * k0 - 1 : ℕ) : ℤ) - (c.vf2 : ℤ) * ((2 * k0 - 2 : ℕ) : ℤ)) -
              (c.vlc1 : ℤ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℤ) -
              (c.vlc2 : ℤ) * ((2 * k0 - 2 - c.d2 : ℕ) : ℤ) -
              (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℤ) * (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℤ) else 0)) * mDen ≤ c.unNum)
        push_cast [Int.cast_max] at hZ
        split_ifs at hZ ⊢ <;> linarith
      rw [← hrk_eq k0]
      have hdiv := div_le_div_of_nonneg_right hQ hmDenQ.le
      rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
      linarith
    intro k0 α hα
    have hα_max : (c.ua : ℚ) * α - (c.vf1 : ℚ) * (α * ((2 * k0 - 1 : ℕ) : ℚ)) - (c.vf2 : ℚ) * (α * ((2 * k0 - 2 : ℕ) : ℚ)) ≤
        max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ) - (c.vf2 : ℚ) * ((2 * k0 - 2 : ℕ) : ℚ)) := by
      rcases hα with rfl | rfl
      · simp only [mul_zero, zero_mul, sub_zero, le_max_left]
      · simp only [mul_one, one_mul, le_max_right]
    by_cases hk0 : k0 ≤ K0
    · linarith [hpt_le k0 hk0]
    · have hgt : K0 ≤ k0 := by omega
      have hbase := hpt_le K0 le_rfl
      have hmax_mono : max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ) - (c.vf2 : ℚ) * ((2 * k0 - 2 : ℕ) : ℚ)) ≤
          max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * K0 - 1 : ℕ) : ℚ) - (c.vf2 : ℚ) * ((2 * K0 - 2 : ℕ) : ℚ)) := by
        apply max_le (le_max_left _ _)
        refine le_trans ?_ (le_max_right _ _)
        have h1 : ((2 * K0 - 1 : ℕ) : ℚ) ≤ ((2 * k0 - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * K0 - 1 ≤ 2 * k0 - 1)
        have h2 : ((2 * K0 - 2 : ℕ) : ℚ) ≤ ((2 * k0 - 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * K0 - 2 ≤ 2 * k0 - 2)
        have hm1 := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ (c.vf1 : ℚ) by positivity)
        have hm2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ (c.vf2 : ℚ) by positivity)
        linarith only [hm1, hm2]
      have htail_rk := rankDiffQ_le_linear_tail 2 c.m c.s K0 k0 (by dsimp [K0]; omega) hgt
      have hslZ := decide_eq_true_eq.mp hslope
      have hslQ : (c.vx : ℚ) * (rankDiffQ 2 c.m c.s K0 - rankDiffQ 2 c.m c.s (K0 - 1)) ≤
          2 * (c.vlc1 : ℚ) + 2 * (c.vlc2 : ℚ) +
          (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then 2 * ((c.d1 : ℚ) + (c.d2 : ℚ)) * (c.vres : ℚ) else 0) := by
        have h1 : ((c.vx : ℚ) * ((rankDiffNum 2 c.m c.s K0 : ℚ) - (rankDiffNum 2 c.m c.s (K0 - 1) : ℚ))) ≤
            (2 * (c.vlc1 : ℚ) + 2 * (c.vlc2 : ℚ) +
              (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then 2 * ((c.d1 : ℚ) + (c.d2 : ℚ)) * (c.vres : ℚ) else 0)) * (mDen : ℚ) := by
          have hZ : ((c.vx : ℤ) * (rankDiffNum 2 c.m c.s K0 - rankDiffNum 2 c.m c.s (K0 - 1)) : ℚ) ≤
              ((2 * (c.vlc1 : ℤ) + 2 * (c.vlc2 : ℤ) +
                if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then 2 * ((c.d1 : ℤ) + (c.d2 : ℤ)) * (c.vres : ℤ) else 0) * mDen : ℚ) := by
            exact_mod_cast (by simpa [decide_eq_true_eq] using hslZ)
          push_cast at hZ
          split_ifs at hZ ⊢ <;> linarith
        have h2 := div_le_div_of_nonneg_right h1 hmDenQ.le
        rw [mul_div_cancel_right₀ _ hmDenQ.ne'] at h2
        have h3 : (c.vx : ℚ) * ((rankDiffNum 2 c.m c.s K0 : ℚ) - (rankDiffNum 2 c.m c.s (K0 - 1) : ℚ)) / (mDen : ℚ) =
            (c.vx : ℚ) * (rankDiffQ 2 c.m c.s K0 - rankDiffQ 2 c.m c.s (K0 - 1)) := by
          rw [mul_sub, sub_div, mul_div_assoc, mul_div_assoc, hrk_eq K0, hrk_eq (K0 - 1), ← mul_sub]
        linarith
      have hlc1_t : ((2 * K0 - 1 - c.d1 : ℕ) : ℚ) + 2 * ((k0 - K0 : ℕ) : ℚ) ≤ ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) := by
        exact_mod_cast (by dsimp [K0] at *; omega : (2 * K0 - 1 - c.d1) + 2 * (k0 - K0) ≤ 2 * k0 - 1 - c.d1)
      have hlc2_t : ((2 * K0 - 2 - c.d2 : ℕ) : ℚ) + 2 * ((k0 - K0 : ℕ) : ℚ) ≤ ((2 * k0 - 2 - c.d2 : ℕ) : ℚ) := by
        exact_mod_cast (by dsimp [K0] at *; omega : (2 * K0 - 2 - c.d2) + 2 * (k0 - K0) ≤ 2 * k0 - 2 - c.d2)
      have hres_t : (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then
          (c.vres : ℚ) * (resOrdExact c.d1 (2 * K0 - 1) c.d2 (2 * K0 - 2) : ℚ) +
          2 * ((c.d1 : ℚ) + (c.d2 : ℚ)) * (c.vres : ℚ) * ((k0 - K0 : ℕ) : ℚ) else 0) ≤
          (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℚ) * (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℚ) else 0) := by
        split_ifs with hr
        · have hre : resOrdExact c.d1 (2 * K0 - 1) c.d2 (2 * K0 - 2) + 2 * (c.d1 + c.d2) * (k0 - K0) ≤
              resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) := by
            unfold resOrdExact
            have hd1ne : c.d1 ≠ 0 := by omega
            have hd2ne : c.d2 ≠ 0 := by omega
            simp only [hd1ne, hd2ne, ↓reduceIte]
            have hza : c.d1 - (2 * K0 - 1) = 0 := by dsimp [K0]; omega
            have hzb : c.d2 - (2 * K0 - 2) = 0 := by dsimp [K0]; omega
            have hzc : c.d1 - (2 * k0 - 1) = 0 := by dsimp [K0] at hgt; omega
            have hzd : c.d2 - (2 * k0 - 2) = 0 := by dsimp [K0] at hgt; omega
            rw [hza, hzb, hzc, hzd, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
            have hK1 : c.d1 ≤ 2 * K0 - 2 := by dsimp [K0]; omega
            have hK2 : c.d2 ≤ 2 * K0 - 2 := by dsimp [K0]; omega
            have hk1 : c.d1 ≤ 2 * k0 - 2 := by omega
            have hk2 : c.d2 ≤ 2 * k0 - 2 := by omega
            have hle1 : c.d1 * c.d2 ≤ c.d2 * (2 * K0 - 1) + c.d1 * (2 * K0 - 2) := by nlinarith only [hK1, hK2]
            have hle2 : c.d1 * c.d2 ≤ c.d2 * (2 * k0 - 1) + c.d1 * (2 * k0 - 2) := by nlinarith only [hk1, hk2]
            have hK0_le : K0 ≤ k0 := hgt
            zify [hle1, hle2, hK0_le, show 1 ≤ 2 * K0 by dsimp [K0]; omega,
              show 1 ≤ 2 * k0 by dsimp [K0] at hgt; omega,
              show 2 ≤ 2 * K0 by dsimp [K0]; omega, show 2 ≤ 2 * k0 by dsimp [K0] at hgt; omega]
            ring_nf; linarith
          have hreQ : (resOrdExact c.d1 (2 * K0 - 1) c.d2 (2 * K0 - 2) : ℚ) +
              2 * ((c.d1 : ℚ) + (c.d2 : ℚ)) * ((k0 - K0 : ℕ) : ℚ) ≤
              (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℚ) := by exact_mod_cast hre
          have hm := mul_le_mul_of_nonneg_left hreQ (show (0 : ℚ) ≤ (c.vres : ℚ) by positivity)
          linarith only [hm]
        · exact le_rfl
      have hstep_nn : (0 : ℚ) ≤ ((k0 - K0 : ℕ) : ℚ) := by positivity
      have hvx_nn : (0 : ℚ) ≤ (c.vx : ℚ) := by positivity
      have hvlc1_nn : (0 : ℚ) ≤ (c.vlc1 : ℚ) := by positivity
      have hvlc2_nn : (0 : ℚ) ≤ (c.vlc2 : ℚ) := by positivity
      have hrk_mul := mul_le_mul_of_nonneg_left htail_rk hvx_nn
      have hsl_mul := mul_le_mul_of_nonneg_right hslQ hstep_nn
      have hlc1_mul := mul_le_mul_of_nonneg_left hlc1_t hvlc1_nn
      have hlc2_mul := mul_le_mul_of_nonneg_left hlc2_t hvlc2_nn
      split_ifs at hbase hres_t hsl_mul ⊢ <;>
        linarith only [hα_max, hbase, hmax_mono, hrk_mul, hsl_mul, hlc1_mul, hlc2_mul, hres_t]
  -- Sum over i : Idx and divide by N!
  let L (x : ℚ) : ℚ :=
    (c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ)) +
    (c.vf1 : ℚ) * (((x - 1) * (wY : ℚ) + 1) / (N : ℚ)) +
    (c.vf2 : ℚ) * (((x - 2) * (wY : ℚ) + 2) / (N : ℚ)) +
    (c.vlc1 : ℚ) * (((x - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1) / (N : ℚ)) +
    (c.vlc2 : ℚ) * (((x - 2 - (c.d2 : ℚ)) * (wY : ℚ) + 2) / (N : ℚ)) +
    (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then
      (c.vres : ℚ) * ((((c.d2 : ℚ) * (x - 1) + (c.d1 : ℚ) * (x - 2) - (c.d1 : ℚ) * (c.d2 : ℚ)) * (wY : ℚ) +
        ((c.d2 : ℚ) + 2 * (c.d1 : ℚ))) / (N : ℚ))
     else 0)
  have hsum_all : (c.vx : ℚ) * ((∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ)) ≤ L cVal := by
    have hpt_i : ∀ i : Idx,
        (c.vx : ℚ) * rankDiffQ 2 c.m c.s (k i) + (c.ua : ℚ) * (if i ∈ Az then (1 : ℚ) else 0) ≤
        (c.unNum : ℚ) / (mDen : ℚ) +
        (c.vf1 : ℚ) * ((if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 1 : ℕ) : ℚ)) +
        (c.vf2 : ℚ) * ((if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 2 : ℕ) : ℚ)) +
        (c.vlc1 : ℚ) * ((2 * k i - 1 - c.d1 : ℕ) : ℚ) + (c.vlc2 : ℚ) * ((2 * k i - 2 - c.d2 : ℕ) : ℚ) +
        (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℚ) * (resOrdExact c.d1 (2 * k i - 1) c.d2 (2 * k i - 2) : ℚ) else 0) :=
      fun i => hpt_all (k i) (if i ∈ Az then 1 else 0) (by split_ifs <;> simp)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt_i i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcardIdx] at hsum
    have hAz_sum : (∑ i : Idx, if i ∈ Az then (1 : ℚ) else 0) = (Az.card : ℚ) := by simp [Finset.sum_ite_mem]
    have hf1_sum : (∑ i : Idx, (if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 1 : ℕ) : ℚ)) =
        ∑ i ∈ Az, ((2 * k i - 1 : ℕ) : ℚ) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    have hf2_sum : (∑ i : Idx, (if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 2 : ℕ) : ℚ)) =
        ∑ i ∈ Az, ((2 * k i - 2 : ℕ) : ℚ) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hAz_sum, hf1_sum, hf2_sum] at hsum
    have hAzQ : (B6407HybridP64.A : ℚ) ≤ (Az.card : ℚ) := by exact_mod_cast hAz
    have hres_sum : (∑ i : Idx, if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then
          (c.vres : ℚ) * (resOrdExact c.d1 (2 * k i - 1) c.d2 (2 * k i - 2) : ℚ) else 0) ≤
        (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then
          (c.vres : ℚ) * (((c.d2 : ℚ) * (cVal - 1) + (c.d1 : ℚ) * (cVal - 2) - (c.d1 : ℚ) * (c.d2 : ℚ)) * (wY : ℚ) +
            ((c.d2 : ℚ) + 2 * (c.d1 : ℚ))) else 0) := by
      split_ifs with hr
      · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hres hr) (by positivity)
      · simp
    have hcomb : (c.vx : ℚ) * (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) ≤ (N : ℚ) * L cVal := by
      have hNL : (N : ℚ) * L cVal =
          (N : ℚ) * ((c.unNum : ℚ) / (mDen : ℚ)) - (c.ua : ℚ) * (B6407HybridP64.A : ℚ) +
          (c.vf1 : ℚ) * ((cVal - 1) * (wY : ℚ) + 1) +
          (c.vf2 : ℚ) * ((cVal - 2) * (wY : ℚ) + 2) +
          (c.vlc1 : ℚ) * ((cVal - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1) +
          (c.vlc2 : ℚ) * ((cVal - 2 - (c.d2 : ℚ)) * (wY : ℚ) + 2) +
          (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then
            (c.vres : ℚ) * (((c.d2 : ℚ) * (cVal - 1) + (c.d1 : ℚ) * (cVal - 2) - (c.d1 : ℚ) * (c.d2 : ℚ)) * (wY : ℚ) +
              ((c.d2 : ℚ) + 2 * (c.d1 : ℚ))) else 0) := by
        dsimp only [L]; split_ifs <;> (field_simp [hNQ.ne']; try ring)
      rw [hNL]
      have h1 := mul_le_mul_of_nonneg_left hAzQ (show (0 : ℚ) ≤ (c.ua : ℚ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hf1 (show (0 : ℚ) ≤ (c.vf1 : ℚ) by positivity)
      have h3 := mul_le_mul_of_nonneg_left hf2 (show (0 : ℚ) ≤ (c.vf2 : ℚ) by positivity)
      have h4 := mul_le_mul_of_nonneg_left hlc1 (show (0 : ℚ) ≤ (c.vlc1 : ℚ) by positivity)
      have h5 := mul_le_mul_of_nonneg_left hlc2 (show (0 : ℚ) ≤ (c.vlc2 : ℚ) by positivity)
      linarith
    rw [← mul_div_assoc, div_le_iff₀' hNQ]
    exact hcomb
  have hL_affine : ∀ (x y t : ℚ), L ((1 - t) * x + t * y) = (1 - t) * L x + t * L y := by
    intro x y t; dsimp only [L]; split_ifs <;> ring
  set t : ℚ := (cVal - (c.cLoNum : ℚ) / (c.cLoDen : ℚ)) /
      ((c.cHiNum : ℚ) / (c.cHiDen : ℚ) - (c.cLoNum : ℚ) / (c.cLoDen : ℚ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hcltQ).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hcltQ)).mpr (sub_le_sub_right hhi _)
  have hcVal_eq : cVal = (1 - t) * ((c.cLoNum : ℚ) / (c.cLoDen : ℚ)) + t * ((c.cHiNum : ℚ) / (c.cHiDen : ℚ)) :=
    linear_interp_eq hcltQ
  have hL_ep : ∀ (cNum cDen : ℕ) (hcD : 0 < cDen), checkT2Endpoint c cNum cDen = true →
      (c.m = 0 → L ((cNum : ℚ) / (cDen : ℚ)) < 0) ∧
      (0 < c.m → L ((cNum : ℚ) / (cDen : ℚ)) - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s ((cNum : ℚ) / (cDen : ℚ)) <
        -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ))) := by
    intro cNum cDen hcD hep
    have hcDQ : (0 : ℚ) < (cDen : ℚ) := by exact_mod_cast hcD
    have hwYQ : (0 : ℚ) < (wY : ℚ) := by norm_num [wY, D]
    unfold checkT2Endpoint at hep; dsimp only at hep
    set linZ : ℤ :=
      -(c.ua : ℤ) * (B6407HybridP64.A : ℤ) * (cDen : ℤ) +
      (c.vf1 : ℤ) * (((cNum : ℤ) - (cDen : ℤ)) * (wY : ℤ) + (cDen : ℤ)) +
      (c.vf2 : ℤ) * (((cNum : ℤ) - 2 * (cDen : ℤ)) * (wY : ℤ) + 2 * (cDen : ℤ)) +
      (c.vlc1 : ℤ) * (((cNum : ℤ) - (1 + (c.d1 : ℤ)) * (cDen : ℤ)) * (wY : ℤ) + (cDen : ℤ)) +
      (c.vlc2 : ℤ) * (((cNum : ℤ) - (2 + (c.d2 : ℤ)) * (cDen : ℤ)) * (wY : ℤ) + 2 * (cDen : ℤ)) +
      if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then
        (c.vres : ℤ) * (((c.d2 : ℤ) * ((cNum : ℤ) - (cDen : ℤ)) + (c.d1 : ℤ) * ((cNum : ℤ) - 2 * (cDen : ℤ)) -
          (c.d1 : ℤ) * (c.d2 : ℤ) * (cDen : ℤ)) * (wY : ℤ) + ((c.d2 : ℤ) + 2 * (c.d1 : ℤ)) * (cDen : ℤ))
      else 0
    have hL_eq : L ((cNum : ℚ) / (cDen : ℚ)) =
        ((c.unNum : ℚ) * (N : ℚ) * (cDen : ℚ) + (linZ : ℚ) * (mDen : ℚ)) / ((N : ℚ) * (mDen : ℚ) * (cDen : ℚ)) := by
      dsimp only [L, linZ]
      split_ifs <;> (push_cast; field_simp [hNQ.ne', hmDenQ.ne', hcDQ.ne']; ring)
    constructor
    · intro hm0
      have hm0b : (c.m == 0) = true := beq_iff_eq.mpr hm0
      rw [if_pos hm0b] at hep
      have hZ : c.unNum * (N : ℤ) * (cDen : ℤ) + linZ < 0 := by
        simpa [linZ, decide_eq_true_eq] using decide_eq_true_eq.mp hep
      have hm1 : (mDen : ℚ) = 1 := by dsimp [mDen]; simp [hm0b]
      rw [hL_eq, hm1, mul_one, mul_one]
      exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
    · intro hmpos
      have hm0b : (c.m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmpos)
      rw [if_neg (by simp [hm0b])] at hep
      have hδD : 0 < c.δDen := by by_contra h; simp [Nat.ne_of_gt hmpos, show c.δDen = 0 by omega] at h4
      have hδDQ : (0 : ℚ) < (c.δDen : ℚ) := by exact_mod_cast hδD
      have hZ := decide_eq_true_eq.mp hep
      have hv := B6407SharpQuotient.vquotNum_div_eq 2 c.m c.s hmpos cNum cDen (by exact_mod_cast hcD)
      simp only [Int.cast_natCast] at hv
      have hmDen_eq : (mDen : ℚ) = (c.m : ℚ) * (c.m : ℚ) := by dsimp [mDen]; simp [hm0b]
      have hvD_eq : (vquotDen c.m cDen : ℚ) = (N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ) := by
        unfold vquotDen; rw [hmDen_eq]; push_cast; ring
      have hsub_eq : L ((cNum : ℚ) / (cDen : ℚ)) - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s ((cNum : ℚ) / (cDen : ℚ)) =
          (((c.unNum : ℚ) * (N : ℚ) * (cDen : ℚ) + (linZ : ℚ) * (mDen : ℚ)) * (8 * (wY : ℚ) * (cDen : ℚ)) -
            (c.vx : ℚ) * (B6407SharpQuotient.vquotNum 2 c.m c.s cNum cDen : ℚ)) /
          ((N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ)) := by
        rw [hL_eq, ← hv, hvD_eq]; field_simp [hNQ.ne', hmDenQ.ne', hcDQ.ne', hwYQ.ne']
      rw [hsub_eq]
      have hDpos : (0 : ℚ) < (N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ) := by positivity
      rw [show -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) = -((c.vx : ℚ) * (c.δNum : ℚ)) / (c.δDen : ℚ) by ring]
      rw [div_lt_div_iff₀ hDpos hδDQ]
      have hQ : (((c.unNum : ℤ) * (N : ℤ) * (cDen : ℤ) + linZ * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
          (c.vx : ℤ) * B6407SharpQuotient.vquotNum 2 c.m c.s cNum cDen : ℚ) * (c.δDen : ℚ) <
          -((c.vx : ℚ) * (c.δNum : ℚ) * ((N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ))) := by
        have hZ' : ((c.unNum * (N : ℤ) * (cDen : ℤ) + linZ * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
            (c.vx : ℤ) * B6407SharpQuotient.vquotNum 2 c.m c.s cNum cDen) * (c.δDen : ℤ) <
            -((c.vx : ℤ) * (c.δNum : ℤ) * ((N : ℤ) * mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * (cDen : ℤ))) := by
          simpa [linZ, mDen, hm0b, decide_eq_true_eq] using hZ
        exact_mod_cast hZ'
      push_cast at hQ; linarith
  have hLo := hL_ep c.cLoNum c.cLoDen hcLoD hepLo
  have hHi := hL_ep c.cHiNum c.cHiDen hcHiD hepHi
  constructor
  · intro hm0
    have hvx0 : c.vx = 0 := by by_contra hne; simp [hm0, hne] at h3
    have hL_lt : L cVal < 0 := by rw [hcVal_eq, hL_affine]; exact convex_comb_lt ht0 ht1 (hLo.1 hm0) (hHi.1 hm0)
    have h0le : (0 : ℚ) ≤ L cVal := by simpa [hvx0] using hsum_all
    linarith
  · intro hmpos
    have hm0b : (c.m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmpos)
    have hvxpos : 0 < c.vx := by by_contra h; simp [Nat.ne_of_gt hmpos, show c.vx = 0 by omega] at h4
    have hvxQ : (0 : ℚ) < (c.vx : ℚ) := by exact_mod_cast hvxpos
    have hsec := B6407SharpQuotient.vquotLbQ_ge_secant 2 c.m c.s hmpos hlo hhi hcltQ
    have hL_lt : L cVal - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s cVal < -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) := by
      have hlin : (1 - t) * (L ((c.cLoNum : ℚ) / (c.cLoDen : ℚ)) - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s ((c.cLoNum : ℚ) / (c.cLoDen : ℚ))) +
          t * (L ((c.cHiNum : ℚ) / (c.cHiDen : ℚ)) - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s ((c.cHiNum : ℚ) / (c.cHiDen : ℚ))) <
          -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) :=
        convex_comb_lt ht0 ht1 (hLo.2 hmpos) (hHi.2 hmpos)
      have hL_c : L cVal = (1 - t) * L ((c.cLoNum : ℚ) / (c.cLoDen : ℚ)) + t * L ((c.cHiNum : ℚ) / (c.cHiDen : ℚ)) := by
        rw [← hL_affine, ← hcVal_eq]
      have hsec_m := mul_le_mul_of_nonneg_left hsec hvxQ.le
      linarith only [hlin, hL_c, hsec_m]
    rw [if_neg (by simp [hm0b])] at hcap
    refine ⟨?_, hcap⟩
    have h1 : (c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) <
        (c.vx : ℚ) * (B6407SharpQuotient.vquotLbQ 2 c.m c.s cVal - (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ)) := by
      linarith only [hL_lt, hsum_all]
    exact lt_of_mul_lt_mul_left h1 hvxQ.le

/-! ### Part 4: Table 3 (`deg_R = 2`, `gcd(f_1, f_2) = g` non-constant) pure-`Int` checker & soundness -/

/-- Mode tag for Table 3 certificates:
- `0` = `"std"`, `1` = `"vpln"`, `2` = `"h11"`, `3` = `"2A"`. -/
def t3Vrf0Ord (mode dg dStarEff k rr : ℕ) : ℕ :=
  if k == 0 then 0
  else if mode == 3 then
    let halfDs := dStarEff / 2
    let halfDg := dg / 2
    let evalRq (rq : ℕ) : ℕ :=
      let rre := rr - rq
      let vk := (2 * resOrdWeighted2Fast halfDs (2 * k + 2) halfDg rre - 2 * dg) + dStarEff * rq
      let vp0 := resOrdExact 0 (2 * k - 2) dg rre + dStarEff * (rre - dg)
      let vp := ((List.range (dStarEff + 1)).map (fun d0 =>
        resOrdExact d0 (2 * k - 2) dg rre + (dStarEff - d0) * (rre - dg))).foldl Nat.min vp0 + dStarEff * rq
      max vk vp
    ((List.range (rr + 1)).filter (fun rq => (rr - rq) % 2 == 0)).foldl
      (fun acc rq => Nat.min acc (evalRq rq)) (evalRq rr)
  else if mode == 1 || mode == 2 then
    let vk := resOrdWeighted2Fast dStarEff (4 * k + 4) (dg / 2) rr - 2 * dg
    let vp0 := resOrdExact 0 (2 * k - 2) dg rr + dStarEff * (rr - dg)
    let vp := ((List.range (dStarEff + 1)).map (fun d0 =>
      resOrdExact d0 (2 * k - 2) dg rr + (dStarEff - d0) * (rr - dg))).foldl Nat.min vp0
    max vk vp
  else
    resOrdWeighted2Fast dStarEff (4 * k + 4) (dg / 2) rr - 2 * dg

end B6407IntSmallCerts
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407IntSmallCertsPart2
end UnitOfBinary6407IntSmallCertsPart2
