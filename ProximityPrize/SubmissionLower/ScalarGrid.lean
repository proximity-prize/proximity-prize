import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.Arc022
import ProximityPrize.SubmissionLower.DoubleShadow
import ProximityPrize.SubmissionLower.Arc024
import ProximityPrize.SubmissionLower.Scalar029

set_option linter.all false
set_option Elab.async false

section UnitScalarGrid
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000


open Aster71

section

noncomputable section
namespace Scalar7109.Biv
open Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem trunc_columns (hd : 0<d) (a w n : ℕ) :
    Contact.columns a w w d n=Contact.columns (min a (n/d)) w w d n := by
  unfold Contact.columns
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
    exact Contact.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
  intro x hx he
  obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
  apply Nat.sub_eq_zero_of_le
  by_contra! h
  apply he
  exact Contact.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_comm];exact h.le)),h₂⟩

def columnsFast (a w d n : ℕ) :=
  let k := min a (n/d)
  n*massFast k w-d*degFast k w

theorem columns_fast (hd : 0<d) (ha : w≤a) (hw : d*w≤n) :
    Contact.columns a w w d n=columnsFast a w d n := by
  have hh := (Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw [mul_comm];exact hw)
  rw [trunc_columns hd,linear_fast (le_min ha hh)
    (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
      (Nat.mul_div_le n d))]
  rfl

theorem sources : Contact.TwoSurpluses := by
  constructor
  · rewrite [primary_cost,linear_fast (by decide) (by decide)]
    decide +kernel
  rewrite [cost_fast (by decide : 63000 ≤ 148213) 110060,
    linear_fast (a:=148213) (w:=20813) (by decide) (by decide),
    linear_fast (a:=146311) (w:=18851) (by decide) (by decide),
    linear_fast (a:=144293) (w:=16757) (by decide) (by decide),
    linear_fast (a:=142131) (w:=14495) (by decide) (by decide),
    linear_fast (a:=139780) (w:=12003) (by decide) (by decide),
    linear_fast (a:=137166) (w:=9164) (by decide) (by decide),
    linear_fast (a:=134148) (w:=5673) (by decide) (by decide),
    linear_fast (a:=146311) (w:=20813) (by decide) (by decide),
    linear_fast (a:=144293) (w:=18851) (by decide) (by decide),
    linear_fast (a:=142131) (w:=16757) (by decide) (by decide),
    linear_fast (a:=139780) (w:=14495) (by decide) (by decide),
    linear_fast (a:=137166) (w:=12003) (by decide) (by decide),
    linear_fast (a:=134148) (w:=9164) (by decide) (by decide),
    linear_fast (a:=130356) (w:=5673) (by decide) (by decide),
    linear_fast (a:=148213) (w:=63000) (by decide) (by decide)]
  decide +kernel

end Scalar7109.Biv
end
end

section
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {Y₀ : ℕ}

structure Plain (a w z p Y₀ m : ℕ) : Prop extends Fit a w z p Y₀ where
  third_full : w ≤ z
  pair_full : w ≤ p
  bound : 3*m+5*Y₀ ≤ 3*a+w

/-- Truncation only has to bound the effective gain, up to the remaining demand. -/
theorem edge_plain {A B C D T P W Z₀ J : ℕ}
    (hJ : J=C+2*D) (hS : B+2*C+3*D+s=W)
    (hA : T = min A s)
    (hw : 0 < m → 3*(m+s)+8*J ≤ 4*W)
    (hp : W ≤ P) (hz : W ≤ Z₀) :
    m-Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) = m-edge T (Z₀-D) := by
  rcases Nat.eq_zero_or_pos m with he|he
  · simp [he]
  let U := min m (edge T (Z₀-D))
  have h₁ : U ≤ m := min_le_left ..
  have h₂ : U ≤ 3*T := (min_le_right ..).trans (min_le_left ..)
  have h₃ := hw he
  have h₄ : U ≤ Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) := by
    have h₀ : U+2*J ≤ W := by omega
    unfold Tickets.pairedGain Tickets.gain Tickets.limit
    dsimp only
    repeat' first | apply le_min | rw [Nat.le_div_iff_mul_le (by decide)]
    all_goals omega
  have h₅ : Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) ≤ edge T (Z₀-D) := by
    let e := min (Z₀-D) (P-(C+D))
    have he : Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) ≤ Tickets.gain A B C s e := min_le_left ..
    have ht : Tickets.gain A B C s e ≤ edge T e := by
      rw [hA]
      rcases le_total A s with h|h
      · rw [min_eq_left h]
        exact min_le_left ..
      rw [min_eq_right h]
      exact (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
    refine (he.trans ht).trans ?_
    exact min_le_min le_rfl (Nat.add_le_add_left (min_le_left ..) _)
  unfold U at h₄
  omega

theorem wide_split (hn : h+3*q ≤ 3*n) (e : ℕ) :
    (∑ s ∈ range n,(h-level e s)) =
      (∑ s ∈ range n,spent e q h s) + rowGain e h q := by
  have ha := row_split (show h ≤ n+h by omega) (show q ≤ n+h by omega) e
  rw [sum_range_add,sum_range_add] at ha
  have hl : (∑ s ∈ range h, (h-level e (n+s))) = 0 := by
    refine sum_eq_zero fun s _ => ?_
    unfold level;omega
  have hr : (∑ s ∈ range h,spent e q h (n+s)) = 0 := by
    refine sum_eq_zero fun s _ => ?_
    unfold spent level
    split <;> omega
  rwa [hl,hr,add_zero,add_zero] at ha

theorem on_row (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1)
    (ht : t ≤ a-w-i+s+j)
    (ht' : min (a-w-i+s+j-t) s = q) :
    Tickets.Joint.fee w z p (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
      height a w i j m - (s+edge q (z-d)) := by
  have ha := h.tall
  have hw := h.narrow
  have h₀ := h.bound
  have h₁ := h.pair_full
  have h₂ := h.third_full
  have hm : w+d-2*j-s+2*(j-2*d)+3*d+s=w := by omega
  have hs' : w-(w+d-2*j-s+2*(j-2*d)+3*d)=s := by omega
  rw [Tickets.Joint.fee,Tickets.Joint.saved,hs',←Nat.sub_sub]
  rw [edge_plain (W:=w) (P:=p) (Z₀:=z) (J:=j) (by omega) hm ht'.symm
    (by omega) h₁ h₂]
  unfold height
  omega

theorem release_eq (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    Hinge.charge w z p m (point a w i j d s) = height a w i j m - ridge (z-d) s := by
  have hh := on_row h hi hj hd hs (t:=0) (q:=s) (by omega) (by omega)
  simp only [Nat.sub_zero] at hh
  exact hh

theorem take_eq (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    paid a w z p Y₀ m (point a w i j d s) =
      if Y₀-i-j ≤ s then height a w i j m - ((Y₀-i-j)+ridge (z-d) (s-(Y₀-i-j))) else 0 := by
  have ha := h.tall
  have hw := h.narrow
  simp only [paid,kept_iff h.toFit hi hj hd hs]
  split
  next hv =>
    have hdg := (info h.toFit hi hj hd hs).1
    let r := offset (a+w-Y₀) (a-i)
    have hr : a-w-i+s+j-r=s-(Y₀-i-j) := by unfold r offset;omega
    rw [charge,hdg]
    have hh := on_row h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;omega)
      (by omega)
    unfold ridge
    rw [←add_assoc,Nat.add_sub_of_le hv]
    exact hh
  rfl

theorem point_sum (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) :
    (∑ s ∈ range (w+d-2*j+1), Hinge.charge w z p m (point a w i j d s)) =
      (∑ s ∈ range (w+d-2*j+1), paid a w z p Y₀ m (point a w i j d s)) +
        rowGain (z-d) (height a w i j m) (Y₀-i-j) := by
  have hh := h.bound
  have hw := h.narrow
  have he := wide_split (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
    (by unfold height;omega) (z-d)
  refine (sum_congr rfl fun s hs => release_eq h hi hj hd (mem_range.mp hs)).trans
    (he.trans (congrArg (fun n => n+rowGain (z-d) (height a w i j m) (Y₀-i-j)) ?_))
  exact sum_congr rfl fun s hs => (take_eq h hi hj hd (mem_range.mp hs)).symm

theorem displayed (h : Plain a w z p Y₀ m) :
    (∑ x ∈ (board w Y₀).image (display a w), Hinge.charge w z p m x) =
      (∑ x ∈ (board w Y₀).image (display a w), paid a w z p Y₀ m x) +
      savings a w z Y₀ m := by
  rw [sum_image (display_inj h.toFit),sum_image (display_inj h.toFit)]
  unfold board savings
  simp only [sum_sigma,display]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun d hd => point_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)

/-- Identity for the full top-degree correction. The two sides use the same
basis outside the listed rows. -/
theorem charge_sum (h : Plain a w z p Y₀ m) :
    (∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x) =
      bill a w z p (a+w-Y₀) m + savings a w z Y₀ m := by
  have hs : tiles a w z p (a+w-Y₀) ⊆ Hinge.pool a w z p := by
    rw [tiles];exact filter_subset _ _
  have hp : ∑ x ∈ Hinge.pool a w z p,paid a w z p Y₀ m x = bill a w z p (a+w-Y₀) m := by
    rw [←sum_subset hs (f:=paid a w z p Y₀ m) (fun x _ hx => by rw [paid,if_neg hx])]
    exact sum_congr rfl fun x hx => by rw [paid,if_pos hx]
  have hv := board_inside h.toFit
  rw [←hp,←sum_sdiff hv,←sum_sdiff hv (f:=paid a w z p Y₀ m),displayed h,add_assoc]
  exact congrArg (fun n => n+_) (sum_congr rfl fun x hx => off_board h.toFit
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)

end Aster71.Bevel.Flat
end
end

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
open Aster71

section
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {Y₀ : ℕ}

open Aster71.Biv
variable {Y₁ δ : ℕ}

theorem Plain.lower (h : Plain a w z p Y₀ m) (hh : n ≤ m) : Plain a w z p Y₀ n := by
  have := h.bound
  exact ⟨h.toFit,h.third_full,h.pair_full,by omega⟩

theorem Plain.exact (h : Plain a w z p Y₀ m) :
    bulk a w z p m = bill a w z p (a+w-Y₀) m + fastLine a w Y₀ m := by
  have hz : surplus a w z Y₀ m = 0 := by
    refine sum_eq_zero ?_
    rintro ⟨i,j,d,r⟩ hv
    have ht := h.third_full
    have hr := h.bound
    have hw := h.narrow
    obtain ⟨hi,hj,hd,hh⟩ := mem_pocket.mp hv
    have hl : corner a w z m ⟨i,j,d,r⟩ = 0 := by
      change height a w i j m-r-4*(z-d) = 0
      unfold height; omega
    rw [hl];rfl
  unfold bulk
  rw [Flat.charge_sum h,split_gain,hz,add_zero,fastLine_eq]

def easy (a w y m : ℕ) := 2*w≤a ∧ 2*y≤w ∧ 3*m+5*y≤3*a+w
instance : Decidable (easy a w Y₀ m) := by unfold easy;infer_instance

theorem plain_of (h : easy a w Y₀ m) : Plain a w w w Y₀ m := by
  obtain ⟨ha,hy,hm⟩ := h
  exact ⟨⟨ha,hy,by omega,by omega⟩,le_rfl,le_rfl,hm⟩

def check (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && check p n

theorem checked {p : ℕ → Bool} (h : check p n = true) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
    · exact h.1
    exact ih h.2 he

def hotTest (a w m : ℕ) :=
  let n := max m (a+2*w)
  decide (w≤a ∧ costFast a w n ≤ n*massFast a w-degFast a w)
theorem hotTest_sound (h : hotTest a w m = true) :
    ∃ n,m≤n ∧ DoubleCut.BalancedC a w w w n := by
  simp only [hotTest,decide_eq_true_eq] at h
  refine ⟨max m (a+2*w),le_max_left ..,full_balance (by omega) le_rfl (z:=w) ?_⟩
  refine ⟨le_max_right ..,?_⟩
  rw [cost_fast h.1,linear_fast h.1 (show 1*a≤max m (a+2*w) by omega),one_mul]
  exact h.2

def bulkTest (b u a w m j δ : ℕ) :=
  decide (w≤a ∧ w-u≤a-b ∧ costFast a w m ≤ δ + costFast (a-b) (w-u) (m-j))
theorem bulkTest_sound (h : bulkTest b u a w m j δ=true) :
    bulk a w w w m ≤ δ + bulk (a-b) (w-u) (w-u) (w-u) (m-j) := by
  simp only [bulkTest,decide_eq_true_eq] at h
  rw [full_bulk (by omega) le_rfl,full_bulk (by omega) le_rfl,cost_fast h.1,cost_fast h.2.1]
  exact h.2.2

def step (b u a w Y₀ Y₁ m j δ : ℕ) :=
  let out := fastLine (a-b) (w-u) Y₁ (m-j)
  let income := fastLine a w Y₀ m + δ
  decide (out ≤ income) && bulkTest b u a w m j (income-out)

theorem step_sound (h : Plain a w w w Y₀ m)
    (h' : Plain (a-b) (w-u) (w-u) (w-u) Y₁ (m-j))
    (he : step b u a w Y₀ Y₁ m j δ=true) :
    bill a w w w (a+w-Y₀) m ≤
    δ + bill (a-b) (w-u) (w-u) (w-u) (a-b+(w-u)-Y₁) (m-j) := by
  simp only [step,Bool.and_eq_true,decide_eq_true_eq] at he
  have hb := bulkTest_sound he.2
  rw [h.exact,h'.exact] at hb
  omega

/-- The global slope cutoff can be tightened beyond the range of the
closed local formula. At each contact order use the smallest enlarged frame
allowed by the two local estimates. The quotient map for that order uses
the same enlargement in its space of multiples. -/
def localTrim (b u a w y t : ℕ) := min y ((3*(a-b)+(w-u)-3*t)/5)
def localCap (b u a w y t : ℕ) := a+w-localTrim b u a w y t

def testOrder (b u a w y l t j δ : ℕ) :=
  let z := localTrim b u a w y t
  let v := z+l-(b+u)
  decide (b+u≤l+z ∧ easy a w z t ∧ easy (a-b) (w-u) v (t-j)) &&
    step b u a w z v t j δ

def meter (b u a w y l m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ l≤a+w-y) && hotTest (a-b) (w-u) m &&
  check (fun j => testOrder b u a w y l (m-e*j) j δ) (b+u+1)

theorem local_fee [CharP k 2130706433] (hH : H ∈ frame k b u u u l)
    (h : meter b u a w Y₀ l m e δ=true)
    (hp : Precision α β H j) (hj : j≤b+u) (d n : ℕ) :
    finrank k ((stock k a w w w (a+w-Y₀) d n).map
      (modTestC H α β (a-b) (w-u) (w-u) (w-u)
        (localCap b u a w Y₀ (m-e*j)-l) (m-e*j))) ≤ δ := by
  simp only [meter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hl⟩,ht⟩,hs⟩ := h
  obtain ⟨t,ht,hB⟩ := hotTest_sound ht
  have he := checked hs (Nat.lt_succ_of_le hj)
  simp only [testOrder,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hz,hi,hv⟩,hs⟩ := he
  let z := localTrim b u a w Y₀ (m-e*j)
  have hc : a+w-Y₀ ≤ localCap b u a w Y₀ (m-e*j) :=
    Nat.sub_le_sub_left (min_le_left ..) _
  have hl' : stock k a w w w (a+w-Y₀) d n ≤
      frame k a w w w (localCap b u a w Y₀ (m-e*j)) := by
    intro P hP
    obtain ⟨h0,h1,h2,h3,h4⟩ := joint_box.mp (stock_le hP)
    exact joint_box.mpr ⟨h0,h1,h2,h3,h4.trans hc⟩
  have hx := modTest_boundC hH hb hu hu hu (hl.trans hc) hp hB
    (show m-e*j-j ≤ t by omega) _ hl'
  apply Nat.le_of_add_le_add_right
  refine hx.trans ?_
  have ea := plain_of hi
  have ev := plain_of hv
  unfold localCap
  rw [show a+w-z-l=a-b+(w-u)-(z+l-(b+u)) by omega]
  exact step_sound ea ev hs

end Aster71.Bevel.Flat
end
end

section
noncomputable section
namespace Aster71.Bevel.Flat
open Aster71.Bevel Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {Y₀ : ℕ}

variable {Y₁ δ : ℕ}
theorem column_identity (ha : d*a≤n) (hb : easy a w (a+w-L) m) :
    volume a w w w L d n + d*valueDegree a w w w L =
    n*valueCount a w w w L := by
  have hf := (plain_of hb).toFit
  have hm : Model a w w w := .plain (by have := hf.tall; omega) (by omega) le_rfl
  rw [valueDegree_eq hf hm,valueCount_eq hf hm,degree,count,volume,mul_sum,←sum_add_distrib]
  have he := sum_congr (s₁:=tiles a w w w L) (s₂:=tiles a w w w L) rfl
    (f:=fun x : Shape => n-d*x.degree+d*x.degree) (g:=fun _ => n)
    (fun x hx => Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans ha))
  rw [he,sum_const,smul_eq_mul,mul_comm]

def volumeTest (b u a w y l d n i δ : ℕ) :=
  let r := a+w-y
  decide (d*a≤n ∧ d*(a-b)≤n-i ∧
    easy a w (a+w-r) 0 ∧ easy (a-b) (w-u) (a-b+(w-u)-(r-l)) 0 ∧
    262144*δ+(n-i)*valueCount (a-b) (w-u) (w-u) (w-u) (r-l)+d*valueDegree a w w w r <
    n*valueCount a w w w r + d*valueDegree (a-b) (w-u) (w-u) (w-u) (r-l))

def advantage (b u a w y l d n i δ : ℕ) :=
  262144*δ+volume (a-b) (w-u) (w-u) (w-u) (a+w-y-l) d (n-i) < volume a w w w (a+w-y) d n

theorem volume_sound (h : volumeTest b u a w Y₀ l d n i δ=true) :
    advantage b u a w Y₀ l d n i δ := by
  simp only [volumeTest,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hf,hg,h⟩ := h
  have h₁ := column_identity ha hf
  have h₂ := column_identity hb hg
  unfold advantage
  omega

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
  [CharP k 2130706433]

theorem separate (hh : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hm : meter H.totalDegree (Raw.index H) a w Y₀ (topSlope H) m e δ=true)
    (hg : advantage H.totalDegree (Raw.index H) a w Y₀ (topSlope H) d n (altitude d H) δ) :
    ∃ F ∈ physical k a w w d n,¬H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F := by
  have hf : H ∈ frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H) (topSlope H) :=
    joint_box.mpr ⟨le_rfl,le_rfl,(index_caps H).1,(index_caps H).2,le_rfl⟩
  have h₀ : volume a w w w (a+w-Y₀) d n ≤ 262144*δ +
      finrank k (reserveC pin msg (fun i => m-e*μ i) H a w w w (a+w-Y₀) d n) := by
    let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-topSlope H) (m-e*μ i)
    let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
      (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-topSlope H) (m-e*μ i)
    let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
    let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
    have ht := simultaneous (V:=stock k a w w w (a+w-Y₀) d n)
      (W:=reserveC pin msg (fun i => m-e*μ i) H a w w w (a+w-Y₀) d n) (P:=T) f (by
        intro F hF hh
        refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
        obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
        exact ⟨G,hg⟩)
    rw [stock_dim] at ht
    refine ht.trans (Nat.add_le_add_right ?_ _)
    rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun i _ => local_fee hf hm (hp i) (contact_bound hh (hp i).divides) d n
  by_contra! h
  have he : reserveC pin msg (fun i => m-e*μ i) H a w w w (a+w-Y₀) d n ≤
      multipleC H a w w w (a+w-Y₀) (Raw.index H) (Raw.index H) (topSlope H) d n := by
    intro F hF
    obtain ⟨hs,hu⟩ := in_reserveC.mp hF
    apply factor_physicalC (.inr le_rfl) (.inr le_rfl) (.inl rfl) hs
    by_contra hn
    exact h F (stock_full hs) hn hu
  have h₁ := (Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
  exact hg.not_ge (h₀.trans (Nat.add_le_add_left h₁ _))

end Aster71.Bevel.Flat
end
end

open Aster71
section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

structure Source (ρ : K →+* k) (fam : Family) (R : Form k) (E : Type)
    [Field E] [Algebra (Polynomial k) E] : Prop where
  seed : Seed fam (fieldJet E ρ fam) R
  fits : accepts (grid ρ) (word ρ fam) 68 R
  table : Nonempty (Concrete k fam (fieldJet E ρ fam))

end Scalar7109.Contact
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

theorem regular_section (h : Rich fam jets R H n) (g : Setup fam jets)
    (hb : F ∈ box k a w w) (hn : ¬ H ∣ F)
    (hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) H = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 H) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  have hf : toE F ∈ flat.frame E a w := by
    rw [flat_mem,base_degree,base_index]
    exact full_box.mp hb
  have hH : toE H ∈ flat.frame E H.totalDegree (Raw.index H) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hd := flat.mem_frame.mp hH
  have hp : pderiv 3 (toE H) ∈ flat.frame E H.totalDegree (Raw.index H) :=
    flat.mem_frame.mpr ⟨(hd.1.pd 3).mono (Nat.sub_le ..),(hd.2.pd 3).mono (Nat.sub_le ..)⟩
  refine lt_of_lt_of_le (Nat.cast_lt.mpr h.large) (h.full.intersection g
    (flat.frame_mul hf hp) ?_ ?_)
  · intro he
    rcases h.full.prime.dvd_or_dvd he with h₁|h₂
    · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
    exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
  intro z hz'
  obtain ⟨hl,he⟩ := mem_filter.mp hz'
  rw [map_mul,mul_eq_zero,pderiv_map]
  exact or_iff_not_imp_right.mpr fun ht =>
    read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht))

end Scalar7109.Contact
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

variable [CharP k 2130706433]

theorem remove_tall (hH : Atom R H) (hh : (H.totalDegree+Raw.index H)*178344 ≤ altitude d H)
    (hf : F ≠ 0) (ha : altitude d F < m*178344) (hp : accepts pin msg m F)
    (hb : F ∈ box k a w w) :
    ∃ G ∈ box k a w w,¬H ∣ G ∧ ∃ n,altitude d G < n*178344 ∧ accepts pin msg n G := by
  suffices ∀ q,∀ F ∈ box k a w w,F.totalDegree < q → F ≠ 0 →
      ∀ m,altitude d F < m*178344 → accepts pin msg m F →
      ∃ G ∈ box k a w w,¬H ∣ G ∧ ∃ n,altitude d G < n*178344 ∧ accepts pin msg n G from
    this (F.totalDegree+1) F hb (Nat.lt_succ_self _) hf m ha hp
  intro q
  induction q with
  | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ q ih =>
    intro F hb hq hf m ha hp
    by_cases he : H ∣ F
    · obtain ⟨G,rfl⟩ := he
      have hn := right_ne_zero_of_mul hf
      have hr := hH.prime.ne_zero
      rw [full_box,totalDegree_mul_of_isDomain hr hn,Aster71.Raw.index_mul hr hn] at hb
      rw [totalDegree_mul_of_isDomain hr hn] at hq
      rw [altitude_mul hr hn] at ha
      have hd := hH.degree_pos
      refine ih G (full_box.mpr ⟨by omega,by omega⟩) (by omega) hn
        (m-(H.totalDegree+Raw.index H)) ?_ ?_
      · rw [Nat.sub_mul]
        omega
      intro i
      obtain ⟨j,hj⟩ := precision_exists hH.native (pin i) (msg i)
      exact (pow_dvd_pow _ (Nat.sub_le_sub_left (contact_bound hH.native hj.divides) _)).trans
        (hj.cancel.mp (hp i))
    exact ⟨F,hb,he,m,ha,hp⟩

end Scalar7109.Contact
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

def Fits (fam : Family) (d : ℕ) :=
  ∀ z ∈ fam.labels,(fam.g z).natDegree ≤ d

theorem chosen (ρ : K →+* k) (fam : Family) (hz : z ∈ fam.labels) :
    ∃ s : Finset I,s.card=178344 ∧
      ∀ i ∈ s,((fam.g z).map ρ).eval (grid ρ i) = word ρ fam i := by
  obtain ⟨s,hs,hc⟩ := fam.choose_hits hz
  refine ⟨s,hc,fun i hi => ?_⟩
  rw [grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
  rfl

theorem tall_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hh : (H.totalDegree+Raw.index H)*178344 ≤ altitude d H)
    (hd : d ≤ 131071) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (92+H.totalDegree) (39+Raw.index H) := by
  obtain ⟨G,hb,hn,t,hg,ha⟩ := remove_tall h.toAtom hh g.seed.ne
    ((altitude_mono hd R).trans_lt g.seed.height) g.fits
    (full_box.mpr ⟨g.seed.degree,g.seed.order⟩)
  obtain ⟨table⟩ := g.table
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ _
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
    hs (μ:=fun _ => t) (H:=H) _ h₁
  · rw [sum_const,smul_eq_mul,hc,mul_comm]
    exact hg
  exact fun i => ⟨0,by rw [mul_zero,sub_zero];exact ha i⟩

theorem grid_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom.native hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

end Scalar7109.Contact
end
end

section

noncomputable section
namespace Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests

structure GridCertificate (d b u n : ℕ) : Prop where
  tall : Below b u (92+b) (39+u) n
  supply : ∀ L : ℕ,d*b ≤ L → L ≤ (b+u)*178344 →
    ∃ a w m e δ,Meter b u a w m e δ ∧ Gain d L b u a w m e δ ∧ Below b u (a+b) (w+u) n

theorem grid_reject (g : Source ρ fam R E) (h : Rich fam jets R H n)
    (hh : GridCertificate d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 131071) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178344 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ :=
    hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
  exact hc.sound.not_ge (grid_cost h g hf hm hg).le

end Scalar7109.Contact
end
end

open Aster71 (Family lifted)
section

section

noncomputable section
namespace Scalar7109.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ : ℕ}

def hot (a w m : ℕ) :=
  let n := max m (a+2*w)
  decide (costFast a w n ≤ n*massFast a w-degFast a w)

def meterTest (b u a w m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b) &&
    hot (a-b) (w-u) m &&
    Tests.check (fun j => decide (costFast a w (m-e*j) ≤
      δ + costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)

theorem hot_sound (ha : w≤a) (h : hot a w m=true) :
    ∃ n,m≤n ∧ Contact.Balanced a w n := by
  let n := max m (a+2*w)
  refine ⟨n,le_max_left ..,le_max_right ..,?_⟩
  have hd : 1*a≤n := by unfold n;omega
  rw [cost_fast ha,linear_fast ha hd,one_mul]
  exact of_decide_eq_true h

theorem meter_sound (h : meterTest b u a w m e δ=true) :
    Contact.Meter b u a w m e δ := by
  simp only [meterTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hw,ht⟩,hg⟩,hj⟩ := h
  refine ⟨hb,hu,hot_sound ht hg,fun j h => ?_⟩
  rw [cost_fast hw,cost_fast ht]
  exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))

end Scalar7109.Biv
end
end

end
end UnitScalarGrid

section UnitScalarSection
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
open Aster71

noncomputable section
namespace Scalar7109.Tests
open Aster71.Layers (Prior flat flat_mem flat_standard)
open Aster71.Census
open Scalar7109.Layers Scalar7109.Raw Census Finset
theorem projection_checked : trials.all checkProjection = true := by decide +kernel
private def primary0g0 : List (List Window) := [
  [⟨16,30,600,1160,706992712,1,1⟩,⟨31,92,1200,3640,1250043910,1,1⟩],
  [⟨12,15,440,560,387239540,1,1⟩,⟨16,92,600,3640,1751856586,1,1⟩]]
private theorem primary0g0_ok : scanChunk primary false 5 3 primary0g0 = true := by decide +kernel
private def primary0g2 : List (List Window) := [
  [⟨7,32,240,1240,1321936276,1,1⟩,⟨33,92,1280,3640,2257935574,1,1⟩],
  [⟨2,30,231,1160,1872953519,1,1⟩,⟨31,92,1200,3640,2771396133,1,1⟩]]
private theorem primary0g2_ok : scanChunk primary false 7 5 primary0g2 = true := by decide +kernel
private def primary0g4 : List (List Window) := [
  [⟨3,70,297,2760,3417135011,1,1⟩,⟨71,92,2800,3640,3294571940,1,1⟩],
  [⟨3,88,363,3480,4467408380,1,1⟩,⟨89,92,3520,3640,3829470921,1,1⟩]]
private theorem primary0g4_ok : scanChunk primary false 9 7 primary0g4 = true := by decide +kernel
private def primary0g6 : List (List Window) := [
  [⟨3,92,429,3640,5227466951,1,1⟩],
  [⟨4,92,495,3640,5900473885,1,1⟩]]
private theorem primary0g6_ok : scanChunk primary false 11 9 primary0g6 = true := by decide +kernel
private def primary0g8 : List (List Window) := [
  [⟨4,92,561,3640,6593452068,1,1⟩],
  [⟨4,92,627,3640,7308079908,1,1⟩]]
private theorem primary0g8_ok : scanChunk primary false 13 11 primary0g8 = true := by decide +kernel
private def primary0g10 : List (List Window) := [
  [⟨5,92,693,3640,8045895057,1,1⟩],
  [⟨5,92,759,3640,8808299885,1,1⟩]]
private theorem primary0g10_ok : scanChunk primary false 15 13 primary0g10 = true := by decide +kernel
private def primary0g12 : List (List Window) := [
  [⟨5,92,825,3640,9596566923,1,1⟩],
  [⟨6,92,891,3640,10411844651,1,1⟩]]
private theorem primary0g12_ok : scanChunk primary false 17 15 primary0g12 = true := by decide +kernel
private def primary0g14 : List (List Window) := [
  [⟨6,92,957,3640,11255163704,1,1⟩],
  [⟨6,92,1023,3640,12127443412,1,1⟩]]
private theorem primary0g14_ok : scanChunk primary false 19 17 primary0g14 = true := by decide +kernel
private def primary0g16 : List (List Window) := [
  [⟨7,92,1089,3640,13029498575,1,1⟩],
  [⟨7,92,1155,3640,13962046312,1,1⟩]]
private theorem primary0g16_ok : scanChunk primary false 21 19 primary0g16 = true := by decide +kernel
private def primary0g18 : List (List Window) := [
  [⟨7,92,1221,3640,14925712883,1,1⟩],
  [⟨8,92,1287,3640,15921040361,1,1⟩]]
private theorem primary0g18_ok : scanChunk primary false 23 21 primary0g18 = true := by decide +kernel
private def primary0g20 : List (List Window) := [
  [⟨8,8,1353,1353,7767507613,1,1⟩,⟨9,9,1353,1353,7820158954,1,1⟩,⟨10,10,1353,1353,7872708945,1,1⟩,⟨11,11,1353,1353,7925159603,1,1⟩,⟨12,12,1353,1353,7977512887,1,1⟩,⟨13,13,1353,1353,8029770701,1,1⟩,⟨14,14,1353,1353,8081934898,1,1⟩,⟨15,15,1353,1353,8134007278,1,1⟩,⟨16,16,1353,1353,8185989593,1,1⟩,⟨17,17,1353,1353,8237883550,1,1⟩,⟨18,18,1353,1353,8289690806,1,1⟩,⟨19,19,1353,1353,8341412977,1,1⟩,⟨20,20,1353,1353,8393051637,1,1⟩,⟨21,21,1353,1353,8444608318,1,1⟩,⟨22,22,1353,1353,8496084511,1,1⟩,⟨23,23,1353,1353,8547481672,1,1⟩,⟨24,24,1353,1353,8598801216,1,1⟩,⟨25,25,1353,1353,8650044527,1,1⟩,⟨26,26,1353,1353,8701212949,1,1⟩,⟨27,27,1353,1353,8752307798,1,1⟩,⟨28,28,1353,1353,8803330354,1,1⟩,⟨29,29,1353,1353,8854281867,1,1⟩,⟨30,30,1353,1353,8905163556,1,1⟩,⟨31,31,1353,1353,8955976612,1,1⟩,⟨32,32,1353,1353,9006722196,1,1⟩,⟨33,33,1353,1353,9057401441,1,1⟩,⟨34,34,1353,1353,9108015456,1,1⟩,⟨35,35,1360,1360,9152150808,1,1⟩,⟨36,36,1400,1400,9166384724,1,1⟩,⟨37,37,1440,1440,9181198441,1,1⟩,⟨38,38,1480,1480,9196540439,1,1⟩,⟨39,39,1520,1520,9212364566,1,1⟩,⟨40,40,1560,1560,9228629359,1,1⟩,⟨41,41,1600,1600,9245297471,1,1⟩,⟨42,42,1640,1640,9262335179,1,1⟩,⟨43,43,1680,1680,9279711959,1,1⟩,⟨44,44,1720,1720,9297400121,1,1⟩,⟨45,45,1760,1760,9315374492,1,1⟩,⟨46,46,1800,1800,9333612140,1,1⟩,⟨47,47,1840,1840,9352092137,1,1⟩,⟨48,48,1880,1880,9370795345,1,1⟩,⟨49,49,1920,1920,9389704233,1,1⟩,⟨50,50,1960,1960,9483934428,1,1⟩,⟨51,51,2000,2000,9599844938,1,1⟩,⟨52,52,2040,2040,9715353637,1,1⟩,⟨53,53,2080,2080,9830474689,1,1⟩,⟨54,54,2120,2120,9945221556,1,1⟩,⟨55,55,2160,2160,10059607043,1,1⟩,⟨56,56,2200,2200,10173643338,1,1⟩,⟨57,57,2240,2240,10287342055,1,1⟩,⟨58,58,2280,2280,10400714265,1,1⟩,⟨59,59,2320,2320,10513770529,1,1⟩,⟨60,60,2360,2360,10626520932,1,1⟩,⟨61,61,2400,2400,10738975108,1,1⟩,⟨62,62,2440,2440,10851142267,1,1⟩,⟨63,63,2480,2480,10963031218,1,1⟩,⟨64,64,2520,2520,11074650393,1,1⟩,⟨65,65,2560,2560,11186007869,1,1⟩,⟨66,66,2600,2600,11297111384,1,1⟩,⟨67,67,2640,2640,11407968359,1,1⟩,⟨68,68,2680,2680,11518585911,1,1⟩,⟨69,69,2720,2720,11628970873,1,1⟩,⟨70,70,2760,2760,11739129806,1,1⟩,⟨71,71,2800,2800,11849069015,1,1⟩,⟨72,72,2840,2840,11958794559,1,1⟩,⟨73,73,2880,2880,12068312266,1,1⟩,⟨74,74,2920,2920,12177627743,1,1⟩,⟨75,75,2960,2960,12286746389,1,1⟩,⟨76,76,3000,3000,12395673401,1,1⟩,⟨77,77,3040,3040,12504413788,1,1⟩,⟨78,78,3080,3080,12612972376,1,1⟩,⟨79,79,3120,3120,12721353819,1,1⟩,⟨80,80,3160,3160,12829562607,1,1⟩,⟨81,81,3200,3200,12937603073,1,1⟩,⟨82,82,3240,3240,13045479397,1,1⟩,⟨83,83,3280,3280,13153195619,1,1⟩,⟨84,84,3320,3320,13260755641,1,1⟩,⟨85,85,3360,3360,13368163232,1,1⟩,⟨86,86,3400,3400,13475422038,1,1⟩,⟨87,87,3440,3440,13582535583,1,1⟩,⟨88,88,3480,3480,13689507278,1,1⟩,⟨89,89,3520,3520,13796340421,1,1⟩,⟨90,90,3560,3560,13903038206,1,1⟩,⟨91,91,3600,3600,14009603727,1,1⟩,⟨92,92,3640,3640,14116039979,1,1⟩],
  [⟨8,84,1419,3320,16902137680,1,1⟩,⟨85,92,3360,3640,15081749024,1,1⟩]]
private theorem primary0g20_ok : scanChunk primary false 25 23 primary0g20 = true := by decide +kernel
private def primary0g22 : List (List Window) := [
  [⟨9,9,1485,1485,8969379994,1,1⟩,⟨10,10,1485,1485,9028790465,1,1⟩,⟨11,11,1485,1485,9088124758,1,1⟩,⟨12,12,1485,1485,9147384355,1,1⟩,⟨13,13,1485,1485,9206570699,1,1⟩,⟨14,14,1485,1485,9265685193,1,1⟩,⟨15,15,1485,1485,9324729205,1,1⟩,⟨16,16,1485,1485,9383704063,1,1⟩,⟨17,17,1485,1485,9442611065,1,1⟩,⟨18,18,1485,1485,9501451473,1,1⟩,⟨19,19,1485,1485,9560226515,1,1⟩,⟨20,20,1485,1485,9618937390,1,1⟩,⟨21,21,1485,1485,9677585266,1,1⟩,⟨22,22,1485,1485,9736171281,1,1⟩,⟨23,23,1485,1485,9794696546,1,1⟩,⟨24,24,1485,1485,9853162143,1,1⟩,⟨25,25,1485,1485,9911569127,1,1⟩,⟨26,26,1485,1485,9969918530,1,1⟩,⟨27,27,1485,1485,10028211355,1,1⟩,⟨28,28,1485,1485,10086448585,1,1⟩,⟨29,29,1485,1485,10144631176,1,1⟩,⟨30,30,1485,1485,10202760063,1,1⟩,⟨31,31,1485,1485,10260836160,1,1⟩,⟨32,32,1485,1485,10318860356,1,1⟩,⟨33,33,1485,1485,10376833523,1,1⟩,⟨34,34,1485,1485,10434756512,1,1⟩,⟨35,35,1485,1485,10492630154,1,1⟩,⟨36,36,1485,1485,10550455259,1,1⟩,⟨37,37,1485,1485,10608232623,1,1⟩,⟨38,38,1485,1485,10665963022,1,1⟩,⟨39,39,1520,1520,10693024323,1,1⟩,⟨40,40,1560,1560,10716183175,1,1⟩,⟨41,41,1600,1600,10739805888,1,1⟩,⟨42,42,1640,1640,10763851898,1,1⟩,⟨43,43,1680,1680,10788284513,1,1⟩,⟨44,44,1720,1720,10813070473,1,1⟩,⟨45,45,1760,1760,10838179561,1,1⟩,⟨46,46,1800,1800,10863584277,1,1⟩,⟨47,47,1840,1840,10889259540,1,1⟩,⟨48,48,1880,1880,10915182441,1,1⟩,⟨49,49,1920,1920,10941332012,1,1⟩,⟨50,50,1960,1960,10967689037,1,1⟩,⟨51,51,2000,2000,10994235875,1,1⟩,⟨52,52,2040,2040,11020956309,1,1⟩,⟨53,53,2080,2080,11047835407,1,1⟩,⟨54,54,2120,2120,11081995462,1,1⟩,⟨55,55,2160,2160,11213482893,1,1⟩,⟨56,56,2200,2200,11344639598,1,1⟩,⟨57,57,2240,2240,11475476917,1,1⟩,⟨58,58,2280,2280,11606005650,1,1⟩,⟨59,59,2320,2320,11736236094,1,1⟩,⟨60,60,2360,2360,11866178071,1,1⟩,⟨61,61,2400,2400,11995840954,1,1⟩,⟨62,62,2440,2440,12125233696,1,1⟩,⟨63,63,2480,2480,12254364857,1,1⟩,⟨64,64,2520,2520,12383242617,1,1⟩,⟨65,65,2560,2560,12511874808,1,1⟩,⟨66,66,2600,2600,12640268928,1,1⟩,⟨67,67,2640,2640,12768432157,1,1⟩,⟨68,68,2680,2680,12896371379,1,1⟩,⟨69,69,2720,2720,13024093196,1,1⟩,⟨70,70,2760,2760,13151603942,1,1⟩,⟨71,71,2800,2800,13278909698,1,1⟩,⟨72,72,2840,2840,13406016302,1,1⟩,⟨73,73,2880,2880,13532929367,1,1⟩,⟨74,74,2920,2920,13659654288,1,1⟩,⟨75,75,2960,2960,13786196252,1,1⟩,⟨76,76,3000,3000,13912560252,1,1⟩,⟨77,77,3040,3040,14038751093,1,1⟩,⟨78,78,3080,3080,14164773404,1,1⟩,⟨79,79,3120,3120,14290631643,1,1⟩,⟨80,80,3160,3160,14416330107,1,1⟩,⟨81,81,3200,3200,14541872939,1,1⟩,⟨82,82,3240,3240,14667264136,1,1⟩,⟨83,83,3280,3280,14792507554,1,1⟩,⟨84,84,3320,3320,14917606915,1,1⟩,⟨85,85,3360,3360,15042565812,1,1⟩,⟨86,86,3400,3400,15167387719,1,1⟩,⟨87,87,3440,3440,15292075988,1,1⟩,⟨88,88,3480,3480,15416633864,1,1⟩,⟨89,89,3520,3520,15541064480,1,1⟩,⟨90,90,3560,3560,15665370870,1,1⟩,⟨91,91,3600,3600,15789555967,1,1⟩,⟨92,92,3640,3640,15913622612,1,1⟩],
  [⟨9,80,1551,3160,18299998715,1,1⟩,⟨81,92,3200,3640,16939904402,1,1⟩]]
private theorem primary0g22_ok : scanChunk primary false 27 25 primary0g22 = true := by decide +kernel
private def primary0g24 : List (List Window) := [
  [⟨9,83,1617,3280,19837603329,1,1⟩,⟨84,92,3320,3640,17910754645,1,1⟩],
  [⟨10,92,1683,3640,22579191042,1,1⟩]]
private theorem primary0g24_ok : scanChunk primary false 29 27 primary0g24 = true := by decide +kernel
private def primary0g26 : List (List Window) := [
  [⟨10,92,1749,3640,23805523541,1,1⟩],
  [⟨10,92,1815,3640,25065526730,1,1⟩]]
private theorem primary0g26_ok : scanChunk primary false 31 29 primary0g26 = true := by decide +kernel
private def primary0g28 : List (List Window) := [
  [⟨11,92,1881,3640,26359234186,1,1⟩],
  [⟨11,92,1947,3640,27686644060,1,1⟩]]
private theorem primary0g28_ok : scanChunk primary false 33 31 primary0g28 = true := by decide +kernel
private def primary0g30 : List (List Window) := [
  [⟨11,92,2013,3640,29047722045,1,1⟩],
  [⟨12,92,2079,3640,30442404057,1,1⟩]]
private theorem primary0g30_ok : scanChunk primary false 35 33 primary0g30 = true := by decide +kernel
private def primary0g32 : List (List Window) := [
  [⟨12,92,2145,3640,31870598661,1,1⟩],
  [⟨12,92,2211,3640,33332189247,1,1⟩]]
private theorem primary0g32_ok : scanChunk primary false 37 35 primary0g32 = true := by decide +kernel
private def primary0g34 : List (List Window) := [
  [⟨13,92,2277,3640,34827035997,1,1⟩],
  [⟨13,92,2343,3640,36354977645,1,1⟩]]
private theorem primary0g34_ok : scanChunk primary false 39 37 primary0g34 = true := by decide +kernel
private def primary0g36 : List (List Window) := [
  [⟨13,13,2409,2409,20335826379,1,1⟩,⟨14,14,2409,2409,20473796643,1,1⟩,⟨15,15,2409,2409,20611759492,1,1⟩,⟨16,16,2409,2409,20749715075,1,1⟩,⟨17,17,2409,2409,20887663535,1,1⟩,⟨18,18,2409,2409,21025605012,1,1⟩,⟨19,19,2409,2409,21163539644,1,1⟩,⟨20,20,2409,2409,21301467562,1,1⟩,⟨21,21,2409,2409,21439388897,1,1⟩,⟨22,22,2409,2409,21577303775,1,1⟩,⟨23,23,2409,2409,21715212319,1,1⟩,⟨24,24,2409,2409,21853114648,1,1⟩,⟨25,25,2409,2409,21991010880,1,1⟩,⟨26,26,2409,2409,22128901129,1,1⟩,⟨27,27,2409,2409,22266785505,1,1⟩,⟨28,28,2409,2409,22404664118,1,1⟩,⟨29,29,2409,2409,22542537073,1,1⟩,⟨30,30,2409,2409,22680404473,1,1⟩,⟨31,31,2409,2409,22818266419,1,1⟩,⟨32,32,2409,2409,22956123008,1,1⟩,⟨33,33,2409,2409,23093974338,1,1⟩,⟨34,34,2409,2409,23231820502,1,1⟩,⟨35,35,2409,2409,23369661591,1,1⟩,⟨36,36,2409,2409,23507497694,1,1⟩,⟨37,37,2409,2409,23645328898,1,1⟩,⟨38,38,2409,2409,23783155289,1,1⟩,⟨39,39,2409,2409,23920976951,1,1⟩,⟨40,40,2409,2409,24058793963,1,1⟩,⟨41,41,2409,2409,24196606406,1,1⟩,⟨42,42,2409,2409,24334414357,1,1⟩,⟨43,43,2409,2409,24472217893,1,1⟩,⟨44,44,2409,2409,24610017086,1,1⟩,⟨45,45,2409,2409,24747812011,1,1⟩,⟨46,46,2409,2409,24885602737,1,1⟩,⟨47,47,2409,2409,25023389335,1,1⟩,⟨48,48,2409,2409,25161171871,1,1⟩,⟨49,49,2409,2409,25298950413,1,1⟩,⟨50,50,2409,2409,25436725025,1,1⟩,⟨51,51,2409,2409,25574495771,1,1⟩,⟨52,52,2409,2409,25712262712,1,1⟩,⟨53,53,2409,2409,25850025911,1,1⟩,⟨54,54,2409,2409,25987785425,1,1⟩,⟨55,55,2409,2409,26125541314,1,1⟩,⟨56,56,2409,2409,26263293635,1,1⟩,⟨57,57,2409,2409,26401042443,1,1⟩,⟨58,58,2409,2409,26538787793,1,1⟩,⟨59,59,2409,2409,26676529739,1,1⟩,⟨60,60,2409,2409,26814268333,1,1⟩,⟨61,61,2409,2409,26952003626,1,1⟩,⟨62,62,2440,2440,27083218582,1,1⟩,⟨63,63,2480,2480,27212199401,1,1⟩,⟨64,64,2520,2520,27340790166,1,1⟩,⟨65,65,2560,2560,27468986162,1,1⟩,⟨66,66,2600,2600,27596783374,1,1⟩,⟨67,67,2640,2640,27724178414,1,1⟩,⟨68,68,2680,2680,27851168470,1,1⟩,⟨69,69,2720,2720,27977751251,1,1⟩,⟨70,70,2760,2760,28103924940,1,1⟩,⟨71,71,2800,2800,28229688151,1,1⟩,⟨72,72,2840,2840,28355039891,1,1⟩,⟨73,73,2880,2880,28479979522,1,1⟩,⟨74,74,2920,2920,28604506732,1,1⟩,⟨75,75,2960,2960,28728621503,1,1⟩,⟨76,76,3000,3000,28852324088,1,1⟩,⟨77,77,3040,3040,28975614980,1,1⟩,⟨78,78,3080,3080,29098494896,1,1⟩,⟨79,79,3120,3120,29220964755,1,1⟩,⟨80,80,3160,3160,29343025655,1,1⟩,⟨81,81,3200,3200,29464678864,1,1⟩,⟨82,82,3240,3240,29585925797,1,1⟩,⟨83,83,3280,3280,29706768007,1,1⟩,⟨84,84,3320,3320,29827207166,1,1⟩,⟨85,85,3360,3360,29947245060,1,1⟩,⟨86,86,3400,3400,30066883575,1,1⟩,⟨87,87,3440,3440,30209478313,1,1⟩,⟨88,88,3480,3480,30504234392,1,1⟩,⟨89,89,3520,3520,30798959860,1,1⟩,⟨90,90,3560,3560,31093655587,1,1⟩,⟨91,91,3600,3600,31388322411,1,1⟩,⟨92,92,3640,3640,31682961138,1,1⟩]]
private theorem primary0g36_ok : scanChunk primary false 40 39 primary0g36 = true := by decide +kernel
private def primary0TailEnd : List (List Window) := []
private theorem primary0TailEnd_ok : scanI primary false 40 primary0TailEnd = true := by decide +kernel
private def primary0Tail36 : List (List Window) := primary0g36 ++ primary0TailEnd
private theorem primary0Tail36_ok : scanI primary false 39 primary0Tail36 = true :=
  scanJoin primary0g36_ok primary0TailEnd_ok
private def primary0Tail34 : List (List Window) := primary0g34 ++ primary0Tail36
private theorem primary0Tail34_ok : scanI primary false 37 primary0Tail34 = true :=
  scanJoin primary0g34_ok primary0Tail36_ok
private def primary0Tail32 : List (List Window) := primary0g32 ++ primary0Tail34
private theorem primary0Tail32_ok : scanI primary false 35 primary0Tail32 = true :=
  scanJoin primary0g32_ok primary0Tail34_ok
private def primary0Tail30 : List (List Window) := primary0g30 ++ primary0Tail32
private theorem primary0Tail30_ok : scanI primary false 33 primary0Tail30 = true :=
  scanJoin primary0g30_ok primary0Tail32_ok
private def primary0Tail28 : List (List Window) := primary0g28 ++ primary0Tail30
private theorem primary0Tail28_ok : scanI primary false 31 primary0Tail28 = true :=
  scanJoin primary0g28_ok primary0Tail30_ok
private def primary0Tail26 : List (List Window) := primary0g26 ++ primary0Tail28
private theorem primary0Tail26_ok : scanI primary false 29 primary0Tail26 = true :=
  scanJoin primary0g26_ok primary0Tail28_ok
private def primary0Tail24 : List (List Window) := primary0g24 ++ primary0Tail26
private theorem primary0Tail24_ok : scanI primary false 27 primary0Tail24 = true :=
  scanJoin primary0g24_ok primary0Tail26_ok
private def primary0Tail22 : List (List Window) := primary0g22 ++ primary0Tail24
private theorem primary0Tail22_ok : scanI primary false 25 primary0Tail22 = true :=
  scanJoin primary0g22_ok primary0Tail24_ok
private def primary0Tail20 : List (List Window) := primary0g20 ++ primary0Tail22
private theorem primary0Tail20_ok : scanI primary false 23 primary0Tail20 = true :=
  scanJoin primary0g20_ok primary0Tail22_ok
private def primary0Tail18 : List (List Window) := primary0g18 ++ primary0Tail20
private theorem primary0Tail18_ok : scanI primary false 21 primary0Tail18 = true :=
  scanJoin primary0g18_ok primary0Tail20_ok
private def primary0Tail16 : List (List Window) := primary0g16 ++ primary0Tail18
private theorem primary0Tail16_ok : scanI primary false 19 primary0Tail16 = true :=
  scanJoin primary0g16_ok primary0Tail18_ok
private def primary0Tail14 : List (List Window) := primary0g14 ++ primary0Tail16
private theorem primary0Tail14_ok : scanI primary false 17 primary0Tail14 = true :=
  scanJoin primary0g14_ok primary0Tail16_ok
private def primary0Tail12 : List (List Window) := primary0g12 ++ primary0Tail14
private theorem primary0Tail12_ok : scanI primary false 15 primary0Tail12 = true :=
  scanJoin primary0g12_ok primary0Tail14_ok
private def primary0Tail10 : List (List Window) := primary0g10 ++ primary0Tail12
private theorem primary0Tail10_ok : scanI primary false 13 primary0Tail10 = true :=
  scanJoin primary0g10_ok primary0Tail12_ok
private def primary0Tail8 : List (List Window) := primary0g8 ++ primary0Tail10
private theorem primary0Tail8_ok : scanI primary false 11 primary0Tail8 = true :=
  scanJoin primary0g8_ok primary0Tail10_ok
private def primary0Tail6 : List (List Window) := primary0g6 ++ primary0Tail8
private theorem primary0Tail6_ok : scanI primary false 9 primary0Tail6 = true :=
  scanJoin primary0g6_ok primary0Tail8_ok
private def primary0Tail4 : List (List Window) := primary0g4 ++ primary0Tail6
private theorem primary0Tail4_ok : scanI primary false 7 primary0Tail4 = true :=
  scanJoin primary0g4_ok primary0Tail6_ok
private def primary0Tail2 : List (List Window) := primary0g2 ++ primary0Tail4
private theorem primary0Tail2_ok : scanI primary false 5 primary0Tail2 = true :=
  scanJoin primary0g2_ok primary0Tail4_ok
private def primary0Tail0 : List (List Window) := primary0g0 ++ primary0Tail2
private theorem primary0Tail0_ok : scanI primary false 3 primary0Tail0 = true :=
  scanJoin primary0g0_ok primary0Tail2_ok
def primary0 : List (List Window) := primary0Tail0
private def primary1g0 : List (List Window) := [
  [⟨1,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩]]
private theorem primary1g0_ok : scanChunk primary true 5 3 primary1g0 = true := by decide +kernel
private def primary1g2 : List (List Window) := [
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩]]
private theorem primary1g2_ok : scanChunk primary true 7 5 primary1g2 = true := by decide +kernel
private def primary1g4 : List (List Window) := [
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩]]
private theorem primary1g4_ok : scanChunk primary true 9 7 primary1g4 = true := by decide +kernel
private def primary1g6 : List (List Window) := [
  [⟨3,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩]]
private theorem primary1g6_ok : scanChunk primary true 11 9 primary1g6 = true := by decide +kernel
private def primary1g8 : List (List Window) := [
  [⟨4,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩]]
private theorem primary1g8_ok : scanChunk primary true 13 11 primary1g8 = true := by decide +kernel
private def primary1g10 : List (List Window) := [
  [⟨5,46,0,0,0,0,0⟩],
  [⟨5,46,0,0,0,0,0⟩]]
private theorem primary1g10_ok : scanChunk primary true 15 13 primary1g10 = true := by decide +kernel
private def primary1g12 : List (List Window) := [
  [⟨5,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩]]
private theorem primary1g12_ok : scanChunk primary true 17 15 primary1g12 = true := by decide +kernel
private def primary1g14 : List (List Window) := [
  [⟨6,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩]]
private theorem primary1g14_ok : scanChunk primary true 19 17 primary1g14 = true := by decide +kernel
private def primary1g16 : List (List Window) := [
  [⟨7,46,0,0,0,0,0⟩]]
private theorem primary1g16_ok : scanChunk primary true 20 19 primary1g16 = true := by decide +kernel
private def primary1TailEnd : List (List Window) := []
private theorem primary1TailEnd_ok : scanI primary true 20 primary1TailEnd = true := by decide +kernel
private def primary1Tail16 : List (List Window) := primary1g16 ++ primary1TailEnd
private theorem primary1Tail16_ok : scanI primary true 19 primary1Tail16 = true :=
  scanJoin primary1g16_ok primary1TailEnd_ok
private def primary1Tail14 : List (List Window) := primary1g14 ++ primary1Tail16
private theorem primary1Tail14_ok : scanI primary true 17 primary1Tail14 = true :=
  scanJoin primary1g14_ok primary1Tail16_ok
private def primary1Tail12 : List (List Window) := primary1g12 ++ primary1Tail14
private theorem primary1Tail12_ok : scanI primary true 15 primary1Tail12 = true :=
  scanJoin primary1g12_ok primary1Tail14_ok
private def primary1Tail10 : List (List Window) := primary1g10 ++ primary1Tail12
private theorem primary1Tail10_ok : scanI primary true 13 primary1Tail10 = true :=
  scanJoin primary1g10_ok primary1Tail12_ok
private def primary1Tail8 : List (List Window) := primary1g8 ++ primary1Tail10
private theorem primary1Tail8_ok : scanI primary true 11 primary1Tail8 = true :=
  scanJoin primary1g8_ok primary1Tail10_ok
private def primary1Tail6 : List (List Window) := primary1g6 ++ primary1Tail8
private theorem primary1Tail6_ok : scanI primary true 9 primary1Tail6 = true :=
  scanJoin primary1g6_ok primary1Tail8_ok
private def primary1Tail4 : List (List Window) := primary1g4 ++ primary1Tail6
private theorem primary1Tail4_ok : scanI primary true 7 primary1Tail4 = true :=
  scanJoin primary1g4_ok primary1Tail6_ok
private def primary1Tail2 : List (List Window) := primary1g2 ++ primary1Tail4
private theorem primary1Tail2_ok : scanI primary true 5 primary1Tail2 = true :=
  scanJoin primary1g2_ok primary1Tail4_ok
private def primary1Tail0 : List (List Window) := primary1g0 ++ primary1Tail2
private theorem primary1Tail0_ok : scanI primary true 3 primary1Tail0 = true :=
  scanJoin primary1g0_ok primary1Tail2_ok
def primary1 : List (List Window) := primary1Tail0
theorem scan_primary : scans primary primary0 primary1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,primary0Tail0_ok⟩,primary1Tail0_ok⟩

private def backup0g0 : List (List Window) := [
  [⟨1,12,33,440,131230202,4,1⟩,⟨13,90,480,3560,558518532,1,1⟩],
  [⟨2,75,99,2960,858172574,4,1⟩,⟨76,90,3000,3560,789620931,1,1⟩]]
private theorem backup0g0_ok : scanChunk backup false 5 3 backup0g0 = true := by decide +kernel
private def backup0g2 : List (List Window) := [
  [⟨2,90,165,3560,1231801133,4,1⟩],
  [⟨2,90,231,3560,1538863340,4,1⟩]]
private theorem backup0g2_ok : scanChunk backup false 7 5 backup0g2 = true := by decide +kernel
private def backup0g4 : List (List Window) := [
  [⟨3,90,297,3560,1868228817,4,1⟩],
  [⟨3,90,363,3560,2223385198,4,1⟩]]
private theorem backup0g4_ok : scanChunk backup false 9 7 backup0g4 = true := by decide +kernel
private def backup0g6 : List (List Window) := [
  [⟨3,90,429,3560,2607205881,4,1⟩],
  [⟨4,90,495,3560,3022021183,4,1⟩]]
private theorem backup0g6_ok : scanChunk backup false 11 9 backup0g6 = true := by decide +kernel
private def backup0g8 : List (List Window) := [
  [⟨4,90,561,3560,3469690266,4,1⟩],
  [⟨4,90,627,3560,3951672611,4,1⟩]]
private theorem backup0g8_ok : scanChunk backup false 13 11 backup0g8 = true := by decide +kernel
private def backup0g10 : List (List Window) := [
  [⟨5,90,693,3560,4469095172,4,1⟩],
  [⟨5,90,759,3560,5022812330,4,1⟩]]
private theorem backup0g10_ok : scanChunk backup false 15 13 backup0g10 = true := by decide +kernel
private def backup0g12 : List (List Window) := [
  [⟨5,90,825,3560,5613457411,5,1⟩],
  [⟨6,90,891,3560,6241485684,5,1⟩]]
private theorem backup0g12_ok : scanChunk backup false 17 15 backup0g12 = true := by decide +kernel
private def backup0g14 : List (List Window) := [
  [⟨6,87,957,3440,6719343939,5,1⟩,⟨88,90,3480,3560,5784657810,1,1⟩],
  [⟨6,81,1023,3200,6976418148,5,1⟩,⟨82,90,3240,3560,6373924021,1,1⟩]]
private theorem backup0g14_ok : scanChunk backup false 19 17 backup0g14 = true := by decide +kernel
private def backup0g16 : List (List Window) := [
  [⟨7,81,1089,3200,7643346131,5,1⟩,⟨82,90,3240,3560,6995013992,1,1⟩],
  [⟨7,77,1155,3040,7992912885,5,1⟩,⟨78,90,3080,3560,7647954510,1,1⟩]]
private theorem backup0g16_ok : scanChunk backup false 21 19 backup0g16 = true := by decide +kernel
private def backup0g18 : List (List Window) := [
  [⟨7,73,1221,2880,8301313615,5,1⟩,⟨74,90,2920,3560,8332722301,1,1⟩],
  [⟨8,75,1287,2960,9203894737,5,1⟩,⟨76,90,3000,3560,9049253395,1,1⟩]]
private theorem backup0g18_ok : scanChunk backup false 23 21 backup0g18 = true := by decide +kernel
private def backup0g20 : List (List Window) := [
  [⟨8,72,1353,2840,9590998789,6,1⟩,⟨73,90,2880,3560,9797450521,1,1⟩],
  [⟨8,71,1419,2800,10199242228,6,1⟩,⟨72,90,2840,3560,10577188931,1,1⟩]]
private theorem backup0g20_ok : scanChunk backup false 25 23 backup0g20 = true := by decide +kernel
private def backup0g22 : List (List Window) := [
  [⟨9,76,1485,3000,11648904608,6,1⟩,⟨77,90,3040,3560,11388321017,1,1⟩],
  [⟨9,78,1551,3080,12791085519,7,1⟩,⟨79,90,3120,3560,12230679967,1,1⟩]]
private theorem backup0g22_ok : scanChunk backup false 27 25 backup0g22 = true := by decide +kernel
private def backup0g24 : List (List Window) := [
  [⟨9,77,1617,3040,13522237782,7,1⟩,⟨78,90,3080,3560,13104082663,1,1⟩],
  [⟨10,80,1683,3160,14963630781,8,1⟩,⟨81,90,3200,3560,14008331999,1,1⟩]]
private theorem backup0g24_ok : scanChunk backup false 29 27 backup0g24 = true := by decide +kernel
private def backup0g26 : List (List Window) := [
  [⟨10,76,1749,3000,15187394308,8,1⟩,⟨77,90,3040,3560,14943218724,1,1⟩],
  [⟨10,73,1815,2880,15534809733,9,1⟩,⟨74,90,2920,3560,15908522929,1,1⟩]]
private theorem backup0g26_ok : scanChunk backup false 31 29 backup0g26 = true := by decide +kernel
private def backup0g28 : List (List Window) := [
  [⟨11,72,1881,2840,16260596761,10,1⟩,⟨73,90,2880,3560,16904015229,1,1⟩],
  [⟨11,65,1947,2560,15585785217,10,1⟩,⟨66,90,2600,3560,18526288109,1,1⟩]]
private theorem backup0g28_ok : scanChunk backup false 33 31 backup0g28 = true := by decide +kernel
private def backup0g30 : List (List Window) := [
  [⟨11,56,2013,2200,14222921100,11,1⟩,⟨57,90,2240,3560,21489405247,1,1⟩],
  [⟨12,47,2079,2079,13531891071,12,1⟩,⟨48,90,2079,3560,23963767443,1,1⟩]]
private theorem backup0g30_ok : scanChunk backup false 35 33 backup0g30 = true := by decide +kernel
private def backup0g32 : List (List Window) := [
  [⟨12,17,2145,2145,10985142457,13,9⟩,⟨18,70,2145,2760,19677673048,14,1⟩,⟨71,90,2800,3560,22138436722,1,1⟩],
  [⟨12,12,2371,2371,11394335961,12,12⟩,⟨13,13,2291,2291,11368634602,14,14⟩,⟨14,14,2251,2251,11419895511,14,14⟩,⟨15,15,2221,2221,11491201799,14,14⟩,⟨16,16,2211,2211,11599989811,13,13⟩,⟨17,17,2211,2211,11726881202,12,12⟩,⟨18,18,2211,2211,11853551871,11,11⟩,⟨19,19,2211,2211,11980008818,11,11⟩,⟨20,20,2211,2211,12106258740,10,10⟩,⟨21,21,2211,2211,12232308048,10,10⟩,⟨22,22,2211,2211,12358162880,9,9⟩,⟨23,23,2211,2211,12483829118,9,9⟩,⟨24,24,2211,2211,12609312401,9,9⟩,⟨25,25,2211,2211,12734618136,8,8⟩,⟨26,26,2211,2211,12859751515,8,8⟩,⟨27,27,2211,2211,12984717521,1,1⟩,⟨28,28,2211,2211,13109520938,1,1⟩,⟨29,29,2211,2211,13234166368,1,1⟩,⟨30,30,2211,2211,13358658233,1,1⟩,⟨31,31,2211,2211,13483000787,1,1⟩,⟨32,32,2211,2211,13607198122,1,1⟩,⟨33,33,2211,2211,13731254179,1,1⟩,⟨34,34,2211,2211,13855172753,1,1⟩,⟨35,35,2211,2211,13978957501,1,1⟩,⟨36,36,2211,2211,14102611946,1,1⟩,⟨37,37,2211,2211,14226139486,1,1⟩,⟨38,38,2211,2211,14349543398,1,1⟩,⟨39,39,2211,2211,14472826845,1,1⟩,⟨40,40,2211,2211,14595992879,1,1⟩,⟨41,41,2211,2211,14719044448,1,1⟩,⟨42,42,2211,2211,14841984399,1,1⟩,⟨43,43,2211,2211,14964815483,1,1⟩,⟨44,44,2211,2211,15087540358,1,1⟩,⟨45,45,2211,2211,15210161595,1,1⟩,⟨46,46,2211,2211,15332681682,1,1⟩,⟨47,47,2211,2211,15455103023,1,1⟩,⟨48,48,2211,2211,15577427947,1,1⟩,⟨49,49,2211,2211,15699658707,1,1⟩,⟨50,50,2211,2211,15821797486,1,1⟩,⟨51,51,2211,2211,15943846398,1,1⟩,⟨52,52,2211,2211,16065807490,1,1⟩,⟨53,53,2211,2211,16187682748,1,1⟩,⟨54,54,2211,2211,16309474096,1,1⟩,⟨55,55,2211,2211,16431183400,1,1⟩,⟨56,56,2211,2211,16552812469,1,1⟩,⟨57,57,2240,2240,16693310220,1,1⟩,⟨58,58,2280,2280,16839827229,1,1⟩,⟨59,59,2320,2320,16985036570,1,1⟩,⟨60,60,2360,2360,17128973708,1,1⟩,⟨61,61,2400,2400,17271672497,1,1⟩,⟨62,62,2440,2440,17413165276,1,1⟩,⟨63,63,2480,2480,17553482969,1,1⟩,⟨64,64,2520,2520,17692655167,1,1⟩,⟨65,65,2560,2560,17830710216,1,1⟩,⟨66,66,2600,2600,17967675280,1,1⟩,⟨67,67,2640,2640,18103576421,1,1⟩,⟨68,68,2680,2680,18238438654,1,1⟩,⟨69,69,2720,2720,18372286008,1,1⟩,⟨70,70,2760,2760,18505141582,1,1⟩,⟨71,71,2800,2800,18637027594,1,1⟩,⟨72,72,2840,2840,18767965429,1,1⟩,⟨73,73,2880,2880,18897975681,1,1⟩,⟨74,74,2920,2920,19027078198,1,1⟩,⟨75,75,2960,2960,19155292113,1,1⟩,⟨76,76,3000,3000,19282635889,1,1⟩,⟨77,77,3040,3040,19409127343,1,1⟩,⟨78,78,3080,3080,19534783684,1,1⟩,⟨79,79,3120,3120,19659621539,1,1⟩,⟨80,80,3160,3160,19807551152,1,1⟩,⟨81,81,3200,3200,20056697145,1,1⟩,⟨82,82,3240,3240,20305829388,1,1⟩,⟨83,83,3280,3280,20554948383,1,1⟩,⟨84,84,3320,3320,20804054605,1,1⟩,⟨85,85,3360,3360,21053148508,1,1⟩,⟨86,86,3400,3400,21302230524,1,1⟩,⟨87,87,3440,3440,21551301065,1,1⟩,⟨88,88,3480,3480,21800360524,1,1⟩,⟨89,89,3520,3520,22049409277,9,9⟩,⟨90,90,3560,3560,22298447682,10,10⟩]]
private theorem backup0g32_ok : scanChunk backup false 37 35 backup0g32 = true := by decide +kernel
private def backup0TailEnd : List (List Window) := []
private theorem backup0TailEnd_ok : scanI backup false 37 backup0TailEnd = true := by decide +kernel
private def backup0Tail32 : List (List Window) := backup0g32 ++ backup0TailEnd
private theorem backup0Tail32_ok : scanI backup false 35 backup0Tail32 = true :=
  scanJoin backup0g32_ok backup0TailEnd_ok
private def backup0Tail30 : List (List Window) := backup0g30 ++ backup0Tail32
private theorem backup0Tail30_ok : scanI backup false 33 backup0Tail30 = true :=
  scanJoin backup0g30_ok backup0Tail32_ok
private def backup0Tail28 : List (List Window) := backup0g28 ++ backup0Tail30
private theorem backup0Tail28_ok : scanI backup false 31 backup0Tail28 = true :=
  scanJoin backup0g28_ok backup0Tail30_ok
private def backup0Tail26 : List (List Window) := backup0g26 ++ backup0Tail28
private theorem backup0Tail26_ok : scanI backup false 29 backup0Tail26 = true :=
  scanJoin backup0g26_ok backup0Tail28_ok
private def backup0Tail24 : List (List Window) := backup0g24 ++ backup0Tail26
private theorem backup0Tail24_ok : scanI backup false 27 backup0Tail24 = true :=
  scanJoin backup0g24_ok backup0Tail26_ok
private def backup0Tail22 : List (List Window) := backup0g22 ++ backup0Tail24
private theorem backup0Tail22_ok : scanI backup false 25 backup0Tail22 = true :=
  scanJoin backup0g22_ok backup0Tail24_ok
private def backup0Tail20 : List (List Window) := backup0g20 ++ backup0Tail22
private theorem backup0Tail20_ok : scanI backup false 23 backup0Tail20 = true :=
  scanJoin backup0g20_ok backup0Tail22_ok
private def backup0Tail18 : List (List Window) := backup0g18 ++ backup0Tail20
private theorem backup0Tail18_ok : scanI backup false 21 backup0Tail18 = true :=
  scanJoin backup0g18_ok backup0Tail20_ok
private def backup0Tail16 : List (List Window) := backup0g16 ++ backup0Tail18
private theorem backup0Tail16_ok : scanI backup false 19 backup0Tail16 = true :=
  scanJoin backup0g16_ok backup0Tail18_ok
private def backup0Tail14 : List (List Window) := backup0g14 ++ backup0Tail16
private theorem backup0Tail14_ok : scanI backup false 17 backup0Tail14 = true :=
  scanJoin backup0g14_ok backup0Tail16_ok
private def backup0Tail12 : List (List Window) := backup0g12 ++ backup0Tail14
private theorem backup0Tail12_ok : scanI backup false 15 backup0Tail12 = true :=
  scanJoin backup0g12_ok backup0Tail14_ok
private def backup0Tail10 : List (List Window) := backup0g10 ++ backup0Tail12
private theorem backup0Tail10_ok : scanI backup false 13 backup0Tail10 = true :=
  scanJoin backup0g10_ok backup0Tail12_ok
private def backup0Tail8 : List (List Window) := backup0g8 ++ backup0Tail10
private theorem backup0Tail8_ok : scanI backup false 11 backup0Tail8 = true :=
  scanJoin backup0g8_ok backup0Tail10_ok
private def backup0Tail6 : List (List Window) := backup0g6 ++ backup0Tail8
private theorem backup0Tail6_ok : scanI backup false 9 backup0Tail6 = true :=
  scanJoin backup0g6_ok backup0Tail8_ok
private def backup0Tail4 : List (List Window) := backup0g4 ++ backup0Tail6
private theorem backup0Tail4_ok : scanI backup false 7 backup0Tail4 = true :=
  scanJoin backup0g4_ok backup0Tail6_ok
private def backup0Tail2 : List (List Window) := backup0g2 ++ backup0Tail4
private theorem backup0Tail2_ok : scanI backup false 5 backup0Tail2 = true :=
  scanJoin backup0g2_ok backup0Tail4_ok
private def backup0Tail0 : List (List Window) := backup0g0 ++ backup0Tail2
private theorem backup0Tail0_ok : scanI backup false 3 backup0Tail0 = true :=
  scanJoin backup0g0_ok backup0Tail2_ok
def backup0 : List (List Window) := backup0Tail0
private def backup1g0 : List (List Window) := [
  [⟨1,45,0,0,0,0,0⟩],
  [⟨2,45,0,0,0,0,0⟩]]
private theorem backup1g0_ok : scanChunk backup true 5 3 backup1g0 = true := by decide +kernel
private def backup1g2 : List (List Window) := [
  [⟨2,45,0,0,0,0,0⟩],
  [⟨2,45,0,0,0,0,0⟩]]
private theorem backup1g2_ok : scanChunk backup true 7 5 backup1g2 = true := by decide +kernel
private def backup1g4 : List (List Window) := [
  [⟨3,45,0,0,0,0,0⟩],
  [⟨3,45,0,0,0,0,0⟩]]
private theorem backup1g4_ok : scanChunk backup true 9 7 backup1g4 = true := by decide +kernel
private def backup1g6 : List (List Window) := [
  [⟨3,45,0,0,0,0,0⟩],
  [⟨4,45,0,0,0,0,0⟩]]
private theorem backup1g6_ok : scanChunk backup true 11 9 backup1g6 = true := by decide +kernel
private def backup1g8 : List (List Window) := [
  [⟨4,45,0,0,0,0,0⟩],
  [⟨4,45,0,0,0,0,0⟩]]
private theorem backup1g8_ok : scanChunk backup true 13 11 backup1g8 = true := by decide +kernel
private def backup1g10 : List (List Window) := [
  [⟨5,45,0,0,0,0,0⟩],
  [⟨5,45,0,0,0,0,0⟩]]
private theorem backup1g10_ok : scanChunk backup true 15 13 backup1g10 = true := by decide +kernel
private def backup1g12 : List (List Window) := [
  [⟨5,45,0,0,0,0,0⟩],
  [⟨6,45,891,1760,2864846937,4,1⟩]]
private theorem backup1g12_ok : scanChunk backup true 17 15 backup1g12 = true := by decide +kernel
private def backup1g14 : List (List Window) := [
  [⟨6,45,957,1760,3124134828,1,1⟩],
  [⟨6,6,0,0,0,0,0⟩,⟨7,7,0,0,0,0,0⟩,⟨8,8,0,0,0,0,0⟩,⟨9,9,0,0,0,0,0⟩,⟨10,10,0,0,0,0,0⟩,⟨11,11,0,0,0,0,0⟩,⟨12,12,0,0,0,0,0⟩,⟨13,13,0,0,0,0,0⟩,⟨14,14,0,0,0,0,0⟩,⟨15,15,0,0,0,0,0⟩,⟨16,16,0,0,0,0,0⟩,⟨17,17,0,0,0,0,0⟩,⟨18,18,0,0,0,0,0⟩,⟨19,19,0,0,0,0,0⟩,⟨20,20,0,0,0,0,0⟩,⟨21,21,0,0,0,0,0⟩,⟨22,22,0,0,0,0,0⟩,⟨23,23,0,0,0,0,0⟩,⟨24,24,0,0,0,0,0⟩,⟨25,25,0,0,0,0,0⟩,⟨26,26,0,0,0,0,0⟩,⟨27,27,0,0,0,0,0⟩,⟨28,28,0,0,0,0,0⟩,⟨29,29,0,0,0,0,0⟩,⟨30,30,0,0,0,0,0⟩,⟨31,31,0,0,0,0,0⟩,⟨32,32,0,0,0,0,0⟩,⟨33,33,0,0,0,0,0⟩,⟨34,34,0,0,0,0,0⟩,⟨35,35,0,0,0,0,0⟩,⟨36,36,1400,1400,2474498865,1,1⟩,⟨37,37,1440,1440,2486664044,1,1⟩,⟨38,38,1480,1480,2517151620,1,1⟩,⟨39,39,1520,1520,2563407214,1,1⟩,⟨40,40,1560,1560,2609561083,1,1⟩,⟨41,41,1600,1600,2655618531,1,1⟩,⟨42,42,1640,1640,2701584489,1,1⟩,⟨43,43,1680,1680,2747463549,1,1⟩,⟨44,44,1720,1720,2793259993,1,1⟩,⟨45,45,1760,1760,2838977820,1,1⟩]]
private theorem backup1g14_ok : scanChunk backup true 19 17 backup1g14 = true := by decide +kernel
private def backup1TailEnd : List (List Window) := []
private theorem backup1TailEnd_ok : scanI backup true 19 backup1TailEnd = true := by decide +kernel
private def backup1Tail14 : List (List Window) := backup1g14 ++ backup1TailEnd
private theorem backup1Tail14_ok : scanI backup true 17 backup1Tail14 = true :=
  scanJoin backup1g14_ok backup1TailEnd_ok
private def backup1Tail12 : List (List Window) := backup1g12 ++ backup1Tail14
private theorem backup1Tail12_ok : scanI backup true 15 backup1Tail12 = true :=
  scanJoin backup1g12_ok backup1Tail14_ok
private def backup1Tail10 : List (List Window) := backup1g10 ++ backup1Tail12
private theorem backup1Tail10_ok : scanI backup true 13 backup1Tail10 = true :=
  scanJoin backup1g10_ok backup1Tail12_ok
private def backup1Tail8 : List (List Window) := backup1g8 ++ backup1Tail10
private theorem backup1Tail8_ok : scanI backup true 11 backup1Tail8 = true :=
  scanJoin backup1g8_ok backup1Tail10_ok
private def backup1Tail6 : List (List Window) := backup1g6 ++ backup1Tail8
private theorem backup1Tail6_ok : scanI backup true 9 backup1Tail6 = true :=
  scanJoin backup1g6_ok backup1Tail8_ok
private def backup1Tail4 : List (List Window) := backup1g4 ++ backup1Tail6
private theorem backup1Tail4_ok : scanI backup true 7 backup1Tail4 = true :=
  scanJoin backup1g4_ok backup1Tail6_ok
private def backup1Tail2 : List (List Window) := backup1g2 ++ backup1Tail4
private theorem backup1Tail2_ok : scanI backup true 5 backup1Tail2 = true :=
  scanJoin backup1g2_ok backup1Tail4_ok
private def backup1Tail0 : List (List Window) := backup1g0 ++ backup1Tail2
private theorem backup1Tail0_ok : scanI backup true 3 backup1Tail0 = true :=
  scanJoin backup1g0_ok backup1Tail2_ok
def backup1 : List (List Window) := backup1Tail0
theorem scan_backup : scans backup backup0 backup1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,backup0Tail0_ok⟩,backup1Tail0_ok⟩

private def corner0g0 : List (List Window) := [
  [⟨1,1,33,33,53569699,1,1⟩,⟨2,2,40,40,54376046,1,1⟩,⟨3,3,80,80,67931331,1,1⟩,⟨4,4,120,120,81951943,1,1⟩,⟨5,5,160,160,93904492,1,1⟩,⟨6,6,200,200,104501022,1,1⟩,⟨7,7,240,240,114119899,1,1⟩,⟨8,8,280,280,122990716,1,1⟩,⟨9,9,320,320,131265223,1,1⟩,⟨10,10,360,360,139049915,1,1⟩,⟨11,11,400,400,146422937,1,1⟩,⟨12,12,440,440,153443643,1,1⟩,⟨13,13,480,480,160158372,1,1⟩,⟨14,14,520,520,166604124,1,1⟩,⟨15,15,560,560,172810999,1,1⟩,⟨16,16,600,600,178803877,1,1⟩,⟨17,17,640,640,184603599,1,1⟩,⟨18,18,680,680,190227834,1,1⟩,⟨19,19,720,720,195691712,1,1⟩,⟨20,20,760,760,201008311,1,1⟩,⟨21,21,800,800,206189024,1,1⟩,⟨22,22,840,840,211243848,1,1⟩,⟨23,23,880,880,216181615,1,1⟩,⟨24,24,920,920,221010171,1,1⟩,⟨25,25,960,960,225736523,1,1⟩,⟨26,26,1000,1000,230366963,1,1⟩,⟨27,27,1040,1040,234907163,1,1⟩,⟨28,28,1080,1080,239362256,1,1⟩,⟨29,29,1120,1120,243736912,1,1⟩,⟨30,30,1160,1160,248035384,1,1⟩,⟨31,31,1200,1200,252261569,1,1⟩,⟨32,32,1240,1240,256419039,1,1⟩,⟨33,33,1280,1280,260511086,1,1⟩,⟨34,34,1320,1320,264540745,1,1⟩,⟨35,35,1360,1360,268510825,1,1⟩,⟨36,36,1400,1400,272423930,1,1⟩,⟨37,37,1440,1440,276282482,1,1⟩,⟨38,38,1480,1480,280088735,1,1⟩,⟨39,39,1520,1520,283844793,1,1⟩,⟨40,40,1560,1560,287552623,1,1⟩,⟨41,41,1600,1600,291214068,1,1⟩,⟨42,42,1640,1640,294830854,1,1⟩,⟨43,43,1680,1680,298404608,1,1⟩,⟨44,44,1720,1720,301936855,1,1⟩,⟨45,45,1760,1760,305429037,1,1⟩,⟨46,46,1800,1800,308882512,1,1⟩,⟨47,47,1840,1840,312298564,1,1⟩,⟨48,48,1880,1880,315678408,1,1⟩,⟨49,49,1920,1920,319023196,1,1⟩,⟨50,50,1960,1960,322334018,1,1⟩,⟨51,51,2000,2000,325611910,1,1⟩,⟨52,52,2040,2040,328857857,1,1⟩,⟨53,53,2080,2080,332072796,1,1⟩,⟨54,54,2120,2120,335257620,1,1⟩,⟨55,55,2160,2160,338413177,1,1⟩,⟨56,56,2200,2200,341540280,1,1⟩,⟨57,57,2240,2240,344639703,1,1⟩,⟨58,58,2280,2280,347712186,1,1⟩,⟨59,59,2320,2320,350758437,1,1⟩,⟨60,60,2360,2360,353779133,1,1⟩,⟨61,61,2400,2400,356774925,1,1⟩,⟨62,62,2440,2440,359746433,1,1⟩,⟨63,63,2480,2480,362694256,1,1⟩,⟨64,64,2520,2520,365618965,1,1⟩,⟨65,65,2560,2560,368521111,1,1⟩,⟨66,66,2600,2600,371401223,1,1⟩,⟨67,67,2640,2640,374259810,1,1⟩,⟨68,68,2680,2680,377097360,1,1⟩,⟨69,69,2720,2720,379914347,1,1⟩,⟨70,70,2760,2760,382711223,1,1⟩,⟨71,71,2800,2800,385488426,1,1⟩,⟨72,72,2840,2840,388246379,1,1⟩,⟨73,73,2880,2880,390985489,1,1⟩,⟨74,74,2920,2920,393706149,1,1⟩,⟨75,75,2960,2960,396408739,1,1⟩,⟨76,76,3000,3000,399093626,1,1⟩,⟨77,77,3040,3040,401761165,1,1⟩,⟨78,78,3080,3080,404411700,1,1⟩,⟨79,79,3120,3120,407045562,1,1⟩,⟨80,80,3160,3160,409663073,1,1⟩,⟨81,81,3200,3200,412264545,1,1⟩,⟨82,82,3240,3240,414850279,1,1⟩,⟨83,83,3280,3280,417420568,1,1⟩],
  [⟨2,2,99,99,126214400,1,1⟩,⟨3,3,99,99,129825222,1,1⟩,⟨4,4,120,120,129622443,1,1⟩,⟨5,5,160,160,135616686,1,1⟩,⟨6,6,200,200,150013124,1,1⟩,⟨7,7,240,240,163157519,1,1⟩,⟨8,8,280,280,175331688,1,1⟩,⟨9,9,320,320,186725500,1,1⟩,⟨10,10,360,360,197474076,1,1⟩,⟨11,11,400,400,207677624,1,1⟩,⟨12,12,440,440,217412894,1,1⟩,⟨13,13,480,480,226740214,1,1⟩,⟨14,14,520,520,235708016,1,1⟩,⟨15,15,560,560,244355888,1,1⟩,⟨16,16,600,600,252716674,1,1⟩,⟨17,17,640,640,260817986,1,1⟩,⟨18,18,680,680,268683294,1,1⟩,⟨19,19,720,720,276332751,1,1⟩,⟨20,20,760,760,283783814,1,1⟩,⟨21,21,800,800,291051720,1,1⟩,⟨22,22,840,840,298149863,1,1⟩,⟨23,23,880,880,305090092,1,1⟩,⟨24,24,920,920,311882950,1,1⟩,⟨25,25,960,960,318537864,1,1⟩,⟨26,26,1000,1000,325063308,1,1⟩,⟨27,27,1040,1040,331466928,1,1⟩,⟨28,28,1080,1080,337755652,1,1⟩,⟨29,29,1120,1120,343935784,1,1⟩,⟨30,30,1160,1160,350013075,1,1⟩,⟨31,31,1200,1200,355992794,1,1⟩,⟨32,32,1240,1240,361879775,1,1⟩,⟨33,33,1280,1280,367678475,1,1⟩,⟨34,34,1320,1320,373393006,1,1⟩,⟨35,35,1360,1360,379027175,1,1⟩,⟨36,36,1400,1400,384584514,1,1⟩,⟨37,37,1440,1440,390068306,1,1⟩,⟨38,38,1480,1480,395481612,1,1⟩,⟨39,39,1520,1520,400827287,1,1⟩,⟨40,40,1560,1560,406108002,1,1⟩,⟨41,41,1600,1600,411326259,1,1⟩,⟨42,42,1640,1640,416484405,1,1⟩,⟨43,43,1680,1680,421584647,1,1⟩,⟨44,44,1720,1720,426629062,1,1⟩,⟨45,45,1760,1760,431619606,1,1⟩,⟨46,46,1800,1800,436558128,1,1⟩,⟨47,47,1840,1840,441446373,1,1⟩,⟨48,48,1880,1880,446285993,1,1⟩,⟨49,49,1920,1920,451078554,1,1⟩,⟨50,50,1960,1960,455825540,1,1⟩,⟨51,51,2000,2000,460528360,1,1⟩,⟨52,52,2040,2040,465188354,1,1⟩,⟨53,53,2080,2080,469806796,1,1⟩,⟨54,54,2120,2120,474384899,1,1⟩,⟨55,55,2160,2160,478923821,1,1⟩,⟨56,56,2200,2200,483424665,1,1⟩,⟨57,57,2240,2240,487888485,1,1⟩,⟨58,58,2280,2280,492316288,1,1⟩,⟨59,59,2320,2320,496709037,1,1⟩,⟨60,60,2360,2360,501067654,1,1⟩,⟨61,61,2400,2400,505393022,1,1⟩,⟨62,62,2440,2440,509685988,1,1⟩,⟨63,63,2480,2480,513947364,1,1⟩,⟨64,64,2520,2520,518177929,1,1⟩,⟨65,65,2560,2560,522378431,1,1⟩,⟨66,66,2600,2600,526549591,1,1⟩,⟨67,67,2640,2640,530692099,1,1⟩,⟨68,68,2680,2680,534806622,1,1⟩,⟨69,69,2720,2720,538893801,1,1⟩,⟨70,70,2760,2760,542954253,1,1⟩,⟨71,71,2800,2800,546988574,1,1⟩,⟨72,72,2840,2840,550997337,1,1⟩,⟨73,73,2880,2880,554981097,1,1⟩,⟨74,74,2920,2920,558940387,1,1⟩,⟨75,75,2960,2960,562875725,1,1⟩,⟨76,76,3000,3000,566787608,1,1⟩,⟨77,77,3040,3040,570676521,1,1⟩,⟨78,78,3080,3080,574542928,1,1⟩,⟨79,79,3120,3120,578387282,1,1⟩,⟨80,80,3160,3160,582210018,1,1⟩,⟨81,81,3200,3200,586011561,1,1⟩,⟨82,82,3240,3240,589792321,1,1⟩,⟨83,83,3280,3280,593552693,1,1⟩]]
private theorem corner0g0_ok : scanChunk corner false 5 3 corner0g0 = true := by decide +kernel
private def corner0g2 : List (List Window) := [
  [⟨2,2,165,165,201464786,1,1⟩,⟨3,3,165,165,206226219,1,1⟩,⟨4,4,165,165,210883867,1,1⟩,⟨5,5,165,165,215444461,1,1⟩,⟨6,6,200,200,213296629,1,1⟩,⟨7,7,240,240,213297787,1,1⟩,⟨8,8,280,280,228758123,1,1⟩,⟨9,9,320,320,243271472,1,1⟩,⟨10,10,360,360,256998320,1,1⟩,⟨11,11,400,400,270058625,1,1⟩,⟨12,12,440,440,282544833,1,1⟩,⟨13,13,480,480,294529967,1,1⟩,⟨14,14,520,520,306072896,1,1⟩,⟨15,15,560,560,317221895,1,1⟩,⟨16,16,600,600,328017135,1,1⟩,⟨17,17,640,640,338492465,1,1⟩,⟨18,18,680,680,348676717,1,1⟩,⟨19,19,720,720,358594695,1,1⟩,⟨20,20,760,760,368267911,1,1⟩,⟨21,21,800,800,377715171,1,1⟩,⟨22,22,840,840,386953025,1,1⟩,⟨23,23,880,880,395996129,1,1⟩,⟨24,24,920,920,404857533,1,1⟩,⟨25,25,960,960,413548917,1,1⟩,⟨26,26,1000,1000,422080784,1,1⟩,⟨27,27,1040,1040,430462621,1,1⟩,⟨28,28,1080,1080,438703025,1,1⟩,⟨29,29,1120,1120,446809823,1,1⟩,⟨30,30,1160,1160,454790158,1,1⟩,⟨31,31,1200,1200,462650577,1,1⟩,⟨32,32,1240,1240,470397089,1,1⟩,⟨33,33,1280,1280,478035232,1,1⟩,⟨34,34,1320,1320,485570121,1,1⟩,⟨35,35,1360,1360,493006490,1,1⟩,⟨36,36,1400,1400,500348731,1,1⟩,⟨37,37,1440,1440,507600929,1,1⟩,⟨38,38,1480,1480,514766890,1,1⟩,⟨39,39,1520,1520,521850167,1,1⟩,⟨40,40,1560,1560,528854081,1,1⟩,⟨41,41,1600,1600,535781745,1,1⟩,⟨42,42,1640,1640,542636080,1,1⟩,⟨43,43,1680,1680,549419829,1,1⟩,⟨44,44,1720,1720,556135577,1,1⟩,⟨45,45,1760,1760,562785757,1,1⟩,⟨46,46,1800,1800,569372666,1,1⟩,⟨47,47,1840,1840,575898477,1,1⟩,⟨48,48,1880,1880,582365242,1,1⟩,⟨49,49,1920,1920,588774908,1,1⟩,⟨50,50,1960,1960,595129319,1,1⟩,⟨51,51,2000,2000,601430226,1,1⟩,⟨52,52,2040,2040,607679295,1,1⟩,⟨53,53,2080,2080,613878108,1,1⟩,⟨54,54,2120,2120,620028172,1,1⟩,⟨55,55,2160,2160,626130923,1,1⟩,⟨56,56,2200,2200,632187733,1,1⟩,⟨57,57,2240,2240,638199909,1,1⟩,⟨58,58,2280,2280,644168701,1,1⟩,⟨59,59,2320,2320,650095304,1,1⟩,⟨60,60,2360,2360,655980861,1,1⟩,⟨61,61,2400,2400,661826467,1,1⟩,⟨62,62,2440,2440,667633172,1,1⟩,⟨63,63,2480,2480,673401982,1,1⟩,⟨64,64,2520,2520,679133863,1,1⟩,⟨65,65,2560,2560,684829742,1,1⟩,⟨66,66,2600,2600,690490510,1,1⟩,⟨67,67,2640,2640,696117023,1,1⟩,⟨68,68,2680,2680,701710106,1,1⟩,⟨69,69,2720,2720,707270551,1,1⟩,⟨70,70,2760,2760,712799123,1,1⟩,⟨71,71,2800,2800,718296557,1,1⟩,⟨72,72,2840,2840,723763563,1,1⟩,⟨73,73,2880,2880,729200826,1,1⟩,⟨74,74,2920,2920,734609005,1,1⟩,⟨75,75,2960,2960,739988739,1,1⟩,⟨76,76,3000,3000,745340643,1,1⟩,⟨77,77,3040,3040,750665312,1,1⟩,⟨78,78,3080,3080,755963323,1,1⟩,⟨79,79,3120,3120,761235231,1,1⟩,⟨80,80,3160,3160,766481576,1,1⟩,⟨81,81,3200,3200,771702878,1,1⟩,⟨82,82,3240,3240,776899643,1,1⟩,⟨83,83,3280,3280,782072360,1,1⟩],
  [⟨2,2,231,231,284177673,1,1⟩,⟨3,3,231,231,289939182,1,1⟩,⟨4,4,231,231,295597093,1,1⟩,⟨5,5,231,231,301157243,1,1⟩,⟨6,6,231,231,306624952,1,1⟩,⟨7,7,240,240,310067832,1,1⟩,⟨8,8,280,280,307411772,1,1⟩,⟨9,9,320,320,305477466,1,1⟩,⟨10,10,360,360,317860216,1,1⟩,⟨11,11,400,400,333836916,1,1⟩,⟨12,12,440,440,349145132,1,1⟩,⟨13,13,480,480,363869246,1,1⟩,⟨14,14,520,520,378077506,1,1⟩,⟨15,15,560,560,391826033,1,1⟩,⟨16,16,600,600,405161631,1,1⟩,⟨17,17,640,640,418123812,1,1⟩,⟨18,18,680,680,430746288,1,1⟩,⟨19,19,720,720,443058094,1,1⟩,⟨20,20,760,760,455084445,1,1⟩,⟨21,21,800,800,466847402,1,1⟩,⟨22,22,840,840,478366397,1,1⟩,⟨23,23,880,880,489658646,1,1⟩,⟨24,24,920,920,500739490,1,1⟩,⟨25,25,960,960,511622666,1,1⟩,⟨26,26,1000,1000,522320529,1,1⟩,⟨27,27,1040,1040,532844241,1,1⟩,⟨28,28,1080,1080,543203923,1,1⟩,⟨29,29,1120,1120,553408789,1,1⟩,⟨30,30,1160,1160,563467248,1,1⟩,⟨31,31,1200,1200,573387007,1,1⟩,⟨32,32,1240,1240,583175144,1,1⟩,⟨33,33,1280,1280,592838176,1,1⟩,⟨34,34,1320,1320,602382126,1,1⟩,⟨35,35,1360,1360,611812566,1,1⟩,⟨36,36,1400,1400,621134667,1,1⟩,⟨37,37,1440,1440,630353234,1,1⟩,⟨38,38,1480,1480,639472746,1,1⟩,⟨39,39,1520,1520,648497381,1,1⟩,⟨40,40,1560,1560,657431047,1,1⟩,⟨41,41,1600,1600,666277402,1,1⟩,⟨42,42,1640,1640,675039880,1,1⟩,⟨43,43,1680,1680,683721705,1,1⟩,⟨44,44,1720,1720,692325912,1,1⟩,⟨45,45,1760,1760,700855359,1,1⟩,⟨46,46,1800,1800,709312743,1,1⟩,⟨47,47,1840,1840,717700611,1,1⟩,⟨48,48,1880,1880,726021374,1,1⟩,⟨49,49,1920,1920,734277312,1,1⟩,⟨50,50,1960,1960,742470588,1,1⟩,⟨51,51,2000,2000,750603254,1,1⟩,⟨52,52,2040,2040,758677259,1,1⟩,⟨53,53,2080,2080,766694456,1,1⟩,⟨54,54,2120,2120,774656610,1,1⟩,⟨55,55,2160,2160,782565399,1,1⟩,⟨56,56,2200,2200,790422426,1,1⟩,⟨57,57,2240,2240,798229220,1,1⟩,⟨58,58,2280,2280,805987240,1,1⟩,⟨59,59,2320,2320,813697881,1,1⟩,⟨60,60,2360,2360,821362478,1,1⟩,⟨61,61,2400,2400,828982308,1,1⟩,⟨62,62,2440,2440,836558594,1,1⟩,⟨63,63,2480,2480,844092508,1,1⟩,⟨64,64,2520,2520,851585175,1,1⟩,⟨65,65,2560,2560,859037674,1,1⟩,⟨66,66,2600,2600,866451043,1,1⟩,⟨67,67,2640,2640,873826276,1,1⟩,⟨68,68,2680,2680,881164332,1,1⟩,⟨69,69,2720,2720,888466131,1,1⟩,⟨70,70,2760,2760,895732560,1,1⟩,⟨71,71,2800,2800,902964474,1,1⟩,⟨72,72,2840,2840,910162694,1,1⟩,⟨73,73,2880,2880,917328015,1,1⟩,⟨74,74,2920,2920,924461200,1,1⟩,⟨75,75,2960,2960,931562989,1,1⟩,⟨76,76,3000,3000,938634093,1,1⟩,⟨77,77,3040,3040,945675202,1,1⟩,⟨78,78,3080,3080,952686980,1,1⟩,⟨79,79,3120,3120,959670070,1,1⟩,⟨80,80,3160,3160,966625094,1,1⟩,⟨81,81,3200,3200,973552653,1,1⟩,⟨82,82,3240,3240,980453330,1,1⟩,⟨83,83,3280,3280,987327688,1,1⟩]]
private theorem corner0g2_ok : scanChunk corner false 7 5 corner0g2 = true := by decide +kernel
private def corner0g4 : List (List Window) := [
  [⟨3,3,297,297,381277097,1,1⟩,⟨4,4,297,297,387887632,1,1⟩,⟨5,5,297,297,394403514,1,1⟩,⟨6,6,297,297,400829357,1,1⟩,⟨7,7,297,297,407169425,1,1⟩,⟨8,8,297,297,413427664,1,1⟩,⟨9,9,320,320,414480985,1,1⟩,⟨10,10,360,360,412305096,1,1⟩,⟨11,11,400,400,410676959,1,1⟩,⟨12,12,440,440,417372946,1,1⟩,⟨13,13,480,480,434948262,1,1⟩,⟨14,14,520,520,451944217,1,1⟩,⟨15,15,560,560,468423880,1,1⟩,⟨16,16,600,600,484439943,1,1⟩,⟨17,17,640,640,500036954,1,1⟩,⟨18,18,680,680,515252971,1,1⟩,⟨19,19,720,720,530120800,1,1⟩,⟨20,20,760,760,544668957,1,1⟩,⟨21,21,800,800,558922404,1,1⟩,⟨22,22,840,840,572903138,1,1⟩,⟨23,23,880,880,586630657,1,1⟩,⟨24,24,920,920,600122338,1,1⟩,⟨25,25,960,960,613393743,1,1⟩,⟨26,26,1000,1000,626458873,1,1⟩,⟨27,27,1040,1040,639330372,1,1⟩,⟨28,28,1080,1080,652019709,1,1⟩,⟨29,29,1120,1120,664537319,1,1⟩,⟨30,30,1160,1160,676892728,1,1⟩,⟨31,31,1200,1200,689094663,1,1⟩,⟨32,32,1240,1240,701151135,1,1⟩,⟨33,33,1280,1280,713069523,1,1⟩,⟨34,34,1320,1320,724856638,1,1⟩,⟨35,35,1360,1360,736518782,1,1⟩,⟨36,36,1400,1400,748061802,1,1⟩,⟨37,37,1440,1440,759491128,1,1⟩,⟨38,38,1480,1480,770811817,1,1⟩,⟨39,39,1520,1520,782028588,1,1⟩,⟨40,40,1560,1560,793145849,1,1⟩,⟨41,41,1600,1600,804167728,1,1⟩,⟨42,42,1640,1640,815098093,1,1⟩,⟨43,43,1680,1680,825940579,1,1⟩,⟨44,44,1720,1720,836698601,1,1⟩,⟨45,45,1760,1760,847375377,1,1⟩,⟨46,46,1800,1800,857973939,1,1⟩,⟨47,47,1840,1840,868497151,1,1⟩,⟨48,48,1880,1880,878947719,1,1⟩,⟨49,49,1920,1920,889328205,1,1⟩,⟨50,50,1960,1960,899641034,1,1⟩,⟨51,51,2000,2000,909888507,1,1⟩,⟨52,52,2040,2040,920072807,1,1⟩,⟨53,53,2080,2080,930196009,1,1⟩,⟨54,54,2120,2120,940260088,1,1⟩,⟨55,55,2160,2160,950266921,1,1⟩,⟨56,56,2200,2200,960218298,1,1⟩,⟨57,57,2240,2240,970115925,1,1⟩,⟨58,58,2280,2280,979961432,1,1⟩,⟨59,59,2320,2320,989756374,1,1⟩,⟨60,60,2360,2360,999502237,1,1⟩,⟨61,61,2400,2400,1009200443,1,1⟩,⟨62,62,2440,2440,1018852353,1,1⟩,⟨63,63,2480,2480,1028459271,1,1⟩,⟨64,64,2520,2520,1038022445,1,1⟩,⟨65,65,2560,2560,1047543074,1,1⟩,⟨66,66,2600,2600,1057022307,1,1⟩,⟨67,67,2640,2640,1066461249,1,1⟩,⟨68,68,2680,2680,1075860959,1,1⟩,⟨69,69,2720,2720,1085222458,1,1⟩,⟨70,70,2760,2760,1094546725,1,1⟩,⟨71,71,2800,2800,1103834704,1,1⟩,⟨72,72,2840,2840,1113087303,1,1⟩,⟨73,73,2880,2880,1122305398,1,1⟩,⟨74,74,2920,2920,1131489832,1,1⟩,⟨75,75,2960,2960,1140641417,1,1⟩,⟨76,76,3000,3000,1149760939,1,1⟩,⟨77,77,3040,3040,1158849154,1,1⟩,⟨78,78,3080,3080,1167906794,1,1⟩,⟨79,79,3120,3120,1176934563,1,1⟩,⟨80,80,3160,3160,1185933144,1,1⟩,⟨81,81,3200,3200,1194903197,1,1⟩,⟨82,82,3240,3240,1203845360,1,1⟩,⟨83,83,3280,3280,1212760249,1,1⟩],
  [⟨3,3,363,363,480276789,1,1⟩,⟨4,4,363,363,487851524,1,1⟩,⟨5,5,363,363,495337237,1,1⟩,⟨6,6,363,363,502737904,1,1⟩,⟨7,7,363,363,510057227,1,1⟩,⟨8,8,363,363,517298660,1,1⟩,⟨9,9,363,363,524465427,1,1⟩,⟨10,10,363,363,531560550,1,1⟩,⟨11,11,400,400,530101954,1,1⟩,⟨12,12,440,440,528514062,1,1⟩,⟨13,13,480,480,527369872,1,1⟩,⟨14,14,520,520,527810984,1,1⟩,⟨15,15,560,560,547183300,1,1⟩,⟨16,16,600,600,566050694,1,1⟩,⟨17,17,640,640,584462067,1,1⟩,⟨18,18,680,680,602459228,1,1⟩,⟨19,19,720,720,620078246,1,1⟩,⟨20,20,760,760,637350481,1,1⟩,⟨21,21,800,800,654303396,1,1⟩,⟨22,22,840,840,670961198,1,1⟩,⟨23,23,880,880,687345341,1,1⟩,⟨24,24,920,920,703474948,1,1⟩,⟨25,25,960,960,719367139,1,1⟩,⟨26,26,1000,1000,735037316,1,1⟩,⟨27,27,1040,1040,750499383,1,1⟩,⟨28,28,1080,1080,765765949,1,1⟩,⟨29,29,1120,1120,780848479,1,1⟩,⟨30,30,1160,1160,795757439,1,1⟩,⟨31,31,1200,1200,810502407,1,1⟩,⟨32,32,1240,1240,825092174,1,1⟩,⟨33,33,1280,1280,839534832,1,1⟩,⟨34,34,1320,1320,853837847,1,1⟩,⟨35,35,1360,1360,868008121,1,1⟩,⟨36,36,1400,1400,882052052,1,1⟩,⟨37,37,1440,1440,895975580,1,1⟩,⟨38,38,1480,1480,909784235,1,1⟩,⟨39,39,1520,1520,923483169,1,1⟩,⟨40,40,1560,1560,937077194,1,1⟩,⟨41,41,1600,1600,950570811,1,1⟩,⟨42,42,1640,1640,963968237,1,1⟩,⟨43,43,1680,1680,977273427,1,1⟩,⟨44,44,1720,1720,990490098,1,1⟩,⟨45,45,1760,1760,1003621748,1,1⟩,⟨46,46,1800,1800,1016671671,1,1⟩,⟨47,47,1840,1840,1029642975,1,1⟩,⟨48,48,1880,1880,1042538594,1,1⟩,⟨49,49,1920,1920,1055361303,1,1⟩,⟨50,50,1960,1960,1068113727,1,1⟩,⟨51,51,2000,2000,1080798354,1,1⟩,⟨52,52,2040,2040,1093417544,1,1⟩,⟨53,53,2080,2080,1105973537,1,1⟩,⟨54,54,2120,2120,1118468462,1,1⟩,⟨55,55,2160,2160,1130904341,1,1⟩,⟨56,56,2200,2200,1143283103,1,1⟩,⟨57,57,2240,2240,1155606582,1,1⟩,⟨58,58,2280,2280,1167876528,1,1⟩,⟨59,59,2320,2320,1180094612,1,1⟩,⟨60,60,2360,2360,1192262428,1,1⟩,⟨61,61,2400,2400,1204381500,1,1⟩,⟨62,62,2440,2440,1216453284,1,1⟩,⟨63,63,2480,2480,1228479174,1,1⟩,⟨64,64,2520,2520,1240460505,1,1⟩,⟨65,65,2560,2560,1252398556,1,1⟩,⟨66,66,2600,2600,1264294553,1,1⟩,⟨67,67,2640,2640,1276149672,1,1⟩,⟨68,68,2680,2680,1287965042,1,1⟩,⟨69,69,2720,2720,1299741747,1,1⟩,⟨70,70,2760,2760,1311480828,1,1⟩,⟨71,71,2800,2800,1323183287,1,1⟩,⟨72,72,2840,2840,1334850087,1,1⟩,⟨73,73,2880,2880,1346482155,1,1⟩,⟨74,74,2920,2920,1358080383,1,1⟩,⟨75,75,2960,2960,1369645632,1,1⟩,⟨76,76,3000,3000,1381178729,1,1⟩,⟨77,77,3040,3040,1392680473,1,1⟩,⟨78,78,3080,3080,1404151635,1,1⟩,⟨79,79,3120,3120,1415592958,1,1⟩,⟨80,80,3160,3160,1427005160,1,1⟩,⟨81,81,3200,3200,1438388934,1,1⟩,⟨82,82,3240,3240,1449744950,1,1⟩,⟨83,83,3280,3280,1461073854,1,1⟩]]
private theorem corner0g4_ok : scanChunk corner false 9 7 corner0g4 = true := by decide +kernel
private def corner0g6 : List (List Window) := [
  [⟨3,3,429,429,587013026,1,1⟩,⟨4,4,429,429,595609395,1,1⟩,⟨5,5,429,429,604124257,1,1⟩,⟨6,6,429,429,612561012,1,1⟩,⟨7,7,429,429,620922843,1,1⟩,⟨8,8,429,429,629212738,1,1⟩,⟨9,9,429,429,637433502,1,1⟩,⟨10,10,429,429,645587778,1,1⟩,⟨11,11,429,429,653678052,1,1⟩,⟨12,12,440,440,659053488,1,1⟩,⟨13,13,480,480,657776496,1,1⟩,⟨14,14,520,520,656972356,1,1⟩,⟨15,15,560,560,656540923,1,1⟩,⟨16,16,600,600,656408206,1,1⟩,⟨17,17,640,640,671557572,1,1⟩,⟨18,18,680,680,692552608,1,1⟩,⟨19,19,720,720,713147600,1,1⟩,⟨20,20,760,760,733376253,1,1⟩,⟨21,21,800,800,753268079,1,1⟩,⟨22,22,840,840,772849088,1,1⟩,⟨23,23,880,880,792142329,1,1⟩,⟨24,24,920,920,811168337,1,1⟩,⟨25,25,960,960,829945488,1,1⟩,⟨26,26,1000,1000,848490306,1,1⟩,⟨27,27,1040,1040,866817702,1,1⟩,⟨28,28,1080,1080,884941185,1,1⟩,⟨29,29,1120,1120,902873035,1,1⟩,⟨30,30,1160,1160,920624448,1,1⟩,⟨31,31,1200,1200,938205668,1,1⟩,⟨32,32,1240,1240,955626088,1,1⟩,⟨33,33,1280,1280,972894346,1,1⟩,⟨34,34,1320,1320,990018403,1,1⟩,⟨35,35,1360,1360,1007005617,1,1⟩,⟨36,36,1400,1400,1023862798,1,1⟩,⟨37,37,1440,1440,1040596266,1,1⟩,⟨38,38,1480,1480,1057211895,1,1⟩,⟨39,39,1520,1520,1073715156,1,1⟩,⟨40,40,1560,1560,1090111152,1,1⟩,⟨41,41,1600,1600,1106404653,1,1⟩,⟨42,42,1640,1640,1122600121,1,1⟩,⟨43,43,1680,1680,1138701738,1,1⟩,⟨44,44,1720,1720,1154713432,1,1⟩,⟨45,45,1760,1760,1170638891,1,1⟩,⟨46,46,1800,1800,1186481589,1,1⟩,⟨47,47,1840,1840,1202244796,1,1⟩,⟨48,48,1880,1880,1217931600,1,1⟩,⟨49,49,1920,1920,1233544915,1,1⟩,⟨50,50,1960,1960,1249087498,1,1⟩,⟨51,51,2000,2000,1264561955,1,1⟩,⟨52,52,2040,2040,1279970759,1,1⟩,⟨53,53,2080,2080,1295316252,1,1⟩,⟨54,54,2120,2120,1310600657,1,1⟩,⟨55,55,2160,2160,1325826088,1,1⟩,⟨56,56,2200,2200,1340994554,1,1⟩,⟨57,57,2240,2240,1356107965,1,1⟩,⟨58,58,2280,2280,1371168143,1,1⟩,⟨59,59,2320,2320,1386176822,1,1⟩,⟨60,60,2360,2360,1401135658,1,1⟩,⟨61,61,2400,2400,1416046230,1,1⟩,⟨62,62,2440,2440,1430910046,1,1⟩,⟨63,63,2480,2480,1445728549,1,1⟩,⟨64,64,2520,2520,1460503118,1,1⟩,⟨65,65,2560,2560,1475235074,1,1⟩,⟨66,66,2600,2600,1489925680,1,1⟩,⟨67,67,2640,2640,1504576147,1,1⟩,⟨68,68,2680,2680,1519187636,1,1⟩,⟨69,69,2720,2720,1533761263,1,1⟩,⟨70,70,2760,2760,1548298095,1,1⟩,⟨71,71,2800,2800,1562799159,1,1⟩,⟨72,72,2840,2840,1577265443,1,1⟩,⟨73,73,2880,2880,1591697894,1,1⟩,⟨74,74,2920,2920,1606097425,1,1⟩,⟨75,75,2960,2960,1620464912,1,1⟩,⟨76,76,3000,3000,1634801202,1,1⟩,⟨77,77,3040,3040,1649107107,1,1⟩,⟨78,78,3080,3080,1663383412,1,1⟩,⟨79,79,3120,3120,1677630871,1,1⟩,⟨80,80,3160,3160,1691850215,1,1⟩,⟨81,81,3200,3200,1706042146,1,1⟩,⟨82,82,3240,3240,1720207342,1,1⟩,⟨83,83,3280,3280,1734346458,1,1⟩],
  [⟨4,4,495,495,711379734,1,1⟩,⟨5,5,495,495,721022176,1,1⟩,⟨6,6,495,495,730594959,1,1⟩,⟨7,7,495,495,740100786,1,1⟩,⟨8,8,495,495,749542204,1,1⟩,⟨9,9,495,495,758921617,1,1⟩,⟨10,10,495,495,768241296,1,1⟩,⟨11,11,495,495,777503389,1,1⟩,⟨12,12,495,495,786709929,1,1⟩,⟨13,13,495,495,795862846,1,1⟩,⟨14,14,520,520,798942833,1,1⟩,⟨15,15,560,560,798787044,1,1⟩,⟨16,16,600,600,799023824,1,1⟩,⟨17,17,640,640,799579284,1,1⟩,⟨18,18,680,680,800396582,1,1⟩,⟨19,19,720,720,809477868,1,1⟩,⟨20,20,760,760,832922200,1,1⟩,⟨21,21,800,800,856019506,1,1⟩,⟨22,22,840,840,878797151,1,1⟩,⟨23,23,880,880,901279370,1,1⟩,⟨24,24,920,920,923487740,1,1⟩,⟨25,25,960,960,945441559,1,1⟩,⟨26,26,1000,1000,967158162,1,1⟩,⟨27,27,1040,1040,988653180,1,1⟩,⟨28,28,1080,1080,1009940763,1,1⟩,⟨29,29,1120,1120,1031033758,1,1⟩,⟨30,30,1160,1160,1051943872,1,1⟩,⟨31,31,1200,1200,1072681799,1,1⟩,⟨32,32,1240,1240,1093257337,1,1⟩,⟨33,33,1280,1280,1113679488,1,1⟩,⟨34,34,1320,1320,1133956539,1,1⟩,⟨35,35,1360,1360,1154096138,1,1⟩,⟨36,36,1400,1400,1174105357,1,1⟩,⟨37,37,1440,1440,1193990753,1,1⟩,⟨38,38,1480,1480,1213758410,1,1⟩,⟨39,39,1520,1520,1233413990,1,1⟩,⟨40,40,1560,1560,1252962768,1,1⟩,⟨41,41,1600,1600,1272409665,1,1⟩,⟨42,42,1640,1640,1291759284,1,1⟩,⟨43,43,1680,1680,1311015931,1,1⟩,⟨44,44,1720,1720,1330183644,1,1⟩,⟨45,45,1760,1760,1349266214,1,1⟩,⟨46,46,1800,1800,1368267203,1,1⟩,⟨47,47,1840,1840,1387189963,1,1⟩,⟨48,48,1880,1880,1406037653,1,1⟩,⟨49,49,1920,1920,1424813251,1,1⟩,⟨50,50,1960,1960,1443519571,1,1⟩,⟨51,51,2000,2000,1462159273,1,1⟩,⟨52,52,2040,2040,1480734870,1,1⟩,⟨53,53,2080,2080,1499248748,1,1⟩,⟨54,54,2120,2120,1517703163,1,1⟩,⟨55,55,2160,2160,1536100259,1,1⟩,⟨56,56,2200,2200,1554442072,1,1⟩,⟨57,57,2240,2240,1572730535,1,1⟩,⟨58,58,2280,2280,1590967489,1,1⟩,⟨59,59,2320,2320,1609154684,1,1⟩,⟨60,60,2360,2360,1627293790,1,1⟩,⟨61,61,2400,2400,1645386395,1,1⟩,⟨62,62,2440,2440,1663434019,1,1⟩,⟨63,63,2480,2480,1681438108,1,1⟩,⟨64,64,2520,2520,1699400048,1,1⟩,⟨65,65,2560,2560,1717321160,1,1⟩,⟨66,66,2600,2600,1735202709,1,1⟩,⟨67,67,2640,2640,1753045906,1,1⟩,⟨68,68,2680,2680,1770851911,1,1⟩,⟨69,69,2720,2720,1788621834,1,1⟩,⟨70,70,2760,2760,1806356740,1,1⟩,⟨71,71,2800,2800,1824057650,1,1⟩,⟨72,72,2840,2840,1841725545,1,1⟩,⟨73,73,2880,2880,1859361365,1,1⟩,⟨74,74,2920,2920,1876966016,1,1⟩,⟨75,75,2960,2960,1894540365,1,1⟩,⟨76,76,3000,3000,1912085248,1,1⟩,⟨77,77,3040,3040,1929601469,1,1⟩,⟨78,78,3080,3080,1947089802,1,1⟩,⟨79,79,3120,3120,1964550992,1,1⟩,⟨80,80,3160,3160,1981985755,1,1⟩,⟨81,81,3200,3200,1999394783,1,1⟩,⟨82,82,3240,3240,2016778743,1,1⟩,⟨83,83,3280,3280,2034138277,1,1⟩]]
private theorem corner0g6_ok : scanChunk corner false 11 9 corner0g6 = true := by decide +kernel
private def corner0g8 : List (List Window) := [
  [⟨4,4,561,561,835495306,1,1⟩,⟨5,5,561,561,846399195,1,1⟩,⟨6,6,561,561,857242998,1,1⟩,⟨7,7,561,561,868028966,1,1⟩,⟨8,8,561,561,878759228,1,1⟩,⟨9,9,561,561,889435802,1,1⟩,⟨10,10,561,561,900060596,1,1⟩,⟨11,11,561,561,910635425,1,1⟩,⟨12,12,561,561,921162008,1,1⟩,⟨13,13,561,561,931641981,1,1⟩,⟨14,14,561,561,942076900,1,1⟩,⟨15,15,561,561,952468245,1,1⟩,⟨16,16,600,600,953560886,1,1⟩,⟨17,17,640,640,954812529,1,1⟩,⟨18,18,680,680,956394166,1,1⟩,⟨19,19,720,720,958249009,1,1⟩,⟨20,20,760,760,960332027,1,1⟩,⟨21,21,800,800,962692634,1,1⟩,⟨22,22,840,840,988964516,1,1⟩,⟨23,23,880,880,1014939711,1,1⟩,⟨24,24,920,920,1040640436,1,1⟩,⟨25,25,960,960,1066086541,1,1⟩,⟨26,26,1000,1000,1091295838,1,1⟩,⟨27,27,1040,1040,1116284370,1,1⟩,⟨28,28,1080,1080,1141066642,1,1⟩,⟨29,29,1120,1120,1165655809,1,1⟩,⟨30,30,1160,1160,1190063840,1,1⟩,⟨31,31,1200,1200,1214301660,1,1⟩,⟨32,32,1240,1240,1238379261,1,1⟩,⟨33,33,1280,1280,1262305812,1,1⟩,⟨34,34,1320,1320,1286089744,1,1⟩,⟨35,35,1360,1360,1309738826,1,1⟩,⟨36,36,1400,1400,1333260234,1,1⟩,⟨37,37,1440,1440,1356660609,1,1⟩,⟨38,38,1480,1480,1379946108,1,1⟩,⟨39,39,1520,1520,1403122450,1,1⟩,⟨40,40,1560,1560,1426194957,1,1⟩,⟨41,41,1600,1600,1449168588,1,1⟩,⟨42,42,1640,1640,1472047974,1,1⟩,⟨43,43,1680,1680,1494837440,1,1⟩,⟨44,44,1720,1720,1517541039,1,1⟩,⟨45,45,1760,1760,1540162567,1,1⟩,⟨46,46,1800,1800,1562705590,1,1⟩,⟨47,47,1840,1840,1585173455,1,1⟩,⟨48,48,1880,1880,1607569315,1,1⟩,⟨49,49,1920,1920,1629896137,1,1⟩,⟨50,50,1960,1960,1652156721,1,1⟩,⟨51,51,2000,2000,1674353708,1,1⟩,⟨52,52,2040,2040,1696489595,1,1⟩,⟨53,53,2080,2080,1718566742,1,1⟩,⟨54,54,2120,2120,1740587385,1,1⟩,⟨55,55,2160,2160,1762553642,1,1⟩,⟨56,56,2200,2200,1784467521,1,1⟩,⟨57,57,2240,2240,1806330928,1,1⟩,⟨58,58,2280,2280,1828145675,1,1⟩,⟨59,59,2320,2320,1849913482,1,1⟩,⟨60,60,2360,2360,1871635987,1,1⟩,⟨61,61,2400,2400,1893314751,1,1⟩,⟨62,62,2440,2440,1914951257,1,1⟩,⟨63,63,2480,2480,1936546923,1,1⟩,⟨64,64,2520,2520,1958103100,1,1⟩,⟨65,65,2560,2560,1979621078,1,1⟩,⟨66,66,2600,2600,2001102089,1,1⟩,⟨67,67,2640,2640,2022547311,1,1⟩,⟨68,68,2680,2680,2043957871,1,1⟩,⟨69,69,2720,2720,2065334846,1,1⟩,⟨70,70,2760,2760,2086679269,1,1⟩,⟨71,71,2800,2800,2107992129,1,1⟩,⟨72,72,2840,2840,2129274372,1,1⟩,⟨73,73,2880,2880,2150526909,1,1⟩,⟨74,74,2920,2920,2171750612,1,1⟩,⟨75,75,2960,2960,2192946317,1,1⟩,⟨76,76,3000,3000,2214114828,1,1⟩,⟨77,77,3040,3040,2235256919,1,1⟩,⟨78,78,3080,3080,2256373332,1,1⟩,⟨79,79,3120,3120,2277464781,1,1⟩,⟨80,80,3160,3160,2298531953,1,1⟩,⟨81,81,3200,3200,2319575511,1,1⟩,⟨82,82,3240,3240,2340596089,1,1⟩,⟨83,83,3280,3280,2361594304,1,1⟩],
  [⟨4,4,627,627,968403477,1,1⟩,⟨5,5,627,627,980735346,1,1⟩,⟨6,6,627,627,993017419,1,1⟩,⟨7,7,627,627,1005251522,1,1⟩,⟨8,8,627,627,1017439386,1,1⟩,⟨9,9,627,627,1029582653,1,1⟩,⟨10,10,627,627,1041682882,1,1⟩,⟨11,11,627,627,1053741557,1,1⟩,⟨12,12,627,627,1065760087,1,1⟩,⟨13,13,627,627,1077739815,1,1⟩,⟨14,14,627,627,1089682022,1,1⟩,⟨15,15,627,627,1101587927,1,1⟩,⟨16,16,627,627,1113458696,1,1⟩,⟨17,17,640,640,1122233046,1,1⟩,⟨18,18,680,680,1124890392,1,1⟩,⟨19,19,720,720,1127879760,1,1⟩,⟨20,20,760,760,1131145268,1,1⟩,⟨21,21,800,800,1134642064,1,1⟩,⟨22,22,840,840,1138333748,1,1⟩,⟨23,23,880,880,1142190486,1,1⟩,⟨24,24,920,920,1162762175,1,1⟩,⟨25,25,960,960,1192036982,1,1⟩,⟨26,26,1000,1000,1221080397,1,1⟩,⟨27,27,1040,1040,1249908553,1,1⟩,⟨28,28,1080,1080,1278536009,1,1⟩,⟨29,29,1120,1120,1306975955,1,1⟩,⟨30,30,1160,1160,1335240371,1,1⟩,⟨31,31,1200,1200,1363340174,1,1⟩,⟨32,32,1240,1240,1391285340,1,1⟩,⟨33,33,1280,1280,1419085003,1,1⟩,⟨34,34,1320,1320,1446747551,1,1⟩,⟨35,35,1360,1360,1474280703,1,1⟩,⟨36,36,1400,1400,1501691575,1,1⟩,⟨37,37,1440,1440,1528986744,1,1⟩,⟨38,38,1480,1480,1556172299,1,1⟩,⟨39,39,1520,1520,1583253886,1,1⟩,⟨40,40,1560,1560,1610236751,1,1⟩,⟨41,41,1600,1600,1637125775,1,1⟩,⟨42,42,1640,1640,1663925507,1,1⟩,⟨43,43,1680,1680,1690640194,1,1⟩,⟨44,44,1720,1720,1717273805,1,1⟩,⟨45,45,1760,1760,1743830055,1,1⟩,⟨46,46,1800,1800,1770312425,1,1⟩,⟨47,47,1840,1840,1796724181,1,1⟩,⟨48,48,1880,1880,1823068394,1,1⟩,⟨49,49,1920,1920,1849347949,1,1⟩,⟨50,50,1960,1960,1875565565,1,1⟩,⟨51,51,2000,2000,1901723802,1,1⟩,⟨52,52,2040,2040,1927825079,1,1⟩,⟨53,53,2080,2080,1953871678,1,1⟩,⟨54,54,2120,2120,1979865756,1,1⟩,⟨55,55,2160,2160,2005809357,1,1⟩,⟨56,56,2200,2200,2031704413,1,1⟩,⟨57,57,2240,2240,2057552757,1,1⟩,⟨58,58,2280,2280,2083356129,1,1⟩,⟨59,59,2320,2320,2109116178,1,1⟩,⟨60,60,2360,2360,2134834473,1,1⟩,⟨61,61,2400,2400,2160512505,1,1⟩,⟨62,62,2440,2440,2186151693,1,1⟩,⟨63,63,2480,2480,2211753387,1,1⟩,⟨64,64,2520,2520,2237318876,1,1⟩,⟨65,65,2560,2560,2262849385,1,1⟩,⟨66,66,2600,2600,2288346086,1,1⟩,⟨67,67,2640,2640,2313810096,1,1⟩,⟨68,68,2680,2680,2339242483,1,1⟩,⟨69,69,2720,2720,2364644268,1,1⟩,⟨70,70,2760,2760,2390016425,1,1⟩,⟨71,71,2800,2800,2415359889,1,1⟩,⟨72,72,2840,2840,2440675554,1,1⟩,⟨73,73,2880,2880,2465964275,1,1⟩,⟨74,74,2920,2920,2491226873,1,1⟩,⟨75,75,2960,2960,2516464136,1,1⟩,⟨76,76,3000,3000,2541676817,1,1⟩,⟨77,77,3040,3040,2566865641,1,1⟩,⟨78,78,3080,3080,2592031303,1,1⟩,⟨79,79,3120,3120,2617174472,1,1⟩,⟨80,80,3160,3160,2642295790,1,1⟩,⟨81,81,3200,3200,2667395874,1,1⟩,⟨82,82,3240,3240,2692475318,1,1⟩,⟨83,83,3280,3280,2717534693,1,1⟩]]
private theorem corner0g8_ok : scanChunk corner false 13 11 corner0g8 = true := by decide +kernel
private def corner0g10 : List (List Window) := [
  [⟨5,5,693,693,1124617532,1,1⟩,⟨6,6,693,693,1138534816,1,1⟩,⟨7,7,693,693,1152414287,1,1⟩,⟨8,8,693,693,1166257294,1,1⟩,⟨9,9,693,693,1180065121,1,1⟩,⟨10,10,693,693,1193838988,1,1⟩,⟨11,11,693,693,1207580058,1,1⟩,⟨12,12,693,693,1221289437,1,1⟩,⟨13,13,693,693,1234968180,1,1⟩,⟨14,14,693,693,1248617296,1,1⟩,⟨15,15,693,693,1262237744,1,1⟩,⟨16,16,693,693,1275830443,1,1⟩,⟨17,17,693,693,1289396271,1,1⟩,⟨18,18,693,693,1302936067,1,1⟩,⟨19,19,720,720,1310403303,1,1⟩,⟨20,20,760,760,1315220460,1,1⟩,⟨21,21,800,800,1320307336,1,1⟩,⟨22,22,840,840,1325619952,1,1⟩,⟨23,23,880,880,1331122303,1,1⟩,⟨24,24,920,920,1336784650,1,1⟩,⟨25,25,960,960,1342582239,1,1⟩,⟨26,26,1000,1000,1356617907,1,1⟩,⟨27,27,1040,1040,1389649205,1,1⟩,⟨28,28,1080,1080,1422489344,1,1⟩,⟨29,29,1120,1120,1455151266,1,1⟩,⟨30,30,1160,1160,1487646710,1,1⟩,⟨31,31,1200,1200,1519986353,1,1⟩,⟨32,32,1240,1240,1552179933,1,1⟩,⟨33,33,1280,1280,1584236355,1,1⟩,⟨34,34,1320,1320,1616163780,1,1⟩,⟨35,35,1360,1360,1647969707,1,1⟩,⟨36,36,1400,1400,1679661036,1,1⟩,⟨37,37,1440,1440,1711244135,1,1⟩,⟨38,38,1480,1480,1742724889,1,1⟩,⟨39,39,1520,1520,1774108744,1,1⟩,⟨40,40,1560,1560,1805400756,1,1⟩,⟨41,41,1600,1600,1836605617,1,1⟩,⟨42,42,1640,1640,1867727697,1,1⟩,⟨43,43,1680,1680,1898771066,1,1⟩,⟨44,44,1720,1720,1929739522,1,1⟩,⟨45,45,1760,1760,1960636615,1,1⟩,⟨46,46,1800,1800,1991465667,1,1⟩,⟨47,47,1840,1840,2022229790,1,1⟩,⟨48,48,1880,1880,2052931903,1,1⟩,⟨49,49,1920,1920,2083574746,1,1⟩,⟨50,50,1960,1960,2114160897,1,1⟩,⟨51,51,2000,2000,2144692782,1,1⟩,⟨52,52,2040,2040,2175172686,1,1⟩,⟨53,53,2080,2080,2205602763,1,1⟩,⟨54,54,2120,2120,2235985048,1,1⟩,⟨55,55,2160,2160,2266321464,1,1⟩,⟨56,56,2200,2200,2296613827,1,1⟩,⟨57,57,2240,2240,2326863859,1,1⟩,⟨58,58,2280,2280,2357073188,1,1⟩,⟨59,59,2320,2320,2387243361,1,1⟩,⟨60,60,2360,2360,2417375843,1,1⟩,⟨61,61,2400,2400,2447472027,1,1⟩,⟨62,62,2440,2440,2477533236,1,1⟩,⟨63,63,2480,2480,2507560726,1,1⟩,⟨64,64,2520,2520,2537555696,1,1⟩,⟨65,65,2560,2560,2567519284,1,1⟩,⟨66,66,2600,2600,2597452578,1,1⟩,⟨67,67,2640,2640,2627356612,1,1⟩,⟨68,68,2680,2680,2657232374,1,1⟩,⟨69,69,2720,2720,2687080807,1,1⟩,⟨70,70,2760,2760,2716902813,1,1⟩,⟨71,71,2800,2800,2746699251,1,1⟩,⟨72,72,2840,2840,2776470945,1,1⟩,⟨73,73,2880,2880,2806218683,1,1⟩,⟨74,74,2920,2920,2835943218,1,1⟩,⟨75,75,2960,2960,2865645273,1,1⟩,⟨76,76,3000,3000,2895325538,1,1⟩,⟨77,77,3040,3040,2924984679,1,1⟩,⟨78,78,3080,3080,2954623330,1,1⟩,⟨79,79,3120,3120,2984242102,1,1⟩,⟨80,80,3160,3160,3013841581,1,1⟩,⟨81,81,3200,3200,3043422331,1,1⟩,⟨82,82,3240,3240,3072984892,1,1⟩,⟨83,83,3280,3280,3102529784,1,1⟩],
  [⟨5,5,759,759,1278731952,1,1⟩,⟨6,6,759,759,1294508464,1,1⟩,⟨7,7,759,759,1310257111,1,1⟩,⟨8,8,759,759,1325978886,1,1⟩,⟨9,9,759,759,1341674733,1,1⟩,⟨10,10,759,759,1357345552,1,1⟩,⟨11,11,759,759,1372992200,1,1⟩,⟨12,12,759,759,1388615494,1,1⟩,⟨13,13,759,759,1404216214,1,1⟩,⟨14,14,759,759,1419795102,1,1⟩,⟨15,15,759,759,1435352872,1,1⟩,⟨16,16,759,759,1450890201,1,1⟩,⟨17,17,759,759,1466407740,1,1⟩,⟨18,18,759,759,1481906109,1,1⟩,⟨19,19,759,759,1497385906,1,1⟩,⟨20,20,760,760,1512635148,1,1⟩,⟨21,21,800,800,1519733029,1,1⟩,⟨22,22,840,840,1527083905,1,1⟩,⟨23,23,880,880,1534645337,1,1⟩,⟨24,24,920,920,1542382336,1,1⟩,⟨25,25,960,960,1550265830,1,1⟩,⟨26,26,1000,1000,1558271497,1,1⟩,⟨27,27,1040,1040,1566378864,1,1⟩,⟨28,28,1080,1080,1574570595,1,1⟩,⟨29,29,1120,1120,1610267292,1,1⟩,⟨30,30,1160,1160,1647382133,1,1⟩,⟨31,31,1200,1200,1684352730,1,1⟩,⟨32,32,1240,1240,1721188376,1,1⟩,⟨33,33,1280,1280,1757897557,1,1⟩,⟨34,34,1320,1320,1794488033,1,1⟩,⟨35,35,1360,1360,1830966920,1,1⟩,⟨36,36,1400,1400,1867340758,1,1⟩,⟨37,37,1440,1440,1903615570,1,1⟩,⟨38,38,1480,1480,1939796911,1,1⟩,⟨39,39,1520,1520,1975889915,1,1⟩,⟨40,40,1560,1560,2011899336,1,1⟩,⟨41,41,1600,1600,2047829584,1,1⟩,⟨42,42,1640,1640,2083684755,1,1⟩,⟨43,43,1680,1680,2119468659,1,1⟩,⟨44,44,1720,1720,2155184845,1,1⟩,⟨45,45,1760,1760,2190836626,1,1⟩,⟨46,46,1800,1800,2226427096,1,1⟩,⟨47,47,1840,1840,2261959148,1,1⟩,⟨48,48,1880,1880,2297435493,1,1⟩,⟨49,49,1920,1920,2332858673,1,1⟩,⟨50,50,1960,1960,2368231073,1,1⟩,⟨51,51,2000,2000,2403554935,1,1⟩,⟨52,52,2040,2040,2438832369,1,1⟩,⟨53,53,2080,2080,2474065359,1,1⟩,⟨54,54,2120,2120,2509255779,1,1⟩,⟨55,55,2160,2160,2544405395,1,1⟩,⟨56,56,2200,2200,2579515875,1,1⟩,⟨57,57,2240,2240,2614588795,1,1⟩,⟨58,58,2280,2280,2649625646,1,1⟩,⟨59,59,2320,2320,2684627842,1,1⟩,⟨60,60,2360,2360,2719596721,1,1⟩,⟨61,61,2400,2400,2754533550,1,1⟩,⟨62,62,2440,2440,2789439534,1,1⟩,⟨63,63,2480,2480,2824315818,1,1⟩,⟨64,64,2520,2520,2859163487,1,1⟩,⟨65,65,2560,2560,2893983576,1,1⟩,⟨66,66,2600,2600,2928777068,1,1⟩,⟨67,67,2640,2640,2963544900,1,1⟩,⟨68,68,2680,2680,2998287965,1,1⟩,⟨69,69,2720,2720,3033007113,1,1⟩,⟨70,70,2760,2760,3067703157,1,1⟩,⟨71,71,2800,2800,3102376872,1,1⟩,⟨72,72,2840,2840,3137028999,1,1⟩,⟨73,73,2880,2880,3171660244,1,1⟩,⟨74,74,2920,2920,3206271286,1,1⟩,⟨75,75,2960,2960,3240862770,1,1⟩,⟨76,76,3000,3000,3275435316,1,1⟩,⟨77,77,3040,3040,3309989519,1,1⟩,⟨78,78,3080,3080,3344525946,1,1⟩,⟨79,79,3120,3120,3379045142,1,1⟩,⟨80,80,3160,3160,3413547631,1,1⟩,⟨81,81,3200,3200,3448033914,1,1⟩,⟨82,82,3240,3240,3482504472,1,1⟩,⟨83,83,3280,3280,3516959767,1,1⟩]]
private theorem corner0g10_ok : scanChunk corner false 15 13 corner0g10 = true := by decide +kernel
private def corner0g12 : List (List Window) := [
  [⟨5,5,825,825,1443855191,1,1⟩,⟨6,6,825,825,1461739266,1,1⟩,⟨7,7,825,825,1479604682,1,1⟩,⟨8,8,825,825,1497452108,1,1⟩,⟨9,9,825,825,1515282178,1,1⟩,⟨10,10,825,825,1533095499,1,1⟩,⟨11,11,825,825,1550892647,1,1⟩,⟨12,12,825,825,1568674174,1,1⟩,⟨13,13,825,825,1586440604,1,1⟩,⟨14,14,825,825,1604192438,1,1⟩,⟨15,15,825,825,1621930157,1,1⟩,⟨16,16,825,825,1639654219,1,1⟩,⟨17,17,825,825,1657365060,1,1⟩,⟨18,18,825,825,1675063102,1,1⟩,⟨19,19,825,825,1692748744,1,1⟩,⟨20,20,825,825,1710422373,1,1⟩,⟨21,21,825,825,1728084356,1,1⟩,⟨22,22,840,840,1742843070,1,1⟩,⟨23,23,880,880,1752926652,1,1⟩,⟨24,24,920,920,1763195079,1,1⟩,⟨25,25,960,960,1773615006,1,1⟩,⟨26,26,1000,1000,1784158614,1,1⟩,⟨27,27,1040,1040,1794802559,1,1⟩,⟨28,28,1080,1080,1805527143,1,1⟩,⟨29,29,1120,1120,1816315666,1,1⟩,⟨30,30,1160,1160,1827153909,1,1⟩,⟨31,31,1200,1200,1856484040,1,1⟩,⟨32,32,1240,1240,1898366258,1,1⟩,⟨33,33,1280,1280,1940134577,1,1⟩,⟨34,34,1320,1320,1981796199,1,1⟩,⟨35,35,1360,1360,2023357715,1,1⟩,⟨36,36,1400,1400,2064825169,1,1⟩,⟨37,37,1440,1440,2106204118,1,1⟩,⟨38,38,1480,1480,2147499677,1,1⟩,⟨39,39,1520,1520,2188716567,1,1⟩,⟨40,40,1560,1560,2229859150,1,1⟩,⟨41,41,1600,1600,2270931464,1,1⟩,⟨42,42,1640,1640,2311937255,1,1⟩,⟨43,43,1680,1680,2352880001,1,1⟩,⟨44,44,1720,1720,2393762936,1,1⟩,⟨45,45,1760,1760,2434589074,1,1⟩,⟨46,46,1800,1800,2475361226,1,1⟩,⟨47,47,1840,1840,2516082014,1,1⟩,⟨48,48,1880,1880,2556753895,1,1⟩,⟨49,49,1920,1920,2597379165,1,1⟩,⟨50,50,1960,1960,2637959977,1,1⟩,⟨51,51,2000,2000,2678498353,1,1⟩,⟨52,52,2040,2040,2718996190,1,1⟩,⟨53,53,2080,2080,2759455273,1,1⟩,⟨54,54,2120,2120,2799877283,1,1⟩,⟨55,55,2160,2160,2840263802,1,1⟩,⟨56,56,2200,2200,2880616323,1,1⟩,⟨57,57,2240,2240,2920936255,1,1⟩,⟨58,58,2280,2280,2961224929,1,1⟩,⟨59,59,2320,2320,3001483604,1,1⟩,⟨60,60,2360,2360,3041713471,1,1⟩,⟨61,61,2400,2400,3081915658,1,1⟩,⟨62,62,2440,2440,3122091235,1,1⟩,⟨63,63,2480,2480,3162241215,1,1⟩,⟨64,64,2520,2520,3202366562,1,1⟩,⟨65,65,2560,2560,3242468190,1,1⟩,⟨66,66,2600,2600,3282546968,1,1⟩,⟨67,67,2640,2640,3322603723,1,1⟩,⟨68,68,2680,2680,3362639242,1,1⟩,⟨69,69,2720,2720,3402654275,1,1⟩,⟨70,70,2760,2760,3442649536,1,1⟩,⟨71,71,2800,2800,3482625706,1,1⟩,⟨72,72,2840,2840,3522583436,1,1⟩,⟨73,73,2880,2880,3562523345,1,1⟩,⟨74,74,2920,2920,3602446027,1,1⟩,⟨75,75,2960,2960,3642352048,1,1⟩,⟨76,76,3000,3000,3682241949,1,1⟩,⟨77,77,3040,3040,3722116250,1,1⟩,⟨78,78,3080,3080,3761975445,1,1⟩,⟨79,79,3120,3120,3801820010,1,1⟩,⟨80,80,3160,3160,3841650401,1,1⟩,⟨81,81,3200,3200,3881467053,1,1⟩,⟨82,82,3240,3240,3921270385,1,1⟩,⟨83,83,3280,3280,3961060800,1,1⟩],
  [⟨6,6,891,891,1641105946,1,1⟩,⟨7,7,891,891,1661356586,1,1⟩,⟨8,8,891,891,1681596867,1,1⟩,⟨9,9,891,891,1701827161,1,1⟩,⟨10,10,891,891,1722047819,1,1⟩,⟨11,11,891,891,1742259176,1,1⟩,⟨12,12,891,891,1762461552,1,1⟩,⟨13,13,891,891,1782655253,1,1⟩,⟨14,14,891,891,1802840570,1,1⟩,⟨15,15,891,891,1823017782,1,1⟩,⟨16,16,891,891,1843187155,1,1⟩,⟨17,17,891,891,1863348943,1,1⟩,⟨18,18,891,891,1883503391,1,1⟩,⟨19,19,891,891,1903650730,1,1⟩,⟨20,20,891,891,1923791185,1,1⟩,⟨21,21,891,891,1943924969,1,1⟩,⟨22,22,891,891,1964052288,1,1⟩,⟨23,23,891,891,1984173338,1,1⟩,⟨24,24,920,920,1999368643,1,1⟩,⟨25,25,960,960,2012821799,1,1⟩,⟨26,26,1000,1000,2026391766,1,1⟩,⟨27,27,1040,1040,2040052589,1,1⟩,⟨28,28,1080,1080,2053782465,1,1⟩,⟨29,29,1120,1120,2067562998,1,1⟩,⟨30,30,1160,1160,2081378609,1,1⟩,⟨31,31,1200,1200,2095216054,1,1⟩,⟨32,32,1240,1240,2109064047,1,1⟩,⟨33,33,1280,1280,2130950495,1,1⟩,⟨34,34,1320,1320,2178099827,1,1⟩,⟨35,35,1360,1360,2225161662,1,1⟩,⟨36,36,1400,1400,2272141435,1,1⟩,⟨37,37,1440,1440,2319044134,1,1⟩,⟨38,38,1480,1480,2365874343,1,1⟩,⟨39,39,1520,1520,2412636284,1,1⟩,⟨40,40,1560,1560,2459333849,1,1⟩,⟨41,41,1600,1600,2505970639,1,1⟩,⟨42,42,1640,1640,2552549984,1,1⟩,⟨43,43,1680,1680,2599074973,1,1⟩,⟨44,44,1720,1720,2645548473,1,1⟩,⟨45,45,1760,1760,2691973152,1,1⟩,⟨46,46,1800,1800,2738351492,1,1⟩,⟨47,47,1840,1840,2784685809,1,1⟩,⟨48,48,1880,1880,2830978264,1,1⟩,⟨49,49,1920,1920,2877230878,1,1⟩,⟨50,50,1960,1960,2923445541,1,1⟩,⟨51,51,2000,2000,2969624026,1,1⟩,⟨52,52,2040,2040,3015767995,1,1⟩,⟨53,53,2080,2080,3061879007,1,1⟩,⟨54,54,2120,2120,3107958531,1,1⟩,⟨55,55,2160,2160,3154007945,1,1⟩,⟨56,56,2200,2200,3200028551,1,1⟩,⟨57,57,2240,2240,3246021573,1,1⟩,⟨58,58,2280,2280,3291988167,1,1⟩,⟨59,59,2320,2320,3337929425,1,1⟩,⟨60,60,2360,2360,3383846379,1,1⟩,⟨61,61,2400,2400,3429740006,1,1⟩,⟨62,62,2440,2440,3475611228,1,1⟩,⟨63,63,2480,2480,3521460923,1,1⟩,⟨64,64,2520,2520,3567289919,1,1⟩,⟨65,65,2560,2560,3613099005,1,1⟩,⟨66,66,2600,2600,3658888929,1,1⟩,⟨67,67,2640,2640,3704660400,1,1⟩,⟨68,68,2680,2680,3750414095,1,1⟩,⟨69,69,2720,2720,3796150656,1,1⟩,⟨70,70,2760,2760,3841870695,1,1⟩,⟨71,71,2800,2800,3887574796,1,1⟩,⟨72,72,2840,2840,3933263513,1,1⟩,⟨73,73,2880,2880,3978937376,1,1⟩,⟨74,74,2920,2920,4024596892,1,1⟩,⟨75,75,2960,2960,4070242544,1,1⟩,⟨76,76,3000,3000,4115874791,1,1⟩,⟨77,77,3040,3040,4161494077,1,1⟩,⟨78,78,3080,3080,4207100821,1,1⟩,⟨79,79,3120,3120,4252695427,1,1⟩,⟨80,80,3160,3160,4298278283,1,1⟩,⟨81,81,3200,3200,4343849757,1,1⟩,⟨82,82,3240,3240,4389410205,1,1⟩,⟨83,83,3280,3280,4434959965,1,1⟩]]
private theorem corner0g12_ok : scanChunk corner false 17 15 corner0g12 = true := by decide +kernel
private def corner0g14 : List (List Window) := [
  [⟨6,6,957,957,1833554915,1,1⟩,⟨7,7,957,957,1856477091,1,1⟩,⟨8,8,957,957,1879394764,1,1⟩,⟨9,9,957,957,1902308097,1,1⟩,⟨10,10,957,957,1925217245,1,1⟩,⟨11,11,957,957,1948122356,1,1⟩,⟨12,12,957,957,1971023571,1,1⟩,⟨13,13,957,957,1993921023,1,1⟩,⟨14,14,957,957,2016814841,1,1⟩,⟨15,15,957,957,2039705148,1,1⟩,⟨16,16,957,957,2062592060,1,1⟩,⟨17,17,957,957,2085475688,1,1⟩,⟨18,18,957,957,2108356141,1,1⟩,⟨19,19,957,957,2131233520,1,1⟩,⟨20,20,957,957,2154107922,1,1⟩,⟨21,21,957,957,2176979443,1,1⟩,⟨22,22,957,957,2199848172,1,1⟩,⟨23,23,957,957,2222714194,1,1⟩,⟨24,24,957,957,2245577593,1,1⟩,⟨25,25,960,960,2268005105,1,1⟩,⟨26,26,1000,1000,2285135033,1,1⟩,⟨27,27,1040,1040,2302335936,1,1⟩,⟨28,28,1080,1080,2319584354,1,1⟩,⟨29,29,1120,1120,2336860615,1,1⟩,⟨30,30,1160,1160,2354148173,1,1⟩,⟨31,31,1200,1200,2371433075,1,1⟩,⟨32,32,1240,1240,2388703524,1,1⟩,⟨33,33,1280,1280,2405949537,1,1⟩,⟨34,34,1320,1320,2423162650,1,1⟩,⟨35,35,1360,1360,2440335689,1,1⟩,⟨36,36,1400,1400,2489258525,1,1⟩,⟨37,37,1440,1440,2542110775,1,1⟩,⟨38,38,1480,1480,2594901872,1,1⟩,⟨39,39,1520,1520,2647635474,1,1⟩,⟨40,40,1560,1560,2700314949,1,1⟩,⟨41,41,1600,1600,2752943406,1,1⟩,⟨42,42,1640,1640,2805523714,1,1⟩,⟨43,43,1680,1680,2858058532,1,1⟩,⟨44,44,1720,1720,2910550322,1,1⟩,⟨45,45,1760,1760,2963001372,1,1⟩,⟨46,46,1800,1800,3015413807,1,1⟩,⟨47,47,1840,1840,3067789607,1,1⟩,⟨48,48,1880,1880,3120130617,1,1⟩,⟨49,49,1920,1920,3172438557,1,1⟩,⟨50,50,1960,1960,3224715039,1,1⟩,⟨51,51,2000,2000,3276961567,1,1⟩,⟨52,52,2040,2040,3329179551,1,1⟩,⟨53,53,2080,2080,3381370314,1,1⟩,⟨54,54,2120,2120,3433535097,1,1⟩,⟨55,55,2160,2160,3485675067,1,1⟩,⟨56,56,2200,2200,3537791321,1,1⟩,⟨57,57,2240,2240,3589884891,1,1⟩,⟨58,58,2280,2280,3641956752,1,1⟩,⟨59,59,2320,2320,3694007820,1,1⟩,⟨60,60,2360,2360,3746038963,1,1⟩,⟨61,61,2400,2400,3798051000,1,1⟩,⟨62,62,2440,2440,3850044705,1,1⟩,⟨63,63,2480,2480,3902020810,1,1⟩,⟨64,64,2520,2520,3953980011,1,1⟩,⟨65,65,2560,2560,4005922964,1,1⟩,⟨66,66,2600,2600,4057850294,1,1⟩,⟨67,67,2640,2640,4109762593,1,1⟩,⟨68,68,2680,2680,4161660422,1,1⟩,⟨69,69,2720,2720,4213544318,1,1⟩,⟨70,70,2760,2760,4265414789,1,1⟩,⟨71,71,2800,2800,4317272317,1,1⟩,⟨72,72,2840,2840,4369117365,1,1⟩,⟨73,73,2880,2880,4420950371,1,1⟩,⟨74,74,2920,2920,4472771754,1,1⟩,⟨75,75,2960,2960,4524581913,1,1⟩,⟨76,76,3000,3000,4576381230,1,1⟩,⟨77,77,3040,3040,4628170068,1,1⟩,⟨78,78,3080,3080,4679948775,1,1⟩,⟨79,79,3120,3120,4731717685,1,1⟩,⟨80,80,3160,3160,4783477114,1,1⟩,⟨81,81,3200,3200,4835227368,1,1⟩,⟨82,82,3240,3240,4886968738,1,1⟩,⟨83,83,3280,3280,4938701503,1,1⟩],
  [⟨6,6,1023,1023,2040090127,1,1⟩,⟨7,7,1023,1023,2065985003,1,1⟩,⟨8,8,1023,1023,2091878955,1,1⟩,⟨9,9,1023,1023,2117772018,1,1⟩,⟨10,10,1023,1023,2143664224,1,1⟩,⟨11,11,1023,1023,2169555603,1,1⟩,⟨12,12,1023,1023,2195446185,1,1⟩,⟨13,13,1023,1023,2221335998,1,1⟩,⟨14,14,1023,1023,2247225068,1,1⟩,⟨15,15,1023,1023,2273113420,1,1⟩,⟨16,16,1023,1023,2299001080,1,1⟩,⟨17,17,1023,1023,2324888069,1,1⟩,⟨18,18,1023,1023,2350774411,1,1⟩,⟨19,19,1023,1023,2376660126,1,1⟩,⟨20,20,1023,1023,2402545234,1,1⟩,⟨21,21,1023,1023,2428429756,1,1⟩,⟨22,22,1023,1023,2454313709,1,1⟩,⟨23,23,1023,1023,2480197111,1,1⟩,⟨24,24,1023,1023,2506079980,1,1⟩,⟨25,25,1023,1023,2531962331,1,1⟩,⟨26,26,1023,1023,2557844181,1,1⟩,⟨27,27,1040,1040,2581785062,1,1⟩,⟨28,28,1080,1080,2603107106,1,1⟩,⟨29,29,1120,1120,2624422515,1,1⟩,⟨30,30,1160,1160,2645714355,1,1⟩,⟨31,31,1200,1200,2666968492,1,1⟩,⟨32,32,1240,1240,2688173120,1,1⟩,⟨33,33,1280,1280,2709318376,1,1⟩,⟨34,34,1320,1320,2730396024,1,1⟩,⟨35,35,1360,1360,2751399198,1,1⟩,⟨36,36,1400,1400,2772322192,1,1⟩,⟨37,37,1440,1440,2793160278,1,1⟩,⟨38,38,1480,1480,2834511470,1,1⟩,⟨39,39,1520,1520,2893648167,1,1⟩,⟨40,40,1560,1560,2952740972,1,1⟩,⟨41,41,1600,1600,3011792469,1,1⟩,⟨42,42,1640,1640,3070805041,1,1⟩,⟨43,43,1680,1680,3129780890,1,1⟩,⟨44,44,1720,1720,3188722054,1,1⟩,⟨45,45,1760,1760,3247630420,1,1⟩,⟨46,46,1800,1800,3306507742,1,1⟩,⟨47,47,1840,1840,3365355650,1,1⟩,⟨48,48,1880,1880,3424175659,1,1⟩,⟨49,49,1920,1920,3482969183,1,1⟩,⟨50,50,1960,1960,3541737542,1,1⟩,⟨51,51,2000,2000,3600481967,1,1⟩,⟨52,52,2040,2040,3659203611,1,1⟩,⟨53,53,2080,2080,3717903554,1,1⟩,⟨54,54,2120,2120,3776582807,1,1⟩,⟨55,55,2160,2160,3835242321,1,1⟩,⟨56,56,2200,2200,3893882986,1,1⟩,⟨57,57,2240,2240,3952505643,1,1⟩,⟨58,58,2280,2280,4011111081,1,1⟩,⟨59,59,2320,2320,4069700043,1,1⟩,⟨60,60,2360,2360,4128273231,1,1⟩,⟨61,61,2400,2400,4186831308,1,1⟩,⟨62,62,2440,2440,4245374898,1,1⟩,⟨63,63,2480,2480,4303904593,1,1⟩,⟨64,64,2520,2520,4362420951,1,1⟩,⟨65,65,2560,2560,4420924503,1,1⟩,⟨66,66,2600,2600,4479415750,1,1⟩,⟨67,67,2640,2640,4537895169,1,1⟩,⟨68,68,2680,2680,4596363209,1,1⟩,⟨69,69,2720,2720,4654820302,1,1⟩,⟨70,70,2760,2760,4713266852,1,1⟩,⟨71,71,2800,2800,4771703249,1,1⟩,⟨72,72,2840,2840,4830129861,1,1⟩,⟨73,73,2880,2880,4888547037,1,1⟩,⟨74,74,2920,2920,4946955114,1,1⟩,⟨75,75,2960,2960,5005354409,1,1⟩,⟨76,76,3000,3000,5063745225,1,1⟩,⟨77,77,3040,3040,5122127854,1,1⟩,⟨78,78,3080,3080,5180502572,1,1⟩,⟨79,79,3120,3120,5238869642,1,1⟩,⟨80,80,3160,3160,5297229319,1,1⟩,⟨81,81,3200,3200,5355581844,1,1⟩,⟨82,82,3240,3240,5413927448,1,1⟩,⟨83,83,3280,3280,5472266352,1,1⟩]]
private theorem corner0g14_ok : scanChunk corner false 19 17 corner0g14 = true := by decide +kernel
private def corner0g16 : List (List Window) := [
  [⟨7,7,1089,1089,2290943874,1,1⟩,⟨8,8,1089,1089,2320124470,1,1⟩,⟨9,9,1089,1089,2349305003,1,1⟩,⟨10,10,1089,1089,2378485476,1,1⟩,⟨11,11,1089,1089,2407665889,1,1⟩,⟨12,12,1089,1089,2436846247,1,1⟩,⟨13,13,1089,1089,2466026550,1,1⟩,⟨14,14,1089,1089,2495206800,1,1⟩,⟨15,15,1089,1089,2524387000,1,1⟩,⟨16,16,1089,1089,2553567151,1,1⟩,⟨17,17,1089,1089,2582747255,1,1⟩,⟨18,18,1089,1089,2611927313,1,1⟩,⟨19,19,1089,1089,2641107327,1,1⟩,⟨20,20,1089,1089,2670287299,1,1⟩,⟨21,21,1089,1089,2699467229,1,1⟩,⟨22,22,1089,1089,2728647119,1,1⟩,⟨23,23,1089,1089,2757826970,1,1⟩,⟨24,24,1089,1089,2787006784,1,1⟩,⟨25,25,1089,1089,2816186561,1,1⟩,⟨26,26,1089,1089,2845366304,1,1⟩,⟨27,27,1089,1089,2874546012,1,1⟩,⟨28,28,1089,1089,2903725687,1,1⟩,⟨29,29,1120,1120,2930388285,1,1⟩,⟨30,30,1160,1160,2956255485,1,1⟩,⟨31,31,1200,1200,2982037424,1,1⟩,⟨32,32,1240,1240,3007722947,1,1⟩,⟨33,33,1280,1280,3033302922,1,1⟩,⟨34,34,1320,1320,3058769904,1,1⟩,⟨35,35,1360,1360,3084117861,1,1⟩,⟨36,36,1400,1400,3109341944,1,1⟩,⟨37,37,1440,1440,3134438301,1,1⟩,⟨38,38,1480,1480,3159403923,1,1⟩,⟨39,39,1520,1520,3184236510,1,1⟩,⟨40,40,1560,1560,3216505039,1,1⟩,⟨41,41,1600,1600,3282414801,1,1⟩,⟨42,42,1640,1640,3348294507,1,1⟩,⟨43,43,1680,1680,3414145896,1,1⟩,⟨44,44,1720,1720,3479970575,1,1⟩,⟨45,45,1760,1760,3545770033,1,1⟩,⟨46,46,1800,1800,3611545648,1,1⟩,⟨47,47,1840,1840,3677298699,1,1⟩,⟨48,48,1880,1880,3743030376,1,1⟩,⟨49,49,1920,1920,3808741785,1,1⟩,⟨50,50,1960,1960,3874433957,1,1⟩,⟨51,51,2000,2000,3940107854,1,1⟩,⟨52,52,2040,2040,4005764376,1,1⟩,⟨53,53,2080,2080,4071404363,1,1⟩,⟨54,54,2120,2120,4137028601,1,1⟩,⟨55,55,2160,2160,4202637830,1,1⟩,⟨56,56,2200,2200,4268232740,1,1⟩,⟨57,57,2240,2240,4333813982,1,1⟩,⟨58,58,2280,2280,4399382168,1,1⟩,⟨59,59,2320,2320,4464937872,1,1⟩,⟨60,60,2360,2360,4530481637,1,1⟩,⟨61,61,2400,2400,4596013972,1,1⟩,⟨62,62,2440,2440,4661535361,1,1⟩,⟨63,63,2480,2480,4727046258,1,1⟩,⟨64,64,2520,2520,4792547094,1,1⟩,⟨65,65,2560,2560,4858038275,1,1⟩,⟨66,66,2600,2600,4923520187,1,1⟩,⟨67,67,2640,2640,4988993195,1,1⟩,⟨68,68,2680,2680,5054457644,1,1⟩,⟨69,69,2720,2720,5119913864,1,1⟩,⟨70,70,2760,2760,5185362166,1,1⟩,⟨71,71,2800,2800,5250802845,1,1⟩,⟨72,72,2840,2840,5316236184,1,1⟩,⟨73,73,2880,2880,5381662450,1,1⟩,⟨74,74,2920,2920,5447081897,1,1⟩,⟨75,75,2960,2960,5512494770,1,1⟩,⟨76,76,3000,3000,5577901298,1,1⟩,⟨77,77,3040,3040,5643301703,1,1⟩,⟨78,78,3080,3080,5708696196,1,1⟩,⟨79,79,3120,3120,5774084976,1,1⟩,⟨80,80,3160,3160,5839468236,1,1⟩,⟨81,81,3200,3200,5904846159,1,1⟩,⟨82,82,3240,3240,5970218921,1,1⟩,⟨83,83,3280,3280,6035586689,1,1⟩],
  [⟨7,7,1155,1155,2532452812,1,1⟩,⟨8,8,1155,1155,2565239188,1,1⟩,⟨9,9,1155,1155,2598023345,1,1⟩,⟨10,10,1155,1155,2630805366,1,1⟩,⟨11,11,1155,1155,2663585330,1,1⟩,⟨12,12,1155,1155,2696363312,1,1⟩,⟨13,13,1155,1155,2729139384,1,1⟩,⟨14,14,1155,1155,2761913613,1,1⟩,⟨15,15,1155,1155,2794686064,1,1⟩,⟨16,16,1155,1155,2827456799,1,1⟩,⟨17,17,1155,1155,2860225877,1,1⟩,⟨18,18,1155,1155,2892993355,1,1⟩,⟨19,19,1155,1155,2925759286,1,1⟩,⟨20,20,1155,1155,2958523721,1,1⟩,⟨21,21,1155,1155,2991286710,1,1⟩,⟨22,22,1155,1155,3024048299,1,1⟩,⟨23,23,1155,1155,3056808534,1,1⟩,⟨24,24,1155,1155,3089567458,1,1⟩,⟨25,25,1155,1155,3122325112,1,1⟩,⟨26,26,1155,1155,3155081535,1,1⟩,⟨27,27,1155,1155,3187836766,1,1⟩,⟨28,28,1155,1155,3220590841,1,1⟩,⟨29,29,1155,1155,3253343795,1,1⟩,⟨30,30,1160,1160,3285875608,1,1⟩,⟨31,31,1200,1200,3316781852,1,1⟩,⟨32,32,1240,1240,3347530969,1,1⟩,⟨33,33,1280,1280,3378115339,1,1⟩,⟨34,34,1320,1320,3408529022,1,1⟩,⟨35,35,1360,1360,3438767476,1,1⟩,⟨36,36,1400,1400,3468827315,1,1⟩,⟨37,37,1440,1440,3498706123,1,1⟩,⟨38,38,1480,1480,3528402290,1,1⟩,⟨39,39,1520,1520,3557914879,1,1⟩,⟨40,40,1560,1560,3587243517,1,1⟩,⟨41,41,1600,1600,3616388302,1,1⟩,⟨42,42,1640,1640,3645349724,1,1⟩,⟨43,43,1680,1680,3711017862,1,1⟩,⟨44,44,1720,1720,3784163150,1,1⟩,⟨45,45,1760,1760,3857290202,1,1⟩,⟨46,46,1800,1800,3930400034,1,1⟩,⟨47,47,1840,1840,4003493590,1,1⟩,⟨48,48,1880,1880,4076571745,1,1⟩,⟨49,49,1920,1920,4149635314,1,1⟩,⟨50,50,1960,1960,4222685054,1,1⟩,⟨51,51,2000,2000,4295721669,1,1⟩,⟨52,52,2040,2040,4368745819,1,1⟩,⟨53,53,2080,2080,4441758118,1,1⟩,⟨54,54,2120,2120,4514759140,1,1⟩,⟨55,55,2160,2160,4587749425,1,1⟩,⟨56,56,2200,2200,4660729477,1,1⟩,⟨57,57,2240,2240,4733699769,1,1⟩,⟨58,58,2280,2280,4806660745,1,1⟩,⟨59,59,2320,2320,4879612823,1,1⟩,⟨60,60,2360,2360,4952556398,1,1⟩,⟨61,61,2400,2400,5025491838,1,1⟩,⟨62,62,2440,2440,5098419493,1,1⟩,⟨63,63,2480,2480,5171339692,1,1⟩,⟨64,64,2520,2520,5244252747,1,1⟩,⟨65,65,2560,2560,5317158951,1,1⟩,⟨66,66,2600,2600,5390058583,1,1⟩,⟨67,67,2640,2640,5462951904,1,1⟩,⟨68,68,2680,2680,5535839166,1,1⟩,⟨69,69,2720,2720,5608720603,1,1⟩,⟨70,70,2760,2760,5681596441,1,1⟩,⟨71,71,2800,2800,5754466891,1,1⟩,⟨72,72,2840,2840,5827332156,1,1⟩,⟨73,73,2880,2880,5900192428,1,1⟩,⟨74,74,2920,2920,5973047890,1,1⟩,⟨75,75,2960,2960,6045898715,1,1⟩,⟨76,76,3000,3000,6118745070,1,1⟩,⟨77,77,3040,3040,6191587111,1,1⟩,⟨78,78,3080,3080,6264424990,1,1⟩,⟨79,79,3120,3120,6337258850,1,1⟩,⟨80,80,3160,3160,6410088828,1,1⟩,⟨81,81,3200,3200,6482915055,1,1⟩,⟨82,82,3240,3240,6555737656,1,1⟩,⟨83,83,3280,3280,6628556750,1,1⟩]]
private theorem corner0g16_ok : scanChunk corner false 21 19 corner0g16 = true := by decide +kernel
private def corner0g18 : List (List Window) := [
  [⟨7,7,1221,1221,2791638061,1,1⟩,⟨8,8,1221,1221,2828355654,1,1⟩,⟨9,9,1221,1221,2865065610,1,1⟩,⟨10,10,1221,1221,2901768218,1,1⟩,⟨11,11,1221,1221,2938463754,1,1⟩,⟨12,12,1221,1221,2975152480,1,1⟩,⟨13,13,1221,1221,3011834644,1,1⟩,⟨14,14,1221,1221,3048510484,1,1⟩,⟨15,15,1221,1221,3085180224,1,1⟩,⟨16,16,1221,1221,3121844080,1,1⟩,⟨17,17,1221,1221,3158502257,1,1⟩,⟨18,18,1221,1221,3195154950,1,1⟩,⟨19,19,1221,1221,3231802346,1,1⟩,⟨20,20,1221,1221,3268444623,1,1⟩,⟨21,21,1221,1221,3305081951,1,1⟩,⟨22,22,1221,1221,3341714494,1,1⟩,⟨23,23,1221,1221,3378342405,1,1⟩,⟨24,24,1221,1221,3414965836,1,1⟩,⟨25,25,1221,1221,3451584928,1,1⟩,⟨26,26,1221,1221,3488199818,1,1⟩,⟨27,27,1221,1221,3524810636,1,1⟩,⟨28,28,1221,1221,3561417509,1,1⟩,⟨29,29,1221,1221,3598020558,1,1⟩,⟨30,30,1221,1221,3634619896,1,1⟩,⟨31,31,1221,1221,3671215636,1,1⟩,⟨32,32,1240,1240,3707703000,1,1⟩,⟨33,33,1280,1280,3743896766,1,1⟩,⟨34,34,1320,1320,3779848077,1,1⟩,⟨35,35,1360,1360,3815554687,1,1⟩,⟨36,36,1400,1400,3851015415,1,1⟩,⟨37,37,1440,1440,3886229958,1,1⟩,⟨38,38,1480,1480,3921198732,1,1⟩,⟨39,39,1520,1520,3955922739,1,1⟩,⟨40,40,1560,1560,3990403464,1,1⟩,⟨41,41,1600,1600,4024642780,1,1⟩,⟨42,42,1640,1640,4058642879,1,1⟩,⟨43,43,1680,1680,4092406210,1,1⟩,⟨44,44,1720,1720,4125935421,1,1⟩,⟨45,45,1760,1760,4182026964,1,1⟩,⟨46,46,1800,1800,4262909488,1,1⟩,⟨47,47,1840,1840,4343781272,1,1⟩,⟨48,48,1880,1880,4424642904,1,1⟩,⟨49,49,1920,1920,4505494930,1,1⟩,⟨50,50,1960,1960,4586337859,1,1⟩,⟨51,51,2000,2000,4667172164,1,1⟩,⟨52,52,2040,2040,4747998284,1,1⟩,⟨53,53,2080,2080,4828816631,1,1⟩,⟨54,54,2120,2120,4909627589,1,1⟩,⟨55,55,2160,2160,4990431516,1,1⟩,⟨56,56,2200,2200,5071228749,1,1⟩,⟨57,57,2240,2240,5152019603,1,1⟩,⟨58,58,2280,2280,5232804372,1,1⟩,⟨59,59,2320,2320,5313583336,1,1⟩,⟨60,60,2360,2360,5394356754,1,1⟩,⟨61,61,2400,2400,5475124872,1,1⟩,⟨62,62,2440,2440,5555887921,1,1⟩,⟨63,63,2480,2480,5636646119,1,1⟩,⟨64,64,2520,2520,5717399671,1,1⟩,⟨65,65,2560,2560,5798148772,1,1⟩,⟨66,66,2600,2600,5878893605,1,1⟩,⟨67,67,2640,2640,5959634343,1,1⟩,⟨68,68,2680,2680,6040371152,1,1⟩,⟨69,69,2720,2720,6121104185,1,1⟩,⟨70,70,2760,2760,6201833591,1,1⟩,⟨71,71,2800,2800,6282559510,1,1⟩,⟨72,72,2840,2840,6363282073,1,1⟩,⟨73,73,2880,2880,6444001408,1,1⟩,⟨74,74,2920,2920,6524717634,1,1⟩,⟨75,75,2960,2960,6605430866,1,1⟩,⟨76,76,3000,3000,6686141210,1,1⟩,⟨77,77,3040,3040,6766848772,1,1⟩,⟨78,78,3080,3080,6847553649,1,1⟩,⟨79,79,3120,3120,6928255935,1,1⟩,⟨80,80,3160,3160,7008955719,1,1⟩,⟨81,81,3200,3200,7089653087,1,1⟩,⟨82,82,3240,3240,7170348121,1,1⟩,⟨83,83,3280,3280,7251040898,1,1⟩],
  [⟨8,8,1287,1287,3110623853,1,1⟩,⟨9,9,1287,1287,3151585688,1,1⟩,⟨10,10,1287,1287,3192531642,1,1⟩,⟨11,11,1287,1287,3233462320,1,1⟩,⟨12,12,1287,1287,3274378294,1,1⟩,⟨13,13,1287,1287,3315280108,1,1⟩,⟨14,14,1287,1287,3356168280,1,1⟩,⟨15,15,1287,1287,3397043303,1,1⟩,⟨16,16,1287,1287,3437905646,1,1⟩,⟨17,17,1287,1287,3478755755,1,1⟩,⟨18,18,1287,1287,3519594056,1,1⟩,⟨19,19,1287,1287,3560420956,1,1⟩,⟨20,20,1287,1287,3601236843,1,1⟩,⟨21,21,1287,1287,3642042087,1,1⟩,⟨22,22,1287,1287,3682837041,1,1⟩,⟨23,23,1287,1287,3723622045,1,1⟩,⟨24,24,1287,1287,3764397420,1,1⟩,⟨25,25,1287,1287,3805163477,1,1⟩,⟨26,26,1287,1287,3845920512,1,1⟩,⟨27,27,1287,1287,3886668809,1,1⟩,⟨28,28,1287,1287,3927408640,1,1⟩,⟨29,29,1287,1287,3968140266,1,1⟩,⟨30,30,1287,1287,4008863936,1,1⟩,⟨31,31,1287,1287,4049579891,1,1⟩,⟨32,32,1287,1287,4090288361,1,1⟩,⟨33,33,1287,1287,4130989567,1,1⟩,⟨34,34,1320,1320,4172832319,1,1⟩,⟨35,35,1360,1360,4214617788,1,1⟩,⟨36,36,1400,1400,4256075987,1,1⟩,⟨37,37,1440,1440,4297209542,1,1⟩,⟨38,38,1480,1480,4338021637,1,1⟩,⟨39,39,1520,1520,4378515899,1,1⟩,⟨40,40,1560,1560,4418696298,1,1⟩,⟨41,41,1600,1600,4458567064,1,1⟩,⟨42,42,1640,1640,4498132628,1,1⟩,⟨43,43,1680,1680,4537397559,1,1⟩,⟨44,44,1720,1720,4576366528,1,1⟩,⟨45,45,1760,1760,4615044265,1,1⟩,⟨46,46,1800,1800,4653435533,1,1⟩,⟨47,47,1840,1840,4697973646,1,1⟩,⟨48,48,1880,1880,4787058060,1,1⟩,⟨49,49,1920,1920,4876136987,1,1⟩,⟨50,50,1960,1960,4965210721,1,1⟩,⟨51,51,2000,2000,5054279537,1,1⟩,⟨52,52,2040,2040,5143343691,1,1⟩,⟨53,53,2080,2080,5232403420,1,1⟩,⟨54,54,2120,2120,5321458948,1,1⟩,⟨55,55,2160,2160,5410510480,1,1⟩,⟨56,56,2200,2200,5499558212,1,1⟩,⟨57,57,2240,2240,5588602325,1,1⟩,⟨58,58,2280,2280,5677642989,1,1⟩,⟨59,59,2320,2320,5766680365,1,1⟩,⟨60,60,2360,2360,5855714601,1,1⟩,⟨61,61,2400,2400,5944745840,1,1⟩,⟨62,62,2440,2440,6033774213,1,1⟩,⟨63,63,2480,2480,6122799846,1,1⟩,⟨64,64,2520,2520,6211822857,1,1⟩,⟨65,65,2560,2560,6300843357,1,1⟩,⟨66,66,2600,2600,6389861450,1,1⟩,⟨67,67,2640,2640,6478877236,1,1⟩,⟨68,68,2680,2680,6567890809,1,1⟩,⟨69,69,2720,2720,6656902257,1,1⟩,⟨70,70,2760,2760,6745911665,1,1⟩,⟨71,71,2800,2800,6834919113,1,1⟩,⟨72,72,2840,2840,6923924675,1,1⟩,⟨73,73,2880,2880,7012928424,1,1⟩,⟨74,74,2920,2920,7101930428,1,1⟩,⟨75,75,2960,2960,7190930751,1,1⟩,⟨76,76,3000,3000,7279929456,1,1⟩,⟨77,77,3040,3040,7368926601,1,1⟩,⟨78,78,3080,3080,7457922242,1,1⟩,⟨79,79,3120,3120,7546916431,1,1⟩,⟨80,80,3160,3160,7635909221,1,1⟩,⟨81,81,3200,3200,7724900658,1,1⟩,⟨82,82,3240,3240,7813890790,1,1⟩,⟨83,83,3280,3280,7902879660,1,1⟩]]
private theorem corner0g18_ok : scanChunk corner false 23 21 corner0g18 = true := by decide +kernel
private def corner0g20 : List (List Window) := [
  [⟨8,8,1353,1353,3413204974,1,1⟩,⟨9,9,1353,1353,3458746861,1,1⟩,⟨10,10,1353,1353,3504260906,1,1⟩,⟨11,11,1353,1353,3549748181,1,1⟩,⟨12,12,1353,1353,3595209702,1,1⟩,⟨13,13,1353,1353,3640646434,1,1⟩,⟨14,14,1353,1353,3686059293,1,1⟩,⟨15,15,1353,1353,3731449150,1,1⟩,⟨16,16,1353,1353,3776816836,1,1⟩,⟨17,17,1353,1353,3822163140,1,1⟩,⟨18,18,1353,1353,3867488813,1,1⟩,⟨19,19,1353,1353,3912794573,1,1⟩,⟨20,20,1353,1353,3958081104,1,1⟩,⟨21,21,1353,1353,4003349058,1,1⟩,⟨22,22,1353,1353,4048599058,1,1⟩,⟨23,23,1353,1353,4093831699,1,1⟩,⟨24,24,1353,1353,4139047552,1,1⟩,⟨25,25,1353,1353,4184247159,1,1⟩,⟨26,26,1353,1353,4229431042,1,1⟩,⟨27,27,1353,1353,4274599700,1,1⟩,⟨28,28,1353,1353,4319753609,1,1⟩,⟨29,29,1353,1353,4364893229,1,1⟩,⟨30,30,1353,1353,4410018996,1,1⟩,⟨31,31,1353,1353,4455131334,1,1⟩,⟨32,32,1353,1353,4500230644,1,1⟩,⟨33,33,1353,1353,4545317316,1,1⟩,⟨34,34,1353,1353,4590391722,1,1⟩,⟨35,35,1360,1360,4636027448,1,1⟩,⟨36,36,1400,1400,4684112340,1,1⟩,⟨37,37,1440,1440,4731779244,1,1⟩,⟨38,38,1480,1480,4779034996,1,1⟩,⟨39,39,1520,1520,4825886651,1,1⟩,⟨40,40,1560,1560,4872341399,1,1⟩,⟨41,41,1600,1600,4918406504,1,1⟩,⟨42,42,1640,1640,4964089254,1,1⟩,⟨43,43,1680,1680,5009396917,1,1⟩,⟨44,44,1720,1720,5054336710,1,1⟩,⟨45,45,1760,1760,5098915774,1,1⟩,⟨46,46,1800,1800,5143141154,1,1⟩,⟨47,47,1840,1840,5187019782,1,1⟩,⟨48,48,1880,1880,5230558465,1,1⟩,⟨49,49,1920,1920,5273763880,1,1⟩,⟨50,50,1960,1960,5359097318,1,1⟩,⟨51,51,2000,2000,5456839498,1,1⟩,⟨52,52,2040,2040,5554579644,1,1⟩,⟨53,53,2080,2080,5652317861,1,1⟩,⟨54,54,2120,2120,5750054248,1,1⟩,⟨55,55,2160,2160,5847788896,1,1⟩,⟨56,56,2200,2200,5945521892,1,1⟩,⟨57,57,2240,2240,6043253314,1,1⟩,⟨58,58,2280,2280,6140983239,1,1⟩,⟨59,59,2320,2320,6238711737,1,1⟩,⟨60,60,2360,2360,6336438874,1,1⟩,⟨61,61,2400,2400,6434164712,1,1⟩,⟨62,62,2440,2440,6531889309,1,1⟩,⟨63,63,2480,2480,6629612720,1,1⟩,⟨64,64,2520,2520,6727334996,1,1⟩,⟨65,65,2560,2560,6825056188,1,1⟩,⟨66,66,2600,2600,6922776339,1,1⟩,⟨67,67,2640,2640,7020495495,1,1⟩,⟨68,68,2680,2680,7118213695,1,1⟩,⟨69,69,2720,2720,7215930979,1,1⟩,⟨70,70,2760,2760,7313647383,1,1⟩,⟨71,71,2800,2800,7411362943,1,1⟩,⟨72,72,2840,2840,7509077690,1,1⟩,⟨73,73,2880,2880,7606791658,1,1⟩,⟨74,74,2920,2920,7704504874,1,1⟩,⟨75,75,2960,2960,7802217368,1,1⟩,⟨76,76,3000,3000,7899929165,1,1⟩,⟨77,77,3040,3040,7997640293,1,1⟩,⟨78,78,3080,3080,8095350774,1,1⟩,⟨79,79,3120,3120,8193060633,1,1⟩,⟨80,80,3160,3160,8290769891,1,1⟩,⟨81,81,3200,3200,8388478568,1,1⟩,⟨82,82,3240,3240,8486186686,1,1⟩,⟨83,83,3280,3280,8583894263,1,1⟩],
  [⟨8,8,1419,1419,3737266181,1,1⟩,⟨9,9,1419,1419,3787716872,1,1⟩,⟨10,10,1419,1419,3838124297,1,1⟩,⟨11,11,1419,1419,3888490141,1,1⟩,⟨12,12,1419,1419,3938815998,1,1⟩,⟨13,13,1419,1419,3989103381,1,1⟩,⟨14,14,1419,1419,4039353728,1,1⟩,⟨15,15,1419,1419,4089568404,1,1⟩,⟨16,16,1419,1419,4139748707,1,1⟩,⟨17,17,1419,1419,4189895872,1,1⟩,⟨18,18,1419,1419,4240011074,1,1⟩,⟨19,19,1419,1419,4290095434,1,1⟩,⟨20,20,1419,1419,4340150019,1,1⟩,⟨21,21,1419,1419,4390175848,1,1⟩,⟨22,22,1419,1419,4440173893,1,1⟩,⟨23,23,1419,1419,4490145083,1,1⟩,⟨24,24,1419,1419,4540090303,1,1⟩,⟨25,25,1419,1419,4590010401,1,1⟩,⟨26,26,1419,1419,4639906189,1,1⟩,⟨27,27,1419,1419,4689778442,1,1⟩,⟨28,28,1419,1419,4739627903,1,1⟩,⟨29,29,1419,1419,4789455285,1,1⟩,⟨30,30,1419,1419,4839261268,1,1⟩,⟨31,31,1419,1419,4889046507,1,1⟩,⟨32,32,1419,1419,4938811629,1,1⟩,⟨33,33,1419,1419,4988557237,1,1⟩,⟨34,34,1419,1419,5038283907,1,1⟩,⟨35,35,1419,1419,5087992197,1,1⟩,⟨36,36,1419,1419,5137682638,1,1⟩,⟨37,37,1440,1440,5190009002,1,1⟩,⟨38,38,1480,1480,5244339504,1,1⟩,⟨39,39,1520,1520,5298165022,1,1⟩,⟨40,40,1560,1560,5351496824,1,1⟩,⟨41,41,1600,1600,5404345989,1,1⟩,⟨42,42,1640,1640,5456723376,1,1⟩,⟨43,43,1680,1680,5508639610,1,1⟩,⟨44,44,1720,1720,5560105061,1,1⟩,⟨45,45,1760,1760,5611129840,1,1⟩,⟨46,46,1800,1800,5661723789,1,1⟩,⟨47,47,1840,1840,5711896481,1,1⟩,⟨48,48,1880,1880,5761657222,1,1⟩,⟨49,49,1920,1920,5811015049,1,1⟩,⟨50,50,1960,1960,5859978735,1,1⟩,⟨51,51,2000,2000,5908556795,1,1⟩,⟨52,52,2040,2040,5981482661,1,1⟩,⟨53,53,2080,2080,6088338445,1,1⟩,⟨54,54,2120,2120,6195193836,1,1⟩,⟨55,55,2160,2160,6302048853,1,1⟩,⟨56,56,2200,2200,6408903516,1,1⟩,⟨57,57,2240,2240,6515757842,1,1⟩,⟨58,58,2280,2280,6622611847,1,1⟩,⟨59,59,2320,2320,6729465546,1,1⟩,⟨60,60,2360,2360,6836318955,1,1⟩,⟨61,61,2400,2400,6943172085,1,1⟩,⟨62,62,2440,2440,7050024950,1,1⟩,⟨63,63,2480,2480,7156877562,1,1⟩,⟨64,64,2520,2520,7263729932,1,1⟩,⟨65,65,2560,2560,7370582070,1,1⟩,⟨66,66,2600,2600,7477433987,1,1⟩,⟨67,67,2640,2640,7584285691,1,1⟩,⟨68,68,2680,2680,7691137192,1,1⟩,⟨69,69,2720,2720,7797988498,1,1⟩,⟨70,70,2760,2760,7904839616,1,1⟩,⟨71,71,2800,2800,8011690555,1,1⟩,⟨72,72,2840,2840,8118541322,1,1⟩,⟨73,73,2880,2880,8225391922,1,1⟩,⟨74,74,2920,2920,8332242363,1,1⟩,⟨75,75,2960,2960,8439092651,1,1⟩,⟨76,76,3000,3000,8545942791,1,1⟩,⟨77,77,3040,3040,8652792789,1,1⟩,⟨78,78,3080,3080,8759642650,1,1⟩,⟨79,79,3120,3120,8866492378,1,1⟩,⟨80,80,3160,3160,8973341980,1,1⟩,⟨81,81,3200,3200,9080191459,1,1⟩,⟨82,82,3240,3240,9187040819,1,1⟩,⟨83,83,3280,3280,9293890064,1,1⟩]]
private theorem corner0g20_ok : scanChunk corner false 25 23 corner0g20 = true := by decide +kernel
private def corner0g22 : List (List Window) := [
  [⟨9,9,1485,1485,4139663940,1,1⟩,⟨10,10,1485,1485,4195289423,1,1⟩,⟨11,11,1485,1485,4250855225,1,1⟩,⟨12,12,1485,1485,4306363657,1,1⟩,⟨13,13,1485,1485,4361816910,1,1⟩,⟨14,14,1485,1485,4417217061,1,1⟩,⟨15,15,1485,1485,4472566084,1,1⟩,⟨16,16,1485,1485,4527865854,1,1⟩,⟨17,17,1485,1485,4583118154,1,1⟩,⟨18,18,1485,1485,4638324679,1,1⟩,⟨19,19,1485,1485,4693487046,1,1⟩,⟨20,20,1485,1485,4748606793,1,1⟩,⟨21,21,1485,1485,4803685387,1,1⟩,⟨22,22,1485,1485,4858724228,1,1⟩,⟨23,23,1485,1485,4913724652,1,1⟩,⟨24,24,1485,1485,4968687934,1,1⟩,⟨25,25,1485,1485,5023615294,1,1⟩,⟨26,26,1485,1485,5078507897,1,1⟩,⟨27,27,1485,1485,5133366858,1,1⟩,⟨28,28,1485,1485,5188193244,1,1⟩,⟨29,29,1485,1485,5242988077,1,1⟩,⟨30,30,1485,1485,5297752337,1,1⟩,⟨31,31,1485,1485,5352486961,1,1⟩,⟨32,32,1485,1485,5407192850,1,1⟩,⟨33,33,1485,1485,5461870867,1,1⟩,⟨34,34,1485,1485,5516521841,1,1⟩,⟨35,35,1485,1485,5571146568,1,1⟩,⟨36,36,1485,1485,5625745812,1,1⟩,⟨37,37,1485,1485,5680320308,1,1⟩,⟨38,38,1485,1485,5734870763,1,1⟩,⟨39,39,1520,1520,5795419806,1,1⟩,⟨40,40,1560,1560,5856260473,1,1⟩,⟨41,41,1600,1600,5916511233,1,1⟩,⟨42,42,1640,1640,5976187343,1,1⟩,⟨43,43,1680,1680,6035303530,1,1⟩,⟨44,44,1720,1720,6093874010,1,1⟩,⟨45,45,1760,1760,6151912495,1,1⟩,⟨46,46,1800,1800,6209432210,1,1⟩,⟨47,47,1840,1840,6266445910,1,1⟩,⟨48,48,1880,1880,6322965895,1,1⟩,⟨49,49,1920,1920,6379004029,1,1⟩,⟨50,50,1960,1960,6434571752,1,1⟩,⟨51,51,2000,2000,6489680100,1,1⟩,⟨52,52,2040,2040,6544339722,1,1⟩,⟨53,53,2080,2080,6598560892,1,1⟩,⟨54,54,2120,2120,6656639953,1,1⟩,⟨55,55,2160,2160,6773054550,1,1⟩,⟨56,56,2200,2200,6889469131,1,1⟩,⟨57,57,2240,2240,7005883699,1,1⟩,⟨58,58,2280,2280,7122298253,1,1⟩,⟨59,59,2320,2320,7238712795,1,1⟩,⟨60,60,2360,2360,7355127324,1,1⟩,⟨61,61,2400,2400,7471541842,1,1⟩,⟨62,62,2440,2440,7587956350,1,1⟩,⟨63,63,2480,2480,7704370846,1,1⟩,⟨64,64,2520,2520,7820785333,1,1⟩,⟨65,65,2560,2560,7937199810,1,1⟩,⟨66,66,2600,2600,8053614278,1,1⟩,⟨67,67,2640,2640,8170028738,1,1⟩,⟨68,68,2680,2680,8286443189,1,1⟩,⟨69,69,2720,2720,8402857632,1,1⟩,⟨70,70,2760,2760,8519272067,1,1⟩,⟨71,71,2800,2800,8635686495,1,1⟩,⟨72,72,2840,2840,8752100915,1,1⟩,⟨73,73,2880,2880,8868515329,1,1⟩,⟨74,74,2920,2920,8984929737,1,1⟩,⟨75,75,2960,2960,9101344138,1,1⟩,⟨76,76,3000,3000,9217758533,1,1⟩,⟨77,77,3040,3040,9334172922,1,1⟩,⟨78,78,3080,3080,9450587306,1,1⟩,⟨79,79,3120,3120,9567001684,1,1⟩,⟨80,80,3160,3160,9683416057,1,1⟩,⟨81,81,3200,3200,9799830425,1,1⟩,⟨82,82,3240,3240,9916244788,1,1⟩,⟨83,83,3280,3280,10032659147,1,1⟩],
  [⟨9,9,1551,1551,4515753645,1,1⟩,⟨10,10,1551,1551,4576920350,1,1⟩,⟨11,11,1551,1551,4638006072,1,1⟩,⟨12,12,1551,1551,4699013971,1,1⟩,⟨13,13,1551,1551,4759947039,1,1⟩,⟨14,14,1551,1551,4820808114,1,1⟩,⟨15,15,1551,1551,4881599888,1,1⟩,⟨16,16,1551,1551,4942324918,1,1⟩,⟨17,17,1551,1551,5002985635,1,1⟩,⟨18,18,1551,1551,5063584350,1,1⟩,⟨19,19,1551,1551,5124123264,1,1⟩,⟨20,20,1551,1551,5184604469,1,1⟩,⟨21,21,1551,1551,5245029964,1,1⟩,⟨22,22,1551,1551,5305401652,1,1⟩,⟨23,23,1551,1551,5365721349,1,1⟩,⟨24,24,1551,1551,5425990788,1,1⟩,⟨25,25,1551,1551,5486211626,1,1⟩,⟨26,26,1551,1551,5546385447,1,1⟩,⟨27,27,1551,1551,5606513763,1,1⟩,⟨28,28,1551,1551,5666598024,1,1⟩,⟨29,29,1551,1551,5726639617,1,1⟩,⟨30,30,1551,1551,5786639868,1,1⟩,⟨31,31,1551,1551,5846600053,1,1⟩,⟨32,32,1551,1551,5906521389,1,1⟩,⟨33,33,1551,1551,5966405049,1,1⟩,⟨34,34,1551,1551,6026252154,1,1⟩,⟨35,35,1551,1551,6086063785,1,1⟩,⟨36,36,1551,1551,6145840975,1,1⟩,⟨37,37,1551,1551,6205584721,1,1⟩,⟨38,38,1551,1551,6265295979,1,1⟩,⟨39,39,1551,1551,6324975670,1,1⟩,⟨40,40,1560,1560,6386671002,1,1⟩,⟨41,41,1600,1600,6454969817,1,1⟩,⟨42,42,1640,1640,6522576379,1,1⟩,⟨43,43,1680,1680,6589510378,1,1⟩,⟨44,44,1720,1720,6655790653,1,1⟩,⟨45,45,1760,1760,6721435235,1,1⟩,⟨46,46,1800,1800,6786461391,1,1⟩,⟨47,47,1840,1840,6850885664,1,1⟩,⟨48,48,1880,1880,6914723909,1,1⟩,⟨49,49,1920,1920,6977991333,1,1⟩,⟨50,50,1960,1960,7040702523,1,1⟩,⟨51,51,2000,2000,7102871483,1,1⟩,⟨52,52,2040,2040,7164511662,1,1⟩,⟨53,53,2080,2080,7225635983,1,1⟩,⟨54,54,2120,2120,7286256869,1,1⟩,⟨55,55,2160,2160,7346386270,1,1⟩,⟨56,56,2200,2200,7406035684,1,1⟩,⟨57,57,2240,2240,7513383240,1,1⟩,⟨58,58,2280,2280,7639796670,1,1⟩,⟨59,59,2320,2320,7766209457,1,1⟩,⟨60,60,2360,2360,7892621633,1,1⟩,⟨61,61,2400,2400,8019033226,1,1⟩,⟨62,62,2440,2440,8145444263,1,1⟩,⟨63,63,2480,2480,8271854771,1,1⟩,⟨64,64,2520,2520,8398264773,1,1⟩,⟨65,65,2560,2560,8524674292,1,1⟩,⟨66,66,2600,2600,8651083348,1,1⟩,⟨67,67,2640,2640,8777491962,1,1⟩,⟨68,68,2680,2680,8903900152,1,1⟩,⟨69,69,2720,2720,9030307936,1,1⟩,⟨70,70,2760,2760,9156715332,1,1⟩,⟨71,71,2800,2800,9283122355,1,1⟩,⟨72,72,2840,2840,9409529020,1,1⟩,⟨73,73,2880,2880,9535935341,1,1⟩,⟨74,74,2920,2920,9662341332,1,1⟩,⟨75,75,2960,2960,9788747005,1,1⟩,⟨76,76,3000,3000,9915152373,1,1⟩,⟨77,77,3040,3040,10041557447,1,1⟩,⟨78,78,3080,3080,10167962239,1,1⟩,⟨79,79,3120,3120,10294366758,1,1⟩,⟨80,80,3160,3160,10420771014,1,1⟩,⟨81,81,3200,3200,10547175018,1,1⟩,⟨82,82,3240,3240,10673578777,1,1⟩,⟨83,83,3280,3280,10799982301,1,1⟩]]
private theorem corner0g22_ok : scanChunk corner false 27 25 corner0g22 = true := by decide +kernel
private def corner0g24 : List (List Window) := [
  [⟨9,9,1617,1617,4917146565,1,1⟩,⟨10,10,1617,1617,4984175476,1,1⟩,⟨11,11,1617,1617,5051099026,1,1⟩,⟨12,12,1617,1617,5117921347,1,1⟩,⟨13,13,1617,1617,5184646354,1,1⟩,⟨14,14,1617,1617,5251277756,1,1⟩,⟨15,15,1617,1617,5317819071,1,1⟩,⟨16,16,1617,1617,5384273640,1,1⟩,⟨17,17,1617,1617,5450644636,1,1⟩,⟨18,18,1617,1617,5516935074,1,1⟩,⟨19,19,1617,1617,5583147825,1,1⟩,⟨20,20,1617,1617,5649285620,1,1⟩,⟨21,21,1617,1617,5715351060,1,1⟩,⟨22,22,1617,1617,5781346627,1,1⟩,⟨23,23,1617,1617,5847274687,1,1⟩,⟨24,24,1617,1617,5913137497,1,1⟩,⟨25,25,1617,1617,5978937213,1,1⟩,⟨26,26,1617,1617,6044675897,1,1⟩,⟨27,27,1617,1617,6110355518,1,1⟩,⟨28,28,1617,1617,6175977960,1,1⟩,⟨29,29,1617,1617,6241545027,1,1⟩,⟨30,30,1617,1617,6307058445,1,1⟩,⟨31,31,1617,1617,6372519871,1,1⟩,⟨32,32,1617,1617,6437930888,1,1⟩,⟨33,33,1617,1617,6503293020,1,1⟩,⟨34,34,1617,1617,6568607724,1,1⟩,⟨35,35,1617,1617,6633876402,1,1⟩,⟨36,36,1617,1617,6699100398,1,1⟩,⟨37,37,1617,1617,6764281007,1,1⟩,⟨38,38,1617,1617,6829419469,1,1⟩,⟨39,39,1617,1617,6894516980,1,1⟩,⟨40,40,1617,1617,6959574688,1,1⟩,⟨41,41,1617,1617,7024593699,1,1⟩,⟨42,42,1640,1640,7095929489,1,1⟩,⟨43,43,1680,1680,7171326663,1,1⟩,⟨44,44,1720,1720,7245947846,1,1⟩,⟨45,45,1760,1760,7319816194,1,1⟩,⟨46,46,1800,1800,7392953756,1,1⟩,⟨47,47,1840,1840,7465381543,1,1⟩,⟨48,48,1880,1880,7537119591,1,1⟩,⟨49,49,1920,1920,7608187027,1,1⟩,⟨50,50,1960,1960,7678602119,1,1⟩,⟨51,51,2000,2000,7748382334,1,1⟩,⟨52,52,2040,2040,7817544379,1,1⟩,⟨53,53,2080,2080,7886104252,1,1⟩,⟨54,54,2120,2120,7954077280,1,1⟩,⟨55,55,2160,2160,8021478156,1,1⟩,⟨56,56,2200,2200,8088320976,1,1⟩,⟨57,57,2240,2240,8154619274,1,1⟩,⟨58,58,2280,2280,8220386048,1,1⟩,⟨59,59,2320,2320,8311698089,1,1⟩,⟨60,60,2360,2360,8448546308,1,1⟩,⟨61,61,2400,2400,8585392447,1,1⟩,⟨62,62,2440,2440,8722236606,1,1⟩,⟨63,63,2480,2480,8859078876,1,1⟩,⟨64,64,2520,2520,8995919343,1,1⟩,⟨65,65,2560,2560,9132758087,1,1⟩,⟨66,66,2600,2600,9269595187,1,1⟩,⟨67,67,2640,2640,9406430712,1,1⟩,⟨68,68,2680,2680,9543264731,1,1⟩,⟨69,69,2720,2720,9680097308,1,1⟩,⟨70,70,2760,2760,9816928504,1,1⟩,⟨71,71,2800,2800,9953758374,1,1⟩,⟨72,72,2840,2840,10090586973,1,1⟩,⟨73,73,2880,2880,10227414352,1,1⟩,⟨74,74,2920,2920,10364240559,1,1⟩,⟨75,75,2960,2960,10501065641,1,1⟩,⟨76,76,3000,3000,10637889640,1,1⟩,⟨77,77,3040,3040,10774712598,1,1⟩,⟨78,78,3080,3080,10911534553,1,1⟩,⟨79,79,3120,3120,11048355544,1,1⟩,⟨80,80,3160,3160,11185175606,1,1⟩,⟨81,81,3200,3200,11321994771,1,1⟩,⟨82,82,3240,3240,11458813074,1,1⟩,⟨83,83,3280,3280,11595630543,1,1⟩],
  [⟨10,10,1683,1683,5418206032,1,1⟩,⟨11,11,1683,1683,5491282822,1,1⟩,⟨12,12,1683,1683,5564232174,1,1⟩,⟨13,13,1683,1683,5637059038,1,1⟩,⟨14,14,1683,1683,5709768098,1,1⟩,⟨15,15,1683,1683,5782363800,1,1⟩,⟨16,16,1683,1683,5854850360,1,1⟩,⟨17,17,1683,1683,5927231781,1,1⟩,⟨18,18,1683,1683,5999511871,1,1⟩,⟨19,19,1683,1683,6071694246,1,1⟩,⟨20,20,1683,1683,6143782352,1,1⟩,⟨21,21,1683,1683,6215779469,1,1⟩,⟨22,22,1683,1683,6287688721,1,1⟩,⟨23,23,1683,1683,6359513090,1,1⟩,⟨24,24,1683,1683,6431255420,1,1⟩,⟨25,25,1683,1683,6502918425,1,1⟩,⟨26,26,1683,1683,6574504699,1,1⟩,⟨27,27,1683,1683,6646016723,1,1⟩,⟨28,28,1683,1683,6717456868,1,1⟩,⟨29,29,1683,1683,6788827402,1,1⟩,⟨30,30,1683,1683,6860130498,1,1⟩,⟨31,31,1683,1683,6931368238,1,1⟩,⟨32,32,1683,1683,7002542616,1,1⟩,⟨33,33,1683,1683,7073655544,1,1⟩,⟨34,34,1683,1683,7144708859,1,1⟩,⟨35,35,1683,1683,7215704320,1,1⟩,⟨36,36,1683,1683,7286643618,1,1⟩,⟨37,37,1683,1683,7357528379,1,1⟩,⟨38,38,1683,1683,7428360164,1,1⟩,⟨39,39,1683,1683,7499140473,1,1⟩,⟨40,40,1683,1683,7569870750,1,1⟩,⟨41,41,1683,1683,7640552386,1,1⟩,⟨42,42,1683,1683,7711186717,1,1⟩,⟨43,43,1683,1683,7781775032,1,1⟩,⟨44,44,1720,1720,7864385053,1,1⟩,⟨45,45,1760,1760,7947121071,1,1⟩,⟨46,46,1800,1800,8029000181,1,1⟩,⟨47,47,1840,1840,8110048619,1,1⟩,⟨48,48,1880,1880,8190291304,1,1⟩,⟨49,49,1920,1920,8269751922,1,1⟩,⟨50,50,1960,1960,8348453018,1,1⟩,⟨51,51,2000,2000,8426416065,1,1⟩,⟨52,52,2040,2040,8503661541,1,1⟩,⟨53,53,2080,2080,8580208986,1,1⟩,⟨54,54,2120,2120,8656077068,1,1⟩,⟨55,55,2160,2160,8731283631,1,1⟩,⟨56,56,2200,2200,8805845749,1,1⟩,⟨57,57,2240,2240,8879779773,1,1⟩,⟨58,58,2280,2280,8953101367,1,1⟩,⟨59,59,2320,2320,9025825555,1,1⟩,⟨60,60,2360,2360,9097966753,1,1⟩,⟨61,61,2400,2400,9170353946,1,1⟩,⟨62,62,2440,2440,9318069705,1,1⟩,⟨63,63,2480,2480,9465781293,1,1⟩,⟨64,64,2520,2520,9613488902,1,1⟩,⟨65,65,2560,2560,9761192713,1,1⟩,⟨66,66,2600,2600,9908892895,1,1⟩,⟨67,67,2640,2640,10056589609,1,1⟩,⟨68,68,2680,2680,10204283005,1,1⟩,⟨69,69,2720,2720,10351973225,1,1⟩,⟨70,70,2760,2760,10499660403,1,1⟩,⟨71,71,2800,2800,10647344665,1,1⟩,⟨72,72,2840,2840,10795026132,1,1⟩,⟨73,73,2880,2880,10942704917,1,1⟩,⟨74,74,2920,2920,11090381126,1,1⟩,⟨75,75,2960,2960,11238054861,1,1⟩,⟨76,76,3000,3000,11385726219,1,1⟩,⟨77,77,3040,3040,11533395290,1,1⟩,⟨78,78,3080,3080,11681062163,1,1⟩,⟨79,79,3120,3120,11828726917,1,1⟩,⟨80,80,3160,3160,11976389633,1,1⟩,⟨81,81,3200,3200,12124050385,1,1⟩,⟨82,82,3240,3240,12271709243,1,1⟩,⟨83,83,3280,3280,12419366276,1,1⟩]]
private theorem corner0g24_ok : scanChunk corner false 29 27 corner0g24 = true := by decide +kernel
private def corner0g26 : List (List Window) := [
  [⟨10,10,1749,1749,5880155092,1,1⟩,⟨11,11,1749,1749,5959697761,1,1⟩,⟨12,12,1749,1749,6039084148,1,1⟩,⟨13,13,1749,1749,6118320338,1,1⟩,⟨14,14,1749,1749,6197412092,1,1⟩,⟨15,15,1749,1749,6276364869,1,1⟩,⟨16,16,1749,1749,6355183850,1,1⟩,⟨17,17,1749,1749,6433873952,1,1⟩,⟨18,18,1749,1749,6512439846,1,1⟩,⟨19,19,1749,1749,6590885975,1,1⟩,⟨20,20,1749,1749,6669216565,1,1⟩,⟨21,21,1749,1749,6747435638,1,1⟩,⟨22,22,1749,1749,6825547030,1,1⟩,⟨23,23,1749,1749,6903554396,1,1⟩,⟨24,24,1749,1749,6981461222,1,1⟩,⟨25,25,1749,1749,7059270837,1,1⟩,⟨26,26,1749,1749,7136986421,1,1⟩,⟨27,27,1749,1749,7214611012,1,1⟩,⟨28,28,1749,1749,7292147516,1,1⟩,⟨29,29,1749,1749,7369598714,1,1⟩,⟨30,30,1749,1749,7446967266,1,1⟩,⟨31,31,1749,1749,7524255724,1,1⟩,⟨32,32,1749,1749,7601466529,1,1⟩,⟨33,33,1749,1749,7678602024,1,1⟩,⟨34,34,1749,1749,7755664456,1,1⟩,⟨35,35,1749,1749,7832655982,1,1⟩,⟨36,36,1749,1749,7909578672,1,1⟩,⟨37,37,1749,1749,7986434516,1,1⟩,⟨38,38,1749,1749,8063225424,1,1⟩,⟨39,39,1749,1749,8139953235,1,1⟩,⟨40,40,1749,1749,8216619716,1,1⟩,⟨41,41,1749,1749,8293226568,1,1⟩,⟨42,42,1749,1749,8369775428,1,1⟩,⟨43,43,1749,1749,8446267874,1,1⟩,⟨44,44,1749,1749,8522705423,1,1⟩,⟨45,45,1760,1760,8603363846,1,1⟩,⟨46,46,1800,1800,8694640779,1,1⟩,⟨47,47,1840,1840,8784952093,1,1⟩,⟨48,48,1880,1880,8874328361,1,1⟩,⟨49,49,1920,1920,8962798547,1,1⟩,⟨50,50,1960,1960,9050390126,1,1⟩,⟨51,51,2000,2000,9137129186,1,1⟩,⟨52,52,2040,2040,9223040531,1,1⟩,⟨53,53,2080,2080,9308147767,1,1⟩,⟨54,54,2120,2120,9392473379,1,1⟩,⟨55,55,2160,2160,9476038813,1,1⟩,⟨56,56,2200,2200,9558864535,1,1⟩,⟨57,57,2240,2240,9640970099,1,1⟩,⟨58,58,2280,2280,9722374200,1,1⟩,⟨59,59,2320,2320,9803094728,1,1⟩,⟨60,60,2360,2360,9883148818,1,1⟩,⟨61,61,2400,2400,9962552890,1,1⟩,⟨62,62,2440,2440,10041322696,1,1⟩,⟨63,63,2480,2480,10119473353,1,1⟩,⟨64,64,2520,2520,10250703059,1,1⟩,⟨65,65,2560,2560,10409709599,1,1⟩,⟨66,66,2600,2600,10568709653,1,1⟩,⟨67,67,2640,2640,10727703511,1,1⟩,⟨68,68,2680,2680,10886691444,1,1⟩,⟨69,69,2720,2720,11045673707,1,1⟩,⟨70,70,2760,2760,11204650542,1,1⟩,⟨71,71,2800,2800,11363622177,1,1⟩,⟨72,72,2840,2840,11522588827,1,1⟩,⟨73,73,2880,2880,11681550695,1,1⟩,⟨74,74,2920,2920,11840507975,1,1⟩,⟨75,75,2960,2960,11999460847,1,1⟩,⟨76,76,3000,3000,12158409486,1,1⟩,⟨77,77,3040,3040,12317354055,1,1⟩,⟨78,78,3080,3080,12476294710,1,1⟩,⟨79,79,3120,3120,12635231598,1,1⟩,⟨80,80,3160,3160,12794164860,1,1⟩,⟨81,81,3200,3200,12953094629,1,1⟩,⟨82,82,3240,3240,13112021033,1,1⟩,⟨83,83,3280,3280,13270944192,1,1⟩],
  [⟨10,10,1815,1815,6371157015,1,1⟩,⟨11,11,1815,1815,6457475271,1,1⟩,⟨12,12,1815,1815,6543605948,1,1⟩,⟨13,13,1815,1815,6629556359,1,1⟩,⟨14,14,1815,1815,6715333424,1,1⟩,⟨15,15,1815,1815,6800943702,1,1⟩,⟨16,16,1815,1815,6886393415,1,1⟩,⟨17,17,1815,1815,6971688465,1,1⟩,⟨18,18,1815,1815,7056834462,1,1⟩,⟨19,19,1815,1815,7141836736,1,1⟩,⟨20,20,1815,1815,7226700359,1,1⟩,⟨21,21,1815,1815,7311430158,1,1⟩,⟨22,22,1815,1815,7396030733,1,1⟩,⟨23,23,1815,1815,7480506469,1,1⟩,⟨24,24,1815,1815,7564861548,1,1⟩,⟨25,25,1815,1815,7649099960,1,1⟩,⟨26,26,1815,1815,7733225520,1,1⟩,⟨27,27,1815,1815,7817241870,1,1⟩,⟨28,28,1815,1815,7901152495,1,1⟩,⟨29,29,1815,1815,7984960726,1,1⟩,⟨30,30,1815,1815,8068669756,1,1⟩,⟨31,31,1815,1815,8152282639,1,1⟩,⟨32,32,1815,1815,8235802305,1,1⟩,⟨33,33,1815,1815,8319231560,1,1⟩,⟨34,34,1815,1815,8402573098,1,1⟩,⟨35,35,1815,1815,8485829503,1,1⟩,⟨36,36,1815,1815,8569003257,1,1⟩,⟨37,37,1815,1815,8652096743,1,1⟩,⟨38,38,1815,1815,8735112252,1,1⟩,⟨39,39,1815,1815,8818051986,1,1⟩,⟨40,40,1815,1815,8900918064,1,1⟩,⟨41,41,1815,1815,8983712523,1,1⟩,⟨42,42,1815,1815,9066437326,1,1⟩,⟨43,43,1815,1815,9149094363,1,1⟩,⟨44,44,1815,1815,9231685453,1,1⟩,⟨45,45,1815,1815,9314212350,1,1⟩,⟨46,46,1815,1815,9396676747,1,1⟩,⟨47,47,1840,1840,9490107938,1,1⟩,⟨48,48,1880,1880,9589271738,1,1⟩,⟨49,49,1920,1920,9687391916,1,1⟩,⟨50,50,1960,1960,9784501601,1,1⟩,⟨51,51,2000,2000,9880632169,1,1⟩,⟨52,52,2040,2040,9975813365,1,1⟩,⟨53,53,2080,2080,10070073428,1,1⟩,⟨54,54,2120,2120,10163439195,1,1⟩,⟨55,55,2160,2160,10255936198,1,1⟩,⟨56,56,2200,2200,10347588753,1,1⟩,⟨57,57,2240,2240,10438420041,1,1⟩,⟨58,58,2280,2280,10528452182,1,1⟩,⟨59,59,2320,2320,10617706303,1,1⟩,⟨60,60,2360,2360,10706202600,1,1⟩,⟨61,61,2400,2400,10793960395,1,1⟩,⟨62,62,2440,2440,10880998189,1,1⟩,⟨63,63,2480,2480,10967333712,1,1⟩,⟨64,64,2520,2520,11052983967,1,1⟩,⟨65,65,2560,2560,11137965270,1,1⟩,⟨66,66,2600,2600,11248769473,1,1⟩,⟨67,67,2640,2640,11419498268,1,1⟩,⟨68,68,2680,2680,11590217664,1,1⟩,⟨69,69,2720,2720,11760928069,1,1⟩,⟨70,70,2760,2760,11931629870,1,1⟩,⟨71,71,2800,2800,12102323431,1,1⟩,⟨72,72,2840,2840,12273009096,1,1⟩,⟨73,73,2880,2880,12443687189,1,1⟩,⟨74,74,2920,2920,12614358018,1,1⟩,⟨75,75,2960,2960,12785021874,1,1⟩,⟨76,76,3000,3000,12955679032,1,1⟩,⟨77,77,3040,3040,13126329754,1,1⟩,⟨78,78,3080,3080,13296974287,1,1⟩,⟨79,79,3120,3120,13467612867,1,1⟩,⟨80,80,3160,3160,13638245717,1,1⟩,⟨81,81,3200,3200,13808873050,1,1⟩,⟨82,82,3240,3240,13979495067,1,1⟩,⟨83,83,3280,3280,14150111961,1,1⟩]]
private theorem corner0g26_ok : scanChunk corner false 31 29 corner0g26 = true := by decide +kernel
private def corner0g28 : List (List Window) := [
  [⟨11,11,1881,1881,6985737770,1,1⟩,⟨12,12,1881,1881,7078917198,1,1⟩,⟨13,13,1881,1881,7171884104,1,1⟩,⟨14,14,1881,1881,7264646647,1,1⟩,⟨15,15,1881,1881,7357212557,1,1⟩,⟨16,16,1881,1881,7449589163,1,1⟩,⟨17,17,1881,1881,7541783421,1,1⟩,⟨18,18,1881,1881,7633801940,1,1⟩,⟨19,19,1881,1881,7725650997,1,1⟩,⟨20,20,1881,1881,7817336567,1,1⟩,⟨21,21,1881,1881,7908864335,1,1⟩,⟨22,22,1881,1881,8000239717,1,1⟩,⟨23,23,1881,1881,8091467875,1,1⟩,⟨24,24,1881,1881,8182553735,1,1⟩,⟨25,25,1881,1881,8273501995,1,1⟩,⟨26,26,1881,1881,8364317145,1,1⟩,⟨27,27,1881,1881,8455003474,1,1⟩,⟨28,28,1881,1881,8545565082,1,1⟩,⟨29,29,1881,1881,8636005894,1,1⟩,⟨30,30,1881,1881,8726329664,1,1⟩,⟨31,31,1881,1881,8816539992,1,1⟩,⟨32,32,1881,1881,8906640322,1,1⟩,⟨33,33,1881,1881,8996633961,1,1⟩,⟨34,34,1881,1881,9086524079,1,1⟩,⟨35,35,1881,1881,9176313717,1,1⟩,⟨36,36,1881,1881,9266005796,1,1⟩,⟨37,37,1881,1881,9355603123,1,1⟩,⟨38,38,1881,1881,9445108394,1,1⟩,⟨39,39,1881,1881,9534524201,1,1⟩,⟨40,40,1881,1881,9623853039,1,1⟩,⟨41,41,1881,1881,9713097306,1,1⟩,⟨42,42,1881,1881,9802259313,1,1⟩,⟨43,43,1881,1881,9891341283,1,1⟩,⟨44,44,1881,1881,9980345361,1,1⟩,⟨45,45,1881,1881,10069273612,1,1⟩,⟨46,46,1881,1881,10158128027,1,1⟩,⟨47,47,1881,1881,10246910526,1,1⟩,⟨48,48,1881,1881,10335622964,1,1⟩,⟨49,49,1920,1920,10443550112,1,1⟩,⟨50,50,1960,1960,10550829492,1,1⟩,⟨51,51,2000,2000,10656990137,1,1⟩,⟨52,52,2040,2040,10762067417,1,1⟩,⟨53,53,2080,2080,10866094831,1,1⟩,⟨54,54,2120,2120,10969104143,1,1⟩,⟨55,55,2160,2160,11071125512,1,1⟩,⟨56,56,2200,2200,11172187598,1,1⟩,⟨57,57,2240,2240,11272317674,1,1⟩,⟨58,58,2280,2280,11371541715,1,1⟩,⟨59,59,2320,2320,11469884486,1,1⟩,⟨60,60,2360,2360,11567369621,1,1⟩,⟨61,61,2400,2400,11664019692,1,1⟩,⟨62,62,2440,2440,11759856282,1,1⟩,⟨63,63,2480,2480,11854900039,1,1⟩,⟨64,64,2520,2520,11949170738,1,1⟩,⟨65,65,2560,2560,12042687329,1,1⟩,⟨66,66,2600,2600,12135467987,1,1⟩,⟨67,67,2640,2640,12227530154,1,1⟩,⟨68,68,2680,2680,12318890583,1,1⟩,⟨69,69,2720,2720,12497457493,1,1⟩,⟨70,70,2760,2760,12680321345,1,1⟩,⟨71,71,2800,2800,12863173097,1,1⟩,⟨72,72,2840,2840,13046013259,1,1⟩,⟨73,73,2880,2880,13228842310,1,1⟩,⟨74,74,2920,2920,13411660704,1,1⟩,⟨75,75,2960,2960,13594468873,1,1⟩,⟨76,76,3000,3000,13777267222,1,1⟩,⟨77,77,3040,3040,13960056138,1,1⟩,⟨78,78,3080,3080,14142835986,1,1⟩,⟨79,79,3120,3120,14325607114,1,1⟩,⟨80,80,3160,3160,14508369851,1,1⟩,⟨81,81,3200,3200,14691124510,1,1⟩,⟨82,82,3240,3240,14873871389,1,1⟩,⟨83,83,3280,3280,15056610771,1,1⟩],
  [⟨11,11,1947,1947,7545598760,5,5⟩,⟨12,12,1947,1947,7646128630,5,5⟩,⟨13,13,1947,1947,7746411714,1,1⟩,⟨14,14,1947,1947,7846457475,1,1⟩,⟨15,15,1947,1947,7946274875,1,1⟩,⟨16,16,1947,1947,8045872415,1,1⟩,⟨17,17,1947,1947,8145258159,1,1⟩,⟨18,18,1947,1947,8244439767,1,1⟩,⟨19,19,1947,1947,8343424519,1,1⟩,⟨20,20,1947,1947,8442219340,1,1⟩,⟨21,21,1947,1947,8540830819,1,1⟩,⟨22,22,1947,1947,8639265237,1,1⟩,⟨23,23,1947,1947,8737528576,1,1⟩,⟨24,24,1947,1947,8835626544,1,1⟩,⟨25,25,1947,1947,8933564590,1,1⟩,⟨26,26,1947,1947,9031347916,1,1⟩,⟨27,27,1947,1947,9128981493,1,1⟩,⟨28,28,1947,1947,9226470076,1,1⟩,⟨29,29,1947,1947,9323818213,1,1⟩,⟨30,30,1947,1947,9421030257,1,1⟩,⟨31,31,1947,1947,9518110378,1,1⟩,⟨32,32,1947,1947,9615062573,1,1⟩,⟨33,33,1947,1947,9711890672,1,1⟩,⟨34,34,1947,1947,9808598351,1,1⟩,⟨35,35,1947,1947,9905189136,1,1⟩,⟨36,36,1947,1947,10001666415,1,1⟩,⟨37,37,1947,1947,10098033441,1,1⟩,⟨38,38,1947,1947,10194293340,1,1⟩,⟨39,39,1947,1947,10290449118,1,1⟩,⟨40,40,1947,1947,10386503669,1,1⟩,⟨41,41,1947,1947,10482459773,1,1⟩,⟨42,42,1947,1947,10578320111,1,1⟩,⟨43,43,1947,1947,10674087262,1,1⟩,⟨44,44,1947,1947,10769763713,1,1⟩,⟨45,45,1947,1947,10865351858,1,1⟩,⟨46,46,1947,1947,10960854010,1,1⟩,⟨47,47,1947,1947,11056272395,1,1⟩,⟨48,48,1947,1947,11151609165,1,1⟩,⟨49,49,1947,1947,11246866395,1,1⟩,⟨50,50,1960,1960,11349370212,1,1⟩,⟨51,51,2000,2000,11466223394,1,1⟩,⟨52,52,2040,2040,11581846000,1,1⟩,⟨53,53,2080,2080,11696277477,1,1⟩,⟨54,54,2120,2120,11809555153,1,1⟩,⟨55,55,2160,2160,11921714396,1,1⟩,⟨56,56,2200,2200,12032788759,1,1⟩,⟨57,57,2240,2240,12142810109,1,1⟩,⟨58,58,2280,2280,12251808746,1,1⟩,⟨59,59,2320,2320,12359813510,1,1⟩,⟨60,60,2360,2360,12466851878,1,1⟩,⟨61,61,2400,2400,12572950057,1,1⟩,⟨62,62,2440,2440,12678133064,1,1⟩,⟨63,63,2480,2480,12782424802,1,1⟩,⟨64,64,2520,2520,12885848128,1,1⟩,⟨65,65,2560,2560,12988424922,1,1⟩,⟨66,66,2600,2600,13090176136,1,1⟩,⟨67,67,2640,2640,13191121861,1,1⟩,⟨68,68,2680,2680,13291281365,1,1⟩,⟨69,69,2720,2720,13390673148,1,1⟩,⟨70,70,2760,2760,13489314982,1,1⟩,⟨71,71,2800,2800,13645888435,1,1⟩,⟨72,72,2840,2840,13841320356,1,1⟩,⟨73,73,2880,2880,14036736816,1,1⟩,⟨74,74,2920,2920,14232138452,1,1⟩,⟨75,75,2960,2960,14427525866,1,1⟩,⟨76,76,3000,3000,14622899628,1,1⟩,⟨77,77,3040,3040,14818260278,1,1⟩,⟨78,78,3080,3080,15013608328,1,1⟩,⟨79,79,3120,3120,15208944264,1,1⟩,⟨80,80,3160,3160,15404268546,1,1⟩,⟨81,81,3200,3200,15599581611,1,1⟩,⟨82,82,3240,3240,15794883877,1,1⟩,⟨83,83,3280,3280,15990175739,1,1⟩]]
private theorem corner0g28_ok : scanChunk corner false 33 31 corner0g28 = true := by decide +kernel
private def corner0g30 : List (List Window) := [
  [⟨11,11,2013,2013,8130678240,5,5⟩,⟨12,12,2013,2013,8238813340,5,5⟩,⟨13,13,2013,2013,8346665178,5,5⟩,⟨14,14,2013,2013,8454244595,5,5⟩,⟨15,15,2013,2013,8561561861,5,5⟩,⟨16,16,2013,2013,8668626711,5,5⟩,⟨17,17,2013,2013,8775448385,5,5⟩,⟨18,18,2013,2013,8882035656,1,1⟩,⟨19,19,2013,2013,8988396863,1,1⟩,⟨20,20,2013,2013,9094539937,1,1⟩,⟨21,21,2013,2013,9200472429,1,1⟩,⟨22,22,2013,2013,9306201529,1,1⟩,⟨23,23,2013,2013,9411734092,1,1⟩,⟨24,24,2013,2013,9517076655,1,1⟩,⟨25,25,2013,2013,9622235461,1,1⟩,⟨26,26,2013,2013,9727216467,1,1⟩,⟨27,27,2013,2013,9832025369,1,1⟩,⟨28,28,2013,2013,9936667613,1,1⟩,⟨29,29,2013,2013,10041148410,1,1⟩,⟨30,30,2013,2013,10145472748,1,1⟩,⟨31,31,2013,2013,10249645403,1,1⟩,⟨32,32,2013,2013,10353670955,1,1⟩,⟨33,33,2013,2013,10457553793,1,1⟩,⟨34,34,2013,2013,10561298128,1,1⟩,⟨35,35,2013,2013,10664908003,1,1⟩,⟨36,36,2013,2013,10768387299,1,1⟩,⟨37,37,2013,2013,10871739744,1,1⟩,⟨38,38,2013,2013,10974968921,1,1⟩,⟨39,39,2013,2013,11078078278,1,1⟩,⟨40,40,2013,2013,11181071129,1,1⟩,⟨41,41,2013,2013,11283950663,1,1⟩,⟨42,42,2013,2013,11386719953,1,1⟩,⟨43,43,2013,2013,11489381957,1,1⟩,⟨44,44,2013,2013,11591939525,1,1⟩,⟨45,45,2013,2013,11694395404,1,1⟩,⟨46,46,2013,2013,11796752246,1,1⟩,⟨47,47,2013,2013,11899012604,1,1⟩,⟨48,48,2013,2013,12001178946,1,1⟩,⟨49,49,2013,2013,12103253652,1,1⟩,⟨50,50,2013,2013,12205239022,1,1⟩,⟨51,51,2013,2013,12307137277,1,1⟩,⟨52,52,2040,2040,12425674871,1,1⟩,⟨53,53,2080,2080,12551128018,1,1⟩,⟨54,54,2120,2120,12675278700,1,1⟩,⟨55,55,2160,2160,12798168171,1,1⟩,⟨56,56,2200,2200,12919835496,1,1⟩,⟨57,57,2240,2240,13040317713,1,1⟩,⟨58,58,2280,2280,13159649979,1,1⟩,⟨59,59,2320,2320,13277865706,1,1⟩,⟨60,60,2360,2360,13394996679,1,1⟩,⟨61,61,2400,2400,13511073166,1,1⟩,⟨62,62,2440,2440,13626124024,1,1⟩,⟨63,63,2480,2480,13740176782,1,1⟩,⟨64,64,2520,2520,13853257737,1,1⟩,⟨65,65,2560,2560,13965392023,1,1⟩,⟨66,66,2600,2600,14076603684,1,1⟩,⟨67,67,2640,2640,14186915745,1,1⟩,⟨68,68,2680,2680,14296350265,1,1⟩,⟨69,69,2720,2720,14404928402,1,1⟩,⟨70,70,2760,2760,14512670456,1,1⟩,⟨71,71,2800,2800,14619595924,1,1⟩,⟨72,72,2840,2840,14725723541,1,1⟩,⟨73,73,2880,2880,14856685249,1,1⟩,⟨74,74,2920,2920,15064991844,1,1⟩,⟨75,75,2960,2960,15273279366,1,1⟩,⟨76,76,3000,3000,15481548583,1,1⟩,⟨77,77,3040,3040,15689800225,1,1⟩,⟨78,78,3080,3080,15898034982,1,1⟩,⟨79,79,3120,3120,16106253509,1,1⟩,⟨80,80,3160,3160,16314456428,1,1⟩,⟨81,81,3200,3200,16522644329,1,1⟩,⟨82,82,3240,3240,16730817771,1,1⟩,⟨83,83,3280,3280,16938977290,1,1⟩],
  [⟨12,12,2079,2079,8880652471,6,6⟩,⟨13,13,2079,2079,8996456995,6,6⟩,⟨14,14,2079,2079,9111953095,5,5⟩,⟨15,15,2079,2079,9227152353,5,5⟩,⟨16,16,2079,2079,9342065750,5,5⟩,⟨17,17,2079,2079,9456703707,5,5⟩,⟨18,18,2079,2079,9571076121,5,5⟩,⟨19,19,2079,2079,9685192400,5,5⟩,⟨20,20,2079,2079,9799061492,5,5⟩,⟨21,21,2079,2079,9912691915,5,5⟩,⟨22,22,2079,2079,10026091785,5,5⟩,⟨23,23,2079,2079,10139268837,1,1⟩,⟨24,24,2079,2079,10252230451,1,1⟩,⟨25,25,2079,2079,10364983669,1,1⟩,⟨26,26,2079,2079,10477535221,1,1⟩,⟨27,27,2079,2079,10589891536,1,1⟩,⟨28,28,2079,2079,10702058763,1,1⟩,⟨29,29,2079,2079,10814042786,1,1⟩,⟨30,30,2079,2079,10925849239,1,1⟩,⟨31,31,2079,2079,11037483517,1,1⟩,⟨32,32,2079,2079,11148950793,1,1⟩,⟨33,33,2079,2079,11260256026,1,1⟩,⟨34,34,2079,2079,11371403974,1,1⟩,⟨35,35,2079,2079,11482399205,1,1⟩,⟨36,36,2079,2079,11593246105,1,1⟩,⟨37,37,2079,2079,11703948889,1,1⟩,⟨38,38,2079,2079,11814511608,1,1⟩,⟨39,39,2079,2079,11924938158,1,1⟩,⟨40,40,2079,2079,12035232287,1,1⟩,⟨41,41,2079,2079,12145397602,1,1⟩,⟨42,42,2079,2079,12255437577,1,1⟩,⟨43,43,2079,2079,12365355559,1,1⟩,⟨44,44,2079,2079,12475154772,1,1⟩,⟨45,45,2079,2079,12584838325,1,1⟩,⟨46,46,2079,2079,12694409216,1,1⟩,⟨47,47,2079,2079,12803870337,1,1⟩,⟨48,48,2079,2079,12913224479,1,1⟩,⟨49,49,2079,2079,13022474338,1,1⟩,⟨50,50,2079,2079,13131622517,1,1⟩,⟨51,51,2079,2079,13240671529,1,1⟩,⟨52,52,2079,2079,13349623806,1,1⟩,⟨53,53,2080,2080,13459174389,1,1⟩,⟨54,54,2120,2120,13594952493,1,1⟩,⟨55,55,2160,2160,13729314184,1,1⟩,⟨56,56,2200,2200,13862304628,1,1⟩,⟨57,57,2240,2240,13993966582,1,1⟩,⟨58,58,2280,2280,14124340571,1,1⟩,⟨59,59,2320,2320,14253465048,1,1⟩,⟨60,60,2360,2360,14381376546,1,1⟩,⟨61,61,2400,2400,14508109808,1,1⟩,⟨62,62,2440,2440,14633697911,1,1⟩,⟨63,63,2480,2480,14758172375,1,1⟩,⟨64,64,2520,2520,14881563269,1,1⟩,⟨65,65,2560,2560,15003899300,1,1⟩,⟨66,66,2600,2600,15125207902,1,1⟩,⟨67,67,2640,2640,15245515314,1,1⟩,⟨68,68,2680,2680,15364846652,1,1⟩,⟨69,69,2720,2720,15483225976,1,1⟩,⟨70,70,2760,2760,15600676355,1,1⟩,⟨71,71,2800,2800,15717219919,1,1⟩,⟨72,72,2840,2840,15832877917,1,1⟩,⟨73,73,2880,2880,15947670763,1,1⟩,⟨74,74,2920,2920,16061618083,1,1⟩,⟨75,75,2960,2960,16174738758,1,1⟩,⟨76,76,3000,3000,16385167324,1,1⟩,⟨77,77,3040,3040,16606978610,1,1⟩,⟨78,78,3080,3080,16828768059,1,1⟩,⟨79,79,3120,3120,17050536525,1,1⟩,⟨80,80,3160,3160,17272284814,1,1⟩,⟨81,81,3200,3200,17494013695,1,1⟩,⟨82,82,3240,3240,17715723896,5,5⟩,⟨83,83,3280,3280,17937416110,5,5⟩]]
private theorem corner0g30_ok : scanChunk corner false 35 33 corner0g30 = true := by decide +kernel
private def corner0g32 : List (List Window) := [
  [⟨12,12,2145,2145,9550145145,6,6⟩,⟨13,13,2145,2145,9674150246,6,6⟩,⟨14,14,2145,2145,9797809091,6,6⟩,⟨15,15,2145,2145,9921134628,6,6⟩,⟨16,16,2145,2145,10044139134,6,6⟩,⟨17,17,2145,2145,10166834260,6,6⟩,⟨18,18,2145,2145,10289231075,6,6⟩,⟨19,19,2145,2145,10411340100,5,5⟩,⟨20,20,2145,2145,10533171343,5,5⟩,⟨21,21,2145,2145,10654734333,5,5⟩,⟨22,22,2145,2145,10776038149,5,5⟩,⟨23,23,2145,2145,10897091446,5,5⟩,⟨24,24,2145,2145,11017902481,5,5⟩,⟨25,25,2145,2145,11138479137,5,5⟩,⟨26,26,2145,2145,11258828945,5,5⟩,⟨27,27,2145,2145,11378959102,5,5⟩,⟨28,28,2145,2145,11498876492,5,5⟩,⟨29,29,2145,2145,11618587704,1,1⟩,⟨30,30,2145,2145,11738099045,1,1⟩,⟨31,31,2145,2145,11857416559,1,1⟩,⟨32,32,2145,2145,11976546039,1,1⟩,⟨33,33,2145,2145,12095493042,1,1⟩,⟨34,34,2145,2145,12214262897,1,1⟩,⟨35,35,2145,2145,12332860723,1,1⟩,⟨36,36,2145,2145,12451291437,1,1⟩,⟨37,37,2145,2145,12569559760,1,1⟩,⟨38,38,2145,2145,12687670235,1,1⟩,⟨39,39,2145,2145,12805627229,1,1⟩,⟨40,40,2145,2145,12923434946,1,1⟩,⟨41,41,2145,2145,13041097429,1,1⟩,⟨42,42,2145,2145,13158618576,1,1⟩,⟨43,43,2145,2145,13276002139,1,1⟩,⟨44,44,2145,2145,13393251737,1,1⟩,⟨45,45,2145,2145,13510370857,1,1⟩,⟨46,46,2145,2145,13627362863,1,1⟩,⟨47,47,2145,2145,13744231002,1,1⟩,⟨48,48,2145,2145,13860978405,1,1⟩,⟨49,49,2145,2145,13977608100,1,1⟩,⟨50,50,2145,2145,14094123007,1,1⟩,⟨51,51,2145,2145,14210525951,1,1⟩,⟨52,52,2145,2145,14326819660,1,1⟩,⟨53,53,2145,2145,14443006773,1,1⟩,⟨54,54,2145,2145,14559089842,1,1⟩,⟨55,55,2160,2160,14686334252,1,1⟩,⟨56,56,2200,2200,14831271803,1,1⟩,⟨57,57,2240,2240,14974724938,1,1⟩,⟨58,58,2280,2280,15116740174,1,1⟩,⟨59,59,2320,2320,15257361591,1,1⟩,⟨60,60,2360,2360,15396631008,1,1⟩,⟨61,61,2400,2400,15534588144,1,1⟩,⟨62,62,2440,2440,15671270764,1,1⟩,⟨63,63,2480,2480,15806714814,1,1⟩,⟨64,64,2520,2520,15940954544,1,1⟩,⟨65,65,2560,2560,16074022614,1,1⟩,⟨66,66,2600,2600,16205950206,1,1⟩,⟨67,67,2640,2640,16336767107,1,1⟩,⟨68,68,2680,2680,16466501804,1,1⟩,⟨69,69,2720,2720,16595181558,1,1⟩,⟨70,70,2760,2760,16722832482,1,1⟩,⟨71,71,2800,2800,16849479603,1,1⟩,⟨72,72,2840,2840,16975146931,1,1⟩,⟨73,73,2880,2880,17099857514,1,1⟩,⟨74,74,2920,2920,17223633488,1,1⟩,⟨75,75,2960,2960,17346496135,1,1⟩,⟨76,76,3000,3000,17468465924,1,1⟩,⟨77,77,3040,3040,17589562556,1,1⟩,⟨78,78,3080,3080,17772582217,1,1⟩,⟨79,79,3120,3120,18008221729,1,1⟩,⟨80,80,3160,3160,18243835702,5,5⟩,⟨81,81,3200,3200,18479425112,5,5⟩,⟨82,82,3240,3240,18714990887,5,5⟩,⟨83,83,3280,3280,18950533909,5,5⟩]]
private theorem corner0g32_ok : scanChunk corner false 36 35 corner0g32 = true := by decide +kernel
private def corner0TailEnd : List (List Window) := []
private theorem corner0TailEnd_ok : scanI corner false 36 corner0TailEnd = true := by decide +kernel
private def corner0Tail32 : List (List Window) := corner0g32 ++ corner0TailEnd
private theorem corner0Tail32_ok : scanI corner false 35 corner0Tail32 = true :=
  scanJoin corner0g32_ok corner0TailEnd_ok
private def corner0Tail30 : List (List Window) := corner0g30 ++ corner0Tail32
private theorem corner0Tail30_ok : scanI corner false 33 corner0Tail30 = true :=
  scanJoin corner0g30_ok corner0Tail32_ok
private def corner0Tail28 : List (List Window) := corner0g28 ++ corner0Tail30
private theorem corner0Tail28_ok : scanI corner false 31 corner0Tail28 = true :=
  scanJoin corner0g28_ok corner0Tail30_ok
private def corner0Tail26 : List (List Window) := corner0g26 ++ corner0Tail28
private theorem corner0Tail26_ok : scanI corner false 29 corner0Tail26 = true :=
  scanJoin corner0g26_ok corner0Tail28_ok
private def corner0Tail24 : List (List Window) := corner0g24 ++ corner0Tail26
private theorem corner0Tail24_ok : scanI corner false 27 corner0Tail24 = true :=
  scanJoin corner0g24_ok corner0Tail26_ok
private def corner0Tail22 : List (List Window) := corner0g22 ++ corner0Tail24
private theorem corner0Tail22_ok : scanI corner false 25 corner0Tail22 = true :=
  scanJoin corner0g22_ok corner0Tail24_ok
private def corner0Tail20 : List (List Window) := corner0g20 ++ corner0Tail22
private theorem corner0Tail20_ok : scanI corner false 23 corner0Tail20 = true :=
  scanJoin corner0g20_ok corner0Tail22_ok
private def corner0Tail18 : List (List Window) := corner0g18 ++ corner0Tail20
private theorem corner0Tail18_ok : scanI corner false 21 corner0Tail18 = true :=
  scanJoin corner0g18_ok corner0Tail20_ok
private def corner0Tail16 : List (List Window) := corner0g16 ++ corner0Tail18
private theorem corner0Tail16_ok : scanI corner false 19 corner0Tail16 = true :=
  scanJoin corner0g16_ok corner0Tail18_ok
private def corner0Tail14 : List (List Window) := corner0g14 ++ corner0Tail16
private theorem corner0Tail14_ok : scanI corner false 17 corner0Tail14 = true :=
  scanJoin corner0g14_ok corner0Tail16_ok
private def corner0Tail12 : List (List Window) := corner0g12 ++ corner0Tail14
private theorem corner0Tail12_ok : scanI corner false 15 corner0Tail12 = true :=
  scanJoin corner0g12_ok corner0Tail14_ok
private def corner0Tail10 : List (List Window) := corner0g10 ++ corner0Tail12
private theorem corner0Tail10_ok : scanI corner false 13 corner0Tail10 = true :=
  scanJoin corner0g10_ok corner0Tail12_ok
private def corner0Tail8 : List (List Window) := corner0g8 ++ corner0Tail10
private theorem corner0Tail8_ok : scanI corner false 11 corner0Tail8 = true :=
  scanJoin corner0g8_ok corner0Tail10_ok
private def corner0Tail6 : List (List Window) := corner0g6 ++ corner0Tail8
private theorem corner0Tail6_ok : scanI corner false 9 corner0Tail6 = true :=
  scanJoin corner0g6_ok corner0Tail8_ok
private def corner0Tail4 : List (List Window) := corner0g4 ++ corner0Tail6
private theorem corner0Tail4_ok : scanI corner false 7 corner0Tail4 = true :=
  scanJoin corner0g4_ok corner0Tail6_ok
private def corner0Tail2 : List (List Window) := corner0g2 ++ corner0Tail4
private theorem corner0Tail2_ok : scanI corner false 5 corner0Tail2 = true :=
  scanJoin corner0g2_ok corner0Tail4_ok
private def corner0Tail0 : List (List Window) := corner0g0 ++ corner0Tail2
private theorem corner0Tail0_ok : scanI corner false 3 corner0Tail0 = true :=
  scanJoin corner0g0_ok corner0Tail2_ok
def corner0 : List (List Window) := corner0Tail0
private def corner1g0 : List (List Window) := [
  [⟨1,41,0,0,0,0,0⟩],
  [⟨2,41,0,0,0,0,0⟩]]
private theorem corner1g0_ok : scanChunk corner true 5 3 corner1g0 = true := by decide +kernel
private def corner1g2 : List (List Window) := [
  [⟨2,41,0,0,0,0,0⟩],
  [⟨2,41,0,0,0,0,0⟩]]
private theorem corner1g2_ok : scanChunk corner true 7 5 corner1g2 = true := by decide +kernel
private def corner1g4 : List (List Window) := [
  [⟨3,41,0,0,0,0,0⟩],
  [⟨3,41,0,0,0,0,0⟩]]
private theorem corner1g4_ok : scanChunk corner true 9 7 corner1g4 = true := by decide +kernel
private def corner1g6 : List (List Window) := [
  [⟨3,41,0,0,0,0,0⟩],
  [⟨4,41,0,0,0,0,0⟩]]
private theorem corner1g6_ok : scanChunk corner true 11 9 corner1g6 = true := by decide +kernel
private def corner1g8 : List (List Window) := [
  [⟨4,41,0,0,0,0,0⟩],
  [⟨4,41,0,0,0,0,0⟩]]
private theorem corner1g8_ok : scanChunk corner true 13 11 corner1g8 = true := by decide +kernel
private def corner1g10 : List (List Window) := [
  [⟨5,5,0,0,0,0,0⟩,⟨6,6,0,0,0,0,0⟩,⟨7,7,0,0,0,0,0⟩,⟨8,8,0,0,0,0,0⟩,⟨9,9,0,0,0,0,0⟩,⟨10,10,0,0,0,0,0⟩,⟨11,11,0,0,0,0,0⟩,⟨12,12,0,0,0,0,0⟩,⟨13,13,0,0,0,0,0⟩,⟨14,14,0,0,0,0,0⟩,⟨15,15,0,0,0,0,0⟩,⟨16,16,0,0,0,0,0⟩,⟨17,17,0,0,0,0,0⟩,⟨18,18,0,0,0,0,0⟩,⟨19,19,0,0,0,0,0⟩,⟨20,20,0,0,0,0,0⟩,⟨21,21,0,0,0,0,0⟩,⟨22,22,0,0,0,0,0⟩,⟨23,23,0,0,0,0,0⟩,⟨24,24,0,0,0,0,0⟩,⟨25,25,0,0,0,0,0⟩,⟨26,26,0,0,0,0,0⟩,⟨27,27,0,0,0,0,0⟩,⟨28,28,0,0,0,0,0⟩,⟨29,29,0,0,0,0,0⟩,⟨30,30,0,0,0,0,0⟩,⟨31,31,0,0,0,0,0⟩,⟨32,32,0,0,0,0,0⟩,⟨33,33,0,0,0,0,0⟩,⟨34,34,0,0,0,0,0⟩,⟨35,35,0,0,0,0,0⟩,⟨36,36,0,0,0,0,0⟩,⟨37,37,0,0,0,0,0⟩,⟨38,38,0,0,0,0,0⟩,⟨39,39,0,0,0,0,0⟩,⟨40,40,0,0,0,0,0⟩,⟨41,41,1600,1600,1420078678,1,1⟩],
  [⟨5,5,0,0,0,0,0⟩,⟨6,6,0,0,0,0,0⟩,⟨7,7,0,0,0,0,0⟩,⟨8,8,0,0,0,0,0⟩,⟨9,9,0,0,0,0,0⟩,⟨10,10,0,0,0,0,0⟩,⟨11,11,0,0,0,0,0⟩,⟨12,12,0,0,0,0,0⟩,⟨13,13,0,0,0,0,0⟩,⟨14,14,0,0,0,0,0⟩,⟨15,15,0,0,0,0,0⟩,⟨16,16,0,0,0,0,0⟩,⟨17,17,0,0,0,0,0⟩,⟨18,18,0,0,0,0,0⟩,⟨19,19,0,0,0,0,0⟩,⟨20,20,0,0,0,0,0⟩,⟨21,21,0,0,0,0,0⟩,⟨22,22,0,0,0,0,0⟩,⟨23,23,0,0,0,0,0⟩,⟨24,24,0,0,0,0,0⟩,⟨25,25,0,0,0,0,0⟩,⟨26,26,0,0,0,0,0⟩,⟨27,27,0,0,0,0,0⟩,⟨28,28,0,0,0,0,0⟩,⟨29,29,0,0,0,0,0⟩,⟨30,30,0,0,0,0,0⟩,⟨31,31,0,0,0,0,0⟩,⟨32,32,0,0,0,0,0⟩,⟨33,33,0,0,0,0,0⟩,⟨34,34,0,0,0,0,0⟩,⟨35,35,0,0,0,0,0⟩,⟨36,36,1400,1400,1443777305,1,1⟩,⟨37,37,1440,1440,1471221830,1,1⟩,⟨38,38,1480,1480,1498585534,1,1⟩,⟨39,39,1520,1520,1525872766,1,1⟩,⟨40,40,1560,1560,1553087556,1,1⟩,⟨41,41,1600,1600,1580233647,1,1⟩]]
private theorem corner1g10_ok : scanChunk corner true 15 13 corner1g10 = true := by decide +kernel
private def corner1g12 : List (List Window) := [
  [⟨5,5,0,0,0,0,0⟩,⟨6,6,0,0,0,0,0⟩,⟨7,7,0,0,0,0,0⟩,⟨8,8,0,0,0,0,0⟩,⟨9,9,0,0,0,0,0⟩,⟨10,10,0,0,0,0,0⟩,⟨11,11,0,0,0,0,0⟩,⟨12,12,0,0,0,0,0⟩,⟨13,13,0,0,0,0,0⟩,⟨14,14,0,0,0,0,0⟩,⟨15,15,0,0,0,0,0⟩,⟨16,16,0,0,0,0,0⟩,⟨17,17,0,0,0,0,0⟩,⟨18,18,0,0,0,0,0⟩,⟨19,19,0,0,0,0,0⟩,⟨20,20,0,0,0,0,0⟩,⟨21,21,0,0,0,0,0⟩,⟨22,22,0,0,0,0,0⟩,⟨23,23,0,0,0,0,0⟩,⟨24,24,0,0,0,0,0⟩,⟨25,25,0,0,0,0,0⟩,⟨26,26,0,0,0,0,0⟩,⟨27,27,0,0,0,0,0⟩,⟨28,28,0,0,0,0,0⟩,⟨29,29,0,0,0,0,0⟩,⟨30,30,0,0,0,0,0⟩,⟨31,31,0,0,0,0,0⟩,⟨32,32,1240,1240,1467837452,1,1⟩,⟨33,33,1280,1280,1499413190,1,1⟩,⟨34,34,1320,1320,1530895600,1,1⟩,⟨35,35,1360,1360,1562290324,1,1⟩,⟨36,36,1400,1400,1593602545,1,1⟩,⟨37,37,1440,1440,1624837033,1,1⟩,⟨38,38,1480,1480,1655998186,1,1⟩,⟨39,39,1520,1520,1687090068,1,1⟩,⟨40,40,1560,1560,1718116439,1,1⟩,⟨41,41,1600,1600,1749080785,1,1⟩],
  [⟨6,6,0,0,0,0,0⟩,⟨7,7,0,0,0,0,0⟩,⟨8,8,0,0,0,0,0⟩,⟨9,9,0,0,0,0,0⟩,⟨10,10,0,0,0,0,0⟩,⟨11,11,0,0,0,0,0⟩,⟨12,12,0,0,0,0,0⟩,⟨13,13,0,0,0,0,0⟩,⟨14,14,0,0,0,0,0⟩,⟨15,15,0,0,0,0,0⟩,⟨16,16,0,0,0,0,0⟩,⟨17,17,0,0,0,0,0⟩,⟨18,18,0,0,0,0,0⟩,⟨19,19,0,0,0,0,0⟩,⟨20,20,0,0,0,0,0⟩,⟨21,21,0,0,0,0,0⟩,⟨22,22,0,0,0,0,0⟩,⟨23,23,0,0,0,0,0⟩,⟨24,24,0,0,0,0,0⟩,⟨25,25,0,0,0,0,0⟩,⟨26,26,0,0,0,0,0⟩,⟨27,27,0,0,0,0,0⟩,⟨28,28,0,0,0,0,0⟩,⟨29,29,1120,1120,1598670844,1,1⟩,⟨30,30,1160,1160,1608460110,1,1⟩,⟨31,31,1200,1200,1618282723,1,1⟩,⟨32,32,1240,1240,1628129177,1,1⟩,⟨33,33,1280,1280,1644192889,1,1⟩,⟨34,34,1320,1320,1679747508,1,1⟩,⟨35,35,1360,1360,1715223957,1,1⟩,⟨36,36,1400,1400,1750626990,1,1⟩,⟨37,37,1440,1440,1785960971,1,1⟩,⟨38,38,1480,1480,1821229919,1,1⟩,⟨39,39,1520,1520,1856437542,1,1⟩,⟨40,40,1560,1560,1891587264,1,1⟩,⟨41,41,1600,1600,1926682253,1,1⟩]]
private theorem corner1g12_ok : scanChunk corner true 17 15 corner1g12 = true := by decide +kernel
private def corner1g14 : List (List Window) := [
  [⟨6,6,0,0,0,0,0⟩,⟨7,7,0,0,0,0,0⟩,⟨8,8,0,0,0,0,0⟩,⟨9,9,0,0,0,0,0⟩,⟨10,10,0,0,0,0,0⟩,⟨11,11,0,0,0,0,0⟩,⟨12,12,0,0,0,0,0⟩,⟨13,13,0,0,0,0,0⟩,⟨14,14,0,0,0,0,0⟩,⟨15,15,0,0,0,0,0⟩,⟨16,16,0,0,0,0,0⟩,⟨17,17,0,0,0,0,0⟩,⟨18,18,0,0,0,0,0⟩,⟨19,19,0,0,0,0,0⟩,⟨20,20,0,0,0,0,0⟩,⟨21,21,0,0,0,0,0⟩,⟨22,22,0,0,0,0,0⟩,⟨23,23,0,0,0,0,0⟩,⟨24,24,0,0,0,0,0⟩,⟨25,25,0,0,0,0,0⟩,⟨26,26,0,0,0,0,0⟩,⟨27,27,1040,1040,1779827170,1,1⟩,⟨28,28,1080,1080,1792035805,1,1⟩,⟨29,29,1120,1120,1804289758,1,1⟩,⟨30,30,1160,1160,1816574968,1,1⟩,⟨31,31,1200,1200,1828879489,1,1⟩,⟨32,32,1240,1240,1841193146,1,1⟩,⟨33,33,1280,1280,1853507248,1,1⟩,⟨34,34,1320,1320,1865814358,1,1⟩,⟨35,35,1360,1360,1878108102,1,1⟩,⟨36,36,1400,1400,1914841792,1,1⟩,⟨37,37,1440,1440,1954589956,1,1⟩,⟨38,38,1480,1480,1994281922,1,1⟩,⟨39,39,1520,1520,2033920982,1,1⟩,⟨40,40,1560,1560,2073510170,1,1⟩,⟨41,41,1600,1600,2113052288,1,1⟩]]
private theorem corner1g14_ok : scanChunk corner true 18 17 corner1g14 = true := by decide +kernel
private def corner1TailEnd : List (List Window) := []
private theorem corner1TailEnd_ok : scanI corner true 18 corner1TailEnd = true := by decide +kernel
private def corner1Tail14 : List (List Window) := corner1g14 ++ corner1TailEnd
private theorem corner1Tail14_ok : scanI corner true 17 corner1Tail14 = true :=
  scanJoin corner1g14_ok corner1TailEnd_ok
private def corner1Tail12 : List (List Window) := corner1g12 ++ corner1Tail14
private theorem corner1Tail12_ok : scanI corner true 15 corner1Tail12 = true :=
  scanJoin corner1g12_ok corner1Tail14_ok
private def corner1Tail10 : List (List Window) := corner1g10 ++ corner1Tail12
private theorem corner1Tail10_ok : scanI corner true 13 corner1Tail10 = true :=
  scanJoin corner1g10_ok corner1Tail12_ok
private def corner1Tail8 : List (List Window) := corner1g8 ++ corner1Tail10
private theorem corner1Tail8_ok : scanI corner true 11 corner1Tail8 = true :=
  scanJoin corner1g8_ok corner1Tail10_ok
private def corner1Tail6 : List (List Window) := corner1g6 ++ corner1Tail8
private theorem corner1Tail6_ok : scanI corner true 9 corner1Tail6 = true :=
  scanJoin corner1g6_ok corner1Tail8_ok
private def corner1Tail4 : List (List Window) := corner1g4 ++ corner1Tail6
private theorem corner1Tail4_ok : scanI corner true 7 corner1Tail4 = true :=
  scanJoin corner1g4_ok corner1Tail6_ok
private def corner1Tail2 : List (List Window) := corner1g2 ++ corner1Tail4
private theorem corner1Tail2_ok : scanI corner true 5 corner1Tail2 = true :=
  scanJoin corner1g2_ok corner1Tail4_ok
private def corner1Tail0 : List (List Window) := corner1g0 ++ corner1Tail2
private theorem corner1Tail0_ok : scanI corner true 3 corner1Tail0 = true :=
  scanJoin corner1g0_ok corner1Tail2_ok
def corner1 : List (List Window) := corner1Tail0
theorem scan_corner : scans corner corner0 corner1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,corner0Tail0_ok⟩,corner1Tail0_ok⟩

private def sixth0g0 : List (List Window) := [
  [⟨16,31,600,1200,1792696140,1,1⟩,⟨32,92,1240,3640,3115631370,1,1⟩],
  [⟨12,44,440,1720,1672505808,1,1⟩,⟨45,92,1760,3640,4357836433,1,1⟩]]
private theorem sixth0g0_ok : scanChunk sixth false 5 3 sixth0g0 = true := by decide +kernel
private def sixth0g2 : List (List Window) := [
  [⟨6,15,200,560,1353261223,1,1⟩,⟨16,92,600,3640,5599298620,1,1⟩],
  [⟨2,44,231,1720,5643138755,1,1⟩,⟨45,92,1760,3640,6843672829,1,1⟩]]
private theorem sixth0g2_ok : scanChunk sixth false 7 5 sixth0g2 = true := by decide +kernel
private def sixth0g4 : List (List Window) := [
  [⟨3,92,297,3640,9663324500,1,1⟩],
  [⟨3,92,363,3640,11162193822,1,1⟩]]
private theorem sixth0g4_ok : scanChunk sixth false 9 7 sixth0g4 = true := by decide +kernel
private def sixth0g6 : List (List Window) := [
  [⟨3,92,429,3640,12669570680,1,1⟩],
  [⟨4,92,495,3640,14186523211,1,1⟩]]
private theorem sixth0g6_ok : scanChunk sixth false 11 9 sixth0g6 = true := by decide +kernel
private def sixth0g8 : List (List Window) := [
  [⟨4,92,561,3640,15714022919,1,1⟩],
  [⟨4,92,627,3640,17252975278,1,1⟩]]
private theorem sixth0g8_ok : scanChunk sixth false 13 11 sixth0g8 = true := by decide +kernel
private def sixth0g10 : List (List Window) := [
  [⟨5,92,693,3640,18804235454,1,1⟩],
  [⟨5,92,759,3640,20368616879,1,1⟩]]
private theorem sixth0g10_ok : scanChunk sixth false 15 13 sixth0g10 = true := by decide +kernel
private def sixth0g12 : List (List Window) := [
  [⟨5,92,825,3640,21946896159,1,1⟩],
  [⟨6,92,891,3640,23539815991,1,1⟩]]
private theorem sixth0g12_ok : scanChunk sixth false 17 15 sixth0g12 = true := by decide +kernel
private def sixth0g14 : List (List Window) := [
  [⟨6,92,957,3640,25148086980,1,1⟩],
  [⟨6,92,1023,3640,26772388802,1,1⟩]]
private theorem sixth0g14_ok : scanChunk sixth false 19 17 sixth0g14 = true := by decide +kernel
private def sixth0g16 : List (List Window) := [
  [⟨7,92,1089,3640,28413370995,1,1⟩],
  [⟨7,92,1155,3640,30071653540,1,1⟩]]
private theorem sixth0g16_ok : scanChunk sixth false 21 19 sixth0g16 = true := by decide +kernel
private def sixth0g18 : List (List Window) := [
  [⟨7,92,1221,3640,31747827304,1,1⟩],
  [⟨8,92,1287,3640,33442454425,1,1⟩]]
private theorem sixth0g18_ok : scanChunk sixth false 23 21 sixth0g18 = true := by decide +kernel
private def sixth0g20 : List (List Window) := [
  [⟨8,92,1353,3640,35156068655,1,1⟩],
  [⟨8,92,1419,3640,36889175705,1,1⟩]]
private theorem sixth0g20_ok : scanChunk sixth false 25 23 sixth0g20 = true := by decide +kernel
private def sixth0g22 : List (List Window) := [
  [⟨9,92,1485,3640,38642253581,1,1⟩],
  [⟨9,92,1551,3640,40415752935,1,1⟩]]
private theorem sixth0g22_ok : scanChunk sixth false 27 25 sixth0g22 = true := by decide +kernel
private def sixth0g24 : List (List Window) := [
  [⟨9,92,1617,3640,42210097436,1,1⟩],
  [⟨10,92,1683,3640,44025684152,1,1⟩]]
private theorem sixth0g24_ok : scanChunk sixth false 29 27 sixth0g24 = true := by decide +kernel
private def sixth0g26 : List (List Window) := [
  [⟨10,92,1749,3640,45862883950,1,1⟩],
  [⟨10,92,1815,3640,47722041918,1,1⟩]]
private theorem sixth0g26_ok : scanChunk sixth false 31 29 sixth0g26 = true := by decide +kernel
private def sixth0g28 : List (List Window) := [
  [⟨11,92,1881,3640,49603477796,1,1⟩],
  [⟨11,92,1947,3640,51507486426,1,1⟩]]
private theorem sixth0g28_ok : scanChunk sixth false 33 31 sixth0g28 = true := by decide +kernel
private def sixth0g30 : List (List Window) := [
  [⟨11,92,2013,3640,53434338209,1,1⟩],
  [⟨12,92,2079,3640,55384279580,1,1⟩]]
private theorem sixth0g30_ok : scanChunk sixth false 35 33 sixth0g30 = true := by decide +kernel
private def sixth0g32 : List (List Window) := [
  [⟨12,92,2145,3640,57357533479,1,1⟩],
  [⟨12,92,2211,3640,59354299838,1,1⟩]]
private theorem sixth0g32_ok : scanChunk sixth false 37 35 sixth0g32 = true := by decide +kernel
private def sixth0g34 : List (List Window) := [
  [⟨13,92,2277,3640,61374756064,1,1⟩],
  [⟨13,92,2343,3640,63419057527,1,1⟩]]
private theorem sixth0g34_ok : scanChunk sixth false 39 37 sixth0g34 = true := by decide +kernel
private def sixth0g36 : List (List Window) := [
  [⟨13,13,2409,2409,43722422790,1,1⟩,⟨14,14,2409,2409,43892292248,1,1⟩,⟨15,15,2409,2409,44061935659,1,1⟩,⟨16,16,2409,2409,44231355624,1,1⟩,⟨17,17,2409,2409,44400554699,1,1⟩,⟨18,18,2409,2409,44569535402,1,1⟩,⟨19,19,2409,2409,44738300206,1,1⟩,⟨20,20,2409,2409,44906851545,1,1⟩,⟨21,21,2409,2409,45075191814,1,1⟩,⟨22,22,2409,2409,45243323370,1,1⟩,⟨23,23,2409,2409,45411248529,1,1⟩,⟨24,24,2409,2409,45578969575,1,1⟩,⟨25,25,2409,2409,45746488750,1,1⟩,⟨26,26,2409,2409,45913808267,1,1⟩,⟨27,27,2409,2409,46080930298,1,1⟩,⟨28,28,2409,2409,46247856985,1,1⟩,⟨29,29,2409,2409,46414590436,1,1⟩,⟨30,30,2409,2409,46581132726,1,1⟩,⟨31,31,2409,2409,46747485897,1,1⟩,⟨32,32,2409,2409,46913651962,1,1⟩,⟨33,33,2409,2409,47079632902,1,1⟩,⟨34,34,2409,2409,47245430667,1,1⟩,⟨35,35,2409,2409,47411047181,1,1⟩,⟨36,36,2409,2409,47576484334,1,1⟩,⟨37,37,2409,2409,47741743993,1,1⟩,⟨38,38,2409,2409,47906827993,1,1⟩,⟨39,39,2409,2409,48071738145,1,1⟩,⟨40,40,2409,2409,48236476231,1,1⟩,⟨41,41,2409,2409,48401044009,1,1⟩,⟨42,42,2409,2409,48565443210,1,1⟩,⟨43,43,2409,2409,48729675540,1,1⟩,⟨44,44,2409,2409,48893742680,1,1⟩,⟨45,45,2409,2409,49057646288,1,1⟩,⟨46,46,2409,2409,49221387998,1,1⟩,⟨47,47,2409,2409,49384969420,1,1⟩,⟨48,48,2409,2409,49548392141,1,1⟩,⟨49,49,2409,2409,49711657727,1,1⟩,⟨50,50,2409,2409,49874767721,1,1⟩,⟨51,51,2409,2409,50037723644,1,1⟩,⟨52,52,2409,2409,50200526997,1,1⟩,⟨53,53,2409,2409,50363179259,1,1⟩,⟨54,54,2409,2409,50525681890,1,1⟩,⟨55,55,2409,2409,50688036328,1,1⟩,⟨56,56,2409,2409,50850243993,1,1⟩,⟨57,57,2409,2409,51012306286,1,1⟩,⟨58,58,2409,2409,51174224587,1,1⟩,⟨59,59,2409,2409,51336000259,1,1⟩,⟨60,60,2409,2409,51497634645,1,1⟩,⟨61,61,2409,2409,51659129073,1,1⟩,⟨62,62,2440,2440,51723734780,1,1⟩,⟨63,63,2480,2480,51761211512,1,1⟩,⟨64,64,2520,2520,51799735456,1,1⟩,⟨65,65,2560,2560,51839253956,1,1⟩,⟨66,66,2600,2600,51879717553,1,1⟩,⟨67,67,2640,2640,51921079747,1,1⟩,⟨68,68,2680,2680,51963296777,1,1⟩,⟨69,69,2720,2720,52006327429,1,1⟩,⟨70,70,2760,2760,52050132852,1,1⟩,⟨71,71,2800,2800,52094676392,1,1⟩,⟨72,72,2840,2840,52139923440,1,1⟩,⟨73,73,2880,2880,52185841297,1,1⟩,⟨74,74,2920,2920,52232399040,1,1⟩,⟨75,75,2960,2960,52279567406,1,1⟩,⟨76,76,3000,3000,52327318685,1,1⟩,⟨77,77,3040,3040,52375626617,1,1⟩,⟨78,78,3080,3080,52424466302,1,1⟩,⟨79,79,3120,3120,52473814110,1,1⟩,⟨80,80,3160,3160,52523647609,1,1⟩,⟨81,81,3200,3200,52573945484,1,1⟩,⟨82,82,3240,3240,52624687473,1,1⟩,⟨83,83,3280,3280,52675854304,1,1⟩,⟨84,84,3320,3320,52727427634,1,1⟩,⟨85,85,3360,3360,52779389996,1,1⟩,⟨86,86,3400,3400,52831724750,1,1⟩,⟨87,87,3440,3440,52925330295,1,1⟩,⟨88,88,3480,3480,53285527756,1,1⟩,⟨89,89,3520,3520,53644909736,1,1⟩,⟨90,90,3560,3560,54003492515,1,1⟩,⟨91,91,3600,3600,54361291909,1,1⟩,⟨92,92,3640,3640,54718323284,1,1⟩]]
private theorem sixth0g36_ok : scanChunk sixth false 40 39 sixth0g36 = true := by decide +kernel
private def sixth0TailEnd : List (List Window) := []
private theorem sixth0TailEnd_ok : scanI sixth false 40 sixth0TailEnd = true := by decide +kernel
private def sixth0Tail36 : List (List Window) := sixth0g36 ++ sixth0TailEnd
private theorem sixth0Tail36_ok : scanI sixth false 39 sixth0Tail36 = true :=
  scanJoin sixth0g36_ok sixth0TailEnd_ok
private def sixth0Tail34 : List (List Window) := sixth0g34 ++ sixth0Tail36
private theorem sixth0Tail34_ok : scanI sixth false 37 sixth0Tail34 = true :=
  scanJoin sixth0g34_ok sixth0Tail36_ok
private def sixth0Tail32 : List (List Window) := sixth0g32 ++ sixth0Tail34
private theorem sixth0Tail32_ok : scanI sixth false 35 sixth0Tail32 = true :=
  scanJoin sixth0g32_ok sixth0Tail34_ok
private def sixth0Tail30 : List (List Window) := sixth0g30 ++ sixth0Tail32
private theorem sixth0Tail30_ok : scanI sixth false 33 sixth0Tail30 = true :=
  scanJoin sixth0g30_ok sixth0Tail32_ok
private def sixth0Tail28 : List (List Window) := sixth0g28 ++ sixth0Tail30
private theorem sixth0Tail28_ok : scanI sixth false 31 sixth0Tail28 = true :=
  scanJoin sixth0g28_ok sixth0Tail30_ok
private def sixth0Tail26 : List (List Window) := sixth0g26 ++ sixth0Tail28
private theorem sixth0Tail26_ok : scanI sixth false 29 sixth0Tail26 = true :=
  scanJoin sixth0g26_ok sixth0Tail28_ok
private def sixth0Tail24 : List (List Window) := sixth0g24 ++ sixth0Tail26
private theorem sixth0Tail24_ok : scanI sixth false 27 sixth0Tail24 = true :=
  scanJoin sixth0g24_ok sixth0Tail26_ok
private def sixth0Tail22 : List (List Window) := sixth0g22 ++ sixth0Tail24
private theorem sixth0Tail22_ok : scanI sixth false 25 sixth0Tail22 = true :=
  scanJoin sixth0g22_ok sixth0Tail24_ok
private def sixth0Tail20 : List (List Window) := sixth0g20 ++ sixth0Tail22
private theorem sixth0Tail20_ok : scanI sixth false 23 sixth0Tail20 = true :=
  scanJoin sixth0g20_ok sixth0Tail22_ok
private def sixth0Tail18 : List (List Window) := sixth0g18 ++ sixth0Tail20
private theorem sixth0Tail18_ok : scanI sixth false 21 sixth0Tail18 = true :=
  scanJoin sixth0g18_ok sixth0Tail20_ok
private def sixth0Tail16 : List (List Window) := sixth0g16 ++ sixth0Tail18
private theorem sixth0Tail16_ok : scanI sixth false 19 sixth0Tail16 = true :=
  scanJoin sixth0g16_ok sixth0Tail18_ok
private def sixth0Tail14 : List (List Window) := sixth0g14 ++ sixth0Tail16
private theorem sixth0Tail14_ok : scanI sixth false 17 sixth0Tail14 = true :=
  scanJoin sixth0g14_ok sixth0Tail16_ok
private def sixth0Tail12 : List (List Window) := sixth0g12 ++ sixth0Tail14
private theorem sixth0Tail12_ok : scanI sixth false 15 sixth0Tail12 = true :=
  scanJoin sixth0g12_ok sixth0Tail14_ok
private def sixth0Tail10 : List (List Window) := sixth0g10 ++ sixth0Tail12
private theorem sixth0Tail10_ok : scanI sixth false 13 sixth0Tail10 = true :=
  scanJoin sixth0g10_ok sixth0Tail12_ok
private def sixth0Tail8 : List (List Window) := sixth0g8 ++ sixth0Tail10
private theorem sixth0Tail8_ok : scanI sixth false 11 sixth0Tail8 = true :=
  scanJoin sixth0g8_ok sixth0Tail10_ok
private def sixth0Tail6 : List (List Window) := sixth0g6 ++ sixth0Tail8
private theorem sixth0Tail6_ok : scanI sixth false 9 sixth0Tail6 = true :=
  scanJoin sixth0g6_ok sixth0Tail8_ok
private def sixth0Tail4 : List (List Window) := sixth0g4 ++ sixth0Tail6
private theorem sixth0Tail4_ok : scanI sixth false 7 sixth0Tail4 = true :=
  scanJoin sixth0g4_ok sixth0Tail6_ok
private def sixth0Tail2 : List (List Window) := sixth0g2 ++ sixth0Tail4
private theorem sixth0Tail2_ok : scanI sixth false 5 sixth0Tail2 = true :=
  scanJoin sixth0g2_ok sixth0Tail4_ok
private def sixth0Tail0 : List (List Window) := sixth0g0 ++ sixth0Tail2
private theorem sixth0Tail0_ok : scanI sixth false 3 sixth0Tail0 = true :=
  scanJoin sixth0g0_ok sixth0Tail2_ok
def sixth0 : List (List Window) := sixth0Tail0
private def sixth1g0 : List (List Window) := [
  [⟨1,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩]]
private theorem sixth1g0_ok : scanChunk sixth true 5 3 sixth1g0 = true := by decide +kernel
private def sixth1g2 : List (List Window) := [
  [⟨2,46,0,0,0,0,0⟩],
  [⟨2,46,0,0,0,0,0⟩]]
private theorem sixth1g2_ok : scanChunk sixth true 7 5 sixth1g2 = true := by decide +kernel
private def sixth1g4 : List (List Window) := [
  [⟨3,46,0,0,0,0,0⟩],
  [⟨3,46,0,0,0,0,0⟩]]
private theorem sixth1g4_ok : scanChunk sixth true 9 7 sixth1g4 = true := by decide +kernel
private def sixth1g6 : List (List Window) := [
  [⟨3,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩]]
private theorem sixth1g6_ok : scanChunk sixth true 11 9 sixth1g6 = true := by decide +kernel
private def sixth1g8 : List (List Window) := [
  [⟨4,46,0,0,0,0,0⟩],
  [⟨4,46,0,0,0,0,0⟩]]
private theorem sixth1g8_ok : scanChunk sixth true 13 11 sixth1g8 = true := by decide +kernel
private def sixth1g10 : List (List Window) := [
  [⟨5,46,0,0,0,0,0⟩],
  [⟨5,46,0,0,0,0,0⟩]]
private theorem sixth1g10_ok : scanChunk sixth true 15 13 sixth1g10 = true := by decide +kernel
private def sixth1g12 : List (List Window) := [
  [⟨5,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩]]
private theorem sixth1g12_ok : scanChunk sixth true 17 15 sixth1g12 = true := by decide +kernel
private def sixth1g14 : List (List Window) := [
  [⟨6,46,0,0,0,0,0⟩],
  [⟨6,46,0,0,0,0,0⟩]]
private theorem sixth1g14_ok : scanChunk sixth true 19 17 sixth1g14 = true := by decide +kernel
private def sixth1g16 : List (List Window) := [
  [⟨7,46,0,0,0,0,0⟩]]
private theorem sixth1g16_ok : scanChunk sixth true 20 19 sixth1g16 = true := by decide +kernel
private def sixth1TailEnd : List (List Window) := []
private theorem sixth1TailEnd_ok : scanI sixth true 20 sixth1TailEnd = true := by decide +kernel
private def sixth1Tail16 : List (List Window) := sixth1g16 ++ sixth1TailEnd
private theorem sixth1Tail16_ok : scanI sixth true 19 sixth1Tail16 = true :=
  scanJoin sixth1g16_ok sixth1TailEnd_ok
private def sixth1Tail14 : List (List Window) := sixth1g14 ++ sixth1Tail16
private theorem sixth1Tail14_ok : scanI sixth true 17 sixth1Tail14 = true :=
  scanJoin sixth1g14_ok sixth1Tail16_ok
private def sixth1Tail12 : List (List Window) := sixth1g12 ++ sixth1Tail14
private theorem sixth1Tail12_ok : scanI sixth true 15 sixth1Tail12 = true :=
  scanJoin sixth1g12_ok sixth1Tail14_ok
private def sixth1Tail10 : List (List Window) := sixth1g10 ++ sixth1Tail12
private theorem sixth1Tail10_ok : scanI sixth true 13 sixth1Tail10 = true :=
  scanJoin sixth1g10_ok sixth1Tail12_ok
private def sixth1Tail8 : List (List Window) := sixth1g8 ++ sixth1Tail10
private theorem sixth1Tail8_ok : scanI sixth true 11 sixth1Tail8 = true :=
  scanJoin sixth1g8_ok sixth1Tail10_ok
private def sixth1Tail6 : List (List Window) := sixth1g6 ++ sixth1Tail8
private theorem sixth1Tail6_ok : scanI sixth true 9 sixth1Tail6 = true :=
  scanJoin sixth1g6_ok sixth1Tail8_ok
private def sixth1Tail4 : List (List Window) := sixth1g4 ++ sixth1Tail6
private theorem sixth1Tail4_ok : scanI sixth true 7 sixth1Tail4 = true :=
  scanJoin sixth1g4_ok sixth1Tail6_ok
private def sixth1Tail2 : List (List Window) := sixth1g2 ++ sixth1Tail4
private theorem sixth1Tail2_ok : scanI sixth true 5 sixth1Tail2 = true :=
  scanJoin sixth1g2_ok sixth1Tail4_ok
private def sixth1Tail0 : List (List Window) := sixth1g0 ++ sixth1Tail2
private theorem sixth1Tail0_ok : scanI sixth true 3 sixth1Tail0 = true :=
  scanJoin sixth1g0_ok sixth1Tail2_ok
def sixth1 : List (List Window) := sixth1Tail0
theorem scan_sixth : scans sixth sixth0 sixth1 = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,sixth0Tail0_ok⟩,sixth1Tail0_ok⟩

theorem complete : Complete := by
  intro W hw
  have hi := hw
  simp [trials] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact verify_trial projection_checked hw scan_primary
  · exact verify_trial projection_checked hw scan_backup
  · exact verify_trial projection_checked hw scan_corner
  · exact verify_trial projection_checked hw scan_sixth

end Scalar7109.Tests
end
end UnitScalarSection
