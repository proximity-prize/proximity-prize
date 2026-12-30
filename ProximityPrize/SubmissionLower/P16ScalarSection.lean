import ProximityPrize.SubmissionLower.P16DoubleTangent
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Homogenize
import ProximityPrize.SubmissionLower.P16Scalar021
set_option linter.all false
set_option Elab.async false

-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
open Pine71

section
noncomputable section
namespace Pine71.Bevel.Flat
open Pine71.Bevel Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

end Pine71.Bevel.Flat
end
end
