-- Adapted from the Koala 71.01 proof for the scalar case of 71.08. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Scalar029

open Aster71

set_option Elab.async true
section
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false

/- AsterLimits71 -/
section
/-! A finite interval checker for all admissible degrees and indices, bounded by each test's list. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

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

def limits (W : Trial) (p : ℕ → ℕ → Bool) :=
  check (fun i =>
    let u := i+3
    check (fun j => if u ≤ 3*(j+1) then p (j+1) u else true) (W.limit u)) 35

theorem limits_sound {p : ℕ → ℕ → Bool} (h : limits W p = true)
    (ha : possible W b u) : p b u = true := by
  obtain ⟨hu,hv,ht,hb⟩ := ha
  obtain ⟨i,rfl⟩ : ∃ i,u = i+3 := ⟨u-3,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,b = j+1 := ⟨b-1,by omega⟩
  have hh := checked h (show i < 35 by omega)
  have he := checked hh (show j < W.limit (i+3) from hb)
  exact (ite_eq_left ht).symm.trans he

def checkProjection (W : Trial) :=
  check (fun i =>
    let u := i+1
    let s := 2*(W.width-1)
    let v := 2*u-1
    decide (v < s ∧ projectedI W.width u s v (W.price u))) (36-W.t)

theorem projection_sound (h : checkProjection W = true)
    (hu : 0 < u) (hv : u+W.t ≤ 36) :
    2*u-1 < 2*(W.width-1) ∧
    projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u := by
  obtain ⟨i,rfl⟩ : ∃ i,u=i+1 := ⟨u-1,by omega⟩
  have hh := checked h (show i < 36-W.t by omega)
  dsimp only at hh
  exact ⟨(of_decide_eq_true hh).1,projected_sound (of_decide_eq_true hh).2⟩

def pairI (W V : Trial) (b u n a v : ℕ) :=
  let burden := n+92+V.price (36-u-v)
  let m := target-burden-1
  V.r ≤ b+a ∧ V.t ≤ u+v ∧ Ahead b u (primary.price u) V.z ∧
    Ahead a v (W.price v) V.z ∧ burden < target ∧
    (graphI a v m true ∨ u ≤ 4 ∧ 5 ≤ v ∧ primary.price v ≤ m)

instance : Decidable (pairI W V b u n a v) := by
  unfold pairI
  dsimp only
  infer_instance

theorem pair_sound (h : pairI W V b u n a v) : Pair W V b u n a v := by
  obtain ⟨hb,ht,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨hb,ht,h₁.sound,h₂.sound,target-(n+92+V.price (36-u-v))-1,by omega,?_⟩
  exact h₄.imp_left graph_sound

end Scalar7108.Tests
end
end

/- AsterAllocation71 -/
section
/-! Integer certificates for the two complementary tests and the terminal small-factor ranges. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

def backup : Trial := ⟨2000,2,3,26,[]⟩
def corner : Trial := ⟨1716,9,4,26,[]⟩
def trials := [primary,backup,corner]
def Complete := ∀ W ∈ trials,W.Checked

def cascadeI (W V : Trial) (b u n : ℕ) :=
  W ∈ trials ∧ V ∈ trials ∧ W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (primary.price u) W.z ∧
    n+92+W.price (36-u) < target ∧
    limits W (fun e v => decide (graphI e v (W.price v) true ∨ pairI W V b u n e v)) = true ∧
    limits V (fun e v => decide (graphI e v (V.price v) true)) = true

instance : Decidable (cascadeI W V b u n) := by unfold cascadeI;infer_instance

theorem cascade_sound (h : cascadeI W V b u n) (hc : Complete) :
    W.Checked ∧ V.Checked ∧ Cascade W V b u n := by
  obtain ⟨hw,hv,hb,hu,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨hc W hw,hc V hv,hb,hu,h₁.sound,h₂,fun e v he => ?_,fun e v he => ?_⟩
  · exact (of_decide_eq_true (limits_sound h₃ he)).imp graph_sound pair_sound
  exact graph_sound (of_decide_eq_true (limits_sound h₄ he))

def reserveFor (b u : ℕ) := if b = 9 ∧ u = 4 then corner else backup

def scalarCap (b u : ℕ) :=
  if u = 3 then 11000000000000000 else if u = 4 then
    (if b = 9 then 23710000000000000 else 20323000000000000) else 22000000000000000

def doneI (b u : ℕ) :=
  (b=10 ∧ u=4) ∨ graphI b u (primary.price u) true ∨
    (cascadeI (reserveFor b u) backup b u (scalarCap b u) ∧ graphI b u (scalarCap b u) true)

instance : Decidable (doneI b u) := by unfold doneI;infer_instance

def finalI (b u : ℕ) : Bool := decide (doneI b u)

theorem allocation_table : limits primary finalI = true := by decide +kernel

theorem allocation_done (ha : possible primary b u) : doneI b u := by
  exact of_decide_eq_true (limits_sound allocation_table ha)

end Scalar7108.Tests
end
end

section
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers
open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests
theorem scalar_exclusion (hr : Seed f y R) (g : Concrete k f y) (hc : Complete)
    (grid : ∀ H, Rich f y R H 6000000000000000 → H.totalDegree=10 → index H=4 → False) :
    False := by
  obtain ⟨H,h⟩ := hr.select g (hc primary (by decide))
  rcases allocation_done h.cap with ⟨hb,hu⟩ | h₀ | ⟨h₁,h₂⟩
  · have test : cascadeI backup backup 10 4 6000000000000000 := by decide +kernel
    obtain ⟨hw,hv,hh⟩ := cascade_sound test hc
    have plan : Cascade backup backup H.totalDegree (index H) 6000000000000000 := by
      rw [hb,hu]
      exact hh
    exact grid H (h.accumulate hr g hw hv plan) hb hu
  · exact h.toRich.reject g hr (graph_sound h₀)
  obtain ⟨hw,hv,hh⟩ := cascade_sound h₁ hc
  have hrich := h.accumulate hr g hw hv hh
  exact hrich.reject g hr (graph_sound h₂)

end Scalar7108.Raw
end
end

/- AsterAllocationTable71 -/
section
/-! Closed integer checks for every projected test and the complete complementary allocation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Tests
open Aster71.Layers
open Aster71.Census
open Layers Raw Census Finset
variable {a b u v i j m n l r t z s y w d c : ℕ} {W V : Trial}

theorem complete_projection (ht : trials.all checkProjection = true) (hw : W ∈ trials) :
    ∀ u : ℕ, 0 < u → u+W.t ≤ 36 →
      2*u-1 < 2*(W.width-1) ∧
      projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ)) < W.price u :=
  fun _ hu hv => projection_sound (List.all_eq_true.mp ht W hw) hu hv

end Scalar7108.Tests
end
end

/- AsterRampSum71 -/
section
/-! Exact sum of a positive-part descending arithmetic progression, with no case omitted at a zero endpoint. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

def ramp (m s n : ℕ) :=
  let j := min n (m/s+1)
  (2*j*m-j*(j-1)*s)/2

theorem ramp_raw (m s n : ℕ) (h : ∀ i : ℕ,i<n → i*s ≤ m) :
    (2*n*m-n*(n-1)*s)/2 = ∑ i ∈ range n,(m-i*s) := by
  have he : (∑ i ∈ range n,(m-i*s))+(∑ i ∈ range n,i)*s=n*m := by
    rw [sum_mul,←sum_add_distrib]
    conv_rhs => rw [←card_range n,←smul_eq_mul,←sum_const]
    exact sum_congr rfl (fun i hi => Nat.sub_add_cancel (h i (mem_range.mp hi)))
  have hf := congrArg (fun z => z*s) (sum_range_id_mul_two n)
  have hg : 2*n*m = 2*(∑ i ∈ range n,(m-i*s))+n*(n-1)*s := by
    linarith only [he,hf]
  rw [hg,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem ramp_eq (hs : 0 < s) (m n : ℕ) :
    ramp m s n = ∑ i ∈ range n,(m-i*s) := by
  let j := min n (m/s+1)
  have he (i : ℕ) : i < j ↔ i<n ∧ i*s ≤ m := by
    rw [show j=min n (m/s+1) from rfl,lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hs]
  refine (ramp_raw m s j (fun i hi => ((he i).mp hi).2)).trans ?_
  refine sum_subset (range_mono (min_le_left ..)) fun i hi hn => ?_
  rw [mem_range] at hi hn
  rw [he] at hn
  omega

theorem cut_range (f : ℕ → ℕ) (hl : l ≤ m) (hm : m ≤ n) :
    ∑ i ∈ range n,f i = ((∑ i ∈ range l,f i)+(∑ i ∈ range (m-l),f (l+i)))+
      ∑ i ∈ range (n-m),f (m+i) := by
  rw [←sum_range_add,Nat.add_sub_of_le hl,←sum_range_add,Nat.add_sub_of_le hm]

end Scalar7108.Contact
end
end

/- AsterFeeRamp71 -/
section
/-! The bounded contact fee splits into three arithmetic progressions with slopes four, three and one. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Scalar7108.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Aster71.Layers
open Aster71.Census
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

open Koala73.Geometry.Halyard71

def rowCharge (m n e u : ℕ) :=
  let l := min n (min e (u/3)+1)
  let h := min n (max l ((u-e)/2+1))
  ramp m 4 l + ramp (m-e-3*l) 3 (h-l) + ramp (m-u-h) 1 (n-h)

theorem rowCharge_eq (m n e u : ℕ) :
    rowCharge m n e u = ∑ i ∈ range n,(m-(i+min (min (3*i) (2*i+e)) u)) := by
  let l := min n (min e (u/3)+1)
  let h := min n (max l ((u-e)/2+1))
  have hl : l ≤ h := by unfold h l;omega
  have hh : h ≤ n := by unfold h;omega
  unfold rowCharge
  dsimp only
  rw [ramp_eq (by decide),ramp_eq (by decide),ramp_eq (by decide),cut_range _ hl hh]
  refine congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold l at *
    omega
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold h l at *
    omega
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  unfold h l at *
  omega

def rowFee (a w l m b c d : ℕ) :=
  rowCharge m (a+1-(b+c+d)) (l-d) (Tickets.limit b c (w-(b+2*c+3*d)) (l-d))

def rowCols (a d n b c r : ℕ) :=
  ramp (n-(b+c+r)*d) d (a+1-(b+c+r))

theorem rows_fee (a w l m : ℕ) :
    rows w l (rowFee a w l m) = cost a w l m := by
  refine rows_eq fun b c d _ _ => ?_
  rw [rowFee,rowCharge_eq]
  rfl

theorem rows_cols (hd : 0 < d) (a w l n : ℕ) :
    rows w l (rowCols a d n) = columns a w l d n := by
  refine rows_eq fun b c r _ _ => ?_
  rw [rowCols,ramp_eq hd]
  refine sum_congr rfl fun i _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change n-((b+c+r)*d+i*d)=n-d*(i+b+c+r)
  rw [show (b+c+r)*d+i*d=d*(i+b+c+r) by ring]

end Scalar7108.Contact
end
end

end
