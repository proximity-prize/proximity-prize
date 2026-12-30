import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.HingeStack
import ProximityPrize.SubmissionLower.BevelRank
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option linter.all false
set_option Elab.async false

-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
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
