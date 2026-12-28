-- Optimized pure-Nat kernel evaluators over iwantaname21's 71.12 submission be9d010b
-- (commit 31573dfd5); all mathematical definitions and exported theorems preserved.
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.ScalarSection
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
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

private def nMin (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
private def nMax (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

private theorem nMin_eq (a b : ℕ) : nMin a b = min a b := by
  unfold nMin
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, cond_true, Nat.min_eq_left h]
  · rw [Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht), cond_false, Nat.min_eq_right (by omega)]

private theorem nMax_eq (a b : ℕ) : nMax a b = max a b := by
  unfold nMax
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, cond_true, Nat.max_eq_right h]
  · rw [Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht), cond_false, Nat.max_eq_left (by omega)]

private def hotTestFast (a w m : ℕ) : Bool :=
  let n := nMax m (a + 2 * w)
  Nat.ble w a && Nat.ble (costFast a w n) (n * massFast a w - degFast a w)

private theorem hotTestFast_eq (a w m : ℕ) : hotTestFast a w m = hotTest a w m := by
  apply Bool.eq_iff_iff.mpr
  unfold hotTestFast hotTest; dsimp only; rw [nMax_eq]
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]

private def bulkTestFast (b u a w m j δ : ℕ) : Bool :=
  Nat.ble w a && Nat.ble (w - u) (a - b) &&
    Nat.ble (costFast a w m) (δ + costFast (a - b) (w - u) (m - j))

private theorem bulkTestFast_eq (b u a w m j δ : ℕ) :
    bulkTestFast b u a w m j δ = bulkTest b u a w m j δ := by
  apply Bool.eq_iff_iff.mpr
  unfold bulkTestFast bulkTest
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, and_assoc]

private def stepFast (b u a w Y₀ Y₁ m j δ : ℕ) : Bool :=
  let out := fastLine (a - b) (w - u) Y₁ (m - j)
  let income := fastLine a w Y₀ m + δ
  Nat.ble out income && bulkTestFast b u a w m j (income - out)

private theorem stepFast_eq (b u a w Y₀ Y₁ m j δ : ℕ) :
    stepFast b u a w Y₀ Y₁ m j δ = step b u a w Y₀ Y₁ m j δ := by
  apply Bool.eq_iff_iff.mpr
  unfold stepFast step; dsimp only; rw [bulkTestFast_eq]
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]

private def localTrimFast (b u a w y t : ℕ) : ℕ :=
  nMin y ((3 * (a - b) + (w - u) - 3 * t) / 5)

private theorem localTrimFast_eq (b u a w y t : ℕ) :
    localTrimFast b u a w y t = localTrim b u a w y t := nMin_eq ..

private def easyFast (a w y m : ℕ) : Bool :=
  Nat.ble (2 * w) a && Nat.ble (2 * y) w && Nat.ble (3 * m + 5 * y) (3 * a + w)

private theorem easyFast_iff (a w y m : ℕ) : easyFast a w y m = true ↔ easy a w y m := by
  unfold easyFast easy
  simp only [Bool.and_eq_true, Nat.ble_eq, and_assoc]

private def testOrderFast (b u a w y l t j δ : ℕ) : Bool :=
  let z := localTrimFast b u a w y t
  let v := z + l - (b + u)
  Nat.ble (b + u) (l + z) && easyFast a w z t && easyFast (a - b) (w - u) v (t - j) &&
    stepFast b u a w z v t j δ

private theorem testOrderFast_eq (b u a w y l t j δ : ℕ) :
    testOrderFast b u a w y l t j δ = testOrder b u a w y l t j δ := by
  apply Bool.eq_iff_iff.mpr
  unfold testOrderFast testOrder; dsimp only
  rw [localTrimFast_eq, stepFast_eq]
  simp only [Bool.and_eq_true, Nat.ble_eq, easyFast_iff, decide_eq_true_eq, and_assoc]

private theorem check_congr {f g : ℕ → Bool} (h : ∀ j, f j = g j) : ∀ n, check f n = check g n
  | 0 => rfl
  | n + 1 => by simp only [check, h n, check_congr h n]

def meterFast (b u a w y l m e δ : ℕ) : Bool :=
  Nat.ble b a && Nat.ble u w && Nat.ble l (a + w - y) && hotTestFast (a - b) (w - u) m &&
    check (fun j => testOrderFast b u a w y l (m - e * j) j δ) (b + u + 1)

theorem meterFast_eq (b u a w y l m e δ : ℕ) :
    meterFast b u a w y l m e δ = meter b u a w y l m e δ := by
  apply Bool.eq_iff_iff.mpr
  unfold meterFast meter
  rw [hotTestFast_eq, check_congr (fun j => testOrderFast_eq b u a w y l (m - e * j) j δ)]
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, and_assoc]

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

def volumeTestFast (b u a w y l d n i δ : ℕ) : Bool :=
  let r := a + w - y
  let ab := a - b
  let wu := w - u
  let rl := r - l
  Nat.ble (d * a) n && Nat.ble (d * ab) (n - i) &&
    easyFast a w (a + w - r) 0 && easyFast ab wu (ab + wu - rl) 0 &&
    Nat.blt (262144 * δ + (n - i) * valueCount ab wu wu wu rl + d * valueDegree a w w w r)
      (n * valueCount a w w w r + d * valueDegree ab wu wu wu rl)

theorem volumeTestFast_sound (h : volumeTestFast b u a w Y₀ l d n i δ = true) :
    advantage b u a w Y₀ l d n i δ := by
  unfold volumeTestFast at h; dsimp only at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, easyFast_iff] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hf⟩, hg⟩, h⟩ := h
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

theorem remove_tall (hH : Atom R H) (hh : (H.totalDegree+Raw.index H)*178353 ≤ altitude d H)
    (hf : F ≠ 0) (ha : altitude d F < m*178353) (hp : accepts pin msg m F)
    (hb : F ∈ box k a w w) :
    ∃ G ∈ box k a w w,¬H ∣ G ∧ ∃ n,altitude d G < n*178353 ∧ accepts pin msg n G := by
  suffices ∀ q,∀ F ∈ box k a w w,F.totalDegree < q → F ≠ 0 →
      ∀ m,altitude d F < m*178353 → accepts pin msg m F →
      ∃ G ∈ box k a w w,¬H ∣ G ∧ ∃ n,altitude d G < n*178353 ∧ accepts pin msg n G from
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
    ∃ s : Finset I,s.card=178353 ∧
      ∀ i ∈ s,((fam.g z).map ρ).eval (grid ρ i) = word ρ fam i := by
  obtain ⟨s,hs,hc⟩ := fam.choose_hits hz
  refine ⟨s,hc,fun i hi => ?_⟩
  rw [grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
  rfl

theorem tall_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hh : (H.totalDegree+Raw.index H)*178353 ≤ altitude d H)
    (hd : d ≤ 131071) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (92+H.totalDegree) (38+Raw.index H) := by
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
  tall : Below b u (92+b) (38+u) n
  supply : ∀ L : ℕ,d*b ≤ L → L ≤ (b+u)*178353 →
    ∃ a w m e δ,Meter b u a w m e δ ∧ Gain d L b u a w m e δ ∧ Below b u (a+b) (w+u) n

theorem grid_reject (g : Source ρ fam R E) (h : Rich fam jets R H n)
    (hh : GridCertificate d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 131071) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178353 ≤ altitude d H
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
