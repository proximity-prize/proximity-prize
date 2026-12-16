import ProximityPrize.SubmissionLower.FrontBranch3
import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.SubmissionLower.PortLow6
import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess
import ProximityPrize.SubmissionLower.Fast075
import ProximityPrize.SubmissionLower.Jet4_Subcase2bRoute
import ArkLib.ToMathlib.LinearAlgebra.FiniteDimensional
import ArkLib.ToMathlib.MvPolynomial.SupportWeight
import ArkLib.ToMathlib.RingTheory.MvPolynomial.StandardMonomials
import ArkLib.Data.Polynomial.Bivariate
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Finsupp.Interval
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option Elab.async false
set_option autoImplicit true

-- AnchorNinth82190. The four pivots used at contact 24000.
section Merged_AnchorPivot82180

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Contact83AnchorPivot82180
open K1_13 (Geom)
open K1_13_1_1 (Form bandSpace backShift targetOrder valueForm bandSpace_mul)
open MvPolynomial
open K1_13_1_1 (monomial_band capX)

structure E where
  a : ℕ
  b : ℕ
  c : ℕ
  f : ℕ
  deriving DecidableEq

def E.deg (e : E) := e.a+e.b+e.c+e.f
def E.index (e : E) := e.b+2*e.c+3*e.f
def E.order (e : E) := 3*e.a+e.c+2*e.f
def E.key (e : E) := 30000*e.a+20000*e.b+10001*e.c+64*e.f
noncomputable def mon (e : E) : Form :=
  MvPolynomial.X 0^e.a * MvPolynomial.X 1^e.b * MvPolynomial.X 2^e.c * MvPolynomial.X 3^e.f

noncomputable def encode : Form →ₐ[Geom] Polynomial Geom :=
  aeval (fun i => (Polynomial.X : Polynomial Geom)^(![30000,20000,10001,64] i : ℕ))

theorem encode_mon (e : E) : encode (mon e) = Polynomial.X ^ e.key := by
  simp [mon, encode, E.key, ← pow_mul, ← pow_add]

private theorem mono_band {e : E} {d lo hi top : ℕ} (hd : e.deg = d)
    (hl : lo ≤ e.index) (hh : e.index ≤ hi) (ht : e.f ≤ top) :
    mon e ∈ bandSpace d lo hi top := by
  apply monomial_band e.a e.b e.c e.f hd <;> first | exact ht | exact_mod_cast hl | exact_mod_cast hh

private theorem mono_order (e : E) : mon e ∈ restrictWeightedOrder targetOrder e.order := by
  have h := mul_mem_restrictWeightedOrder (mul_mem_restrictWeightedOrder
    (mul_mem_restrictWeightedOrder (pow_mem_restrictWeightedOrder (capX 0) e.a)
      (pow_mem_restrictWeightedOrder (capX 1) e.b)) (pow_mem_restrictWeightedOrder (capX 2) e.c))
    (pow_mem_restrictWeightedOrder (capX 3) e.f)
  simpa [mon,E.order,targetOrder, Nat.mul_comm, Nat.add_assoc] using h

abbrev Term := ℤ × E
noncomputable def poly : List Term → Form
  | [] => 0
  | (k,e)::xs => k • mon e + poly xs

theorem poly_band {d lo hi top : ℕ} (xs : List Term)
    (h : xs.all (fun t => decide (t.2.deg = d ∧ lo ≤ t.2.index ∧ t.2.index ≤ hi ∧ t.2.f ≤ top)) = true) :
    poly xs ∈ bandSpace d lo hi top := by
  induction xs with
  | nil => exact zero_mem _
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp,hr⟩ := h
    obtain ⟨hd,hl,hh,ht⟩ := of_decide_eq_true hp
    exact add_mem (zsmul_mem (mono_band hd hl hh ht) _) (ih hr)

theorem poly_order {o : ℕ} (xs : List Term)
    (h : xs.all (fun t => decide (o ≤ t.2.order)) = true) :
    poly xs ∈ restrictWeightedOrder targetOrder o := by
  induction xs with
  | nil => exact zero_mem _
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp,hr⟩ := h
    exact add_mem (zsmul_mem (restrictWeightedOrder_anti _ (of_decide_eq_true hp) (mono_order t.2)) _) (ih hr)

private theorem encoded_degree_le {b : ℕ} (xs : List Term)
    (h : xs.all (fun t => decide (t.2.key ≤ b)) = true) : (encode (poly xs)).degree ≤ (b : ℕ) := by
  induction xs with
  | nil => simp [poly]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp,hr⟩ := h
    rw [poly, map_add, map_zsmul, encode_mon]
    apply Polynomial.degree_add_le_of_degree_le _ (ih hr)
    rw [← Int.cast_smul_eq_zsmul (R := Geom)]
    exact (Polynomial.degree_smul_le _ _).trans ((Polynomial.degree_X_pow_le _).trans
      (WithBot.coe_le_coe.mpr (of_decide_eq_true hp)))

theorem encoded_degree {e : E} {b : ℕ} (xs : List Term) (h : b < e.key)
    (hu : xs.all (fun t => decide (t.2.key ≤ b)) = true) :
    (encode (poly ((1,e)::xs))).degree = (e.key : ℕ) := by
  rw [poly, one_zsmul, map_add, encode_mon, Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact (encoded_degree_le xs hu).trans_lt (WithBot.coe_lt_coe.mpr h)

structure Data where
  deg : ℕ
  lo : ℕ
  hi : ℕ
  top : ℕ
  ord : ℕ
  tag : ℕ
  deriving DecidableEq
def Data.plus (x y : Data) : Data := ⟨x.deg+y.deg,x.lo+y.lo,x.hi+y.hi,x.top+y.top,x.ord+y.ord,x.tag+y.tag⟩
def Data.times (n : ℕ) (x : Data) : Data := ⟨n*x.deg,n*x.lo,n*x.hi,n*x.top,n*x.ord,n*x.tag⟩
def Data.unit : Data := ⟨0,0,0,0,0,0⟩

structure Sound (v : Data) (q : Form) : Prop where
  band : q ∈ bandSpace v.deg v.lo v.hi v.top
  contact : backShift q ∈ restrictWeightedOrder targetOrder v.ord
  degree : (encode q).degree = (v.tag : ℕ)

theorem Sound.mul {u v : Data} {f g : Form} (h : Sound u f) (k : Sound v g) :
    Sound (u.plus v) (f*g) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Data.plus] using bandSpace_mul h.band k.band
  · rw [map_mul]; exact mul_mem_restrictWeightedOrder h.contact k.contact
  · rw [map_mul, Polynomial.degree_mul, h.degree, k.degree]; rfl

theorem sound_one : Sound Data.unit 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Data.unit,mon] using (mono_band (e := ⟨0,0,0,0⟩) (d := 0) (lo := 0) (hi := 0) (top := 0) rfl (by decide) (by decide) (by decide))
  · simp [Data.unit, restrictWeightedOrder_zero]
  · simp [Data.unit]

theorem Sound.pow {u : Data} {f : Form} (h : Sound u f) (n : ℕ) :
    Sound (u.times n) (f^n) := by
  induction n with
  | zero => simpa [Data.times,Data.unit] using sound_one
  | succ n ih => simpa [pow_succ,Data.times,Data.plus,Nat.succ_mul] using ih.mul h

def monoData (e : E) : Data := ⟨e.deg,e.index,e.index,e.f,e.c+2*e.f,e.key⟩
theorem sound_monomial (e : E) : Sound (monoData e) (mon e) := by
  refine ⟨mono_band rfl le_rfl le_rfl le_rfl, ?_, ?_⟩
  · have h0 : backShift (MvPolynomial.X 0) ∈ restrictWeightedOrder targetOrder 0 := by simp [restrictWeightedOrder_zero]
    have h := mul_mem_restrictWeightedOrder (mul_mem_restrictWeightedOrder
      (mul_mem_restrictWeightedOrder (pow_mem_restrictWeightedOrder h0 e.a)
        (pow_mem_restrictWeightedOrder (capX 1) e.b)) (pow_mem_restrictWeightedOrder (capX 2) e.c))
        (pow_mem_restrictWeightedOrder (capX 3) e.f)
    simpa [monoData,mon,map_mul,map_pow,K1_13_1_1.backShift_X_of_ne 1 (by decide),
      K1_13_1_1.backShift_X_of_ne 2 (by decide), K1_13_1_1.backShift_X_of_ne 3 (by decide),targetOrder,Nat.mul_comm] using h
  · rw [encode_mon, Polynomial.degree_X_pow]; rfl

end Contact83AnchorPivot82180

end Merged_AnchorPivot82180
section Merged_AnchorPivotFactors82180

set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Contact83AnchorPivot82180
open K1_13 (Geom)
open K1_13_1_1 (Form bandSpace backShift targetOrder valueForm)
open MvPolynomial
open Contact83AnchorPivot82180 (poly_band poly_order encoded_degree)

def src0 : List Term := [(1,⟨1,0,0,0⟩), (-1,⟨0,1,0,0⟩)]
private def dst0 : List Term := [(-1,⟨0,0,1,0⟩), (1,⟨0,0,0,1⟩), (1,⟨1,0,0,0⟩)]
def data0 : Data := ⟨1,0,1,0,1,30000⟩
theorem spec0 : Sound data0 (poly src0) := by
  refine ⟨poly_band _ (by decide +kernel), ?_, ?_⟩
  · have h : backShift (poly src0) = poly dst0 := by
      simp [src0,dst0,poly,mon,backShift,valueForm,map_ofNat, zsmul_eq_mul] <;> ring
    rw [h]
    exact poly_order _ (by decide +kernel)
  · exact encoded_degree (b := 20000) ([(-1,⟨0,1,0,0⟩)]) (by decide) (by decide)
def src3 : List Term := [(1,⟨1,1,0,0⟩), (-1,⟨0,2,0,0⟩), (1,⟨1,0,1,0⟩)]
private def dst3 : List Term := [(1,⟨0,1,0,1⟩), (1,⟨1,1,0,0⟩), (-1,⟨0,0,2,0⟩), (1,⟨0,0,1,1⟩), (1,⟨1,0,1,0⟩)]
def data3 : Data := ⟨2,1,2,0,2,50000⟩
theorem spec3 : Sound data3 (poly src3) := by
  refine ⟨poly_band _ (by decide +kernel), ?_, ?_⟩
  · have h : backShift (poly src3) = poly dst3 := by
      simp [src3,dst3,poly,mon,backShift,valueForm,map_ofNat, zsmul_eq_mul] <;> ring
    rw [h]
    exact poly_order _ (by decide +kernel)
  · exact encoded_degree (b := 40001) ([(-1,⟨0,2,0,0⟩), (1,⟨1,0,1,0⟩)]) (by decide) (by decide)
def src6 : List Term := [(1,⟨2,0,1,0⟩), (-2,⟨1,1,1,0⟩), (-1,⟨1,2,0,0⟩), (1,⟨0,3,0,0⟩), (1,⟨2,0,0,1⟩)]
private def dst6 : List Term := [(1,⟨0,0,3,0⟩), (-1,⟨0,0,2,1⟩), (-1,⟨0,0,1,2⟩), (-2,⟨1,0,2,0⟩), (1,⟨2,0,1,0⟩), (-1,⟨1,2,0,0⟩), (-2,⟨0,1,1,1⟩), (2,⟨0,1,0,2⟩), (2,⟨1,1,0,1⟩), (1,⟨0,0,0,3⟩), (2,⟨1,0,0,2⟩), (1,⟨2,0,0,1⟩)]
def data6 : Data := ⟨3,2,3,1,3,70001⟩
theorem spec6 : Sound data6 (poly src6) := by
  refine ⟨poly_band _ (by decide +kernel), ?_, ?_⟩
  · have h : backShift (poly src6) = poly dst6 := by
      simp [src6,dst6,poly,mon,backShift,valueForm,map_ofNat, zsmul_eq_mul] <;> ring
    rw [h]
    exact poly_order _ (by decide +kernel)
  · exact encoded_degree (b := 70000) ([(-2,⟨1,1,1,0⟩), (-1,⟨1,2,0,0⟩), (1,⟨0,3,0,0⟩), (1,⟨2,0,0,1⟩)]) (by decide) (by decide)
def src7 : List Term := [(1,⟨1,3,0,0⟩), (-1,⟨0,4,0,0⟩), (1,⟨1,2,1,0⟩), (1,⟨2,0,2,0⟩), (-1,⟨2,1,0,1⟩)]
private def dst7 : List Term := [(1,⟨1,3,0,0⟩), (3,⟨0,2,1,1⟩), (1,⟨1,2,1,0⟩), (-2,⟨0,1,3,0⟩), (1,⟨0,0,4,0⟩), (1,⟨0,1,2,1⟩), (-2,⟨0,0,3,1⟩), (2,⟨1,1,2,0⟩), (1,⟨0,0,2,2⟩), (-2,⟨1,0,3,0⟩), (2,⟨1,0,2,1⟩), (1,⟨2,0,2,0⟩), (-2,⟨0,2,0,2⟩), (2,⟨0,1,1,2⟩), (-2,⟨1,2,0,1⟩), (-1,⟨0,1,0,3⟩), (2,⟨1,1,1,1⟩), (-2,⟨1,1,0,2⟩), (-1,⟨2,1,0,1⟩)]
def data7 : Data := ⟨4,3,4,1,3,90000⟩
theorem spec7 : Sound data7 (poly src7) := by
  refine ⟨poly_band _ (by decide +kernel), ?_, ?_⟩
  · have h : backShift (poly src7) = poly dst7 := by
      simp [src7,dst7,poly,mon,backShift,valueForm,map_ofNat, zsmul_eq_mul] <;> ring
    rw [h]
    exact poly_order _ (by decide +kernel)
  · exact encoded_degree (b := 80064) ([(-1,⟨0,4,0,0⟩), (1,⟨1,2,1,0⟩), (1,⟨2,0,2,0⟩), (-1,⟨2,1,0,1⟩)]) (by decide) (by decide)

end Contact83AnchorPivot82180

end Merged_AnchorPivotFactors82180
section Merged_AnchorPivotRank82180

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

namespace Contact83AnchorPivot82180
open K1_13 (Geom)
open MvPolynomial
open scoped BigOperators
theorem independent {V ι : Type} [AddCommGroup V] [Module Geom V] [Fintype ι]
    (f : V →ₗ[Geom] Polynomial Geom) (v : ι → V) (tag : ι → ℕ) (inj : Function.Injective tag)
    (hdeg : ∀ i, (f (v i)).degree = (tag i : ℕ)) : LinearIndependent Geom v := by
  classical
  refine (Fintype.linearIndependent_iff (v := v)).mpr ?_
  intro w hw j
  by_contra hj
  let a := Finset.univ.filter fun i => w i ≠ 0
  obtain ⟨i,hi,hiMax⟩ := a.exists_max_image tag
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have hwi := (Finset.mem_filter.mp hi).2
  let t := (Polynomial.lcoeff Geom (tag i)).comp f
  have hz := congrArg t hw
  simp only [map_sum,map_smul,map_zero] at hz
  rw [Finset.sum_eq_single i] at hz
  · change w i * (f (v i)).coeff (tag i) = 0 at hz
    have hn : f (v i) ≠ 0 := fun h => by simpa [h] using hdeg i
    have hd := Polynomial.natDegree_eq_of_degree_eq_some (hdeg i)
    rw [← hd,Polynomial.coeff_natDegree] at hz
    exact (mul_ne_zero hwi (Polynomial.leadingCoeff_ne_zero.mpr hn)) hz
  · intro b _ hbi
    by_cases hb : w b = 0
    · simp [hb]
    · have lt : tag b < tag i := lt_of_le_of_ne
        (hiMax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)) (fun e => hbi (inj e))
      change w b * (f (v b)).coeff (tag i) = 0
      rw [Polynomial.coeff_eq_zero_of_degree_lt (by rw [hdeg]; exact WithBot.coe_lt_coe.mpr lt),mul_zero]
  · simp


end Contact83AnchorPivot82180

end Merged_AnchorPivotRank82180

-- Low48PrimaryPivotRect. Rectangle band count used on the plateau.
section Merged_Low48PrimaryPivotRect

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

namespace Contact83Low48PrimaryPivot
open K1_13 (Geom)
open K1_13_2 K1_13_2_3 Finset
open scoped BigOperators

/-- Twice the triangular number of the positive part of an integer. -/
def twiceTri (x : ℤ) : ℤ := max 0 x * (max 0 x + 1)

private theorem tri_step (x : ℤ) : twiceTri (x+1) - twiceTri x = 2 * max 0 (x+1) := by
  by_cases hx : 0 ≤ x
  · simp only [twiceTri, max_eq_right hx, max_eq_right (show 0 ≤ x+1 by omega)]
    ring
  · have h1 : x+1 ≤ 0 := by omega
    simp [twiceTri, max_eq_left h1, max_eq_left (le_of_not_ge hx)]

private theorem sum_ramp (a b k : ℤ) (h : a ≤ b) :
    (∑ l ∈ Ico a b, 2 * max 0 (l-k+1)) = twiceTri (b-k) - twiceTri (a-k) := by
  rw [Int.Ico_eq_finset_map, sum_map]
  let n := (b-a).toNat
  have hn : a+(n : ℤ) = b := by dsimp [n]; omega
  have eq (l : ℕ) :
      2 * max 0 (a+(l : ℤ)-k+1) =
        twiceTri (a+((l+1 : ℕ) : ℤ)-k) - twiceTri (a+(l : ℤ)-k) := by
    push_cast
    rw [show a+((l : ℤ)+1)-k = a+(l : ℤ)-k+1 by ring, tri_step]
  change (∑ l ∈ range n, 2 * max 0 (a+(l : ℤ)-k+1)) = _
  simp_rw [eq]
  rw [sum_range_sub (fun l : ℕ => twiceTri (a+(l : ℤ)-k)) n, hn]
  simp

private theorem cut_card (q0 q1 l k : ℤ) (hq : q0 ≤ q1) :
    (((Ico q0 q1).filter (fun q => k ≤ l-q)).card : ℤ) =
      max 0 (l-k+1-q0) - max 0 (l-k+1-q1) := by
  have eq : (Ico q0 q1).filter (fun q => k ≤ l-q) = Ico q0 (min q1 (l-k+1)) := by
    ext q
    simp only [mem_filter, mem_Ico, lt_min_iff]
    omega
  rw [eq, Int.card_Ico]
  omega

def cutFee (l0 l1 q0 q1 k : ℤ) : ℤ :=
  twiceTri (l1-k-q0) - twiceTri (l0-k-q0) -
    (twiceTri (l1-k-q1) - twiceTri (l0-k-q1))

private theorem sum_cut (l0 l1 q0 q1 k : ℤ) (hl : l0 ≤ l1) (hq : q0 ≤ q1) :
    2 * ↑(((Ico l0 l1).product (Ico q0 q1)).filter (fun x => k ≤ x.1-x.2)).card =
      cutFee l0 l1 q0 q1 k := by
  rw [natCast_card_filter (fun x : ℤ × ℤ => k ≤ x.1-x.2)]
  have hprod :
      (∑ x ∈ (Ico l0 l1).product (Ico q0 q1), if k ≤ x.1-x.2 then (1 : ℤ) else 0) =
        ∑ l ∈ Ico l0 l1, ∑ q ∈ Ico q0 q1, if k ≤ l-q then (1 : ℤ) else 0 :=
    sum_product (Ico l0 l1) (Ico q0 q1) (fun x : ℤ × ℤ => if k ≤ x.1-x.2 then (1 : ℤ) else 0)
  rw [hprod]
  unfold cutFee
  have eq (l : ℤ) :
      (∑ q ∈ Ico q0 q1, (if k ≤ l-q then (1 : ℤ) else 0)) =
        max 0 (l-k+1-q0) - max 0 (l-k+1-q1) := by
    rw [← cut_card q0 q1 l k hq, natCast_card_filter]
  simp_rw [eq, mul_sum, mul_sub]
  rw [sum_sub_distrib]
  have ramp (q : ℤ) : (∑ l ∈ Ico l0 l1, 2 * max 0 (l-k+1-q)) =
      twiceTri (l1-k-q) - twiceTri (l0-k-q) := by
    have h (l : ℤ) : l-k+1-q = l-(k+q)+1 := by ring
    simp_rw [h]
    simpa only [sub_add_eq_sub_sub] using sum_ramp l0 l1 (k+q) hl
  rw [ramp, ramp]

def fee2 (l0 l1 q0 q1 a b : ℤ) : ℤ :=
  cutFee l0 l1 q0 q1 a - cutFee l0 l1 q0 q1 b

theorem band_card (l0 l1 q0 q1 a b : ℤ)
    (hl : l0 ≤ l1) (hq : q0 ≤ q1) (hab : a ≤ b) :
    2 * ↑(((Ico l0 l1).product (Ico q0 q1)).filter
      (fun x => a ≤ x.1-x.2 ∧ x.1-x.2 < b)).card = fee2 l0 l1 q0 q1 a b := by
  let S := (Ico l0 l1).product (Ico q0 q1)
  let A := S.filter (fun x => a ≤ x.1-x.2 ∧ x.1-x.2 < b)
  let B := S.filter (fun x => b ≤ x.1-x.2)
  have disjoint : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have ha := (mem_filter.mp hx).2.2
    have hb := (mem_filter.mp hy).2
    omega
  have union : A ∪ B = S.filter (fun x => a ≤ x.1-x.2) := by
    ext x
    by_cases h : x ∈ S
    · simp only [A, B, mem_union, mem_filter, h, true_and]
      omega
    · simp [A, B, h]
  have hcard : (A.card : ℤ) + B.card = ((S.filter (fun x => a ≤ x.1-x.2)).card : ℤ) := by
    exact_mod_cast ((card_union_of_disjoint disjoint).symm.trans (congrArg card union))
  have hA := sum_cut l0 l1 q0 q1 a hl hq
  have hB := sum_cut l0 l1 q0 q1 b hl hq
  change 2 * (A.card : ℤ) = _
  change 2 * ((S.filter (fun x => a ≤ x.1-x.2)).card : ℤ) = _ at hA
  change 2 * (B.card : ℤ) = _ at hB
  unfold fee2
  omega
end Contact83Low48PrimaryPivot

end Merged_Low48PrimaryPivotRect

-- Wide50EulerPrimaryBlock and Wide50EulerPrimaryFamily.
section Merged_Wide50EulerPrimaryBlock

set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Contact83Wide50EulerPrimary
open K1_13_2 K1_13_2_3
open scoped BigOperators
def denN (u : ℕ) : ℕ :=
  let q := u / 6
  let r := u % 6
  1 + r * (r + 1) / 2 + q * (22 + 7 * r + r * (r - 1) / 2) +
    (57 + 6 * r) * (q * (q - 1) / 2) + 6 * q * (q - 1) * (q - 2)

def dd (a b : ℕ) : ℕ := if b ≤ a then denN (a - b) else 0

theorem den_alg (q r : ℕ) (hr : r < 6) :
    (1 + (r:ℤ)*(r+1)/2 + q*(22+7*r+ r*(r-1)/2) + (57+6*r)*(q*(q-1)/2) + 6*q*(q-1)*(q-2) : ℤ) =
    ((1 + r*(r+1)/2 + q*(22+7*r+r*(r-1)/2) + (57+6*r)*(q*(q-1)/2) + 6*q*(q-1)*(q-2) : ℕ):ℤ) := by
  interval_cases r <;> rcases q with _ | _ | _ | q <;> simp <;> omega

theorem denominator_nat (v c : ℕ) : denominator ((v : ℤ) - c) = ((dd v c : ℕ) : ℤ) := by
  unfold dd
  by_cases h : c ≤ v
  · rw [if_pos h]
    have e : (v : ℤ) - c = ((v - c : ℕ) : ℤ) := by omega
    rw [e]
    generalize v - c = u
    unfold denominator denN
    rw [if_neg (by omega)]
    have hq : ((u:ℤ)/6) = ((u/6 : ℕ):ℤ) := by omega
    have hr : ((u:ℤ)%6) = ((u%6 : ℕ):ℤ) := by omega
    simp only [hq, hr]
    exact den_alg (u/6) (u%6) (by omega)
  · rw [if_neg h]
    unfold denominator
    rw [if_pos (by omega)]
    rfl

def cumP (d u : ℕ) : ℤ :=
  let v := min u (3*d)
  ((denN v + dd v (2*d+3) + dd v (2*d+4) + dd v (2*d+5) : ℕ) : ℤ) -
    ((dd v (d+1) + dd v (d+2) + dd v (d+3) + dd v (3*d+6) : ℕ) : ℤ)
def cumI (d u : ℤ) : ℤ := if d < 0 || u < 0 then 0 else cumP d.toNat u.toNat

theorem dd_zero (v : ℕ) : dd v 0 = denN v := by simp [dd]

theorem cumulative_eq (d u : ℤ) : cumulative d u = cumI d u := by
  unfold cumulative cumI
  by_cases h : d < 0 || u < 0
  · simp [h]
  · rw [if_neg h, if_neg h]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h
    obtain ⟨hd, hu⟩ := h
    obtain ⟨d', rfl⟩ := Int.eq_ofNat_of_zero_le hd
    obtain ⟨u', rfl⟩ := Int.eq_ofNat_of_zero_le hu
    simp only [Int.toNat_natCast]
    unfold cumP
    have hv : min (u' : ℤ) (3 * (d' : ℤ)) = ((min u' (3*d' ) : ℕ) : ℤ) := by push_cast; rfl
    rw [hv]
    generalize min u' (3*d') = v
    have e0 := denominator_nat v 0
    have e1 := denominator_nat v (d'+1)
    have e2 := denominator_nat v (d'+2)
    have e3 := denominator_nat v (d'+3)
    have e4 := denominator_nat v (2*d'+3)
    have e5 := denominator_nat v (2*d'+4)
    have e6 := denominator_nat v (2*d'+5)
    have e7 := denominator_nat v (3*d'+6)
    push_cast at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
    rw [dd_zero] at e0
    simp only [sub_zero] at e0
    have a1 : (v:ℤ) - d' - 1 = v - (d' + 1) := by ring
    have a2 : (v:ℤ) - d' - 2 = v - (d' + 2) := by ring
    have a3 : (v:ℤ) - d' - 3 = v - (d' + 3) := by ring
    have a4 : (v:ℤ) - 2*d' - 3 = v - (2*d' + 3) := by ring
    have a5 : (v:ℤ) - 2*d' - 4 = v - (2*d' + 4) := by ring
    have a6 : (v:ℤ) - 2*d' - 5 = v - (2*d' + 5) := by ring
    have a7 : (v:ℤ) - 3*d' - 6 = v - (3*d' + 6) := by ring
    rw [a1, a2, a3, a4, a5, a6, a7, e0, e1, e2, e3, e4, e5, e6, e7]
    push_cast
    ring

def cappedCountI (d u cap : ℤ) : ℤ :=
  if cap < 0 then 0 else cumI d u - cumI (d - cap - 1) (u - 3 * (cap + 1))
theorem cappedCount_eq : cappedCount = cappedCountI := by
  funext d u cap
  simp only [cappedCount, cappedCountI, cumulative_eq]
def oldCountI (F : Flag) : ℤ :=
  cappedCountI F.degree F.upper F.cap -
    cappedCountI F.degree (min F.upper (F.lower - 1)) F.cap
theorem oldCount_eq : oldCount = oldCountI := by
  funext F
  simp only [oldCount, oldCountI, cappedCount_eq]
def targetCountI (F : Flag) : ℤ :=
  let balance := F.order - 1 - F.lower + F.degree
  if balance < 0 then 0 else
    let removed := min F.degree (balance / 4) + 1
    cumI F.degree (F.order - 1) - cumI (F.degree - removed) (F.order - 1 - 3 * removed) -
      cumI F.degree (F.lower - 1) + cumI (F.degree - removed) (F.lower - 1)
theorem targetCount_eq : targetCount = targetCountI := by
  funext F
  simp only [targetCount, targetCountI, cumulative_eq]
def kernelLowerI (F : Flag) : ℤ :=
  if F.degree < 0 || F.upper < 0 || F.cap < 0 then 0 else oldCountI F - targetCountI F
end Contact83Wide50EulerPrimary

end Merged_Wide50EulerPrimaryBlock
section Merged_PrimaryTaperMoments

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

namespace Contact83TaperMoments

open K1_13_2 (denominator cumulative)
open Finset
open scoped BigOperators

open K1_13_2_3 (scaled_denominator polyDen denominator_of_neg)

/-- Twenty-four times the sum of the denominator counts at indices strictly below `n`. -/
def denPrefix (n : ℤ) : ℤ :=
  if n < 0 then 0 else
    let q := n / 6
    let r := n % 6
    984*q + 3084*q*(q-1) + 1728*q*(q-1)*(q-2) + 216*q*(q-1)*(q-2)*(q-3) +
      24*r + 4*r*(r-1)*(r+1) + 12*q*(44*r + 7*r*(r-1)) +
      4*q*r*(r-1)*(r-2) + 12*q*(q-1)*(57*r + 3*r*(r-1)) +
      144*r*q*(q-1)*(q-2)

theorem denPrefix_succ (n : ℤ) :
    denPrefix (n+1) = denPrefix n + 24 * denominator n := by
  by_cases hn : n < 0
  · rw [denominator_of_neg _ hn, show denPrefix n = 0 by simp [denPrefix, hn]]
    by_cases h : n + 1 < 0
    · simp [denPrefix, h]
    · have he : n + 1 = 0 := by omega
      rw [he]
      rfl
  have hn₁ : ¬ n + 1 < 0 := by omega
  have hden := scaled_denominator n (by omega)
  let q := n / 6
  let r := n % 6
  have hq : n / 6 = q := rfl
  have hr : n % 6 = r := rfl
  simp only [denPrefix, ite_eq_right hn, ite_eq_right hn₁, hq, hr]
  rw [hq, hr] at hden
  unfold polyDen at hden
  by_cases hf : r = 5
  · have hq₁ : (n+1)/6 = q+1 := by dsimp [q, r] at *; omega
    have hr₁ : (n+1)%6 = 0 := by dsimp [r] at *; omega
    rw [hq₁, hr₁, hf]
    rw [hf] at hden
    linear_combination -12*hden
  · have hq₁ : (n+1)/6 = q := by dsimp [q, r] at *; omega
    have hr₁ : (n+1)%6 = r+1 := by dsimp [r] at *; omega
    rw [hq₁, hr₁]
    linear_combination -12*hden

private theorem shift_succ (n a : ℤ) :
    denPrefix ((n+1)-a) = denPrefix (n-a) + 24 * denominator (n-a) := by
  rw [show n+1-a = (n-a)+1 by ring, denPrefix_succ]

def basePrefix (d u : ℤ) : ℤ :=
  denPrefix u - denPrefix (u-(d+1)) - denPrefix (u-(d+2)) - denPrefix (u-(d+3)) +
  denPrefix (u-(2*d+3)) + denPrefix (u-(2*d+4)) + denPrefix (u-(2*d+5)) -
  denPrefix (u-(3*d+6))

def cumPrefix (d n : ℕ) : ℤ :=
  let u := min n (3*d+1)
  basePrefix d u + 24 * ((n-u : ℕ) : ℤ) * cumulative d (3*d)

private theorem basePrefix_succ (d n : ℕ) (hn : n ≤ 3*d) :
    basePrefix d ((n : ℤ)+1) = basePrefix d n + 24 * cumulative d n := by
  have hzn : ¬ (n : ℤ) < 0 := by omega
  have hzd : ¬ (d : ℤ) < 0 := by omega
  have hnd : (n : ℤ) ≤ 3*d := by omega
  simp only [basePrefix, denPrefix_succ n, shift_succ, cumulative, hzn, hzd,
    Bool.false_or, decide_false, Bool.false_eq_true, ite_false, min_eq_left hnd]
  ring

theorem cumPrefix_succ (d n : ℕ) :
    cumPrefix d (n+1) = cumPrefix d n + 24 * cumulative d n := by
  by_cases h : n ≤ 3*d
  · simp only [cumPrefix, min_eq_left (show n+1 ≤ 3*d+1 by omega),
      min_eq_left (show n ≤ 3*d+1 by omega), Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul,
      add_zero, Nat.cast_add, Nat.cast_one, basePrefix_succ d n h]
  · have hcast : (3*d+1 : ℕ) ≤ n := by omega
    have hn : (3 : ℤ) * d ≤ n := by omega
    have he : cumulative d n = cumulative d (3*d) := by
      simp [cumulative, show ¬ (d : ℤ) < 0 by omega, show ¬ (n : ℤ) < 0 by omega,
        show ¬ (3 : ℤ)*d < 0 by omega, min_eq_right hn]
    simp only [cumPrefix, min_eq_right hcast,
      min_eq_right (show 3*d+1 ≤ n+1 by omega), he]
    have hsub : (n+1-(3*d+1) : ℕ) = n-(3*d+1)+1 := by omega
    simp only [hsub, Nat.cast_add, Nat.cast_one]
    ring

theorem cumulative_prefix (d n : ℕ) :
    24 * (∑ u ∈ range n, cumulative d (u : ℤ)) = cumPrefix d n := by
  induction n with
  | zero =>
      have hz (v : ℤ) (hv : v ≤ 0) : denPrefix v = 0 := by
        rcases lt_or_eq_of_le hv with h | rfl
        · simp [denPrefix, h]
        · rfl
      simp only [sum_range_zero, mul_zero, cumPrefix, zero_min, Nat.sub_zero, Nat.cast_zero,
        zero_mul, add_zero, basePrefix]
      symm
      simp only [hz 0 (le_refl _), hz (0-((d : ℤ)+1)) (by omega),
        hz (0-((d : ℤ)+2)) (by omega), hz (0-((d : ℤ)+3)) (by omega),
        hz (0-(2*(d : ℤ)+3)) (by omega), hz (0-(2*(d : ℤ)+4)) (by omega),
        hz (0-(2*(d : ℤ)+5)) (by omega), hz (0-(3*(d : ℤ)+6)) (by omega),
        sub_zero, add_zero]
  | succ n ih => rw [sum_range_succ, mul_add, ih, cumPrefix_succ d n]
end Contact83TaperMoments

end Merged_PrimaryTaperMoments

-- Z6970ExpandedCappedArithmetic. Guarded natural counts.
section Merged_Z6970ExpandedCappedArithmetic

set_option Elab.async false
set_option maxRecDepth 25000

namespace Low6969GateCell
open scoped BigOperators
def denN (u : ℕ) : ℕ :=
  1 + (u % 6) * (u % 6 + 1) / 2 + (u / 6) * (22 + 7 * (u % 6) + (u % 6) * (u % 6 - 1) / 2) +
    (57 + 6 * (u % 6)) * ((u / 6) * (u / 6 - 1) / 2) + 6 * (u / 6) * (u / 6 - 1) * (u / 6 - 2)

def dg (v c : ℕ) : ℕ := bif Nat.ble c v then denN (v - c) else 0

def cumPV (V d : ℕ) : ℕ := dg V 0 + dg V (2 * d + 3) + dg V (2 * d + 4) + dg V (2 * d + 5)

def cumQV (V d : ℕ) : ℕ := dg V (d + 1) + dg V (d + 2) + dg V (d + 3) + dg V (3 * d + 6)

def cumP (d u : ℕ) : ℕ := cumPV (min u (3 * d)) d

def cumQ (d u : ℕ) : ℕ := cumQV (min u (3 * d)) d
theorem denN_eq (n : ℕ) : K1_13_2.denominator (n : ℤ) = (denN n : ℤ) := by
  unfold K1_13_2.denominator denN
  rw [if_neg (by omega)]
  have hq : ((n : ℤ) / 6) = ((n / 6 : ℕ) : ℤ) := by omega
  have hr : ((n : ℤ) % 6) = ((n % 6 : ℕ) : ℤ) := by omega
  simp only [hq, hr]
  have hr6 : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize n % 6 = r at *
  generalize n / 6 = q at *
  rcases q with _ | _ | q <;> interval_cases r <;> push_cast <;> simp <;> ring_nf <;> simp

theorem den_eq (v c : ℕ) : K1_13_2.denominator ((v : ℤ) - (c : ℤ)) = (dg v c : ℤ) := by
  unfold dg
  by_cases h : c ≤ v
  · have : Nat.ble c v = true := Nat.ble_eq_true_of_le h
    rw [this, show (v : ℤ) - c = ((v - c : ℕ) : ℤ) by omega]
    exact denN_eq _
  · have : Nat.ble c v = false := by
      cases e : Nat.ble c v
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h
    rw [this]
    unfold K1_13_2.denominator
    rw [if_pos (by omega)]
    rfl

theorem cum_eq (d u : ℕ) : K1_13_2.cumulative (d : ℤ) (u : ℤ) = (cumP d u : ℤ) - cumQ d u := by
  unfold K1_13_2.cumulative
  have h0 : (decide ((d : ℤ) < 0) || decide ((u : ℤ) < 0)) = false := by simp
  rw [h0]
  simp only [Bool.false_eq_true, if_false]
  have hv : min (u : ℤ) (3 * (d : ℤ)) = ((min u (3 * d) : ℕ) : ℤ) := by push_cast; rfl
  rw [hv]
  unfold cumP cumQ cumPV cumQV
  generalize min u (3 * d) = V
  have e0 := den_eq V 0
  have e1 := den_eq V (d + 1)
  have e2 := den_eq V (d + 2)
  have e3 := den_eq V (d + 3)
  have e4 := den_eq V (2 * d + 3)
  have e5 := den_eq V (2 * d + 4)
  have e6 := den_eq V (2 * d + 5)
  have e7 := den_eq V (3 * d + 6)
  push_cast at e0 e1 e2 e3 e4 e5 e6 e7
  rw [sub_zero] at e0
  have r1 : (V : ℤ) - d - 1 = V - (d + 1) := by ring
  have r2 : (V : ℤ) - d - 2 = V - (d + 2) := by ring
  have r3 : (V : ℤ) - d - 3 = V - (d + 3) := by ring
  have r4 : (V : ℤ) - 2 * d - 3 = V - (2 * d + 3) := by ring
  have r5 : (V : ℤ) - 2 * d - 4 = V - (2 * d + 4) := by ring
  have r6 : (V : ℤ) - 2 * d - 5 = V - (2 * d + 5) := by ring
  have r7 : (V : ℤ) - 3 * d - 6 = V - (3 * d + 6) := by ring
  rw [r1, r2, r3, r4, r5, r6, r7, e0, e1, e2, e3, e4, e5, e6, e7]
  push_cast
  ring
end Low6969GateCell
end Merged_Z6970ExpandedCappedArithmetic

-- Low48PrimaryPivotRect
section
set_option Elab.async false
section Merged_PrimaryTaperBudget
set_option Elab.async false
section Merged_PrimaryTaperBudget
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace Contact83TaperBudget
open K1_13 (Geom)
open K1_13_2 K1_13_2_3
open PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators
def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRange f n + f n
theorem sumRange_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, Finset.sum_range_succ, ih]
theorem sumRange_fin (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ k : Fin n, f k.val := by
  rw [sumRange_eq, Fin.sum_univ_eq_sum_range]
end Contact83TaperBudget
end Merged_PrimaryTaperBudget
end Merged_PrimaryTaperBudget
end
-- Wide50EulerPrimaryBlock
section
set_option Elab.async false
section Merged_Low48PrimaryPivotBinParity
set_option Elab.async false
section Merged_Low48PrimaryPivotAggregate
section Merged_KoalaAffineTriangle
set_option autoImplicit false
namespace Contact83KoalaAffineTriangle
open scoped BigOperators
def twiceTriangle (x : ℤ) : ℤ :=
  let q := max 0 x
  q * (q + 1)
private def polynomial (a d : ℤ) (n : ℕ) : ℤ :=
  let m : ℤ := n
  6 * m * a * (a + 1) + 3 * d * (2 * a + 1) * m * (m - 1) +
    d * d * m * (m - 1) * (2 * m - 1)
private def closed (a d : ℤ) (n : ℕ) : ℤ := polynomial a d n / 6
private def firstPositive (a d : ℤ) : ℕ := ((-a)/d+1).toNat
private def fast (a d : ℤ) (n : ℕ) : ℤ :=
  if 0 < d then
    let j := min n (firstPositive a d)
    if j = n then 0 else closed (a+d*(j : ℤ)) d (n-j)
  else if d < 0 then
    closed a d (min n (firstPositive (-a) (-d)))
  else
    (n : ℤ) * twiceTriangle a
def sumFast (a d lo : ℤ) (n : ℕ) : ℤ := fast (a+d*lo) d n
end Contact83KoalaAffineTriangle
end Merged_KoalaAffineTriangle
section Merged_KoalaPiecewiseTriangle
set_option autoImplicit false
set_option Elab.async false
namespace Contact83KoalaPiecewiseTriangle
open Finset
open scoped BigOperators
structure Line where
  a : ℤ
  d : ℤ
def Line.at (f : Line) (x : ℤ) : ℤ := f.a + f.d*x
def Line.sub (f g : Line) : Line := ⟨f.a-g.a,f.d-g.d⟩
private def ordered (f g : Line) (lo hi : ℤ) : Prop :=
  f.at lo ≤ g.at lo ∧ f.at hi ≤ g.at hi
private instance (f g : Line) (lo hi : ℤ) : Decidable (ordered f g lo hi) := by
  unfold ordered
  infer_instance
structure BandCuts where
  l0 : ℤ
  q1 : ℤ
  first : ℤ
  last : ℤ
private def lineCutSum (b : BandCuts) (l q : Line) (k lo : ℤ) (n : ℕ) : ℤ :=
  let sum := Contact83KoalaAffineTriangle.sumFast
  sum (l.a-k-q.a) (l.d-q.d) lo n -
    sum (b.l0-k-q.a) (-q.d) lo n -
    (sum (l.a-k-b.q1) l.d lo n -
      (n : ℤ) * Contact83KoalaAffineTriangle.twiceTriangle (b.l0-k-b.q1))
def lineBandSum (b : BandCuts) (l q : Line) (lo : ℤ) (n : ℕ) : ℤ :=
  lineCutSum b l q b.first lo n - lineCutSum b l q b.last lo n
end Contact83KoalaPiecewiseTriangle
end Merged_KoalaPiecewiseTriangle
end Merged_Low48PrimaryPivotAggregate
section Merged_Low48PrimaryPivotBinParity
section Merged_KoalaLinearWindow
set_option autoImplicit false
namespace Contact83KoalaLinearWindow
open Finset Contact83KoalaPiecewiseTriangle
structure Span where
  lo : ℤ
  hi : ℤ
def Span.finset (s : Span) : Finset ℤ := Ico s.lo s.hi
def Span.keep (s : Span) (f : Line) : Span :=
  if 0 < f.d then
    ⟨max s.lo (-(f.a/f.d)), s.hi⟩
  else if f.d < 0 then
    ⟨s.lo, min s.hi (f.a/(-f.d)+1)⟩
  else if 0 ≤ f.a then s
  else ⟨0,0⟩
theorem mem_keep (s : Span) (f : Line) (x : ℤ) :
    x ∈ (s.keep f).finset ↔ x ∈ s.finset ∧ 0 ≤ f.at x := by
  unfold Span.keep
  by_cases hpos : 0 < f.d
  · rw [ite_eq_left hpos]
    simp only [Span.finset, mem_Ico, max_le_iff]
    have h : -(f.a/f.d) ≤ x ↔ 0 ≤ f.at x := by
      rw [neg_le, Int.le_ediv_iff_mul_le hpos, Line.at]
      rw [neg_mul, mul_comm x f.d]
      omega
    tauto
  rw [ite_eq_right hpos]
  by_cases hneg : f.d < 0
  · rw [ite_eq_left hneg]
    simp only [Span.finset, mem_Ico, lt_min_iff]
    have h : x < f.a/(-f.d)+1 ↔ 0 ≤ f.at x := by
      rw [Int.lt_add_one_iff, Int.le_ediv_iff_mul_le (by omega : 0 < -f.d), Line.at]
      rw [mul_neg, mul_comm x f.d]
      omega
    tauto
  rw [ite_eq_right hneg]
  have hz : f.d = 0 := by omega
  simp [Line.at,hz]
  split <;> simp_all [Span.finset]
def Span.split (s : Span) (f : Line) : Span × Span :=
  (s.keep f, s.keep ⟨-f.a-1,-f.d⟩)
theorem split_sum (s : Span) (f : Line) (g : ℤ → ℤ) :
    (∑ x ∈ s.finset, g x) =
      (∑ x ∈ (s.split f).1.finset, g x) + ∑ x ∈ (s.split f).2.finset, g x := by
  unfold Span.split
  have hneg (x : ℤ) : 0 ≤ (Line.mk (-f.a-1) (-f.d)).at x ↔ f.at x < 0 := by
    simp only [Line.at, neg_mul]
    omega
  have hu : (s.keep f).finset ∪ (s.keep ⟨-f.a-1,-f.d⟩).finset = s.finset := by
    ext x
    simp only [mem_union, mem_keep, hneg]
    by_cases hx : x ∈ s.finset <;> simp [hx, le_or_gt 0 (f.at x)]
  have hd : Disjoint (s.keep f).finset (s.keep ⟨-f.a-1,-f.d⟩).finset := by
    refine disjoint_left.mpr fun x h₁ h₂ => ?_
    have ha := ((mem_keep s f x).mp h₁).2
    have hb := (hneg x).mp ((mem_keep s ⟨-f.a-1,-f.d⟩ x).mp h₂).2
    omega
  rw [← hu, sum_union hd]
def Span.size (s : Span) : ℕ := (s.hi-s.lo).toNat
theorem Span.sum_eq_range (s : Span) (g : ℤ → ℤ) :
    (∑ x ∈ s.finset, g x) = ∑ i ∈ range s.size, g (s.lo + (i : ℤ)) := by
  rw [Span.finset, Int.Ico_eq_finset_map, sum_map]
  rfl
open Contact83KoalaPiecewiseTriangle (lineBandSum)
def Span.charge (s : Span) (b : BandCuts) (l q : Line) : ℤ :=
  if s.hi ≤ s.lo ∨ (l.d = 0 ∧ l.a = b.l0) ∨ (q.d = 0 ∧ q.a = b.q1) then 0
  else lineBandSum b l q s.lo s.size
end Contact83KoalaLinearWindow
end Merged_KoalaLinearWindow
end Merged_Low48PrimaryPivotBinParity
end Merged_Low48PrimaryPivotBinParity
section Merged_Wide50EulerPrimaryBlock
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Contact83Wide50EulerPrimary
open K1_13_2 K1_13_2_3
open scoped BigOperators
theorem kernelLower_eq : kernelLower = kernelLowerI := by
  funext F
  simp only [kernelLower, kernelLowerI, oldCount_eq, targetCount_eq]
end Contact83Wide50EulerPrimary
end Merged_Wide50EulerPrimaryBlock
end
-- Z6969Pack0832
section
set_option Elab.async false
section Merged_Z6969Pack0832
set_option Elab.async false
section Z6969Source2269
set_option autoImplicit true
set_option Elab.async false
section Merged_R6960Low6969FatDefs
set_option Elab.async false
section
namespace Low6969Fat
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
abbrev firstOrder : ℕ := 3975818
abbrev secondOrder : ℕ := 1815862
def mixedWeight (a : SeedVar →₀ ℕ) : ℕ :=
  6921 * a none + 48661 * a.some.degree
theorem mixedWeight_add (a b : SeedVar →₀ ℕ) :
    mixedWeight (a + b) = mixedWeight a + mixedWeight b := by
  simp only [mixedWeight, Finsupp.add_apply, Finsupp.some_add, map_add, Nat.mul_add]
  ac_rfl
abbrev seedCap (a : K1_13.Shape) : ℕ := if a.b = 6789 then 10300 else 14200
def Caps27 {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ seedCap a
def Source27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t : ℕ) (F : PhysicalRow) : Prop :=
  Source w P L a t F ∧ seedDegree F ≤ seedCap a
def HasRank27 {Γ s} (w : I → K) (P : K1_13.PoleData Γ s) (L : ResidueChart P)
    (a : K1_13.Shape) (t n : ℕ) : Prop :=
  ∃ e : Fin n → PhysicalRow, LinearIndependent Geom e ∧ ∀ i, Source27 w P L a t (e i)
abbrev commonBox : K1_13.Shape := ⟨324, 101, 0⟩
abbrev resultantBox : K1_13.Shape := ⟨166649800, 56350000, 0⟩
structure FatEquations where
  common : K1_13.Row 3
  residual : K1_13.Row 3
  common_ne : common ≠ 0
  residual_ne : residual ≠ 0
  common_total : common.totalDegree ≤ commonBox.b
  common_index : K1_13.indexDegree common ≤ commonBox.j
  residual_total : residual.totalDegree ≤ resultantBox.b
  residual_index : K1_13.indexDegree residual ≤ resultantBox.j
def topPay (i : ℕ) := if i=4 then 4 else if i=1 then 6 else if i=2 then 8 else 10
def topSeed (i : ℕ) := if i=4 then 4 else if i=1 then 6 else 7
def commonTotalAt (allow b j : ℕ) (top : Bool) : ℕ :=
  if top then 60 + topSeed allow * (b + 2*(j/3)) else 332
def commonIndexAt (allow j : ℕ) (top : Bool) : ℕ :=
  if top then 17 + topSeed allow * (j + 2*(j/3)) else 104
structure CommonPair (F G : GenericRow) (allow : ℕ) where
  fixed : Finset GenericRow
  moving : Finset GenericRow
  pure : (Polynomial GenericX)
  exponent : GenericRow → ℕ
  left : GenericRow
  right : GenericRow
  pure_ne : pure ≠ 0
  pure_degree : pure.natDegree ≤ 59600
  fixed_kind : ∀ f ∈ fixed, Irreducible f ∧ 0 < jetTotal f ∧ seedDegree f = 0
  moving_kind : ∀ f ∈ moving, Irreducible f ∧ 0 < jetTotal f ∧
    0 < seedDegree f
  moving_cases : (∀ f ∈ moving, f.degreeOf (some 2) = 0) ∨
    (0 < allow ∧ jetTotal (∏ f ∈ moving, f) ≤ 3 ∧ seedDegree (∏ f ∈ moving, f) ≤ topSeed allow ∧ (jetTotal (∏ f ∈ moving, f) * seedDegree (∏ f ∈ moving, f) ≤ topPay allow ∨ (allow=2 ∧ jetTotal (∏ f ∈ moving, f)=2 ∧ seedDegree (∏ f ∈ moving, f)=5)))
  fixed_total : jetTotal (∏ f ∈ fixed, f) ≤ 60
  fixed_index : jetIndex (∏ f ∈ fixed, f) ≤ 17
  moving_total : jetTotal (∏ f ∈ moving, f) ≤ 8
  moving_index : jetIndex (∏ f ∈ moving, f) ≤ 2
  moving_seed : seedDegree (∏ f ∈ moving, f) ≤ 45
  moving_total_seed : jetTotal (∏ f ∈ moving, f) * seedDegree (∏ f ∈ moving, f) ≤ 136
  moving_index_seed : (2 * jetIndex (∏ f ∈ moving, f) + 1) * seedDegree (∏ f ∈ moving, f) ≤ 87
  left_eq : F = (pureSeed pure * (∏ f ∈ fixed, f ^ exponent f) *
    (∏ f ∈ moving, f ^ exponent f)) * left
  right_eq : G = (pureSeed pure * (∏ f ∈ fixed, f ^ exponent f) *
    (∏ f ∈ moving, f ^ exponent f)) * right
  left_ne : left ≠ 0
  right_ne : right ≠ 0
  proper : IsRelPrime left right
  left_caps : Caps27 firstBox left
  right_caps : Caps27 secondBox right
def MixedOrder (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ) : Prop :=
  ∀ a ∈ (translate (atPoint z y) F).support, d ≤ mixedWeight a
def PairOrders (F G : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) : Prop :=
  MixedOrder F z y firstOrder ∧ MixedOrder G z y secondOrder
end
end Low6969Fat
end
section
namespace Low6969Fat
noncomputable section
open K1 K1_13
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open P0_9_4 (clear_denominators)
open scoped Polynomial BigOperators
abbrev fatOrder : ℕ := 21437
def Holds (E : FatEquations) (S : (Polynomial K1_13.Geom)) : Prop :=
  K1_13.atJet E.common S = 0 ∨ K1_13.OrderAt E.residual S fatOrder
def Equations : Prop :=
  ∀ (w : I → K) (Γ : Finset K) (s : K → (Polynomial K)),
    (∀ γ ∈ Γ, (s γ).natDegree ≤ 133378) →
    (∀ γ ∈ Γ, ∃ T : Finset I, 179730 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i) →
    ∀ P : K1_13.PoleData Γ s, P.H.natDegree ≤ 2307 →
    ∃ (book : Finset K1.K) (E : FatEquations), book.card ≤ 59600 ∧
      ∀ γ ∈ Γ, γ ∉ book → Holds E (K1_13.extend (s γ))
end
end Low6969Fat
end
end Merged_R6960Low6969FatDefs
end Z6969Source2269
end Merged_Z6969Pack0832
end
-- Z6969Pack0836
section
section ZMerged_R6970LayerMass
set_option Elab.async false
namespace R6970LayerMass
open Finset
theorem layer_mass {ι : Type*} (sites : Finset ι) (w : ι → ℕ)
    (cap d copies : ℕ) :
    d * (∑ n ∈ range copies, (sites.filter (fun i => (n + 1) * d + w i ≤ cap)).card)
        ≤ ∑ i ∈ sites, (cap - w i) := by
  classical
  by_cases hpos : d = 0
  · simp [hpos]
  have hd : 0 < d := Nat.pos_of_ne_zero hpos
  calc
    _ = ∑ n ∈ range copies, ∑ i ∈ sites,
        if (n + 1) * d + w i ≤ cap then d else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_filter]
      simp [Nat.mul_comm]
    _ = ∑ i ∈ sites, ∑ n ∈ range copies,
        if (n + 1) * d + w i ≤ cap then d else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
      have sub : ((range copies).filter (fun n => (n + 1) * d + w i ≤ cap))
          ⊆ range ((cap - w i) / d) := by
        intro n hn
        have fit := (Finset.mem_filter.mp hn).2
        have hmul : (n + 1) * d ≤ cap - w i := by omega
        exact Finset.mem_range.mpr ((Nat.le_div_iff_mul_le hd).mpr hmul)
      exact (Nat.mul_le_mul_right d
        ((Finset.card_le_card sub).trans_eq (Finset.card_range _))).trans
        (Nat.div_mul_le_self _ _)
theorem degree_budget {ι : Type*} (sites : Finset ι) (w : ι → ℕ)
    (cap d copies step rank : ℕ)
    (fit : rank ≤ step * ∑ n ∈ range copies,
      (sites.filter (fun i => (n + 1) * d + w i ≤ cap)).card) :
    rank * d ≤ step * ∑ i ∈ sites, (cap - w i) := by
  exact (Nat.mul_le_mul_right d fit).trans (by
    rw [Nat.mul_assoc, Nat.mul_comm _ d]
    exact Nat.mul_le_mul_left step (layer_mass sites w cap d copies))
end R6970LayerMass
end ZMerged_R6970LayerMass
section ZMerged_R6970FatMoments2297
set_option Elab.async false
section Merged_R6970FatMomentsBase
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace R6970FatMoments
open Finset K1_13_4_2 K1_13_4_2_1
private abbrev Triple := Σ _ : ℕ, Σ _ : ℕ, ℕ
private def byGrade (B : ℕ) : Finset Triple :=
  (range (B + 1)).sigma fun q => (range (min q 1150 + 1)).sigma fun k =>
    range (min (q - k) (2300 - 2 * k) + 1)
private def byDeficit (B : ℕ) : Finset Triple :=
  (range 1151).sigma fun k => (range (2300 - 2 * k + 1)).sigma fun l =>
    range (B - (k + l) + 1)
set_option linter.constructorNameAsVariable false in
private theorem jetSum_deficit {M : Type*} [AddCommMonoid M] {B : ℕ} (hB : 2300 ≤ B)
    (f : ℕ → ℕ → ℕ → M) :
    jetSum B (fun q k l => f k l (B - q)) =
      ∑ k ∈ range 1151, ∑ l ∈ range (2300 - 2 * k + 1),
        ∑ r ∈ range (B - (k + l) + 1), f k l r := by
  calc
    _ = ∑ t ∈ byGrade B, f t.2.1 t.2.2 (B - t.1) := by
      simp only [jetSum, byGrade, sum_sigma]
    _ = ∑ t ∈ byDeficit B, f t.1 t.2.1 t.2.2 := by
      refine sum_nbij' (fun t : Triple => ⟨t.2.1, t.2.2, B - t.1⟩)
        (fun t : Triple => ⟨B - t.2.2, t.1, t.2.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨q, k, l⟩ h
        simp only [byGrade, byDeficit, mem_sigma, mem_range, Nat.lt_succ_iff, le_min_iff] at *
        omega
      · rintro ⟨k, l, r⟩ h
        simp only [byGrade, byDeficit, mem_sigma, mem_range, Nat.lt_succ_iff, le_min_iff] at *
        omega
      · rintro ⟨q, k, l⟩ h
        simp only [byGrade, mem_sigma, mem_range] at h
        rw [show B - (B - q) = q by omega]
      · rintro ⟨k, l, r⟩ h
        simp only [byDeficit, mem_sigma, mem_range] at h
        rw [show B - (B - r) = r by omega]
    _ = _ := by simp only [byDeficit, sum_sigma]
def sumJets (f : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ k ∈ range 1151, ∑ j ∈ range (2301-2*k),
    ∑ i ∈ range (6821-k-j), f k j i
private theorem deficit (f : ℕ → ℕ → ℕ → ℕ) :
    sumJets f = jetSum 6820 (fun q k j => f k j (6820-q)) := by
  refine Eq.trans ?_ (jetSum_deficit (B := 6820) (by decide) f).symm
  unfold sumJets
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [show 2301-2*k = 2300-2*k+1 by omega]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show 6821-k-j = 6820-(k+j)+1 by omega]
theorem from_moment (c a d e value : ℕ)
    (hc : antidifference (slice 6820 c a d e) 1151 = 17280 * (value : ℤ)) :
    sumJets (fun k j i => c + a*(j+2*k) + d*i + e*i^2) = value :=
  (deficit _).trans (moment_eq 6820 c a d e value (by decide) hc)
theorem const_moment (c value : ℕ)
    (hc : antidifference (slice 6820 c 0 0 0) 1151 = 17280 * (value : ℤ)) :
    sumJets (fun _ _ _ => c) = value := by
  simpa only [Nat.zero_mul, Nat.add_zero] using from_moment c 0 0 0 value hc
end R6970FatMoments
end Merged_R6970FatMomentsBase
section Merged_R6970FatMoments2297
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace R6970FatMoments2297
open R6970FatMoments
open Finset K1_13_4_2 K1_13_4_2_1
theorem total_room : sumJets (fun k j i => 6820-(i+j+k)) = 21445461275685 := by
  have reflect : sumJets (fun k j i => 6820-(i+j+k)) = sumJets (fun _ _ i => i) := by
    unfold sumJets
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    convert Finset.sum_range_reflect (fun i : ℕ => i) (6821-k-j) using 1
    apply Finset.sum_congr rfl
    intro i hi
    change 6820 - (i+j+k) = 6821 - k - j - 1 - i
    omega
  apply reflect.trans
  simpa only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add] using
    from_moment 0 0 1 0 21445461275685 (by decide +kernel)
private theorem add_three (f g h : ℕ → ℕ → ℕ → ℕ)
    (value : ∀ k < 1151, ∀ j < 2301-2*k, ∀ i < 6821-k-j, f k j i + g k j i = h k j i) :
    sumJets f + sumJets g = sumJets h := by
  unfold sumJets
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    value k (mem_range.mp hk) j (mem_range.mp hj) i (mem_range.mp hi)
private theorem complement (k j : ℕ) (hk : k < 1151) (hj : j < 2301-2*k) :
    2300-(j+2*k)+(j+2*k)=2300 := by omega
private theorem index_add :
    sumJets (fun k j _ => 2300-(j+2*k)) + sumJets (fun k j _ => j+2*k)
      = sumJets (fun _ _ _ => 2300) :=
  add_three (fun k j _ => 2300-(j+2*k)) (fun k j _ => j+2*k) (fun _ _ _ => 2300)
    (fun k hk j hj _ _ => complement k j hk hj)
private theorem index_spent : sumJets (fun k j _ => j+2*k) = 11226084124875 := by
  simpa only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add] using
    from_moment 0 1 0 0 11226084124875 (by decide +kernel)
private theorem left_of_total {a b c u v : ℕ} (h : a+b=c) (hb : b=u) (hc : c=v+u) :
    a=v := by omega
theorem index_room : sumJets (fun k j _ => 2300-(j+2*k)) = 6053692758425 :=
  left_of_total (a := sumJets (fun k j _ => 2300-(j+2*k)))
    (b := sumJets (fun k j _ => j+2*k)) (c := sumJets (fun _ _ _ => 2300))
    (u := 11226084124875) (v := 6053692758425) index_add index_spent
    (const_moment 2300 (6053692758425+11226084124875) (by decide +kernel))
theorem seed_room : sumJets (fun _ _ _ => ∑ z ∈ range 14201, (14200 - z)) =
    757508605126164100 := by
  have reflect := Finset.sum_range_reflect (fun z : ℕ => z) 14201
  change (∑ z ∈ range 14201, (14200-z)) = ∑ z ∈ range 14201, z at reflect
  have subtotal : (∑ z ∈ range 14201, (14200-z)) = 100827100 :=
    reflect.trans ((Finset.sum_range_id 14201).trans (by decide))
  exact (congrArg (fun n : ℕ => sumJets (fun _ _ _ => n)) subtotal).trans
    (const_moment 100827100 757508605126164100 (by decide +kernel))
theorem with_seed (f : ℕ → ℕ → ℕ → ℕ) :
    (∑ k ∈ range 1151, ∑ j ∈ range (2301-2*k), ∑ i ∈ range (6821-k-j),
       ∑ _z ∈ range 14201, f k j i) = 14201 * sumJets f := by
  simp only [sumJets, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, Finset.mul_sum]
end R6970FatMoments2297
end Merged_R6970FatMoments2297
end ZMerged_R6970FatMoments2297
section ZMerged_Z6969Pack0836
set_option Elab.async false
section Z6969Source2274
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.Low6969CubicTariff
open K1_13 (Shape InBox ceilDiv mixed32 chart)
abbrev degree : ℕ := 133378
abbrev length : ℕ := degree + 1
end Research6969.Low6969CubicTariff
end Z6969Source2274
section Z6969Source2275
set_option autoImplicit true
set_option Elab.async false
set_option autoImplicit true
namespace Low6969Prices
open K1_13 (Row Shape shape extend OnFactor FatEligible)
open Research6969
abbrev taylorLength := Low6969CubicTariff.length
end Low6969Prices
end Z6969Source2275
section Z6969Source2277
set_option autoImplicit true
set_option Elab.async false
section Merged_R6960Low6969FatBank24000Defs
set_option Elab.async false
section
namespace Low6969FatBank24000
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
abbrev seedCap : ℕ := 10300
def Caps27 {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ seedCap
end
end Low6969FatBank24000
end
end Merged_R6960Low6969FatBank24000Defs
section Merged_R6960Low6969FatBank24000Seed
set_option Elab.async false
section
namespace Low6969FatBank24000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open MvPolynomial
open Low6969FatBank24000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_2 (seedView seedCoeff flatCoeff coeff_mem_capped normalize normalize_mem_capped node_coeff toRow contactWeight_eq)
private theorem seedCoeff_eq_zero27 {F : PhysicalRow} (hS : seedDegree F ≤ 10300)
    {n : ℕ} (hn : 10300 < n) : seedCoeff n F = 0 := by
  have hdeg : (seedView F).natDegree ≤ 10300 := by
    simpa only [seedView, natDegree_optionEquivLeft, seedDegree] using hS
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hn)
private theorem mem_contact_of_origin_eq_zero27 {x v : Geom} {F : PhysicalRow}
    (hS : seedDegree F ≤ 10300)
    (h : ∀ n : Fin 10301, originAt 5020 (normalize x v (flatCoeff n F)) = 0) :
    F ∈ contactAt x v 5020 := by
  apply (mem_contactAt x v F 5020).mpr
  intro e
  let P := (backwardShift x v F).coeff (e.some.optionElim (e none))
  let E := Polynomial.taylorEquiv x
  have hE : E ((Polynomial.X - Polynomial.C x) ^ (5020 - 3 * e (some 0))) =
      Polynomial.X ^ (5020 - 3 * e (some 0)) := by
    have hX : E (Polynomial.X - Polynomial.C x) = Polynomial.X := by
      rw [map_sub]
      change Polynomial.taylor x Polynomial.X - Polynomial.taylor x (Polynomial.C x) = _
      simp
    rw [map_pow, hX]
  have hP : P = (backwardShift x v F).coeff e := by simp [P]
  rw [← hP, ← map_dvd_iff E, hE, Polynomial.X_pow_dvd_iff]
  intro i hi
  have hcoeff : E P =
      (toRow (shear (normalize x v (flatCoeff (e none) F)))).coeff e.some :=
    (node_coeff x v F (e none) e.some).symm
  rw [hcoeff]
  change ((optionEquivRight Geom (Fin 3) _).coeff e.some).coeff i = 0
  rw [optionEquivRight_coeff_coeff]
  by_cases hn : e none < 10301
  · have hz := congrArg (fun Q : Flat => Q.coeff (e.some.optionElim i)) (h ⟨e none, hn⟩)
    change (weightedTruncation contactWeight 5020
      (shear (normalize x v (flatCoeff (e none) F)))).coeff (e.some.optionElim i) = 0 at hz
    have hlt : (e.some.optionElim i).weight contactWeight < 5020 := by
      rw [contactWeight_eq]
      change i + 3 * e (some 0) < 5020
      omega
    rw [coeff_weightedTruncation] at hz
    simpa only [hlt, ite_true] using hz
  · have hz := seedCoeff_eq_zero27 hS (n := e none) (by omega)
    have hz' : flatCoeff (e none) F = 0 := by
      change toRow.symm (seedCoeff (e none) F) = 0
      rw [hz, map_zero]
    simp [hz']
private def nodeInput (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) (n : Fin 10301) : V →ₗ[Geom] Capped b.box.b :=
  ((normalize x v).toLinearMap ∘ₗ flatCoeff n ∘ₗ V.subtype).codRestrict _
    (fun F => normalize_mem_capped (coeff_mem_capped (hcap F F.2).1 n) x v)
private def nodeMap (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) : V →ₗ[Geom] (Fin 10301 → cappedRange b.box.b 5020) :=
  LinearMap.pi fun n =>
    ((originAt 5020).domRestrict (Capped b.box.b)).rangeRestrict ∘ₗ nodeInput b x v V hcap n
theorem codim_le_cappedRange27 (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hcap : ∀ F ∈ V, Caps27 b.box F) :
    codimIn V (contactAt x v 5020) ≤ 10301 * Module.finrank Geom (cappedRange b.box.b 5020) := by
  let A := nodeMap b x v V hcap
  have hzero (F : A.ker) : (F.1 : PhysicalRow) ∈ contactAt x v 5020 := by
    apply mem_contact_of_origin_eq_zero27 (hcap F.1 F.1.2).2
    intro n
    have h := congrFun (LinearMap.mem_ker.mp F.2) n
    have hval := congrArg (fun z : cappedRange b.box.b 5020 => z.val) h
    change originAt 5020 (normalize x v (flatCoeff n F.1.1)) = 0 at hval
    exact hval
  let f : A.ker →ₗ[Geom] ↥(V ⊓ contactAt x v 5020) :=
    (V.subtype ∘ₗ A.ker.subtype).codRestrict _ fun F => Submodule.mem_inf.mpr ⟨F.1.2, hzero F⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun s : ↥(V ⊓ contactAt x v 5020) => (s : PhysicalRow)) h
    exact he
  have hk := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hr := Submodule.finrank_le A.range
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  have hnull := LinearMap.finrank_range_add_finrank_ker (K := Geom)
    (V := ↥V) (V₂ := Fin 10301 → cappedRange b.box.b 5020) A
  unfold codimIn
  omega
end
end Low6969FatBank24000Seed
end
section
namespace Low6969FatBank24000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open Low6969FatBank24000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_2 (bank_bound plane_rank_le)
theorem contact_bound27 (x v : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hcap : ∀ F ∈ V, Caps27 (Bank.first).box F) :
    codimIn V (contactAt x v 5020) ≤ 10301 * 10799701022121 := by
  obtain ⟨p, hp⟩ := grade5020
  apply (codim_le_cappedRange27 .first x v V hcap).trans
  apply Nat.mul_le_mul_left
  apply (cappedRange_le_sum 6789 (fun q k => blockBound q (offset k) (p q k) 5020) ?_).trans hp
  intro q hq k hk
  exact (rank_originBlock_le_plane q k 5020).trans
    (plane_rank_le K1_13_4_2_2_1.proof (K1_13_4_2_2_2.proof 5020) (by omega) hk (p q k))
end
end Low6969FatBank24000Seed
end
section
namespace Low6969FatBank24000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open Low6969FatBank24000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3 (clearedTest clearedTest_apply)
open K1_13_4_2 (codim_inf_le codim_finset_inf_le codim_antitone dimension_of_debits)
def c2_27 : Prop :=
  ∀ (a : Shape) (α : Geom) (N D : (Polynomial Geom)), D ≠ 0 →
    N.natDegree ≤ 1 → D.natDegree ≤ 1 →
    let z₀ : GenericSeed := algebraMap (Polynomial Geom) GenericSeed N / algebraMap (Polynomial Geom) GenericSeed D
    ∃ p : ∀ q : Fin (a.b + 1), PhysicalRow →ₗ[Geom] (JetCoeff a q.val → (Polynomial Geom)),
      ∀ F : PhysicalRow, Caps27 a F →
        (∀ e ∈ (centered z₀ F).support, admissible a e) ∧
        ∀ (q : Fin (a.b + 1)) (c : JetCoeff a q.val),
          (p q F c).natDegree ≤ 10300 + (a.b - q.val) ∧
          algebraMap (Polynomial Geom) GenericSeed (p q F c) =
            (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q.val) *
              localCoeff a α q.val c (centered z₀ F)
end
end Low6969FatBank24000Seed
end
section
namespace Low6969FatBank24000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_2
open Low6969FatBank24000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3_2 (cleared cleared_apply clearedFactor support_bounds grade_sub centered_admissible map_cleared seedMap grade)
private theorem cleared_degree27 {a : Shape} {α : Geom} {N D : (Polynomial Geom)}
    (hN : N.natDegree ≤ 1) (hD : D.natDegree ≤ 1) {F : PhysicalRow} (hF : Caps27 a F)
    (q : Fin (a.b + 1)) (c : JetCoeff a q.val) :
    (cleared a α N D q F c).natDegree ≤ 10300 + (a.b - q.val) := by
  classical
  rw [cleared_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  split
  next he =>
    apply (Polynomial.natDegree_smul_le _ _).trans
    obtain ⟨hB, _, _, _⟩ := support_bounds hF.1 hm
    have hU : m none ≤ 10300 :=
      (MvPolynomial.le_degreeOf_of_mem_support none hm).trans hF.2
    have hq := grade_sub hB (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) he
    have hn : (N ^ (m (some 0) - k)).natDegree ≤ m (some 0) - k :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ hN)
    have hd : (D ^ (a.b - grade m)).natDegree ≤ a.b - grade m :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ hD)
    calc
      _ ≤ (m none + (m (some 0) - k)) + (a.b - grade m) := by
        unfold clearedFactor
        apply Polynomial.natDegree_mul_le.trans
        apply Nat.add_le_add _ hd
        apply Polynomial.natDegree_mul_le.trans
        apply Nat.add_le_add _ hn
        exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
      _ ≤ _ := by omega
  next => simp
theorem proof27 : c2_27 := by
  intro a α N D hD hNdeg hDdeg
  have hD' : seedMap D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2 hD
  refine ⟨cleared a α N D, fun F hF => ⟨centered_admissible _ hF.1, ?_⟩⟩
  intro q c
  exact ⟨cleared_degree27 hNdeg hDdeg hF q c, map_cleared hD' hF.1 q c⟩
end
end Low6969FatBank24000Seed
end
end Merged_R6960Low6969FatBank24000Seed
end Z6969Source2277
section Z6969Source2278
set_option autoImplicit true
set_option Elab.async false
section Merged_R6960Low6969FatBank32000Defs
set_option Elab.async false
section
namespace Low6969FatBank32000
noncomputable section
open K1 (I K)
open K1_13 (Geom)
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators
abbrev seedCap : ℕ := 14200
def Caps27 {R : Type*} [CommSemiring R] (a : K1_13.Shape) (F : SeedRow R) : Prop :=
  Caps a F ∧ seedDegree F ≤ seedCap
end
end Low6969FatBank32000
end
end Merged_R6960Low6969FatBank32000Defs
section Merged_R6960Low6969FatBank32000Seed
set_option Elab.async false
section
namespace Low6969FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open MvPolynomial
open Low6969FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_2 (seedView seedCoeff flatCoeff coeff_mem_capped normalize normalize_mem_capped node_coeff toRow contactWeight_eq)
private theorem seedCoeff_eq_zero27 {F : PhysicalRow} (hS : seedDegree F ≤ 14200)
    {n : ℕ} (hn : 14200 < n) : seedCoeff n F = 0 := by
  have hdeg : (seedView F).natDegree ≤ 14200 := by
    simpa only [seedView, natDegree_optionEquivLeft, seedDegree] using hS
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hn)
private theorem mem_contact_of_origin_eq_zero27 {x v : Geom} {F : PhysicalRow}
    (hS : seedDegree F ≤ 14200)
    (h : ∀ n : Fin 14201, originAt 5040 (normalize x v (flatCoeff n F)) = 0) :
    F ∈ contactAt x v 5040 := by
  apply (mem_contactAt x v F 5040).mpr
  intro e
  let P := (backwardShift x v F).coeff (e.some.optionElim (e none))
  let E := Polynomial.taylorEquiv x
  have hE : E ((Polynomial.X - Polynomial.C x) ^ (5040 - 3 * e (some 0))) =
      Polynomial.X ^ (5040 - 3 * e (some 0)) := by
    have hX : E (Polynomial.X - Polynomial.C x) = Polynomial.X := by
      rw [map_sub]
      change Polynomial.taylor x Polynomial.X - Polynomial.taylor x (Polynomial.C x) = _
      simp
    rw [map_pow, hX]
  have hP : P = (backwardShift x v F).coeff e := by simp [P]
  rw [← hP, ← map_dvd_iff E, hE, Polynomial.X_pow_dvd_iff]
  intro i hi
  have hcoeff : E P =
      (toRow (shear (normalize x v (flatCoeff (e none) F)))).coeff e.some :=
    (node_coeff x v F (e none) e.some).symm
  rw [hcoeff]
  change ((optionEquivRight Geom (Fin 3) _).coeff e.some).coeff i = 0
  rw [optionEquivRight_coeff_coeff]
  by_cases hn : e none < 14201
  · have hz := congrArg (fun Q : Flat => Q.coeff (e.some.optionElim i)) (h ⟨e none, hn⟩)
    change (weightedTruncation contactWeight 5040
      (shear (normalize x v (flatCoeff (e none) F)))).coeff (e.some.optionElim i) = 0 at hz
    have hlt : (e.some.optionElim i).weight contactWeight < 5040 := by
      rw [contactWeight_eq]
      change i + 3 * e (some 0) < 5040
      omega
    rw [coeff_weightedTruncation] at hz
    simpa only [hlt, ite_true] using hz
  · have hz := seedCoeff_eq_zero27 hS (n := e none) (by omega)
    have hz' : flatCoeff (e none) F = 0 := by
      change toRow.symm (seedCoeff (e none) F) = 0
      rw [hz, map_zero]
    simp [hz']
private def nodeInput (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) (n : Fin 14201) : V →ₗ[Geom] Capped b.box.b :=
  ((normalize x v).toLinearMap ∘ₗ flatCoeff n ∘ₗ V.subtype).codRestrict _
    (fun F => normalize_mem_capped (coeff_mem_capped (hcap F F.2).1 n) x v)
private def nodeMap (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    (hcap : ∀ F ∈ V, Caps27 b.box F) : V →ₗ[Geom] (Fin 14201 → cappedRange b.box.b 5040) :=
  LinearMap.pi fun n =>
    ((originAt 5040).domRestrict (Capped b.box.b)).rangeRestrict ∘ₗ nodeInput b x v V hcap n
theorem codim_le_cappedRange27 (b : Bank) (x v : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hcap : ∀ F ∈ V, Caps27 b.box F) :
    codimIn V (contactAt x v 5040) ≤ 14201 * Module.finrank Geom (cappedRange b.box.b 5040) := by
  let A := nodeMap b x v V hcap
  have hzero (F : A.ker) : (F.1 : PhysicalRow) ∈ contactAt x v 5040 := by
    apply mem_contact_of_origin_eq_zero27 (hcap F.1 F.1.2).2
    intro n
    have h := congrFun (LinearMap.mem_ker.mp F.2) n
    have hval := congrArg (fun z : cappedRange b.box.b 5040 => z.val) h
    change originAt 5040 (normalize x v (flatCoeff n F.1.1)) = 0 at hval
    exact hval
  let f : A.ker →ₗ[Geom] ↥(V ⊓ contactAt x v 5040) :=
    (V.subtype ∘ₗ A.ker.subtype).codRestrict _ fun F => Submodule.mem_inf.mpr ⟨F.1.2, hzero F⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    have he := congrArg (fun s : ↥(V ⊓ contactAt x v 5040) => (s : PhysicalRow)) h
    exact he
  have hk := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hr := Submodule.finrank_le A.range
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  have hnull := LinearMap.finrank_range_add_finrank_ker (K := Geom)
    (V := ↥V) (V₂ := Fin 14201 → cappedRange b.box.b 5040) A
  unfold codimIn
  omega
end
end Low6969FatBank32000Seed
end
section
namespace Low6969FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2
open Low6969FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_2 (bank_bound plane_rank_le)
theorem contact_bound27 (x v : Geom) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hcap : ∀ F ∈ V, Caps27 (Bank.second).box F) :
    codimIn V (contactAt x v 5040) ≤ 14201 * 10902608280594 := by
  obtain ⟨p, hp⟩ := grade5040
  apply (codim_le_cappedRange27 .second x v V hcap).trans
  apply Nat.mul_le_mul_left
  apply (cappedRange_le_sum 6820 (fun q k => blockBound q (offset k) (p q k) 5040) ?_).trans hp
  intro q hq k hk
  exact (rank_originBlock_le_plane q k 5040).trans
    (plane_rank_le K1_13_4_2_2_1.proof (K1_13_4_2_2_2.proof 5040) (by omega) hk (p q k))
end
end Low6969FatBank32000Seed
end
section
namespace Low6969FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open Low6969FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3 (clearedTest clearedTest_apply)
open K1_13_4_2 (codim_inf_le codim_finset_inf_le codim_antitone dimension_of_debits)
def c2_27 : Prop :=
  ∀ (a : Shape) (α : Geom) (N D : (Polynomial Geom)), D ≠ 0 →
    N.natDegree ≤ 1 → D.natDegree ≤ 1 →
    let z₀ : GenericSeed := algebraMap (Polynomial Geom) GenericSeed N / algebraMap (Polynomial Geom) GenericSeed D
    ∃ p : ∀ q : Fin (a.b + 1), PhysicalRow →ₗ[Geom] (JetCoeff a q.val → (Polynomial Geom)),
      ∀ F : PhysicalRow, Caps27 a F →
        (∀ e ∈ (centered z₀ F).support, admissible a e) ∧
        ∀ (q : Fin (a.b + 1)) (c : JetCoeff a q.val),
          (p q F c).natDegree ≤ 14200 + (a.b - q.val) ∧
          algebraMap (Polynomial Geom) GenericSeed (p q F c) =
            (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q.val) *
              localCoeff a α q.val c (centered z₀ F)
end
end Low6969FatBank32000Seed
end
section
namespace Low6969FatBank32000Seed
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_2
open Low6969FatBank32000 (Caps27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open K1_13_4_2_3_2 (cleared cleared_apply clearedFactor support_bounds grade_sub centered_admissible map_cleared seedMap grade)
private theorem cleared_degree27 {a : Shape} {α : Geom} {N D : (Polynomial Geom)}
    (hN : N.natDegree ≤ 1) (hD : D.natDegree ≤ 1) {F : PhysicalRow} (hF : Caps27 a F)
    (q : Fin (a.b + 1)) (c : JetCoeff a q.val) :
    (cleared a α N D q F c).natDegree ≤ 14200 + (a.b - q.val) := by
  classical
  rw [cleared_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  split
  next he =>
    apply (Polynomial.natDegree_smul_le _ _).trans
    obtain ⟨hB, _, _, _⟩ := support_bounds hF.1 hm
    have hU : m none ≤ 14200 :=
      (MvPolynomial.le_degreeOf_of_mem_support none hm).trans hF.2
    have hq := grade_sub hB (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) he
    have hn : (N ^ (m (some 0) - k)).natDegree ≤ m (some 0) - k :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ hN)
    have hd : (D ^ (a.b - grade m)).natDegree ≤ a.b - grade m :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left _ hD)
    calc
      _ ≤ (m none + (m (some 0) - k)) + (a.b - grade m) := by
        unfold clearedFactor
        apply Polynomial.natDegree_mul_le.trans
        apply Nat.add_le_add _ hd
        apply Polynomial.natDegree_mul_le.trans
        apply Nat.add_le_add _ hn
        exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
      _ ≤ _ := by omega
  next => simp
theorem proof27 : c2_27 := by
  intro a α N D hD hNdeg hDdeg
  have hD' : seedMap D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2 hD
  refine ⟨cleared a α N D, fun F hF => ⟨centered_admissible _ hF.1, ?_⟩⟩
  intro q c
  exact ⟨cleared_degree27 hNdeg hDdeg hF q c, map_cleared hD' hF.1 q c⟩
end
end Low6969FatBank32000Seed
end
end Merged_R6960Low6969FatBank32000Seed
end Z6969Source2278
section Z6969Source2279
set_option autoImplicit true
set_option Elab.async false
section Merged_Low6969FatFactors
section Merged_R6960Low6969FatSlots
set_option Elab.async false
section
namespace Low6969FatSlots
noncomputable section
open K1 K1_13 K1_13_4
open K1_13_4_4 (capSpace mem_capSpace toGeneric_caps toGeneric_injective)
open Low6969Fat (Caps27 Source27)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 1024
open K1_13_4_4 (Exponent slotExponent sum_value_choices sum_index_choices sum_odds rank_le_coeffs sum_squares)
def topSlots (a : ℕ) : ℕ := 14201 * 5671 * (1151 - a)^2
def capSpace27 (a : Shape) : Submodule GenericX GenericRow :=
  capSpace a ⊓
  MvPolynomial.restrictWeightedDegree (Pi.single (none : SeedVar) 1) (Low6969Fat.seedCap a)
theorem mem_capSpace27 {a : Shape} {F : GenericRow} : F ∈ capSpace27 a ↔ Caps27 a F := by
  classical
  simp only [capSpace27, Submodule.mem_inf, mem_capSpace,
    MvPolynomial.mem_restrictWeightedDegree_iff_weightedTotalDegree_le,
    MvPolynomial.weightedTotalDegree_piSingle, Caps27, Low6969Fat.seedCap, seedDegree]
theorem seedDegree_toGeneric (F : PhysicalRow) : seedDegree (toGeneric F) = seedDegree F := by
  have hs : (toGeneric F).support = F.support :=
    MvPolynomial.support_map_of_injective F (IsFractionRing.injective (Polynomial Geom) GenericX)
  simp only [seedDegree, MvPolynomial.degreeOf_eq_sup, hs]
theorem toGeneric_caps27 {a : Shape} {F : PhysicalRow} (h : Caps27 a F) :
    Caps27 a (toGeneric F) :=
  ⟨toGeneric_caps h.1, by rw [seedDegree_toGeneric]; exact h.2⟩
def layerSpan {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (t : ℕ) : Submodule GenericX GenericRow :=
  Submodule.span GenericX {R | ∃ F, Source27 w P L secondBox t F ∧ toGeneric F = R}
theorem layerSpan_caps {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {t : ℕ} {F : GenericRow} (hF : F ∈ layerSpan w P L t) : Caps27 secondBox F := by
  apply mem_capSpace27.mp
  apply (Submodule.span_le.mpr ?_) hF
  rintro _ ⟨Q, hQ, rfl⟩
  exact mem_capSpace27.mpr (toGeneric_caps27 ⟨hQ.1.1, hQ.2⟩)
private def slotTuples (a : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Ico a 1151).biUnion (fun k =>
    (Finset.range (2301 - 2*k)).biUnion (fun j =>
      (Finset.range (6821 - k - j)).biUnion (fun i =>
        (Finset.range 14201).image (fun z => (k, j, i, z)))))
private theorem tuples_card (a : ℕ) : (slotTuples a).card ≤ topSlots a := by
  unfold slotTuples
  calc
    _ ≤ ∑ k ∈ Finset.Ico a 1151, ∑ j ∈ Finset.range (2301 - 2*k),
        ∑ _ ∈ Finset.range (6821 - k - j), 14201 := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      exact Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = topSlots a := by
      unfold topSlots
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      calc
        _ = ∑ k ∈ Finset.Ico a 1151, (14201 * 5671) * (2301 - 2*k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ 1150 := by have h := (Finset.mem_Ico.mp hk).2; omega
          rw [← Finset.sum_mul, sum_value_choices hk']
          ring
        _ = _ := by rw [← Finset.mul_sum, sum_index_choices]
private theorem exponent_mem {a : ℕ} {R : GenericRow} (hR : Caps27 secondBox R)
    {m : Exponent} (hm : m ∈ R.support) (ha : a ≤ m (some 2)) :
    m ∈ (slotTuples a).image slotExponent := by
  classical
  have ht := (MvPolynomial.le_weightedTotalDegree
    (fun i : SeedVar => i.elim 0 (fun _ => 1)) hm).trans hR.1.1
  have hj := (MvPolynomial.le_weightedTotalDegree
    (fun i : SeedVar => i.elim 0 Fin.val) hm).trans hR.1.2.1
  have hz := (MvPolynomial.le_degreeOf_of_mem_support (none : SeedVar) hm).trans hR.2
  have hk := (MvPolynomial.le_degreeOf_of_mem_support (some 2 : SeedVar) hm).trans hR.1.2.2.1
  have htotal : m (some 0) + m (some 1) + m (some 2) ≤ 6820 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_succ, secondBox, Nat.add_assoc] using ht
  have hindex : m (some 1) + 2 * m (some 2) ≤ 2300 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_succ, secondBox, Nat.mul_comm] using hj
  change m (some 2) ≤ 1150 at hk
  change m none ≤ 14200 at hz
  refine Finset.mem_image.mpr ⟨(m (some 2), m (some 1), m (some 0), m none), ?_, ?_⟩
  · simp only [slotTuples, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range,
      Finset.mem_image]
    exact ⟨m (some 2), ⟨ha, by omega⟩, m (some 1), by omega, m (some 0), by omega,
      m none, by omega, rfl⟩
  · ext i
    cases i with
    | none => simp [slotExponent]
    | some i => fin_cases i <;> simp [slotExponent]
theorem count_symbols (a r : ℕ) (e : Fin r → GenericRow) (he : LinearIndependent GenericX e)
    (h : ∀ R ∈ Submodule.span GenericX (Set.range e),
      Caps27 secondBox R ∧ (R ≠ 0 → a ≤ R.degreeOf (some 2))) :
    r ≤ topSlots a := by
  have hc := rank_le_coeffs ((slotTuples a).image slotExponent) e he (by
    intro R hR hn
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup R.support
      (MvPolynomial.support_nonempty.mpr hn) (fun u => u (some 2))
    have hdeg := (h R hR).2 hn
    rw [MvPolynomial.degreeOf_eq_sup, hmax] at hdeg
    exact ⟨m, exponent_mem (h R hR).1 hm hdeg, MvPolynomial.mem_support_iff.mp hm⟩)
  exact hc.trans (Finset.card_image_le.trans (tuples_card a))
theorem count_layer {Γ s} {w : I → K} {P : PoleData Γ s}
    {L : ResidueChart P} {a r t : ℕ}
    (hb : ∃ e : Fin r → GenericRow, LinearIndependent GenericX e ∧
      ∀ i, e i ∈ layerSpan w P L t)
    (hdeg : ∀ R ∈ layerSpan w P L t, R ≠ 0 → a ≤ R.degreeOf (some 2)) :
    r ≤ topSlots a := by
  obtain ⟨e, he, hs⟩ := hb
  have hspan : Submodule.span GenericX (Set.range e) ≤ layerSpan w P L t :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hs i)
  exact count_symbols a r e he (fun R hR => ⟨layerSpan_caps (hspan hR), hdeg R (hspan hR)⟩)
theorem slot_sum : (∑ k ∈ Finset.range 1150, topSlots (1 + k)) = 40880585476899025 := by
  have hs : (∑ k ∈ Finset.range 1150, topSlots (1 + k)) =
      (14201 * 5671) * ∑ k ∈ Finset.range 1150, (1150 - k)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hk : 1151 - (1 + k) = 1150 - k := by omega
    rw [topSlots, hk]
  rw [hs]
  have hsquare : (∑ k ∈ Finset.range 1150, (1150 - k)^2) = 507619775 := by
    have h := sum_squares 1150
    omega
  rw [hsquare] <;> decide
end
end Low6969FatSlots
end
end Merged_R6960Low6969FatSlots
section Merged_R6960Low6969FatFactors
set_option Elab.async false
section
namespace Low6969FatFactors
noncomputable section
open Polynomial K1 K1_13
open K1_13_4 (ResidueChart PhysicalRow GenericX GenericRow Source secondBox toGeneric)
open K1_13_4_4_1 (Exponent polePower weight)
open K1_13_4 (SeedVar seedDegree)
open scoped BigOperators
open K1_13_4_4_1 (bank mem_bank boundary below_boundary independent_generic)
open K1_13_4_4_1 (endpoint)
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def seedSpace : Submodule Geom PhysicalRow :=
  (MvPolynomial.restrictWeightedDegree (Pi.single (none : SeedVar) 1) 14200).restrictScalars Geom
theorem mem_seedSpace {F : PhysicalRow} : F ∈ seedSpace ↔ seedDegree F ≤ 14200 := by
  simp only [seedSpace, Submodule.restrictScalars_mem,
    MvPolynomial.mem_restrictWeightedDegree_iff_weightedTotalDegree_le,
    MvPolynomial.weightedTotalDegree_piSingle, seedDegree]
end
end Low6969FatFactors
end
section
namespace Low6969FatQuotient
noncomputable section
open K1 K1_13
open K1_13_4 hiding secondCut
open K1_13_4_4 (Exponent slotExponent rank_le_coeffs multiples mem_multiples weighted_pow)
open Low6969Fat (Caps27)
open Low6969FatSlots (layerSpan layerSpan_caps)
open MvPolynomial
open scoped BigOperators
@[irreducible] def tuples (b j k u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (1151-k)).biUnion (fun a =>
    (Finset.range (2301-j-2*a)).biUnion (fun q =>
      (Finset.range (6821-b-a-q)).biUnion (fun i =>
        (Finset.range (14201-u)).image (fun z => (a,q,i,z)))))
private theorem exponent_mem {b j k u : ℕ} {m : Exponent}
    (hB : b + (m (some 0) + m (some 1) + m (some 2)) ≤ 6820)
    (hJ : j + (m (some 1) + 2 * m (some 2)) ≤ 2300)
    (hT : k + m (some 2) ≤ 1150)
    (hU : u + m none ≤ 14200) :
    m ∈ (tuples b j k u).image slotExponent := by
  refine Finset.mem_image.mpr ⟨(m (some 2), m (some 1), m (some 0), m none), ?_, ?_⟩
  · simp only [tuples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨m (some 2), by omega, m (some 1), by omega, m (some 0), by omega, m none, by omega, rfl⟩
  · ext i
    cases i with
    | none => simp [slotExponent]
    | some i => fin_cases i <;> simp [slotExponent]
private theorem quotient_degree (v : SeedVar → ℕ) {D Q : GenericRow}
    (hD : D ≠ 0) (hQ : Q ≠ 0) (n : ℕ) :
    (D^n*Q).weightedTotalDegree v = n * D.weightedTotalDegree v + Q.weightedTotalDegree v := by
  rw [weightedTotalDegree_mul v _ _ (pow_ne_zero n hD) hQ, weighted_pow _ _ hD]
private theorem quotient_caps {D Q : GenericRow} (hD : D ≠ 0) (hQ : Q ≠ 0)
    {n : ℕ} (hc : Caps27 secondBox (D^n*Q)) :
    n * jetTotal D + jetTotal Q ≤ 6820 ∧
    n * jetIndex D + jetIndex Q ≤ 2300 ∧
    n * D.degreeOf (some 2) + Q.degreeOf (some 2) ≤ 1150 ∧
    n * seedDegree D + seedDegree Q ≤ 14200 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [secondBox, jetTotal, quotient_degree _ hD hQ] using hc.1.1
  · simpa only [secondBox, jetIndex, quotient_degree _ hD hQ] using hc.1.2.1
  · let v : SeedVar → ℕ := Pi.single (some 2) 1
    have eq := quotient_degree v hD hQ n
    simp only [v, weightedTotalDegree_piSingle] at eq
    rw [← eq]
    exact hc.1.2.2.1
  · let v : SeedVar → ℕ := Pi.single none 1
    have eq := quotient_degree v hD hQ n
    simp only [v, weightedTotalDegree_piSingle] at eq
    unfold seedDegree
    rw [← eq]
    exact hc.2
private theorem exponent_caps {Q : GenericRow} {m : Exponent} (hm : m ∈ Q.support) :
    m (some 0) + m (some 1) + m (some 2) ≤ jetTotal Q ∧
    m (some 1) + 2 * m (some 2) ≤ jetIndex Q ∧
    m (some 2) ≤ Q.degreeOf (some 2) ∧ m none ≤ seedDegree Q := by
  refine ⟨?_, ?_, le_degreeOf_of_mem_support _ hm, le_degreeOf_of_mem_support _ hm⟩
  · simpa [jetTotal, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_succ, Nat.add_assoc, Nat.nsmul_eq_mul, Nat.mul_one, Nat.mul_zero] using
        (le_weightedTotalDegree (fun i : SeedVar => i.elim (0 : ℕ) (fun _ => 1)) hm)
  · simpa [jetIndex, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_option,
      Fin.sum_univ_succ, Nat.nsmul_eq_mul, Nat.mul_comm] using
        (le_weightedTotalDegree (fun i : SeedVar => i.elim 0 Fin.val) hm)
private theorem independent_quotients {V : Submodule GenericX GenericRow} {r : ℕ}
    {f : GenericRow}
    (hb : ∃ u : Fin r → GenericRow, LinearIndependent GenericX u ∧ ∀ i, u i ∈ V)
    (hdvd : V ≤ multiples f) :
    ∃ q : Fin r → GenericRow, LinearIndependent GenericX q ∧
      ∀ Q ∈ Submodule.span GenericX (Set.range q), f * Q ∈ V := by
  obtain ⟨u, hu, hs⟩ := hb
  choose q hq using fun i => mem_multiples.mp (hdvd (hs i))
  let mul := LinearMap.mulLeft GenericX f
  have hmul : mul ∘ q = u := funext (fun i => (hq i).symm)
  have hspan : Submodule.span GenericX (Set.range q) ≤ V.comap mul := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f * q i ∈ V
    rw [← hq i]
    exact hs i
  exact ⟨q, LinearIndependent.of_comp mul (hmul.symm ▸ hu), fun _ hQ => hspan hQ⟩
@[irreducible] def axisBox : Finset (ℕ × ℕ × ℕ × ℕ) := tuples 0 0 0 0
private theorem coord_disjoint {α β : Type*} [DecidableEq β]
    {S : Finset α} {A : α → Finset β} (coord : β → α)
    (h : ∀ a ∈ S, ∀ b ∈ A a, coord b = a) :
    (↑S : Set α).PairwiseDisjoint A := by
  intro i hi j hj neq
  apply Finset.disjoint_left.mpr
  intro b bi bj
  exact neq ((h i hi b bi).symm.trans (h j hj b bj))
theorem sum_axisBox (F : (ℕ × ℕ × ℕ × ℕ) → ℕ) :
    ∑ x ∈ axisBox, F x =
      ∑ k ∈ Finset.range 1151, ∑ j ∈ Finset.range (2301-2*k),
        ∑ i ∈ Finset.range (6821-k-j), ∑ z ∈ Finset.range 14201, F (k,j,i,z) := by
  classical
  simp only [axisBox, tuples, Nat.sub_zero]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.sum_image (fun a _ b _ h => congrArg (fun x => x.2.2.2) h)
      · apply coord_disjoint (fun x => x.2.2.1)
        intro i _ x hx
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
        rfl
    · apply coord_disjoint (fun x => x.2.1)
      intro j _ x hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi
      rfl
  · apply coord_disjoint Prod.fst
    intro k _ x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi
    rfl
def axisWeight (v : SeedVar → ℕ) (x : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  Finsupp.weight v (slotExponent x)
def totalAxis : SeedVar → ℕ := fun i => i.elim 0 (fun _ => 1)
def indexAxis : SeedVar → ℕ := fun i => i.elim 0 Fin.val
def seedAxis : SeedVar → ℕ := Pi.single none 1
theorem total_axisWeight (x : ℕ × ℕ × ℕ × ℕ) :
    axisWeight totalAxis x = x.2.2.1 + x.2.1 + x.1 := by
  simp [axisWeight, totalAxis, slotExponent, Finsupp.weight_apply, Finsupp.sum_fintype,
    Fintype.sum_option, Fin.sum_univ_succ, Nat.add_assoc]
theorem index_axisWeight (x : ℕ × ℕ × ℕ × ℕ) :
    axisWeight indexAxis x = x.2.1 + 2 * x.1 := by
  simp [axisWeight, indexAxis, slotExponent, Finsupp.weight_apply, Finsupp.sum_fintype,
    Fintype.sum_option, Fin.sum_univ_succ, Nat.mul_comm]
theorem seed_axisWeight (x : ℕ × ℕ × ℕ × ℕ) :
    axisWeight seedAxis x = x.2.2.2 := by
  simp [axisWeight, seedAxis, slotExponent, Finsupp.weight_apply, Finsupp.sum_fintype,
    Fintype.sum_option]
private theorem axisBox_mem {m : Exponent}
    (hB : m (some 0) + m (some 1) + m (some 2) ≤ 6820)
    (hJ : m (some 1) + 2 * m (some 2) ≤ 2300)
    (hT : m (some 2) ≤ 1150) (hU : m none ≤ 14200) :
    m ∈ axisBox.image slotExponent := by
  unfold axisBox
  exact exponent_mem (b := 0) (j := 0) (k := 0) (u := 0) (m := m)
    (by simpa only [Nat.zero_add] using hB) (by simpa only [Nat.zero_add] using hJ)
    (by simpa only [Nat.zero_add] using hT) (by simpa only [Nat.zero_add] using hU)
/-
A simultaneous quotient count. Shifting the jet-index coordinate by a and
removing d total positions preserves a rectangular seed interval of length
14201-u. The identity for the remaining jet slots uses the fact d ≤ 4520.
The top-derivative specialization is adapted from Mahmoud514, PR 812.
-/
open K1_13_4_4 (sum_value_choices sum_index_choices)
def jointSlots (a d u : ℕ) := (14201-u) * (5671 - d) * (1151-a)^2
private def jointTuples (a d u : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Ico a 1151).biUnion (fun k =>
    (Finset.range (2301 - 2*k)).biUnion (fun j =>
      (Finset.range (6821 - k - j - d)).biUnion (fun i =>
        (Finset.range (14201-u)).image (fun z => (k, j, i, z)))))
private theorem slice_card {k d : ℕ} (hk : k ≤ 1150) (hd : d ≤ 4520) :
    (∑ j ∈ Finset.range (2301 - 2*k), (6821 - k - j - d)) =
      (2301 - 2*k) * (5671 - d) := by
  apply Nat.add_right_cancel (m := (2301 - 2*k) * d)
  rw [← Nat.mul_add, Nat.sub_add_cancel (show d ≤ 5671 by omega), ← sum_value_choices hk]
  conv_lhs =>
    rhs
    rw [← Finset.card_range (2301 - 2*k), ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => by
    have := Finset.mem_range.mp hj
    omega
private theorem joint_card (a d u : ℕ) (hd : d ≤ 4520) :
    (jointTuples a d u).card ≤ jointSlots a d u := by
  unfold jointTuples
  calc
    _ ≤ ∑ k ∈ Finset.Ico a 1151, ∑ j ∈ Finset.range (2301 - 2*k),
        ∑ _ ∈ Finset.range (6821 - k - j - d), (14201-u) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      exact Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = jointSlots a d u := by
      unfold jointSlots
      simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
      calc
        _ = ∑ k ∈ Finset.Ico a 1151, ((14201-u) * (5671-d)) * (2301 - 2*k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ 1150 := by have h := (Finset.mem_Ico.mp hk).2; omega
          rw [← Finset.sum_mul, slice_card hk' hd]
          ring
        _ = _ := by rw [← Finset.mul_sum, sum_index_choices]

theorem joint_rank {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {t r n a d u : ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hb : ∃ v : Fin r → GenericRow, LinearIndependent GenericX v ∧
      ∀ i, v i ∈ layerSpan w P L t)
    (hdvd : layerSpan w P L t ≤ multiples (D ^ n))
    (hB : a + d ≤ n * jetTotal D) (hJ : 2*a ≤ n * jetIndex D)
    (hS : u ≤ n*seedDegree D) (hd : d ≤ 4520) :
    r ≤ jointSlots a d u := by
  classical
  obtain ⟨q, hli, hmap⟩ := independent_quotients hb hdvd
  let pack (x : ℕ × ℕ × ℕ × ℕ) := slotExponent (x.1 - a, x.2)
  refine (rank_le_coeffs ((jointTuples a d u).image pack) q hli ?_).trans
    (Finset.card_image_le.trans (joint_card a d u hd))
  intro Q hQ hn
  obtain ⟨m, hm⟩ := support_nonempty.mpr hn
  have ⟨Qb, Qj, Qk, Qu⟩ := quotient_caps hD hn (layerSpan_caps (hmap Q hQ))
  have ⟨mb, mj, mk, mu⟩ := exponent_caps hm
  refine ⟨m,Finset.mem_image.mpr ⟨(m (some 2)+a,m (some 1),m (some 0),m none),?_,?_⟩,
    mem_support_iff.mp hm⟩
  · simp only [jointTuples, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range,
      Finset.mem_image]
    exact ⟨m (some 2)+a, ⟨by omega, by omega⟩, m (some 1), by omega,
      m (some 0), by omega, m none, by omega, rfl⟩
  · simp only [pack, Nat.add_sub_cancel]
    ext i
    cases i with
    | none => simp [slotExponent]
    | some i => fin_cases i <;> simp [slotExponent]

theorem top_axes {D : GenericRow} (hD : D ≠ 0) (ht : 0 < D.degreeOf (some 2)) :
    1 ≤ jetTotal D ∧ 2 ≤ jetIndex D := by
  have aux : ∃ m ∈ D.support, D.degreeOf (some 2) = m (some 2) := by
    obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup D.support
      (MvPolynomial.support_nonempty.mpr hD) (fun u => u (some 2))
    exact ⟨m,hm,by rw [MvPolynomial.degreeOf_eq_sup,he]⟩
  obtain ⟨z,hz,ze⟩ := aux
  obtain ⟨zb,zj,_,_⟩ := exponent_caps hz
  omega

theorem axis_rank {Γ s} {w : I → K} {P : PoleData Γ s} {L : ResidueChart P}
    {t r n : ℕ} {D : GenericRow} (hD : D ≠ 0)
    (hb : ∃ u : Fin r → GenericRow, LinearIndependent GenericX u ∧
      ∀ i, u i ∈ layerSpan w P L t)
    (hdvd : layerSpan w P L t ≤ multiples (D ^ n))
    (v : SeedVar → ℕ) (V : ℕ)
    (fit : ∀ R : GenericRow, Caps27 secondBox R → R.weightedTotalDegree v ≤ V) :
    r ≤ (axisBox.filter (fun x => n * D.weightedTotalDegree v + axisWeight v x ≤ V)).card := by
  classical
  obtain ⟨q, hli, hmap⟩ := independent_quotients hb hdvd
  let good := axisBox.filter (fun x => n * D.weightedTotalDegree v + axisWeight v x ≤ V)
  apply (rank_le_coeffs (good.image slotExponent) q hli ?_).trans Finset.card_image_le
  intro Q hQ hn
  obtain ⟨m, hm⟩ := support_nonempty.mpr hn
  have hcap := layerSpan_caps (hmap Q hQ)
  have ⟨Qb, Qj, Qk, Qu⟩ := quotient_caps hD hn hcap
  have ⟨mb, mj, mk, mu⟩ := exponent_caps hm
  have hbase : m ∈ axisBox.image slotExponent :=
    axisBox_mem (m := m)
      (mb.trans ((Nat.le_add_left _ _).trans Qb))
      (mj.trans ((Nat.le_add_left _ _).trans Qj))
      (mk.trans ((Nat.le_add_left _ _).trans Qk))
      (mu.trans ((Nat.le_add_left _ _).trans Qu))
  have hweight := fit _ hcap
  rw [quotient_degree v hD hn n] at hweight
  have hmq := le_weightedTotalDegree v hm
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hbase
  have hgood : x ∈ good :=
    Finset.mem_filter.mpr ⟨hx, (Nat.add_le_add_left hmq _).trans hweight⟩
  have inImage : slotExponent x ∈ good.image slotExponent :=
    Finset.mem_image_of_mem slotExponent hgood
  exact ⟨slotExponent x, inImage, mem_support_iff.mp hm⟩
end
end Low6969FatQuotient
end
section
namespace Low6969FatFactors
noncomputable section
open K1 K1_13
open K1_13_4 hiding secondCut mixedWeight CommonPair
open K1_13_4_4 (FactorsFor factorProduct)
open Low6969Fat (CommonPair Caps27)
open scoped Polynomial BigOperators
open K1_13_4_4 (pureEval pureEval_section pure_degree_le caps_of_dvd)
private theorem seed_of_dvd {F Q : GenericRow} {cap : ℕ} (hF : F ≠ 0) (hs : seedDegree F ≤ cap)
    (hQ : Q ∣ F) : seedDegree Q ≤ cap := by
  simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using
    (MvPolynomial.weightedTotalDegree_le_of_dvd (Pi.single (none : SeedVar) 1) hQ hF).trans
      (by simpa only [seedDegree, MvPolynomial.weightedTotalDegree_piSingle] using hs)
theorem factor_pair27 (allow:ℕ)
    (F G : GenericRow) (hF : F ≠ 0) (hG : G ≠ 0)
    (hFCap : Caps27 firstBox F) (hGCap : Caps27 secondBox G)
    (hfixed : ∀ A, FactorsFor false A → (∀ f ∈ A, f ∣ F ∧ f ∣ G) →
      jetTotal (factorProduct A) ≤ 60 ∧ jetIndex (factorProduct A) ≤ 17)
    (hmoving : ∀ A, FactorsFor true A → (∀ f ∈ A, f ∣ F ∧ f ∣ G) →
      jetTotal (factorProduct A) ≤ 8 ∧ jetIndex (factorProduct A) ≤ 2 ∧
      seedDegree (factorProduct A) ≤ 45 ∧
      jetTotal (factorProduct A) * seedDegree (factorProduct A) ≤ 136 ∧
      (2 * jetIndex (factorProduct A) + 1) * seedDegree (factorProduct A) ≤ 87 ∧
      ((∀ f ∈ A, f.degreeOf (some 2) = 0) ∨
        (0 < allow ∧ jetTotal (factorProduct A) ≤ 3 ∧ seedDegree (factorProduct A) ≤ Low6969Fat.topSeed allow ∧ (jetTotal (factorProduct A) * seedDegree (factorProduct A) ≤ Low6969Fat.topPay allow ∨ (allow=2 ∧ jetTotal (factorProduct A)=2 ∧ seedDegree (factorProduct A)=5))))) :
    Nonempty (CommonPair F G allow) := by
  classical
  let _ : StrongNormalizationMonoid GenericRow :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : GCDMonoid GenericRow := UniqueFactorizationMonoid.toGCDMonoid GenericRow
  let g := gcd F G
  have hg : g ≠ 0 := gcd_ne_zero_of_left hF
  let N := UniqueFactorizationMonoid.normalizedFactors g
  let A := N.toFinset
  let pureFactors := A.filter (fun f => jetTotal f = 0)
  let jetFactors := A.filter (fun f => ¬ jetTotal f = 0)
  let fixed := jetFactors.filter (fun f => seedDegree f = 0)
  let moving := jetFactors.filter (fun f => ¬ seedDegree f = 0)
  let powCount : GenericRow → ℕ := N.count
  let pure : (Polynomial GenericX) := ∏ f ∈ pureFactors, (pureEval f) ^ powCount f
  have hpure : pureSeed pure = ∏ f ∈ pureFactors, f ^ powCount f := by
    let φ : (Polynomial GenericX) →+* GenericRow :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X none)
    change φ (∏ f ∈ pureFactors, (pureEval f) ^ powCount f) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun f hf => ?_
    rw [map_pow]
    exact congrArg (fun R => R ^ powCount f)
      (pureEval_section (Finset.mem_filter.mp hf).2)
  let D := pureSeed pure * (∏ f ∈ fixed, f ^ powCount f) * (∏ f ∈ moving, f ^ powCount f)
  have hD : Associated D g := by
    suffices D = N.prod by
      rw [this]
      exact UniqueFactorizationMonoid.prod_normalizedFactors hg
    change pureSeed pure * (∏ f ∈ fixed, f ^ powCount f) *
      (∏ f ∈ moving, f ^ powCount f) = _
    rw [hpure, mul_assoc]
    unfold fixed moving
    rw [Finset.prod_filter_mul_prod_filter_not]
    unfold pureFactors jetFactors
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Finset.prod_multiset_count N).symm
  have hDne : D ≠ 0 := ne_zero_of_dvd_ne_zero hg hD.dvd
  have hDF : D ∣ F := hD.dvd.trans (gcd_dvd_left F G)
  have hDG : D ∣ G := hD.dvd.trans (gcd_dvd_right F G)
  obtain ⟨F', hF'⟩ := hDF
  obtain ⟨G', hG'⟩ := hDG
  have hl : F' ≠ 0 := right_ne_zero_of_mul (hF' ▸ hF)
  have hr : G' ≠ 0 := right_ne_zero_of_mul (hG' ▸ hG)
  have hrel : IsRelPrime F' G' := by
    intro d hdF hdG
    have hdF' : D * d ∣ F := hF' ▸ mul_dvd_mul_left D hdF
    have hdG' : D * d ∣ G := hG' ▸ mul_dvd_mul_left D hdG
    have hd := (dvd_gcd hdF' hdG').trans hD.symm.dvd
    apply isUnit_of_dvd_one
    exact (mul_dvd_mul_iff_left hDne).mp (by simpa only [mul_one] using hd)
  have hcommon (f : GenericRow) (hf : f ∈ A) : f ∣ F ∧ f ∣ G := by
    have hfg : f ∣ g := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
      (Multiset.mem_toFinset.mp hf)
    exact ⟨hfg.trans (gcd_dvd_left F G), hfg.trans (gcd_dvd_right F G)⟩
  have hmake (b : Bool) (B : Finset GenericRow) (hBA : B ⊆ A)
      (hj : ∀ f ∈ B, 0 < jetTotal f)
      (hs : ∀ f ∈ B, if b then 0 < seedDegree f else seedDegree f = 0) :
      FactorsFor b B := by
    refine ⟨?_, ?_, hj, hs⟩
    · intro f hf q hq hne hassoc
      exact hne (UniqueFactorizationMonoid.mem_normalizedFactors_eq_of_associated
        (Multiset.mem_toFinset.mp (hBA hf)) (Multiset.mem_toFinset.mp (hBA hq)) hassoc)
    · intro f hf
      exact UniqueFactorizationMonoid.irreducible_of_normalized_factor _
        (Multiset.mem_toFinset.mp (hBA hf))
  have hfixedA : fixed ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hmovingA : moving ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hfix := hmake false fixed hfixedA
    (fun _ hf => Nat.pos_of_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2)
    (fun _ hf => (Finset.mem_filter.mp hf).2)
  have hmov := hmake true moving hmovingA
    (fun _ hf => Nat.pos_of_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2)
    (fun _ hf => Nat.pos_of_ne_zero (Finset.mem_filter.mp hf).2)
  obtain ⟨hft, hfi⟩ := hfixed fixed hfix (fun f hf => hcommon f (hfixedA hf))
  obtain ⟨hmt, hmi, hms, hmp, hmq, hlow⟩ := hmoving moving hmov (fun f hf => hcommon f (hmovingA hf))
  have hpureF : pureSeed pure ∣ F :=
    (show pureSeed pure ∣ D by
      exact ⟨_, mul_assoc _ _ _⟩).trans ⟨F', hF'⟩
  have hpure_ne : pure ≠ 0 := by
    intro hz
    apply hDne
    simp [D, hz, pureSeed]
  refine ⟨{
    fixed := fixed
    moving := moving
    pure := pure
    exponent := powCount
    left := F'
    right := G'
    pure_ne := hpure_ne
    pure_degree := (pure_degree_le hF hpureF).trans (hFCap.2.trans (by decide))
    fixed_kind := fun f hf => ⟨hfix.irreducible f hf, hfix.jets f hf, hfix.seed f hf⟩
    moving_kind := fun f hf => ⟨hmov.irreducible f hf, hmov.jets f hf, hmov.seed f hf⟩
    moving_cases := hlow
    fixed_total := hft
    fixed_index := hfi
    moving_total := hmt
    moving_index := hmi
    moving_seed := hms
    moving_total_seed := hmp
    moving_index_seed := hmq
    left_eq := hF'
    right_eq := hG'
    left_ne := hl
    right_ne := hr
    proper := hrel
    left_caps := ⟨caps_of_dvd hF hFCap.1 ⟨D, hF'.trans (mul_comm _ _)⟩, seed_of_dvd hF hFCap.2 ⟨D, hF'.trans (mul_comm _ _)⟩⟩
    right_caps := ⟨caps_of_dvd hG hGCap.1 ⟨D, hG'.trans (mul_comm _ _)⟩, seed_of_dvd hG hGCap.2 ⟨D, hG'.trans (mul_comm _ _)⟩⟩
  }⟩
end
end Low6969FatFactors
end
end Merged_R6960Low6969FatFactors
end Merged_Low6969FatFactors
end Z6969Source2279
section Z6969Source2281
set_option autoImplicit true
set_option Elab.async false
section Merged_R6960Low6969FatEliminate
set_option Elab.async false
section
namespace Low6969Fat
noncomputable section
open K1_13 Polynomial
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open scoped BigOperators
set_option maxRecDepth 4000
def seedResultant27 (F G : GenericRow) : Lower :=
  Polynomial.resultant (asSeedPoly F) (asSeedPoly G) 10300 14200
theorem mixedOrder_pad {F : GenericRow} {z : GenericX} {y : Fin 3 → GenericX}
    {d : ℕ} (a : (Polynomial Geom)) (h : MixedOrder F z y d) :
    MixedOrder (pad F a) z y d := by
  classical
  intro m hm
  rw [pad, map_mul] at hm
  obtain ⟨u, hu, v, _, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  exact (h u hu).trans (by rw [mixedWeight_add]; exact Nat.le_add_right _ _)
end
end Low6969Fat
end
end Merged_R6960Low6969FatEliminate
section Merged_Low6969FatPadding
set_option Elab.async false
section
namespace Low6969Fat
noncomputable section
open K1_13 K1_13_4 Polynomial
open scoped Polynomial BigOperators Pointwise
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
open K1_13_4_6 (Fiber toFiber embedConstant toFiber_injective coprime_in_fiber exists_constant_nonroot coprime_linear asSeedPoly_ne_zero deg deg_pad_coeff deg_resultant)
structure PaddedPair27 (F G : GenericRow) where
  a : (Polynomial Geom)
  b : (Polynomial Geom)
  degree_left : (asSeedPoly (pad F a)).natDegree = 10300
  degree_right : (asSeedPoly (pad G b)).natDegree = 14200
  nonzero : seedResultant27 (pad F a) (pad G b) ≠ 0
  total : (seedResultant27 (pad F a) (pad G b)).totalDegree ≤ 166649800
  index : lowerIndex (seedResultant27 (pad F a) (pad G b)) ≤ 56350000
  keeps_order : ∀ z y, PairOrders F G z y → PairOrders (pad F a) (pad G b) z y
private theorem pad_degree27 {cap : ℕ} (F : GenericRow) (hF : F ≠ 0)
    (hcap : seedDegree F ≤ cap) (a : Geom) :
    (asSeedPoly (pad F (((Polynomial.X : (Polynomial Geom)) - C a) ^
      (cap - (asSeedPoly F).natDegree)))).natDegree = cap := by
  have hcap' : (asSeedPoly F).natDegree ≤ cap := by
    simpa only [asSeedPoly, MvPolynomial.natDegree_optionEquivLeft, seedDegree] using hcap
  rw [K1_13_4_6.asSeedPoly_pad, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    natDegree_mul (asSeedPoly_ne_zero hF) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow, natDegree_X_sub_C, mul_one, Nat.add_sub_of_le hcap']
theorem padding_exists27 {F G : GenericRow} (hF : F ≠ 0) (hG : G ≠ 0)
    (hfg : IsRelPrime F G) (hf : seedDegree F ≤ 10300) (hg : seedDegree G ≤ 14200) :
    ∃ a b : (Polynomial Geom), (asSeedPoly (pad F a)).natDegree = 10300 ∧
      (asSeedPoly (pad G b)).natDegree = 14200 ∧ seedResultant27 (pad F a) (pad G b) ≠ 0 := by
  classical
  let f := (asSeedPoly F).map toFiber
  let g := (asSeedPoly G).map toFiber
  have hf0 : f ≠ 0 := (Polynomial.map_ne_zero_iff toFiber_injective).mpr (asSeedPoly_ne_zero hF)
  have hg0 : g ≠ 0 := (Polynomial.map_ne_zero_iff toFiber_injective).mpr (asSeedPoly_ne_zero hG)
  have hcop : IsCoprime f g := by
    apply coprime_in_fiber (asSeedPoly_ne_zero hF)
    intro d hdf hdg
    let e := MvPolynomial.optionEquivLeft GenericX (Fin 3)
    have hu : IsUnit (e.symm d) :=
      hfg (by simpa [e, asSeedPoly] using map_dvd e.symm.toRingHom hdf)
        (by simpa [e, asSeedPoly] using map_dvd e.symm.toRingHom hdg)
    have he := hu.map e.toRingHom
    change IsUnit (e (e.symm d)) at he
    rwa [e.apply_symm_apply] at he
  obtain ⟨a, ha, _⟩ := exists_constant_nonroot g hg0 ∅
  obtain ⟨b, hb, hba⟩ := exists_constant_nonroot f hf0 {toFiber (embedConstant a)}
  let p := ((Polynomial.X : (Polynomial Geom)) - C a) ^ (10300 - (asSeedPoly F).natDegree)
  let q := ((Polynomial.X : (Polynomial Geom)) - C b) ^ (14200 - (asSeedPoly G).natDegree)
  have hp : (asSeedPoly (pad F p)).natDegree = 10300 := pad_degree27 F hF hf a
  have hq : (asSeedPoly (pad G q)).natDegree = 14200 := pad_degree27 G hG hg b
  refine ⟨p, q, hp, hq, ?_⟩
  have hab : toFiber (embedConstant a) ≠ toFiber (embedConstant b) := by
    simpa using (Finset.notMem_singleton.mp hba).symm
  have hpad : IsCoprime ((asSeedPoly (pad F p)).map toFiber)
      ((asSeedPoly (pad G q)).map toFiber) := by
    simp only [K1_13_4_6.asSeedPoly_pad, Polynomial.map_mul, p, q, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    exact (hcop.mul_right (coprime_linear f hb).symm.pow_right).mul_left
      ((coprime_linear g ha).pow_left.mul_right
        (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow)
  have hn := resultant_ne_zero _ _ hpad
  rw [natDegree_map_eq_of_injective toFiber_injective,
    natDegree_map_eq_of_injective toFiber_injective, hp, hq, resultant_map_map] at hn
  intro hz
  exact hn ((congrArg toFiber hz).trans (map_zero _))
theorem padded27 {F G : GenericRow} (hF : F ≠ 0) (hG : G ≠ 0) (hp : IsRelPrime F G)
    (hf : Low6969Fat.Caps27 firstBox F) (hg : Low6969Fat.Caps27 secondBox G) :
    Nonempty (PaddedPair27 F G) := by
  obtain ⟨a, b, ha, hb, hn⟩ := padding_exists27 hF hG hp (hf.2.trans (by decide)) (hg.2.trans (by decide))
  refine ⟨⟨a, b, ha, hb, hn, ?_, ?_, ?_⟩⟩
  · have h := deg_resultant (1 : Fin 3 → ℕ) (asSeedPoly (pad F a)) (asSeedPoly (pad G b))
      10300 14200 6789 6820 (fun i => (deg_pad_coeff _ F a i).trans hf.1.1)
      (fun i => (deg_pad_coeff _ G b i).trans hg.1.1)
    simpa only [MvPolynomial.weightedTotalDegree_one, seedResultant27,
      ← Nat.mul_add, Nat.add_comm 6820 6789] using h.trans_eq (by norm_num)
  · have h := deg_resultant Fin.val (asSeedPoly (pad F a)) (asSeedPoly (pad G b))
      10300 14200 2300 2300 (fun i => (deg_pad_coeff _ F a i).trans hf.1.2.1)
      (fun i => (deg_pad_coeff _ G b i).trans hg.1.2.1)
    simpa only [MvPolynomial.weightedTotalDegree, Finsupp.weight_apply, Nat.nsmul_eq_mul,
      Nat.mul_comm, lowerIndex, seedResultant27, ← Nat.mul_add] using h.trans_eq (by norm_num)
  · intro z y h
    exact ⟨mixedOrder_pad a h.1, mixedOrder_pad b h.2⟩
end
end Low6969Fat
end
end Merged_Low6969FatPadding
end Z6969Source2281
section Z6969Source2284
set_option autoImplicit true
set_option Elab.async false
namespace Low6969Prices
open K1_13 (Shape chart liftedChart mixed32 ceilDiv OnFactor shape extend)
def primaryBox : Shape := ⟨4024, 1679, 500⟩
set_option autoImplicit true
abbrev BentCap := Shape × ℕ
def bentLift (k : ℕ) (p : Shape) : BentCap :=
  let top := 2 + k * p.t
  (⟨1 + k * (p.b - 1), 4 + k * (p.j - 2), top⟩, min (1 + k) (top / 2))
def evenClip (p : Shape) (h amount : ℕ) : ℕ :=
  let c := min (min amount (p.b - p.j)) (min (p.j / 2) (2 * (p.t - h)))
  c - c % 2
def activeClips (p : Shape) (K : ℕ) : List (ℕ × ℕ) :=
  let c := evenClip p 0 (p.b + p.j - K)
  let g : Shape := ⟨p.b, p.j + 1, p.t + 1⟩
  let lift (k : ℕ) :=
    (k + 1, evenClip (bentLift k p).1 (k + 1) (2 + k * (c - 2)))
  [(0, c), (0, 498), (1, evenClip g 1 c), lift (taylorLength - 4), lift (taylorLength - 3)]
def tiltedFits (x : Shape) : Prop := 3*x.t + 3 ≤ x.j ∧ x.j + 1 ≤ x.b
instance (x : Shape) : Decidable (tiltedFits x) := inferInstanceAs (Decidable (_ ∧ _))
def activeFitsPrice (x : Shape) (K : ℕ) : Prop :=
  3 ≤ x.t ∧ 4 ≤ evenClip x.chamber 0 (x.chamber.b + x.chamber.j - K) ∧
    (activeClips x.chamber K).all (fun c => decide (2*c.1 ≤ c.2)) = true
instance (x : Shape) (K : ℕ) : Decidable (activeFitsPrice x K) :=
  inferInstanceAs (Decidable (_ ∧ _))
end Low6969Prices
end Z6969Source2284
end ZMerged_Z6969Pack0836
end
