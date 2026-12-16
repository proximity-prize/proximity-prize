import ProximityPrize.SubmissionLower.Jet88Chain
import ArkLib.Data.MvPolynomial.WeightedDegree

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

open Research6966
open scoped Differential
attribute [local instance] GenericPhysicalCentre.seeds
variable {F : Type*} [Field F] [Differential F]

abbrev Bag (F : Type*) [Field F] (w : Coord → ℕ) (n : ℕ) : Submodule F (Word F) :=
  restrictWeightAtMost w n

variable {w : Coord → ℕ} {a b d n : ℕ} {P Q A B : Word F}

theorem mem_bag : P ∈ Bag F w a ↔ P.weightedTotalDegree w ≤ a := by
  simp only [Bag,mem_restrictWeightAtMost,weightedTotalDegree,Finset.sup_le_iff]

theorem grow (h : P ∈ Bag F w a) (ab : a ≤ b) : P ∈ Bag F w b :=
  mem_bag.mpr ((mem_bag.mp h).trans ab)

theorem product (h : P ∈ Bag F w a) (g : Q ∈ Bag F w b) (ab : a+b ≤ d) :
    P*Q ∈ Bag F w d := grow (mul_mem_restrictWeightAtMost h g) ab

theorem scalar (c : F) (h : P ∈ Bag F w a) : MvPolynomial.C c * P ∈ Bag F w a :=
  product (C_mem_restrictWeightAtMost _ (le_refl 0) _) h (by omega)

theorem dp_bound (h : P ∈ Bag F w a) : Differential.deriv P ∈ Bag F w a := by
  apply mem_restrictWeightAtMost.mpr
  intro i hi
  apply mem_restrictWeightAtMost.mp h
  apply MvPolynomial.mem_support_iff.mpr
  intro z
  exact MvPolynomial.mem_support_iff.mp hi (by rw [GenericPhysicalCentre.deriv_coeff, z,map_zero])

theorem pp_bound (i : Coord) (h : P ∈ Bag F w a) : pderiv i P ∈ Bag F w (a-w i) :=
  mem_bag.mpr ((weightedTotalDegree_pderiv_le_sub _ _ _).trans
    (Nat.sub_le_sub_right (mem_bag.mp h) _))

theorem tick_bound (h : P ∈ Bag F w a) (lo : w dy ≤ a)
    (step : w dz ≤ w dy + d) : tick P ∈ Bag F w (a+d) := by
  apply Submodule.add_mem
  · exact grow (dp_bound h) (by omega)
  · exact product (X_mem_restrictWeightAtMost _ _ (le_refl _)) (pp_bound dy h) (by omega)

theorem turn_bound (ha : A ∈ Bag F w a) (hb : B ∈ Bag F w (a+w dy))
    (lo : w dy ≤ a) (step : w dz = w dy + d) : turn A B ∈ Bag F w (a+d+w dz) := by
  apply Submodule.sub_mem
  · exact grow (tick_bound hb (by omega) step.le) (by omega)
  · exact product (X_mem_restrictWeightAtMost _ _ (le_refl _))
      (tick_bound ha lo step.le) (by omega)

theorem numer_bound (ha : A ∈ Bag F w a) (hb : B ∈ Bag F w (a+w dy))
    (lo : w dy ≤ a) (step : w dz = w dy + d) (n : ℕ) :
    numer A B n ∈ Bag F w (w dz+n*(a+d)) := by
  induction n with
  | zero =>
    rw [numer]
    exact X_mem_restrictWeightAtMost _ _ (by simp)
  | succ n ih =>
    rw [numer,stepper,Nat.succ_mul]
    apply Submodule.sub_mem
    · apply Submodule.add_mem
      · exact product ha (tick_bound ih (by omega) step.le) (by omega)
      · exact product (turn_bound ha hb lo step) (pp_bound dz ih) (by omega)
    · exact product (scalar (n:F) (tick_bound ha lo step.le)) ih (by omega)

def term (A B : Word F) (t : ℕ) : ℕ → Word F
  | 0 => A^t * yy F
  | i+1 => A^(t-i) * numer A B i

def test (A B : Word F) (t : ℕ) (c : F) (f : Fin (t+1) → F) : Word F :=
  MvPolynomial.C c * A^t +
    ∑ i : Fin (t+1), MvPolynomial.C (f i) * term A B t i

theorem test_bound (ha : A ∈ Bag F w a) (hb : B ∈ Bag F w (a+w dy))
    (lo : w dy ≤ a) (step : w dz = w dy + d) (t : ℕ) (c : F) (f : Fin (t+1) → F) :
    test A B t c f ∈ Bag F w (w dz+t*(a+d)) := by
  have hp (k:ℕ) : A^k ∈ Bag F w (k*a) :=
    mem_bag.mpr ((weightedTotalDegree_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (mem_bag.mp ha)))
  apply Submodule.add_mem
  · apply scalar
    rw [Nat.mul_add]
    exact grow (hp t) (by omega)
  · apply Submodule.sum_mem
    intro i _
    apply scalar
    obtain ⟨i,hi⟩ := i
    change term A B t i ∈ _
    cases i with
    | zero =>
      rw [term,Nat.mul_add]
      exact product (hp _) (X_mem_restrictWeightAtMost _ _ (le_refl _)) (by omega)
    | succ i =>
      rw [term]
      apply product (hp _) (numer_bound ha hb lo step i)
      have e : (t-i)*a + i*a = t*a := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
      have de : i*d ≤ t*d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.mul_add i,Nat.mul_add t]
      omega

theorem test_box {r s : ℕ} (hr : 1 ≤ r)
    (ha : A ∈ box F 0 r s) (hb : B ∈ box F 0 (r+1) s)
    (t : ℕ) (c : F) (f : Fin (t+1) → F) :
    test A B t c f ∈ box F (t+1) (r*(t+1)) (s*(t+1)) := by
  have ja {P:Word F} {a:ℕ} (h : P ∈ box F 0 a s) : P ∈ Bag F joint a := by
    apply mem_restrictWeightAtMost.mpr
    intro m hm
    have e : m none ≤ 0 ∧ m none + m.some none ≤ a ∧ m.some.some.degree ≤ s := h hm
    rw [ejoin]; omega
  have ga := mem_box.mp ha
  have gb := mem_box.mp hb
  apply mem_box.mpr
  refine ⟨?_,?_,?_⟩
  · have v := test_bound (mem_bag.mpr ga.1) (mem_bag.mpr gb.1) (le_refl 0)
      (d:=1) rfl t c f
    exact (mem_bag.mp v).trans (by change 1 + t*(0+1) ≤ _;omega)
  · have v := test_bound (ja ha) (ja hb) hr (d:=0) rfl t c f
    apply (mem_bag.mp v).trans
    change 1+t*(r+0) ≤ _
    rw [Nat.add_zero,Nat.mul_succ,Nat.mul_comm t r];omega
  · have v := test_bound (mem_bag.mpr ga.2.2) (mem_bag.mpr gb.2.2) (Nat.zero_le _)
      (d:=0) rfl t c f
    apply (mem_bag.mp v).trans
    change 0+t*(s+0) ≤ _
    rw [Nat.add_zero,Nat.mul_succ,Nat.mul_comm t s];omega
end Research6969.Jet88

