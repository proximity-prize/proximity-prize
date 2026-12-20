import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Seed

open Polynomial Finset
noncomputable section


variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ] (w : Valuation E Γ)

/-- Smallest exponent with a coefficient of maximal valuation. -/
def Peak (f : E[X]) (i : ℕ) : Prop :=
  f.coeff i ≠ 0 ∧ (∀ n, w (f.coeff n) ≤ w (f.coeff i)) ∧
    ∀ n < i, w (f.coeff n) < w (f.coeff i)

lemma has_peak {f : E[X]} (hf : f ≠ 0) : ∃ i, Peak w f i := by
  classical
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image f.support (fun i => w (f.coeff i))
    (Polynomial.support_nonempty.mpr hf)
  let T := f.support.filter fun i => w (f.coeff i) = w (f.coeff a)
  have hn : T.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  let b := T.min' hn
  have hb : b ∈ T := Finset.min'_mem _ hn
  obtain ⟨hfb,he⟩ := Finset.mem_filter.mp hb
  have hb0 := Polynomial.mem_support_iff.mp hfb
  have hle : ∀ n, w (f.coeff n) ≤ w (f.coeff b) := by
    intro n
    by_cases hn : n ∈ f.support
    · rw [he]; exact hmax _ hn
    · rw [Polynomial.notMem_support_iff.mp hn,map_zero]
      exact zero_le
  refine ⟨b,hb0,hle,fun n hn => lt_of_le_of_ne (hle n) ?_⟩
  intro heq
  have hfn : n ∈ f.support := Polynomial.mem_support_iff.mpr (by
    intro hz; rw [hz,map_zero] at heq
    exact ((_root_.map_ne_zero w).mpr hb0) heq.symm)
  exact (not_le.mpr hn) (Finset.min'_le T n (Finset.mem_filter.mpr ⟨hfn,heq.trans he⟩))

variable {w}

lemma Peak.unique {f : E[X]} {i j} (hi : Peak w f i) (hj : Peak w f j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (not_lt_of_ge (hi.2.1 j) (hj.2.2 i h)).elim
  · exact h
  · exact (not_lt_of_ge (hj.2.1 i) (hi.2.2 j h)).elim

lemma Peak.C {a : E} (ha : a ≠ 0) : Peak w (Polynomial.C a) 0 := by
  refine ⟨by simpa,fun n => ?_,fun n h => (Nat.not_lt_zero n h).elim⟩
  cases n <;> simp

lemma Peak.one : Peak w (1 : E[X]) 0 := by
  simpa using (Peak.C (w := w) (one_ne_zero : (1:E) ≠ 0))

lemma Peak.mul {f g : E[X]} {i j} (hi : Peak w f i) (hj : Peak w g j) :
    Peak w (f*g) (i+j) := by
  have hi0 := (_root_.map_ne_zero w).mpr hi.1
  have hj0 := (_root_.map_ne_zero w).mpr hj.1
  have hpair : ∀ a b, a < i ∨ b < j →
      w (f.coeff a * g.coeff b) < w (f.coeff i) * w (g.coeff j) := by
    intro a b h
    rw [map_mul]
    rcases h with h|h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (hj.2.1 b))
        (mul_lt_mul_of_pos_right (hi.2.2 a h) (zero_lt_iff.mpr hj0))
    · exact lt_of_le_of_lt (mul_le_mul' (hi.2.1 a) le_rfl)
        (mul_lt_mul_of_pos_left (hj.2.2 b h) (zero_lt_iff.mpr hi0))
  have he : w ((f*g).coeff (i+j)) = w (f.coeff i) * w (g.coeff j) := by
    rw [Polynomial.coeff_mul,← map_mul]
    refine w.map_sum_eq_of_lt (j := (i,j)) (Finset.mem_antidiagonal.mpr rfl) ?_
    intro q hq
    obtain ⟨hm,hne⟩ := Finset.mem_sdiff.mp hq
    rw [Finset.mem_antidiagonal] at hm
    rw [Finset.mem_singleton,Prod.ext_iff] at hne
    rw [map_mul w (f.coeff i)]
    exact hpair _ _ (by simp only at hne; omega)
  refine ⟨?_,?_,?_⟩
  · intro hz
    rw [hz,map_zero] at he
    exact mul_ne_zero hi0 hj0 he.symm
  · intro n
    rw [he,Polynomial.coeff_mul]
    refine w.map_sum_le fun q _ => ?_
    rw [map_mul]
    exact mul_le_mul' (hi.2.1 _) (hj.2.1 _)
  · intro n hn
    rw [he,Polynomial.coeff_mul]
    refine w.map_sum_lt (mul_ne_zero hi0 hj0) fun q hq => hpair _ _ ?_
    rw [Finset.mem_antidiagonal] at hq
    omega


lemma Peak.pow {f : E[X]} {i} (hi : Peak w f i) (n : ℕ) :
    Peak w (f^n) (n*i) := by
  induction n with
  | zero => simp only [pow_zero,zero_mul]; exact Peak.one
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul hi

lemma Peak.prod {ι : Type*} {f : ι → E[X]} {i : ι → ℕ} (s : Finset ι)
    (h : ∀ j ∈ s, Peak w (f j) (i j)) :
    Peak w (∏ j ∈ s, f j) (∑ j ∈ s, i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact Peak.one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma Peak.le_dvd {f g : E[X]} {i j} (hi : Peak w f i) (hj : Peak w g j) (h : f ∣ g) : i ≤ j := by
  obtain ⟨q,rfl⟩ := h
  have hn : q ≠ 0 := by
    intro hz
    apply hj.1
    simp [hz]
  obtain ⟨a,ha⟩ := has_peak w hn
  rw [hj.unique (hi.mul ha)]
  exact Nat.le_add_right _ _


end

end Koala7044.Seed
