import ProximityPrize.SubmissionLower.DuoBudget
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Simultaneous powers of the head and a relatively prime retained factor. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Duo
open Finset MvPolynomial
variable {F : Type*} [Field F]

def mixed (e b B i : ℕ) := (14+i-(e-1))*b+i*B

def paired (e b j t B J T n : ℕ) : Prop :=
  (32160 < mixed e b B (n+1) ∨ 13920 < mixed e j J (n+1)) ∧
  budget 14 (mixed e b B) (mixed e j J) (mixed e t T) (mixed e (2*t) (2*T)) n

theorem top_axis {f : Poly F} {t : ℕ} (ht : t ≤ f.degreeOf 3) (k : ℕ) :
    k*t ≤ f.weightedTotalDegree (axis k) := by
  rw [degreeOf_eq_sup] at ht
  by_cases h : f.support.Nonempty
  · obtain ⟨m,hm,hmax⟩ := Finset.exists_mem_eq_sup _ h (fun m => m 3)
    have hw := le_weightedTotalDegree (axis k) hm
    rw [axis_eq] at hw
    have htop : t ≤ m 3 := ht.trans_eq hmax
    exact (Nat.mul_le_mul_left k htop).trans ((Nat.le_add_left _ _).trans hw)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sup_empty,Nat.bot_eq_zero] at ht
    simp [Nat.eq_zero_of_le_zero ht]

theorem mixed_mono (e b B : ℕ) : Monotone (mixed e b B) := by
  intro i j h
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.add_le_add_left h _) _))
    (Nat.mul_le_mul_right _ h)

theorem pair_delay {U : ℕ → Rows F} {N : ℕ} (facts : Formulas F) (data : Data U N)
    (hN : 14 ≤ N) {f E : Poly F} (hf : f ≠ 0) (hE : E ≠ 0) (rel : IsRelPrime f E)
    {d : ℕ} (div : ∀ i, ∀ Q ∈ U i, f^(i-d) ∣ Q)
    (head : ∀ i, ∀ Q ∈ U i, E^(i-14) ∣ Q)
    {e b j t B J T n : ℕ} (cert : paired e b j t B J T n)
    (hb : b ≤ f.totalDegree) (hj : j ≤ f.weightedTotalDegree idx) (ht : t ≤ f.degreeOf 3)
    (hB : B ≤ E.totalDegree) (hJ : J ≤ E.weightedTotalDegree idx) (hT : T ≤ E.degreeOf 3) :
    e ≤ d := by
  by_contra bad
  apply reject facts data hN cert.2
  · intro i h
    exact cert.1.imp (fun x => x.trans_le (mixed_mono e b B h))
      (fun x => x.trans_le (mixed_mono e j J h))
  intro i
  let m := 14+i-(e-1)
  have a := pow_ne_zero m hf
  have c := pow_ne_zero i hE
  have hw (w : Fin 4 → ℕ) (r s : ℕ)
      (hr : r ≤ f.weightedTotalDegree w) (hs : s ≤ E.weightedTotalDegree w) :
      mixed e r s i ≤ (f^m*E^i).weightedTotalDegree w := by
    rw [facts.wtadd w a c,(power facts w hf m).2,(power facts w hE i).2]
    exact Nat.add_le_add (Nat.mul_le_mul_left m hr) (Nat.mul_le_mul_left i hs)
  refine ⟨f^m*E^i,mul_ne_zero a c,?_,?_,hw idx _ _ hj hJ,
    hw (axis 1) _ _ (by simpa only [one_mul] using top_axis ht 1)
      (by simpa only [one_mul] using top_axis hT 1),
    hw (axis 2) _ _ (top_axis ht 2) (top_axis hT 2)⟩
  · intro Q hQ
    have p : f^m ∣ Q := (pow_dvd_pow f (by unfold m; omega : m ≤ 14+i-d)).trans (div _ Q hQ)
    have q : E^i ∣ Q := by simpa only [Nat.add_sub_cancel_left] using head _ Q hQ
    exact rel.pow.mul_dvd p q
  · rw [totalDegree_mul_of_isDomain a c,(power facts idx hf m).1,(power facts idx hE i).1]
    exact Nat.add_le_add (Nat.mul_le_mul_left m hb) (Nat.mul_le_mul_left i hB)

end Duo
