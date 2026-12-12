import ProximityPrize.SubmissionLower.Jet4_BinaryJet

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Koala6977.BinaryLayers
open Finset

def Ratio (C N : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ r s, r ≤ s → s ≤ N → r * (r+1) * (C-d s) ≤ s * (s+1) * (C-d r)

private theorem tri (t : ℕ) :
    3 * (∑ r ∈ Icc 1 t, r * (r+1)) = t * (t+1) * (t+2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he : Icc 1 (t+1) = insert (t+1) (Icc 1 t) := by ext; simp; omega
    rw [he,sum_insert (by simp),mul_add,ih]
    ring

theorem prefix_le {C N s v : ℕ} {d : ℕ → ℕ} (q : Ratio C N d)
    (bd : ∀ r, d r ≤ C) (pos : 0 < s) (hs : s ≤ N) (hv : d s ≤ v) :
    3 * (∑ r ∈ Icc 1 (s-1), d r) ≤ (s-1) * (2*C+v) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.succ_sub_one]
  let m := (t+1)*(t+2)
  have h (r : ℕ) (hr : r ∈ Icc 1 t) :
      r*(r+1)*(C-v) + m*d r ≤ m*C := by
    have h1 := (Nat.mul_le_mul_left (r*(r+1)) (Nat.sub_le_sub_left hv C)).trans
      (q r (t+1) ((mem_Icc.mp hr).2.trans (Nat.le_succ _)) hs)
    apply le_trans (Nat.add_le_add_right h1 _)
    change m*(C-d r) + m*d r ≤ m*C
    rw [← mul_add,Nat.sub_add_cancel (bd r)]
  have hh := sum_le_sum h
  rw [sum_add_distrib,← sum_mul,← mul_sum,sum_const,Nat.card_Icc,smul_eq_mul,Nat.add_sub_cancel] at hh
  have h3 := Nat.mul_le_mul_left 3 hh
  rw [mul_add,← mul_assoc,tri] at h3
  have e : t * (t+1) * (t+2) = t*m := by unfold m; ring
  rw [e] at h3
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m by unfold m; positivity)
  nlinarith [Nat.mul_le_mul_left (t*m) (show C ≤ (C-v)+v by omega)]

/-- Use the bound at a single order and keep the certified tail of the original sum. -/
theorem total_lt {C N s v tail need : ℕ} {d : ℕ → ℕ} (q : Ratio C N d)
    (bd : ∀ r, d r ≤ C) (pos : 0 < s) (hs : s ≤ N) (hv : d s ≤ v)
    (htail : (∑ r ∈ Icc s N, d r) ≤ tail)
    (hcheck : (s-1)*(2*C+v)+3*tail < 3*need) :
    (∑ r ∈ Icc 1 N, d r) < need := by
  have h := prefix_le q bd pos hs hv
  have sp : Icc 1 N = Icc 1 (s-1) ∪ Icc s N := by ext; simp; omega
  rw [sp,sum_union (by rw [disjoint_left]; intro r h1 h2; simp at h1 h2; omega)]
  omega

end Koala6977.BinaryLayers
