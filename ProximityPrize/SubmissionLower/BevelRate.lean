import ProximityPrize.SubmissionLower.BevelGrid

/-! Charge each interval at the rational chord before taking the integer
part. The resulting overestimate is strictly less than one unit per
multiplicity. A branch boundary may cut a chord in several pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}

structure RowPlan where
  eval : ℕ → ℤ
  stride : ℕ
  valid : ℕ → ℕ → Bool
  breaks : List ℕ

namespace RowPlan
variable {P : RowPlan} {g R : ℕ → ℕ} {A B : ℤ} {ks : List ℕ}

structure Sound (P : RowPlan) (g : ℕ → ℕ) : Prop where
  pos : 0<P.stride
  clear : ∀ t, P.eval t=6*(g t:ℤ)
  series : ∀ i j, P.valid i j=true → Series P.eval P.stride i j

def leaf (P : RowPlan) (i j : ℕ) (A B : ℤ) (d : ℕ) :=
  (gridSum P.eval P.stride i j A B).toNat / (720*d)

theorem leaf_sound (h : P.Sound g) (hc : P.valid i j=true) (hd : 0<d)
    (ht : ∀ t ∈ Ico i j, (R t:ℤ)*d ≤ A+B*t) :
    (∑ t ∈ Ico i j,g t*R t) ≤ P.leaf i j A B d := by
  apply (Nat.le_div_iff_mul_le (by omega : 0<720*d)).mpr
  apply Int.ofNat_le.mp
  rw [Int.toNat_of_nonneg] <;> rw [←grid_eq h.pos (h.series i j hc)]
  · rw [Nat.cast_mul,Nat.cast_sum,sum_mul,mul_sum]
    refine sum_le_sum fun t ht' => ?_
    rw [h.clear,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hx := mul_le_mul_of_nonneg_left (ht t ht') (Nat.cast_nonneg (α:=ℤ) (g t))
    linear_combination 720*hx
  · refine mul_nonneg (by decide) (sum_nonneg fun t ht' => ?_)
    rw [h.clear]
    exact mul_nonneg (by positivity) ((by positivity : (0:ℤ) ≤ R t*(d:ℤ)).trans (ht t ht'))

def add : Option ℕ → Option ℕ → Option ℕ
  | some x, some y => some (x+y)
  | _, _ => none

theorem add_some {p q : Option ℕ} (h : add p q=some c) :
    ∃ a b,p=some a ∧ q=some b ∧ c=a+b := by
  cases p <;> cases q <;> simp [add] at *
  exact h.symm

def splitSum (P : RowPlan) (j : ℕ) (A B : ℤ) (d : ℕ) : ℕ → List ℕ → Option ℕ
  | i, [] => if i=j then some 0 else if P.valid i j then some (P.leaf i j A B d) else none
  | i, k::ks =>
    if i=j then some 0 else
    if P.valid i j then some (P.leaf i j A B d) else
    if i<k ∧ k<j then
      if P.valid i k then (P.splitSum j A B d k ks).map (P.leaf i k A B d + ·) else none
    else P.splitSum j A B d i ks

theorem split_sound (h : P.Sound g) (hd : 0<d) (hh : P.splitSum j A B d i ks=some c)
    (ht : ∀ t ∈ Ico i j, (R t:ℤ)*d ≤ A+B*t) :
    (∑ t ∈ Ico i j,g t*R t) ≤ c := by
  induction ks generalizing i c with
  | nil =>
    rw [splitSum] at hh
    split at hh
    · subst i;simp
    split at hh
    · cases hh;exact leaf_sound h ‹_› hd ht
    contradiction
  | cons k ks ih =>
    rw [splitSum] at hh
    split at hh
    · subst i;simp
    split at hh
    · cases hh;exact leaf_sound h ‹_› hd ht
    split at hh
    · rename_i hv
      split at hh
      · rename_i hk
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hh
        rw [←sum_Ico_consecutive _ hv.1.le hv.2.le]
        refine add_le_add (leaf_sound h hk hd ?_) (ih hb ?_) <;>
          intro t h₁ <;> apply ht <;> rw [mem_Ico] at * <;> omega
      contradiction
    exact ih hh ht

end RowPlan
end Aster71.Swell
end
