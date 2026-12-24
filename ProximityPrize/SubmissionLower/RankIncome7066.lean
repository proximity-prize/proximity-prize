import ProximityPrize.SubmissionLower.RankSupply7066

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Two
noncomputable section
open Finset Module
open scoped Classical BigOperators
open K1 (K)
open K1_14 (L)
open Koala6971.Order2 (Source2)
open Koala7000.TriNodeRank (triCount)
open Koala7000.IsolatedJet22J (BaseField)
open Koala7000.StaticDiff (b7000)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_ne_zero)
open Koala7044.Five Koala7044.Seed Rect Rect.Ladder

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D w A B W k ss tt n m r : ℕ} {U : Submodule L Source2}

abbrev denseRows (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (D w A B ss tt j : ℕ) :=
  denseFrac M F Γ (cutBox D w A) B ss tt (tt*j)

lemma next (h : r < W) :
    row U D w A B k W r ⊓ Ambient D w A B k (W-(r+1)) = row U D w A B k W (r+1) := by
  have hu : Ambient D w A B k (W-(r+1)) ≤ Ambient D w A B k (W-r) :=
    down_amb (by omega)
  unfold row
  rw [inf_right_comm, inf_eq_right.mpr hu]

lemma block {V : System} [Module.Finite BaseField V] (hk : 2 ≤ k)
    (hz : ∀ s, r ≤ s → ∀ P ∈ row U D w A B k W s, sourceToPoly5 P ∈ V) (a : ℕ) :
    finrank L ↥(row U D w A B k W r) ≤
      finrank L ↥(row U D w A B k W (r+a)) + a*finrank BaseField V := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hh : finrank L ↥(row U D w A B k W (r+a)) ≤
        finrank L ↥(row U D w A B k W (r+a+1)) + finrank BaseField V := by
      by_cases hr : r+a < W
      · have hl : row U D w A B k W (r+a) ≤ Ambient D w A B k (W-(r+a+1)+1) := by
          rw [show W-(r+a+1)+1=W-(r+a) by omega]
          exact inf_le_left
        have hd := one_rank _ V hl (hz _ (Nat.le_add_right _ _))
        rw [next hr] at hd
        exact hd
      rw [row_gone hk (le_of_not_gt hr),finrank_bot]
      omega
    rw [←Nat.add_assoc r a 1,Nat.succ_mul]
    omega

/-- The dimension surplus must fit below the last nonzero dense level. -/
theorem Supply.required (h : Supply M F D w A B m ss tt)
    (finite : ∀ j, Module.Finite BaseField (denseRows M F D w A B ss tt j))
    (stop : denseRows M F D w A B ss tt n = ⊥) :
    (A+1)*(B+1)*triCount D w w (w/2)*m <
      ∑ j ∈ range n, finrank BaseField (denseRows M F D w A B ss tt j) := by
  obtain ⟨U,W,hc,hp⟩ := h
  let a := 3*M.overhead.toNat
  let k := b7000+M.overhead.toNat
  let V := denseRows M F D w A B ss tt
  let rankAt := fun j => finrank L ↥(row U D w A B k W (a*j))
  have hw (j : ℕ) :
      rankAt 0 ≤ rankAt j + a*(∑ i ∈ range j, finrank BaseField (V i)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      haveI : Module.Finite BaseField (V j) := finite j
      have hl : rankAt j ≤ rankAt (j+1) + a*finrank BaseField (V j) := by
        unfold rankAt
        rw [Nat.mul_succ]
        exact block (by have : b7000 = 131071 := rfl;omega)
          (fun s hs => hp s j hs) _
      rw [sum_range_succ,Nat.mul_add]
      omega
  have hend : row U D w A B k W (a*n) = ⊥ := by
    apply le_bot_iff.mp
    intro P hP
    rw [Submodule.mem_bot]
    by_contra hn
    have hs := hp _ n le_rfl P hP
    change denseRows M F D w A B ss tt n = ⊥ at stop
    change sourceToPoly5 P ∈ denseRows M F D w A B ss tt n at hs
    rw [stop,Submodule.mem_bot] at hs
    exact sourceToPoly5_ne_zero hn hs
  have hn : rankAt n = 0 := by unfold rankAt;rw [hend,finrank_bot]
  have h0 : (A+1)*(B+1)*triCount D w w (w/2)*(a*m) < rankAt 0 := by
    unfold rankAt
    rw [Nat.mul_zero]
    exact hc
  have hl := h0.trans_le (hw n)
  rw [hn,zero_add,Nat.mul_left_comm] at hl
  exact Nat.lt_of_mul_lt_mul_left hl

end
end Koala7054.Layer.Two
