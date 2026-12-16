import ProximityPrize.SubmissionLower.MasterBridge6978
import ProximityPrize.SubmissionLower.Far6978Geometry

/-! The independent amplitude-aware closing argument uses the actual
available pole degree of each anchored family. -/
set_option autoImplicit false

namespace Koala6978.Closing
open Koala6978Front
open ProximityPrize.Benchmark (ProtocolClaim)

def smallPoleBudget (h : ℕ) : ℕ :=
  mcaCap - rankFee - (2130706433 * (2929 - h) + 34085 + 262144 + 1)

theorem protocol_of_small_pole
    (cover : ∀ (u : Words) (D : Finset I) (M : AnchorModel u D) (Γ : Finset K),
      AnchoredFamily M Γ → 1 ≤ M.overhead → M.E.natDegree < 2930 →
      Γ.card ≤ smallPoleBudget M.overhead.toNat) :
    ProtocolClaim 6987 751 2384 := by
  apply claim_of_closing_marks
  apply mark_bound_of_model_cover
  intro u D M Γ F lo hi
  by_cases enough : 2930 ≤ M.E.natDegree
  · have count := Research6978.Far6978TerminalCount.count_of_pole_degree M F enough
    have height := M.height_bound
    change M.E.natDegree + amplitudeDegree M.A₀ M.A₁ ≤ 34085 at height
    have reserve := Nat.mul_le_mul_left 2130706433
      (show amplitudeDegree M.A₀ M.A₁ ≤ 34085 by omega)
    have budget : modelAnchorReserve M ≤ 2130706433 * 34085 + 34085 + 262144 + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right reserve _) _) _
    exact (Nat.add_le_add_right (Nat.add_le_add count budget) rankFee).trans (by decide)
  · have count := cover u D M Γ F lo (by omega)
    have overhead : M.overhead = (M.E.natDegree : ℤ) - M.factor.natDegree -
        amplitudeDegree M.A₀ M.A₁ := rfl
    have amp : amplitudeDegree M.A₀ M.A₁ ≤ 2929 - M.overhead.toNat := by omega
    let reserve := 2130706433 * (2929 - M.overhead.toNat) + 34085 + 262144 + 1
    have hreserve : modelAnchorReserve M ≤ reserve :=
      Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ amp) _) _) _
    have maxReserve : reserve ≤ 2130706433 * 2929 + 34085 + 262144 + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le 2929 M.overhead.toNat)) _) _) _
    have within : reserve ≤ mcaCap - rankFee := maxReserve.trans (by decide)
    change Γ.card ≤ mcaCap - rankFee - reserve at count
    have bound := Nat.add_le_add_right (Nat.add_le_add count hreserve) rankFee
    rw [Nat.sub_add_cancel within, Nat.sub_add_cancel (by decide : rankFee ≤ mcaCap)] at bound
    exact bound

theorem smallPoleBudget_mono : Monotone smallPoleBudget := by
  intro a b hab
  have poles := Nat.sub_le_sub_left hab 2929
  have reserve : 2130706433 * (2929 - b) + 34085 + 262144 + 1 ≤
      2130706433 * (2929 - a) + 34085 + 262144 + 1 :=
    Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2130706433 poles) _) _) _
  exact Nat.sub_le_sub_left reserve _

end Koala6978.Closing
