import ProximityPrize.SubmissionLower.Z6969Pack0590
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Band94_RescueGeometry

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

/- Band window retarget (decision (a), in place): A = 179594, overhead in [2399, 2500],
d ≤ 133571 = 131071 + 2500. `lwFee` is unchanged: `lowReceipt` still holds, with slack
2.85e14 / 3.70e14 / 4.72e14 / 5.60e14 (replica). The vote floor 128555 ≤ 131070 − 2500 still holds. -/

namespace Koala6978.Band78A1.LowWeight
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet jetAt L)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960.Far6969RescueGeometry594 (Model Family)
open _root_.Lower6960 Research6966
open scoped Classical BigOperators

def lwSeed (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => 35
  | 1 => 41
  | 2 => 48
  | _ => 54

def lwThresh (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => 288872
  | 1 => 287581
  | 2 => 285817
  | _ => 284085

def lwFee (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => 4109516327731736
  | 1 => 5288954315227653
  | 2 => 6682045392678219
  | _ => 7853774850055585

private def lowVotes (i : Fin 4) : ℕ := 179594 - (lwThresh i - 1 - 128555)
private def lowBad (i : Fin 4) : ℕ := 3 * (lwSeed i + p * lwSeed i)
private def lowUpper (i : Fin 4) : ℕ :=
  ((262144 - 179594) * ((2 * 133571 - 1) * lwSeed i) + (179594 - 133571)) ^ 2 / (179594 - 133571) ^ 2

private theorem lowReceipt (i : Fin 4) :
    0 < lowVotes i ∧ lowBad i ≤ lwFee i ∧ 262144 * lowUpper i ≤ (lwFee i - lowBad i) * lowVotes i := by
  fin_cases i <;> decide +kernel

private theorem lowPerNode {d : ℕ} (hd : d ≤ 133571) (i : Fin 4) :
    ((262144 - 179594) * ((2 * d - 1) * lwSeed i) + (179594 - d)) ^ 2 / (179594 - d) ^ 2 ≤ lowUpper i := by
  unfold lowUpper
  set x1 := (262144 - 179594) * ((2 * d - 1) * lwSeed i)
  set x2 := (262144 - 179594) * ((2 * 133571 - 1) * lwSeed i)
  set y1 := 179594 - d
  set y2 := 179594 - 133571
  have hx : x1 ≤ x2 := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have hy : y2 ≤ y1 := by omega
  have hy1p : 0 < y1 := by omega
  have hy2p : 0 < y2 := by decide
  have hlin : (x1 + y1) * y2 ≤ (x2 + y2) * y1 := by
    have hmul : x1 * y2 ≤ x2 * y1 := Nat.mul_le_mul hx hy
    nlinarith
  have hsq : (x1 + y1) ^ 2 * y2 ^ 2 ≤ (x2 + y2) ^ 2 * y1 ^ 2 := by
    have h := Nat.mul_le_mul hlin hlin
    linarith
  have hq : ((x1 + y1) ^ 2 / y1 ^ 2) * y1 ^ 2 ≤ (x1 + y1) ^ 2 := Nat.div_mul_le_self _ _
  have hmul : ((x1 + y1) ^ 2 / y1 ^ 2) * y2 ^ 2 * y1 ^ 2 ≤ (x2 + y2) ^ 2 * y1 ^ 2 := by
    calc ((x1 + y1) ^ 2 / y1 ^ 2) * y2 ^ 2 * y1 ^ 2
        = ((x1 + y1) ^ 2 / y1 ^ 2) * y1 ^ 2 * y2 ^ 2 := by ring
      _ ≤ (x1 + y1) ^ 2 * y2 ^ 2 := Nat.mul_le_mul_right _ hq
      _ ≤ (x2 + y2) ^ 2 * y1 ^ 2 := hsq
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos hy2p)).2 (Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hy1p))

theorem low_count {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (lo : 2399 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2500)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (ns : G.natDegree = 1) (quad : jetDegree G = 2) (i : Fin 4)
    (cap : seedDegree G ≤ lwSeed i)
    (low : RawPhysicalDegree.weight (131071 - M.overhead.toNat)
      (131071 - M.overhead.toNat - 1) phys.raw < lwThresh i)
    (root : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ lwFee i := by
  let h := M.overhead.toNat
  let d : ℕ := 131071 + h
  let W := RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw
  let v := 179594 - (W - (131071 - h - 1))
  have hp : 0 < h := by omega
  have hs : h ≤ 131070 := by omega
  have hd : d ≤ 133571 := by dsimp [d, h]; omega
  have hsw : 3 * lwSeed i < 2130706433 := by fin_cases i <;> decide
  have nodes (j : I) : (poleProduct D).eval (algebraMap K L (K1.node j)) ≠ 0 := by
    rw [poleProduct, eval_mul]; exact mul_ne_zero (noPole 0 j) (noPole 1 j)
  have height : 131071 + M.overhead ≤ (d : ℤ) := by dsimp [d, h]; push_cast; omega
  have cnt := PhysicalHelperTariff.price F sub hp hs phys prime ns quad (lwSeed i) d
    ((K1_14_2_2_2_1.seedDegree_le G (lwSeed i)).mp cap) hsw
    height le_rfl (hd.trans_lt (by decide)) (hd.trans_lt (by decide)) nodes residues root
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)] at cnt
  change T.card * v ≤ lowBad i * v + 262144 *
    (((262144 - 179594) * ((2 * d - 1) * lwSeed i) + (179594 - d)) ^ 2 / (179594 - d) ^ 2) at cnt
  have vv : lowVotes i ≤ v := by unfold lowVotes v W; dsimp [h]; omega
  obtain ⟨pos, feeFit, paid⟩ := lowReceipt i
  have bill : 262144 * (((262144 - 179594) * ((2 * d - 1) * lwSeed i) + (179594 - d)) ^ 2 / (179594 - d) ^ 2)
      ≤ (lwFee i - lowBad i) * v :=
    (Nat.mul_le_mul_left _ (lowPerNode hd i)).trans (paid.trans (Nat.mul_le_mul_left _ vv))
  apply Nat.le_of_mul_le_mul_right _ (pos.trans_le vv)
  apply cnt.trans
  calc _ ≤ lowBad i * v + (lwFee i - lowBad i) * v := Nat.add_le_add_left bill _
       _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le feeFit]

end
end Koala6978.Band78A1.LowWeight
