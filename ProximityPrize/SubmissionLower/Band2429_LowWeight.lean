import ProximityPrize.SubmissionLower.Z6969Pack0590
import ProximityPrize.SubmissionLower.Z6969Pack0642

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace Koala6978.Band2429.LowWeight
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet jetAt L)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960.Far6969RescueGeometry (Model Family)
open _root_.Lower6960 Research6966
open scoped Classical BigOperators

abbrev lowFee : ℕ := 21000000000000000
abbrev lowThresh : ℕ := 299148

private abbrev lowVotes : ℕ := 179652 - (lowThresh - 1 - 128490)
private abbrev lowBad : ℕ := 3 * (56 + p * 56)
private abbrev lowUpper : ℕ :=
  ((262144 - 179652) * ((2 * 133651 - 1) * 56) + 179652) ^ 2 / (179652 - 133651) ^ 2

private theorem lowReceipt :
    0 < lowVotes ∧ lowBad ≤ lowFee ∧ 262144 * lowUpper ≤ (lowFee - lowBad) * lowVotes := by
  decide +kernel

private theorem lowPerNode {d : ℕ} (hd : d ≤ 133651) :
    ((262144 - 179652) * ((2 * d - 1) * 56) + (179652 - d)) ^ 2 / (179652 - d) ^ 2 ≤ lowUpper := by
  have power : (2 * d - 1) * 56 ≤ (2 * 133651 - 1) * 56 := Nat.mul_le_mul_right _ (by omega)
  have top : (262144 - 179652) * ((2 * d - 1) * 56) + (179652 - d) ≤
      (262144 - 179652) * ((2 * 133651 - 1) * 56) + 179652 :=
    Nat.add_le_add (Nat.mul_le_mul_left _ power) (Nat.sub_le ..)
  have bottom : (179652 - 133651) ^ 2 ≤ (179652 - d) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (Nat.div_le_div_right (Nat.pow_le_pow_left top 2)).trans (Nat.div_le_div_left bottom (by decide))

theorem low_count {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (lo : 2429 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2580)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (ns : G.natDegree = 1) (quad : jetDegree G = 2)
    (cap : seedDegree G ≤ 56)
    (low : RawPhysicalDegree.weight (131071 - M.overhead.toNat)
      (131071 - M.overhead.toNat - 1) phys.raw < lowThresh)
    (root : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ lowFee := by
  let h := M.overhead.toNat
  let d : ℕ := 131071 + h
  let W := RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw
  let v := 179652 - (W - (131071 - h - 1))
  have hp : 0 < h := by omega
  have hs : h ≤ 131070 := by omega
  have hd : d ≤ 133651 := by dsimp [d, h]; omega
  have nodes (j : I) : (poleProduct D).eval (algebraMap K L (K1.node j)) ≠ 0 := by
    rw [poleProduct, eval_mul]; exact mul_ne_zero (noPole 0 j) (noPole 1 j)
  have height : 131071 + M.overhead ≤ (d : ℤ) := by dsimp [d, h]; push_cast; omega
  have cnt := PhysicalHelperTariff.price F sub hp hs phys prime ns quad 56 d
    ((K1_14_2_2_2_1.seedDegree_le G 56).mp cap) (by decide)
    height le_rfl (hd.trans_lt (by decide)) (hd.trans_lt (by decide)) nodes residues root
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)] at cnt
  change T.card * v ≤ lowBad * v + 262144 *
    (((262144 - 179652) * ((2 * d - 1) * 56) + (179652 - d)) ^ 2 / (179652 - d) ^ 2) at cnt
  have vv : lowVotes ≤ v := by
    unfold lowVotes v W lowThresh
    dsimp [h] at low ⊢
    unfold lowThresh at low
    omega
  obtain ⟨pos, feeFit, paid⟩ := lowReceipt
  have bill : 262144 * (((262144 - 179652) * ((2 * d - 1) * 56) + (179652 - d)) ^ 2 / (179652 - d) ^ 2)
      ≤ (lowFee - lowBad) * v :=
    (Nat.mul_le_mul_left _ (lowPerNode hd)).trans (paid.trans (Nat.mul_le_mul_left _ vv))
  apply Nat.le_of_mul_le_mul_right _ (pos.trans_le vv)
  apply cnt.trans
  calc _ ≤ lowBad * v + (lowFee - lowBad) * v := Nat.add_le_add_left bill _
       _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le feeFit]

end
end Koala6978.Band2429.LowWeight
