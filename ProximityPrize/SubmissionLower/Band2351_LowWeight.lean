import ProximityPrize.SubmissionLower.Band2351_ZPack0590
import ProximityPrize.SubmissionLower.Band2351_ZPack0642

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-!
# Low-Weight Quadratic Tariff on `[2371, 2428]` (`Band2351_LowWeight`)

Bounds the zero locus of any quadratic prime seed `G` (`deg_z = 1`, `jetDegree G = 2`,
`seedDegree G ≤ seed i`) whose physical weight lies strictly below `threshold i`, uniformly
for all `2371 ≤ M.overhead.toNat ≤ 2428`: `T.card ≤ lowFee` (`21.0 Q`).
-/

namespace Koala6976.Band2351.LowWeight
open B2351
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet jetAt L)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.B2351.Lower6960.Far6969RescueGeometry (Model Family)
open _root_.B2351.Lower6960.Prefix6969Early (seed threshold lowFee)
open _root_.Lower6960 Research6966
open scoped Classical BigOperators

private def lowVotes (i : Fin 56) : ℕ := 179662 - (threshold i - 1 - 128642)
private def lowBad (i : Fin 56) : ℕ := 3 * (seed i + p * seed i)
private def lowUpper (i : Fin 56) : ℕ :=
  ((262144 - 179662) * ((2 * 133499 - 1) * seed i) + 179662) ^ 2 / (179662 - 133499) ^ 2

private theorem lowReceipt (i : Fin 56) :
    0 < lowVotes i ∧ lowBad i ≤ lowFee ∧ 262144 * lowUpper i ≤ (lowFee - lowBad i) * lowVotes i := by
  fin_cases i <;> decide +kernel

private theorem lowPerNode {d : ℕ} (hd : d ≤ 133499) (i : Fin 56) :
    ((262144 - 179662) * ((2 * d - 1) * seed i) + (179662 - d)) ^ 2 / (179662 - d) ^ 2 ≤ lowUpper i := by
  have power : (2 * d - 1) * seed i ≤ (2 * 133499 - 1) * seed i := Nat.mul_le_mul_right _ (by omega)
  have top : (262144 - 179662) * ((2 * d - 1) * seed i) + (179662 - d) ≤
      (262144 - 179662) * ((2 * 133499 - 1) * seed i) + 179662 :=
    Nat.add_le_add (Nat.mul_le_mul_left _ power) (Nat.sub_le ..)
  have bottom : (179662 - 133499) ^ 2 ≤ (179662 - d) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (Nat.div_le_div_right (Nat.pow_le_pow_left top 2)).trans (Nat.div_le_div_left bottom (by decide))

theorem low_count {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (ns : G.natDegree = 1) (quad : jetDegree G = 2) (i : Fin 56)
    (cap : seedDegree G ≤ seed i)
    (low : RawPhysicalDegree.weight (131071 - M.overhead.toNat)
      (131071 - M.overhead.toNat - 1) phys.raw < threshold i)
    (root : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ lowFee := by
  let h := M.overhead.toNat
  let d : ℕ := 131071 + h
  let W := RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw
  let v := 179662 - (W - (131071 - h - 1))
  have hp : 0 < h := by omega
  have hs : h ≤ 131070 := by omega
  have hd : d ≤ 133499 := by dsimp [d, h]; omega
  have sw : seed i ≤ 56 := by have := i.isLt; dsimp [seed]; omega
  have nodes (j : I) : (poleProduct D).eval (algebraMap K L (K1.node j)) ≠ 0 := by
    rw [poleProduct, eval_mul]; exact mul_ne_zero (noPole 0 j) (noPole 1 j)
  have height : 131071 + M.overhead ≤ (d : ℤ) := by dsimp [d, h]; push_cast; omega
  have cnt := PhysicalHelperTariff.price F sub hp hs phys prime ns quad (seed i) d
    ((K1_14_2_2_2_1.seedDegree_le G (seed i)).mp cap) (by change 3 * seed i < 2130706433; omega)
    height le_rfl (hd.trans_lt (by decide)) (hd.trans_lt (by decide)) nodes residues root
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)] at cnt
  change T.card * v ≤ lowBad i * v + 262144 *
    (((262144 - 179662) * ((2 * d - 1) * seed i) + (179662 - d)) ^ 2 / (179662 - d) ^ 2) at cnt
  have vv : lowVotes i ≤ v := by unfold lowVotes v W; dsimp [h]; omega
  obtain ⟨pos, feeFit, paid⟩ := lowReceipt i
  have bill : 262144 * (((262144 - 179662) * ((2 * d - 1) * seed i) + (179662 - d)) ^ 2 / (179662 - d) ^ 2)
      ≤ (lowFee - lowBad i) * v :=
    (Nat.mul_le_mul_left _ (lowPerNode hd i)).trans (paid.trans (Nat.mul_le_mul_left _ vv))
  apply Nat.le_of_mul_le_mul_right _ (pos.trans_le vv)
  apply cnt.trans
  calc _ ≤ lowBad i * v + (lowFee - lowBad i) * v := Nat.add_le_add_left bill _
       _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le feeFit]

end
end Koala6976.Band2351.LowWeight
