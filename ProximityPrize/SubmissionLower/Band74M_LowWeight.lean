import ProximityPrize.SubmissionLower.Z6969Pack0590_74
import ProximityPrize.SubmissionLower.Z6969Pack0642_74

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-!
# Low-Weight Quadratic Tariff on `[2277, 2290]` (`D_hi = 133361`)
-/

namespace Koala6974.Band74M.LowWeight
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet jetAt L)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960.Far6969RescueGeometry (Model Family)
open _root_.Lower6960.Prefix6969Early (seed lowFee)
open _root_.Lower6960 Research6966
open scoped Classical BigOperators

def threshold (i : Fin 56) : ℕ :=
  match i.val with
  | 0 => 308469
  | 1 => 308460
  | 2 => 308446
  | 3 => 308426
  | 4 => 308401
  | 5 => 308370
  | 6 => 308334
  | 7 => 308291
  | 8 => 308244
  | 9 => 308190
  | 10 => 308131
  | 11 => 308066
  | 12 => 307996
  | 13 => 307920
  | 14 => 307839
  | 15 => 307751
  | 16 => 307659
  | 17 => 307560
  | 18 => 307456
  | 19 => 307346
  | 20 => 307231
  | 21 => 307110
  | 22 => 306984
  | 23 => 306851
  | 24 => 306714
  | 25 => 306570
  | 26 => 306421
  | 27 => 306266
  | 28 => 306106
  | 29 => 305940
  | 30 => 305768
  | 31 => 305591
  | 32 => 305408
  | 33 => 305220
  | 34 => 305026
  | 35 => 304826
  | 36 => 304621
  | 37 => 304410
  | 38 => 304193
  | 39 => 303971
  | 40 => 303743
  | 41 => 303510
  | 42 => 303271
  | 43 => 303026
  | 44 => 302776
  | 45 => 302520
  | 46 => 302258
  | 47 => 301991
  | 48 => 301718
  | 49 => 301440
  | 50 => 301156
  | 51 => 300866
  | 52 => 300570
  | 53 => 300270
  | 54 => 299963
  | 55 => 299651
  | _ => 0

private def lowVotes (i : Fin 56) : ℕ := 179691 - (threshold i - 1 - 128780)
private def lowBad (i : Fin 56) : ℕ := 3 * (seed i + p * seed i)
private def lowUpper (i : Fin 56) : ℕ :=
  ((262144 - 179691) * ((2 * 133361 - 1) * seed i) + 179691) ^ 2 / (179691 - 133361) ^ 2

private theorem lowReceipt (i : Fin 56) :
    0 < lowVotes i ∧ lowBad i ≤ lowFee ∧ 262144 * lowUpper i ≤ (lowFee - lowBad i) * lowVotes i := by
  fin_cases i <;> decide +kernel

private theorem lowPerNode {d : ℕ} (hd : d ≤ 133361) (i : Fin 56) :
    ((262144 - 179691) * ((2 * d - 1) * seed i) + (179691 - d)) ^ 2 / (179691 - d) ^ 2 ≤ lowUpper i := by
  have power : (2 * d - 1) * seed i ≤ (2 * 133361 - 1) * seed i := Nat.mul_le_mul_right _ (by omega)
  have top : (262144 - 179691) * ((2 * d - 1) * seed i) + (179691 - d) ≤
      (262144 - 179691) * ((2 * 133361 - 1) * seed i) + 179691 :=
    Nat.add_le_add (Nat.mul_le_mul_left _ power) (Nat.sub_le ..)
  have bottom : (179691 - 133361) ^ 2 ≤ (179691 - d) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (Nat.div_le_div_right (Nat.pow_le_pow_left top 2)).trans (Nat.div_le_div_left bottom (by decide))

theorem low_count {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (lo : 2277 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2290)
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
  let v := 179691 - (W - (131071 - h - 1))
  have hp : 0 < h := by omega
  have hs : h ≤ 131070 := by omega
  have hd : d ≤ 133361 := by dsimp [d, h]; omega
  have sw : seed i ≤ 56 := by have := i.isLt; dsimp [seed]; omega
  have nodes (j : I) : (poleProduct D).eval (algebraMap K L (K1.node j)) ≠ 0 := by
    rw [poleProduct, eval_mul]; exact mul_ne_zero (noPole 0 j) (noPole 1 j)
  have height : 131071 + M.overhead ≤ (d : ℤ) := by dsimp [d, h]; push_cast; omega
  have cnt := PhysicalHelperTariff.price F sub hp hs phys prime ns quad (seed i) d
    ((K1_14_2_2_2_1.seedDegree_le G (seed i)).mp cap) (by change 3 * seed i < 2130706433; omega)
    height le_rfl (hd.trans_lt (by decide)) (hd.trans_lt (by decide)) nodes residues root
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)] at cnt
  change T.card * v ≤ lowBad i * v + 262144 *
    (((262144 - 179691) * ((2 * d - 1) * seed i) + (179691 - d)) ^ 2 / (179691 - d) ^ 2) at cnt
  have vv : lowVotes i ≤ v := by unfold lowVotes v W; dsimp [h]; omega
  obtain ⟨pos, feeFit, paid⟩ := lowReceipt i
  have bill : 262144 * (((262144 - 179691) * ((2 * d - 1) * seed i) + (179691 - d)) ^ 2 / (179691 - d) ^ 2)
      ≤ (lowFee - lowBad i) * v :=
    (Nat.mul_le_mul_left _ (lowPerNode hd i)).trans (paid.trans (Nat.mul_le_mul_left _ vv))
  apply Nat.le_of_mul_le_mul_right _ (pos.trans_le vv)
  apply cnt.trans
  calc _ ≤ lowBad i * v + (lowFee - lowBad i) * v := Nat.add_le_add_left bill _
       _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le feeFit]

end
end Koala6974.Band74M.LowWeight

end Band74M
