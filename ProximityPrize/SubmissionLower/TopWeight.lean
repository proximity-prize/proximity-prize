import ProximityPrize.SubmissionLower.TopSlope
import ProximityPrize.SubmissionLower.Oct86Aux

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Oct86
open Finset Polynomial
open Koala6978.ShaveS2Core
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet Shape shapeSum triangle)
open K1_14_1 (PoleData CRTLift centerEval)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open _root_.Lower6960 _root_.Research6969 Research6966
open Research6966.HelperAvoidance (power rectSlots triSlots debitAt)
open Research6969.PhysicalWindow (Request Triangular Cover covered triangle_positive)
open Lower6960.HelperSource (WidthGuard cutoffCount gain)
open Lower6960.PrefixRows (Common)

open KoalaRect (rectEvaluated rectComplete)
open Koala6978.RectHelper (rectEvaluated_subbox_le)
noncomputable section
theorem linearWeight {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {G : Jet}
    (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (pos : 0 < G.natDegree)
    (hp : 0 < h) (hi : h ≤ 2619)
    {word : I → L} {s : Shape} {W : ℕ} {u : Fin 2 → ℕ}
    (nz : ∃ Q ∈ rectEvaluated Crt word s W u, Q ≠ 0)
    (common : ∀ Q ∈ rectEvaluated Crt word s W u, G ∣ Q) :
    256902 ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
  by_cases hj : jetDegree G ≤ 1
  · have ht := Research6966.TopSlope.lower M irr pos (by omega) hp hi nz common
    have small := Nat.mul_le_mul_left (4*h) hj
    have high := Nat.mul_le_mul_right (131070+h) (by omega : 2 ≤ 2*G.natDegree)
    omega
  have slope : G.natDegree ≤ jetDegree G := by
    have coef : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0 := by
      rw [coeff_natDegree, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr irr.ne_zero)
    have bound := (K1_14_2_2_2_1.jetDegree_le G _).1 le_rfl _ _ coef
    omega
  have rhs := HelperWeightCap.weight_lower M irr.ne_zero (131071-h) (by omega)
  have prod : (131071-h-1)*jetDegree G + jetDegree G = (131071-h)*jetDegree G := by
    rw [← Nat.succ_mul, show (131071-h-1).succ = 131071-h by omega]
  have high := Nat.mul_le_mul (show 128451 ≤ 131071-h-1 by omega) (show 2 ≤ jetDegree G by omega)
  omega

theorem doubleWeight {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {G : Jet}
    (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (pos : 2 ≤ G.natDegree)
    (small : jetDegree G ≤ 3) (hp : 0 < h) (hi : h ≤ 2619)
    {word : I → L} {s : Shape} {W : ℕ} {u : Fin 2 → ℕ}
    (nz : ∃ Q ∈ rectEvaluated Crt word s W u, Q ≠ 0)
    (common : ∀ Q ∈ rectEvaluated Crt word s W u, G ∣ Q) :
    503329 ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
  have ht := Research6966.TopSlope.lower M irr (by omega) (by omega) hp hi nz common
  have hu := Nat.mul_le_mul_left (4*h) small
  have hl := Nat.mul_le_mul_right (131070+h) (by omega : 4 ≤ 2*G.natDegree)
  omega

theorem shrunkTop (bank : P1_7.Bank) (reserve deg wt sd otherWt lo0 hi0 : ℕ)
    (ends : List ℕ) {x y : ℕ} (xy : x ≤ y) (yu : y ≤ bank.shape.U) (hc : y ≤ side bank.shape.U)
    (hr : P3_7_1.BankOK bank) (hJ : bank.shape.J < 131071 - hi0) (hU : bank.shape.U < p)
    (hloPos : 0 < lo0) (hhiMax : hi0 ≤ 2619) (hres : 2 * reserve ≤ bank.shape.B)
    (hw : WidthGuard bank 179516 lo0 reserve)
    (hcov : Cover (Check ⟨bank, reserve, deg + 1, 2, wt + otherWt, sd + 1⟩ x y) hi0 lo0 ends)
    {h : ℕ} (lo : lo0 ≤ h) (hi : h ≤ hi0)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (hcom : Common (KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179516 h reserve - 1)
        (auxBox bank.shape.U)) G)
    (jd : deg ≤ jetDegree G)
    (wd : wt ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)
    (ud : sd ≤ seedDegree G) (other : otherWt ≤ 256902) :
    (∃ H ∈ KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179516 h reserve - 1)
        (auxBox bank.shape.U), H ≠ 0) ∧
    (∀ Q₁ Q₂,
      Common (KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179516 h reserve - 1)
          (auxBox bank.shape.U)) Q₁ →
      Common (KoalaRect.rectEvaluated Crt word bank.shape (cutoffCount bank.shape 179516 h reserve - 1)
          (auxBox bank.shape.U)) Q₂ →
      IsRelPrime Q₁ Q₂ → False) := by
  obtain ⟨a, b, ha, hb, _, htri⟩ := covered hcov lo hi
  have hp : 0 < h := by omega
  have hl : h ≤ 131070 := by omega
  have hwide := HelperSource.width_at_height bank 179516 lo0 h reserve lo (by omega) hres hw
  have hnz : 0 < cutoffCount bank.shape 179516 h reserve := (Nat.zero_le _).trans_lt hwide
  let req : Request := ⟨bank, reserve, deg+1, 2, wt+otherWt, sd+1⟩
  have hm := positive req x y hp ha hb (hJ.trans_le (by omega)) (by decide : 0 < (2:ℕ)) htri
  constructor
  · exact exists_aux req x y xy yu hc hp hl Crt word hr hwide hm
  · apply HelperKnownPrime.unique_from_known hcom
    intro H otherC cop
    obtain ⟨T⟩ := HelperPhysicalModel.exists_model Crt otherC.1 otherC.2.1
    have hslopeH : H.natDegree ≤ jetDegree H := by
      have coef : (H.coeff H.natDegree).coeff H.leadingCoeff.natDegree ≠ 0 := by
        rw [coeff_natDegree, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr otherC.1.ne_zero)
      have bound := (K1_14_2_2_2_1.jetDegree_le H _).1 le_rfl _ _ coef
      omega
    have sj : 1 ≤ jetDegree H := otherC.2.1.trans_le hslopeH
    have us : 1 ≤ seedDegree H := by
      obtain ⟨j, i, hs⟩ := otherC.2.2.1
      have b := (K1_14_2_2_2_1.seedDegree_le H _).1 le_rfl j i
      omega
    let w := 131071 - h
    have wh : 256902 ≤ RawPhysicalDegree.weight w (w - 1) T.raw :=
      Oct86.linearWeight T otherC.1 otherC.2.1 hp (hi.trans hhiMax)
        (exists_aux req x y xy yu hc hp hl Crt word hr hwide hm) otherC.2.2.2
    have dg : deg + 1 ≤ jetDegree (G * H) := by
      rw [jetDegree_mul hcom.1.ne_zero otherC.1.ne_zero]; omega
    have ds : 2 ≤ (G * H).natDegree := by
      rw [natDegree_mul hcom.1.ne_zero otherC.1.ne_zero]
      have := hcom.2.1; have := otherC.2.1; omega
    have du : sd + 1 ≤ seedDegree (G * H) := by
      rw [seedDegree_mul hcom.1.ne_zero otherC.1.ne_zero]; omega
    have dw : wt + otherWt ≤ RawPhysicalDegree.weight w (w - 1) (phys.mul T).raw := by
      change _ ≤ RawPhysicalDegree.weight w (w - 1) (phys.raw * T.raw)
      rw [RawPhysicalDegree.weight_product _ _ phys.primitive.ne_zero T.primitive.ne_zero]
      exact Nat.add_le_add wd (other.trans wh)
    apply contradiction req x y xy yu hp hl Crt word (phys.mul T) (mul_ne_zero hcom.1.ne_zero otherC.1.ne_zero)
      du dg ds dw hr.moment.2 hnz hwide.le hr.nodes.le hr.moment.1 hm
    intro i W hW P inside
    apply HelperPrefix.product_power cop
    · exact RectangularHelperShift.common_power hp hW Crt word bank.shape (byAxis i x y)
        hcom.1 hcom.2.1 hcom.2.2.1 hU (fun _ mem => hcom.2.2.2 _ (sub_axis Crt word i xy hc mem)) P inside
    · exact RectangularHelperShift.common_power hp hW Crt word bank.shape (byAxis i x y)
        otherC.1 otherC.2.1 otherC.2.2.1 hU (fun _ mem => otherC.2.2.2 _ (sub_axis Crt word i xy hc mem)) P inside

end
end Oct86
