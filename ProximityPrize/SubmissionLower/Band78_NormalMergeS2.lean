import ProximityPrize.SubmissionLower.Band78_PacketS2
import ProximityPrize.SubmissionLower.Band78_RescueCore

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

/-!
# Axis-Aware Packet Merger for `NormalPiece` (`Band78_NormalMergeS2`)

Combines any main prefix output `(paidMain, SMain, JMain)` carrying per-axis length bounds
`∑ J ∈ JMain, axisLength ax J ≤ widCap / 2` with any `Band78.RescueCore.NormalPiece F Crt env T fP eP vP`
into a `Band78.PacketS2.Packet F Crt env (prefixCap + fP + oC * eP + sC * vP) oC sC (degCap + eP) (widCap + vP) (widCap / 2 + vP)`.
-/

namespace Koala6978.Band78.NormalMergeS2
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet SeedField)
open K1_14_2_2 (Active mass sum_union_le sectionDegree)
open K1_14_3 (Surface Parent)
open _root_.Research6966
open _root_.Research6969
open _root_.Lower6960.Far6969RescueGeometry (Model Family word OnSurface)
open Koala6978.ShaveS2Core (AxisQuotient axisLength)
open Koala6978.ShaveS2Weighted (projected_product_axisDegree_union)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.RescueCore (NormalPiece)
open scoped Classical BigOperators

/-- Merge a main prefix output with a `NormalPiece` covering `T` into a `Band78.PacketS2.Packet`. -/
theorem merge_packet_s2 {u del} {M : Model u del} {Γ T : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) {env : Shape}
    {prefixCap oC sC degCap widCap fP eP vP : ℕ}
    (paidMain : Finset K) (SMain : Finset Surface) (JMain : Finset (Ideal Ambient))
    (hbill : paidMain.card + oC * mass JMain 0 + sC * mass JMain 1 ≤ prefixCap)
    (hactMain : ∀ J ∈ JMain, Active J)
    (hm0Main : mass JMain 0 ≤ degCap)
    (haxMain : ∀ ax : Fin 2,
      (∀ J ∈ JMain, Module.Finite SeedField (AxisQuotient ax J)) ∧
      ∑ J ∈ JMain, axisLength ax J ≤ widCap / 2)
    (hgeoMain : ∀ q ∈ SMain, Parent q)
    (htermMain : ∀ q ∈ SMain, TerminalBanks.Pass Crt (word M) 179516 env q)
    (horgMain : ∀ q ∈ SMain, ∃ J ∈ JMain, q.asIdeal = J.comap toJet)
    (hcovMain : ∀ z ∈ Γ, z ∉ T → z ∈ paidMain ∨ ∃ q ∈ SMain, OnSurface F q z)
    (P : NormalPiece F Crt env T fP eP vP) :
    Nonempty (Packet F Crt env (prefixCap + fP + oC * eP + sC * vP) oC sC
      (degCap + eP) (widCap + vP) (widCap / 2 + vP)) := by
  let parents := SMain ∪ P.surfaces
  let src := JMain ∪ P.src
  have hgeo : ∀ q ∈ parents, Parent q := fun q hq =>
    (mem_union.mp hq).elim (hgeoMain q) (P.geo q)
  obtain ⟨projected, proj⟩ := JointProjection.exists_product parents hgeo
  have hact : ∀ J ∈ src, Active J := fun J hJ =>
    (mem_union.mp hJ).elim (hactMain J) (P.active J)
  have horg : ∀ q ∈ parents, ∃ J ∈ src, q.asIdeal = J.comap toJet := fun q hq =>
    (mem_union.mp hq).elim
      (fun h => let ⟨J, hJ, ho⟩ := horgMain q h; ⟨J, mem_union_left _ hJ, ho⟩)
      (fun h => let ⟨J, hJ, ho⟩ := P.origin q h; ⟨J, mem_union_right _ hJ, ho⟩)
  obtain ⟨hdeg, hseed⟩ := JointProjection.measures proj src hact horg
  have hm0 : mass src 0 ≤ mass JMain 0 + eP :=
    (sum_union_le (fun I => sectionDegree I 0) JMain P.src).trans (Nat.add_le_add_left P.mass0 _)
  have hm1 : mass src 1 ≤ mass JMain 1 + vP :=
    (sum_union_le (fun I => sectionDegree I 1) JMain P.src).trans (Nat.add_le_add_left P.mass1 _)
  have hpaid : (paidMain ∪ P.paid).card ≤ paidMain.card + fP :=
    (card_union_le _ _).trans (Nat.add_le_add_left P.paid_le _)
  have hdeg_le : projected.natDegree ≤ mass JMain 0 + eP := hdeg.trans hm0
  have hseed_le : K1_14_4.seedDegree projected ≤ mass JMain 1 + vP := hseed.trans hm1
  have hax : ∀ ax : Fin 2, KoalaRect.axisDegree projected ax ≤ widCap / 2 + vP := fun ax => by
    rcases proj with proj' | ⟨_, rfl⟩
    · exact (projected_product_axisDegree_union ax proj' hgeoMain P.geo JMain P.src
        (haxMain ax).1 horgMain P.active P.origin).trans (Nat.add_le_add (haxMain ax).2 P.mass1)
    · have h1 : KoalaRect.axisDegree (1 : Equation) ax = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [KoalaRect.axisDegree_le_iff]
        intro i
        cases i with
        | zero => simp [Polynomial.coeff_one_zero]
        | succ i => simp [Polynomial.coeff_one]
      omega
  have hseed_cap : K1_14_4.seedDegree projected ≤ widCap + vP := by
    obtain ⟨A, ga⟩ := JointProjection.exists_product SMain hgeoMain
    obtain ⟨B, gb⟩ := JointProjection.exists_product P.surfaces P.geo
    have capB := (JointProjection.measures gb P.src P.active P.origin).2.trans P.mass1
    have capA : K1_14_4.seedDegree A ≤ widCap := by
      rcases ga with ga | ⟨_,rfl⟩
      · have hb (ax : Fin 2) : KoalaRect.axisDegree A ax ≤ widCap / 2 :=
          (Koala6978.ShaveS2Core.projected_axisDegree_le ax ga JMain (haxMain ax).1 horgMain).trans
            (haxMain ax).2
        have := Band78.PacketS2.seedDegree_le_sum_axisDegree A
        have := hb 0
        have := hb 1
        omega
      · simp [K1_14_4.seedDegree]
    rcases proj with pr | ⟨_,rfl⟩
    · have hdiv : projected ∣ A * B := by
        apply Research6966.NativeOrdinateMass.divides_of_member pr
        intro q hq
        rw [Polynomial.C_mul]
        rcases mem_union.mp hq with hq | hq
        · apply q.asIdeal.mul_mem_right
          rcases ga with ga | ⟨rfl,_⟩
          · exact ga.vanishes q hq
          · simp at hq
        · apply q.asIdeal.mul_mem_left
          rcases gb with gb | ⟨e,_⟩
          · exact gb.vanishes q hq
          · simp [e] at hq
      have an : A ≠ 0 := ga.elim (fun h => h.primitive.ne_zero) (by rintro ⟨_,rfl⟩;exact one_ne_zero)
      have bn : B ≠ 0 := gb.elim (fun h => h.primitive.ne_zero) (by rintro ⟨_,rfl⟩;exact one_ne_zero)
      have bound : K1_14_4.seedDegree projected ≤ K1_14_4.seedDegree (A * B) := by
        obtain ⟨C, eq⟩ := hdiv
        have nz := mul_ne_zero an bn
        rw [eq] at nz ⊢
        rw [K1_14_4.seedDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
        exact Nat.le_add_right _ _
      rw [K1_14_4.seedDegree_mul an bn] at bound
      exact bound.trans (Nat.add_le_add capA capB)
    · simp [K1_14_4.seedDegree]
  refine ⟨⟨paidMain ∪ P.paid, parents, projected, proj, hgeo, ?_,
    hdeg_le.trans (Nat.add_le_add_right hm0Main eP),
    hseed_cap, hax, ?_, ?_⟩⟩
  · intro q hq
    exact (mem_union.mp hq).elim (htermMain q) (P.terminal q)
  · have hmul0 : oC * projected.natDegree ≤ oC * mass JMain 0 + oC * eP := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left oC hdeg_le
    have hmul1 : sC * K1_14_4.seedDegree projected ≤ sC * mass JMain 1 + sC * vP := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left sC hseed_le
    omega
  · intro z hz
    by_cases hT : z ∈ T
    · exact (P.cover z hT).elim (fun hp => Or.inl (mem_union_right _ hp))
        (fun ⟨q, hq, hon⟩ => Or.inr ⟨q, mem_union_right _ hq, hon⟩)
    · exact (hcovMain z hz hT).elim (fun hp => Or.inl (mem_union_left _ hp))
        (fun ⟨q, hq, hon⟩ => Or.inr ⟨q, mem_union_left _ hq, hon⟩)

end
end Koala6978.Band78.NormalMergeS2
