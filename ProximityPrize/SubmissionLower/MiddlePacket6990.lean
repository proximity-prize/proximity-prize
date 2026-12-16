import ProximityPrize.SubmissionLower.Ax86
import ProximityPrize.SubmissionLower.JetClean88
import ProximityPrize.SubmissionLower.MiddleHistory6990
import ProximityPrize.SubmissionLower.Link80Marked

/-!
Terminal packet at A = 179526. The packet, projection and debits are adapted
from gunjoh001's Apache-2.0 submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e.
The marked scalar theorem is the campaign's retargeted Link80 proof.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.MiddlePacket6990
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Equation Jet Seeds graphEval atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient SeedField toJet)
open K1_14_2_2 (Active dual FixedPart mass)
open K1_14_3 (Surface Parent ProjectedProduct)
open Koala6978.ShaveS2Core
  (AxisQuotient axisLength axisRowMap projected_axisDegree_le axisDegree_le_seedDegree
   coeffP_pos_eq priceS2 priceS2Axis marked_debit_s2_bound)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 pricesS2_spec)
open Lower6960.Far6978RescueGeometry (Model Family word OnMark OnSurface)
open Research6969.JointLedger (Book)
open WideRows6990 (Rows Initial shape movingShape helperIndex copies helperShape)
open WideData (Ext terminalShape)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}

theorem final_geometry (ini : Initial R) {J : Ideal Ambient} (mem : J ∈ ini.final) :
    Active J ∧ dual J ∧ J.height = 2 ∧ R.Clean J :=
  ini.parent_geom J (mem_filter.mp (mem_filter.mp mem).1).1

theorem final_axis_pass (ini : Initial R) {J : Ideal Ambient} (mem : J ∈ ini.final) (k : Fin 2) :
    R.AxPass k J := by
  have tests := (mem_filter.mp (mem_filter.mp mem).1).2
  exact (tests 24 (by decide) (by decide)).2.2 rfl k

private theorem free_axis (k : Fin 2) :
    (axisRowMap k (R.free (.inr k))).degreeOf 0 ≤ 14924 := by
  have b := R.free_axis (.inr k) k
  simpa [WideFree6990.axBox,WideFree6990.sideA,WideFree6990.sideB,WideData.axisOf,
    WideData.sideA,WideData.sideB,Oct86.byAxis] using b

theorem final_axis_finite (ini : Initial R) (k : Fin 2) :
    ∀ J ∈ ini.final, Module.Finite SeedField (AxisQuotient k J) := by
  let i : Ext := .inr k
  let slot := R.slot (helperIndex i)
  let Q : Jet := R.moving i
  let B : FixedPart Q (movingShape i) :=
    Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ slot.helper_ne) (slot.moving_caps i))
  have limit := Axis82.axisCap86 k (shape i) (movingShape i) 29848
    (8 * Oct86.side (helperShape 4).U) 225
    (R.free i) Q (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    (slot.free_ne i) (pow_ne_zero _ slot.helper_ne) (slot.free_caps i) (slot.moving_caps i)
    (free_axis k) (by
      have h := Koala6978.ShaveS2Weighted.axisRowMap_deg0_pow (R.helper_fit 4 k).1 4
      have hc : copies i = 4 := by fin_cases k <;> decide
      change (axisRowMap k (R.helper 4 ^ copies i)).degreeOf 0 ≤ _
      rw [hc]
      exact h.trans (by decide)) (slot.no_moving i) (R.fixedFree i) B ini.final
    (fun J mem => (final_geometry ini mem).2.1) (by
      intro J mem
      have geom := final_geometry ini mem
      have pass := (final_axis_pass ini mem k).1
      exact ⟨geom.1,pass.2.2,geom.2.2.2.1 i,
        JetClean88.clean geom.2.1 (pow_ne_zero _ slot.helper_ne) B,pass.1,pass.2.1⟩)
    226 1 226 (by decide +kernel)
  exact limit.1

theorem final_axis_bound (ini : Initial R) (k : Fin 2) :
    (∑ J ∈ ini.final, axisLength k J) ≤ TerminalReceipt6990.axisCap :=
  R.axis_limit k (R.fixedFree (.inr k))
    (fun J mem => ⟨(final_geometry ini mem).1,(final_geometry ini mem).2.1⟩)
    (fun _ mem => (final_geometry ini mem).2.2.2.1 (.inr k))
    (fun _ mem => (final_axis_pass ini mem k).2.2.1)
    (fun _ mem => (final_axis_pass ini mem k).1.1)
    (fun _ mem => (final_axis_pass ini mem k).2.1)

structure Packet (F : Family M Γ) (Crt : CRTLift D) (b : Book) (degreeCap axisCap : ℕ) where
  paid : Finset K
  parents : Finset Surface
  projected : Equation
  project : Research6969.JointProjection.Product parents projected
  geo : ∀ q ∈ parents, Parent q
  terminal : ∀ q ∈ parents, Research6966.TerminalBanks.Pass Crt (word M) 179526 terminalShape q
  degree_cap : projected.natDegree ≤ degreeCap
  seed_cap : K1_14_4.seedDegree projected ≤ b.seedMass
  axis_cap : ∀ k, KoalaRect.axisDegree projected k ≤ axisCap
  invoice : paid.card + b.ordinateCredit * projected.natDegree +
    b.seedCredit * K1_14_4.seedDegree projected ≤ b.fee
  cover : ∀ z ∈ Γ, z ∈ paid ∨ ∃ q ∈ parents, OnSurface F q z

/-- All geometry in the packet is produced by the surviving ideals.
The hypotheses are invoices and aggregate mass limits on the actual survivors. -/
theorem build (ini : Initial R) (paid : Finset K) (b : Book) {degreeCap axisCap : ℕ}
    (cover : ∀ z ∈ Γ, z ∈ paid ∨ ∃ J ∈ ini.final, OnMark F J z)
    (invoice : paid.card + b.ordinateCredit * mass ini.final 0 + b.seedCredit * mass ini.final 1 ≤ b.fee)
    (degree : mass ini.final 0 ≤ degreeCap)
    (seed : 2*axisCap ≤ b.seedMass)
    (axes : ∀ k, (∑ J ∈ ini.final, axisLength k J) ≤ axisCap) :
    Nonempty (Packet F Crt b degreeCap axisCap) := by
  obtain ⟨S,geom,src,marks⟩ := ini.terminal_surfaces
  obtain ⟨P,hP⟩ := Research6969.JointProjection.exists_product S (fun q hq => (geom q hq).1)
  obtain ⟨dg,sd⟩ := Research6969.JointProjection.measures hP ini.final
    (fun J mem => (final_geometry ini mem).1) src
  have ax (k : Fin 2) : KoalaRect.axisDegree P k ≤ axisCap := by
    rcases hP with project | ⟨_,rfl⟩
    · exact (projected_axisDegree_le k project ini.final (final_axis_finite ini k) src).trans (axes k)
    · rw [KoalaRect.axisDegree_le_iff]
      intro j
      cases j with
      | zero => simp [Polynomial.coeff_one_zero]
      | succ j => simp [Polynomial.coeff_one]
  have total := (Koala6978.Band78.PacketS2.seedDegree_le_two_axisCap ax).trans seed
  refine ⟨⟨paid,S,P,hP,fun q hq => (geom q hq).1,fun q hq => (geom q hq).2,
    dg.trans degree,total,ax,?_,?_⟩⟩
  · exact (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ dg) _)
      (Nat.mul_le_mul_left _ sd)).trans invoice
  · intro z hz
    exact (cover z hz).imp_right (marks z)

/-- The near marked tariff has the same coefficients at agreement 179526. -/
theorem marked_count {T : Finset K} (sub : T ⊆ Γ) (hi : M.overhead.toNat ≤ 2619)
    (P : Equation) (prim : P.IsPrimitive) (sep : (P.map (algebraMap Seeds SeedField)).Separable)
    (small : P.natDegree < 64) (char : (2*P.natDegree-1)*K1_14_4.seedDegree P < p)
    (roots : ∀ z ∈ T, (P.map (graphEval (M.label z))).eval (atX (F.scalar z)) = 0) :
    T.card ≤ priceS2 P.natDegree (K1_14_4.seedDegree P) (KoalaRect.axisDegree P 1) := by
  by_cases zero : P.natDegree = 0
  · have unit := Research6969.JointOwnership.zero_grade_unit prim zero
    have empty : T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact ((unit.map (Polynomial.mapRingHom (graphEval (M.label z)))).map
        (Polynomial.evalRingHom (atX (F.scalar z)))).ne_zero (roots z hz)
    simp [empty]
  · let v := K1_14_4.seedDegree P
    let y := KoalaRect.axisDegree P 1
    have x := axisDegree_le_seedDegree P 0
    have cnt := Research6969.NearMarked.count64_80 F sub (hi.trans (by decide))
      (Nat.pos_of_ne_zero zero) sep (max 3 P.natDegree) v v y (le_max_left ..)
      (max_lt (by decide) small) (le_max_right ..) ((K1_14_4.seedDegree_le_iff ..).mp le_rfl)
      x le_rfl ((Nat.mul_le_mul_left _ x).trans_lt char) roots
    rw [priceS2,priceS2Axis,if_neg zero,coeffP_pos_eq zero]
    exact cnt.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_right _ _)) _)

theorem count_small {b : Book} {degreeCap axisCap target eMax : ℕ}
    (packet : Packet F Crt b degreeCap axisCap)
    (hi : M.overhead.toNat ≤ 2619)
    (prices : pricesS2 target b axisCap eMax = true) (hs : eMax < 64)
    (char : (2*eMax-1)*b.seedMass < p) (tiny : packet.projected.natDegree ≤ eMax) :
    Γ.card ≤ target := by
  have price := pricesS2_spec prices packet.projected.natDegree tiny
  rcases packet.project with project | ⟨empty,one⟩
  · let rest := Γ \ packet.paid
    have roots : ∀ z ∈ rest, (packet.projected.map (graphEval (M.label z))).eval (atX (F.scalar z)) = 0 := by
      intro z hz
      obtain ⟨q,hq,on⟩ := (packet.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
      have zero := on (Polynomial.C packet.projected) (project.vanishes q hq)
      simpa [K1_14.jetAt, Polynomial.eval₂_C, Polynomial.eval_map] using zero
    have ch := (Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 tiny) 1)
        packet.seed_cap).trans_lt char
    have cnt := marked_count (F := F) (sdiff_subset : rest ⊆ Γ) hi packet.projected
      project.primitive project.separable (tiny.trans_lt hs) ch roots
    have cov : Γ.card ≤ packet.paid.card + priceS2 packet.projected.natDegree
        (K1_14_4.seedDegree packet.projected) (KoalaRect.axisDegree packet.projected 1) := by
      have hf : Γ.card ≤ packet.paid.card + rest.card := by
        rw [Nat.add_comm]
        exact card_le_card_sdiff_add_card
      exact hf.trans (Nat.add_le_add_left cnt _)
    have cost := marked_debit_s2_bound cov packet.invoice
      (axisDegree_le_seedDegree packet.projected 1) packet.seed_cap (packet.axis_cap 1)
    omega
  · have sub : Γ ⊆ packet.paid := fun z hz => (packet.cover z hz).resolve_right
      (fun ⟨q,hq,_⟩ => by simpa only [empty,notMem_empty] using hq)
    have h0 : packet.projected.natDegree = 0 := by rw [one,natDegree_one]
    have card := card_le_card sub
    have bill := packet.invoice
    rw [h0] at price bill
    simp only [Koala6978.ShaveS2Core.markedDebitS2,ite_true,Nat.mul_zero,add_zero] at price bill
    omega

#print axioms final_axis_finite
#print axioms final_axis_bound
#print axioms build
#print axioms count_small

end
end Koala6978.Band78A1.MiddlePacket6990
