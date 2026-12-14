import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Band78_ShaveS2Weighted
import ProximityPrize.SubmissionLower.Z6969Pack0641

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

/-!
# Axis-Bounded Packet Structure and Repricing (`Band78_PacketS2`)

Shared across all near-band windows `[2368, 2511]` at `A = 179613`.
Exports:
1. `PacketS2`: extends the ordinary projected packet with explicit per-axis seed bounds
   `∀ ax : Fin 2, KoalaRect.axisDegree projected ax ≤ axisCap`.
2. `reprice_packet_s2`: exact credit/cap monotonicity transfer from `(fee, oC, sC, e, v, vy)`
   to a target book `(bookFee, bOC, bSC, bDeg, bSeed, bAxis)`.
3. `axis_le_of_history_steps`: 4-line induction lifting per-stage `2 * S ≤ pairedCap j`
   bounds across `history_step_le` to `2 * S ≤ h n` whenever `h n < h 0`.
4. `seedDegree_le_two_axis`: `K1_14_4.seedDegree f ≤ axisDegree f 0 + axisDegree f 1`.
-/

namespace Koala6978.Band78.PacketS2
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent)
open _root_.Research6966
open _root_.Research6969
open _root_.Lower6960.Far6969RescueGeometry (Model Family word OnSurface)
open scoped Classical

/-- Parametric projected packet carrying per-axis seed bounds `axisDegree projected ax ≤ axisCap`
and terminal surface pass against an arbitrary envelope `terminalShape`. -/
structure Packet {u deleted} {M : Model u deleted} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (terminalShape : Shape) (fee ordinateCredit seedCredit degreeCap seedCap axisCap : ℕ) where
  paid : Finset K
  parents : Finset Surface
  projected : Equation
  project : JointProjection.Product parents projected
  geo : ∀ q ∈ parents, Parent q
  terminal : ∀ q ∈ parents, TerminalBanks.Pass Crt (word M) 179613 terminalShape q
  degree_cap : projected.natDegree ≤ degreeCap
  seed_cap : K1_14_4.seedDegree projected ≤ seedCap
  axis_cap : ∀ ax : Fin 2, KoalaRect.axisDegree projected ax ≤ axisCap
  bill : paid.card + ordinateCredit * projected.natDegree +
    seedCredit * K1_14_4.seedDegree projected ≤ fee
  cover : ∀ z ∈ Γ, z ∈ paid ∨ ∃ q ∈ parents, OnSurface F q z

/-- Exact repricing transfer for `Packet`, preserving `axis_cap` via `hAx : axisCap ≤ bAxis`. -/
def reprice {u deleted} {M : Model u deleted} {Γ : Finset K} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {terminalShape : Shape}
    {fee oC sC degCap seedCap axisCap bFee bOC bSC bDeg bSeed bAxis : ℕ}
    (P : Packet F Crt terminalShape fee oC sC degCap seedCap axisCap)
    (hDeg : degCap ≤ bDeg) (hSeed : seedCap ≤ bSeed) (hAx : axisCap ≤ bAxis)
    (hFee : fee + (bOC - oC) * degCap + (bSC - sC) * seedCap ≤ bFee) :
    Packet F Crt terminalShape bFee bOC bSC bDeg bSeed bAxis where
  paid := P.paid
  parents := P.parents
  projected := P.projected
  project := P.project
  geo := P.geo
  terminal := P.terminal
  degree_cap := P.degree_cap.trans hDeg
  seed_cap := P.seed_cap.trans hSeed
  axis_cap := fun ax => (P.axis_cap ax).trans hAx
  bill := by
    have h1 : bOC * P.projected.natDegree ≤ oC * P.projected.natDegree + (bOC - oC) * degCap := by
      have ha : bOC ≤ oC + (bOC - oC) := by omega
      have hb := Nat.mul_le_mul_right P.projected.natDegree ha
      rw [Nat.add_mul] at hb
      exact hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ P.degree_cap) _)
    have h2 : bSC * K1_14_4.seedDegree P.projected ≤
        sC * K1_14_4.seedDegree P.projected + (bSC - sC) * seedCap := by
      have ha : bSC ≤ sC + (bSC - sC) := by omega
      have hb := Nat.mul_le_mul_right (K1_14_4.seedDegree P.projected) ha
      rw [Nat.add_mul] at hb
      exact hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ P.seed_cap) _)
    have hbill := P.bill
    omega
  cover := P.cover

/-- `min (h 0) x ≤ h n` from per-step bounds `x ≤ p i` and `min (h i) (p i) ≤ h (i + 1)`. -/
theorem min_le_history_steps {n : ℕ} {h p : ℕ → ℚ} {x : ℚ}
    (hp : ∀ i < n, x ≤ p i)
    (hstep : ∀ i < n, min (h i) (p i) ≤ h (i + 1)) :
    min (h 0) x ≤ h n := by
  induction n with
  | zero => exact min_le_left _ _
  | succ k ih =>
    have hih := ih (fun i hi => hp i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hxk : min (h 0) x ≤ p k := (min_le_right _ _).trans (hp k (Nat.lt_succ_self k))
    exact (le_min hih hxk).trans (hstep k (Nat.lt_succ_self k))

/-- If `x ≤ p i` for every stage `i < n`, `min (h i) (p i) ≤ h (i + 1)`, and `h n < h 0`,
then `x ≤ h n`. Used to lift `2 * ∑ axisLength ≤ pairedCap j` across `WideShrink` stages. -/
theorem le_history_of_steps {n : ℕ} {h p : ℕ → ℚ} {x : ℚ}
    (hp : ∀ i < n, x ≤ p i)
    (hstep : ∀ i < n, min (h i) (p i) ≤ h (i + 1))
    (hdrop : h n < h 0) :
    x ≤ h n := by
  have hm := min_le_history_steps hp hstep
  by_cases hle : h 0 ≤ x
  · rw [min_eq_left hle] at hm
    exact (lt_irrefl (h n) (hdrop.trans_le hm)).elim
  · rw [min_eq_right (le_of_not_ge hle)] at hm
    exact hm

/-- Total seed degree of an equation is bounded by the sum of its two coordinate axis degrees. -/
theorem seedDegree_le_sum_axisDegree (f : Equation) :
    K1_14_4.seedDegree f ≤ KoalaRect.axisDegree f 0 + KoalaRect.axisDegree f 1 := by
  rw [K1_14_4.seedDegree_le_iff]
  intro i
  apply Finset.sup_le
  intro d hd
  change d.sum (fun _ k => k) ≤ _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have h0 : d 0 ≤ (f.coeff i).degreeOf 0 := (MvPolynomial.degreeOf_le_iff.mp le_rfl) d hd
  have h1 : d 1 ≤ (f.coeff i).degreeOf 1 := (MvPolynomial.degreeOf_le_iff.mp le_rfl) d hd
  have ha0 : (f.coeff i).degreeOf 0 ≤ KoalaRect.axisDegree f 0 :=
    (KoalaRect.axisDegree_le_iff f 0 _).mp le_rfl i
  have ha1 : (f.coeff i).degreeOf 1 ≤ KoalaRect.axisDegree f 1 :=
    (KoalaRect.axisDegree_le_iff f 1 _).mp le_rfl i
  omega

/-- Axis-sum monotonicity from `KoalaRect.axisDegree` to `2 * axisCap`. -/
theorem seedDegree_le_two_axisCap {f : Equation} {axisCap : ℕ}
    (hax : ∀ ax : Fin 2, KoalaRect.axisDegree f ax ≤ axisCap) :
    K1_14_4.seedDegree f ≤ 2 * axisCap := by
  have h := seedDegree_le_sum_axisDegree f
  have h0 := hax 0
  have h1 := hax 1
  omega

end
end Koala6978.Band78.PacketS2
