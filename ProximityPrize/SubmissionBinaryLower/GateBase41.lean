import ProximityPrize.SubmissionBinaryLower.MixedTotalRegularCapture6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.Native6407Caps
import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallBudget6407
import ProximityPrize.SubmissionBinaryLower.GateOrdinaryLabels6407
import ProximityPrize.SubmissionBinaryLower.H16TotalProfiles6407

/-!
# 64.42 quartic gates
The first certificate gives a coarse bound on t and p. The second uses
a regular-site miss budget for the middle range. The derivative includes a separate credit for triple sites.
The last certificate restricts t+2p to 454899.
The short-window certificate keeps the double cost of zero-order sites.
Adapted from the public 64.36 proof.
-/

namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-! ### Part 1: Self-Contained `64.42` P64 Allowance Checker (`A = 1479542`) -/

def A6430 : ℕ := 1479542

/-- All 22+ `hybrid_p64_card_le` side conditions specialized to `A = 1,479,542`
and `Ch_light ≤ 300,000,000,000`. -/
def checkSideP64_6430 (d m B W_Phi DeltaMax q₀ : ℕ) (w : CapWitness) : Bool :=
  let M_W : ℕ := (4 * W_Phi) / wY
  let N_eff : ℕ := (A6430 - wY) + DeltaMax
  let tNum : ℕ := N - wY
  let tDen : ℕ := A6430 - wY
  let psi0 : ℕ := 1 + (2 * wY - 1) * (2 * w.h0 - 1) + 2 * (w.h0 - (2 * wY + 1))
  (d == 1) && (q₀ == 1 || q₀ == 2) &&
  (2 * B * W_Phi < 2 ^ 64) &&
  ((M_W + B) * (4 * W_Phi) < 2 ^ 64) &&
  (1 ≤ w.h0) && (1 ≤ w.q_aux) && (0 < w.M0) &&
  (B ≤ 2 * m * (w.h0 + 1)) &&
  (A6430 + 4 * DeltaMax + 1 ≤ 4 * (w.h0 + 1) * wY) &&
  (4 * B ≤ w.q_aux) &&
  (M_W * (8 * N) ≤ w.q_aux * w.slack) &&
  (8 * wY * w.slack * (w.h0 + 1) ^ 2 +
    16 * wY * (A6430 - wY + 10000) * (w.h0 + 1) + (wY + 2) ^ 2 ≤
    64 * wY * w.P0 * (w.h0 + 1) ^ 2) &&
  (w.M0 + w.P0 == A6430 - wY) &&
  (2 * N_eff ≤ w.M0 * (w.h0 + 1)) &&
  ((2 * w.h0 - 1) * tDen + tNum * psi0 ≤ w.Cd * tDen) &&
  (208984 ≤ w.Cd) &&
  (2 * N_eff * N * 6 + N * w.M0 ≤ w.Cd * w.M0) &&
  (16 * N_eff * N + N * 10000 ^ 2 ≤ w.Cd * 10000 ^ 2) &&
  (q₀ * (w.q_aux + M_W) ≤ w.Ch) &&
  (300000000000 ≤ w.Ch * (w.h0 + 1)) &&
  (q₀ * (tNum + (N - wY - 1) * tDen) ≤ w.Ch * tDen) &&
  (2 * N_eff * N * (2 * q₀ + 2) ≤ w.Ch * w.M0) &&
  (2 * N_eff * (4 * q₀ + 1) ≤ w.Ch * 10000)

def allowance6430 (m B W D q H cap : ℕ) (c : CapWitness) : Bool :=
  if c.useP64 then
    let mb := max (4 * W / 1048575) (4 * B)
    checkSideP64_6430 1 m B W D q c &&
    decide ((c.Cd + mb + B + 1) * H + (c.Cd + mb + B) * q * B + c.Ch * B ≤ cap)
  else
    let den := A6430 - 1048575
    let num := 2097152 - 1048575
    let psi := 1 + (2 * 1048575 - 1) * (2 * B - 1) + 2 * (B - (2 * 1048575 + 1))
    decide (1 ≤ B ∧ (((2 * B - 1) * den + num * psi) * H + num * q * B +
      q * (2097152 - 1048575 - 1) * B * den ≤ cap * den))

def coarse42Witness (q : ℕ) : CapWitness :=
  ⟨true,255,7146534776,120,446,430521,3218896403,(if q=1 then 7146585892 else 14293171784),0,0⟩

def regular42Witness (q : ℕ) : CapWitness :=
  ⟨true,646,20877987021,120,186,430781,8138177072,(if q=1 then 20878136352 else 41756272704),0,0⟩

def fourth42Witness (q : ℕ) : CapWitness :=
  ⟨true,411,10089817703,120,283,430684,5181001678,(if q=1 then 10089889871 else 20179779742),0,0⟩

def short42Witness (q : ℕ) : CapWitness :=
  ⟨true,1031,23450493475,120,122,430845,12980357942,(if q=1 then 23450661206 else 46901322412),0,0⟩

def peak42Witness (q : ℕ) : CapWitness :=
  ⟨true,218,16787422140,120,519,430448,2749389288,(if q=1 then 16787542213 else 33575084426),0,0⟩

def plane42Witness (q : ℕ) : CapWitness :=
  ⟨true,402,12712795614,120,289,430678,5061870430,(if q=1 then 12712886543 else 25425773086),0,0⟩

theorem moments_eq_affineMoments (w s n : ℕ) :
    moments w s n =
      (affineMoments w s n n 0, affineMoments w s n n 1,
        affineMoments w s n n 3, affineMoments w s n n 4) := by
  have hterm : ∀ d ∈ Finset.range n,
      momentsAt w s d =
        (affineMomentAt w s n d 0, affineMomentAt w s n d 1,
          affineMomentAt w s n d 3, affineMomentAt w s n d 4) := by
    intro d hd
    have hlt : d < n := Finset.mem_range.mp hd
    have hcut : cut n d = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    have hdw : diagonalWidth s n d = gradeCount s d := by
      simp [diagonalWidth, gradeCount, hcut]
    have hch : diagonalChargeSum w s n d = gradeCharge w s d := by
      simp [diagonalChargeSum, diagonalIndexSum, gradeCharge, hcut, hdw, gradeCount,
        Nat.mul_comm]
    simp [momentsAt, affineMomentAt, hdw, hch]
  have h1 : (moments w s n).1 = affineMoments w s n n 0 := by
    unfold moments affineMoments
    change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h2 : (moments w s n).2.1 = affineMoments w s n n 1 := by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
      (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h3 : (moments w s n).2.2.1 = affineMoments w s n n 3 := by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h4 : (moments w s n).2.2.2 = affineMoments w s n n 4 := by
    unfold moments affineMoments
    change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  ext <;> assumption

theorem charge_gap_identity {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (kcap : ∀ i, f.k i ≤ 3) (Az : Finset I) :
    (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (B6402ResidualGap.charge (f.k i) : ℤ)) =
      G_val f.WF f.k Az := by
  have hterm (i : I) : (B6402ResidualGap.charge (f.k i) : ℤ) =
      (if f.k i = 0 then (-1 : ℤ) else 0) + (if f.k i = 1 then 1 else 0) +
      (if f.k i = 2 then 3 else 0) + (if 3 ≤ f.k i then 5 else 0) := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [B6402ResidualGap.charge]
  have hsum : (∑ i ∈ Az, (B6402ResidualGap.charge (f.k i) : ℤ)) =
      -((Az.filter fun i => f.k i = 0).card : ℤ) + ((Az.filter fun i => f.k i = 1).card : ℤ) +
      3 * ((Az.filter fun i => f.k i = 2).card : ℤ) + 5 * ((Az.filter fun i => 3 ≤ f.k i).card : ℤ) := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    ring
  unfold G_val
  rw [hsum]
  push_cast
  rw [show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide]
  ring

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
