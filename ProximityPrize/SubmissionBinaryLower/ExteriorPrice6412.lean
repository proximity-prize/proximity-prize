import ProximityPrize.SubmissionBinaryLower.Native6407Caps
namespace ProximityPrize.SubmissionBinaryLower.ExteriorPrice6412
open B6401Params
open B6407IntFarkas (CapWitness)
def checkSideP64 (d m B W_Phi DeltaMax q₀ : ℕ) (w : CapWitness) : Bool :=
  let M_W : ℕ := (4 * W_Phi) / wY
  let N_eff : ℕ := (1481948 - wY) + DeltaMax
  let tNum : ℕ := N - wY
  let tDen : ℕ := 1481948 - wY
  let psi0 : ℕ := 1 + (2 * wY - 1) * (2 * w.h0 - 1) + 2 * (w.h0 - (2 * wY + 1))
  (d == 1) && (q₀ == 1 || q₀ == 2) &&
  (2 * B * W_Phi < 2 ^ 64) &&
  ((M_W + B) * (4 * W_Phi) < 2 ^ 64) &&
  (1 ≤ w.h0) && (1 ≤ w.q_aux) && (0 < w.M0) &&
  (B ≤ 2 * m * (w.h0 + 1)) &&
  (1481948 + 4 * DeltaMax + 1 ≤ 4 * (w.h0 + 1) * wY) &&
  (4 * B ≤ w.q_aux) &&
  (M_W * (8 * N) ≤ w.q_aux * w.slack) &&
  (8 * wY * w.slack * (w.h0 + 1) ^ 2 +
    16 * wY * (1481948 - wY + 10000) * (w.h0 + 1) + (wY + 2) ^ 2 ≤
    64 * wY * w.P0 * (w.h0 + 1) ^ 2) &&
  (w.M0 + w.P0 == 1481948 - wY) &&
  (2 * N_eff ≤ w.M0 * (w.h0 + 1)) &&
  ((2 * w.h0 - 1) * tDen + tNum * psi0 ≤ w.Cd * tDen) &&
  (208984 ≤ w.Cd) &&
  (2 * N_eff * N * 6 + N * w.M0 ≤ w.Cd * w.M0) &&
  (16 * N_eff * N + N * 10000 ^ 2 ≤ w.Cd * 10000 ^ 2) &&
  (q₀ * (w.q_aux + M_W) ≤ w.Ch) &&
  (140803854282 ≤ w.Ch * (w.h0 + 1)) &&
  (q₀ * (tNum + (N - wY - 1) * tDen) ≤ w.Ch * tDen) &&
  (2 * N_eff * N * (2 * q₀ + 2) ≤ w.Ch * w.M0) &&
  (2 * N_eff * (4 * q₀ + 1) ≤ w.Ch * 10000)

def allowance (m B W D q H cap : ℕ) (c : CapWitness) : Bool :=
  if c.useP64 then
    let mb := max (4*W/1048575) (4*B)
    checkSideP64 1 m B W D q c &&
    decide ((c.Cd+mb+B+1)*H+(c.Cd+mb+B)*q*B+c.Ch*B≤cap)
  else
    let den := 1481948-1048575
    let num := 2097152-1048575
    let psi := 1+(2*1048575-1)*(2*B-1)+2*(B-(2*1048575+1))
    decide (1≤B ∧ (((2*B-1)*den+num*psi)*H+num*q*B+q*(2097152-1048575-1)*B*den ≤ cap*den))


theorem receipt1 : allowance 6000 33730 35650372299 82835450 1 1000158000 4900000000000000000 ⟨true,386,10140522178,225,315,433058,4841006824,10140658173,0,0⟩ = true := by decide +kernel
#print axioms receipt1
theorem receipt2 : allowance 6000 33730 35650372299 82835450 2 2000316000 9800000000000000000 ⟨true,386,10140522178,225,315,433058,4841006824,20281316346,0,0⟩ = true := by decide +kernel
#print axioms receipt2
end ProximityPrize.SubmissionBinaryLower.ExteriorPrice6412
