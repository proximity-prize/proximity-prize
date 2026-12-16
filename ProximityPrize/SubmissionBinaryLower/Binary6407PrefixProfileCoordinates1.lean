import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407PrefixProfileCoordinates0
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart23
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK
set_option Elab.async false
open Lean Elab Command
namespace ProximityPrize.SubmissionBinaryLower
open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

namespace B6407Table4NonK


def p0Vec (n0 n1 n2 n3 nt a0 a1 a2 a3 pDeg RDeg UPDeg M21Deg M20Deg M10Deg
    n1U n2U n3U ntU a1U a2U a3U WF : ℕ) : Fin 23 → ℚ := fun j =>
  match j.val with
  | 0 => (n0 : ℚ) / (N : ℚ) | 1 => (n1 : ℚ) / (N : ℚ)
  | 2 => (n2 : ℚ) / (N : ℚ) | 3 => (n3 : ℚ) / (N : ℚ)
  | 4 => (nt : ℚ) / (N : ℚ) | 5 => (a0 : ℚ) / (N : ℚ)
  | 6 => (a1 : ℚ) / (N : ℚ) | 7 => (a2 : ℚ) / (N : ℚ)
  | 8 => (a3 : ℚ) / (N : ℚ) | 9 => (2 * pDeg : ℚ) / (N : ℚ)
  | 10 => (RDeg : ℚ) / (N : ℚ) | 11 => (UPDeg : ℚ) / (N : ℚ)
  | 12 => (M21Deg : ℚ) / (N : ℚ) | 13 => (M20Deg : ℚ) / (N : ℚ)
  | 14 => (M10Deg : ℚ) / (N : ℚ) | 15 => (n1U : ℚ) / (N : ℚ)
  | 16 => (n2U : ℚ) / (N : ℚ) | 17 => (n3U : ℚ) / (N : ℚ)
  | 18 => (ntU : ℚ) / (N : ℚ) | 19 => (a1U : ℚ) / (N : ℚ)
  | 20 => (a2U : ℚ) / (N : ℚ) | 21 => (a3U : ℚ) / (N : ℚ)
  | _ => (WF : ℚ) / (wY : ℚ)



/-! ### Part 3: `T4ABranch.b1c1` (24 branches, `bCase ∈ 0..5`, `nv = 21`) -/

end B6407Table4NonK
end ProximityPrize.SubmissionBinaryLower
