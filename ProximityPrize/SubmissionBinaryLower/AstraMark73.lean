import ProximityPrize.SubmissionBinaryLower.LightIdentity54

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap K L
set_option maxHeartbeats 700000

def Mark73 (kind : TerminalSiteKind) (s : TerminalPointNumbers) : Prop :=
  kind.lowAllowance = 0 ∧ kind.threeCredit = 0 ∧ s.secondNumerator = 0 ∧
  2*s.terminalDenominator+s.finalSource = 0 ∧ s.secondNumerator-s.firstDirection = 0 ∧
  s.determinantRoot = 1

variable {kind : TerminalSiteKind} {s : TerminalPointNumbers}

theorem Mark73.node {D : KerD45Data} {v : L} {j : I} (mark : Mark73 kind s)
    (site : TerminalSiteAt D v kind) (hv : v = jK (BinaryIRSProfile.domain j)) :
    D.k j = 2 := by
  have low := mark.1
  have three := mark.2.1
  have same (i : I) (hi : v = jK (BinaryIRSProfile.domain i)) : i = j :=
    BinaryIRSProfile.domain.injective ((jK).injective (hi.symm.trans hv))
  cases site with
  | exterior away => exact (away ⟨j,hv⟩).elim
  | high i hi two _ => exact same i hi ▸ two
  | exception i hi exc => exact same i hi ▸ exc.1
  | three => exact (by decide : (1:ℤ) ≠ 0) three |>.elim
  | one | zero => exact (by decide : (1:ℤ) ≠ 0) low |>.elim

theorem Mark73.orders (mark : Mark73 kind s) (pr : TerminalPointRows kind s) :
    s.secondNumerator = 0 ∧ s.firstDirection = 0 ∧
    s.finalSource = 0 ∧ s.terminalDenominator = 0 ∧
    s.firstCoefficient = 0 ∧ s.secondCoefficient = 0 ∧ s.crossPolynomial = 0 ∧
    s.firstCompanion = 0 ∧ s.crossOrder = 0 ∧
    s.resultantDirection = 2 ∧ s.polarOrder = s.leading ∧
    s.shiftedRoot = s.firstNumerator ∧ 0 ≤ s.leading ∧ s.leading ≤ 1 ∧
    (s.leading = 0 ↔ s.firstNumerator = 0) ∧ s.wronskianOrder = 2*s.firstNumerator := by
  obtain ⟨i,_,g,r,w,k⟩ := mark
  have dir : s.firstDirection = 0 := by omega
  have f := pr.second_factor
  have sl := pr.source_lower
  have es := pr.second_source_simple
  have cp := pr.cross_polynomial_nonneg
  have d := pr.D_eq
  have z : s.finalSource=0 ∧ s.terminalDenominator=0 ∧ s.firstCoefficient=0 ∧
      s.secondCoefficient=0 ∧ s.crossPolynomial=0 := by omega
  obtain ⟨e0,t0,f0,b0,c0⟩ := z
  have ph := pr.phi_eq
  have we := pr.w_eq
  have po := pr.polar_eq
  have sh : s.shiftedRoot = s.firstNumerator := by omega
  have pp : s.polarOrder = s.leading := by omega
  have nf := pr.first_numerator_nonneg
  have ln := pr.leading_nonneg
  have u := pr.first_factor
  have a := pr.first_source_simple
  have ml := pr.middle_lower
  have cap : s.leading ≤ 1 := by omega
  have tr := pr.root_triangle
  have tp := pr.polar_triangle
  have ts := pr.shift_triangle
  have same : s.leading = 0 ↔ s.firstNumerator = 0 := by
    clear * - k sh pp nf ln tr tp ts
    omega
  have co := pr.cross_formula
  have de := pr.det_eq
  have se := pr.S_eq
  have wr := pr.wronskian
  exact ⟨g,dir,e0,t0,f0,b0,c0,by omega,by omega,by omega,pp,sh,ln,cap,same,by omega⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
