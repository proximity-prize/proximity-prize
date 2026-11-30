import ProximityPrize.SubmissionBinaryLower.NativePlaceSquareBranch6407
import ProximityPrize.SubmissionBinaryLower.ZeroP0TowerDegrees6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4K B6407Table4Common.KerD45Syzygy
open B6407ZeroP0TowerDegrees B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 1900000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field

/-- Both native Table 4B degree links, allowing a rational determinant
root with poles. The signed degree on the right side is the same degree
used in the beta exterior and node sums. -/
theorem native_beta_table4B_signed_degree_links {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (data : NativeFlatBetaData S p q r) (p0 : S.P0=0) (m21 : S.M21≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    let tbl := mkKerD45KData S p0 m21
    q.natDegree+2*S.D2.natDegree=
      5*((S.p.comp (X^2)).natDegree/2)+tbl.K1.natDegree+tbl.Lam1.natDegree ∧
    spatialDegree data.rootK+2097152=
      ((S.p.comp (X^2)).natDegree/2:ℕ)+tbl.Lam1.natDegree+tbl.M0s.natDegree := by
  let tbl := mkKerD45KData S p0 m21
  refine ⟨natDegree_q tbl q qn q2,?_⟩
  have d := data.degree_rootK_Q2 p2 q2 r2
  have f := congrArg natDegree tbl.hQ2_fac
  rw [natDegree_pow,natDegree_mul tbl.hLam1_ne tbl.hM0s_ne] at f
  have δ := natDegree_comp_X_sq S.p
  change spatialDegree data.rootK+2097152=
    ((S.p.comp (X^2)).natDegree/2:ℕ)+tbl.Lam1.natDegree+tbl.M0s.natDegree
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
