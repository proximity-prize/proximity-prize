import ProximityPrize.SubmissionBinaryLower.ProfileTowerMinors6407
import ProximityPrize.SubmissionBinaryLower.HighThreeProfile6407
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart23
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroP0TowerDegrees

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Table4Common B6407Table4K B6407Table4Common.KerD45Syzygy
open B6407ProfileTowerMinors B6407HighThreeProfile B6401Params B6407ExteriorNative
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5600
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- Exact degree link from the actual Table 4B factor of the leading-middle
Wronskian. The equality is balanced to keep spatial degrees in naturals. -/
theorem natDegree_q {D : KerD45Data} {S : KerD45Syzygy D}
    (tbl : KerD45KData S) (q : K[X]) (qn : q≠0)
    (square : q^2=(D.gj 2*D.gj 1).derivative) :
    q.natDegree+2*S.D2.natDegree=
      5*((S.p.comp (X^2)).natDegree/2)+tbl.K1.natDegree+tbl.Lam1.natDegree := by
  have e := natDegree_square_Wronskian S q qn square
  have A := congrArg natDegree tbl.hp_fac
  rw [natDegree_mul S.D2_ne_zero tbl.hp1_ne] at A
  have B := congrArg natDegree tbl.hM21_fac
  have dn := pow_ne_zero 2 S.D2_ne_zero
  have pn := pow_ne_zero 4 tbl.hp1_ne
  rw [natDegree_mul (mul_ne_zero (mul_ne_zero dn pn) tbl.hK1_ne) tbl.hLam1_ne,
    natDegree_mul (mul_ne_zero dn pn) tbl.hK1_ne,natDegree_mul dn pn,
    natDegree_pow,natDegree_pow] at B
  rw [natDegree_comp_X_sq S.p] at e ⊢
  omega

/-- Exact degree link for the terminal normalization by a degree-N locator.
This contains no truncated subtraction, even when the degree of k is zero. -/
theorem natDegree_k {D : KerD45Data} {S : KerD45Syzygy D}
    (tbl : KerD45KData S) (M k : K[X]) (Mn : M≠0) (kn : k≠0)
    (square : M^4*k^2=(S.p.comp (X^2))^2*S.Q2.comp (X^2)) :
    k.natDegree/2+M.natDegree=
        tbl.Lam1.natDegree+tbl.M0s.natDegree+(S.p.comp (X^2)).natDegree/2 ∧
      k.natDegree%2=0 := by
  have A := congrArg natDegree tbl.hQ2_fac
  rw [natDegree_pow,natDegree_mul tbl.hLam1_ne tbl.hM0s_ne] at A
  have δn : S.p.comp (X^2)≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have qn : S.Q2.comp (X^2)≠0 := fun z => S.Q2_ne_zero ((comp_X_sq_eq_zero_iff _).mp z)
  have B := congrArg natDegree square
  rw [natDegree_mul (pow_ne_zero _ Mn) (pow_ne_zero _ kn),
    natDegree_mul (pow_ne_zero _ δn) qn,natDegree_pow,natDegree_pow,natDegree_pow,
    natDegree_comp_X_sq S.p,natDegree_comp_X_sq S.Q2] at B
  rw [natDegree_comp_X_sq S.p]
  omega

theorem table4B_degree_links {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0)
    (m21 : S.M21≠0) (q M k : K[X]) (qn : q≠0) (Mn : M≠0) (kn : k≠0)
    (qSquare : q^2=(D.gj 2*D.gj 1).derivative)
    (kSquare : M^4*k^2=(S.p.comp (X^2))^2*S.Q2.comp (X^2)) :
    let tbl := mkKerD45KData S p0 m21
    q.natDegree+2*S.D2.natDegree=
      5*((S.p.comp (X^2)).natDegree/2)+tbl.K1.natDegree+tbl.Lam1.natDegree ∧
    k.natDegree/2+M.natDegree=
      tbl.Lam1.natDegree+tbl.M0s.natDegree+(S.p.comp (X^2)).natDegree/2 ∧ k.natDegree%2=0 :=
  ⟨natDegree_q (mkKerD45KData S p0 m21) q qn qSquare,
    natDegree_k (mkKerD45KData S p0 m21) M k Mn kn kSquare⟩






end ProximityPrize.SubmissionBinaryLower.B6407ZeroP0TowerDegrees
