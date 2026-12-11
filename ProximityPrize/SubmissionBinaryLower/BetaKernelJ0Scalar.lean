import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0PaletteValues
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaTowerDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6402HardFactor B6407NativePlace B6407Table4Common B6407Table4K
open B6407NativeLabelAssembly B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def j0Weight (D : KerD45Data) : ℤ := (D.W_F:ℤ)-5242874

theorem j0_middle_slack (D : KerD45Data) :
    ((D.gj 1).natDegree:ℚ)-2097152+2≤(D.W_F:ℚ)-5242874 := by
  have h := D.natDegree_gj_le 1
  have lo := D.hWF_lo
  change (D.gj 1).natDegree≤D.W_F+1-3145725 at h
  change 5242875≤D.W_F+1 at lo
  have e : (D.gj 1).natDegree+3145724≤D.W_F := by omega
  have e' : ((D.gj 1).natDegree:ℚ)+3145724≤D.W_F := by exact_mod_cast e
  linarith only [e']

theorem j0_native_tax {u₀ u₁ : I → Fld} {seed : ℕ} {f : B6402HardFactor.Model u₀ u₁ seed}
    {z : Fld} {P : Fld[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (low : LowRepresentative d) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : KerD45Syzygy d.D) (hP0 : S.P0=0) (middle : d.D.gj 1≠0) :
    let D := d.D
    27*(J0Ledger.taxDegree D:ℤ) ≤ -3974362+25*j0Weight D+42*D.n0+16*D.n1-
      16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D := by
  have budget := low_representative_odd_degree_bound d low geom S hP0 middle
  dsimp only at budget ⊢
  have maxSlack : (min 21999
      (B6401FactorBound.G_val d.D.W_F d.D.k d.D.Az-
        ((d.D.Az.filter fun i => d.D.k i=0).card:ℤ)).toNat:ℤ)≤21999 := by
    exact_mod_cast min_le_left 21999 _
  have ex : (nativeExceptionalTwoSites d.D).card=J0Ledger.exceptionalCount d.D := by
    rw [nativeExceptionalTwoSites_fibre]
    rfl
  have lower := d.D.hWF_lo
  change 5242875≤d.D.W_F+1 at lower
  have w : 5242874≤d.D.W_F := by omega
  rw [ex] at budget
  change 27*(J0Ledger.taxDegree d.D:ℤ)≤_ at budget
  simp only [show wY=1048575 by rfl,Nat.cast_ofNat] at budget
  have ne : d.D.W_F+1-5242875=d.D.W_F-5242874 := by omega
  rw [ne] at budget
  push_cast [Nat.cast_sub w] at budget
  change 27*(J0Ledger.taxDegree d.D:ℤ)≤
    _+16*(J0Ledger.finiteOneCount d.D:ℤ)+16*(J0Ledger.exceptionalCount d.D:ℤ)+20*d.D.n3 at budget
  unfold j0Weight
  linarith only [budget,maxSlack]

theorem j0_signed_degree_links {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0=0) (m21 : S.M21≠0) :
    let kd := mkKerD45KData S p0 m21
    1048576+(betaFirstDegree data:ℚ)+4*data.e.natDegree=
      5*(S.p.natDegree:ℚ)-2*S.D1.natDegree+kd.K1.natDegree+kd.Lam1.natDegree ∧
    ((D.gj 2).natDegree:ℚ)+2*(spatialDegree data.R:ℚ)=
      S.p.natDegree+kd.Lam1.natDegree+kd.M0s.natDegree-2097152 := by
  have w := native_beta_table4B_signed_degree_links data p0 m21 G.qNonzero G.pSquare G.qSquare G.rSquare
  dsimp only at w ⊢
  rw [natDegree_comp_X_sq,show 2*S.p.natDegree/2=S.p.natDegree by omega,←S.D1_natDegree] at w
  have qI : (q.natDegree:ℤ)=1048576+betaFirstDegree data+4*data.e.natDegree := data.degree_wronskian
  have qQ := congrArg (fun x : ℤ => (x:ℚ)) qI
  have qL : (q.natDegree:ℚ)+2*S.D1.natDegree=
      5*(S.p.natDegree:ℚ)+(mkKerD45KData S p0 m21).K1.natDegree+
        (mkKerD45KData S p0 m21).Lam1.natDegree := by exact_mod_cast w.1
  have rL := congrArg (fun x : ℤ => (x:ℚ)) w.2
  have rQ := congrArg (fun x : ℤ => (x:ℚ)) data.degree_rootK
  push_cast at qQ rL rQ
  constructor
  · linarith only [qQ,qL]
  · linarith only [rQ,rL]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
