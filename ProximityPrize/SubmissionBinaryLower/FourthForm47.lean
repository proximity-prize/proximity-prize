import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearDivisibility6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceFourth6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407ExteriorNative B6407ExteriorHasse B6407Table4Common.KerD45Data
open B6407Table4Common.KerD45Syzygy
open B6407HasseEliminant B6407TerminalResultant B6401Params B6407P0Profile
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X


def FourthRow47 (D : KerD45Data) : Prop :=
  277832*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2411625*(D.n0:ℤ)+1205709*(D.n1:ℤ)-
     1110330*(D.n3:ℤ)-75537*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)

def FourthGate47 {D : KerD45Data} (S : KerD45Syzygy D) : Prop :=
  ∃ κ : K[X], κ.natDegree≤0 ∧ hasseDeriv 2 Ndom=κ*Ndom.derivative ∧
    op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0

def FourthSquare47 (D : KerD45Data) : Prop :=
  C (Ndom.coeff 1)*(D.gj 2*D.gj 1)=Ndom*(D.gj 2*D.gj 1).derivative

/-- Only the nonsquare nonzero branch can require collective analysis. -/
def FourthForm47 (D : KerD45Data) : Prop :=
  ∀ S : KerD45Syzygy D, FourthGate47 S ∨ (S.P0≠0 ∧ ¬ FourthSquare47 D ∧ D.gj 1≠0 ∧ ¬ FourthGate47 S)

theorem fourth_gate47 {D : KerD45Data} (S : KerD45Syzygy D)
    (gate : FourthForm47 D) (special : S.P0=0 ∨ FourthSquare47 D) :
    FourthGate47 S := by
  rcases gate S with h|⟨pn,ns,_⟩
  · exact h
  · exact False.elim (special.elim pn ns)

theorem native_fourth_normal_form_of_47 {D : KerD45Data} (S : KerD45Syzygy D)
    (gate : FourthForm47 D) (special : S.P0=0 ∨ FourthSquare47 D) :
    ∃ R T : E, (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom)^3 * R^4 + (planeMap Ndom)^4 * T^4 := by
  obtain ⟨κ,kd,mh,kill⟩ := fourth_gate47 S gate special
  exact native_fourth_normal_form_of_hasse_gate S κ kd mh kill

def FourthPrice47 {D : KerD45Data} (S : KerD45Syzygy D) : Prop :=
  (∃ R T : E, (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom)^3 * R^4 + (planeMap Ndom)^4 * T^4) ∨ FourthRow47 D

theorem fourth_price47 {D : KerD45Data} (S : KerD45Syzygy D)
    (gate : FourthGate47 S) : FourthPrice47 S := by
  obtain ⟨κ,kd,mh,kill⟩ := gate
  exact Or.inl (native_fourth_normal_form_of_hasse_gate S κ kd mh kill)

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
