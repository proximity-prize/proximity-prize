import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalData6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5900

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T} {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem TerminalData.det_ne (d : TerminalData A B r) :
    nativeDeterminantValue p q r≠0 :=
  d.det.symm ▸ pow_ne_zero _ d.root_ne

theorem TerminalData.S_ne (d : TerminalData A B r) : d.S≠0 := mul_ne_zero d.det_ne d.direction_ne

theorem TerminalData.direction_degrees (d : TerminalData A B r) (bn : D.gj 1≠0)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774) :
    let k := spatialDegree (nativeDeterminantValue p q r)
    let fo := spatialDegree (rationalOdd A.layer.next)
    let d₂ := spatialDegree B.next
    spatialDegree d.S=k+spatialDegree d.direction ∧
      2*spatialDegree d.S=2*k+2*spatialDegree R-1048576-fo+d₂ := by
  let k := nativeDeterminantValue p q r
  let z := planeMap (A.secondG B)
  have zN := nz _ d.secondG_ne
  have gDegree := (A.second_G_degree B bn width).2
  have rDegree := congrArg spatialDegree d.R_eq
  rw [spatialDegree_mul zN d.direction_ne,spatialDegree_algebraMap,gDegree] at rDegree
  have foEq := congrArg spatialDegree B.odd_eq
  have dN := nz _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dN),spatialDegree_pow dN,spatialDegree_algebraMap] at foEq
  have Sdeg : spatialDegree d.S=spatialDegree k+spatialDegree d.direction :=
    spatialDegree_mul d.det_ne d.direction_ne
  refine ⟨Sdeg,?_⟩
  rw [Sdeg]
  push_cast at rDegree foEq
  change 2*(spatialDegree k+spatialDegree d.direction)=
    2*spatialDegree k+2*spatialDegree R-1048576-spatialDegree (rationalOdd A.layer.next)+spatialDegree B.next
  linarith only [rDegree,foEq]

/-- Exact signed infinity degrees of the actual terminal determinant,
denominator factor and shifted resultant. -/
theorem TerminalData.signed_degree_rows (d : TerminalData A B r) (bn : D.gj 1≠0) (qn : q≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774) :
    let k := spatialDegree (nativeDeterminantValue p q r)
    let e := spatialDegree (planeMap q*nativeShiftedQuotient s q r)
    let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
    let d₁ := spatialDegree A.layer.next
    let d₂ := spatialDegree B.next
    let dp := spatialDegree A.P
    e=1048576+φ+d₁+dp-d₂+2*spatialDegree d.S-2*k ∧
      2*spatialDegree (A.terminalD B)=dp+d₂ ∧
      k=2*spatialDegree A.terminalK := by
  let W := planeMap (A.cross B)
  let g := planeMap (C A.gamma)
  let pG := planeMap A.G
  let E₀ := planeMap q*nativeShiftedQuotient s q r
  let k := nativeDeterminantValue p q r
  have Wn := nz _ d.cross_ne
  have gn := nz _ (C_ne_zero.mpr A.gamma_ne)
  have qN := nz _ qn
  have qeq : planeMap q=A.layer.next*pG^2 := A.layer.wronskian
  have Gn : pG≠0 := fun z => qN (by rw [qeq,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  have phiN : A.phi≠0 := d.phi_eq.symm ▸ mul_ne_zero (mul_ne_zero gn Wn) d.direction_ne
  have pdeg := congrArg spatialDegree (A.cross_eq B)
  change spatialDegree A.P=spatialDegree (B.next*W^2) at pdeg
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ Wn),spatialDegree_pow Wn] at pdeg
  have gdeg : spatialDegree g=0 := by dsimp only [g]; rw [spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
  have pGdeg : spatialDegree pG=524288+(A.layer.den.natDegree:ℤ) := by
    dsimp only [pG]
    rw [spatialDegree_algebraMap,A.G_degree bn qn q2 width]
    push_cast
    ring
  have phideg := congrArg spatialDegree d.phi_eq
  change spatialDegree A.phi=spatialDegree (g*W*d.direction) at phideg
  rw [spatialDegree_mul (mul_ne_zero gn Wn) d.direction_ne,spatialDegree_mul gn Wn,gdeg,zero_add] at phideg
  have edeg := congrArg spatialDegree d.E_eq
  change spatialDegree E₀=spatialDegree ((A.layer.next*pG*A.phi)^2) at edeg
  rw [spatialDegree_pow (mul_ne_zero (mul_ne_zero A.layer.next_ne Gn) phiN),
    spatialDegree_mul (mul_ne_zero A.layer.next_ne Gn) phiN,spatialDegree_mul A.layer.next_ne Gn,pGdeg] at edeg
  have odddeg := congrArg spatialDegree A.layer.odd_eq
  have yn := nz _ A.layer.den_ne
  rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero _ yn),spatialDegree_pow yn,spatialDegree_algebraMap] at odddeg
  have kdeg := congrArg spatialDegree d.det
  rw [spatialDegree_pow d.root_ne] at kdeg
  have Ddeg : spatialDegree (A.terminalD B)=spatialDegree B.next+spatialDegree W := by
    unfold terminalD terminalCross
    rw [spatialDegree_mul B.next_ne (mul_ne_zero gn Wn),spatialDegree_mul gn Wn,gdeg,zero_add]
  have Sdeg : spatialDegree d.S=spatialDegree k+spatialDegree d.direction :=
    spatialDegree_mul d.det_ne d.direction_ne
  refine ⟨?_,?_,?_⟩
  · change spatialDegree E₀=1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))+
      spatialDegree A.layer.next+spatialDegree A.P-spatialDegree B.next+2*spatialDegree d.S-2*spatialDegree k
    push_cast at edeg pdeg odddeg
    linarith only [edeg,phideg,pdeg,odddeg,Sdeg]
  · rw [Ddeg]
    push_cast at pdeg
    linarith only [pdeg]
  · push_cast at kdeg
    exact kdeg

theorem TerminalData.resultant_degree_cap (d : TerminalData A B r)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    ((D.gj 2).natDegree:ℤ)+spatialDegree A.layer.next-2*spatialDegree B.next+
      4*spatialDegree d.S+2097176≤9*((D.W_F:ℤ)-5242874) := by
  let Y₁ := alphaY (C A.eta) B.num B.den
  have un : planeMap Y₁≠0 := nz _ (alphaY_separable B.coprime).ne_zero
  have an := nz _ D.g2_ne_zero
  have mn : planeMap Ndom≠0 := nz _ (fun z => by
    have l := locator_degree
    rw [z,natDegree_zero] at l
    omega)
  have gn := nz _ (C_ne_zero.mpr A.gamma_ne)
  have hn : 5242874≤D.W_F := by
    have h := D.hWF_lo
    change 5242875≤D.W_F+1 at h
    omega
  have yd := congrArg spatialDegree B.factor
  change spatialDegree A.layer.next=spatialDegree (B.next^2*planeMap Y₁) at yd
  rw [spatialDegree_mul (pow_ne_zero 2 B.next_ne) un,spatialDegree_pow B.next_ne,
    spatialDegree_algebraMap] at yd
  have eq := congrArg spatialDegree (d.resultant p2 q2 r2)
  change spatialDegree (planeMap D.ResY)=spatialDegree
    ((planeMap (C A.gamma))^4*(planeMap Ndom)^11*planeMap (D.gj 2)*planeMap Y₁*d.S^4) at eq
  rw [spatialDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an) un) (pow_ne_zero 4 d.S_ne),
    spatialDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an) un,
    spatialDegree_mul (mul_ne_zero (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an,
    spatialDegree_mul (pow_ne_zero 4 gn) (pow_ne_zero 11 mn),
    spatialDegree_pow gn,spatialDegree_pow mn,spatialDegree_pow d.S_ne,
    spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,locator_degree] at eq
  have rp := D.natDegree_ResY_le
  change D.ResY.natDegree≤9*D.W_F-26214375+5 at rp
  push_cast at yd eq
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
