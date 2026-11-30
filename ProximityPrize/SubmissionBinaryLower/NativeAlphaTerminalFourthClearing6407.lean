import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrors6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSFinite6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 85000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
local notation "ι" => algebraMap L[X] EL

private theorem nz (f : K[X]) (h : f≠0) : planeMap f≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

private theorem lz (f : L[X]) (h : f≠0) : ι f≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] EL)).mpr h

private theorem ext_ne (u : E) (un : u≠0) : ext u≠0 :=
  (_root_.map_ne_zero ext).mpr un

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

noncomputable def terminalFourthDenominator (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : L[X] :=
  (ratModel (ext (A.terminalV B))).denom*terminalLowLocator D

theorem terminalFourthDenominator_ne : terminalFourthDenominator A B≠0 :=
  mul_ne_zero (ratModel (ext (A.terminalV B))).denom_ne_zero (terminalLowLocator_ne D)

theorem terminalFourthDenominator_ord (z : L) :
    ord z (ι (terminalFourthDenominator A B))=
      max 0 (-ord z (ext (A.terminalV B)))+squarePolarAllowance D z := by
  unfold terminalFourthDenominator
  rw [map_mul,ord_mul z (lz _ (ratModel _).denom_ne_zero) (lz _ (terminalLowLocator_ne D)),
    terminalReducedDenominator_order,terminalLowLocator_order]

theorem terminalFourthDenominator_degree :
    (terminalFourthDenominator A B).natDegree=(ratModel (ext (A.terminalV B))).denom.natDegree+
      (D.n0+D.n1) := by
  unfold terminalFourthDenominator
  rw [natDegree_mul (ratModel _).denom_ne_zero (terminalLowLocator_ne D),
    terminalLowLocator_degree]

noncomputable def terminalFourthCleared (data : A.TerminalData B r) : EL :=
  ext (A.terminalV B)*ext data.S*ext (A.terminalY B)*(ι (terminalFourthDenominator A B))^4

noncomputable def terminalFourthApprox (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (e : K[X]) : EL :=
  (ext (planeMap e))^((2:ℕ)^(j-2))*(ext (A.terminalD B)*ext (A.terminalV B))*
    ι (terminalFourthDenominator A B)

theorem terminalFourthCleared_regular (data : A.TerminalData B r)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (z : L) : 0≤ord z (terminalFourthCleared data) := by
  let v := ext (A.terminalV B)
  let t := ext data.S
  let y := ext (A.terminalY B)
  have vn : v≠0 := ext_ne _ data.terminalV_ne
  have tn : t≠0 := ext_ne _ data.S_ne
  have yn : y≠0 := ext_ne _ (A.terminalY_ne B)
  have cn : ι (terminalFourthDenominator A B)≠0 := lz _ terminalFourthDenominator_ne
  have low : 0≤squarePolarAllowance D z := by unfold squarePolarAllowance; split <;> decide
  have sl : -3*squarePolarAllowance D z≤ord z t :=
    NativeAlphaData.TerminalData.ordinary_S_order A B data p0 bn qn p2 q2 r2 Tn norm cap primitive z
  have yz : 0≤ord z y := by unfold y NativeAlphaData.terminalY; rw [extended_polynomial_order]; positivity
  have bb := le_max_left (0:ℤ) (-ord z v)
  have vv := le_max_right (0:ℤ) (-ord z v)
  change 0≤ord z (v*t*y*(ι (terminalFourthDenominator A B))^4)
  rw [ord_mul z (mul_ne_zero (mul_ne_zero vn tn) yn) (pow_ne_zero 4 cn),
    ord_mul z (mul_ne_zero vn tn) yn,ord_mul z vn tn,ord_pow z cn,
    terminalFourthDenominator_ord]
  change 0≤ord z v+ord z t+ord z y+4*(max 0 (-ord z v)+squarePolarAllowance D z)
  linarith only [sl,yz,bb,vv,low]

theorem terminalFourthApprox_regular (data : A.TerminalData B r) (bn : D.gj 1≠0)
    (j : ℕ) (e : K[X]) (en : e≠0) (z : L) : 0≤ord z (terminalFourthApprox A B j e) := by
  let d := ext (A.terminalD B)
  let v := ext (A.terminalV B)
  let g := ext (planeMap e)
  let root := g^((2:ℕ)^(j-2))
  have dn : d≠0 := ext_ne _ data.den_ne
  have vn : v≠0 := ext_ne _ data.terminalV_ne
  have gn : g≠0 := ext_ne _ (nz _ en)
  have rn : root≠0 := pow_ne_zero _ gn
  have cn : ι (terminalFourthDenominator A B)≠0 := lz _ terminalFourthDenominator_ne
  have rz : 0≤ord z root := by unfold root g; rw [ord_pow z gn,extended_polynomial_order]; positivity
  have dl : -squarePolarAllowance D z≤ord z d := data.terminalD_order_lower bn z
  have vv := le_max_right (0:ℤ) (-ord z v)
  change 0≤ord z (root*(d*v)*ι (terminalFourthDenominator A B))
  rw [ord_mul z (mul_ne_zero rn (mul_ne_zero dn vn)) cn,
    ord_mul z rn (mul_ne_zero dn vn),ord_mul z dn vn,terminalFourthDenominator_ord]
  linarith only [rz,dl,vv]

theorem terminalFourthCleared_relation (data : A.TerminalData B r)
    (j : ℕ) (level : 2≤j) (e : K[X]) (en : B.den=e^(2^j)) :
    terminalFourthCleared data+(terminalFourthApprox A B j e)^4=
      (ι (terminalFourthDenominator A B))^4*(ext data.fourthErrA+ext data.fourthErrB) := by
  let root := (ext (planeMap e))^((2:ℕ)^(j-2))
  let d := ext (A.terminalD B)
  let v := ext (A.terminalV B)
  let t := ext data.S
  let y := ext (A.terminalY B)
  let z := ext (planeMap B.den)
  let c := ι (terminalFourthDenominator A B)
  have powIdentity : (2:ℕ)^(j-2)*4=2^j := by
    rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel level]
  have zr : root^4=z := by unfold root z; rw [←pow_mul,powIdentity,en,map_pow,map_pow]
  have id : v*t*y+z*(d*v)^4=ext data.fourthErrA+ext data.fourthErrB := by
    simpa only [v,t,y,z,d,map_mul,map_add,map_pow] using congrArg ext data.fourth_error_identity
  change v*t*y*c^4+(root*(d*v)*c)^4=c^4*(ext data.fourthErrA+ext data.fourthErrB)
  rw [mul_pow,mul_pow,zr]
  linear_combination c^4*id

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
