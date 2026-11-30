import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

noncomputable def terminalK (A : NativeAlphaData s p q R T) : E :=
  A.layer.next*planeMap A.G*A.phi+(planeMap (C A.gamma))^2*planeMap (D.gj 2)*R^2

noncomputable def terminalCross (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : E :=
  planeMap (C A.gamma)*planeMap (A.cross B)

noncomputable def terminalD (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : E :=
  B.next*A.terminalCross B

noncomputable def terminalV (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : E :=
  A.terminalK/(A.terminalD B)^2

noncomputable def terminalZ (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : E :=
  planeMap (A.secondG B)/(A.terminalD B)^3

structure TerminalData (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (r : K[X]) where
  direction : E
  direction_ne : direction≠0
  R_eq : R=planeMap (A.secondG B)*direction
  T_eq : T=planeMap B.den*direction
  phi_eq : A.phi=A.terminalCross B*direction
  root_ne : A.terminalK≠0
  den_ne : A.terminalD B≠0
  secondG_ne : A.secondG B≠0
  cross_ne : A.cross B≠0
  det : nativeDeterminantValue p q r=A.terminalK^2
  E_eq : planeMap q*nativeShiftedQuotient s q r=(A.layer.next*planeMap A.G*A.phi)^2
  cross_eq : A.terminalCross B=planeMap A.G*planeMap B.den+planeMap (A.secondG B)*planeMap A.layer.den
  K_eq : A.terminalK=(planeMap (C A.gamma))^2*planeMap (D.gj 2)*(planeMap (A.secondG B))^2*direction^2+
    A.layer.next*planeMap A.G*A.terminalCross B*direction
  slope_eq : (D.f1.map planeMap).eval (planeValue s)=
    (planeMap (C A.gamma))^4*planeMap (D.gj 2)*(planeMap Ndom)^3*
      planeMap (alphaY (C A.eta) B.num B.den)*direction^4

noncomputable def TerminalData.S {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r : K[X]}
    (data : TerminalData A B r) : E := nativeDeterminantValue p q r*data.direction

theorem native_terminal_data (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (zero : A.secondPhi B=0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774) :
    Nonempty (TerminalData A B r) := by
  obtain ⟨U,rr,tt,ph⟩ := A.common_companion_of_secondPhi_zero B zero
  have Un : U≠0 := fun e => Tn (by rw [tt,e,mul_zero])
  have phiN := A.phi_ne r p0 p2 q2 r2 normal
  have Pn := A.cross_ne_of_secondPhi_zero B zero phiN
  have Wn : A.cross B≠0 := fun e => Pn (by rw [A.cross_eq B,e,map_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  have Dn : A.terminalD B≠0 := mul_ne_zero B.next_ne
    (mul_ne_zero (nz _ (C_ne_zero.mpr A.gamma_ne)) (nz _ Wn))
  have Gn := (A.second_G_degree B bn width).1
  have qeq : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
  have eEq : planeMap q*nativeShiftedQuotient s q r=(A.layer.next*planeMap A.G*A.phi)^2 := by
    rw [A.shifted_eq r p2 q2 r2 normal]
    calc
      _ = (A.layer.next*(planeMap A.G)^2)*(A.layer.next*A.phi^2) :=
        congrArg (fun q0 : E => q0*(A.layer.next*A.phi^2)) qeq
      _ = _ := by ring
  have gamma : (planeMap (C A.gamma))^4=planeMap (C (Ndom.coeff 1)) := by
    rw [←map_pow,←C_pow,A.gamma_eq]
  have pol := native_shifted_main_polar_relation s p q r p2 q2 r2 R T normal
  have det : nativeDeterminantValue p q r=A.terminalK^2 := by
    unfold terminalK
    rw [add_pow_char _ _ 2,←eEq,mul_pow,mul_pow,←pow_mul,←pow_mul,gamma,pol]
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have Kn : A.terminalK≠0 := fun z =>
    native_determinant_nonzero s p q r p2 q2 r2 (by rw [det,z,zero_pow (by decide : (2:ℕ)≠0)])
  have cross : A.terminalCross B=planeMap A.G*planeMap B.den+planeMap (A.secondG B)*planeMap A.layer.den := by
    unfold terminalCross
    simpa only [map_mul,map_add] using congrArg planeMap (A.cross_locator B)
  have Keq : A.terminalK=(planeMap (C A.gamma))^2*planeMap (D.gj 2)*(planeMap (A.secondG B))^2*U^2+
      A.layer.next*planeMap A.G*A.terminalCross B*U := by
    unfold terminalK
    calc
      _ = A.layer.next*planeMap A.G*(A.terminalCross B*U)+
          planeMap (C A.gamma)^2*planeMap (D.gj 2)*(planeMap (A.secondG B)*U)^2 :=
        congrArg₂ (fun x y : E => A.layer.next*planeMap A.G*x+
          planeMap (C A.gamma)^2*planeMap (D.gj 2)*y^2) ph rr
      _ = _ := by ring
  let M := planeMap Ndom
  let Y₁ := planeMap (alphaY (C A.eta) B.num B.den)
  let g := planeMap (C A.gamma)
  have loc : M*(planeMap B.den)^4=g^4*Y₁+(planeMap (A.secondG B))^4 := by
    have h : Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4 := B.locator
    simpa only [M,Y₁,g,map_mul,map_add,map_pow] using congrArg planeMap h
  have w : R^4+M*T^4=g^4*Y₁*U^4 := by
    calc
      _ = (planeMap (A.secondG B)*U)^4+M*(planeMap B.den*U)^4 :=
        congrArg₂ (fun x y : E => x^4+M*y^4) rr tt
      _ = _ := by
        linear_combination U^4*loc + ((planeMap (A.secondG B))^4*U^4)*CharTwo.two_eq_zero (R:=E)
  have aN : planeMap (D.gj 2)≠0 := nz _ D.g2_ne_zero
  have h := (div_eq_iff aN).mp normal
  have eq : (D.f1.map planeMap).eval (planeValue s)=
      g^4*planeMap (D.gj 2)*M^3*Y₁*U^4 := by
    calc
      _ = (M^3*(R^4+M*T^4))*planeMap (D.gj 2) := by
        change _=(M^3*(R^4+M*T^4))*_
        rw [h]
        dsimp only [M]
        ring
      _ = _ := by rw [w]; ring
  exact ⟨⟨U,Un,rr,tt,ph,Kn,Dn,Gn,Wn,det,eEq,cross,Keq,eq⟩⟩

theorem TerminalData.resultant {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r : K[X]}
    (data : TerminalData A B r)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    planeMap D.ResY=(planeMap (C A.gamma))^4*(planeMap Ndom)^11*planeMap (D.gj 2)*
      planeMap (alphaY (C A.eta) B.num B.den)*data.S^4 := by
  have d : (planeMap p)^2+planeMap q*planeMap r=
      (planeMap Ndom)^2*nativeDeterminantValue p q r := by
    unfold nativeDeterminantValue
    rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  exact mapped_native_terminal_factorization s (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom)
    (nativeDeterminantValue p q r) ((planeMap (C A.gamma))^4) (planeMap (alphaY (C A.eta) B.num B.den))
    data.direction (by rw [←map_pow,p2]) (by rw [←map_pow,q2]) (by rw [←map_pow,r2]) d data.slope_eq

theorem TerminalData.companion {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r : K[X]}
    (data : TerminalData A B r) :
    let V := A.terminalV B
    let S := data.S
    let row := A.terminalD B
    let ratio := A.terminalZ B
    let a := (planeMap (C A.gamma))^2*planeMap (D.gj 2)
    let Y₁ := planeMap (alphaY (C A.eta) B.num B.den)
    V*S*Y₁+planeMap B.den*(row*V)^4=
      planeMap B.den*a*ratio^2*S^2/V+
        (planeMap (A.secondG B)/row)*S*Y₁*planeMap A.layer.den*B.next*V := by
  exact B6407TerminalCompanion.identity A.terminalK (nativeDeterminantValue p q r) data.S
    (A.terminalD B) (A.terminalV B) (A.terminalZ B) (planeMap A.G) (planeMap (A.secondG B))
    (planeMap (alphaY (C A.eta) B.num B.den)) data.direction A.layer.next B.next
    (A.terminalCross B) ((planeMap (C A.gamma))^2*planeMap (D.gj 2))
    (planeMap A.layer.den) (planeMap B.den) data.root_ne data.den_ne data.det rfl rfl rfl rfl
    B.factor data.cross_eq data.K_eq

end NativeAlphaData
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
