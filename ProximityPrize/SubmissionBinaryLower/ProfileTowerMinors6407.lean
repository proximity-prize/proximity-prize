import ProximityPrize.SubmissionBinaryLower.TerminalNativeResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ProfileTowerMinors

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open B6407Table4Common.KerD45Syzygy
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

private theorem gj_product_derivative (D : KerD45Data) (i j : Fin 3) :
    (D.gj i*D.gj j).derivative=(D.Cj i*D.Bj j+D.Cj j*D.Bj i).comp (X^2) := by
  rw [derivative_mul,gj_derivative,gj_derivative]
  unfold KerD45Data.gj
  rw [add_comp,mul_comp,mul_comp]
  linear_combination CharTwo.add_self_eq_zero (X*(D.Bj i).comp (X^2)*(D.Bj j).comp (X^2))

theorem native_Wronskians {D : KerD45Data} (S : KerD45Syzygy D) :
    let δ := S.p.comp (X^2)
    (D.gj 2*D.gj 1).derivative=δ*S.M21.comp (X^2) ∧
    (D.gj 2*D.gj 0).derivative=δ*S.M20.comp (X^2) ∧
    (D.gj 1*D.gj 0).derivative=δ*S.M10.comp (X^2) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [gj_product_derivative,←mul_comp,S.p_mul_M21]
  · rw [gj_product_derivative,←mul_comp,S.p_mul_M20]
  · rw [gj_product_derivative,←mul_comp,S.p_mul_M10]

theorem natDegree_square_Wronskian {D : KerD45Data} (S : KerD45Syzygy D)
    (q : K[X]) (qn : q≠0) (square : q^2=(D.gj 2*D.gj 1).derivative) :
    2*q.natDegree=(S.p.comp (X^2)).natDegree+2*S.M21.natDegree := by
  have e := square.trans (native_Wronskians S).1
  have ne : (S.p.comp (X^2))*S.M21.comp (X^2)≠0 := e ▸ pow_ne_zero 2 qn
  have n := congrArg natDegree e
  rw [natDegree_pow,natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),
    natDegree_comp_X_sq S.M21] at n
  exact n

section Abstract
variable {F : Type*} [Field F] [CharP F 2]

theorem k_square (d p q r M k m₂₁ m₂₀ m₁₀ Q : F)
    (hp : p^2=d*m₂₀) (hq : q^2=d*m₂₁) (hr : r^2=d*m₁₀)
    (qf : Q=m₂₀^2+m₂₁*m₁₀) (hk : M^2*k=p^2+q*r) :
    M^4*k^2=d^2*Q := by
  calc
    _ = (M^2*k)^2 := by ring
    _ = _ := by rw [hk,add_pow_char _ _ 2,mul_pow,hp,hq,hr,qf]; ring

theorem cleared_shifted_minor (d n q r v m₂₁ m₁₀ P : F)
    (dn : d≠0) (vp : v=n/d) (hq : q^2=d*m₂₁) (hr : r^2=d*m₁₀)
    (pf : P=d^4*m₁₀+n^4*m₂₁) :
    d^4*(r+q*v^2)^2=d*P := by
  rw [add_pow_char _ _ 2,mul_pow,hr,hq,vp,pf]
  field_simp

theorem shifted_minor_quotient (d n q r v m₂₁ m₁₀ P M e : F)
    (dn : d≠0) (Mn : M≠0) (vp : v=n/d)
    (hq : q^2=d*m₂₁) (hr : r^2=d*m₁₀)
    (pf : P=d^4*m₁₀+n^4*m₂₁) (ef : e=(r+q*v^2)/M^2) :
    d^3*M^4*e^2=P := by
  have h := cleared_shifted_minor d n q r v m₂₁ m₁₀ P dn vp hq hr pf
  apply mul_left_cancel₀ dn
  calc
    _=d^4*(r+q*v^2)^2 := by rw [ef]; field_simp
    _=_ := h

end Abstract

theorem native_Q2_comp {D : KerD45Data} (S : KerD45Syzygy D) :
    S.Q2.comp (X^2)=
      (S.M20.comp (X^2))^2+S.M21.comp (X^2)*S.M10.comp (X^2) := by
  unfold KerD45Syzygy.Q2
  rw [add_comp,pow_comp,mul_comp]

theorem native_P0_comp {D : KerD45Data} (S : KerD45Syzygy D) :
    S.P0.comp (X^2)=
      (S.p.comp (X^2))^4*S.M10.comp (X^2)+S.R^4*S.M21.comp (X^2) := by
  unfold KerD45Syzygy.P0
  rw [add_comp,mul_comp,mul_comp,pow_comp,pow_comp,S.q_comp_X_sq]
  ring

private theorem native_delta_ne_zero {D : KerD45Data} (S : KerD45Syzygy D) :
    planeMap (S.p.comp (X^2))≠0 := by
  intro z
  have zp : S.p.comp (X^2)=0 :=
    IsFractionRing.injective K[X] E (z.trans (map_zero planeMap).symm)
  exact S.hp ((comp_X_sq_eq_zero_iff _).mp zp)

theorem mapped_native_k_square {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r M k : E) (hp : p^2=planeMap (D.gj 2*D.gj 0).derivative)
    (hq : q^2=planeMap (D.gj 2*D.gj 1).derivative)
    (hr : r^2=planeMap (D.gj 1*D.gj 0).derivative)
    (hk : M^2*k=p^2+q*r) :
    M^4*k^2=(planeMap (S.p.comp (X^2)))^2*planeMap (S.Q2.comp (X^2)) := by
  obtain ⟨ab,ac,bc⟩ := native_Wronskians S
  rw [ac,map_mul] at hp
  rw [ab,map_mul] at hq
  rw [bc,map_mul] at hr
  have q2 := congrArg planeMap (native_Q2_comp S)
  simp only [map_add,map_mul,map_pow] at q2
  exact k_square _ p q r M k _ _ _ _ hp hq hr q2 hk

theorem mapped_native_shifted_minor {D : KerD45Data} (S : KerD45Syzygy D)
    (q r M e : E) (Mn : M≠0)
    (hq : q^2=planeMap (D.gj 2*D.gj 1).derivative)
    (hr : r^2=planeMap (D.gj 1*D.gj 0).derivative)
    (ef : e=(r+q*(planeValue S)^2)/M^2) :
    (planeMap (S.p.comp (X^2)))^3*M^4*e^2=planeMap (S.P0.comp (X^2)) := by
  obtain ⟨ab,_,bc⟩ := native_Wronskians S
  rw [ab,map_mul] at hq
  rw [bc,map_mul] at hr
  have p0 := congrArg planeMap (native_P0_comp S)
  simp only [map_add,map_mul,map_pow] at p0
  exact shifted_minor_quotient _ _ q r _ _ _ _ M e
    (native_delta_ne_zero S) Mn rfl hq hr p0 ef



end ProximityPrize.SubmissionBinaryLower.B6407ProfileTowerMinors
