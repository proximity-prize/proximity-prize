import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstPayers6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaPlaces6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800

section Extension

variable {F L : Type*} [Field F] [Field L] [CharP F 2] [CharP L 2]
variable [PerfectRing F 2] [PerfectRing L 2]

theorem rationalOdd_extend (j : F→+*L) (v : FractionRing F[X]) :
    rationalOdd (extend j v)=extend j (rationalOdd v) := by
  have h : (rationalOdd (extend j v))^2=(extend j (rationalOdd v))^2 := by
    change rationalDerivative (extend j v)=(extend j (rationalOdd v))^2
    rw [rationalDerivative_extend,←map_pow]
    rfl
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e => e.trans (CharTwo.neg_eq _))

theorem rationalEven_extend (j : F→+*L) (v : FractionRing F[X]) :
    rationalEven (extend j v)=extend j (rationalEven v) := by
  have h := congrArg (extend j) (rational_even_add_odd v)
  simp only [map_add,map_mul,map_pow] at h
  change extend j v=(extend j (rationalEven v))^2+
    extend j ((algebraMap F[X] (FractionRing F[X])) Polynomial.X)*
      (extend j (rationalOdd v))^2 at h
  rw [extend_algebraMap,Polynomial.map_X] at h
  exact (rational_parts_of_form h).1

end Extension

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "ι" => (algebraMap L[X] G)
local notation (priority := high) "X" => Polynomial.X

private theorem extend_polynomials_coprime_order (x : L) {a b : K[X]} (cop : IsCoprime a b) :
    (ext (planeMap b)≠0 ∧ ord x (ext (planeMap b))=0) ∨
    (ext (planeMap a)≠0 ∧ ord x (ext (planeMap a))=0) := by
  have unit_at (p : K[X]) (h : (p.map jK).eval x≠0) :
      ext (planeMap p)≠0 ∧ ord x (ext (planeMap p))=0 := by
    have n : p≠0 := fun e => h (by rw [e,Polynomial.map_zero,eval_zero])
    have q : planeMap p≠0 := fun e => n ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
    exact ⟨(_root_.map_ne_zero ext).mpr q,by rw [extended_polynomial_order,rootMultiplicity_eq_zero h,Nat.cast_zero]⟩
  by_cases h : (b.map jK).eval x≠0
  · exact Or.inl (unit_at b h)
  right
  apply unit_at a
  intro z
  obtain ⟨u,v,e⟩ := cop
  have hh := congrArg (fun p : K[X] => (p.map jK).eval x) e
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,eval_add,eval_mul,
    eval_one,z,not_not.mp h,mul_zero,add_zero] at hh
  exact zero_ne_one hh

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem discriminant_payer_orders (A : NativeAlphaData s p q R T) (Cn : A.discriminant≠0) (x : L) :
    ext A.P≠0 ∧ ext A.Q≠0 ∧
    let d := ord x (ext A.layer.next)/2
    d≤ord x (ext A.P) ∧ d≤ord x (ext A.Q) ∧
    d+(ord x (ext A.P)-d)/2≤ord x (ext A.discriminant) ∧
    d+(ord x (ext A.Q)-d)/2≤ord x (ext A.discriminant) := by
  let V := rationalEven A.layer.next+planeMap (C A.eta)*planeMap (X:K[X])*rationalOdd A.layer.next
  let f := ext A.layer.next
  let v := ext V
  let g := ext (planeMap (C A.gamma))
  let y := ext (planeMap A.layer.num)
  let d := ext (planeMap A.layer.den)
  let nu := ext (planeMap A.nu)
  let eta := ext (planeMap (C A.eta))
  have gn : g≠0 := (_root_.map_ne_zero ext).mpr
    (fun z => (C_ne_zero.mpr A.gamma_ne) ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)))
  have go : ord x g=0 := extended_constant_order x _
  have pol (p : K[X]) : 0≤ord x (ext (planeMap p)) := by rw [extended_polynomial_order]; positivity
  have xx : ext (planeMap (X:K[X]))=ι (X:L[X]) := by
    change ext (algebraMap K[X] E (X:K[X]))=_
    rw [extend_algebraMap,Polynomial.map_X]
  have vrepr : v=rationalEven f+eta*ι (X:L[X])*rationalOdd f := by
    unfold v V eta f
    rw [map_add,map_mul,map_mul,xx,rationalEven_extend,rationalOdd_extend]
  have Peq : ext A.P=rationalOdd f*y^2+v*d^2 := by
    have h : A.P=rationalOdd A.layer.next*(planeMap A.layer.num)^2+V*(planeMap A.layer.den)^2 :=
      odd_mul_alphaY _ _ _ _
    rw [h,map_add,map_mul,map_mul,map_pow,map_pow]
    change ext (rationalOdd A.layer.next)*y^2+v*d^2=_
    rw [←rationalOdd_extend]
  have Qeq : ext A.Q=g^2*v+nu^2*rationalOdd f := by
    have h : A.Q=(planeMap (C A.gamma))^2*V+(planeMap A.nu)^2*rationalOdd A.layer.next :=
      alpha_locator_odd A.loc A.layer.next
    rw [h,map_add,map_mul,map_mul,map_pow,map_pow]
    change g^2*v+nu^2*ext (rationalOdd A.layer.next)=_
    rw [←rationalOdd_extend]
  have Ceq : ext A.discriminant=rationalOdd (v*rationalOdd f) := by
    change ext (rationalOdd (V*rationalOdd A.layer.next))=_
    rw [←rationalOdd_extend,map_mul,←rationalOdd_extend]
  exact alpha_payer_local_orders (f:=f) (V:=v) (yn:=y) (yd:=d) (nu:=nu) (gamma:=g) (eta:=eta)
    x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) ((_root_.map_ne_zero ext).mpr Cn) gn go
    (pol _) (pol _) (pol _) (pol _) (extend_polynomials_coprime_order x A.layer.coprime)
    vrepr Peq Qeq Ceq

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
