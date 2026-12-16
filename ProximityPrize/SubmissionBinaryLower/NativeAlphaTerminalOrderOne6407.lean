import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalSLowerLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open B6401Params B6407ExteriorNative
open Polynomial B6407Table4Common B6407HighThreeProfile B6407ExteriorHasse B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5800

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

theorem shifted_wronskian_product_regular {D : KerD45Data} (s : KerD45Syzygy D)
    (i j : Fin 3) (p : K[X]) (pd : p^2=(D.gj i*D.gj j).derivative)
    (y : K[X]) (x : L) :
    0≤ ord x ((ext (planeMap p))^2*ext (planeValue s+planeMap y)) := by
  have h := native_plane_wronskian_product s i j
  rw [←pd,map_pow] at h
  have eq : (planeMap p)^2*(planeValue s+planeMap y)=
    planeMap (D.gj i*(D.Pj j).comp (X^2)+D.gj j*(D.Pj i).comp (X^2)+p^2*y) := by
    simp only [mul_add,h,map_add,map_mul,map_pow]
  have m := congrArg (ord x ∘ ext) eq
  simp only [Function.comp_apply,map_pow,map_mul,extended_polynomial_order] at m
  rw [m]
  positivity

theorem shifted_square_derivatives {D : KerD45Data} (p q r liftY : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    let a := ext (planeMap (D.gj 2))
    let b := ext (planeMap (D.gj 1))
    let c := ext (planeMap (D.f1.eval liftY))
    rationalDerivative (a*c)=(ext (planeMap (p+q*liftY)))^2 ∧
    rationalDerivative (a*b)=(ext (planeMap q))^2 ∧
    rationalDerivative (b*c)=(ext (planeMap (r+q*liftY^2)))^2 := by
  have pA : (p+q*liftY)^2=(D.gj 2*D.f1.eval liftY).derivative :=
    (native_shifted_wronskians p q r liftY p2 q2 r2).1
  have rA : (r+q*liftY^2)^2=(D.gj 1*D.f1.eval liftY).derivative :=
    (native_shifted_wronskians p q r liftY p2 q2 r2).2
  dsimp only
  constructor
  · rw [←map_mul,←map_mul,rationalDerivative_extend,rationalDerivative_algebraMap,←pA,map_pow,map_pow]
  constructor
  · rw [←map_mul,←map_mul,rationalDerivative_extend,rationalDerivative_algebraMap,←q2,map_pow,map_pow]
  · rw [←map_mul,←map_mul,rationalDerivative_extend,rationalDerivative_algebraMap,←rA,map_pow,map_pow]

theorem terminal_shifted_determinant {F : Type*} [Field F] [CharP F 2]
    (M k p q r y : F) (eq : M^2*k=p^2+q*r) :
    M^2*k=(p+q*y)^2+q*(r+q*y^2) := by
  rw [add_pow_char _ _ 2]
  linear_combination eq - (q^2*y^2)*CharTwo.two_eq_zero (R:=F)

theorem native_terminal_shifted_determinant (p q r y : K[X]) :
    (ext (planeMap Ndom))^2*ext (nativeDeterminantValue p q r)=
      (ext (planeMap (p+q*y)))^2+ext (planeMap q)*ext (planeMap (r+q*y^2)) := by
  have Mn : Ndom≠0 := fun z => by
    have h := locator_degree
    rw [z,natDegree_zero] at h
    omega
  have h : (planeMap Ndom)^2*nativeDeterminantValue p q r=(planeMap p)^2+planeMap q*planeMap r := by
    unfold nativeDeterminantValue
    rw [mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ (nz _ Mn))]
  have extH := congrArg ext h
  simp only [map_add,map_mul,map_pow] at extH ⊢
  exact terminal_shifted_determinant _ _ _ _ _ _ extH

private theorem order_one_mixed_base {D : KerD45Data} (s : KerD45Syzygy D) (i : I) (one : D.k i=1)
    (p q r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Vn : planeValue s+planeMap (C (D.y i))≠0) :
    let x := BinaryIRSProfile.domain i
    let y := C (D.y i)
    let V := planeValue s+planeMap y
    let P := planeMap (p+q*y)
    let R := planeMap (r+q*y^2)
    (P=0 ∨ 1≤2*ord x P+ord x V) ∧ (R=0 ∨ 1≤2*ord x R+ord x V) := by
  let x := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let c := D.f1.eval y
  let δ := s.p.comp (X^2)
  let u := s.R+δ*y
  let V := planeValue s+planeMap y
  have dn : δ≠0 := fun z => s.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have eq : V=planeMap u/planeMap δ := by
    unfold V u
    change planeMap s.R/planeMap δ+planeMap y=_
    rw [map_add,map_mul,add_div]
    field_simp [nz _ dn] <;> ring
  have un : u≠0 := fun z => Vn (by change V=0; rw [eq,z,map_zero,zero_div])
  have jet : (X-C x)^8∣y-C (D.y i) := by unfold y; rw [sub_self]; exact dvd_zero _
  obtain ⟨dc,db,da⟩ := native_derivative_contacts_of_flat_lift s i (by omega) y derivative_C jet
  have both (b w : K[X]) (sq : w^2=(b*c).derivative) (j : ℕ)
      (dw : (X-C x)^j*δ∣(b*u).derivative) :
      planeMap w=0 ∨ 1≤2*ord x (planeMap w)+ord x V := by
    by_cases wn : w=0
    · exact Or.inl (by rw [wn,map_zero])
    have cn : c≠0 := fun z => pow_ne_zero 2 wn (by rw [sq,z,mul_zero,derivative_zero])
    have cc : 1≤ c.rootMultiplicity x := by
      have c := (le_rootMultiplicity_iff cn).mpr (native_shifted_slope_contact i)
      rw [one] at c
      exact c
    have h := mixed_wronskian_contact x b c u δ w j (2*D.k i) un dn wn sq dw dc
    rw [←eq,one] at h
    right
    rw [ord_algebraMap]
    exact (le_min (by omega) (by omega)).trans h
  exact ⟨both _ _ (native_shifted_wronskians p q r y p2 q2 r2).1 _ da,
    both _ _ (native_shifted_wronskians p q r y p2 q2 r2).2 _ db⟩

theorem native_order_one_mixed_extension {D : KerD45Data} (s : KerD45Syzygy D)
    (i : I) (one : D.k i=1) (p q r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (x : L) (ix : x=jK (BinaryIRSProfile.domain i)) :
    let y := C (D.y i)
    let V := ext (planeValue s+planeMap y)
    let P := ext (planeMap (p+q*y))
    let R := ext (planeMap (r+q*y^2))
    V≠0 → (P=0 ∨ 1≤2*ord x P+ord x V) ∧ (R=0 ∨ 1≤2*ord x R+ord x V) := by
  dsimp only
  intro vn
  have vN : planeValue s+planeMap (C (D.y i))≠0 := fun e => vn (by rw [e,map_zero])
  obtain ⟨pa,ra⟩ := order_one_mixed_base s i one p q r p2 q2 r2 vN
  rw [ix,ord_extend jK _ _ vN]
  constructor
  · by_cases z : planeMap (p+q*C (D.y i))=0
    · exact Or.inl (by rw [z,map_zero])
    exact Or.inr (by rw [ord_extend jK _ _ z]; exact pa.resolve_left z)
  · by_cases z : planeMap (r+q*(C (D.y i))^2)=0
    · exact Or.inl (by rw [z,map_zero])
    exact Or.inr (by rw [ord_extend jK _ _ z]; exact ra.resolve_left z)

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
