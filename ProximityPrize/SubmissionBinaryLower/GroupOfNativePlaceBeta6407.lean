import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHighThreeProfile6407
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart23
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

-- Source unit ZeroP0TowerDegrees6407.lean
section UnitOfZeroP0TowerDegrees6407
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
end UnitOfZeroP0TowerDegrees6407

-- Source unit NativePlaceBeta6407.lean
section UnitOfNativePlaceBeta6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407ExteriorNative B6407TerminalResultant B6407ExteriorHasse
open B6407HighThreeProfile B6407ZeroP0TowerDegrees B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]

private theorem locator_simple (i : I) :
    Ndom ≠ 0 ∧ Ndom.rootMultiplicity (BinaryIRSProfile.domain i) = 1 := by
  obtain ⟨line, mu, _⟩ := locator_structure
  have dn : Ndom.derivative ≠ 0 := by rw [line]; exact C_ne_zero.mpr mu
  have nn : Ndom ≠ 0 := fun z => dn (by rw [z, derivative_zero])
  have d := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
    (BinaryIRSProfile.domain i) dn
  rw [line, rootMultiplicity_C] at d
  have p := (rootMultiplicity_pos nn).mpr (locator_root i)
  exact ⟨nn, by omega⟩

private theorem square_derivative_dvd {F : Type*} [Field F] (x : F)
    (p q : F[X]) (m : ℕ) (hs : q^2 = p.derivative)
    (hd : (X-C x)^(2*m) ∣ p) : (X-C x)^m ∣ q := by
  by_cases hq : q = 0
  · simp [hq]
  have d : p.derivative ≠ 0 := hs ▸ pow_ne_zero _ hq
  have hp : p ≠ 0 := fun z => d (by rw [z, derivative_zero])
  have b := (le_rootMultiplicity_iff hp).mpr hd
  have e := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero p x d
  rw [← hs, pow_two, rootMultiplicity_mul (mul_ne_zero hq hq)] at e
  exact (le_rootMultiplicity_iff hq).mp (by omega)

private theorem order_three_det_dvd {D : KerD45Data} (i : I) (three : D.k i = 3)
    (primitive : D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (p q r : K[X])
    (p2 : p^2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q^2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r^2 = (D.gj 1 * D.gj 0).derivative) :
    (X-C (BinaryIRSProfile.domain i))^6 ∣ p^2+q*r := by
  let x := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let h := D.f1.eval y
  let z := X-C x
  have he : h = a*y^4+b*y^2+c := by
    unfold h
    rw [D.f1_eq_sum, Fin.sum_univ_three]
    simp [eval_add, eval_mul, eval_C, eval_pow, eval_X, a, b, c]
    ring
  have hd : z^5 ∣ h := (order_three_horizontal_orders i three).1
  have bd : z^3 ∣ b := order_three_middle_dvd i three
  have as : a.rootMultiplicity x = 1 := (order_three_fibre i three primitive).2.2.2
  have ad : z^1 ∣ a := (le_rootMultiplicity_iff D.g2_ne_zero).mp as.ge
  have ab : z^(2*2) ∣ a*b := by simpa only [← pow_add] using mul_dvd_mul ad bd
  have ah : z^(2*3) ∣ a*h := by simpa only [← pow_add] using mul_dvd_mul ad hd
  have bh : z^(2*4) ∣ b*h := by simpa only [← pow_add] using mul_dvd_mul bd hd
  change p^2 = (a*c).derivative at p2
  change q^2 = (a*b).derivative at q2
  change r^2 = (b*c).derivative at r2
  have psh : (p+q*y)^2 = (a*h).derivative := by
    rw [he, add_pow_char _ _ 2, mul_pow, p2, q2]
    have e : a*(a*y^4+b*y^2+c) = (a*y^2)^2+(a*b)*y^2+a*c := by ring
    rw [e, derivative_add, derivative_add, derivative_square, derivative_mul (f := a*b),
      derivative_square, mul_zero, add_zero, zero_add]
    ring
  have rsh : (r+q*y^2)^2 = (b*h).derivative := by
    rw [he, add_pow_char _ _ 2, mul_pow, r2, q2]
    have e : b*(a*y^4+b*y^2+c) = (a*b)*y^4+(b*y)^2+b*c := by ring
    rw [e, derivative_add, derivative_add, derivative_square, derivative_mul (f := a*b),
      derivative_fourth, mul_zero, add_zero, add_zero, ← pow_mul y]
    ring
  have dq := square_derivative_dvd x (a*b) q 2 q2 ab
  have dp := square_derivative_dvd x (a*h) (p+q*y) 3 psh ah
  have dr := square_derivative_dvd x (b*h) (r+q*y^2) 4 rsh bh
  rw [show p^2+q*r = (p+q*y)^2+q*(r+q*y^2) by
    rw [add_pow_char _ _ 2, mul_pow]
    linear_combination -(q^2*y^2)*CharTwo.two_eq_zero (R := K[X])]
  refine dvd_add ?_ ?_
  · simpa only [← pow_mul] using pow_dvd_pow_of_dvd dp 2
  · simpa only [← pow_add] using mul_dvd_mul dq dr



/-- The native order-three row remains valid when the determinant root has
poles at other coordinates. -/
theorem beta_order_three_rational_row {D : KerD45Data} (i : I) (three : D.k i=3)
    (primitive : D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (bn : D.gj 1≠0) (p q r : K[X]) (rootK T : E) (Kn : rootK≠0) (Tn : T≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (det : (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2)
    (shape : rootK=planeMap (D.gj 2)*T^2) :
    let x := BinaryIRSProfile.domain i
    ord x (planeMap (D.gj 2))=1 ∧
      2≤ ord x (planeMap (D.gj 1)/planeMap Ndom) ∧ 0< ord x T := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  have a1 := (order_three_fibre i three primitive).2.2.2
  obtain ⟨Mn,M1⟩ := locator_simple i
  have b3 := (le_rootMultiplicity_iff bn).mpr (order_three_middle_dvd i three)
  have nz (f : K[X]) (hn : f≠0) : planeMap f≠0 :=
    fun z => hn ((IsFractionRing.injective K[X] E) (by simpa using z))
  have det' : planeMap (p^2+q*r)=(planeMap Ndom)^2*rootK^2 := by
    simpa only [map_add,map_mul,map_pow] using det
  have detNon : p^2+q*r≠0 := fun z => mul_ne_zero (pow_ne_zero 2 (nz _ Mn)) (pow_ne_zero 2 Kn)
    (by rw [← det',z,map_zero])
  have dp := (le_rootMultiplicity_iff detNon).mpr (order_three_det_dvd i three primitive p q r p2 q2 r2)
  have detOrd := congrArg (ord x) det'
  rw [ord_algebraMap,ord_mul _ (pow_ne_zero 2 (nz _ Mn)) (pow_ne_zero 2 Kn),
    ord_pow _ (nz _ Mn),ord_pow _ Kn,ord_algebraMap,M1] at detOrd
  have ordK := congrArg (ord x) shape
  rw [ord_mul _ (nz _ D.g2_ne_zero) (pow_ne_zero 2 Tn),ord_pow _ Tn,ord_algebraMap,a1] at ordK
  rw [ord_algebraMap,a1,ord_fraction _ bn Mn,M1]
  dsimp only [x] at detOrd ordK
  omega





end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceBeta6407
