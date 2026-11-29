import ProximityPrize.SubmissionBinaryLower.BetaKernelTableBindA
import ProximityPrize.SubmissionBinaryLower.NativePlaceDegree6407
import ProximityPrize.SubmissionBinaryLower.ProfileTowerMinors6407
set_option Elab.async false

-- merged module BetaKernelNonzeroFields
section Merged_BetaKernelNonzeroFields
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407Table4NonK B6407NativePlace
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors

set_option maxHeartbeats 2500000
set_option maxRecDepth 6400

local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X

private theorem poly_nonzero (p : Fld[X]) (h : p ≠ 0) : planeMap p ≠ 0 :=
  fun e => h ((IsFractionRing.injective Fld[X] E) (by simpa using e))

private theorem locator_nonzero : Ndom ≠ 0 := fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega

noncomputable def Evalue {D : KerD45Data} (S : KerD45Syzygy D) (q r : Fld[X]) : E :=
  planeMap q * ((planeMap r + planeMap q * (planeValue S)^2) / (planeMap Ndom)^2)

noncomputable def kval (p q r : Fld[X]) : E :=
  ((planeMap p)^2+planeMap q*planeMap r)/(planeMap Ndom)^2

noncomputable def polarValue {D : KerD45Data} (R : E) (scale : Fld) : E :=
  planeMap (C scale)*(planeMap (D.gj 2))^2*R^4

theorem nonzero_E {D : KerD45Data} (S : KerD45Syzygy D) (hP0 : S.P0 ≠ 0)
    (q r : Fld[X]) (qn : q ≠ 0)
    (q2 : q^2 = (D.gj 2*D.gj 1).derivative)
    (r2 : r^2 = (D.gj 1*D.gj 0).derivative) : Evalue S q r ≠ 0 := by
  let e : E := (planeMap r + planeMap q * (planeValue S)^2) / (planeMap Ndom)^2
  have val : (planeMap (S.p.comp (X^2)))^3*(planeMap Ndom)^4*e^2 =
      planeMap (S.P0.comp (X^2)) :=
    mapped_native_shifted_minor S (planeMap q) (planeMap r) (planeMap Ndom) e
      (poly_nonzero _ locator_nonzero)
      (by rw [← map_pow,q2]) (by rw [← map_pow,r2]) rfl
  have pt : planeMap (S.P0.comp (X^2)) ≠ 0 :=
    poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp hP0)
  intro bad
  have z : e = 0 := (mul_eq_zero.mp bad).resolve_left (poly_nonzero _ qn)
  exact pt (by simpa [z] using val.symm)

theorem nonzero_k {D : KerD45Data} (S : KerD45Syzygy D) (p q r : Fld[X])
    (p2 : p^2 = (D.gj 2*D.gj 0).derivative)
    (q2 : q^2 = (D.gj 2*D.gj 1).derivative)
    (r2 : r^2 = (D.gj 1*D.gj 0).derivative) : kval p q r ≠ 0 := by
  have Mn := poly_nonzero _ locator_nonzero
  have sat : (planeMap Ndom)^2*kval p q r = (planeMap p)^2+planeMap q*planeMap r := by
    unfold kval
    field_simp
  have vol := mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r)
    (planeMap Ndom) (kval p q r)
    (by rw [← map_pow,p2]) (by rw [← map_pow,q2]) (by rw [← map_pow,r2]) sat
  have pn := poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
  have qn := poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero)
  intro e
  exact (mul_ne_zero (pow_ne_zero 2 pn) qn) (by simpa [e] using vol.symm)

theorem E_add_k {D : KerD45Data} (S : KerD45Syzygy D) (p q r : Fld[X]) (R : E) (scale : Fld)
    (fourth : (planeMap q*planeValue S+planeMap p)^2 =
      (planeMap Ndom)^2 * polarValue (D:=D) R scale) :
    Evalue S q r + kval p q r = polarValue (D:=D) R scale := by
  have Mn := poly_nonzero _ locator_nonzero
  apply mul_left_cancel₀ (pow_ne_zero 2 Mn)
  rw [← fourth]
  unfold Evalue kval
  have same : (planeMap Ndom)^2 *
      (planeMap q * ((planeMap r + planeMap q * (planeValue S)^2) / (planeMap Ndom)^2) +
        ((planeMap p)^2 + planeMap q*planeMap r)/(planeMap Ndom)^2) =
      planeMap q * (planeMap r + planeMap q*(planeValue S)^2) +
        ((planeMap p)^2 + planeMap q*planeMap r) := by
    field_simp
  rw [same,add_pow_char _ _ 2,mul_pow]
  linear_combination (planeMap q*planeMap r)*CharTwo.two_eq_zero (R := E)

theorem polar_degree_bounds {D : KerD45Data} (S : KerD45Syzygy D)
    (p q r : Fld[X]) (R : E) (scale : Fld) (Rn : R ≠ 0) (scalen : scale ≠ 0)
    (kn : kval p q r ≠ 0)
    (fourth : (planeMap q*planeValue S+planeMap p)^2 =
      (planeMap Ndom)^2 * polarValue (D:=D) R scale) :
    let cap : ℤ := 2*(D.gj 2).natDegree + 4*spatialDegree R
    spatialDegree (kval p q r) ≤ max (spatialDegree (Evalue S q r)) cap ∧
    cap ≤ max (spatialDegree (kval p q r)) (spatialDegree (Evalue S q r)) := by
  dsimp only
  have ln := poly_nonzero _ (C_ne_zero.mpr scalen)
  have an := poly_nonzero _ D.g2_ne_zero
  have poln : polarValue (D:=D) R scale ≠ 0 :=
    mul_ne_zero (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ Rn)
  have deg : spatialDegree (polarValue (D:=D) R scale) =
      2*(D.gj 2).natDegree+4*spatialDegree R := by
    unfold polarValue
    rw [spatialDegree_mul (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
      spatialDegree_mul ln (pow_ne_zero _ an),spatialDegree_pow an,spatialDegree_pow Rn]
    simp [planeMap]
  have e := E_add_k S p q r R scale fourth
  have e' : Evalue S q r+polarValue (D:=D) R scale = kval p q r := by
    rw [← e, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  constructor
  · have a := spatialDegree_add_le (e'.symm ▸ kn)
    rwa [e', deg] at a
  · have a := spatialDegree_add_le (e.symm ▸ poln)
    rwa [e,deg,max_comm] at a

theorem q_coordinate {D : KerD45Data} (S : KerD45Syzygy D) (q : Fld[X]) (qn : q ≠ 0)
    (q2 : q^2 = (D.gj 2*D.gj 1).derivative) :
    (q.natDegree : ℚ) = 2097152 * (pointA S 9 / 2 + pointA S 12) := by
  have c := coordinatesA S
  dsimp only at c
  rcases c with ⟨_,_,_,_,_,_,_,_,_,c9,_,_,c12,_,_,_,_,_,_⟩
  have d := natDegree_square_Wronskian S q qn q2
  rw [natDegree_comp_X_sq S.p] at d
  have dr : (q.natDegree : ℚ) = S.p.natDegree+S.M21.natDegree := by
    exact_mod_cast (show q.natDegree = S.p.natDegree+S.M21.natDegree by omega)
  rw [c9,c12]
  norm_num [N]
  linarith only [dr]

theorem plane_excess_coordinate {D : KerD45Data} (S : KerD45Syzygy D) :
    max (0 : ℚ) ((spatialDegree (planeValue S) : ℚ)-1048575) =
    max 0 (2097152*(pointA S 10-pointA S 9)-1048575) := by
  have c := coordinatesA S
  dsimp only at c
  rcases c with ⟨_,_,_,_,_,_,_,_,_,c9,c10,_,_,_,_,_,_,_,_⟩
  rw [c9,c10]
  by_cases hR : S.R = 0
  · have z : planeValue S = 0 := by simp [planeValue,hR]
    rw [z,hR,natDegree_zero]
    have zd : spatialDegree (0 : E) = 0 := by simp [spatialDegree]
    rw [zd]
    norm_num [N]
    have nonneg : (0 : ℚ) ≤ S.p.natDegree := by positivity
    linarith
  · have pn : planeMap (S.p.comp (X^2)) ≠ 0 :=
      poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
    have d : spatialDegree (planeValue S) = (S.R.natDegree : ℤ)-2*S.p.natDegree := by
      rw [planeValue, spatialDegree_div (poly_nonzero _ hR) pn,
        spatialDegree_algebraMap, spatialDegree_algebraMap,natDegree_comp_X_sq S.p]
      push_cast
      ring
    rw [d]
    push_cast
    congr 1
    norm_num [N]
    ring

private theorem plane_degree {D : KerD45Data} (S : KerD45Syzygy D) (vn : planeValue S ≠ 0) :
    spatialDegree (planeValue S) = (S.R.natDegree : ℤ)-2*S.p.natDegree := by
  have r : S.R ≠ 0 := fun z => vn (by simp [planeValue,z])
  have p := poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
  rw [planeValue,spatialDegree_div (poly_nonzero _ r) p,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_comp_X_sq S.p]
  push_cast
  ring

private theorem denominator_degree :
    spatialDegree ((planeMap Ndom)^2) = 4194304 := by
  rw [spatialDegree_pow (poly_nonzero _ locator_nonzero),spatialDegree_algebraMap,locator_degree]
  norm_num

theorem k_degree_bound (p q r : Fld[X]) (kn : kval p q r ≠ 0) :
    spatialDegree (kval p q r)+4194304 ≤
      max (2*(p.natDegree : ℤ)) ((q.natDegree : ℤ)+r.natDegree) := by
  have pn : planeMap (p^2+q*r) ≠ 0 := by
    intro e
    simp only [map_add,map_pow,map_mul] at e
    exact kn (by simp [kval,e])
  have kf : kval p q r = planeMap (p^2+q*r)/(planeMap Ndom)^2 := by
    simp [kval]
  rw [kf,spatialDegree_div pn (pow_ne_zero _ (poly_nonzero _ locator_nonzero)),
    spatialDegree_algebraMap,denominator_degree,sub_add_cancel]
  exact_mod_cast (show (p^2+q*r).natDegree ≤ max (2*p.natDegree) (q.natDegree+r.natDegree) from
    (natDegree_add_le _ _).trans (max_le_max (by rw [natDegree_pow]) natDegree_mul_le))

theorem E_degree_bound {D : KerD45Data} (S : KerD45Syzygy D) (q r : Fld[X])
    (qn : q ≠ 0) (En : Evalue S q r ≠ 0) :
    spatialDegree (Evalue S q r) - q.natDegree + 4194304 ≤
      max (r.natDegree : ℤ) ((q.natDegree : ℤ)+2*((S.R.natDegree : ℤ)-2*S.p.natDegree)) := by
  let b := planeMap r + planeMap q*(planeValue S)^2
  have bn : b ≠ 0 := fun z => En (by unfold Evalue; change planeMap q*(b/(planeMap Ndom)^2)=0; simp [z])
  have Mn := pow_ne_zero 2 (poly_nonzero _ locator_nonzero)
  have eval : Evalue S q r=planeMap q*(b/(planeMap Ndom)^2) := rfl
  rw [eval,spatialDegree_mul (poly_nonzero _ qn) (div_ne_zero bn Mn),
    spatialDegree_div bn Mn,denominator_degree,spatialDegree_algebraMap]
  have lin : (q.natDegree : ℤ) + (spatialDegree b - 4194304) - q.natDegree + 4194304 =
      spatialDegree b := by ring
  rw [lin]
  by_cases vn : planeValue S = 0
  · have b0 : b = planeMap r := by simp [b,vn]
    rw [b0,spatialDegree_algebraMap]
    exact le_max_left _ _
  · have tri := spatialDegree_add_le bn
    change spatialDegree b ≤ max (spatialDegree (planeMap r))
      (spatialDegree (planeMap q*(planeValue S)^2)) at tri
    rw [spatialDegree_mul (poly_nonzero _ qn) (pow_ne_zero _ vn),
      spatialDegree_pow vn,spatialDegree_algebraMap,spatialDegree_algebraMap,plane_degree S vn] at tri
    exact tri

theorem pole_degree_bound {D : KerD45Data} (S : KerD45Syzygy D)
    (p q : Fld[X]) (R : E) (scale : Fld) (qn : q ≠ 0) (Rn : R ≠ 0) (scalen : scale ≠ 0)
    (fourth : (planeMap q*planeValue S+planeMap p)^2 =
      (planeMap Ndom)^2 * polarValue (D:=D) R scale) :
    (2097152 : ℤ)+(D.gj 2).natDegree+2*spatialDegree R ≤
      max (p.natDegree : ℤ) ((q.natDegree : ℤ)+(S.R.natDegree : ℤ)-2*S.p.natDegree) := by
  let u := planeMap q*planeValue S+planeMap p
  have ln := poly_nonzero _ (C_ne_zero.mpr scalen)
  have an := poly_nonzero _ D.g2_ne_zero
  have pn : polarValue (D:=D) R scale ≠ 0 :=
    mul_ne_zero (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ Rn)
  have mn := pow_ne_zero 2 (poly_nonzero _ locator_nonzero)
  have un : u ≠ 0 := by
    intro z
    apply mul_ne_zero mn pn
    rw [← fourth]
    change u^2 = 0
    simp [z]
  have e := congrArg spatialDegree fourth
  change spatialDegree (u^2)=_ at e
  rw [spatialDegree_pow un,spatialDegree_mul mn pn,denominator_degree] at e
  unfold polarValue at e
  rw [spatialDegree_mul (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    spatialDegree_mul ln (pow_ne_zero _ an),spatialDegree_pow an,spatialDegree_pow Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C] at e
  have d : spatialDegree u = 2097152+(D.gj 2).natDegree+2*spatialDegree R := by
    norm_num at e
    omega
  rw [← d]
  by_cases vn : planeValue S=0
  · have e' : u=planeMap p := by simp [u,vn]
    rw [e',spatialDegree_algebraMap]
    exact le_max_left _ _
  · have a := spatialDegree_add_le un
    change spatialDegree u ≤ max (spatialDegree (planeMap q*planeValue S)) (spatialDegree (planeMap p)) at a
    rw [spatialDegree_mul (poly_nonzero _ qn) vn,spatialDegree_algebraMap,
      spatialDegree_algebraMap,plane_degree S vn,max_comm] at a
    simpa only [add_sub_assoc] using a

private theorem square_bound {D : KerD45Data} (S : KerD45Syzygy D) (u m : Fld[X])
    (square : u^2 = S.p.comp (X^2)*m.comp (X^2)) :
    u.natDegree ≤ S.p.natDegree+m.natDegree := by
  by_cases zero : u=0
  · simp [zero]
  have nz : S.p.comp (X^2)*m.comp (X^2) ≠ 0 := square ▸ pow_ne_zero _ zero
  have eq := congrArg natDegree square
  rw [natDegree_pow,natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
    natDegree_comp_X_sq S.p,natDegree_comp_X_sq m] at eq
  omega

theorem p_degree_bound {D : KerD45Data} (S : KerD45Syzygy D) (p : Fld[X])
    (square : p^2 = (D.gj 2*D.gj 0).derivative) :
    p.natDegree ≤ S.p.natDegree+S.M20.natDegree :=
  square_bound S p S.M20 (square.trans (native_Wronskians S).2.1)

theorem r_degree_bound {D : KerD45Data} (S : KerD45Syzygy D) (r : Fld[X])
    (square : r^2 = (D.gj 1*D.gj 0).derivative) :
    r.natDegree ≤ S.p.natDegree+S.M10.natDegree :=
  square_bound S r S.M10 (square.trans (native_Wronskians S).2.2)

/-- The signed degree of the native shifted minor. This preserves denominator
degree even when the rational shifted Wronskian has finite poles. -/
theorem shifted_degree {D : KerD45Data} (S : KerD45Syzygy D) (Pnonzero : S.P0 ≠ 0)
    (q r : Fld[X]) (qn : q ≠ 0)
    (q2 : q^2 = (D.gj 2*D.gj 1).derivative)
    (r2 : r^2 = (D.gj 1*D.gj 0).derivative) :
    (S.P0.natDegree : ℤ) =
      spatialDegree (Evalue S q r) - q.natDegree + 4194304 + 3*S.p.natDegree := by
  let e : E := (planeMap r + planeMap q*(planeValue S)^2)/(planeMap Ndom)^2
  have en : e ≠ 0 := fun z => nonzero_E S Pnonzero q r qn q2 r2
    (by change planeMap q*e=0; simp [z])
  have mn := poly_nonzero _ locator_nonzero
  have dn := poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
  have h := mapped_native_shifted_minor S (planeMap q) (planeMap r) (planeMap Ndom) e mn
    (by rw [← map_pow,q2]) (by rw [← map_pow,r2]) rfl
  have degrees := congrArg spatialDegree h
  rw [spatialDegree_mul (mul_ne_zero (pow_ne_zero 3 dn) (pow_ne_zero 4 mn)) (pow_ne_zero 2 en),
    spatialDegree_mul (pow_ne_zero 3 dn) (pow_ne_zero 4 mn),spatialDegree_pow dn,
    spatialDegree_pow mn,spatialDegree_pow en,spatialDegree_algebraMap,spatialDegree_algebraMap,
    spatialDegree_algebraMap,natDegree_comp_X_sq S.p,natDegree_comp_X_sq S.P0,locator_degree] at degrees
  have Es : spatialDegree (Evalue S q r)=(q.natDegree : ℤ)+spatialDegree e := by
    change spatialDegree (planeMap q*e)=_
    rw [spatialDegree_mul (poly_nonzero _ qn) en,spatialDegree_algebraMap]
  push_cast at degrees
  omega

/-- Signed determinant degree from the true native discriminant identity. -/
theorem determinant_degree {D : KerD45Data} (S : KerD45Syzygy D) (p q r : Fld[X])
    (p2 : p^2 = (D.gj 2*D.gj 0).derivative)
    (q2 : q^2 = (D.gj 2*D.gj 1).derivative)
    (r2 : r^2 = (D.gj 1*D.gj 0).derivative) :
    (S.Q2.natDegree : ℤ) = spatialDegree (kval p q r)+4194304-2*S.p.natDegree := by
  have mn := poly_nonzero _ locator_nonzero
  have dn := poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.hp)
  have qn := poly_nonzero _ (mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero)
  have kn := nonzero_k S p q r p2 q2 r2
  have sat : (planeMap Ndom)^2*kval p q r = (planeMap p)^2+planeMap q*planeMap r := by
    unfold kval
    field_simp
  have h := mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r)
    (planeMap Ndom) (kval p q r)
    (by rw [← map_pow,p2]) (by rw [← map_pow,q2]) (by rw [← map_pow,r2]) sat
  have degrees := congrArg spatialDegree h
  rw [spatialDegree_mul (pow_ne_zero 4 mn) (pow_ne_zero 2 kn),
    spatialDegree_mul (pow_ne_zero 2 dn) qn,spatialDegree_pow mn,spatialDegree_pow kn,
    spatialDegree_pow dn,spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
    natDegree_comp_X_sq S.p,natDegree_comp_X_sq S.Q2,locator_degree] at degrees
  push_cast at degrees
  omega


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields

end Merged_BetaKernelNonzeroFields

-- merged module BetaKernelNonzeroBoundRows
section Merged_BetaKernelNonzeroBoundRows
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407Table4NonK B6407NativePlace
open B6407ExteriorNative B6407TerminalResultant
open BetaKernel.NonzeroP0

set_option maxHeartbeats 4000000
set_option maxRecDepth 8500

local notation "Fld" => BinaryIRSProfile.Field
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] pointA

structure Geometry {D : KerD45Data} (S : KerD45Syzygy D) where
  p : Fld[X]
  q : Fld[X]
  r : Fld[X]
  R : E
  scale : Fld
  pSquare : p^2 = (D.gj 2*D.gj 0).derivative
  qSquare : q^2 = (D.gj 2*D.gj 1).derivative
  rSquare : r^2 = (D.gj 1*D.gj 0).derivative
  qNonzero : q ≠ 0
  RNonzero : R ≠ 0
  scaleNonzero : scale ≠ 0
  fourth : (planeMap q*planeValue S+planeMap p)^2 =
    (planeMap Ndom)^2 * polarValue (D:=D) R scale

noncomputable def withFieldA {D : KerD45Data} {S : KerD45Syzygy D}
    (G : Geometry S) (x : Assignment) : Assignment :=
  {x with
    a := (D.gj 2).natDegree
    r := spatialDegree G.R
    k := spatialDegree (kval G.p G.q G.r)
    «E» := spatialDegree (Evalue S G.q G.r)
    eps := max 0 ((spatialDegree (planeValue S) : ℚ)-1048575)
    ph := (G.q.natDegree : ℚ)-1048576
  }

structure VerifiedFieldRows (x : Assignment) : Prop where
  h59 : x.eps = max 0 (2097152 * (x.z10-x.z9)-1048575)
  h60 : 1048576+x.ph = 2097152*(x.z9/2+x.z12)
  h61 : x.k+4194304 ≤ max (2*(2097152*(x.z9/2+x.z13)))
    ((1048576+x.ph)+2097152*(x.z9/2+x.z14))
  h62 : x.«E»-(1048576+x.ph)+4194304 ≤ max (2097152*(x.z9/2+x.z14))
    ((1048576+x.ph)+2*(2097152*(x.z10-x.z9)))
  h63 : 2097152+x.a+2*x.r ≤ max (2097152*(x.z9/2+x.z13))
    ((1048576+x.ph)+2097152*(x.z10-x.z9))
  h64 : 2097152*(x.z2+x.z16+3*x.z3+x.z17) ≤
    (x.«E»-(1048576+x.ph))+4194304+(3/2)*(2097152*x.z9)
  h65 : 2097152*(x.z1+4*x.z2+8*x.z3+(-x.z15)+(-2)*x.z16+(-2)*x.z17) ≤
    (4194304+x.k)-2097152*x.z9
  h66 : x.k ≤ max x.«E» (2*x.a+4*x.r)
  h67 : 2*x.a+4*x.r ≤ max x.k x.«E»

theorem field_rows {D : KerD45Data} {S : KerD45Syzygy D}
    (G : Geometry S) (Pnonzero : S.P0 ≠ 0) (other : Assignment) :
    VerifiedFieldRows (withTableA S (withFieldA G other)) := by
  have c := coordinatesA S
  dsimp only at c
  rcases c with ⟨_,c1,c2,c3,_,_,_,_,_,c9,c10,_,_,c13,c14,c15,c16,c17,_⟩
  have qp := q_coordinate S G.q G.qNonzero G.qSquare
  have pp : (G.p.natDegree : ℚ) ≤ 2097152*(pointA S 9/2+pointA S 13) := by
    have h : (G.p.natDegree : ℚ) ≤ S.p.natDegree+S.M20.natDegree := by
      exact_mod_cast p_degree_bound S G.p G.pSquare
    rw [c9,c13]
    norm_num [N]
    linarith only [h]
  have rp : (G.r.natDegree : ℚ) ≤ 2097152*(pointA S 9/2+pointA S 14) := by
    have h : (G.r.natDegree : ℚ) ≤ S.p.natDegree+S.M10.natDegree := by
      exact_mod_cast r_degree_bound S G.r G.rSquare
    rw [c9,c14]
    norm_num [N]
    linarith only [h]
  have dp : 2097152*(pointA S 10-pointA S 9) =
      (S.R.natDegree : ℚ)-2*S.p.natDegree := by
    rw [c9,c10]
    norm_num [N]
    ring
  have En := nonzero_E S Pnonzero G.q G.r G.qNonzero G.qSquare G.rSquare
  have kn := nonzero_k S G.p G.q G.r G.pSquare G.qSquare G.rSquare
  constructor
  · exact plane_excess_coordinate S
  · change 1048576+((G.q.natDegree : ℚ)-1048576) =
      2097152*(pointA S 9/2+pointA S 12)
    linarith only [qp]
  · have h : (spatialDegree (kval G.p G.q G.r) : ℚ)+4194304 ≤
        max (2*(G.p.natDegree : ℚ)) ((G.q.natDegree : ℚ)+G.r.natDegree) := by
      exact_mod_cast k_degree_bound G.p G.q G.r kn
    change (spatialDegree (kval G.p G.q G.r) : ℚ)+4194304 ≤
      max (2*(2097152*(pointA S 9/2+pointA S 13)))
        ((1048576+((G.q.natDegree : ℚ)-1048576))+2097152*(pointA S 9/2+pointA S 14))
    exact h.trans (max_le_max (by linarith only [pp]) (by linarith only [rp]))
  · have h : (spatialDegree (Evalue S G.q G.r) : ℚ) - G.q.natDegree + 4194304 ≤
        max (G.r.natDegree : ℚ) ((G.q.natDegree : ℚ)+2*((S.R.natDegree : ℚ)-2*S.p.natDegree)) := by
      exact_mod_cast E_degree_bound S G.q G.r G.qNonzero En
    change (spatialDegree (Evalue S G.q G.r) : ℚ)-(1048576+((G.q.natDegree : ℚ)-1048576))+4194304 ≤
      max (2097152*(pointA S 9/2+pointA S 14))
        ((1048576+((G.q.natDegree : ℚ)-1048576))+2*(2097152*(pointA S 10-pointA S 9)))
    rw [show (1048576 : ℚ)+((G.q.natDegree : ℚ)-1048576) = (G.q.natDegree : ℚ) by ring,dp]
    exact h.trans (max_le_max rp le_rfl)
  · have h : 2097152+(D.gj 2).natDegree+2*(spatialDegree G.R : ℚ) ≤
        max (G.p.natDegree : ℚ) ((G.q.natDegree : ℚ)+(S.R.natDegree : ℚ)-2*S.p.natDegree) := by
      exact_mod_cast pole_degree_bound S G.p G.q G.R G.scale G.qNonzero G.RNonzero G.scaleNonzero G.fourth
    change 2097152+(D.gj 2).natDegree+2*(spatialDegree G.R : ℚ) ≤
      max (2097152*(pointA S 9/2+pointA S 13))
        ((1048576+((G.q.natDegree : ℚ)-1048576))+2097152*(pointA S 10-pointA S 9))
    rw [dp]
    exact h.trans (max_le_max pp (by ring_nf; exact le_rfl))
  · have d : (S.P0.natDegree : ℚ) =
        (spatialDegree (Evalue S G.q G.r) : ℚ)-G.q.natDegree+4194304+3*S.p.natDegree := by
      exact_mod_cast shifted_degree S Pnonzero G.q G.r G.qNonzero G.qSquare G.rSquare
    have lb : (D.n2 : ℚ)+S.n2U+(3*D.n3+S.n3U)+2*D.nt ≤ S.P0.natDegree := by
      exact_mod_cast S.P0_U_bound Pnonzero
    have nt : (0 : ℚ) ≤ D.nt := by positivity
    change 2097152*(pointA S 2+pointA S 16+3*pointA S 3+pointA S 17) ≤
      ((spatialDegree (Evalue S G.q G.r) : ℚ)-(1048576+((G.q.natDegree : ℚ)-1048576)))+
        4194304+(3/2)*(2097152*pointA S 9)
    rw [c2,c16,c3,c17,c9]
    norm_num [N]
    linarith only [d,lb,nt]
  · have d : (S.Q2.natDegree : ℚ) =
        (spatialDegree (kval G.p G.q G.r) : ℚ)+4194304-2*S.p.natDegree := by
      exact_mod_cast determinant_degree S G.p G.q G.r G.pSquare G.qSquare G.rSquare
    have lb : (((D.n1-S.n1U)+(4*D.n2-2*S.n2U)+(8*D.n3-2*S.n3U)+4*D.nt : ℕ) : ℚ) ≤
        S.Q2.natDegree := by exact_mod_cast S.Q2_U_bound
    have U := S.U_counts_ineqs
    push_cast [Nat.cast_sub U.1,
      Nat.cast_sub (by have := U.2.1; omega : 2*S.n2U ≤ 4*D.n2),
      Nat.cast_sub (by have := U.2.2.1; omega : 2*S.n3U ≤ 8*D.n3)] at lb
    have nt : (0 : ℚ) ≤ D.nt := by positivity
    change 2097152*(pointA S 1+4*pointA S 2+8*pointA S 3+(-pointA S 15)+
      (-2)*pointA S 16+(-2)*pointA S 17) ≤
      (4194304+(spatialDegree (kval G.p G.q G.r) : ℚ))-2097152*pointA S 9
    rw [c1,c2,c3,c15,c16,c17,c9]
    norm_num [N]
    linarith only [d,lb,nt]
  · change (spatialDegree (kval G.p G.q G.r) : ℚ) ≤
      max (spatialDegree (Evalue S G.q G.r) : ℚ)
        (2*((D.gj 2).natDegree : ℚ)+4*(spatialDegree G.R : ℚ))
    exact_mod_cast (polar_degree_bounds S G.p G.q G.r G.R G.scale G.RNonzero G.scaleNonzero kn G.fourth).1
  · change 2*((D.gj 2).natDegree : ℚ)+4*(spatialDegree G.R : ℚ) ≤
      max (spatialDegree (kval G.p G.q G.r) : ℚ) (spatialDegree (Evalue S G.q G.r) : ℚ)
    exact_mod_cast (polar_degree_bounds S G.p G.q G.r G.R G.scale G.RNonzero G.scaleNonzero kn G.fourth).2


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.NonzeroFields

end Merged_BetaKernelNonzeroBoundRows
