import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private noncomputable def support (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem support_sum (u : G) (A : Finset L) (h : support u⊆A) :
    (∑ x∈A,ord x u)=spatialDegree u :=
  sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

/-- Summation of the actual companion and fourth-component finite
pole charges over the full geometric supports. -/
theorem native_general_companion_budgets {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) :
    let J := nativePolarDenDegree S p q
    let k := spatialDegree (nativeDeterminantValue p q r)
    let U := spatialDegree (nativeShiftedQuotient S q r)
    let l : ℤ := (D.n0+D.n1:ℕ)
    (-4*l≤ k+J+U ∧
      2*((ratModel (ext T)).denom.natDegree:ℤ)≤2*k+((D.gj 2).natDegree:ℤ)+6*l) := by
  let a := ext (planeMap (D.gj 2))
  let k := ext (nativeDeterminantValue p q r)
  let U := ext (nativeShiftedQuotient S q r)
  let J := ext (nativePolarQuotient S p q)
  let t := ext T
  let Jden := (ratModel J).denom.roots.toFinset
  let Tden := (ratModel t).denom.roots.toFinset
  have aN := nz _ D.g2_ne_zero
  have kN := native_determinant_nonzero S p q r p2 q2 r2
  have uN := native_shifted_quotient_nonzero S p0 q r q2 r2
  have place (x : L) := native_general_companion_places S p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  constructor
  · let A := (Jden∪support k)∪support U
    have row (x : L) (_ : x∈A) :
        -4*squarePolarAllowance D x≤ ord x k+((-ord x J).toNat:ℤ)+ord x U := by
      have h := (place x).1
      change -4*squarePolarAllowance D x≤ ord x k+max 0 (-ord x J)+ord x U at h
      omega
    have res := Finset.sum_le_sum row
    have jc : Jden⊆A := Finset.subset_union_left.trans Finset.subset_union_left
    have kc : support k⊆A := Finset.subset_union_right.trans Finset.subset_union_left
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,←Nat.cast_sum,
      sum_neg_ord_eq_denom_degree J A jc,support_sum k A kc,support_sum U A Finset.subset_union_right] at res
    have lo := sum_allowance_le D A
    rw [spatialDegree_extend jK _ kN,spatialDegree_extend jK _ uN] at res
    change -4*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree (nativeDeterminantValue p q r)+
      ((ratModel J).denom.natDegree:ℤ)+spatialDegree (nativeShiftedQuotient S q r)
    omega
  · let A := (Tden∪support k)∪support a
    have row (x : L) (_ : x∈A) :
        2*((-ord x t).toNat:ℤ)≤2*ord x k+ord x a+6*squarePolarAllowance D x := by
      have h := (place x).2
      change 2*max 0 (-ord x t)≤2*ord x k+ord x a+6*squarePolarAllowance D x at h
      omega
    have res := Finset.sum_le_sum row
    have tc : Tden⊆A := Finset.subset_union_left.trans Finset.subset_union_left
    have kc : support k⊆A := Finset.subset_union_right.trans Finset.subset_union_left
    rw [←Finset.mul_sum,←Nat.cast_sum,sum_neg_ord_eq_denom_degree t A tc,Finset.sum_add_distrib,
      Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,support_sum k A kc,
      support_sum a A Finset.subset_union_right] at res
    have lo := sum_allowance_le D A
    rw [spatialDegree_extend jK _ kN,spatialDegree_extend jK _ aN,spatialDegree_algebraMap] at res
    change 2*((ratModel t).denom.natDegree:ℤ)≤
      2*spatialDegree (nativeDeterminantValue p q r)+((D.gj 2).natDegree:ℤ)+6*((D.n0+D.n1:ℕ):ℤ)
    omega

theorem native_companion_degree_bound {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (On : rationalOdd (nativeBetaCoefficient D)≠0) :
    1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))≤
      spatialDegree (planeMap q*nativeShiftedQuotient S q r)+spatialDegree (nativeDeterminantValue p q r)+
      (nativePolarDenDegree S p q:ℤ)+4*((D.n0+D.n1:ℕ):ℤ) := by
  have uN := native_shifted_quotient_nonzero S p0 q r q2 r2
  have h := (native_general_companion_budgets S p0 bn p q r qn p2 q2 r2 R T Tn norm cap).1
  rw [spatialDegree_mul (nz _ qn) uN,spatialDegree_algebraMap,
    native_nonsquare_q_degree bn q qn q2 width On]
  omega

theorem native_T_degree_lower {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) :
    -2*spatialDegree T≤2*spatialDegree (nativeDeterminantValue p q r)+
      ((D.gj 2).natDegree:ℤ)+6*((D.n0+D.n1:ℕ):ℤ) := by
  have h := (native_general_companion_budgets S p0 bn p q r qn p2 q2 r2 R T Tn norm cap).2
  rw [←spatialDegree_extend jK T Tn]
  change -2*(((ratModel (ext T)).num.natDegree:ℤ)-(ratModel (ext T)).denom.natDegree)≤_
  have n : 0≤((ratModel (ext T)).num.natDegree:ℤ) := by positivity
  omega

theorem native_T_degree_lower_tight {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) :
    -3*spatialDegree T≤3*spatialDegree (nativeDeterminantValue p q r)+
      ((D.gj 2).natDegree:ℤ)+9*((D.n0+D.n1:ℕ):ℤ) := by
  let a := ext (planeMap (D.gj 2))
  let k := ext (nativeDeterminantValue p q r)
  let t := ext T
  let Tden := (ratModel t).denom.roots.toFinset
  have aN := nz _ D.g2_ne_zero
  have kN := native_determinant_nonzero S p q r p2 q2 r2
  let A := (Tden∪support k)∪support a
  have row (x : L) (_ : x∈A) :
      3*((-ord x t).toNat:ℤ)≤3*ord x k+ord x a+9*squarePolarAllowance D x := by
    have h := native_general_T_place_tight S p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
    change 3*max 0 (-ord x t)≤3*ord x k+ord x a+9*squarePolarAllowance D x at h
    omega
  have res := Finset.sum_le_sum row
  have tc : Tden⊆A := Finset.subset_union_left.trans Finset.subset_union_left
  have kc : support k⊆A := Finset.subset_union_right.trans Finset.subset_union_left
  rw [←Finset.mul_sum,←Nat.cast_sum,sum_neg_ord_eq_denom_degree t A tc,Finset.sum_add_distrib,
    Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,support_sum k A kc,
    support_sum a A Finset.subset_union_right] at res
  have lo := sum_allowance_le D A
  rw [spatialDegree_extend jK _ kN,spatialDegree_extend jK _ aN,spatialDegree_algebraMap] at res
  rw [←spatialDegree_extend jK T Tn]
  change -3*(((ratModel t).num.natDegree:ℤ)-(ratModel t).denom.natDegree)≤_
  have n : 0≤((ratModel t).num.natDegree:ℤ) := by positivity
  omega

theorem native_T_degree_lower_no_a {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) :
    -spatialDegree T≤ spatialDegree (nativeDeterminantValue p q r)+
      3*((D.n0+D.n1:ℕ):ℤ) := by
  let k := ext (nativeDeterminantValue p q r)
  let t := ext T
  let Tden := (ratModel t).denom.roots.toFinset
  have kN := native_determinant_nonzero S p q r p2 q2 r2
  let A := Tden∪support k
  have row (x : L) (_ : x∈A) :
      ((-ord x t).toNat:ℤ)≤ ord x k+3*squarePolarAllowance D x := by
    have h := native_general_T_place_no_a S p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
    change max 0 (-ord x t)≤ ord x k+3*squarePolarAllowance D x at h
    omega
  have res := Finset.sum_le_sum row
  rw [←Nat.cast_sum,sum_neg_ord_eq_denom_degree t A Finset.subset_union_left,Finset.sum_add_distrib,
    ←Finset.mul_sum,support_sum k A Finset.subset_union_right] at res
  have lo := sum_allowance_le D A
  rw [spatialDegree_extend jK _ kN] at res
  rw [←spatialDegree_extend jK T Tn]
  change -(((ratModel t).num.natDegree:ℤ)-(ratModel t).denom.natDegree)≤_
  have n : 0≤((ratModel t).num.natDegree:ℤ) := by positivity
  omega

theorem native_T_degree_lower_no_a_three {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) :
    -spatialDegree T+4*(D.n3:ℤ)≤ spatialDegree (nativeDeterminantValue p q r)+
      3*((D.n0+D.n1:ℕ):ℤ) := by
  let k := ext (nativeDeterminantValue p q r)
  let t := ext T
  let Tden := (ratModel t).denom.roots.toFinset
  have kN := native_determinant_nonzero S p q r p2 q2 r2
  let A := (Tden∪support k)∪threePolarNodes D
  have row (x : L) (_ : x∈A) :
      ((-ord x t).toNat:ℤ)+4*threeSiteIndicator D x≤ ord x k+3*squarePolarAllowance D x := by
    have h := native_general_T_place_no_a_three S p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
    change max 0 (-ord x t)+4*threeSiteIndicator D x≤ ord x k+3*squarePolarAllowance D x at h
    omega
  have res := Finset.sum_le_sum row
  have tc : Tden⊆A := Finset.subset_union_left.trans Finset.subset_union_left
  have kc : support k⊆A := Finset.subset_union_right.trans Finset.subset_union_left
  rw [Finset.sum_add_distrib,←Nat.cast_sum,sum_neg_ord_eq_denom_degree t A tc,
    ←Finset.mul_sum,sum_threeSiteIndicator_eq D cap A Finset.subset_union_right,
    Finset.sum_add_distrib,←Finset.mul_sum,support_sum k A kc] at res
  have lo := sum_allowance_le D A
  rw [spatialDegree_extend jK _ kN] at res
  rw [←spatialDegree_extend jK T Tn]
  change -(((ratModel t).num.natDegree:ℤ)-(ratModel t).denom.natDegree)+4*(D.n3:ℤ)≤_
  have n : 0≤((ratModel t).num.natDegree:ℤ) := by positivity
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
