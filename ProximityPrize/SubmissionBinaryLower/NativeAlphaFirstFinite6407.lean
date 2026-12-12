import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstNative6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4900

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private noncomputable def support (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem sum_extension (u : E) (un : u≠0) (s : Finset L) (h : support (ext u)⊆s) :
    (∑ x∈s,ord x (ext u))=spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

theorem sum_three_credit (D : KerD45Data) (cap : ∀ i,D.k i≤3)
    (s : Finset L) (h : alphaThreeSites D⊆s) :
    (∑ x∈s,alphaThreeCredit D x)=(D.n3:ℤ) := by
  unfold alphaThreeCredit
  rw [←Finset.sum_filter]
  have eq : s.filter (·∈alphaThreeSites D)=alphaThreeSites D := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun a => a.2,fun a => ⟨h a,a⟩⟩
  rw [eq,Finset.sum_const,nsmul_eq_mul,mul_one,alphaThreeSites_card D cap]

/-- Summation of the native first-discriminant order estimate over the
complete signed supports, with the actual three-site credit. -/
theorem native_first_discriminant_signed_sum {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Cn : A.discriminant≠0) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    -5*spatialDegree (nativeShiftedQuotient s q r)≤
      5*spatialDegree (nativeDeterminantValue p q r)+4*spatialDegree A.P+
        2*spatialDegree A.discriminant+spatialDegree A.layer.next+
        23*((D.n0+D.n1:ℕ):ℤ)-21*(D.n3:ℤ) := by
  let u := nativeShiftedQuotient s q r
  let k := nativeDeterminantValue p q r
  let a := support (ext u)∪support (ext k)
  let b := support (ext A.P)∪support (ext A.discriminant)
  let c := support (ext A.layer.next)∪alphaThreeSites D
  let set := (a∪b)∪c
  have uw : support (ext u)⊆set :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have kw : support (ext k)⊆set :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have pw : support (ext A.P)⊆set :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cw : support (ext A.discriminant)⊆set :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have fw : support (ext A.layer.next)⊆set := Finset.subset_union_left.trans Finset.subset_union_right
  have tw : alphaThreeSites D⊆set := Finset.subset_union_right.trans Finset.subset_union_right
  have h := Finset.sum_le_sum (s:=set) (fun x _ =>
    (native_first_discriminant_place A p0 bn qn r p2 q2 r2 Cn cap primitive x).1)
  change (∑ x∈set,-5*ord x (ext u))≤
      ∑ x∈set,(5*ord x (ext k)+4*ord x (ext A.P)+2*ord x (ext A.discriminant)+
        ord x (ext A.layer.next)+23*squarePolarAllowance D x-21*alphaThreeCredit D x) at h
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    ←Finset.mul_sum,←Finset.mul_sum] at h
  rw [sum_extension u (native_shifted_quotient_nonzero s p0 q r q2 r2) set uw,
    sum_extension k (native_determinant_nonzero s p q r p2 q2 r2) set kw,
    sum_extension A.P (A.P_ne_of_discriminant_ne Cn) set pw,
    sum_extension A.discriminant Cn set cw,sum_extension _ A.layer.next_ne _ fw,
    sum_three_credit D cap set tw] at h
  have hlow := sum_allowance_le D set
  linarith only [h,hlow]

theorem native_first_discriminant_pole_degree {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Cn : A.discriminant≠0) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (On : rationalOdd (nativeBetaCoefficient D)≠0) :
    5*(1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D)))≤
      5*spatialDegree (planeMap q*nativeShiftedQuotient s q r)+
      5*spatialDegree (nativeDeterminantValue p q r)+4*spatialDegree A.P+
        2*spatialDegree A.discriminant+spatialDegree A.layer.next+
        23*((D.n0+D.n1:ℕ):ℤ)-21*(D.n3:ℤ) := by
  have h := native_first_discriminant_signed_sum A p0 bn qn r p2 q2 r2 Cn cap primitive
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  rw [spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap,
    native_nonsquare_q_degree bn q qn q2 width On]
  linarith only [h]

theorem native_first_lattice_signed_sum6415 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Cn : A.discriminant≠0) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    -spatialDegree (nativeShiftedQuotient s q r)≤spatialDegree (nativeDeterminantValue p q r)+3*spatialDegree A.discriminant+7*((D.n0+D.n1:ℕ):ℤ)-4*(D.n3:ℤ) ∧
    -5*spatialDegree (nativeShiftedQuotient s q r)≤5*spatialDegree (nativeDeterminantValue p q r)+4*spatialDegree A.P+3*spatialDegree A.discriminant+23*((D.n0+D.n1:ℕ):ℤ)-24*(D.n3:ℤ) := by
  let u := nativeShiftedQuotient s q r
  let k := nativeDeterminantValue p q r
  let a := support (ext u)∪support (ext k)
  let b := support (ext A.P)∪support (ext A.discriminant)
  let c := support (ext A.layer.next)∪alphaThreeSites D
  let set := (a∪b)∪c
  have uw : support (ext u)⊆set :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have kw : support (ext k)⊆set :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have pw : support (ext A.P)⊆set :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cw : support (ext A.discriminant)⊆set :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have fw : support (ext A.layer.next)⊆set := Finset.subset_union_left.trans Finset.subset_union_right
  have tw : alphaThreeSites D⊆set := Finset.subset_union_right.trans Finset.subset_union_right
  have row (x : L) := (native_first_discriminant_place A p0 bn qn r p2 q2 r2 Cn cap primitive x).2
  have s1 := Finset.sum_le_sum (s:=set) (fun x _ => (row x).1)
  have s2 := Finset.sum_le_sum (s:=set) (fun x _ => (row x).2)
  change (∑ x∈set,-ord x (ext u)) ≤ ∑ x∈set,(ord x (ext k)+3*ord x (ext A.discriminant)+7*squarePolarAllowance D x-4*alphaThreeCredit D x) at s1
  change (∑ x∈set,-5*ord x (ext u)) ≤ ∑ x∈set,(5*ord x (ext k)+4*ord x (ext A.P)+3*ord x (ext A.discriminant)+23*squarePolarAllowance D x-24*alphaThreeCredit D x) at s2
  simp only [Finset.sum_neg_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at s1 s2
  rw [sum_extension u (native_shifted_quotient_nonzero s p0 q r q2 r2) set uw,
    sum_extension k (native_determinant_nonzero s p q r p2 q2 r2) set kw,
    sum_extension A.discriminant Cn set cw,sum_three_credit D cap set tw] at s1 s2
  rw [sum_extension A.P (A.P_ne_of_discriminant_ne Cn) set pw] at s2
  have allow := sum_allowance_le D set
  constructor
  · linarith only [s1,allow]
  · linarith only [s2,allow]

theorem native_first_lattice_degree6415 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Cn : A.discriminant≠0) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (On : rationalOdd (nativeBetaCoefficient D)≠0) :
    1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))≤spatialDegree (planeMap q*nativeShiftedQuotient s q r)+spatialDegree (nativeDeterminantValue p q r)+3*spatialDegree A.discriminant+7*((D.n0+D.n1:ℕ):ℤ)-4*(D.n3:ℤ) ∧
    5*(1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D)))≤5*spatialDegree (planeMap q*nativeShiftedQuotient s q r)+5*spatialDegree (nativeDeterminantValue p q r)+4*spatialDegree A.P+3*spatialDegree A.discriminant+23*((D.n0+D.n1:ℕ):ℤ)-24*(D.n3:ℤ) := by
  obtain ⟨h1,h2⟩ := native_first_lattice_signed_sum6415 A p0 bn qn r p2 q2 r2 Cn cap primitive
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  rw [spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap,
    native_nonsquare_q_degree bn q qn q2 width On]
  constructor
  · linarith only [h1]
  · linarith only [h2]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
