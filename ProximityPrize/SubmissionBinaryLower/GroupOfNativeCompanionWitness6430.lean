import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstNative6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSSpecial6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstDeep6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPlaneOrders6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHighThreeProfile6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalOrderOne6407

-- Source unit NativeAlphaFirstFinite6407.lean
section UnitOfNativeAlphaFirstFinite6407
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
    native_first_discriminant_place A p0 bn qn r p2 q2 r2 Cn cap primitive x)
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
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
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

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaFirstFinite6407

-- Source unit NativeAlphaTerminalSFinite6407.lean
section UnitOfNativeAlphaTerminalSFinite6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open scoped Classical
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative B6407TerminalCompanion
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4200
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

noncomputable def orderOneSites (D : KerD45Data) : Finset L :=
  (Finset.univ.filter fun i : I => D.k i=1).map
    (⟨fun i => jK (BinaryIRSProfile.domain i),
      (jK).injective.comp BinaryIRSProfile.domain.injective⟩)

noncomputable def orderOneCredit (D : KerD45Data) (x : L) : ℤ :=
  if x∈orderOneSites D then 1 else 0

theorem sum_one_credit (D : KerD45Data) (s : Finset L) (h : orderOneSites D⊆s) :
    (∑ x∈s,orderOneCredit D x)=(D.n1:ℤ) := by
  unfold orderOneCredit
  rw [←Finset.sum_filter]
  have eq : s.filter (·∈orderOneSites D)=orderOneSites D := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun a => a.2,fun a => ⟨h a,a⟩⟩
  rw [eq,Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold orderOneSites KerD45Data.n1
  rw [Finset.card_map]
private theorem credit_at_node (D : KerD45Data) (j : I) (x : L)
    (ix : x=jK (BinaryIRSProfile.domain j)) :
    orderOneCredit D x=(if D.k j=1 then 1 else 0) := by
  unfold orderOneCredit orderOneSites
  have iff : x∈Finset.map (⟨fun i : I => jK (BinaryIRSProfile.domain i),
      (jK).injective.comp BinaryIRSProfile.domain.injective⟩)
      (Finset.univ.filter fun i : I => D.k i=1) ↔ D.k j=1 := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a,ha,hx⟩
      change jK (BinaryIRSProfile.domain a)=x at hx
      rw [ix] at hx
      have eq := BinaryIRSProfile.domain.injective ((jK).injective hx)
      subst a
      exact (Finset.mem_filter.mp ha).2
    · intro k
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩,ix.symm⟩
  simp only [iff]

theorem NativeAlphaData.TerminalData.S_order_lower {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    {r : K[X]} (data : A.TerminalData B r)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    4*alphaThreeCredit D x-3*squarePolarAllowance D x+orderOneCredit D x≤ord x (ext data.S) := by
  have lower := data.ordinary_S_order A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  by_cases node : ∃ j : I, x=jK (BinaryIRSProfile.domain j)
  · obtain ⟨j,ix⟩ := node
    rw [alphaThreeCredit_at D j x ix,credit_at_node D j x ix]
    by_cases three : D.k j=3
    · have lower := data.order_three_S_order A B p2 q2 r2 j three (primitive j) x ix
      have nonneg : 0≤squarePolarAllowance D x := by unfold squarePolarAllowance; split <;> omega
      simp only [three,show (3:ℕ)≠1 by decide,ite_true,ite_false]
      omega
    by_cases one : D.k j=1
    · have lower := data.order_one_S_order A B bn qn p2 q2 r2 j one x ix
      have al : squarePolarAllowance D x=1 := by
        unfold squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      simp only [one,show (1:ℕ)≠3 by decide,ite_true,ite_false,al]
      omega
    simp only [three,one,ite_false]
    omega
  · rw [alphaThreeCredit_exterior D x node]
    have zero : orderOneCredit D x=0 := by
      unfold orderOneCredit orderOneSites
      apply if_neg
      intro h
      obtain ⟨j,_,h⟩ := Finset.mem_map.mp h
      exact node ⟨j,h.symm⟩
    rw [zero]
    omega

theorem NativeAlphaData.TerminalData.S_order_lower_basic {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    {r : K[X]} (data : A.TerminalData B r)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    4*alphaThreeCredit D x-3*squarePolarAllowance D x≤ord x (ext data.S) := by
  have h := data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  have z : 0≤orderOneCredit D x := by unfold orderOneCredit; split <;> decide
  linarith only [h,z]

theorem NativeAlphaData.TerminalData.S_degree_lower {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    {r : K[X]} (data : A.TerminalData B r)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    4*(D.n3:ℤ)-2*(D.n1:ℤ)-3*(D.n0:ℤ)≤spatialDegree data.S := by
  classical
  let u := ext data.S
  let support := (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
  let s := support∪(alphaThreeSites D∪orderOneSites D)
  have sub : support⊆s := Finset.subset_union_left
  have ief : orderOneSites D⊆s := Finset.subset_union_right.trans Finset.subset_union_right
  have tri : alphaThreeSites D⊆s := Finset.subset_union_left.trans Finset.subset_union_right
  have ord := sum_ord_eq_intDegree u s (Finset.subset_union_left.trans sub) (Finset.subset_union_right.trans sub)
  change (∑ x∈s, B6407NativePlace.ord x (ext data.S))=spatialDegree (ext data.S) at ord
  rw [spatialDegree_extend jK data.S data.S_ne] at ord
  have bb := Finset.sum_le_sum (s:=s) (fun x _ => data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,
    ord,sum_three_credit D cap s tri,sum_one_credit D s ief] at bb
  have allowance := sum_allowance_le D s
  push_cast at allowance
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaTerminalSFinite6407

-- Source unit NativeCompanionWitness6430.lean
section UnitOfNativeCompanionWitness6430
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private theorem extended_ne6430 (p : K[X]) (pn : p≠0) : ext (planeMap p)≠0 :=
  (_root_.map_ne_zero ext).mpr (fun z =>
    pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)))

theorem one_allowance6430 (D : KerD45Data) (x : L) :
    0 ≤ orderOneCredit D x ∧ orderOneCredit D x ≤ squarePolarAllowance D x := by
  unfold orderOneCredit squarePolarAllowance
  split
  · rename_i hx
    obtain ⟨j,hj,ix⟩ := Finset.mem_map.mp hx
    have one := (Finset.mem_filter.mp hj).2
    have mem : x ∈ squarePolarLowNodes D :=
      Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix⟩
    rw [if_pos mem]; decide
  · split <;> decide

/-- A shift by a constant preserves the pole and its exact order. -/
private theorem change_shift6430 (v : E) (x : L) (y z : K) (m : ℤ) (pos : 0 < m)
    (vn : ext (v+planeMap (C y)) ≠ 0) (vo : ord x (ext (v+planeMap (C y))) = -m) :
    ext (v+planeMap (C z)) ≠ 0 ∧ ord x (ext (v+planeMap (C z))) = -m := by
  have eq : ext (v+planeMap (C z)) = ext (v+planeMap (C y))+ext (planeMap (C (z-y))) := by
    rw [map_sub,map_sub,map_sub,map_add,map_add]; ring
  rw [eq]
  by_cases h : ext (planeMap (C (z-y)))=0
  · rw [h,add_zero]; exact ⟨vn,vo⟩
  obtain ⟨n,o⟩ := ord_add_of_lt x vn h (by rw [vo,extended_constant_order]; omega)
  exact ⟨n,o.trans vo⟩

/-- Differentiating a multiple of the square leaves a root even for the zero multiple. -/
private theorem double_shift6430 (x : L) (u : K) (ix : x=jK u) (a c w : K[X])
    (hc : (X-C u)^2 ∣ c) (hw : w^2=(a*c).derivative) :
    ext (planeMap w)=0 ∨ 1 ≤ ord x (ext (planeMap w)) := by
  obtain ⟨d,hd⟩ := hc
  have vanish : w.eval u=0 := by
    have he := congrArg (Polynomial.eval u) hw
    rw [hd,eval_pow,show a*((X-C u)^2*d)=(X-C u)^2*(a*d) by ring,
      derivative_mul,derivative_pow] at he
    simpa using he
  by_cases wz : w=0
  · left; rw [wz,map_zero,map_zero]
  right
  rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
  have hv : 0 < w.rootMultiplicity u := (rootMultiplicity_pos wz).mpr vanish
  omega

-- Use the determinant budget of NativeAlphaFirstPlaneOrders6407 at an arbitrary integer.
private theorem determinant_budget6430 (x : L) {p q r M k : FractionRing L[X]}
    (qn : q≠0) (Mn : M≠0) (kn : k≠0)
    (det : M^2*k=p^2+q*r) (s : ℤ)
    (pB : p=0 ∨ s≤2*ord x p) (rB : r=0 ∨ s≤ord x q+ord x r) :
    s-2*ord x M≤ord x k := by
  have pb : p^2=0 ∨ s≤ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    rw [ord_pow x z]
    exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
  have qb : q*r=0 ∨ s≤ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (rB.resolve_left z)
  have m := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pb qb
  rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn] at m
  omega

/-- At a one-site with regular leading coefficient the determinant pays one more than
the pole order. The shift used in the pole witness need not be the node value. -/
theorem one_determinant6430 {D : KerD45Data} (s : KerD45Syzygy D)
    (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (x : L) (y : K) (e m : ℤ)
    (me : ord x (ext (planeMap Ndom))=e) (m0 : 0≤m)
    (mq : m ≤ 2*ord x (ext (planeMap q)))
    (positive : 0 < m → ext (planeValue s+planeMap (C y))≠0 ∧
      ord x (ext (planeValue s+planeMap (C y)))=e-squarePolarAllowance D x-m)
    (b : orderOneCredit D x=1) (a : ord x (ext (planeMap (D.gj 2)))=0) :
    m+1 ≤ ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x+
      2*squarePolarAllowance D x := by
  have mem : x ∈ orderOneSites D := by
    by_contra h
    rw [orderOneCredit,if_neg h] at b; omega
  obtain ⟨j,hj,hx⟩ := Finset.mem_map.mp mem
  have ix : x=jK (BinaryIRSProfile.domain j) := hx.symm
  have one : D.k j=1 := (Finset.mem_filter.mp hj).2
  have ic : squarePolarAllowance D x=1 := if_pos
    (Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩)
  have cc : alphaThreeCredit D x=0 := (alphaThreeCredit_at D j x ix).trans (if_neg (by omega))
  have loc : ord x (ext (planeMap Ndom))=1 := square_polar_order_locator x ⟨j,ix⟩
  have mn : ext (planeMap Ndom)≠0 := extended_ne6430 _ (fun h => by
    have hd := locator_degree
    rw [h,natDegree_zero] at hd; omega)
  have kn := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
  let z := C (D.y j)
  let P := ext (planeMap (p+q*z))
  let J := ext (planeMap (r+q*z^2))
  have both : (P=0 ∨ m+1≤2*ord x P) ∧
      (J=0 ∨ m+1≤ord x (ext (planeMap q))+ord x J) := by
    by_cases hm : 0<m
    · obtain ⟨vn,vo⟩ := positive hm
      have ee : e=1 := me.symm.trans loc
      rw [ee,ic,sub_self,zero_sub] at vo
      obtain ⟨vn',vo'⟩ := change_shift6430 (planeValue s) x y (D.y j) m hm vn vo
      obtain ⟨hp,hr⟩ := native_order_one_mixed_extension s j one p q r p2 q2 r2 x ix vn'
      rw [vo'] at hp hr
      dsimp only [P,J,z]
      exact ⟨hp.imp_right (by omega),hr.imp_right (by omega)⟩
    · have reg : (D.gj 2).eval (BinaryIRSProfile.domain j)≠0 := by
        rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at a
        intro h
        have hj' : 0 < (D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j) :=
          (rootMultiplicity_pos D.g2_ne_zero).mpr h
        omega
      have dbl := B6407OrderOneProfile.order_one_double_of_fourth_normal_form s j one reg R T norm
      obtain ⟨pp,rr⟩ := native_shifted_wronskians p q r z p2 q2 r2
      have hp := double_shift6430 x _ ix _ _ _ dbl pp
      have hr := double_shift6430 x _ ix _ _ _ dbl rr
      dsimp only [P,J]
      exact ⟨hp.imp_right (by omega),hr.imp_right (by omega)⟩
  have bound := determinant_budget6430 x (extended_ne6430 _ qn) mn kn
    (native_terminal_shifted_determinant p q r z) (m+1) both.1 both.2
  rw [cc,ic]
  omega

/-- A one-site at the lowest determinant order forces the shifted plane to fit.
The polar equation then rules out a pole of R at a simple leading root. -/
theorem one_regular39 {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}
    (A : NativeAlphaData s p q R T) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (x : L) (b : orderOneCredit D x=1)
    (a : ord x (ext (planeMap (D.gj 2)))=1)
    (k : ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x= -2) :
    0 ≤ ord x (ext R) := by
  have mem : x ∈ orderOneSites D := by
    by_contra h
    rw [orderOneCredit,if_neg h] at b; omega
  obtain ⟨j,hj,hx⟩ := Finset.mem_map.mp mem
  have ix : x=jK (BinaryIRSProfile.domain j) := hx.symm
  have one : D.k j=1 := (Finset.mem_filter.mp hj).2
  have cc : alphaThreeCredit D x=0 := (alphaThreeCredit_at D j x ix).trans (if_neg (by omega))
  have loc : ord x (ext (planeMap Ndom))=1 := square_polar_order_locator x ⟨j,ix⟩
  have mn : ext (planeMap Ndom)≠0 := extended_ne6430 _ (fun h => by
    have hd := locator_degree
    rw [h,natDegree_zero] at hd; omega)
  have kn := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
  let z := C (D.y j)
  let P := ext (planeMap (p+q*z))
  let V := ext (planeValue s+planeMap z)
  let Q := ext (planeMap q)
  have q0 : 0 ≤ ord x Q := by unfold Q; rw [extended_polynomial_order]; positivity
  have qn' := extended_ne6430 _ qn
  have fit : Q*V=0 ∨ 1≤ord x (Q*V) := by
    by_cases zero : V=0
    · left; rw [zero,mul_zero]
    right
    rw [ord_mul x qn' zero]
    change 1 ≤ ord x Q + ord x V
    by_contra! low
    obtain ⟨hp,hr⟩ := native_order_one_mixed_extension s j one p q r p2 q2 r2 x ix zero
    change P=0 ∨ 1 ≤ 2*ord x P + ord x V at hp
    change _ = 0 ∨ 1 ≤ 2*ord x (ext (planeMap (r+q*z^2))) + ord x V at hr
    have h := determinant_budget6430 x qn' mn kn (native_terminal_shifted_determinant p q r z)
      1 (hp.imp_right (by intro w; change 1≤2*ord x P; omega))
      (hr.imp_right (by intro w; change 1≤ord x Q + ord x (ext (planeMap (r+q*z^2))); omega))
    clear * - h k cc loc
    omega
  have ph : P=0 ∨ 1≤ord x P := by
    by_cases zero : p+q*z=0
    · left; unfold P; rw [zero,map_zero,map_zero]
    right
    have va : (D.gj 2).eval (BinaryIRSProfile.domain j)=0 := by
      rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at a
      exact (rootMultiplicity_pos D.g2_ne_zero).mp (by omega)
    have vc : (D.f1.eval z).eval (BinaryIRSProfile.domain j)=0 := by
      have dv : (X-C (BinaryIRSProfile.domain j))^(2*D.k j-1) ∣ D.f1.eval z := native_shifted_slope_contact j
      rw [one,show 2*(1:ℕ)-1=1 by decide,pow_one] at dv
      exact dvd_iff_isRoot.mp dv
    have vanish : (p+q*z).eval (BinaryIRSProfile.domain j)=0 := by
      have h := congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
        (native_shifted_wronskians p q r z p2 q2 r2).1
      rw [eval_pow,derivative_mul] at h
      simpa [eval_add,eval_mul,va,vc] using h
    have h := (rootMultiplicity_pos zero).mpr vanish
    unfold P
    rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
    omega
  let γ := ext (planeMap (C A.gamma))
  have gn : γ≠0 := extended_ne6430 _ (C_ne_zero.mpr A.gamma_ne)
  have go : ord x γ=0 := extended_constant_order x _
  have rn := (_root_.map_ne_zero ext).mpr Rn
  have an := extended_ne6430 _ D.g2_ne_zero
  have eq : Q*V+P=ext (planeMap Ndom)*ext (planeMap (D.gj 2))*(γ*ext R)^2 := by
    simpa only [Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext (A.shifted_odd_plane_equations qn (D.y j)).1
  have w := general_ord_add_lower x (eq.symm ▸ mul_ne_zero (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn))) fit ph
  rw [eq,ord_mul x (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn)),ord_mul x mn an,
    ord_pow x (mul_ne_zero gn rn),ord_mul x gn rn] at w
  clear * - w a go loc
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeCompanionWitness6430
