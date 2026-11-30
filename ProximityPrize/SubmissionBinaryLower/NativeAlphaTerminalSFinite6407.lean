import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSSpecial6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSOrdinary6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstFinite6407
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

private noncomputable def orderOneSites (D : KerD45Data) : Finset L :=
  (Finset.univ.filter fun i : I => D.k i=1).map
    (⟨fun i => jK (BinaryIRSProfile.domain i),
      (jK).injective.comp BinaryIRSProfile.domain.injective⟩)

private noncomputable def orderOneCredit (D : KerD45Data) (x : L) : ℤ :=
  if x∈orderOneSites D then 1 else 0

private theorem sum_one_credit (D : KerD45Data) (s : Finset L) (h : orderOneSites D⊆s) :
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
