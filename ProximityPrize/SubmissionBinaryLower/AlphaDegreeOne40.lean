import ProximityPrize.SubmissionBinaryLower.DegreeOne40
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)


def degreeOneMark (D : KerD45Data) (i : I) : Prop :=
  D.k i=2 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 ∧
  (D.gj 1).derivative.eval (BinaryIRSProfile.domain i)=0

noncomputable def degreeOneCredit (D : KerD45Data) (x : L) : ℤ :=
  terminalSiteCredit (degreeOneMark D) x

theorem degreeOneCredit_nonneg (D : KerD45Data) (x : L) : 0 ≤ degreeOneCredit D x := by
  unfold degreeOneCredit terminalSiteCredit
  split <;> decide

theorem sum_degreeOneCredit_le (D : KerD45Data) (s : Finset L) :
    (∑ x∈s,degreeOneCredit D x)≤(B6407LowTangent.nativeDegreeOne D:ℤ) := by
  unfold degreeOneCredit terminalSiteCredit
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have sub : s.filter (·∈terminalMarkedSites (degreeOneMark D)) ⊆
      terminalMarkedSites (degreeOneMark D) := fun _ h => (Finset.mem_filter.mp h).2
  have card := Finset.card_le_card sub
  rw [terminalMarkedSites,Finset.card_map] at card
  have eq : (Finset.univ.filter (degreeOneMark D)).card = B6407LowTangent.nativeDegreeOne D := by
    unfold B6407LowTangent.nativeDegreeOne
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, degreeOneMark]
  rw [eq] at card
  exact_mod_cast card

private theorem mark_of_middle {D : KerD45Data} {i : I} (exc : terminalExceptional D i)
    (mid : 1 ≤ ord (jK (BinaryIRSProfile.domain i)) (ext (planeMap (D.gj 1))) -
      ord (jK (BinaryIRSProfile.domain i)) (ext (planeMap Ndom))) : degreeOneMark D i := by
  have hf : i∈nativeExceptionalTwoSites D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,exc⟩
  rw [nativeExceptionalTwoSites_fibre] at hf
  refine ⟨exc.1,(Finset.mem_filter.mp hf).2.2,?_⟩
  have hn : Ndom ≠ 0 := by
    intro h
    have := locator_degree
    rw [h,natDegree_zero] at this
    omega
  have hp := (rootMultiplicity_pos hn).mpr (locator_root i)
  unfold planeMap at mid
  rw [ord_extend_algebraMap,ord_extend_algebraMap] at mid
  by_cases hd : (D.gj 1).derivative=0
  · rw [hd,eval_zero]
  have h := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
    (D.gj 1) (BinaryIRSProfile.domain i) hd
  exact (rootMultiplicity_pos hd).mp (by omega)

theorem degreeOneCredit_forced {D : KerD45Data} {x : L} {kind : TerminalSiteKind}
    {n : TerminalPointNumbers} (site : TerminalSiteAt D x kind)
    (mid : n.middle=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)))
    (pr : TerminalPointRows kind n)
    (lo : kind.lowAllowance=0) (v : kind.threeCredit=0)
    (lead : n.leading=1) (e : n.finalSource=1) (hg : 0<n.secondNumerator) :
    degreeOneCredit D x=1 := by
  have positive : 1≤n.firstCoefficient := by
    have a := pr.source_lower
    have b := pr.second_factor
    omega
  have positive' : 1≤n.middle := by
    have a := pr.first_factor
    have b := pr.first_source_simple
    omega
  have k : kind=.exception := by
    cases kind with
    | exterior => have := pr.exteriorY1 rfl hg; omega
    | high => have := pr.high_leading rfl; omega
    | exception => rfl
    | three => contradiction
    | one => contradiction
    | zero => contradiction
  subst kind
  cases site with
  | exception i eq exc =>
    rw [mid,eq] at positive'
    rw [degreeOneCredit,terminalSiteCredit_at (degreeOneMark D) i x eq,
      ite_eq_left (mark_of_middle exc positive')]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
