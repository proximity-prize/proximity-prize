import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstFinite6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceOddClassify6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6401Params B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)

private noncomputable def geometricNode : I ↪ L :=
  ⟨fun i => jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩

noncomputable def terminalMarkedSites (mark : I→Prop) : Finset L :=
  (Finset.univ.filter mark).map geometricNode

noncomputable def terminalSiteCredit (mark : I→Prop) (x : L) : ℤ :=
  if x∈terminalMarkedSites mark then 1 else 0

theorem terminalSiteCredit_at (mark : I→Prop) (i : I) (x : L)
    (ix : x=jK (BinaryIRSProfile.domain i)) :
    terminalSiteCredit mark x=(if mark i then 1 else 0) := by
  have e : x∈terminalMarkedSites mark ↔ mark i := by
    unfold terminalMarkedSites
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j,hj,hx⟩
      have e : geometricNode j=geometricNode i := hx.trans ix
      have eq := geometricNode.injective e
      subst j
      exact (Finset.mem_filter.mp hj).2
    · intro h
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ix.symm⟩
  simp only [terminalSiteCredit,e]

theorem terminalSiteCredit_exterior (mark : I→Prop) (x : L)
    (outside : ¬∃ i : I,x=jK (BinaryIRSProfile.domain i)) :
    terminalSiteCredit mark x=0 := by
  unfold terminalSiteCredit
  apply if_neg
  intro h
  obtain ⟨i,_,e⟩ := Finset.mem_map.mp h
  exact outside ⟨i,e.symm⟩

theorem sum_terminalSiteCredit (mark : I→Prop) (s : Finset L) (h : terminalMarkedSites mark⊆s) :
    (∑ x∈s,terminalSiteCredit mark x)=((Finset.univ.filter mark).card:ℤ) := by
  unfold terminalSiteCredit
  rw [←Finset.sum_filter]
  have eq : s.filter (·∈terminalMarkedSites mark)=terminalMarkedSites mark := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun a => a.2,fun a => ⟨h a,a⟩⟩
  rw [eq,Finset.sum_const,nsmul_eq_mul,mul_one,terminalMarkedSites,Finset.card_map]

def terminalExceptional (D : KerD45Data) (i : I) : Prop :=
  D.k i=2 ∧ (D.gj 2).eval (BinaryIRSProfile.domain i)=0


theorem terminalExceptional_count (D : KerD45Data) :
    (Finset.univ.filter (terminalExceptional D)).card=B6407H16Total.nativeExceptional D := by
  have eq : Finset.univ.filter (terminalExceptional D)=nativeExceptionalTwoSites D := by
    ext i
    simp only [nativeExceptionalTwoSites,terminalExceptional,Finset.mem_filter]
  rw [eq,nativeExceptionalTwoSites_fibre,B6407H16Total.nativeExceptional]





end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
