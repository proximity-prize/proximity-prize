import ProximityPrize.SubmissionLower.SliceDonor7049
import ProximityPrize.SubmissionLower.Asymmetric7029
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.MiddleBanks

open Polynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open Koala6971.Order2 (Source2 physical2 sourceHasse2 evalAt2)
open Koala7000.TriNodeRank (TriRectAmbient triLayerCount triLayerIndex triCount triDegreeSum triIndexSum
  triLayerRank triRank triLayerFast triRankFast triRank_eq_fast)
open Koala7000.Plucker (cCount rCount uCount gradeU gradeNum gradeG pluckerU pluckerG
  triSum cCountNat rCountNat uCountNat gradeUNat gradeNumNat gradeGNat pluckerUNat pluckerGNat
  cCount_eq_nat rCount_eq_nat pluckerU_eq_nat pluckerG_eq_nat greedyFill greedyFillGo
  TriWeightedAmbient singleBlockPoleSliceSpace triWeightedAmbient_le_rect
  exists_one_pole_donor exists_two_pole_donor evalAt2_zero_of_one_pole evalAt2_zero_of_two_pole
  postgraph2 postgraph2_ne_zero exists_rectangular_donor evalAt2_zero_of_rectangular)
open scoped Polynomial BigOperators

theorem all_rect {u del} (M : P1.ModelAt 35289 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178963 M Γ) (hlo_int : 391 ≤ M.overhead) (hhi_int : M.overhead ≤ 3509)
    {lo hi m A : ℕ} {r : BankRow} (hw_lo : lo ≤ M.overhead.toNat)
    (hw_hi : M.overhead.toNat ≤ hi) (hr : skewCheck lo hi A m r) :
    ∃ P : Source2, P ≠ 0 ∧
      P ∈ TriWeightedAmbient r.D r.w r.t r.u A r.A (b7000 + M.overhead.toNat)
        (r.S * T7000 + 2 * M.overhead.toNat * (r.D + r.w)) ∧
      (∀ γ ∈ Γ, ∀ i ≤ m, ∀ j ≤ r.g,
        evalAt2 (sourceHasse2 1 j (sourceHasse2 0 i P)) (M.label γ) (F.scalar γ) = 0) := by
  classical
  set h := M.overhead.toNat
  have hh_pos : 0 < h := by omega
  have hh_lt : h < K1.p := by change h < 2130706433; omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]
  obtain ⟨hA, hWpos, _, hsur⟩ := skewCheck_implies hr hw_lo hw_hi
  obtain ⟨P, hPne, hPamb, hPphys, hPpole0, hPpole1⟩ :=
    Koala7000.Plucker.Sliced.two hh_pos hh_lt Dpole Crt wordL r.S T7000 (b7000 + h) r.D r.w r.t r.u m r.g A r.A hsur
  refine ⟨P, hPne, hPamb, ?_⟩
  intro γ hγ r0 hr0 r1 hr1
  exact evalAt2_zero_of_rectangular Crt wordL (by omega) hWpos hnode hPamb hPphys hPpole0 hPpole1
    (M.label γ) (F.scalar γ) (hres γ hγ) (hdeg_mark γ hγ)
    (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement (hhits_mark γ hγ) r0 r1 hr0 hr1

end Koala7000.MiddleBanks
