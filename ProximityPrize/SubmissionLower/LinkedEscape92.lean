import ProximityPrize.SubmissionLower.Seal10Subst

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6992.LinkedEscape

noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (L Equation Jet atX liftPoly jetAt triangle)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Koala6971.Order2
open Koala6971.Order2.Seal83
open Koala6978.Order2SmallSeal83 (escape_of_supply_gt_avoid2)
open Koala6978.Order2UpperSeal83 (clearedSubstGen clearedSubstGen_ne_zero
  clearedSubstGen_seedDegree_le evaluate_clearedSubstGen evalJet2_centerEval2)
open Koala6978.Band78.Order2SmallSeal83 (clearedSubstGen_natDegree_le_gen)
open ProximityPrize.SubmissionLower.PeelRankLB (peelLB)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969
open scoped Polynomial BigOperators Differential

attribute [local instance] Research6966.GenericPhysicalCentre.physical
  Research6966.GenericPhysicalCentre.seeds

theorem escape {h m B J U W x : ℕ} (hpos : 0 < h) (hchar : h < p) (hhi : h ≤ 131069)
    (hj : J < p) (hshift : 3 * h * J ≤ W + 1) (hx : x ≤ U)
    (hw : rawWidthCond2 h B J W)
    (certificate : Fintype.card I * (Oct86.area3 U x x * peelLB 2 m B J) +
      2 * h * (Oct86.area3 U x x * extra91 B J + (x + 1) * moment89 B J) +
      3 * h * triangle U * Koala6971.Order2.Seal83.sumJetBC2 B J <
      Oct86.area3 U x x * rawSlotVolume2 h B J W)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (G : Jet) (nonzero : jacDet G ≠ 0) :
    ∃ k < W + 1, ∃ Q ∈ complete2 Crt word m B J U k,
      substEval2 G (centerEval2 Q) ≠ 0 := by
  have supply := evaluated2_sum_ge_clip87 hpos hchar hhi Crt word (m := m) hx hw
  apply escape_of_supply_gt_avoid2 hj hshift Crt word _ G nonzero
  omega

theorem projection_support {h m B J U W : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L) {P : Jet2}
    (inside : P ∈ evaluated2 Crt word m B J U W) :
    ∀ e ∈ P.support, grade2 e ≤ B ∧ e 1 + 3 * e 2 ≤ 3 * J / 2 ∧
      (P.coeff e).totalDegree ≤ U := by
  have filtered := evaluated2_le_jet2Filt Crt word inside
  intro e he
  have nonzero : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  obtain ⟨u, hu⟩ : ∃ u, (P.coeff e).coeff u ≠ 0 := by
    by_contra! allZero
    apply nonzero
    apply MvPolynomial.ext
    intro v
    simpa using allZero v
  have caps := filtered e u hu
  refine ⟨caps.1, ?_, ?_⟩
  · have index := caps.2.1
    unfold jetOrder2 at index
    omega
  · apply Finset.sup_le
    intro v hv
    exact (filtered e v (MvPolynomial.mem_support_iff.mp hv)).2.2.1

theorem terminal_projection {h m B J U W a s : ℕ} {D : PoleData h}
    (Crt : CRTLift D) (word : I → L)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    {G : Jet} (ha : 2 ≤ a) (slope : G.natDegree = 1)
    (grade : jetDegree G ≤ a) (seed : seedDegree G ≤ s)
    {w : ℕ} (hw : w < m * W) {Q}
    (hQ : Q ∈ complete2 Crt word m B J U w)
    (escapeProof : substEval2 G (centerEval2 Q) ≠ 0) :
    ∃ H : Equation, H ≠ 0 ∧ H.natDegree ≤ B + (3 * J / 2) * (a - 1) ∧
      (∀ i, (H.coeff i).totalDegree ≤ U + (3 * J / 2) * s) ∧
      ∀ (z : K) (S : Polynomial K), MarkResidues D z S →
        (liftPoly S).natDegree ≤ 131071 + h →
        ∀ hits : Finset I, W ≤ hits.card →
          (∀ i ∈ hits, (liftPoly S).eval (nodeL i) = word i) →
          jetAt G z S = 0 → evaluate (NativeSurfaceCount.label z) (atX S) H = 0 := by
  have nonzero : G ≠ 0 := by
    intro zero
    rw [zero, natDegree_zero] at slope
    omega
  have leading : G.coeff 1 ≠ 0 := by
    rw [← slope]
    exact leadingCoeff_ne_zero.mpr nonzero
  have inside : centerEval2 Q ∈ evaluated2 Crt word m B J U w :=
    Submodule.subset_span ⟨Q, hQ, rfl⟩
  have caps := projection_support Crt word inside
  have denominator : ∀ e ∈ (centerEval2 Q).support, e 1 + 3 * e 2 ≤ 3 * J / 2 :=
    fun e he => (caps e he).2.1
  refine ⟨clearedSubstGen G (3 * J / 2) (centerEval2 Q),
    clearedSubstGen_ne_zero _ _ _ leading denominator escapeProof, ?_, ?_, ?_⟩
  · rw [Nat.add_comm B, Nat.mul_comm (3 * J / 2)]
    exact clearedSubstGen_natDegree_le_gen ha grade (fun e he => (caps e he).1) denominator
  · exact clearedSubstGen_seedDegree_le seed (fun e he => (caps e he).2.2) denominator
  · intro z S residue degree hits card agreements root
    have van := contact_vanish2 Crt word nodes z S residue degree hits card agreements hw hQ
    rw [evaluate_clearedSubstGen slope z S root (3 * J / 2) (centerEval2 Q) denominator,
      evalJet2_centerEval2, van, map_zero, mul_zero]

end

#print axioms escape
#print axioms terminal_projection

end Koala6992.LinkedEscape
