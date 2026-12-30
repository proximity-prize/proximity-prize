import ProximityPrize.SubmissionLower.P16Hem7x6p2
import ProximityPrize.SubmissionLower.P16Hem7x6p3
import ProximityPrize.SubmissionLower.P16Hem7x7p2
import ProximityPrize.SubmissionLower.P16Hem7x7p3
import ProximityPrize.SubmissionLower.P16Hem7x8p2
import ProximityPrize.SubmissionLower.P16Hem7x8p3
import ProximityPrize.SubmissionLower.P16LinearMotion107
import ProximityPrize.SubmissionLower.P16RillSide8x14p2
import ProximityPrize.SubmissionLower.P16Shore7x6p1q7
import ProximityPrize.SubmissionLower.P16Shore7x7p1q7
import ProximityPrize.SubmissionLower.P16Shore7x8p1q7

set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Pine71.Swell
open Bevel
theorem lane7_6 : HemlockPlan 6 7 := by
  intro r f q hr hb hq hu hf hp he hx
  have h : r ≤ 2 := by omega
  interval_cases r
  · exact HemlockLane.lift (ShoreLane.join (ShoreLane.join (ShoreLane.join (ShoreLane.line card_Shore7x6p1q7k0 edge_Shore7x6p1q7k0 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x6p1q7k1 edge_Shore7x6p1q7k1 (by omega) (by decide +kernel) (by omega))) (ShoreLane.join (ShoreLane.line card_Shore7x6p1q7k2 edge_Shore7x6p1q7k2 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x6p1q7k3 edge_Shore7x6p1q7k3 (by omega) (by decide +kernel) (by omega)))) (ShoreLane.join (ShoreLane.join (ShoreLane.line card_Shore7x6p1q7k4 edge_Shore7x6p1q7k4 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x6p1q7k5 edge_Shore7x6p1q7k5 (by omega) (by decide +kernel) (by omega))) (ShoreLane.join (ShoreLane.line card_Shore7x6p1q7k6 edge_Shore7x6p1q7k6 (by omega) (by decide +kernel) (by omega)) (ShoreLane.join (ShoreLane.line card_Shore7x6p1q7k7 edge_Shore7x6p1q7k7 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x6p1q7k8 edge_Shore7x6p1q7k8 (by omega) (by decide +kernel) (by omega))))))
  · have hbnd : 2≤f ∧ f≤3 := by omega
    obtain ⟨hl,hh⟩ := hbnd
    interval_cases f
    · exact (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p2k0 Hemlock.passHem7x6p2k0 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p2k1 Hemlock.passHem7x6p2k1 (by omega)) (HemlockLane.card Hemlock.sheetHem7x6p2k2 Hemlock.passHem7x6p2k2 (by omega)))) (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p2k3 Hemlock.passHem7x6p2k3 (by omega)) (HemlockLane.card Hemlock.sheetHem7x6p2k4 Hemlock.passHem7x6p2k4 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p2k5 Hemlock.passHem7x6p2k5 (by omega)) (HemlockLane.card Hemlock.sheetHem7x6p2k6 Hemlock.passHem7x6p2k6 (by omega)))))
    · exact (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p3k0 Hemlock.passHem7x6p3k0 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p3k1 Hemlock.passHem7x6p3k1 (by omega)) (HemlockLane.card Hemlock.sheetHem7x6p3k2 Hemlock.passHem7x6p3k2 (by omega)))) (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p3k3 Hemlock.passHem7x6p3k3 (by omega)) (HemlockLane.card Hemlock.sheetHem7x6p3k4 Hemlock.passHem7x6p3k4 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x6p3k5 Hemlock.passHem7x6p3k5 (by omega)) (HemlockLane.card Hemlock.sheetHem7x6p3k6 Hemlock.passHem7x6p3k6 (by omega)))))
theorem lane7_7 : HemlockPlan 7 7 := by
  intro r f q hr hb hq hu hf hp he hx
  have h : r ≤ 2 := by omega
  interval_cases r
  · exact HemlockLane.lift (ShoreLane.join (ShoreLane.join (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k0 edge_Shore7x7p1q7k0 (by omega) (by decide +kernel) (by omega)) (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k1 edge_Shore7x7p1q7k1 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x7p1q7k2 edge_Shore7x7p1q7k2 (by omega) (by decide +kernel) (by omega)))) (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k3 edge_Shore7x7p1q7k3 (by omega) (by decide +kernel) (by omega)) (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k4 edge_Shore7x7p1q7k4 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x7p1q7k5 edge_Shore7x7p1q7k5 (by omega) (by decide +kernel) (by omega))))) (ShoreLane.join (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k6 edge_Shore7x7p1q7k6 (by omega) (by decide +kernel) (by omega)) (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k7 edge_Shore7x7p1q7k7 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x7p1q7k8 edge_Shore7x7p1q7k8 (by omega) (by decide +kernel) (by omega)))) (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k9 edge_Shore7x7p1q7k9 (by omega) (by decide +kernel) (by omega)) (ShoreLane.join (ShoreLane.line card_Shore7x7p1q7k10 edge_Shore7x7p1q7k10 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x7p1q7k11 edge_Shore7x7p1q7k11 (by omega) (by decide +kernel) (by omega))))))
  · have hbnd : 2≤f ∧ f≤3 := by omega
    obtain ⟨hl,hh⟩ := hbnd
    interval_cases f
    · exact (HemlockLane.join (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p2k0 Hemlock.passHem7x7p2k0 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p2k1 Hemlock.passHem7x7p2k1 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p2k2 Hemlock.passHem7x7p2k2 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p2k3 Hemlock.passHem7x7p2k3 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p2k4 Hemlock.passHem7x7p2k4 (by omega))))) (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p2k5 Hemlock.passHem7x7p2k5 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p2k6 Hemlock.passHem7x7p2k6 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p2k7 Hemlock.passHem7x7p2k7 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p2k8 Hemlock.passHem7x7p2k8 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p2k9 Hemlock.passHem7x7p2k9 (by omega))))))
    · exact (HemlockLane.join (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p3k0 Hemlock.passHem7x7p3k0 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p3k1 Hemlock.passHem7x7p3k1 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p3k2 Hemlock.passHem7x7p3k2 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p3k3 Hemlock.passHem7x7p3k3 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p3k4 Hemlock.passHem7x7p3k4 (by omega))))) (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p3k5 Hemlock.passHem7x7p3k5 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p3k6 Hemlock.passHem7x7p3k6 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p3k7 Hemlock.passHem7x7p3k7 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x7p3k8 Hemlock.passHem7x7p3k8 (by omega)) (HemlockLane.card Hemlock.sheetHem7x7p3k9 Hemlock.passHem7x7p3k9 (by omega))))))
theorem lane7_8 : HemlockPlan 8 7 := by
  intro r f q hr hb hq hu hf hp he hx
  refine HemlockLane.join ?_ (HemlockLane.lift (ShoreLane.lift (BrookLane.lift (RillLane.plain card_Rill7x8p0k0 edge_Rill7x8p0k0))))
  have h : r ≤ 2 := by omega
  interval_cases r
  · exact HemlockLane.lift (ShoreLane.join (ShoreLane.join (ShoreLane.join (ShoreLane.line card_Shore7x8p1q7k0 edge_Shore7x8p1q7k0 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x8p1q7k1 edge_Shore7x8p1q7k1 (by omega) (by decide +kernel) (by omega))) (ShoreLane.join (ShoreLane.line card_Shore7x8p1q7k2 edge_Shore7x8p1q7k2 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x8p1q7k3 edge_Shore7x8p1q7k3 (by omega) (by decide +kernel) (by omega)))) (ShoreLane.join (ShoreLane.join (ShoreLane.line card_Shore7x8p1q7k4 edge_Shore7x8p1q7k4 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x8p1q7k5 edge_Shore7x8p1q7k5 (by omega) (by decide +kernel) (by omega))) (ShoreLane.join (ShoreLane.line card_Shore7x8p1q7k6 edge_Shore7x8p1q7k6 (by omega) (by decide +kernel) (by omega)) (ShoreLane.join (ShoreLane.line card_Shore7x8p1q7k7 edge_Shore7x8p1q7k7 (by omega) (by decide +kernel) (by omega)) (ShoreLane.line card_Shore7x8p1q7k8 edge_Shore7x8p1q7k8 (by omega) (by decide +kernel) (by omega))))))
  · have hbnd : 2≤f ∧ f≤3 := by omega
    obtain ⟨hl,hh⟩ := hbnd
    interval_cases f
    · exact (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p2k0 Hemlock.passHem7x8p2k0 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p2k1 Hemlock.passHem7x8p2k1 (by omega)) (HemlockLane.card Hemlock.sheetHem7x8p2k2 Hemlock.passHem7x8p2k2 (by omega)))) (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p2k3 Hemlock.passHem7x8p2k3 (by omega)) (HemlockLane.card Hemlock.sheetHem7x8p2k4 Hemlock.passHem7x8p2k4 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p2k5 Hemlock.passHem7x8p2k5 (by omega)) (HemlockLane.card Hemlock.sheetHem7x8p2k6 Hemlock.passHem7x8p2k6 (by omega)))))
    · exact (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p3k0 Hemlock.passHem7x8p3k0 (by omega)) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p3k1 Hemlock.passHem7x8p3k1 (by omega)) (HemlockLane.card Hemlock.sheetHem7x8p3k2 Hemlock.passHem7x8p3k2 (by omega)))) (HemlockLane.join (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p3k3 Hemlock.passHem7x8p3k3 (by omega)) (HemlockLane.card Hemlock.sheetHem7x8p3k4 Hemlock.passHem7x8p3k4 (by omega))) (HemlockLane.join (HemlockLane.card Hemlock.sheetHem7x8p3k5 Hemlock.passHem7x8p3k5 (by omega)) (HemlockLane.card Hemlock.sheetHem7x8p3k6 Hemlock.passHem7x8p3k6 (by omega)))))
end Pine71.Swell
