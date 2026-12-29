import ProximityPrize.SubmissionLower.Structural107
import ProximityPrize.SubmissionLower.PeakLinearBand7114
import ProximityPrize.SubmissionLower.Cover14N0
import ProximityPrize.SubmissionLower.Cover14N1
import ProximityPrize.SubmissionLower.Cover14N10
import ProximityPrize.SubmissionLower.Cover14N11
import ProximityPrize.SubmissionLower.Cover14N12
import ProximityPrize.SubmissionLower.Cover14N13
import ProximityPrize.SubmissionLower.Cover14N14
import ProximityPrize.SubmissionLower.Cover14N15
import ProximityPrize.SubmissionLower.Cover14N16
import ProximityPrize.SubmissionLower.Cover14N17
import ProximityPrize.SubmissionLower.Cover14N18
import ProximityPrize.SubmissionLower.Cover14N19
import ProximityPrize.SubmissionLower.Cover14N2
import ProximityPrize.SubmissionLower.Cover14N20
import ProximityPrize.SubmissionLower.Cover14N21
import ProximityPrize.SubmissionLower.Cover14N22
import ProximityPrize.SubmissionLower.Cover14N23
import ProximityPrize.SubmissionLower.Cover14N24
import ProximityPrize.SubmissionLower.Cover14N25
import ProximityPrize.SubmissionLower.Cover14N26
import ProximityPrize.SubmissionLower.Cover14N27
import ProximityPrize.SubmissionLower.Cover14N28
import ProximityPrize.SubmissionLower.Cover14N29
import ProximityPrize.SubmissionLower.Cover14N3
import ProximityPrize.SubmissionLower.Cover14N30
import ProximityPrize.SubmissionLower.Cover14N31
import ProximityPrize.SubmissionLower.Cover14N32
import ProximityPrize.SubmissionLower.Cover14N33
import ProximityPrize.SubmissionLower.Cover14N34
import ProximityPrize.SubmissionLower.Cover14N35
import ProximityPrize.SubmissionLower.Cover14N36
import ProximityPrize.SubmissionLower.Cover14N37
import ProximityPrize.SubmissionLower.Cover14N38
import ProximityPrize.SubmissionLower.Cover14N39
import ProximityPrize.SubmissionLower.Cover14N4
import ProximityPrize.SubmissionLower.Cover14N40
import ProximityPrize.SubmissionLower.Cover14N41
import ProximityPrize.SubmissionLower.Cover14N42
import ProximityPrize.SubmissionLower.Cover14N43
import ProximityPrize.SubmissionLower.Cover14N44
import ProximityPrize.SubmissionLower.Cover14N45
import ProximityPrize.SubmissionLower.Cover14N46
import ProximityPrize.SubmissionLower.Cover14N47
import ProximityPrize.SubmissionLower.Cover14N48
import ProximityPrize.SubmissionLower.Cover14N49
import ProximityPrize.SubmissionLower.Cover14N5
import ProximityPrize.SubmissionLower.Cover14N50
import ProximityPrize.SubmissionLower.Cover14N51
import ProximityPrize.SubmissionLower.Cover14N6
import ProximityPrize.SubmissionLower.Cover14N7
import ProximityPrize.SubmissionLower.Cover14N8
import ProximityPrize.SubmissionLower.Cover14N9
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Peak7114Low
open Aster71.Step14 Aster71.Swell
def Flight14 (b u r t : ℕ) :=
  ∀ g, g≤u → ¬excludedSlope b u g → Ready14 b u r t g (altStart b u) (altEnd b u)
def Plain14 (b u : ℕ) :=
  ∀ g, g≤u → ¬excludedSlope b u g → PlainReady14 b u g (altStart b u) (altEnd b u)

theorem route_lin6_2_2 : Flight14 2 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_2_2_0_0_0
  · exact .fixed cv_lin6_2_2_0_0_1
  · exact .fixed cv_lin6_2_2_0_0_2
  · exact .fixed cv_lin6_2_2_0_0_3
  · exact .fixed cv_lin6_2_2_0_0_4
  · exact .fixed cv_lin6_2_2_0_0_5
  · exact .fixed cv_lin6_2_2_0_0_6

theorem route_quad6_2_2 : Flight14 2 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_2_2_0_0_0
  · exact .fixed cv_quad6_2_2_0_0_1
  · exact .fixed cv_quad6_2_2_0_0_2
  · exact .fixed cv_quad6_2_2_0_0_3
  · exact .fixed cv_quad6_2_2_0_0_4
  · exact .fixed cv_quad6_2_2_0_0_5
  · exact .fixed cv_quad6_2_2_0_0_6

theorem route_lin6_3_2 : Flight14 3 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_3_2_0_0_0
  · exact .fixed cv_lin6_3_2_0_0_1
  · exact .fixed cv_lin6_3_2_0_0_2
  · exact .fixed cv_lin6_3_2_0_0_3
  · exact .fixed cv_lin6_3_2_0_0_4
  · exact .fixed cv_lin6_3_2_0_0_5
  · exact .fixed cv_lin6_3_2_0_0_6

theorem route_quad6_3_2 : Flight14 3 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_3_2_0_0_0
  · exact .fixed cv_quad6_3_2_0_0_1
  · exact .fixed cv_quad6_3_2_0_0_2
  · exact .fixed cv_quad6_3_2_0_0_3
  · exact .fixed cv_quad6_3_2_0_0_4
  · exact .fixed cv_quad6_3_2_0_0_5
  · exact .fixed cv_quad6_3_2_0_0_6

theorem route_lin6_3_3 : Flight14 3 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_3_3_0_0_0
  · exact .fixed cv_lin6_3_3_0_0_1
  · exact .fixed cv_lin6_3_3_0_0_2
  · exact .fixed cv_lin6_3_3_0_0_3
  · exact .fixed cv_lin6_3_3_0_0_4
  · exact .fixed cv_lin6_3_3_0_0_5
  · exact .fixed cv_lin6_3_3_0_0_6

theorem route_quad6_3_3 : Flight14 3 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_3_3_0_0_0
  · exact .fixed cv_quad6_3_3_0_0_1
  · exact .fixed cv_quad6_3_3_0_0_2
  · exact .fixed cv_quad6_3_3_0_0_3
  · exact .fixed cv_quad6_3_3_0_0_4
  · exact .fixed cv_quad6_3_3_0_0_5
  · exact .fixed cv_quad6_3_3_0_0_6

theorem route_lin6_4_2 : Flight14 4 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_4_2_0_0_0
  · exact .fixed cv_lin6_4_2_0_0_1
  · exact .fixed cv_lin6_4_2_0_0_2
  · exact .fixed cv_lin6_4_2_0_0_3
  · exact .fixed cv_lin6_4_2_0_0_4
  · exact .fixed cv_lin6_4_2_0_0_5
  · exact .fixed cv_lin6_4_2_0_0_6

theorem route_quad6_4_2 : Flight14 4 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_4_2_0_0_0
  · exact .fixed cv_quad6_4_2_0_0_1
  · exact .fixed cv_quad6_4_2_0_0_2
  · exact .fixed cv_quad6_4_2_0_0_3
  · exact .fixed cv_quad6_4_2_0_0_4
  · exact .fixed cv_quad6_4_2_0_0_5
  · exact .fixed cv_quad6_4_2_0_0_6

theorem route_lin6_4_3 : Flight14 4 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_4_3_0_0_0
  · exact .fixed cv_lin6_4_3_0_0_1
  · exact .fixed cv_lin6_4_3_0_0_2
  · exact .fixed cv_lin6_4_3_0_0_3
  · exact .fixed cv_lin6_4_3_0_0_4
  · exact .fixed cv_lin6_4_3_0_0_5
  · exact .fixed cv_lin6_4_3_0_0_6

theorem route_quad6_4_3 : Flight14 4 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_4_3_0_0_0
  · exact .fixed cv_quad6_4_3_0_0_1
  · exact .fixed cv_quad6_4_3_0_0_2
  · exact .fixed cv_quad6_4_3_0_0_3
  · exact .fixed cv_quad6_4_3_0_0_4
  · exact .fixed cv_quad6_4_3_0_0_5
  · exact .fixed cv_quad6_4_3_0_0_6

theorem route_lin6_5_2 : Flight14 5 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_5_2_0_0_0
  · exact .fixed cv_lin6_5_2_0_0_1
  · exact .fixed cv_lin6_5_2_0_0_2
  · exact .fixed cv_lin6_5_2_0_0_3
  · exact .fixed cv_lin6_5_2_0_0_4
  · exact .fixed cv_lin6_5_2_0_0_5
  · exact .fixed cv_lin6_5_2_0_0_6

theorem route_quad6_5_2 : Flight14 5 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_5_2_0_0_0
  · exact .fixed cv_quad6_5_2_0_0_1
  · exact .fixed cv_quad6_5_2_0_0_2
  · exact .fixed cv_quad6_5_2_0_0_3
  · exact .fixed cv_quad6_5_2_0_0_4
  · exact .fixed cv_quad6_5_2_0_0_5
  · exact .fixed cv_quad6_5_2_0_0_6

theorem route_lin6_5_3 : Flight14 5 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_5_3_0_0_0
  · exact .fixed cv_lin6_5_3_0_0_1
  · exact .fixed cv_lin6_5_3_0_0_2
  · exact .fixed cv_lin6_5_3_0_0_3
  · exact .fixed cv_lin6_5_3_0_0_4
  · exact .fixed cv_lin6_5_3_0_0_5
  · exact .fixed cv_lin6_5_3_0_0_6

theorem route_quad6_5_3 : Flight14 5 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_5_3_0_0_0
  · exact .fixed cv_quad6_5_3_0_0_1
  · exact .fixed cv_quad6_5_3_0_0_2
  · exact .fixed cv_quad6_5_3_0_0_3
  · exact .fixed cv_quad6_5_3_0_0_4
  · exact .fixed cv_quad6_5_3_0_0_5
  · exact .fixed cv_quad6_5_3_0_0_6

theorem route_lin6_6_2 : Flight14 6 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_6_2_0_0_0
  · exact .fixed cv_lin6_6_2_0_0_1
  · exact .fixed cv_lin6_6_2_0_0_2
  · exact .fixed cv_lin6_6_2_0_0_3
  · exact .fixed cv_lin6_6_2_0_0_4
  · exact .fixed cv_lin6_6_2_0_0_5
  · exact .fixed cv_lin6_6_2_0_0_6

theorem route_quad6_6_2 : Flight14 6 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad6_6_2_1_0_0 cv_quad6_6_2_2_0_0
  · exact .pair cv_quad6_6_2_1_0_1 cv_quad6_6_2_2_0_1
  · exact .pair cv_quad6_6_2_1_0_2 cv_quad6_6_2_2_0_2
  · exact .pair cv_quad6_6_2_1_0_3 cv_quad6_6_2_2_0_3
  · exact .pair cv_quad6_6_2_1_0_4 cv_quad6_6_2_2_0_4
  · exact .pair cv_quad6_6_2_1_0_5 cv_quad6_6_2_2_0_5
  · exact .pair cv_quad6_6_2_1_0_6 cv_quad6_6_2_2_0_6

theorem route_lin6_6_3 : Flight14 6 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_6_3_0_0_0
  · exact .fixed cv_lin6_6_3_0_0_1
  · exact .fixed cv_lin6_6_3_0_0_2
  · exact .fixed cv_lin6_6_3_0_0_3
  · exact .fixed cv_lin6_6_3_0_0_4
  · exact .fixed cv_lin6_6_3_0_0_5
  · exact .fixed cv_lin6_6_3_0_0_6

theorem route_quad6_6_3 : Flight14 6 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad6_6_3_1_0_0 cv_quad6_6_3_2_0_0
  · exact .pair cv_quad6_6_3_1_0_1 cv_quad6_6_3_2_0_1
  · exact .pair cv_quad6_6_3_1_0_2 cv_quad6_6_3_2_0_2
  · exact .pair cv_quad6_6_3_1_0_3 cv_quad6_6_3_2_0_3
  · exact .pair cv_quad6_6_3_1_0_4 cv_quad6_6_3_2_0_4
  · exact .pair cv_quad6_6_3_1_0_5 cv_quad6_6_3_2_0_5
  · exact .pair cv_quad6_6_3_1_0_6 cv_quad6_6_3_2_0_6

theorem route_lin6_7_2 : Flight14 7 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_7_2_0_0_0
  · exact .fixed cv_lin6_7_2_0_0_1
  · exact .fixed cv_lin6_7_2_0_0_2
  · exact .fixed cv_lin6_7_2_0_0_3
  · exact .fixed cv_lin6_7_2_0_0_4
  · exact .fixed cv_lin6_7_2_0_0_5
  · exact .fixed cv_lin6_7_2_0_0_6

theorem route_quad6_7_2 : Flight14 7 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad6_7_2_1_0_0 cv_quad6_7_2_2_0_0
  · exact .pair cv_quad6_7_2_1_0_1 cv_quad6_7_2_2_0_1
  · exact .pair cv_quad6_7_2_1_0_2 cv_quad6_7_2_2_0_2
  · exact .pair cv_quad6_7_2_1_0_3 cv_quad6_7_2_2_0_3
  · exact .fixed cv_quad6_7_2_0_0_4
  · exact .fixed cv_quad6_7_2_0_0_5
  · exact .fixed cv_quad6_7_2_0_0_6

theorem route_lin6_7_3 : Flight14 7 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_7_3_0_0_0
  · exact .fixed cv_lin6_7_3_0_0_1
  · exact .fixed cv_lin6_7_3_0_0_2
  · exact .fixed cv_lin6_7_3_0_0_3
  · exact .fixed cv_lin6_7_3_0_0_4
  · exact .fixed cv_lin6_7_3_0_0_5
  · exact .fixed cv_lin6_7_3_0_0_6

theorem route_quad6_7_3 : Flight14 7 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad6_7_3_1_0_0 cv_quad6_7_3_2_0_0
  · exact .pair cv_quad6_7_3_1_0_1 cv_quad6_7_3_2_0_1
  · exact .pair cv_quad6_7_3_1_0_2 cv_quad6_7_3_2_0_2
  · exact .pair cv_quad6_7_3_1_0_3 cv_quad6_7_3_2_0_3
  · exact .fixed cv_quad6_7_3_0_0_4
  · exact .fixed cv_quad6_7_3_0_0_5
  · exact .fixed cv_quad6_7_3_0_0_6

theorem route_lin6_8_2 : Flight14 8 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_8_2_0_0_0
  · exact .fixed cv_lin6_8_2_0_0_1
  · exact .fixed cv_lin6_8_2_0_0_2
  · exact .fixed cv_lin6_8_2_0_0_3
  · exact .fixed cv_lin6_8_2_0_0_4
  · exact .fixed cv_lin6_8_2_0_0_5
  · exact .both rfl (by decide) cv_lin6_8_2_1_1_6 cv_lin6_8_2_1_2_6 cv_lin6_8_2_2_1_6 cv_lin6_8_2_2_2_6

theorem route_quad6_8_2 : Flight14 8 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_8_2_0_0_0
  · exact .fixed cv_quad6_8_2_0_0_1
  · exact .fixed cv_quad6_8_2_0_0_2
  · exact .fixed cv_quad6_8_2_0_0_3
  · exact .fixed cv_quad6_8_2_0_0_4
  · exact .fixed cv_quad6_8_2_0_0_5
  · exact .fixed cv_quad6_8_2_0_0_6

theorem route_lin6_8_3 : Flight14 8 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_8_3_0_0_0
  · exact .fixed cv_lin6_8_3_0_0_1
  · exact .fixed cv_lin6_8_3_0_0_2
  · exact .fixed cv_lin6_8_3_0_0_3
  · exact .fixed cv_lin6_8_3_0_0_4
  · exact .fixed cv_lin6_8_3_0_0_5
  · exact .fixed cv_lin6_8_3_0_0_6

theorem route_quad6_8_3 : Flight14 8 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_8_3_0_0_0
  · exact .fixed cv_quad6_8_3_0_0_1
  · exact .fixed cv_quad6_8_3_0_0_2
  · exact .fixed cv_quad6_8_3_0_0_3
  · exact .fixed cv_quad6_8_3_0_0_4
  · exact .fixed cv_quad6_8_3_0_0_5
  · exact .fixed cv_quad6_8_3_0_0_6

theorem route_lin6_9_2 : Flight14 9 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .both rfl (by decide) cv_lin6_9_2_1_1_0 cv_lin6_9_2_1_2_0 cv_lin6_9_2_2_1_0 cv_lin6_9_2_2_2_0
  · exact .both rfl (by decide) cv_lin6_9_2_1_1_1 cv_lin6_9_2_1_2_1 cv_lin6_9_2_2_1_1 cv_lin6_9_2_2_2_1
  · exact .both rfl (by decide) cv_lin6_9_2_1_1_2 cv_lin6_9_2_1_2_2 cv_lin6_9_2_2_1_2 cv_lin6_9_2_2_2_2
  · exact .both rfl (by decide) cv_lin6_9_2_1_1_3 cv_lin6_9_2_1_2_3 cv_lin6_9_2_2_1_3 cv_lin6_9_2_2_2_3
  · exact .both rfl (by decide) cv_lin6_9_2_1_1_4 cv_lin6_9_2_1_2_4 cv_lin6_9_2_2_1_4 cv_lin6_9_2_2_2_4
  · exact .both rfl (by decide) cv_lin6_9_2_1_1_5 cv_lin6_9_2_1_2_5 cv_lin6_9_2_2_1_5 cv_lin6_9_2_2_2_5
  · exact .both rfl (by decide) cv_lin6_9_2_1_1_6 cv_lin6_9_2_1_2_6 cv_lin6_9_2_2_1_6 cv_lin6_9_2_2_2_6

theorem route_quad6_9_2 : Flight14 9 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_9_2_0_0_0
  · exact .fixed cv_quad6_9_2_0_0_1
  · exact .fixed cv_quad6_9_2_0_0_2
  · exact .fixed cv_quad6_9_2_0_0_3
  · exact .fixed cv_quad6_9_2_0_0_4
  · exact .fixed cv_quad6_9_2_0_0_5
  · exact .fixed cv_quad6_9_2_0_0_6

theorem route_lin6_9_3 : Flight14 9 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_9_3_0_0_0
  · exact .fixed cv_lin6_9_3_0_0_1
  · exact .fixed cv_lin6_9_3_0_0_2
  · exact .fixed cv_lin6_9_3_0_0_3
  · exact .fixed cv_lin6_9_3_0_0_4
  · exact .fixed cv_lin6_9_3_0_0_5
  · exact .fixed cv_lin6_9_3_0_0_6

theorem route_quad6_9_3 : Flight14 9 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_9_3_0_0_0
  · exact .fixed cv_quad6_9_3_0_0_1
  · exact .fixed cv_quad6_9_3_0_0_2
  · exact .fixed cv_quad6_9_3_0_0_3
  · exact .fixed cv_quad6_9_3_0_0_4
  · exact .fixed cv_quad6_9_3_0_0_5
  · exact .fixed cv_quad6_9_3_0_0_6

theorem route_quad7_9_2 : Flight14 9 7 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad7_9_2_0_0_0
  · exact .fixed cv_quad7_9_2_0_0_1
  · exact .fixed cv_quad7_9_2_0_0_2
  · exact .fixed cv_quad7_9_2_0_0_3
  · exact .fixed cv_quad7_9_2_0_0_4
  · exact .fixed cv_quad7_9_2_0_0_5
  · exact .fixed cv_quad7_9_2_0_0_6
  · exact .fixed cv_quad7_9_2_0_0_7

theorem route_quad7_9_3 : Flight14 9 7 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad7_9_3_0_0_0
  · exact .fixed cv_quad7_9_3_0_0_1
  · exact .fixed cv_quad7_9_3_0_0_2
  · exact .fixed cv_quad7_9_3_0_0_3
  · exact .pair cv_quad7_9_3_1_0_4 cv_quad7_9_3_2_0_4
  · exact .fixed cv_quad7_9_3_0_0_5
  · exact .fixed cv_quad7_9_3_0_0_6
  · exact .fixed cv_quad7_9_3_0_0_7

theorem route_lin6_10_2 : Flight14 10 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .both rfl (by decide) cv_lin6_10_2_1_1_0 cv_lin6_10_2_1_2_0 cv_lin6_10_2_2_1_0 cv_lin6_10_2_2_2_0
  · exact .both rfl (by decide) cv_lin6_10_2_1_1_1 cv_lin6_10_2_1_2_1 cv_lin6_10_2_2_1_1 cv_lin6_10_2_2_2_1
  · exact .both rfl (by decide) cv_lin6_10_2_1_1_2 cv_lin6_10_2_1_2_2 cv_lin6_10_2_2_1_2 cv_lin6_10_2_2_2_2
  · exact .both rfl (by decide) cv_lin6_10_2_1_1_3 cv_lin6_10_2_1_2_3 cv_lin6_10_2_2_1_3 cv_lin6_10_2_2_2_3
  · exact .both rfl (by decide) cv_lin6_10_2_1_1_4 cv_lin6_10_2_1_2_4 cv_lin6_10_2_2_1_4 cv_lin6_10_2_2_2_4
  · exact .both rfl (by decide) cv_lin6_10_2_1_1_5 cv_lin6_10_2_1_2_5 cv_lin6_10_2_2_1_5 cv_lin6_10_2_2_2_5
  · exact .both rfl (by decide) cv_lin6_10_2_1_1_6 cv_lin6_10_2_1_2_6 cv_lin6_10_2_2_1_6 cv_lin6_10_2_2_2_6

theorem route_quad6_10_2 : Flight14 10 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_10_2_0_0_0
  · exact .fixed cv_quad6_10_2_0_0_1
  · exact .fixed cv_quad6_10_2_0_0_2
  · exact .fixed cv_quad6_10_2_0_0_3
  · exact .fixed cv_quad6_10_2_0_0_4
  · exact .fixed cv_quad6_10_2_0_0_5
  · exact .fixed cv_quad6_10_2_0_0_6

theorem route_lin6_10_3 : Flight14 10 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_10_3_0_0_0
  · exact .fixed cv_lin6_10_3_0_0_1
  · exact .fixed cv_lin6_10_3_0_0_2
  · exact .fixed cv_lin6_10_3_0_0_3
  · exact .fixed cv_lin6_10_3_0_0_4
  · exact .fixed cv_lin6_10_3_0_0_5
  · exact .fixed cv_lin6_10_3_0_0_6

theorem route_quad6_10_3 : Flight14 10 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_10_3_0_0_0
  · exact .fixed cv_quad6_10_3_0_0_1
  · exact .fixed cv_quad6_10_3_0_0_2
  · exact .fixed cv_quad6_10_3_0_0_3
  · exact .fixed cv_quad6_10_3_0_0_4
  · exact .fixed cv_quad6_10_3_0_0_5
  · exact .fixed cv_quad6_10_3_0_0_6

theorem route_quad7_10_2 : Flight14 10 7 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad7_10_2_0_0_0
  · exact .fixed cv_quad7_10_2_0_0_1
  · exact .fixed cv_quad7_10_2_0_0_2
  · exact .fixed cv_quad7_10_2_0_0_3
  · exact .fixed cv_quad7_10_2_0_0_4
  · exact .fixed cv_quad7_10_2_0_0_5
  · exact .fixed cv_quad7_10_2_0_0_6
  · exact .fixed cv_quad7_10_2_0_0_7

theorem route_quad7_10_3 : Flight14 10 7 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad7_10_3_1_0_0 cv_quad7_10_3_2_0_0
  · exact .pair cv_quad7_10_3_1_0_1 cv_quad7_10_3_2_0_1
  · exact .pair cv_quad7_10_3_1_0_2 cv_quad7_10_3_2_0_2
  · exact .pair cv_quad7_10_3_1_0_3 cv_quad7_10_3_2_0_3
  · exact .pair cv_quad7_10_3_1_0_4 cv_quad7_10_3_2_0_4
  · exact .pair cv_quad7_10_3_1_0_5 cv_quad7_10_3_2_0_5
  · exact .pair cv_quad7_10_3_1_0_6 cv_quad7_10_3_2_0_6
  · exact .pair cv_quad7_10_3_1_0_7 cv_quad7_10_3_2_0_7

theorem route_lin6_11_2 : Flight14 11 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .both rfl (by decide) cv_lin6_11_2_1_1_0 cv_lin6_11_2_1_2_0 cv_lin6_11_2_2_1_0 cv_lin6_11_2_2_2_0
  · exact .both rfl (by decide) cv_lin6_11_2_1_1_1 cv_lin6_11_2_1_2_1 cv_lin6_11_2_2_1_1 cv_lin6_11_2_2_2_1
  · exact .both rfl (by decide) cv_lin6_11_2_1_1_2 cv_lin6_11_2_1_2_2 cv_lin6_11_2_2_1_2 cv_lin6_11_2_2_2_2
  · exact .both rfl (by decide) cv_lin6_11_2_1_1_3 cv_lin6_11_2_1_2_3 cv_lin6_11_2_2_1_3 cv_lin6_11_2_2_2_3
  · exact .both rfl (by decide) cv_lin6_11_2_1_1_4 cv_lin6_11_2_1_2_4 cv_lin6_11_2_2_1_4 cv_lin6_11_2_2_2_4
  · exact .both rfl (by decide) cv_lin6_11_2_1_1_5 cv_lin6_11_2_1_2_5 cv_lin6_11_2_2_1_5 cv_lin6_11_2_2_2_5
  · exact .both rfl (by decide) cv_lin6_11_2_1_1_6 cv_lin6_11_2_1_2_6 cv_lin6_11_2_2_1_6 cv_lin6_11_2_2_2_6

theorem route_quad6_11_2 : Flight14 11 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad6_11_2_1_0_0 cv_quad6_11_2_2_0_0
  · exact .pair cv_quad6_11_2_1_0_1 cv_quad6_11_2_2_0_1
  · exact .pair cv_quad6_11_2_1_0_2 cv_quad6_11_2_2_0_2
  · exact .pair cv_quad6_11_2_1_0_3 cv_quad6_11_2_2_0_3
  · exact .pair cv_quad6_11_2_1_0_4 cv_quad6_11_2_2_0_4
  · exact .pair cv_quad6_11_2_1_0_5 cv_quad6_11_2_2_0_5
  · exact .pair cv_quad6_11_2_1_0_6 cv_quad6_11_2_2_0_6

theorem route_lin6_11_3 : Flight14 11 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .both rfl (by decide) cv_lin6_11_3_1_1_0 cv_lin6_11_3_1_2_0 cv_lin6_11_3_2_1_0 cv_lin6_11_3_2_2_0
  · exact .both rfl (by decide) cv_lin6_11_3_1_1_1 cv_lin6_11_3_1_2_1 cv_lin6_11_3_2_1_1 cv_lin6_11_3_2_2_1
  · exact .both rfl (by decide) cv_lin6_11_3_1_1_2 cv_lin6_11_3_1_2_2 cv_lin6_11_3_2_1_2 cv_lin6_11_3_2_2_2
  · exact .both rfl (by decide) cv_lin6_11_3_1_1_3 cv_lin6_11_3_1_2_3 cv_lin6_11_3_2_1_3 cv_lin6_11_3_2_2_3
  · exact .pair cv_lin6_11_3_1_0_4 cv_lin6_11_3_2_0_4
  · exact .pair cv_lin6_11_3_1_0_5 cv_lin6_11_3_2_0_5
  · exact .pair cv_lin6_11_3_1_0_6 cv_lin6_11_3_2_0_6

theorem route_quad6_11_3 : Flight14 11 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad6_11_3_1_0_0 cv_quad6_11_3_2_0_0
  · exact .pair cv_quad6_11_3_1_0_1 cv_quad6_11_3_2_0_1
  · exact .pair cv_quad6_11_3_1_0_2 cv_quad6_11_3_2_0_2
  · exact .pair cv_quad6_11_3_1_0_3 cv_quad6_11_3_2_0_3
  · exact .pair cv_quad6_11_3_1_0_4 cv_quad6_11_3_2_0_4
  · exact .pair cv_quad6_11_3_1_0_5 cv_quad6_11_3_2_0_5
  · exact .pair cv_quad6_11_3_1_0_6 cv_quad6_11_3_2_0_6

theorem route_quad7_11_2 : Flight14 11 7 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad7_11_2_0_0_0
  · exact .fixed cv_quad7_11_2_0_0_1
  · exact .fixed cv_quad7_11_2_0_0_2
  · exact .fixed cv_quad7_11_2_0_0_3
  · exact .fixed cv_quad7_11_2_0_0_4
  · exact .fixed cv_quad7_11_2_0_0_5
  · exact .fixed cv_quad7_11_2_0_0_6
  · exact .fixed cv_quad7_11_2_0_0_7

theorem route_quad7_11_3 : Flight14 11 7 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad7_11_3_1_0_0 cv_quad7_11_3_2_0_0
  · exact .pair cv_quad7_11_3_1_0_1 cv_quad7_11_3_2_0_1
  · exact .pair cv_quad7_11_3_1_0_2 cv_quad7_11_3_2_0_2
  · exact .pair cv_quad7_11_3_1_0_3 cv_quad7_11_3_2_0_3
  · exact .pair cv_quad7_11_3_1_0_4 cv_quad7_11_3_2_0_4
  · exact .pair cv_quad7_11_3_1_0_5 cv_quad7_11_3_2_0_5
  · exact .pair cv_quad7_11_3_1_0_6 cv_quad7_11_3_2_0_6
  · exact .pair cv_quad7_11_3_1_0_7 cv_quad7_11_3_2_0_7

theorem route_lin6_12_2 : Flight14 12 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .both rfl (by decide) cv_lin6_12_2_1_1_0 cv_lin6_12_2_1_2_0 cv_lin6_12_2_2_1_0 cv_lin6_12_2_2_2_0
  · exact .both rfl (by decide) cv_lin6_12_2_1_1_1 cv_lin6_12_2_1_2_1 cv_lin6_12_2_2_1_1 cv_lin6_12_2_2_2_1
  · exact .both rfl (by decide) cv_lin6_12_2_1_1_2 cv_lin6_12_2_1_2_2 cv_lin6_12_2_2_1_2 cv_lin6_12_2_2_2_2
  · exact .both rfl (by decide) cv_lin6_12_2_1_1_3 cv_lin6_12_2_1_2_3 cv_lin6_12_2_2_1_3 cv_lin6_12_2_2_2_3
  · exact .both rfl (by decide) cv_lin6_12_2_1_1_4 cv_lin6_12_2_1_2_4 cv_lin6_12_2_2_1_4 cv_lin6_12_2_2_2_4
  · exact .both rfl (by decide) cv_lin6_12_2_1_1_5 cv_lin6_12_2_1_2_5 cv_lin6_12_2_2_1_5 cv_lin6_12_2_2_2_5
  · exact .both rfl (by decide) cv_lin6_12_2_1_1_6 cv_lin6_12_2_1_2_6 cv_lin6_12_2_2_1_6 cv_lin6_12_2_2_2_6

theorem route_quad6_12_2 : Flight14 12 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad6_12_2_1_0_0 cv_quad6_12_2_2_0_0
  · exact .pair cv_quad6_12_2_1_0_1 cv_quad6_12_2_2_0_1
  · exact .pair cv_quad6_12_2_1_0_2 cv_quad6_12_2_2_0_2
  · exact .pair cv_quad6_12_2_1_0_3 cv_quad6_12_2_2_0_3
  · exact .pair cv_quad6_12_2_1_0_4 cv_quad6_12_2_2_0_4
  · exact .pair cv_quad6_12_2_1_0_5 cv_quad6_12_2_2_0_5
  · exact .pair cv_quad6_12_2_1_0_6 cv_quad6_12_2_2_0_6

theorem route_lin6_12_3 : Flight14 12 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .both rfl (by decide) cv_lin6_12_3_1_1_0 cv_lin6_12_3_1_2_0 cv_lin6_12_3_2_1_0 cv_lin6_12_3_2_2_0
  · exact .both rfl (by decide) cv_lin6_12_3_1_1_1 cv_lin6_12_3_1_2_1 cv_lin6_12_3_2_1_1 cv_lin6_12_3_2_2_1
  · exact .both rfl (by decide) cv_lin6_12_3_1_1_2 cv_lin6_12_3_1_2_2 cv_lin6_12_3_2_1_2 cv_lin6_12_3_2_2_2
  · exact .both rfl (by decide) cv_lin6_12_3_1_1_3 cv_lin6_12_3_1_2_3 cv_lin6_12_3_2_1_3 cv_lin6_12_3_2_2_3
  · exact .pair cv_lin6_12_3_1_0_4 cv_lin6_12_3_2_0_4
  · exact .fixed cv_lin6_12_3_0_0_5
  · exact .fixed cv_lin6_12_3_0_0_6

theorem route_quad6_12_3 : Flight14 12 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad6_12_3_1_0_0 cv_quad6_12_3_2_0_0
  · exact .pair cv_quad6_12_3_1_0_1 cv_quad6_12_3_2_0_1
  · exact .pair cv_quad6_12_3_1_0_2 cv_quad6_12_3_2_0_2
  · exact .pair cv_quad6_12_3_1_0_3 cv_quad6_12_3_2_0_3
  · exact .pair cv_quad6_12_3_1_0_4 cv_quad6_12_3_2_0_4
  · exact .pair cv_quad6_12_3_1_0_5 cv_quad6_12_3_2_0_5
  · exact .pair cv_quad6_12_3_1_0_6 cv_quad6_12_3_2_0_6

theorem route_quad7_12_2 : Flight14 12 7 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad7_12_2_0_0_0
  · exact .fixed cv_quad7_12_2_0_0_1
  · exact .fixed cv_quad7_12_2_0_0_2
  · exact .fixed cv_quad7_12_2_0_0_3
  · exact .fixed cv_quad7_12_2_0_0_4
  · exact .fixed cv_quad7_12_2_0_0_5
  · exact .fixed cv_quad7_12_2_0_0_6
  · exact .fixed cv_quad7_12_2_0_0_7

theorem route_quad7_12_3 : Flight14 12 7 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad7_12_3_1_0_0 cv_quad7_12_3_2_0_0
  · exact .pair cv_quad7_12_3_1_0_1 cv_quad7_12_3_2_0_1
  · exact .pair cv_quad7_12_3_1_0_2 cv_quad7_12_3_2_0_2
  · exact .pair cv_quad7_12_3_1_0_3 cv_quad7_12_3_2_0_3
  · exact .pair cv_quad7_12_3_1_0_4 cv_quad7_12_3_2_0_4
  · exact .pair cv_quad7_12_3_1_0_5 cv_quad7_12_3_2_0_5
  · exact .pair cv_quad7_12_3_1_0_6 cv_quad7_12_3_2_0_6
  · exact .pair cv_quad7_12_3_1_0_7 cv_quad7_12_3_2_0_7

theorem route_lin6_13_2 : Flight14 13 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .both rfl (by decide) cv_lin6_13_2_1_1_0 cv_lin6_13_2_1_2_0 cv_lin6_13_2_2_1_0 cv_lin6_13_2_2_2_0
  · exact .both rfl (by decide) cv_lin6_13_2_1_1_1 cv_lin6_13_2_1_2_1 cv_lin6_13_2_2_1_1 cv_lin6_13_2_2_2_1
  · exact .both rfl (by decide) cv_lin6_13_2_1_1_2 cv_lin6_13_2_1_2_2 cv_lin6_13_2_2_1_2 cv_lin6_13_2_2_2_2
  · exact .both rfl (by decide) cv_lin6_13_2_1_1_3 cv_lin6_13_2_1_2_3 cv_lin6_13_2_2_1_3 cv_lin6_13_2_2_2_3
  · exact .fixed cv_lin6_13_2_0_0_4
  · exact .fixed cv_lin6_13_2_0_0_5
  · exact .fixed cv_lin6_13_2_0_0_6

theorem route_quad6_13_2 : Flight14 13 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad6_13_2_1_0_0 cv_quad6_13_2_2_0_0
  · exact .pair cv_quad6_13_2_1_0_1 cv_quad6_13_2_2_0_1
  · exact .pair cv_quad6_13_2_1_0_2 cv_quad6_13_2_2_0_2
  · exact .pair cv_quad6_13_2_1_0_3 cv_quad6_13_2_2_0_3
  · exact .pair cv_quad6_13_2_1_0_4 cv_quad6_13_2_2_0_4
  · exact .pair cv_quad6_13_2_1_0_5 cv_quad6_13_2_2_0_5
  · exact .pair cv_quad6_13_2_1_0_6 cv_quad6_13_2_2_0_6

theorem route_lin6_13_3 : Flight14 13 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .both rfl (by decide) cv_lin6_13_3_1_1_0 cv_lin6_13_3_1_2_0 cv_lin6_13_3_2_1_0 cv_lin6_13_3_2_2_0
  · exact .both rfl (by decide) cv_lin6_13_3_1_1_1 cv_lin6_13_3_1_2_1 cv_lin6_13_3_2_1_1 cv_lin6_13_3_2_2_1
  · exact .both rfl (by decide) cv_lin6_13_3_1_1_2 cv_lin6_13_3_1_2_2 cv_lin6_13_3_2_1_2 cv_lin6_13_3_2_2_2
  · exact .both rfl (by decide) cv_lin6_13_3_1_1_3 cv_lin6_13_3_1_2_3 cv_lin6_13_3_2_1_3 cv_lin6_13_3_2_2_3
  · exact .fixed cv_lin6_13_3_0_0_4
  · exact .fixed cv_lin6_13_3_0_0_5
  · exact .fixed cv_lin6_13_3_0_0_6

theorem route_quad6_13_3 : Flight14 13 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad6_13_3_1_0_0 cv_quad6_13_3_2_0_0
  · exact .pair cv_quad6_13_3_1_0_1 cv_quad6_13_3_2_0_1
  · exact .pair cv_quad6_13_3_1_0_2 cv_quad6_13_3_2_0_2
  · exact .pair cv_quad6_13_3_1_0_3 cv_quad6_13_3_2_0_3
  · exact .pair cv_quad6_13_3_1_0_4 cv_quad6_13_3_2_0_4
  · exact .pair cv_quad6_13_3_1_0_5 cv_quad6_13_3_2_0_5
  · exact .pair cv_quad6_13_3_1_0_6 cv_quad6_13_3_2_0_6

theorem route_quad7_13_2 : Flight14 13 7 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad7_13_2_1_0_0 cv_quad7_13_2_2_0_0
  · exact .pair cv_quad7_13_2_1_0_1 cv_quad7_13_2_2_0_1
  · exact .pair cv_quad7_13_2_1_0_2 cv_quad7_13_2_2_0_2
  · exact .pair cv_quad7_13_2_1_0_3 cv_quad7_13_2_2_0_3
  · exact .pair cv_quad7_13_2_1_0_4 cv_quad7_13_2_2_0_4
  · exact .pair cv_quad7_13_2_1_0_5 cv_quad7_13_2_2_0_5
  · exact .pair cv_quad7_13_2_1_0_6 cv_quad7_13_2_2_0_6
  · exact .pair cv_quad7_13_2_1_0_7 cv_quad7_13_2_2_0_7

theorem route_quad7_13_3 : Flight14 13 7 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad7_13_3_1_0_0 cv_quad7_13_3_2_0_0
  · exact .pair cv_quad7_13_3_1_0_1 cv_quad7_13_3_2_0_1
  · exact .pair cv_quad7_13_3_1_0_2 cv_quad7_13_3_2_0_2
  · exact .pair cv_quad7_13_3_1_0_3 cv_quad7_13_3_2_0_3
  · exact .pair cv_quad7_13_3_1_0_4 cv_quad7_13_3_2_0_4
  · exact .pair cv_quad7_13_3_1_0_5 cv_quad7_13_3_2_0_5
  · exact .pair cv_quad7_13_3_1_0_6 cv_quad7_13_3_2_0_6
  · exact .pair cv_quad7_13_3_1_0_7 cv_quad7_13_3_2_0_7

theorem route_lin6_14_2 : Flight14 14 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_14_2_0_0_0
  · exact .fixed cv_lin6_14_2_0_0_1
  · exact .fixed cv_lin6_14_2_0_0_2
  · exact .fixed cv_lin6_14_2_0_0_3
  · exact .fixed cv_lin6_14_2_0_0_4
  · exact .fixed cv_lin6_14_2_0_0_5
  · exact .fixed cv_lin6_14_2_0_0_6

theorem route_quad6_14_2 : Flight14 14 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_14_2_0_0_0
  · exact .fixed cv_quad6_14_2_0_0_1
  · exact .fixed cv_quad6_14_2_0_0_2
  · exact .fixed cv_quad6_14_2_0_0_3
  · exact .fixed cv_quad6_14_2_0_0_4
  · exact .fixed cv_quad6_14_2_0_0_5
  · exact .fixed cv_quad6_14_2_0_0_6

theorem route_lin6_14_3 : Flight14 14 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_14_3_0_0_0
  · exact .fixed cv_lin6_14_3_0_0_1
  · exact .fixed cv_lin6_14_3_0_0_2
  · exact .fixed cv_lin6_14_3_0_0_3
  · exact .fixed cv_lin6_14_3_0_0_4
  · exact .fixed cv_lin6_14_3_0_0_5
  · exact .fixed cv_lin6_14_3_0_0_6

theorem route_quad6_14_3 : Flight14 14 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_14_3_0_0_0
  · exact .fixed cv_quad6_14_3_0_0_1
  · exact .fixed cv_quad6_14_3_0_0_2
  · exact .fixed cv_quad6_14_3_0_0_3
  · exact .fixed cv_quad6_14_3_0_0_4
  · exact .fixed cv_quad6_14_3_0_0_5
  · exact .fixed cv_quad6_14_3_0_0_6

theorem route_quad7_14_2 : Flight14 14 7 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad7_14_2_0_0_0
  · exact .fixed cv_quad7_14_2_0_0_1
  · exact .fixed cv_quad7_14_2_0_0_2
  · exact .fixed cv_quad7_14_2_0_0_3
  · exact .fixed cv_quad7_14_2_0_0_4
  · exact .fixed cv_quad7_14_2_0_0_5
  · exact .fixed cv_quad7_14_2_0_0_6
  · exact .fixed cv_quad7_14_2_0_0_7

theorem route_seven7_14_3 : Plain14 14 7 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_seven7_14_3_1_0_0 cv_seven7_14_3_2_0_0
  · exact .pair cv_seven7_14_3_1_0_1 cv_seven7_14_3_2_0_1
  · exact .pair cv_seven7_14_3_1_0_2 cv_seven7_14_3_2_0_2
  · exact .pair cv_seven7_14_3_1_0_3 cv_seven7_14_3_2_0_3
  · exact .pair cv_seven7_14_3_1_0_4 cv_seven7_14_3_2_0_4
  · exact .pair cv_seven7_14_3_1_0_5 cv_seven7_14_3_2_0_5
  · exact .pair cv_seven7_14_3_1_0_6 cv_seven7_14_3_2_0_6
  · exact .pair cv_seven7_14_3_1_0_7 cv_seven7_14_3_2_0_7

theorem route_quad7_14_3 : Flight14 14 7 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad7_14_3_1_0_0 cv_quad7_14_3_2_0_0
  · exact .pair cv_quad7_14_3_1_0_1 cv_quad7_14_3_2_0_1
  · exact .pair cv_quad7_14_3_1_0_2 cv_quad7_14_3_2_0_2
  · exact .pair cv_quad7_14_3_1_0_3 cv_quad7_14_3_2_0_3
  · exact .pair cv_quad7_14_3_1_0_4 cv_quad7_14_3_2_0_4
  · exact .pair cv_quad7_14_3_1_0_5 cv_quad7_14_3_2_0_5
  · exact .pair cv_quad7_14_3_1_0_6 cv_quad7_14_3_2_0_6
  · exact .pair cv_quad7_14_3_1_0_7 cv_quad7_14_3_2_0_7

theorem route_five5_15_3 : Plain14 15 5 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_five5_15_3_0_0_0
  · exact .fixed cv_five5_15_3_0_0_1
  · exact .fixed cv_five5_15_3_0_0_2
  · exact .pair cv_five5_15_3_1_0_3 cv_five5_15_3_2_0_3
  · refine .crest ?_
    intro d hd hb
    have hmin : 14 ≤ d := by omega
    interval_cases d
    · exact cv_five5_15_3_0_14_4
    · exact cv_five5_15_3_0_15_4
  · refine .crest ?_
    intro d hd hb
    have hmin : 15 ≤ d := by omega
    interval_cases d
    · exact cv_five5_15_3_0_15_5

theorem route_lin6_15_2 : Flight14 15 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_15_2_0_0_0
  · exact .fixed cv_lin6_15_2_0_0_1
  · exact .fixed cv_lin6_15_2_0_0_2
  · exact .fixed cv_lin6_15_2_0_0_3
  · exact .fixed cv_lin6_15_2_0_0_4
  · exact .fixed cv_lin6_15_2_0_0_5
  · exact .fixed cv_lin6_15_2_0_0_6

theorem route_quad6_15_2 : Flight14 15 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_15_2_0_0_0
  · exact .fixed cv_quad6_15_2_0_0_1
  · exact .fixed cv_quad6_15_2_0_0_2
  · exact .fixed cv_quad6_15_2_0_0_3
  · exact .fixed cv_quad6_15_2_0_0_4
  · exact .fixed cv_quad6_15_2_0_0_5
  · exact .fixed cv_quad6_15_2_0_0_6

theorem route_lin6_15_3 : Flight14 15 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_15_3_0_0_0
  · exact .fixed cv_lin6_15_3_0_0_1
  · exact .fixed cv_lin6_15_3_0_0_2
  · exact .fixed cv_lin6_15_3_0_0_3
  · exact .fixed cv_lin6_15_3_0_0_4
  · exact .fixed cv_lin6_15_3_0_0_5
  · exact .fixed cv_lin6_15_3_0_0_6

theorem route_quad6_15_3 : Flight14 15 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_15_3_0_0_0
  · exact .fixed cv_quad6_15_3_0_0_1
  · exact .fixed cv_quad6_15_3_0_0_2
  · exact .fixed cv_quad6_15_3_0_0_3
  · exact .fixed cv_quad6_15_3_0_0_4
  · exact .fixed cv_quad6_15_3_0_0_5
  · exact .fixed cv_quad6_15_3_0_0_6

theorem route_quad7_15_2 : Flight14 15 7 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad7_15_2_0_0_0
  · exact .fixed cv_quad7_15_2_0_0_1
  · exact .fixed cv_quad7_15_2_0_0_2
  · exact .fixed cv_quad7_15_2_0_0_3
  · exact .fixed cv_quad7_15_2_0_0_4
  · exact .fixed cv_quad7_15_2_0_0_5
  · exact .fixed cv_quad7_15_2_0_0_6
  · exact .fixed cv_quad7_15_2_0_0_7

theorem route_seven7_15_3 : Plain14 15 7 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_seven7_15_3_0_0_0
  · exact .fixed cv_seven7_15_3_0_0_1
  · exact .fixed cv_seven7_15_3_0_0_2
  · exact .fixed cv_seven7_15_3_0_0_3
  · exact .fixed cv_seven7_15_3_0_0_4
  · exact .fixed cv_seven7_15_3_0_0_5
  · exact .fixed cv_seven7_15_3_0_0_6
  · exact .fixed cv_seven7_15_3_0_0_7

theorem route_quad7_15_3 : Flight14 15 7 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad7_15_3_1_0_0 cv_quad7_15_3_2_0_0
  · exact .pair cv_quad7_15_3_1_0_1 cv_quad7_15_3_2_0_1
  · exact .pair cv_quad7_15_3_1_0_2 cv_quad7_15_3_2_0_2
  · exact .pair cv_quad7_15_3_1_0_3 cv_quad7_15_3_2_0_3
  · exact .pair cv_quad7_15_3_1_0_4 cv_quad7_15_3_2_0_4
  · exact .pair cv_quad7_15_3_1_0_5 cv_quad7_15_3_2_0_5
  · exact .pair cv_quad7_15_3_1_0_6 cv_quad7_15_3_2_0_6
  · exact .pair cv_quad7_15_3_1_0_7 cv_quad7_15_3_2_0_7

theorem route_lin6_16_2 : Flight14 16 6 2 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_16_2_0_0_0
  · exact .fixed cv_lin6_16_2_0_0_1
  · exact .fixed cv_lin6_16_2_0_0_2
  · exact .fixed cv_lin6_16_2_0_0_3
  · exact .fixed cv_lin6_16_2_0_0_4
  · exact .fixed cv_lin6_16_2_0_0_5
  · exact .fixed cv_lin6_16_2_0_0_6

theorem route_quad6_16_2 : Flight14 16 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_16_2_0_0_0
  · exact .fixed cv_quad6_16_2_0_0_1
  · exact .fixed cv_quad6_16_2_0_0_2
  · exact .fixed cv_quad6_16_2_0_0_3
  · exact .fixed cv_quad6_16_2_0_0_4
  · exact .fixed cv_quad6_16_2_0_0_5
  · exact .fixed cv_quad6_16_2_0_0_6

theorem route_lin6_16_3 : Flight14 16 6 3 1 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_lin6_16_3_0_0_0
  · exact .fixed cv_lin6_16_3_0_0_1
  · exact .fixed cv_lin6_16_3_0_0_2
  · exact .fixed cv_lin6_16_3_0_0_3
  · exact .fixed cv_lin6_16_3_0_0_4
  · exact .fixed cv_lin6_16_3_0_0_5
  · exact .fixed cv_lin6_16_3_0_0_6

theorem route_quad6_16_3 : Flight14 16 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_16_3_0_0_0
  · exact .fixed cv_quad6_16_3_0_0_1
  · exact .fixed cv_quad6_16_3_0_0_2
  · exact .pair cv_quad6_16_3_1_0_3 cv_quad6_16_3_2_0_3
  · exact .pair cv_quad6_16_3_1_0_4 cv_quad6_16_3_2_0_4
  · exact .fixed cv_quad6_16_3_0_0_5
  · exact .fixed cv_quad6_16_3_0_0_6

theorem route_quad7_16_2 : Flight14 16 7 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad7_16_2_0_0_0
  · exact .fixed cv_quad7_16_2_0_0_1
  · exact .fixed cv_quad7_16_2_0_0_2
  · exact .fixed cv_quad7_16_2_0_0_3
  · exact .fixed cv_quad7_16_2_0_0_4
  · exact .fixed cv_quad7_16_2_0_0_5
  · exact .fixed cv_quad7_16_2_0_0_6
  · exact .fixed cv_quad7_16_2_0_0_7

theorem route_seven7_16_3 : Plain14 16 7 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_seven7_16_3_0_0_0
  · exact .fixed cv_seven7_16_3_0_0_1
  · exact .fixed cv_seven7_16_3_0_0_2
  · exact .fixed cv_seven7_16_3_0_0_3
  · exact .fixed cv_seven7_16_3_0_0_4
  · exact .fixed cv_seven7_16_3_0_0_5
  · exact .fixed cv_seven7_16_3_0_0_6
  · exact .fixed cv_seven7_16_3_0_0_7

theorem route_quad7_16_3 : Flight14 16 7 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad7_16_3_1_0_0 cv_quad7_16_3_2_0_0
  · exact .pair cv_quad7_16_3_1_0_1 cv_quad7_16_3_2_0_1
  · exact .pair cv_quad7_16_3_1_0_2 cv_quad7_16_3_2_0_2
  · exact .pair cv_quad7_16_3_1_0_3 cv_quad7_16_3_2_0_3
  · exact .pair cv_quad7_16_3_1_0_4 cv_quad7_16_3_2_0_4
  · exact .pair cv_quad7_16_3_1_0_5 cv_quad7_16_3_2_0_5
  · exact .pair cv_quad7_16_3_1_0_6 cv_quad7_16_3_2_0_6
  · exact .pair cv_quad7_16_3_1_0_7 cv_quad7_16_3_2_0_7

theorem route_quad6_17_2 : Flight14 17 6 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_17_2_0_0_0
  · exact .fixed cv_quad6_17_2_0_0_1
  · exact .fixed cv_quad6_17_2_0_0_2
  · exact .fixed cv_quad6_17_2_0_0_3
  · exact .fixed cv_quad6_17_2_0_0_4
  · exact .fixed cv_quad6_17_2_0_0_5
  · exact .fixed cv_quad6_17_2_0_0_6

theorem route_quad6_17_3 : Flight14 17 6 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad6_17_3_0_0_0
  · exact .fixed cv_quad6_17_3_0_0_1
  · exact .fixed cv_quad6_17_3_0_0_2
  · exact .fixed cv_quad6_17_3_0_0_3
  · exact .fixed cv_quad6_17_3_0_0_4
  · exact .fixed cv_quad6_17_3_0_0_5
  · exact .fixed cv_quad6_17_3_0_0_6

theorem route_quad7_17_2 : Flight14 17 7 2 2 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_quad7_17_2_0_0_0
  · exact .fixed cv_quad7_17_2_0_0_1
  · exact .fixed cv_quad7_17_2_0_0_2
  · exact .fixed cv_quad7_17_2_0_0_3
  · exact .fixed cv_quad7_17_2_0_0_4
  · exact .fixed cv_quad7_17_2_0_0_5
  · exact .fixed cv_quad7_17_2_0_0_6
  · exact .fixed cv_quad7_17_2_0_0_7

theorem route_seven7_17_3 : Plain14 17 7 := by
  intro g hg hn
  interval_cases g
  · exact .fixed cv_seven7_17_3_0_0_0
  · exact .fixed cv_seven7_17_3_0_0_1
  · exact .fixed cv_seven7_17_3_0_0_2
  · exact .fixed cv_seven7_17_3_0_0_3
  · exact .fixed cv_seven7_17_3_0_0_4
  · exact .fixed cv_seven7_17_3_0_0_5
  · exact .fixed cv_seven7_17_3_0_0_6
  · exact .fixed cv_seven7_17_3_0_0_7

theorem route_quad7_17_3 : Flight14 17 7 3 2 := by
  intro g hg hn
  interval_cases g
  · exact .pair cv_quad7_17_3_1_0_0 cv_quad7_17_3_2_0_0
  · exact .pair cv_quad7_17_3_1_0_1 cv_quad7_17_3_2_0_1
  · exact .pair cv_quad7_17_3_1_0_2 cv_quad7_17_3_2_0_2
  · exact .pair cv_quad7_17_3_1_0_3 cv_quad7_17_3_2_0_3
  · exact .pair cv_quad7_17_3_1_0_4 cv_quad7_17_3_2_0_4
  · exact .pair cv_quad7_17_3_1_0_5 cv_quad7_17_3_2_0_5
  · exact .pair cv_quad7_17_3_1_0_6 cv_quad7_17_3_2_0_6
  · exact .pair cv_quad7_17_3_1_0_7 cv_quad7_17_3_2_0_7

theorem plan_lin6 {b r : ℕ} (hl : 2≤b) (hr : b≤16) (hlo : 2≤r) (hhi : r≤3) (hd : r≤b) :
    Flight14 b 6 r 1 := by
  interval_cases r
  · interval_cases b
    · exact route_lin6_2_2
    · exact route_lin6_3_2
    · exact route_lin6_4_2
    · exact route_lin6_5_2
    · exact route_lin6_6_2
    · exact route_lin6_7_2
    · exact route_lin6_8_2
    · exact route_lin6_9_2
    · exact route_lin6_10_2
    · exact route_lin6_11_2
    · exact route_lin6_12_2
    · exact route_lin6_13_2
    · exact route_lin6_14_2
    · exact route_lin6_15_2
    · exact route_lin6_16_2
  · interval_cases b
    · exact route_lin6_3_3
    · exact route_lin6_4_3
    · exact route_lin6_5_3
    · exact route_lin6_6_3
    · exact route_lin6_7_3
    · exact route_lin6_8_3
    · exact route_lin6_9_3
    · exact route_lin6_10_3
    · exact route_lin6_11_3
    · exact route_lin6_12_3
    · exact route_lin6_13_3
    · exact route_lin6_14_3
    · exact route_lin6_15_3
    · exact route_lin6_16_3

theorem plan_quad6 {b r : ℕ} (hl : 2≤b) (hr : b≤17) (hlo : 2≤r) (hhi : r≤3) (hd : r≤b) :
    Flight14 b 6 r 2 := by
  interval_cases r
  · interval_cases b
    · exact route_quad6_2_2
    · exact route_quad6_3_2
    · exact route_quad6_4_2
    · exact route_quad6_5_2
    · exact route_quad6_6_2
    · exact route_quad6_7_2
    · exact route_quad6_8_2
    · exact route_quad6_9_2
    · exact route_quad6_10_2
    · exact route_quad6_11_2
    · exact route_quad6_12_2
    · exact route_quad6_13_2
    · exact route_quad6_14_2
    · exact route_quad6_15_2
    · exact route_quad6_16_2
    · exact route_quad6_17_2
  · interval_cases b
    · exact route_quad6_3_3
    · exact route_quad6_4_3
    · exact route_quad6_5_3
    · exact route_quad6_6_3
    · exact route_quad6_7_3
    · exact route_quad6_8_3
    · exact route_quad6_9_3
    · exact route_quad6_10_3
    · exact route_quad6_11_3
    · exact route_quad6_12_3
    · exact route_quad6_13_3
    · exact route_quad6_14_3
    · exact route_quad6_15_3
    · exact route_quad6_16_3
    · exact route_quad6_17_3

theorem plan_quad7 {b r : ℕ} (hl : 9≤b) (hr : b≤17) (hlo : 2≤r) (hhi : r≤3) (hd : r≤b) :
    Flight14 b 7 r 2 := by
  interval_cases r
  · interval_cases b
    · exact route_quad7_9_2
    · exact route_quad7_10_2
    · exact route_quad7_11_2
    · exact route_quad7_12_2
    · exact route_quad7_13_2
    · exact route_quad7_14_2
    · exact route_quad7_15_2
    · exact route_quad7_16_2
    · exact route_quad7_17_2
  · interval_cases b
    · exact route_quad7_9_3
    · exact route_quad7_10_3
    · exact route_quad7_11_3
    · exact route_quad7_12_3
    · exact route_quad7_13_3
    · exact route_quad7_14_3
    · exact route_quad7_15_3
    · exact route_quad7_16_3
    · exact route_quad7_17_3

theorem plan_seven {b : ℕ} (hl : 14≤b) (hr : b≤17) : Plain14 b 7 := by
  interval_cases b
  · exact route_seven7_14_3
  · exact route_seven7_15_3
  · exact route_seven7_16_3
  · exact route_seven7_17_3
end Peak7114Low
