import ProximityPrize.SubmissionLower.Band2316_WideShrink

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Koala6972.Band2316.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969
open Koala6972.Band2316.WideShrink
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open P1_7_4 (Mass)

section Prof_p_h014H
def p_h014H : Profile where
  helperShape := ![⟨310, 430, 95, 3996⟩, ⟨365, 506, 113, 4780⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 27660⟩]
  historyTable := [
    ![13260, 152012, 705004, 3562703],
    ![8382, 91336, 560448, 2782224],
    ![4007, 44284, 447228, 2192825],
    ![3277, 42780, 342128, 1933276],
    ![2261, 29286, 221880, 1165386],
    ![1307, 17081, 149881, 846667],
    ![1307, 17081, 149881, 846667],
    ![1240, 17081, 146309, 846667],
    ![728, 10503, 104882, 639041],
    ![435, 9701, 100352, 639041],
    ![435, 7067, 66074, 317774],
    ![435, 7067, 66074, 317774],
    ![435, 6236, 54376, 261829],
    ![351, 6236, 54376, 261829],
    ![260, 6236, 54376, 261829],
    ![260, 3786, 37930, 160178],
    ![260, 3786, 37930, 160178],
    ![260, 3786, 37930, 160178],
    ![260, 3704, 36616, 160178],
    ![260, 3704, 36616, 160178],
    ![260, (1183437284 / 329219 : ℚ), (5908488 / 169 : ℚ), (5325011 / 40 : ℚ)]
  ]
  degreeRates := [202788968, 139291632, 125908174, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 56500908, 74652640, 80599776, 80599776, 109294200, 117795456, 181283454]
  heightRates := [1836719, 2785232, 3098082, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 7146132, 5355870, 4945939, 4945939, 3602210, 3324846, 2096024]
  retainedCredit := ![96228883052280, 1707946322616, 227934207360, 6433577010]
  lossCap := 126548389343037357
  prefixCap := 128099868486679541
  degCap := 260
  widCap := 3594

private def p_h014H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![4780, 393, 113, 0],
  ![4780, 393, 113, 0],
  ![9034, 521, 149, 0],
  ![9034, 521, 149, 0],
  ![9034, 521, 149, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![33618, 1940, 560, 0],
  ![33618, 1940, 560, 0],
  ![37176, 1940, 560, 0],
  ![65287, 2283, 645, 0],
  ![65287, 2283, 645, 0],
  ![67236, 3880, 1120, 0],
  ![67236, 4566, 1290, 0],
  ![67236, 4566, 1290, 0],
  ![100854, 5820, 1680, 0],
  ![100854, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_h014H_seedTab (i : ℕ) : Mass := p_h014H_seedTabList.getD i (fun _ => 0)
private theorem p_h014H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h014H.cutWeight 0) i k = p_h014H_seedTab i k :=
  running_eq_table 21 (p_h014H.cutWeight 0) p_h014H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h014H_seedLimit_eq : p_h014H.seedLimit = 519460037 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_h014H.cutWeight 0) p_h014H.history p_h014H_seedTab p_h014H_seedRun]
  decide +kernel

private def p_h014H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 4780, 506],
  ![0, 0, 4780, 506],
  ![0, 0, 9034, 670],
  ![0, 0, 9034, 670],
  ![0, 0, 9034, 670],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 33618, 2500],
  ![0, 0, 33618, 2500],
  ![0, 0, 37176, 2500],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 2928],
  ![0, 0, 67236, 5000],
  ![0, 0, 67236, 5856],
  ![0, 0, 67236, 5856],
  ![0, 0, 100854, 7500],
  ![0, 0, 100854, 8784],
  ![0, 0, 530820, 8784]
]
private def p_h014H_pointTab (i : ℕ) : Mass := p_h014H_pointTabList.getD i (fun _ => 0)
private theorem p_h014H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h014H.cutWeight 2) i k = p_h014H_pointTab i k :=
  running_eq_table 21 (p_h014H.cutWeight 2) p_h014H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h014H_pointLimit_eq : p_h014H.pointLimit = 405525006432 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_h014H.cutWeight 2) (fun _ => p_h014H.initialMass) p_h014H_pointTab p_h014H_pointRun]
  decide +kernel

private def p_h014H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![969331267040, 88475581244, 22915153384, 207549247],
  ![969331267040, 88475581244, 22915153384, 314731216],
  ![1137454443916, 93586231442, 22915153384, 461614218],
  ![1137454443916, 93586231442, 22915153384, 571146651],
  ![1137454443916, 93586231442, 22915153384, 869841289],
  ![1555253979488, 173179584716, 25651189168, 1376963534],
  ![1555253979488, 173179584716, 25651189168, 1376963534],
  ![1555253979488, 173179584716, 25651189168, 1427287680],
  ![1555253979488, 181566616250, 25651189168, 2187637200],
  ![1555253979488, 195746142154, 25651189168, 2536479680],
  ![2196440434500, 333481418470, 36587740000, 3443672400],
  ![2196440434500, 333481418470, 36587740000, 3443672400],
  ![2196440434500, 369157063704, 36587740000, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 4609255140],
  ![5019344903040, 649759518520, 83610956800, 5998574400],
  ![5019344903040, 649759518520, 103973711040, 6380261310],
  ![5019344903040, 649759518520, 103973711040, 6380261310],
  ![11022757246800, 999389531340, 183614256000, 6380261310],
  ![11022757246800, 1082676799224, 227934207360, 6433577010],
  ![96228883052280, 1707946322616, 227934207360, 6433577010]
]
private def p_h014H_chTab (i : ℕ) : Mass := p_h014H_chTabList.getD i (fun _ => 0)
private theorem p_h014H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_h014H.chargedWeight i k = p_h014H_chTab i k :=
  running_eq_table 21 p_h014H.chargedWeight p_h014H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_h014H_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 152012, 705004, [(152012, 88475581244), (91336, 0), (44284, 5110650198), (42780, 0), (29286, 0), (17081, 79593353274), (17081, 0), (17081, 0), (10503, 8387031534), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (3786, 122605757481), (3786, 0), (3786, 0), (3704, 349630012820), (3704, 83287267884), ((1183437284 / 329219 : ℚ), 625269523392)], [(705004, 22915153384), (560448, 0), (447228, 0), (342128, 0), (221880, 0), (149881, 2736035784), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 10936550832), (66074, 0), (54376, 0), (54376, 9997414025), (54376, 0), (37930, 37025802775), (37930, 20362754240), (37930, 0), (36616, 79640544960), (36616, 44319951360), ((5908488 / 169 : ℚ), 0)]⟩
private def p_h014H_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_h014H_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨144556, (28594891033528548901 / 925074009882624 : ℚ), 88475581244⟩,
  ⟨257776, 134931, (113641641821345379445 / 1188249132 : ℚ)⟩,
  ⟨362876, (129907590268574034277 / 925074009882624 : ℚ), 173179584716⟩,
  ⟨483124, 144945, (312841528665410335861 / 1188249132 : ℚ)⟩,
  ⟨555123, 144945, (379445932302949381237 / 1188249132 : ℚ)⟩,
  ⟨558695, 144945, (382750296666250114165 / 1188249132 : ℚ)⟩,
  ⟨600122, 145776, (420304601171445118069 / 1188249132 : ℚ)⟩,
  ⟨604652, 145776, (424495186436213404789 / 1188249132 : ℚ)⟩,
  ⟨638930, 145776, (456204873346969990261 / 1188249132 : ℚ)⟩,
  ⟨650628, 145776, (467026389114576925813 / 1188249132 : ℚ)⟩,
  ⟨667074, 145776, (482240156281106560117 / 1188249132 : ℚ)⟩,
  ⟨668388, 145776, (483455703530092328053 / 1188249132 : ℚ)⟩,
  ⟨(113237188 / 169 : ℚ), 145776, (81962679390932943233341 / 200814103308 : ℚ)⟩,
  ⟨705004, 145776, (517328213475954488437 / 1188249132 : ℚ)⟩
]
private theorem p_h014H_pointwise : p_h014H.Pointwise :=
  pointwise_of_checked p_h014H p_h014H_chTab p_h014H_chRun p_h014H_frame p_h014H_v0 p_h014H_rest 83532697365017879
    (by decide +kernel) (by decide +kernel) (by rw [p_h014H_seedLimit_eq]; decide +kernel)

private theorem p_h014H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_h014H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_h014H.movingShape j) (WideData.reserve j) true k) ≤
      p_h014H.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 63 (by decide)).trans (by decide +kernel))

private theorem p_h014H_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_h014H.degreeRate i.val) (p_h014H.heightRate i.val) ∧
    min p_h014H.seedLimit (P1_7_4.dotQ (p_h014H.cutWeight 0 i.val) (p_h014H.history i.val)) ≤ p_h014H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_h014H.degreeRate i.val : ℚ) ∧
      min p_h014H.seedLimit (P1_7_4.dotQ (p_h014H.cutWeight 0 i.val) (p_h014H.history i.val)) ≤ (p_h014H.degreeRate i.val : ℚ) := by
    rw [p_h014H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_h014H.degreeRate 0) (p_h014H.heightRate 0) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 1) (p_h014H.heightRate 1) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 2) (p_h014H.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 3) (p_h014H.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 4) (p_h014H.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 5) (p_h014H.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 6) (p_h014H.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 7) (p_h014H.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 8) (p_h014H.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 9) (p_h014H.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 10) (p_h014H.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 11) (p_h014H.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 12) (p_h014H.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 13) (p_h014H.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 14) (p_h014H.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 15) (p_h014H.heightRate 15) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 16) (p_h014H.heightRate 16) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 17) (p_h014H.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 18) (p_h014H.heightRate 18) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 19) (p_h014H.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h014H.degreeRate 20) (p_h014H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_h014H_valid : p_h014H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_h014H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_h014H_seedLimit_eq]; decide +kernel
  rate_spec := p_h014H_rate_spec
  pointwise := p_h014H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_h014H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_h014H

section Prof_p_kH0_h4H
def p_kH0_h4H : Profile where
  helperShape := ![⟨365, 506, 113, 6886⟩, ⟨365, 506, 113, 6886⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 27660⟩]
  historyTable := [
    ![13870, 168356, 785889, 4331177],
    ![8382, 110817, 560448, 2871462],
    ![4007, 53644, 541998, 2871462],
    ![3277, 42780, 342128, 1933276],
    ![2261, 29286, 221880, 1165386],
    ![1307, 17081, 149881, 846667],
    ![1307, 17081, 149881, 846667],
    ![1240, 17081, 146309, 846667],
    ![728, 10503, 104882, 639041],
    ![435, 9701, 100352, 639041],
    ![435, 7067, 66074, 317774],
    ![435, 7067, 66074, 317774],
    ![435, 6236, 54376, 261829],
    ![351, 6236, 54376, 261829],
    ![260, 6236, 54376, 261829],
    ![260, 3786, 37930, 160178],
    ![260, 3786, 37930, 160178],
    ![260, 3786, 37930, 160178],
    ![260, 3704, 36616, 160178],
    ![260, 3704, 36616, 160178],
    ![260, (1183437284 / 329219 : ℚ), (5908488 / 169 : ℚ), (5325011 / 40 : ℚ)]
  ]
  degreeRates := [250478185, 164600157, 144905464, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 56500908, 74652640, 80599776, 80599776, 109294200, 117795456, 181283454]
  heightRates := [1444142, 2323932, 2662160, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 7146132, 5355870, 4945939, 4945939, 3602210, 3324846, 2096024]
  retainedCredit := ![96228883052280, 1707946322616, 227934207360, 6433577010]
  lossCap := 153222252218325796
  prefixCap := 154946134474342855
  degCap := 260
  widCap := 3594

private def p_kH0_h4H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6886, 393, 113, 0],
  ![6886, 393, 113, 0],
  ![9034, 521, 149, 0],
  ![9034, 521, 149, 0],
  ![9034, 521, 149, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![33618, 1940, 560, 0],
  ![33618, 1940, 560, 0],
  ![37176, 1940, 560, 0],
  ![65287, 2283, 645, 0],
  ![65287, 2283, 645, 0],
  ![67236, 3880, 1120, 0],
  ![67236, 4566, 1290, 0],
  ![67236, 4566, 1290, 0],
  ![100854, 5820, 1680, 0],
  ![100854, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_kH0_h4H_seedTab (i : ℕ) : Mass := p_kH0_h4H_seedTabList.getD i (fun _ => 0)
private theorem p_kH0_h4H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_kH0_h4H.cutWeight 0) i k = p_kH0_h4H_seedTab i k :=
  running_eq_table 21 (p_kH0_h4H.cutWeight 0) p_kH0_h4H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_kH0_h4H_seedLimit_eq : p_kH0_h4H.seedLimit = 563320312 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_kH0_h4H.cutWeight 0) p_kH0_h4H.history p_kH0_h4H_seedTab p_kH0_h4H_seedRun]
  decide +kernel

private def p_kH0_h4H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6886, 506],
  ![0, 0, 6886, 506],
  ![0, 0, 9034, 670],
  ![0, 0, 9034, 670],
  ![0, 0, 9034, 670],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 33618, 2500],
  ![0, 0, 33618, 2500],
  ![0, 0, 37176, 2500],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 2928],
  ![0, 0, 67236, 5000],
  ![0, 0, 67236, 5856],
  ![0, 0, 67236, 5856],
  ![0, 0, 100854, 7500],
  ![0, 0, 100854, 8784],
  ![0, 0, 530820, 8784]
]
private def p_kH0_h4H_pointTab (i : ℕ) : Mass := p_kH0_h4H_pointTabList.getD i (fun _ => 0)
private theorem p_kH0_h4H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_kH0_h4H.cutWeight 2) i k = p_kH0_h4H_pointTab i k :=
  running_eq_table 21 (p_kH0_h4H.cutWeight 2) p_kH0_h4H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_kH0_h4H_pointLimit_eq : p_kH0_h4H.pointLimit = 455210657748 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_kH0_h4H.cutWeight 2) (fun _ => p_kH0_h4H.initialMass) p_kH0_h4H_pointTab p_kH0_h4H_pointRun]
  decide +kernel

private def p_kH0_h4H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1724792781910, 108382288517, 28304034905, 163188046],
  ![1724792781910, 108382288517, 28304034905, 262604316],
  ![1724792781910, 108382288517, 28304034905, 396661840],
  ![1724792781910, 108382288517, 28304034905, 571146651],
  ![1724792781910, 108382288517, 28304034905, 869841289],
  ![1724792781910, 173179584716, 28304034905, 1376963534],
  ![1724792781910, 173179584716, 28304034905, 1376963534],
  ![1724792781910, 173179584716, 28304034905, 1427287680],
  ![1724792781910, 181566616250, 28304034905, 2187637200],
  ![1724792781910, 195746142154, 28304034905, 2536479680],
  ![2196440434500, 333481418470, 36587740000, 3443672400],
  ![2196440434500, 333481418470, 36587740000, 3443672400],
  ![2196440434500, 369157063704, 36587740000, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 4609255140],
  ![5019344903040, 649759518520, 83610956800, 5998574400],
  ![5019344903040, 649759518520, 103973711040, 6380261310],
  ![5019344903040, 649759518520, 103973711040, 6380261310],
  ![11022757246800, 999389531340, 183614256000, 6380261310],
  ![11022757246800, 1082676799224, 227934207360, 6433577010],
  ![96228883052280, 1707946322616, 227934207360, 6433577010]
]
private def p_kH0_h4H_chTab (i : ℕ) : Mass := p_kH0_h4H_chTabList.getD i (fun _ => 0)
private theorem p_kH0_h4H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_kH0_h4H.chargedWeight i k = p_kH0_h4H_chTab i k :=
  running_eq_table 21 p_kH0_h4H.chargedWeight p_kH0_h4H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_kH0_h4H_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 168356, 785889, [(168356, 108382288517), (110817, 0), (53644, 0), (42780, 0), (29286, 0), (17081, 64797296199), (17081, 0), (17081, 0), (10503, 8387031534), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (3786, 122605757481), (3786, 0), (3786, 0), (3704, 349630012820), (3704, 83287267884), ((1183437284 / 329219 : ℚ), 625269523392)], [(785889, 28304034905), (560448, 0), (541998, 0), (342128, 0), (221880, 0), (149881, 0), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 8283705095), (66074, 0), (54376, 0), (54376, 9997414025), (54376, 0), (37930, 37025802775), (37930, 20362754240), (37930, 0), (36616, 79640544960), (36616, 44319951360), ((5908488 / 169 : ℚ), 0)]⟩
private def p_kH0_h4H_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_kH0_h4H_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨225441, (79765374684764254105 / 925074009882624 : ℚ), 108382288517⟩,
  ⟨243891, (96832990167098666905 / 925074009882624 : ℚ), 108382288517⟩,
  ⟨443761, 161289, (261308430796879000693 / 1188249132 : ℚ)⟩,
  ⟨564009, 161289, (372546730337244771445 / 1188249132 : ℚ)⟩,
  ⟨636008, 162120, (438382397472571356277 / 1188249132 : ℚ)⟩,
  ⟨639580, 162120, (441686761835872089205 / 1188249132 : ℚ)⟩,
  ⟨681007, 162120, (480009802843279553653 / 1188249132 : ℚ)⟩,
  ⟨685537, 162120, (484200388108047840373 / 1188249132 : ℚ)⟩,
  ⟨719815, 162120, (515910075018804425845 / 1188249132 : ℚ)⟩,
  ⟨731513, 162120, (526731590786411361397 / 1188249132 : ℚ)⟩,
  ⟨747959, 162120, (541945357952940995701 / 1188249132 : ℚ)⟩,
  ⟨749273, 162120, (543160905201926763637 / 1188249132 : ℚ)⟩,
  ⟨(126906753 / 169 : ℚ), 162120, (92052858473472962847037 / 200814103308 : ℚ)⟩,
  ⟨785889, 162120, (577033415147788924021 / 1188249132 : ℚ)⟩
]
private theorem p_kH0_h4H_pointwise : p_kH0_h4H.Pointwise :=
  pointwise_of_checked p_kH0_h4H p_kH0_h4H_chTab p_kH0_h4H_chRun p_kH0_h4H_frame p_kH0_h4H_v0 p_kH0_h4H_rest 100287450831900098
    (by decide +kernel) (by decide +kernel) (by rw [p_kH0_h4H_seedLimit_eq]; decide +kernel)

private theorem p_kH0_h4H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_kH0_h4H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_kH0_h4H.movingShape j) (WideData.reserve j) true k) ≤
      p_kH0_h4H.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 63 (by decide)).trans (by decide +kernel))

private theorem p_kH0_h4H_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_kH0_h4H.degreeRate i.val) (p_kH0_h4H.heightRate i.val) ∧
    min p_kH0_h4H.seedLimit (P1_7_4.dotQ (p_kH0_h4H.cutWeight 0 i.val) (p_kH0_h4H.history i.val)) ≤ p_kH0_h4H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_kH0_h4H.degreeRate i.val : ℚ) ∧
      min p_kH0_h4H.seedLimit (P1_7_4.dotQ (p_kH0_h4H.cutWeight 0 i.val) (p_kH0_h4H.history i.val)) ≤ (p_kH0_h4H.degreeRate i.val : ℚ) := by
    rw [p_kH0_h4H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 0) (p_kH0_h4H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 1) (p_kH0_h4H.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 2) (p_kH0_h4H.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 3) (p_kH0_h4H.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 4) (p_kH0_h4H.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 5) (p_kH0_h4H.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 6) (p_kH0_h4H.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 7) (p_kH0_h4H.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 8) (p_kH0_h4H.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 9) (p_kH0_h4H.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 10) (p_kH0_h4H.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 11) (p_kH0_h4H.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 12) (p_kH0_h4H.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 13) (p_kH0_h4H.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 14) (p_kH0_h4H.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 15) (p_kH0_h4H.heightRate 15) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 16) (p_kH0_h4H.heightRate 16) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 17) (p_kH0_h4H.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 18) (p_kH0_h4H.heightRate 18) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 19) (p_kH0_h4H.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h4H.degreeRate 20) (p_kH0_h4H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_kH0_h4H_valid : p_kH0_h4H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_kH0_h4H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_kH0_h4H_seedLimit_eq]; decide +kernel
  rate_spec := p_kH0_h4H_rate_spec
  pointwise := p_kH0_h4H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_kH0_h4H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_kH0_h4H

section Prof_p_kH0_h14H
def p_kH0_h14H : Profile where
  helperShape := ![⟨365, 506, 113, 5316⟩, ⟨365, 506, 113, 4780⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 27660⟩]
  historyTable := [
    ![13870, 162076, 752919, 3913557],
    ![8382, 91336, 560448, 2782224],
    ![4007, 44284, 447228, 2192825],
    ![3277, 42780, 342128, 1933276],
    ![2261, 29286, 221880, 1165386],
    ![1307, 17081, 149881, 846667],
    ![1307, 17081, 149881, 846667],
    ![1240, 17081, 146309, 846667],
    ![728, 10503, 104882, 639041],
    ![435, 9701, 100352, 639041],
    ![435, 7067, 66074, 317774],
    ![435, 7067, 66074, 317774],
    ![435, 6236, 54376, 261829],
    ![351, 6236, 54376, 261829],
    ![260, 6236, 54376, 261829],
    ![260, 3786, 37930, 160178],
    ![260, 3786, 37930, 160178],
    ![260, 3786, 37930, 160178],
    ![260, 3704, 36616, 160178],
    ![260, 3704, 36616, 160178],
    ![260, (1183437284 / 329219 : ℚ), (5908488 / 169 : ℚ), (5325011 / 40 : ℚ)]
  ]
  degreeRates := [215074315, 139291632, 125908174, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 56500908, 74652640, 80599776, 80599776, 109294200, 117795456, 181283454]
  heightRates := [1735201, 2785232, 3098082, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 7146132, 5355870, 4945939, 4945939, 3602210, 3324846, 2096024]
  retainedCredit := ![96228883052280, 1707946322616, 227934207360, 6433577010]
  lossCap := 137647329018138620
  prefixCap := 139300940713099599
  degCap := 260
  widCap := 3594

private def p_kH0_h14H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![4780, 393, 113, 0],
  ![4780, 393, 113, 0],
  ![9034, 521, 149, 0],
  ![9034, 521, 149, 0],
  ![9034, 521, 149, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![33618, 1940, 560, 0],
  ![33618, 1940, 560, 0],
  ![37176, 1940, 560, 0],
  ![65287, 2283, 645, 0],
  ![65287, 2283, 645, 0],
  ![67236, 3880, 1120, 0],
  ![67236, 4566, 1290, 0],
  ![67236, 4566, 1290, 0],
  ![100854, 5820, 1680, 0],
  ![100854, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_kH0_h14H_seedTab (i : ℕ) : Mass := p_kH0_h14H_seedTabList.getD i (fun _ => 0)
private theorem p_kH0_h14H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_kH0_h14H.cutWeight 0) i k = p_kH0_h14H_seedTab i k :=
  running_eq_table 21 (p_kH0_h14H.cutWeight 0) p_kH0_h14H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_kH0_h14H_seedLimit_eq : p_kH0_h14H.seedLimit = 531745384 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_kH0_h14H.cutWeight 0) p_kH0_h14H.history p_kH0_h14H_seedTab p_kH0_h14H_seedRun]
  decide +kernel

private def p_kH0_h14H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 4780, 506],
  ![0, 0, 4780, 506],
  ![0, 0, 9034, 670],
  ![0, 0, 9034, 670],
  ![0, 0, 9034, 670],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 33618, 2500],
  ![0, 0, 33618, 2500],
  ![0, 0, 37176, 2500],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 2928],
  ![0, 0, 67236, 5000],
  ![0, 0, 67236, 5856],
  ![0, 0, 67236, 5856],
  ![0, 0, 100854, 7500],
  ![0, 0, 100854, 8784],
  ![0, 0, 530820, 8784]
]
private def p_kH0_h14H_pointTab (i : ℕ) : Mass := p_kH0_h14H_pointTabList.getD i (fun _ => 0)
private theorem p_kH0_h14H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_kH0_h14H.cutWeight 2) i k = p_kH0_h14H_pointTab i k :=
  running_eq_table 21 (p_kH0_h14H.cutWeight 2) p_kH0_h14H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_kH0_h14H_pointLimit_eq : p_kH0_h14H.pointLimit = 434041148268 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_kH0_h14H.cutWeight 2) (fun _ => p_kH0_h14H.initialMass) p_kH0_h14H_pointTab p_kH0_h14H_pointRun]
  decide +kernel

private def p_kH0_h14H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1028055225700, 92818466575, 24303397595, 196077713],
  ![1028055225700, 92818466575, 24303397595, 314731216],
  ![1137454443916, 93586231442, 24303397595, 461614218],
  ![1137454443916, 93586231442, 24303397595, 571146651],
  ![1137454443916, 93586231442, 24303397595, 869841289],
  ![1555253979488, 173179584716, 25651189168, 1376963534],
  ![1555253979488, 173179584716, 25651189168, 1376963534],
  ![1555253979488, 173179584716, 25651189168, 1427287680],
  ![1555253979488, 181566616250, 25651189168, 2187637200],
  ![1555253979488, 195746142154, 25651189168, 2536479680],
  ![2196440434500, 333481418470, 36587740000, 3443672400],
  ![2196440434500, 333481418470, 36587740000, 3443672400],
  ![2196440434500, 369157063704, 36587740000, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 4609255140],
  ![5019344903040, 649759518520, 83610956800, 5998574400],
  ![5019344903040, 649759518520, 103973711040, 6380261310],
  ![5019344903040, 649759518520, 103973711040, 6380261310],
  ![11022757246800, 999389531340, 183614256000, 6380261310],
  ![11022757246800, 1082676799224, 227934207360, 6433577010],
  ![96228883052280, 1707946322616, 227934207360, 6433577010]
]
private def p_kH0_h14H_chTab (i : ℕ) : Mass := p_kH0_h14H_chTabList.getD i (fun _ => 0)
private theorem p_kH0_h14H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_kH0_h14H.chargedWeight i k = p_kH0_h14H_chTab i k :=
  running_eq_table 21 p_kH0_h14H.chargedWeight p_kH0_h14H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_kH0_h14H_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 162076, 752919, [(162076, 92818466575), (91336, 0), (44284, 767764867), (42780, 0), (29286, 0), (17081, 79593353274), (17081, 0), (17081, 0), (10503, 8387031534), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (3786, 122605757481), (3786, 0), (3786, 0), (3704, 349630012820), (3704, 83287267884), ((1183437284 / 329219 : ℚ), 625269523392)], [(752919, 24303397595), (560448, 0), (447228, 0), (342128, 0), (221880, 0), (149881, 1347791573), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 10936550832), (66074, 0), (54376, 0), (54376, 9997414025), (54376, 0), (37930, 37025802775), (37930, 20362754240), (37930, 0), (36616, 79640544960), (36616, 44319951360), ((5908488 / 169 : ℚ), 0)]⟩
private def p_kH0_h14H_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_kH0_h14H_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨192471, (67759382492118195169 / 925074009882624 : ℚ), 92818466575⟩,
  ⟨305691, 144995, (148656618169412580469 / 1188249132 : ℚ)⟩,
  ⟨410791, 155009, (236618205473111766133 / 1188249132 : ℚ)⟩,
  ⟨531039, 155009, (347856505013477536885 / 1188249132 : ℚ)⟩,
  ⟨603038, 155840, (413692172148804121717 / 1188249132 : ℚ)⟩,
  ⟨606610, 155840, (416996536512104854645 / 1188249132 : ℚ)⟩,
  ⟨648037, 155840, (455319577519512319093 / 1188249132 : ℚ)⟩,
  ⟨652567, 155840, (459510162784280605813 / 1188249132 : ℚ)⟩,
  ⟨686845, 155840, (491219849695037191285 / 1188249132 : ℚ)⟩,
  ⟨698543, 155840, (502041365462644126837 / 1188249132 : ℚ)⟩,
  ⟨714989, 155840, (517255132629173761141 / 1188249132 : ℚ)⟩,
  ⟨716303, 155840, (518470679878159529077 / 1188249132 : ℚ)⟩,
  ⟨(121334823 / 169 : ℚ), 155840, (87880210393756300206397 / 200814103308 : ℚ)⟩,
  ⟨752919, 155840, (552343189824021689461 / 1188249132 : ℚ)⟩
]
private theorem p_kH0_h14H_pointwise : p_kH0_h14H.Pointwise :=
  pointwise_of_checked p_kH0_h14H p_kH0_h14H_chTab p_kH0_h14H_chRun p_kH0_h14H_frame p_kH0_h14H_v0 p_kH0_h14H_rest 93401309192143699
    (by decide +kernel) (by decide +kernel) (by rw [p_kH0_h14H_seedLimit_eq]; decide +kernel)

private theorem p_kH0_h14H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_kH0_h14H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_kH0_h14H.movingShape j) (WideData.reserve j) true k) ≤
      p_kH0_h14H.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 63 (by decide)).trans (by decide +kernel))

private theorem p_kH0_h14H_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_kH0_h14H.degreeRate i.val) (p_kH0_h14H.heightRate i.val) ∧
    min p_kH0_h14H.seedLimit (P1_7_4.dotQ (p_kH0_h14H.cutWeight 0 i.val) (p_kH0_h14H.history i.val)) ≤ p_kH0_h14H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_kH0_h14H.degreeRate i.val : ℚ) ∧
      min p_kH0_h14H.seedLimit (P1_7_4.dotQ (p_kH0_h14H.cutWeight 0 i.val) (p_kH0_h14H.history i.val)) ≤ (p_kH0_h14H.degreeRate i.val : ℚ) := by
    rw [p_kH0_h14H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 0) (p_kH0_h14H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 1) (p_kH0_h14H.heightRate 1) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 2) (p_kH0_h14H.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 3) (p_kH0_h14H.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 4) (p_kH0_h14H.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 5) (p_kH0_h14H.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 6) (p_kH0_h14H.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 7) (p_kH0_h14H.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 8) (p_kH0_h14H.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 9) (p_kH0_h14H.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 10) (p_kH0_h14H.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 11) (p_kH0_h14H.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 12) (p_kH0_h14H.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 13) (p_kH0_h14H.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 14) (p_kH0_h14H.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 15) (p_kH0_h14H.heightRate 15) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 16) (p_kH0_h14H.heightRate 16) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 17) (p_kH0_h14H.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 18) (p_kH0_h14H.heightRate 18) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 19) (p_kH0_h14H.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_h14H.degreeRate 20) (p_kH0_h14H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_kH0_h14H_valid : p_kH0_h14H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_kH0_h14H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_kH0_h14H_seedLimit_eq]; decide +kernel
  rate_spec := p_kH0_h14H_rate_spec
  pointwise := p_kH0_h14H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_kH0_h14H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_kH0_h14H

section Prof_p_kH1_h4H
def p_kH1_h4H : Profile where
  helperShape := ![⟨310, 430, 95, 5701⟩, ⟨483, 670, 149, 9034⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 27660⟩]
  historyTable := [
    ![13260, 158828, 740788, 4015967],
    ![11078, 145698, 658818, 3767178],
    ![5296, 70531, 658818, 3367225],
    ![3277, 42780, 342128, 1933276],
    ![2261, 29286, 221880, 1165386],
    ![1307, 17081, 149881, 846667],
    ![1307, 17081, 149881, 846667],
    ![1240, 17081, 146309, 846667],
    ![728, 10503, 104882, 639041],
    ![435, 9701, 100352, 639041],
    ![435, 7067, 66074, 317774],
    ![435, 7067, 66074, 317774],
    ![435, 6236, 54376, 261829],
    ![351, 6236, 54376, 261829],
    ![260, 6236, 54376, 261829],
    ![260, 3786, 37930, 160178],
    ![260, 3786, 37930, 160178],
    ![260, 3786, 37930, 160178],
    ![260, 3704, 36616, 160178],
    ![260, 3704, 36616, 160178],
    ![260, (1183437284 / 329219 : ℚ), (5908488 / 169 : ℚ), (5325011 / 40 : ℚ)]
  ]
  degreeRates := [312917640, 274151192, 182754597, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 56500908, 74652640, 80599776, 80599776, 109294200, 117795456, 181283454]
  heightRates := [1124143, 1322447, 2078285, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 7146132, 5355870, 4945939, 4945939, 3602210, 3324846, 2096024]
  retainedCredit := ![96228883052280, 1707946322616, 227934207360, 6433577010]
  lossCap := 156563167843426861
  prefixCap := 158190974153185107
  degCap := 260
  widCap := 3594

private def p_kH1_h4H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9034, 521, 149, 0],
  ![9034, 521, 149, 0],
  ![9034, 521, 149, 0],
  ![9034, 521, 149, 0],
  ![9034, 521, 149, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![18068, 1042, 298, 0],
  ![33618, 1940, 560, 0],
  ![33618, 1940, 560, 0],
  ![37176, 1940, 560, 0],
  ![65287, 2283, 645, 0],
  ![65287, 2283, 645, 0],
  ![67236, 3880, 1120, 0],
  ![67236, 4566, 1290, 0],
  ![67236, 4566, 1290, 0],
  ![100854, 5820, 1680, 0],
  ![100854, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_kH1_h4H_seedTab (i : ℕ) : Mass := p_kH1_h4H_seedTabList.getD i (fun _ => 0)
private theorem p_kH1_h4H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_kH1_h4H.cutWeight 0) i k = p_kH1_h4H_seedTab i k :=
  running_eq_table 21 (p_kH1_h4H.cutWeight 0) p_kH1_h4H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_kH1_h4H_seedLimit_eq : p_kH1_h4H.seedLimit = 590774371 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_kH1_h4H.cutWeight 0) p_kH1_h4H.history p_kH1_h4H_seedTab p_kH1_h4H_seedRun]
  decide +kernel

private def p_kH1_h4H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9034, 670],
  ![0, 0, 9034, 670],
  ![0, 0, 9034, 670],
  ![0, 0, 9034, 670],
  ![0, 0, 9034, 670],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 18068, 1340],
  ![0, 0, 33618, 2500],
  ![0, 0, 33618, 2500],
  ![0, 0, 37176, 2500],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 2928],
  ![0, 0, 67236, 5000],
  ![0, 0, 67236, 5856],
  ![0, 0, 67236, 5856],
  ![0, 0, 100854, 7500],
  ![0, 0, 100854, 8784],
  ![0, 0, 530820, 8784]
]
private def p_kH1_h4H_pointTab (i : ℕ) : Mass := p_kH1_h4H_pointTabList.getD i (fun _ => 0)
private theorem p_kH1_h4H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_kH1_h4H.cutWeight 2) i k = p_kH1_h4H_pointTab i k :=
  running_eq_table 21 (p_kH1_h4H.cutWeight 2) p_kH1_h4H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_kH1_h4H_pointLimit_eq : p_kH1_h4H.pointLimit = 428501340288 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_kH1_h4H.cutWeight 2) (fun _ => p_kH1_h4H.initialMass) p_kH1_h4H_pointTab p_kH1_h4H_pointRun]
  decide +kernel

private def p_kH1_h4H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2826897959760, 173185598302, 46624728360, 167497307],
  ![2826897959760, 173185598302, 46624728360, 197044603],
  ![2826897959760, 173185598302, 46624728360, 309664465],
  ![2826897959760, 173185598302, 46624728360, 571146651],
  ![2826897959760, 173185598302, 46624728360, 869841289],
  ![2826897959760, 173185598302, 46624728360, 1376963534],
  ![2826897959760, 173185598302, 46624728360, 1376963534],
  ![2826897959760, 173185598302, 46624728360, 1427287680],
  ![2826897959760, 181566616250, 46624728360, 2187637200],
  ![2826897959760, 195746142154, 46624728360, 2536479680],
  ![2826897959760, 333481418470, 46624728360, 3443672400],
  ![2826897959760, 333481418470, 46624728360, 3443672400],
  ![2826897959760, 369157063704, 46624728360, 3844808240],
  ![4715356512915, 527153761039, 46624728360, 3844808240],
  ![4715356512915, 527153761039, 46624728360, 4609255140],
  ![5019344903040, 649759518520, 83610956800, 5998574400],
  ![5019344903040, 649759518520, 103973711040, 6380261310],
  ![5019344903040, 649759518520, 103973711040, 6380261310],
  ![11022757246800, 999389531340, 183614256000, 6380261310],
  ![11022757246800, 1082676799224, 227934207360, 6433577010],
  ![96228883052280, 1707946322616, 227934207360, 6433577010]
]
private def p_kH1_h4H_chTab (i : ℕ) : Mass := p_kH1_h4H_chTabList.getD i (fun _ => 0)
private theorem p_kH1_h4H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_kH1_h4H.chargedWeight i k = p_kH1_h4H_chTab i k :=
  running_eq_table 21 p_kH1_h4H.chargedWeight p_kH1_h4H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_kH1_h4H_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 158828, 740788, [(158828, 173185598302), (145698, 0), (70531, 0), (42780, 0), (29286, 0), (17081, 0), (17081, 0), (17081, 0), (10503, 8381017948), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (3786, 122605757481), (3786, 0), (3786, 0), (3704, 349630012820), (3704, 83287267884), ((1183437284 / 329219 : ℚ), 625269523392)], [(740788, 46624728360), (658818, 0), (658818, 0), (342128, 0), (221880, 0), (149881, 0), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 0), (66074, 0), (54376, 0), (54376, 0), (54376, 0), (37930, 36986228440), (37930, 20362754240), (37930, 0), (36616, 79640544960), (36616, 44319951360), ((5908488 / 169 : ℚ), 0)]⟩
private def p_kH1_h4H_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_kH1_h4H_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨81970, 0, (75829241667393123445 / 1188249132 : ℚ)⟩,
  ⟨398660, 149127, (230837417985355248757 / 1188249132 : ℚ)⟩,
  ⟨518908, 151761, (339639072583690187893 / 1188249132 : ℚ)⟩,
  ⟨590907, 152592, (405474739719016772725 / 1188249132 : ℚ)⟩,
  ⟨594479, 152592, (408779104082317505653 / 1188249132 : ℚ)⟩,
  ⟨635906, 152592, (447102145089724970101 / 1188249132 : ℚ)⟩,
  ⟨640436, 152592, (451292730354493256821 / 1188249132 : ℚ)⟩,
  ⟨674714, 152592, (483002417265249842293 / 1188249132 : ℚ)⟩,
  ⟨686412, 152592, (493823933032856777845 / 1188249132 : ℚ)⟩,
  ⟨702858, 152592, (509037700199386412149 / 1188249132 : ℚ)⟩,
  ⟨704172, 152592, (510253247448372180085 / 1188249132 : ℚ)⟩,
  ⟨(119284684 / 169 : ℚ), 152592, (86491464313122238226749 / 200814103308 : ℚ)⟩,
  ⟨740788, 152592, (544125757394234340469 / 1188249132 : ℚ)⟩
]
private theorem p_kH1_h4H_pointwise : p_kH1_h4H.Pointwise :=
  pointwise_of_checked p_kH1_h4H p_kH1_h4H_chTab p_kH1_h4H_chRun p_kH1_h4H_frame p_kH1_h4H_v0 p_kH1_h4H_rest 90538860194516077
    (by decide +kernel) (by decide +kernel) (by rw [p_kH1_h4H_seedLimit_eq]; decide +kernel)

private theorem p_kH1_h4H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_kH1_h4H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_kH1_h4H.movingShape j) (WideData.reserve j) true k) ≤
      p_kH1_h4H.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 63 (by decide)).trans (by decide +kernel))

private theorem p_kH1_h4H_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_kH1_h4H.degreeRate i.val) (p_kH1_h4H.heightRate i.val) ∧
    min p_kH1_h4H.seedLimit (P1_7_4.dotQ (p_kH1_h4H.cutWeight 0 i.val) (p_kH1_h4H.history i.val)) ≤ p_kH1_h4H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_kH1_h4H.degreeRate i.val : ℚ) ∧
      min p_kH1_h4H.seedLimit (P1_7_4.dotQ (p_kH1_h4H.cutWeight 0 i.val) (p_kH1_h4H.history i.val)) ≤ (p_kH1_h4H.degreeRate i.val : ℚ) := by
    rw [p_kH1_h4H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 0) (p_kH1_h4H.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 1) (p_kH1_h4H.heightRate 1) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 2) (p_kH1_h4H.heightRate 2) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 3) (p_kH1_h4H.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 4) (p_kH1_h4H.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 5) (p_kH1_h4H.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 6) (p_kH1_h4H.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 7) (p_kH1_h4H.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 8) (p_kH1_h4H.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 9) (p_kH1_h4H.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 10) (p_kH1_h4H.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 11) (p_kH1_h4H.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 12) (p_kH1_h4H.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 13) (p_kH1_h4H.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 14) (p_kH1_h4H.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 15) (p_kH1_h4H.heightRate 15) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 16) (p_kH1_h4H.heightRate 16) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 17) (p_kH1_h4H.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 18) (p_kH1_h4H.heightRate 18) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 19) (p_kH1_h4H.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h4H.degreeRate 20) (p_kH1_h4H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_kH1_h4H_valid : p_kH1_h4H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_kH1_h4H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_kH1_h4H_seedLimit_eq]; decide +kernel
  rate_spec := p_kH1_h4H_rate_spec
  pointwise := p_kH1_h4H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_kH1_h4H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_kH1_h4H

section Prof_p_kH1_h24H
def p_kH1_h24H : Profile where
  helperShape := ![⟨310, 430, 95, 5701⟩, ⟨483, 670, 149, 6412⟩, ⟨483, 670, 149, 6328⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 27660⟩]
  historyTable := [
    ![13260, 158828, 740788, 4015967],
    ![11078, 121444, 560448, 2782224],
    ![5296, 58878, 560448, 2782224],
    ![3277, 35338, 282596, 1354192],
    ![2261, 24199, 221880, 1065024],
    ![1307, 14099, 125481, 609961],
    ![1307, 14099, 125481, 609961],
    ![1240, 14099, 122377, 609961],
    ![728, 10503, 104882, 609961],
    ![435, 9701, 100352, 609961],
    ![435, 7067, 66074, 317774],
    ![435, 7067, 66074, 317774],
    ![435, 6236, 54376, 261829],
    ![351, 6236, 54376, 261829],
    ![260, 6236, 54376, 261829],
    ![260, 3786, 37930, 160178],
    ![260, 3786, 37930, 160178],
    ![260, 3786, 37930, 160178],
    ![260, 3704, 36616, 160178],
    ![260, 3704, 36616, 160178],
    ![260, (1183437284 / 329219 : ℚ), (5908488 / 169 : ℚ), (5325011 / 40 : ℚ)]
  ]
  degreeRates := [278149920, 217811212, 147695278, 81254758, 59975407, 68625888, 68625888, 68784750, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 56500908, 74652640, 80599776, 80599776, 109294200, 117795456, 181283454]
  heightRates := [1301992, 1712701, 2604973, 4907050, 6721233, 5848564, 5848564, 5834168, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 7146132, 5355870, 4945939, 4945939, 3602210, 3324846, 2096024]
  retainedCredit := ![96228883052280, 1707946322616, 227934207360, 6433577010]
  lossCap := 142938931355994885
  prefixCap := 144566737665753131
  degCap := 260
  widCap := 3594

private def p_kH1_h24H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6412, 521, 149, 0],
  ![6412, 521, 149, 0],
  ![6412, 521, 149, 0],
  ![6412, 521, 149, 0],
  ![6412, 521, 149, 0],
  ![12656, 1042, 298, 0],
  ![12656, 1042, 298, 0],
  ![16809, 1042, 298, 0],
  ![16809, 1042, 298, 0],
  ![16809, 1042, 298, 0],
  ![33618, 1940, 560, 0],
  ![33618, 1940, 560, 0],
  ![37176, 1940, 560, 0],
  ![65287, 2283, 645, 0],
  ![65287, 2283, 645, 0],
  ![67236, 3880, 1120, 0],
  ![67236, 4566, 1290, 0],
  ![67236, 4566, 1290, 0],
  ![100854, 5820, 1680, 0],
  ![100854, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_kH1_h24H_seedTab (i : ℕ) : Mass := p_kH1_h24H_seedTabList.getD i (fun _ => 0)
private theorem p_kH1_h24H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_kH1_h24H.cutWeight 0) i k = p_kH1_h24H_seedTab i k :=
  running_eq_table 21 (p_kH1_h24H.cutWeight 0) p_kH1_h24H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_kH1_h24H_seedLimit_eq : p_kH1_h24H.seedLimit = 552868284 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_kH1_h24H.cutWeight 0) p_kH1_h24H.history p_kH1_h24H_seedTab p_kH1_h24H_seedRun]
  decide +kernel

private def p_kH1_h24H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6412, 670],
  ![0, 0, 6412, 670],
  ![0, 0, 6412, 670],
  ![0, 0, 6412, 670],
  ![0, 0, 6412, 670],
  ![0, 0, 12656, 1340],
  ![0, 0, 12656, 1340],
  ![0, 0, 16809, 1340],
  ![0, 0, 16809, 1340],
  ![0, 0, 16809, 1340],
  ![0, 0, 33618, 2500],
  ![0, 0, 33618, 2500],
  ![0, 0, 37176, 2500],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 2928],
  ![0, 0, 67236, 5000],
  ![0, 0, 67236, 5856],
  ![0, 0, 67236, 5856],
  ![0, 0, 100854, 7500],
  ![0, 0, 100854, 8784],
  ![0, 0, 530820, 8784]
]
private def p_kH1_h24H_pointTab (i : ℕ) : Mass := p_kH1_h24H_pointTabList.getD i (fun _ => 0)
private theorem p_kH1_h24H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_kH1_h24H.cutWeight 2) i k = p_kH1_h24H_pointTab i k :=
  running_eq_table 21 (p_kH1_h24H.cutWeight 2) p_kH1_h24H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_kH1_h24H_pointLimit_eq : p_kH1_h24H.pointLimit = 428501340288 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_kH1_h24H.cutWeight 2) (fun _ => p_kH1_h24H.initialMass) p_kH1_h24H_pointTab p_kH1_h24H_pointRun]
  decide +kernel

private def p_kH1_h24H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1783497287040, 153264481024, 41444338080, 193996808],
  ![1783497287040, 153264481024, 41444338080, 255192449],
  ![1783497287040, 153264481024, 41444338080, 388140977],
  ![1783497287040, 153264481024, 41444338080, 731150450],
  ![1783497287040, 153264481024, 41444338080, 1001463717],
  ![1783497287040, 153264481024, 41444338080, 1742872072],
  ![1783497287040, 153264481024, 41444338080, 1742872072],
  ![1783497287040, 164787737412, 41444338080, 1742872072],
  ![1783497287040, 181566616250, 41444338080, 2187637200],
  ![1783497287040, 195746142154, 41444338080, 2536479680],
  ![2196440434500, 333481418470, 41444338080, 3443672400],
  ![2196440434500, 333481418470, 41444338080, 3443672400],
  ![2196440434500, 369157063704, 41444338080, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 4609255140],
  ![5019344903040, 649759518520, 83610956800, 5998574400],
  ![5019344903040, 649759518520, 103973711040, 6380261310],
  ![5019344903040, 649759518520, 103973711040, 6380261310],
  ![11022757246800, 999389531340, 183614256000, 6380261310],
  ![11022757246800, 1082676799224, 227934207360, 6433577010],
  ![96228883052280, 1707946322616, 227934207360, 6433577010]
]
private def p_kH1_h24H_chTab (i : ℕ) : Mass := p_kH1_h24H_chTabList.getD i (fun _ => 0)
private theorem p_kH1_h24H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_kH1_h24H.chargedWeight i k = p_kH1_h24H_chTab i k :=
  running_eq_table 21 p_kH1_h24H.chargedWeight p_kH1_h24H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_kH1_h24H_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 158828, 740788, [(158828, 153264481024), (121444, 0), (58878, 0), (35338, 0), (24199, 0), (14099, 0), (14099, 0), (14099, 11523256388), (10503, 16778878838), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (3786, 122605757481), (3786, 0), (3786, 0), (3704, 349630012820), (3704, 83287267884), ((1183437284 / 329219 : ℚ), 625269523392)], [(740788, 41444338080), (560448, 0), (560448, 0), (282596, 0), (221880, 0), (125481, 0), (125481, 0), (122377, 0), (104882, 0), (100352, 0), (66074, 0), (66074, 0), (54376, 0), (54376, 5140815945), (54376, 0), (37930, 37025802775), (37930, 20362754240), (37930, 0), (36616, 79640544960), (36616, 44319951360), ((5908488 / 169 : ℚ), 0)]⟩
private def p_kH1_h24H_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_kH1_h24H_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨180340, 0, (166828772019546846325 / 1188249132 : ℚ)⟩,
  ⟨458192, 151761, (283472278999656789109 / 1188249132 : ℚ)⟩,
  ⟨518908, 151761, (339639072583690187893 / 1188249132 : ℚ)⟩,
  ⟨615307, 152592, (428046545560152798325 / 1188249132 : ℚ)⟩,
  ⟨618411, 152592, (430917975286828463221 / 1188249132 : ℚ)⟩,
  ⟨635906, 152592, (447102145089724970101 / 1188249132 : ℚ)⟩,
  ⟨640436, 152592, (451292730354493256821 / 1188249132 : ℚ)⟩,
  ⟨674714, 152592, (483002417265249842293 / 1188249132 : ℚ)⟩,
  ⟨686412, 152592, (493823933032856777845 / 1188249132 : ℚ)⟩,
  ⟨702858, 152592, (509037700199386412149 / 1188249132 : ℚ)⟩,
  ⟨704172, 152592, (510253247448372180085 / 1188249132 : ℚ)⟩,
  ⟨(119284684 / 169 : ℚ), 152592, (86491464313122238226749 / 200814103308 : ℚ)⟩,
  ⟨740788, 152592, (544125757394234340469 / 1188249132 : ℚ)⟩
]
private theorem p_kH1_h24H_pointwise : p_kH1_h24H.Pointwise :=
  pointwise_of_checked p_kH1_h24H p_kH1_h24H_chTab p_kH1_h24H_chRun p_kH1_h24H_frame p_kH1_h24H_v0 p_kH1_h24H_rest 90538860194516077
    (by decide +kernel) (by decide +kernel) (by rw [p_kH1_h24H_seedLimit_eq]; decide +kernel)

private theorem p_kH1_h24H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_kH1_h24H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_kH1_h24H.movingShape j) (WideData.reserve j) true k) ≤
      p_kH1_h24H.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 63 (by decide)).trans (by decide +kernel))

private theorem p_kH1_h24H_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_kH1_h24H.degreeRate i.val) (p_kH1_h24H.heightRate i.val) ∧
    min p_kH1_h24H.seedLimit (P1_7_4.dotQ (p_kH1_h24H.cutWeight 0 i.val) (p_kH1_h24H.history i.val)) ≤ p_kH1_h24H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_kH1_h24H.degreeRate i.val : ℚ) ∧
      min p_kH1_h24H.seedLimit (P1_7_4.dotQ (p_kH1_h24H.cutWeight 0 i.val) (p_kH1_h24H.history i.val)) ≤ (p_kH1_h24H.degreeRate i.val : ℚ) := by
    rw [p_kH1_h24H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 0) (p_kH1_h24H.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 1) (p_kH1_h24H.heightRate 1) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 2) (p_kH1_h24H.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 3) (p_kH1_h24H.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 4) (p_kH1_h24H.heightRate 4) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 5) (p_kH1_h24H.heightRate 5) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 6) (p_kH1_h24H.heightRate 6) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 7) (p_kH1_h24H.heightRate 7) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 8) (p_kH1_h24H.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 9) (p_kH1_h24H.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 10) (p_kH1_h24H.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 11) (p_kH1_h24H.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 12) (p_kH1_h24H.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 13) (p_kH1_h24H.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 14) (p_kH1_h24H.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 15) (p_kH1_h24H.heightRate 15) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 16) (p_kH1_h24H.heightRate 16) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 17) (p_kH1_h24H.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 18) (p_kH1_h24H.heightRate 18) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 19) (p_kH1_h24H.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH1_h24H.degreeRate 20) (p_kH1_h24H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_kH1_h24H_valid : p_kH1_h24H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_kH1_h24H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_kH1_h24H_seedLimit_eq]; decide +kernel
  rate_spec := p_kH1_h24H_rate_spec
  pointwise := p_kH1_h24H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_kH1_h24H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_kH1_h24H

section Prof_p_all5_a2s1
def p_all5_a2s1 : Profile where
  helperShape := ![⟨310, 430, 95, 5316⟩, ⟨365, 506, 113, 6412⟩, ⟨483, 670, 149, 8457⟩, ⟨901, 1250, 280, 15797⟩, ⟨2100, 2928, 645, 36650⟩]
  historyTable := [
    ![13260, 157288, 732703, 3913557],
    ![8382, 106432, 560448, 2782224],
    ![4007, 51538, 520668, 2782224],
    ![3277, 41193, 329434, 1809798],
    ![2261, 28201, 221880, 1090953],
    ![1307, 16445, 144318, 792591],
    ![1307, 16445, 144318, 792591],
    ![1240, 16445, 141206, 792591],
    ![728, 10170, 101777, 631407],
    ![435, 9503, 100352, 631407],
    ![435, 6822, 63611, 317774],
    ![435, 6822, 63611, 317774],
    ![435, 6015, 52360, 253861],
    ![351, 6015, 52360, 253861],
    ![260, 6015, 52360, 253861],
    ![260, 4467, 42209, 192037],
    ![260, 4467, 42209, 192037],
    ![260, 4467, 42209, 192037],
    ![260, 4235, 40102, 192037],
    ![260, 4235, 40102, 192037],
    ![260, 4235, (568181868 / 14641 : ℚ), (211672075 / 1323 : ℚ)]
  ]
  degreeRates := [229632743, 158903784, 138318029, 98260808, 66874118, 82249052, 82249052, 75077610, 49862676, 44188165, 62600230, 62600230, 57162260, 70420182, 57033445, 81034920, 93903932, 93903932, 116662380, 135189885, 186847768]
  heightRates := [1615515, 2418633, 2806576, 4027709, 6007300, 4848014, 4848014, 5325388, 8120656, 9189153, 6429725, 6429725, 7061193, 5692226, 7077737, 4920103, 4218104, 4218104, 3356517, 2875154, 2028932]
  retainedCredit := ![99182532209760, 1690605754352, 261592427475, 5638948560]
  lossCap := 140535002014987484
  prefixCap := 142145517381580604
  degCap := 260
  widCap := 4235

private def p_all5_a2s1_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6412, 393, 113, 0],
  ![6412, 393, 113, 0],
  ![8457, 521, 149, 0],
  ![8457, 521, 149, 0],
  ![8457, 521, 149, 0],
  ![16914, 1042, 298, 0],
  ![16914, 1042, 298, 0],
  ![16914, 1042, 298, 0],
  ![16914, 1042, 298, 0],
  ![16914, 1042, 298, 0],
  ![31594, 1940, 560, 0],
  ![31594, 1940, 560, 0],
  ![37176, 1940, 560, 0],
  ![65287, 2283, 645, 0],
  ![65287, 2283, 645, 0],
  ![65287, 3880, 1120, 0],
  ![73300, 4566, 1290, 0],
  ![73300, 4566, 1290, 0],
  ![94782, 5820, 1680, 0],
  ![109950, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_all5_a2s1_seedTab (i : ℕ) : Mass := p_all5_a2s1_seedTabList.getD i (fun _ => 0)
private theorem p_all5_a2s1_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_all5_a2s1.cutWeight 0) i k = p_all5_a2s1_seedTab i k :=
  running_eq_table 21 (p_all5_a2s1.cutWeight 0) p_all5_a2s1_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_all5_a2s1_seedLimit_eq : p_all5_a2s1.seedLimit = 546275251 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_all5_a2s1.cutWeight 0) p_all5_a2s1.history p_all5_a2s1_seedTab p_all5_a2s1_seedRun]
  decide +kernel

private def p_all5_a2s1_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6412, 506],
  ![0, 0, 6412, 506],
  ![0, 0, 8457, 670],
  ![0, 0, 8457, 670],
  ![0, 0, 8457, 670],
  ![0, 0, 16914, 1340],
  ![0, 0, 16914, 1340],
  ![0, 0, 16914, 1340],
  ![0, 0, 16914, 1340],
  ![0, 0, 16914, 1340],
  ![0, 0, 31594, 2500],
  ![0, 0, 31594, 2500],
  ![0, 0, 37176, 2500],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 5000],
  ![0, 0, 73300, 5856],
  ![0, 0, 73300, 5856],
  ![0, 0, 94782, 7500],
  ![0, 0, 109950, 8784],
  ![0, 0, 530820, 8784]
]
private def p_all5_a2s1_pointTab (i : ℕ) : Mass := p_all5_a2s1_pointTabList.getD i (fun _ => 0)
private theorem p_all5_a2s1_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_all5_a2s1.cutWeight 2) i k = p_all5_a2s1_pointTab i k :=
  running_eq_table 21 (p_all5_a2s1.cutWeight 2) p_all5_a2s1_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_all5_a2s1_pointLimit_eq : p_all5_a2s1.pointLimit = 423310091148 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_all5_a2s1.cutWeight 2) (fun _ => p_all5_a2s1.initialMass) p_all5_a2s1_pointTab p_all5_a2s1_pointRun]
  decide +kernel

private def p_all5_a2s1_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1472405148116, 100604350179, 25948499959, 182553195],
  ![1472405148116, 100604350179, 25948499959, 273305529],
  ![1472405148116, 100604350179, 25948499959, 418179824],
  ![1472405148116, 100604350179, 25948499959, 600128641],
  ![1472405148116, 100604350179, 25948499959, 895087700],
  ![1472405148116, 167702820980, 25948499959, 1444708172],
  ![1472405148116, 167702820980, 25948499959, 1444708172],
  ![1472405148116, 167702820980, 25948499959, 1491108640],
  ![1472405148116, 176648798552, 25948499959, 2273783680],
  ![1472405148116, 188023569991, 25948499959, 2572962840],
  ![1977791666620, 324585177850, 35056128800, 3600646000],
  ![1977791666620, 324585177850, 35056128800, 3600646000],
  ![2125064177760, 373401695368, 35056128800, 3954268080],
  ![4597522422234, 532397634368, 45421017390, 3954268080],
  ![4597522422234, 532397634368, 45421017390, 4565140365],
  ![5120434524960, 625306957964, 90759110400, 5510515360],
  ![6883158215600, 737952376712, 121136072280, 5510515360],
  ![6883158215600, 737952376712, 121136072280, 5510515360],
  ![11057493701160, 997112445894, 195992798400, 5638948560],
  ![14864127855750, 1242038704665, 261592427475, 5638948560],
  ![99182532209760, 1690605754352, 261592427475, 5638948560]
]
private def p_all5_a2s1_chTab (i : ℕ) : Mass := p_all5_a2s1_chTabList.getD i (fun _ => 0)
private theorem p_all5_a2s1_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_all5_a2s1.chargedWeight i k = p_all5_a2s1_chTab i k :=
  running_eq_table 21 p_all5_a2s1.chargedWeight p_all5_a2s1_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_all5_a2s1_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157288, 732703, [(157288, 100604350179), (106432, 0), (51538, 0), (41193, 0), (28201, 0), (16445, 67098470801), (16445, 0), (16445, 0), (10170, 8945977572), (9503, 11374771439), (6822, 136561607859), (6822, 0), (6015, 48816517518), (6015, 158995939000), (6015, 0), (4467, 92909323596), (4467, 112645418748), (4467, 0), (4235, 259160069182), (4235, 244926258771), (4235, 448567049687)], [(732703, 25948499959), (560448, 0), (520668, 0), (329434, 0), (221880, 0), (144318, 0), (144318, 0), (141206, 0), (101777, 0), (100352, 0), (63611, 9107628841), (63611, 0), (52360, 0), (52360, 10364888590), (52360, 0), (42209, 45338093010), (42209, 30376961880), (42209, 0), (40102, 74856726120), (40102, 65599629075), ((568181868 / 14641 : ℚ), 0)]⟩
private def p_all5_a2s1_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_all5_a2s1_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨172255, (39806516874025036657 / 925074009882624 : ℚ), 100604350179⟩,
  ⟨212035, (76605960987155819377 / 925074009882624 : ℚ), 100604350179⟩,
  ⟨403269, 150466, (233862409997671429237 / 1188249132 : ℚ)⟩,
  ⟨510823, 150466, (333357820056587170933 / 1188249132 : ℚ)⟩,
  ⟨588385, 151273, (404361875685127976053 / 1188249132 : ℚ)⟩,
  ⟨591497, 151273, (407240706003882701941 / 1188249132 : ℚ)⟩,
  ⟨630926, 151273, (443715449139544683637 / 1188249132 : ℚ)⟩,
  ⟨632351, 151273, (445033679603627422837 / 1188249132 : ℚ)⟩,
  ⟨669092, 151273, (479021823800724911221 / 1188249132 : ℚ)⟩,
  ⟨680343, 151273, (489429831485914313845 / 1188249132 : ℚ)⟩,
  ⟨690494, 151273, (498820257760232830069 / 1188249132 : ℚ)⟩,
  ⟨692601, 151273, (500769388699055518837 / 1188249132 : ℚ)⟩,
  ⟨(10159322755 / 14641 : ℚ), 151273, (7349296172992198538385253 / 17397155541612 : ℚ)⟩,
  ⟨732703, 151273, (537866706643368506485 / 1188249132 : ℚ)⟩
]
private theorem p_all5_a2s1_pointwise : p_all5_a2s1.Pointwise :=
  pointwise_of_checked p_all5_a2s1 p_all5_a2s1_chTab p_all5_a2s1_chRun p_all5_a2s1_frame p_all5_a2s1_v0 p_all5_a2s1_rest 91312871121884835
    (by decide +kernel) (by decide +kernel) (by rw [p_all5_a2s1_seedLimit_eq]; decide +kernel)

private theorem p_all5_a2s1_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_all5_a2s1.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_all5_a2s1.movingShape j) (WideData.reserve j) true k) ≤
      p_all5_a2s1.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 21 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 42 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 57 (by decide)).trans (by decide +kernel))

private theorem p_all5_a2s1_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_all5_a2s1.degreeRate i.val) (p_all5_a2s1.heightRate i.val) ∧
    min p_all5_a2s1.seedLimit (P1_7_4.dotQ (p_all5_a2s1.cutWeight 0 i.val) (p_all5_a2s1.history i.val)) ≤ p_all5_a2s1.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_all5_a2s1.degreeRate i.val : ℚ) ∧
      min p_all5_a2s1.seedLimit (P1_7_4.dotQ (p_all5_a2s1.cutWeight 0 i.val) (p_all5_a2s1.history i.val)) ≤ (p_all5_a2s1.degreeRate i.val : ℚ) := by
    rw [p_all5_a2s1_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 0) (p_all5_a2s1.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 1) (p_all5_a2s1.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 2) (p_all5_a2s1.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 3) (p_all5_a2s1.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 4) (p_all5_a2s1.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 5) (p_all5_a2s1.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 6) (p_all5_a2s1.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 7) (p_all5_a2s1.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 8) (p_all5_a2s1.heightRate 8) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 9) (p_all5_a2s1.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 10) (p_all5_a2s1.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 11) (p_all5_a2s1.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 12) (p_all5_a2s1.heightRate 12) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 13) (p_all5_a2s1.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 14) (p_all5_a2s1.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 15) (p_all5_a2s1.heightRate 15) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 16) (p_all5_a2s1.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 17) (p_all5_a2s1.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 18) (p_all5_a2s1.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 19) (p_all5_a2s1.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s1.degreeRate 20) (p_all5_a2s1.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_all5_a2s1_valid : p_all5_a2s1.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_all5_a2s1_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_all5_a2s1_seedLimit_eq]; decide +kernel
  rate_spec := p_all5_a2s1_rate_spec
  pointwise := p_all5_a2s1_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_all5_a2s1_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_all5_a2s1

section Prof_p_all5_a2s25
def p_all5_a2s25 : Profile where
  helperShape := ![⟨310, 430, 95, 3791⟩, ⟨365, 506, 113, 4536⟩, ⟨483, 670, 149, 6008⟩, ⟨901, 1250, 280, 11178⟩, ⟨2100, 2928, 645, 26311⟩]
  historyTable := [
    ![13260, 152012, 705004, 3562703],
    ![8382, 89079, 560448, 2782224],
    ![4007, 43200, 436248, 2080890],
    ![3277, 34458, 275556, 1285712],
    ![2261, 23597, 221880, 1065024],
    ![1307, 13746, 125481, 609961],
    ![1307, 13746, 125481, 609961],
    ![1240, 13746, 119547, 609961],
    ![728, 8651, 86627, 446785],
    ![435, 8603, 86627, 446785],
    ![435, 5701, 58821, 243296],
    ![435, 5701, 58821, 243296],
    ![435, 4984, 46413, 200867],
    ![351, 4984, 46413, 200867],
    ![260, 4984, 46413, 200867],
    ![260, 3684, 37930, 152366],
    ![260, 3684, 37930, 152366],
    ![260, 3684, 37930, 152366],
    ![260, 3624, 36460, 152366],
    ![260, 3624, 36460, 152366],
    ![260, (1150183085 / 329219 : ℚ), (153489688 / 4489 : ℚ), (1823510166 / 14161 : ℚ)]
  ]
  degreeRates := [199553528, 136359423, 111582208, 78698678, 58938245, 67421582, 67421582, 60667500, 40784614, 37462900, 55588970, 53724560, 51831800, 64230594, 48155717, 68400640, 79432564, 79432564, 99782160, 115893456, 180259579]
  heightRates := [1875731, 2849514, 3522791, 5075328, 6840606, 5957691, 5957691, 6641577, 9972290, 10874501, 7263254, 7525470, 7806702, 6262630, 8415662, 5868974, 5024648, 5024648, 3963505, 3378010, 2108369]
  retainedCredit := ![95685389724780, 1711136890016, 224253837360, 6658688400]
  lossCap := 124012601167257235
  prefixCap := 125564080310899419
  degCap := 260
  widCap := 3493

private def p_all5_a2s25_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![4536, 393, 113, 0],
  ![4536, 393, 113, 0],
  ![6008, 521, 149, 0],
  ![6008, 521, 149, 0],
  ![6008, 521, 149, 0],
  ![12016, 1042, 298, 0],
  ![12016, 1042, 298, 0],
  ![12016, 1042, 298, 0],
  ![12016, 1042, 298, 0],
  ![12016, 1042, 298, 0],
  ![26642, 1940, 560, 0],
  ![26642, 1940, 560, 0],
  ![37176, 1940, 560, 0],
  ![65287, 2283, 645, 0],
  ![65287, 2283, 645, 0],
  ![65287, 3880, 1120, 0],
  ![65287, 4566, 1290, 0],
  ![65287, 4566, 1290, 0],
  ![67068, 5820, 1680, 0],
  ![78933, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_all5_a2s25_seedTab (i : ℕ) : Mass := p_all5_a2s25_seedTabList.getD i (fun _ => 0)
private theorem p_all5_a2s25_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_all5_a2s25.cutWeight 0) i k = p_all5_a2s25_seedTab i k :=
  running_eq_table 21 (p_all5_a2s25.cutWeight 0) p_all5_a2s25_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_all5_a2s25_seedLimit_eq : p_all5_a2s25.seedLimit = 493098223 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_all5_a2s25.cutWeight 0) p_all5_a2s25.history p_all5_a2s25_seedTab p_all5_a2s25_seedRun]
  decide +kernel

private def p_all5_a2s25_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 4536, 506],
  ![0, 0, 4536, 506],
  ![0, 0, 6008, 670],
  ![0, 0, 6008, 670],
  ![0, 0, 6008, 670],
  ![0, 0, 12016, 1340],
  ![0, 0, 12016, 1340],
  ![0, 0, 12016, 1340],
  ![0, 0, 12016, 1340],
  ![0, 0, 12016, 1340],
  ![0, 0, 26642, 2500],
  ![0, 0, 26642, 2500],
  ![0, 0, 37176, 2500],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 5000],
  ![0, 0, 65287, 5856],
  ![0, 0, 65287, 5856],
  ![0, 0, 67068, 7500],
  ![0, 0, 78933, 8784],
  ![0, 0, 530820, 8784]
]
private def p_all5_a2s25_pointTab (i : ℕ) : Mass := p_all5_a2s25_pointTabList.getD i (fun _ => 0)
private theorem p_all5_a2s25_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_all5_a2s25.cutWeight 2) i k = p_all5_a2s25_pointTab i k :=
  running_eq_table 21 (p_all5_a2s25.cutWeight 2) p_all5_a2s25_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_all5_a2s25_pointLimit_eq : p_all5_a2s25.pointLimit = 405525006432 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_all5_a2s25.cutWeight 2) (fun _ => p_all5_a2s25.initialMass) p_all5_a2s25_pointTab p_all5_a2s25_pointRun]
  decide +kernel

private def p_all5_a2s25_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![905174803008, 86932852320, 22549548664, 211957603],
  ![905174803008, 86932852320, 22549548664, 321995082],
  ![905174803008, 86932852320, 22549548664, 524895859],
  ![905174803008, 86932852320, 22549548664, 756223872],
  ![905174803008, 86932852320, 22549548664, 1019250294],
  ![905174803008, 141840903500, 22549548664, 1775391918],
  ![905174803008, 141840903500, 22549548664, 1775391918],
  ![905174803008, 141840903500, 22549548664, 1859641560],
  ![905174803008, 151031333200, 22549548664, 2792241200],
  ![905174803008, 157894185178, 22549548664, 3044860280],
  ![1481001338740, 301350214868, 31129823200, 4067422240],
  ![1481001338740, 301350214868, 31129823200, 4214263200],
  ![1926898996800, 390775645552, 31129823200, 4371753120],
  ![4193422790478, 555506770912, 41428733130, 4371753120],
  ![4193422790478, 555506770912, 41428733130, 5428101990],
  ![4193422790478, 555506770912, 76608716800, 6573250880],
  ![4193422790478, 627096114280, 102468007560, 6573250880],
  ![4193422790478, 627096114280, 102468007560, 6573250880],
  ![6692189906880, 846556524540, 167634028800, 6658688400],
  ![9147818162448, 1060390743474, 224253837360, 6658688400],
  ![95685389724780, 1711136890016, 224253837360, 6658688400]
]
private def p_all5_a2s25_chTab (i : ℕ) : Mass := p_all5_a2s25_chTabList.getD i (fun _ => 0)
private theorem p_all5_a2s25_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_all5_a2s25.chargedWeight i k = p_all5_a2s25_chTab i k :=
  running_eq_table 21 p_all5_a2s25.chargedWeight p_all5_a2s25_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_all5_a2s25_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 152012, 705004, [(152012, 86932852320), (89079, 0), (43200, 0), (34458, 0), (23597, 0), (13746, 54908051180), (13746, 0), (13746, 0), (8651, 9190429700), (8603, 6862851978), (5701, 143456029690), (5701, 0), (4984, 89425430684), (4984, 164731125360), (4984, 0), (3684, 0), (3684, 71589343368), (3684, 0), (3624, 219460410260), (3624, 213834218934), ((1150183085 / 329219 : ℚ), 650746146542)], [(705004, 22549548664), (560448, 0), (436248, 0), (275556, 0), (221880, 0), (125481, 0), (125481, 0), (119547, 0), (86627, 0), (86627, 0), (58821, 8580274536), (58821, 0), (46413, 0), (46413, 10298909930), (46413, 0), (37930, 35179983670), (37930, 25859290760), (37930, 0), (36460, 65166021240), (36460, 56619808560), ((153489688 / 4489 : ℚ), 0)]⟩
private def p_all5_a2s25_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_all5_a2s25_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨144556, (30428037338382842869 / 925074009882624 : ℚ), 86932852320⟩,
  ⟨268756, 138266, (120713832626898039925 / 1188249132 : ℚ)⟩,
  ⟨429448, 146311, (261923605013450945653 / 1188249132 : ℚ)⟩,
  ⟨483124, 146311, (311577877567910671477 / 1188249132 : ℚ)⟩,
  ⟨579523, 147028, (400090808981499901045 / 1188249132 : ℚ)⟩,
  ⟨585457, 147028, (405580198156143391861 / 1188249132 : ℚ)⟩,
  ⟨618377, 147028, (436033634561479373941 / 1188249132 : ℚ)⟩,
  ⟨646183, 147028, (461756242480275616885 / 1188249132 : ℚ)⟩,
  ⟨658591, 147028, (473234560794899215477 / 1188249132 : ℚ)⟩,
  ⟨667074, 147028, (481081963620733514869 / 1188249132 : ℚ)⟩,
  ⟨668544, 147028, (482441822415260972149 / 1188249132 : ℚ)⟩,
  ⟨(3011273268 / 4489 : ℚ), 147028, (2175097902287352224094109 / 5334050353548 : ℚ)⟩,
  ⟨705004, 147028, (516170020815581443189 / 1188249132 : ℚ)⟩
]
private theorem p_all5_a2s25_pointwise : p_all5_a2s25.Pointwise :=
  pointwise_of_checked p_all5_a2s25 p_all5_a2s25_chTab p_all5_a2s25_chRun p_all5_a2s25_frame p_all5_a2s25_v0 p_all5_a2s25_rest 83163041171436659
    (by decide +kernel) (by decide +kernel) (by rw [p_all5_a2s25_seedLimit_eq]; decide +kernel)

private theorem p_all5_a2s25_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_all5_a2s25.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_all5_a2s25.movingShape j) (WideData.reserve j) true k) ≤
      p_all5_a2s25.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 45 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 64 (by decide)).trans (by decide +kernel))

private theorem p_all5_a2s25_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_all5_a2s25.degreeRate i.val) (p_all5_a2s25.heightRate i.val) ∧
    min p_all5_a2s25.seedLimit (P1_7_4.dotQ (p_all5_a2s25.cutWeight 0 i.val) (p_all5_a2s25.history i.val)) ≤ p_all5_a2s25.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_all5_a2s25.degreeRate i.val : ℚ) ∧
      min p_all5_a2s25.seedLimit (P1_7_4.dotQ (p_all5_a2s25.cutWeight 0 i.val) (p_all5_a2s25.history i.val)) ≤ (p_all5_a2s25.degreeRate i.val : ℚ) := by
    rw [p_all5_a2s25_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 0) (p_all5_a2s25.heightRate 0) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 1) (p_all5_a2s25.heightRate 1) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 2) (p_all5_a2s25.heightRate 2) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 3) (p_all5_a2s25.heightRate 3) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 4) (p_all5_a2s25.heightRate 4) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 5) (p_all5_a2s25.heightRate 5) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 6) (p_all5_a2s25.heightRate 6) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 7) (p_all5_a2s25.heightRate 7) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 8) (p_all5_a2s25.heightRate 8) 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 9) (p_all5_a2s25.heightRate 9) 29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 10) (p_all5_a2s25.heightRate 10) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 11) (p_all5_a2s25.heightRate 11) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 12) (p_all5_a2s25.heightRate 12) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 13) (p_all5_a2s25.heightRate 13) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 14) (p_all5_a2s25.heightRate 14) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 15) (p_all5_a2s25.heightRate 15) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 16) (p_all5_a2s25.heightRate 16) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 17) (p_all5_a2s25.heightRate 17) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 18) (p_all5_a2s25.heightRate 18) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 19) (p_all5_a2s25.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a2s25.degreeRate 20) (p_all5_a2s25.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_all5_a2s25_valid : p_all5_a2s25.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_all5_a2s25_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_all5_a2s25_seedLimit_eq]; decide +kernel
  rate_spec := p_all5_a2s25_rate_spec
  pointwise := p_all5_a2s25_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_all5_a2s25_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_all5_a2s25

section Prof_p_all5_a3s1
def p_all5_a3s1 : Profile where
  helperShape := ![⟨310, 430, 95, 4826⟩, ⟨365, 506, 113, 5795⟩, ⟨483, 670, 149, 7655⟩, ⟨901, 1250, 280, 14279⟩, ⟨2100, 2928, 645, 33284⟩]
  historyTable := [
    ![13260, 155328, 722413, 3783217],
    ![8382, 100725, 560448, 2782224],
    ![4007, 48795, 492903, 2658457],
    ![3277, 38988, 311790, 1638170],
    ![2261, 26693, 221880, 1065024],
    ![1307, 15561, 136587, 717427],
    ![1307, 15561, 136587, 717427],
    ![1240, 15561, 134113, 717427],
    ![728, 9671, 96798, 570732],
    ![435, 9207, 96798, 570732],
    ![435, 6454, 59917, 287475],
    ![435, 6454, 59917, 287475],
    ![435, 5683, 52200, 238591],
    ![351, 5683, 52200, 238591],
    ![260, 5683, 52200, 238591],
    ![260, 4212, 41456, 175921],
    ![260, 4212, 41456, 175921],
    ![260, 4212, 41456, 175921],
    ![260, 4036, 38545, 175921],
    ![260, 4036, 38545, 175921],
    ![260, (1322074508 / 329219 : ℚ), (19186211 / 512 : ℚ), (288347613 / 1922 : ℚ)]
  ]
  degreeRates := [219518273, 151489239, 129538327, 91854893, 64275128, 76927658, 76927658, 70351770, 46879422, 42245595, 58497010, 58497010, 56428580, 69559026, 55297129, 77623440, 90017912, 90017912, 110520360, 128188659, 184926818]
  heightRates := [1698667, 2541899, 2999052, 4321422, 6258066, 5197629, 5197629, 5697662, 8652524, 9619355, 6891390, 6891390, 7155421, 5764008, 7301381, 5149581, 4414048, 4414048, 3559649, 3034338, 2052094]
  retainedCredit := ![98162853530760, 1696592207392, 248045055165, 5980210320]
  lossCap := 134601085983259368
  prefixCap := 136189669773471928
  degCap := 260
  widCap := 4015

private def p_all5_a3s1_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5795, 393, 113, 0],
  ![5795, 393, 113, 0],
  ![7655, 521, 149, 0],
  ![7655, 521, 149, 0],
  ![7655, 521, 149, 0],
  ![15310, 1042, 298, 0],
  ![15310, 1042, 298, 0],
  ![15310, 1042, 298, 0],
  ![15310, 1042, 298, 0],
  ![15310, 1042, 298, 0],
  ![28558, 1940, 560, 0],
  ![28558, 1940, 560, 0],
  ![37176, 1940, 560, 0],
  ![65287, 2283, 645, 0],
  ![65287, 2283, 645, 0],
  ![65287, 3880, 1120, 0],
  ![66568, 4566, 1290, 0],
  ![66568, 4566, 1290, 0],
  ![85674, 5820, 1680, 0],
  ![99852, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_all5_a3s1_seedTab (i : ℕ) : Mass := p_all5_a3s1_seedTabList.getD i (fun _ => 0)
private theorem p_all5_a3s1_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_all5_a3s1.cutWeight 0) i k = p_all5_a3s1_seedTab i k :=
  running_eq_table 21 (p_all5_a3s1.cutWeight 0) p_all5_a3s1_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_all5_a3s1_seedLimit_eq : p_all5_a3s1.seedLimit = 528153685 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_all5_a3s1.cutWeight 0) p_all5_a3s1.history p_all5_a3s1_seedTab p_all5_a3s1_seedRun]
  decide +kernel

private def p_all5_a3s1_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5795, 506],
  ![0, 0, 5795, 506],
  ![0, 0, 7655, 670],
  ![0, 0, 7655, 670],
  ![0, 0, 7655, 670],
  ![0, 0, 15310, 1340],
  ![0, 0, 15310, 1340],
  ![0, 0, 15310, 1340],
  ![0, 0, 15310, 1340],
  ![0, 0, 15310, 1340],
  ![0, 0, 28558, 2500],
  ![0, 0, 28558, 2500],
  ![0, 0, 37176, 2500],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 5000],
  ![0, 0, 66568, 5856],
  ![0, 0, 66568, 5856],
  ![0, 0, 85674, 7500],
  ![0, 0, 99852, 8784],
  ![0, 0, 530820, 8784]
]
private def p_all5_a3s1_pointTab (i : ℕ) : Mass := p_all5_a3s1_pointTabList.getD i (fun _ => 0)
private theorem p_all5_a3s1_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_all5_a3s1.cutWeight 2) i k = p_all5_a3s1_pointTab i k :=
  running_eq_table 21 (p_all5_a3s1.cutWeight 2) p_all5_a3s1_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_all5_a3s1_pointLimit_eq : p_all5_a3s1.pointLimit = 416703046788 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_all5_a3s1.cutWeight 2) (fun _ => p_all5_a3s1.initialMass) p_all5_a3s1_pointTab p_all5_a3s1_pointRun]
  decide +kernel

private def p_all5_a3s1_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1272108392035, 96114456554, 24805564849, 191949371],
  ![1272108392035, 96114456554, 24805564849, 287234587],
  ![1272108392035, 96114456554, 24805564849, 446858748],
  ![1272108392035, 96114456554, 24805564849, 643891878],
  ![1272108392035, 96114456554, 24805564849, 932451834],
  ![1272108392035, 159734319626, 24805564849, 1548893442],
  ![1272108392035, 159734319626, 24805564849, 1548893442],
  ![1272108392035, 159734319626, 24805564849, 1595345360],
  ![1272108392035, 169022429536, 24805564849, 2422706720],
  ![1272108392035, 178332997195, 24805564849, 2693419400],
  ![1670557611580, 310288515020, 32758325600, 3859178400],
  ![1670557611580, 310288515020, 32758325600, 3859178400],
  ![2097788890080, 375481376296, 32758325600, 4007035760],
  ![4541300130462, 535118046654, 44865571770, 4007035760],
  ![4541300130462, 535118046654, 44865571770, 4709390745],
  ![4541300130462, 595302415596, 86938252800, 5767530720],
  ![5992312366016, 704856133456, 116123106480, 5767530720],
  ![5992312366016, 704856133456, 116123106480, 5767530720],
  ![9468721322640, 948197863626, 185674204800, 5980210320],
  ![12799893978468, 1180948843467, 248045055165, 5980210320],
  ![98162853530760, 1696592207392, 248045055165, 5980210320]
]
private def p_all5_a3s1_chTab (i : ℕ) : Mass := p_all5_a3s1_chTabList.getD i (fun _ => 0)
private theorem p_all5_a3s1_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_all5_a3s1.chargedWeight i k = p_all5_a3s1_chTab i k :=
  running_eq_table 21 p_all5_a3s1.chargedWeight p_all5_a3s1_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_all5_a3s1_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 155328, 722413, [(155328, 96114456554), (100725, 0), (48795, 0), (38988, 0), (26693, 0), (15561, 63619863072), (15561, 0), (15561, 0), (9671, 9288109910), (9207, 9310567659), (6454, 131955517825), (6454, 0), (5683, 65192861276), (5683, 159636670358), (5683, 0), (4212, 60184368942), (4212, 109553717860), (4212, 0), (4036, 243341730170), (4036, 232750979841), ((1322074508 / 329219 : ℚ), 515643363925)], [(722413, 24805564849), (560448, 0), (492903, 0), (311790, 0), (221880, 0), (136587, 0), (136587, 0), (134113, 0), (96798, 0), (96798, 0), (59917, 7952760751), (59917, 0), (52200, 0), (52200, 12107246170), (52200, 0), (41456, 42072681030), (41456, 29184853680), (41456, 0), (38545, 69551098320), (38545, 62370850365), ((19186211 / 512 : ℚ), 0)]⟩
private def p_all5_a3s1_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_all5_a3s1_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨161965, (35622617515011419197 / 925074009882624 : ℚ), 96114456554⟩,
  ⟨229510, (98106741512533257277 / 925074009882624 : ℚ), 96114456554⟩,
  ⟨410623, 148874, (242138122090081383541 / 1188249132 : ℚ)⟩,
  ⟨500533, 148874, (325311526318628107381 / 1188249132 : ℚ)⟩,
  ⟨585826, 149645, (403500631781927253109 / 1188249132 : ℚ)⟩,
  ⟨588300, 149645, (405789264882376864885 / 1188249132 : ℚ)⟩,
  ⟨625615, 149645, (440308401561146979445 / 1188249132 : ℚ)⟩,
  ⟨662496, 149645, (474426056119628035189 / 1188249132 : ℚ)⟩,
  ⟨670213, 149645, (481564852253892244597 / 1188249132 : ℚ)⟩,
  ⟨680957, 149645, (491503847416071156853 / 1188249132 : ℚ)⟩,
  ⟨683868, 149645, (494196737858839475317 / 1188249132 : ℚ)⟩,
  ⟨(350689245 / 512 : ℚ), 149645, (495188353959952503925 / 1188249132 : ℚ)⟩,
  ⟨722413, 149645, (529853715569765217397 / 1188249132 : ℚ)⟩
]
private theorem p_all5_a3s1_pointwise : p_all5_a3s1.Pointwise :=
  pointwise_of_checked p_all5_a3s1 p_all5_a3s1_chTab p_all5_a3s1_chRun p_all5_a3s1_frame p_all5_a3s1_v0 p_all5_a3s1_rest 88264911743723582
    (by decide +kernel) (by decide +kernel) (by rw [p_all5_a3s1_seedLimit_eq]; decide +kernel)

private theorem p_all5_a3s1_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_all5_a3s1.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_all5_a3s1.movingShape j) (WideData.reserve j) true k) ≤
      p_all5_a3s1.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 21 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 63 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 59 (by decide)).trans (by decide +kernel))

private theorem p_all5_a3s1_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_all5_a3s1.degreeRate i.val) (p_all5_a3s1.heightRate i.val) ∧
    min p_all5_a3s1.seedLimit (P1_7_4.dotQ (p_all5_a3s1.cutWeight 0 i.val) (p_all5_a3s1.history i.val)) ≤ p_all5_a3s1.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_all5_a3s1.degreeRate i.val : ℚ) ∧
      min p_all5_a3s1.seedLimit (P1_7_4.dotQ (p_all5_a3s1.cutWeight 0 i.val) (p_all5_a3s1.history i.val)) ≤ (p_all5_a3s1.degreeRate i.val : ℚ) := by
    rw [p_all5_a3s1_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 0) (p_all5_a3s1.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 1) (p_all5_a3s1.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 2) (p_all5_a3s1.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 3) (p_all5_a3s1.heightRate 3) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 4) (p_all5_a3s1.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 5) (p_all5_a3s1.heightRate 5) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 6) (p_all5_a3s1.heightRate 6) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 7) (p_all5_a3s1.heightRate 7) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 8) (p_all5_a3s1.heightRate 8) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 9) (p_all5_a3s1.heightRate 9) 25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 10) (p_all5_a3s1.heightRate 10) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 11) (p_all5_a3s1.heightRate 11) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 12) (p_all5_a3s1.heightRate 12) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 13) (p_all5_a3s1.heightRate 13) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 14) (p_all5_a3s1.heightRate 14) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 15) (p_all5_a3s1.heightRate 15) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 16) (p_all5_a3s1.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 17) (p_all5_a3s1.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 18) (p_all5_a3s1.heightRate 18) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 19) (p_all5_a3s1.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s1.degreeRate 20) (p_all5_a3s1.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_all5_a3s1_valid : p_all5_a3s1.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_all5_a3s1_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_all5_a3s1_seedLimit_eq]; decide +kernel
  rate_spec := p_all5_a3s1_rate_spec
  pointwise := p_all5_a3s1_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_all5_a3s1_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_all5_a3s1

section Prof_p_all5_a3s9
def p_all5_a3s9 : Profile where
  helperShape := ![⟨310, 430, 95, 4373⟩, ⟨365, 506, 113, 5241⟩, ⟨483, 670, 149, 6930⟩, ⟨901, 1250, 280, 12914⟩, ⟨2100, 2928, 645, 30213⟩]
  historyTable := [
    ![13260, 153516, 712900, 3662719],
    ![8382, 95601, 560448, 2782224],
    ![4007, 46333, 467973, 2404309],
    ![3277, 36994, 295840, 1483020],
    ![2261, 25330, 221880, 1065024],
    ![1307, 14762, 129598, 649480],
    ![1307, 14762, 129598, 649480],
    ![1240, 14762, 127701, 649480],
    ![728, 9222, 92321, 516173],
    ![435, 8941, 92321, 516173],
    ![435, 6122, 58821, 259994],
    ![435, 6122, 58821, 259994],
    ![435, 5384, 50133, 218891],
    ![351, 5384, 50133, 218891],
    ![260, 5384, 50133, 218891],
    ![260, 3980, 39581, 166323],
    ![260, 3980, 39581, 166323],
    ![260, 3980, 39581, 166323],
    ![260, 3855, 37774, 166323],
    ![260, 3855, 37774, 166323],
    ![260, (1246371287 / 329219 : ℚ), (252015363 / 6962 : ℚ), (1046971089 / 7442 : ℚ)]
  ]
  degreeRates := [210385148, 144831879, 121635980, 86063644, 61925780, 72117228, 72117228, 66088780, 44196612, 40140240, 56405710, 56051620, 54691000, 67543194, 52482837, 73203680, 84942930, 84942930, 106042260, 123061725, 183024739]
  heightRates := [1773751, 2663773, 3217497, 4621525, 6498850, 5557361, 5557361, 6078463, 9187413, 10136917, 7158358, 7203835, 7387753, 5946671, 7704296, 5471020, 4688066, 4688066, 3715089, 3177645, 2075028]
  retainedCredit := ![97153191955980, 1702519605836, 238124437875, 6241349520]
  lossCap := 129495882969868362
  prefixCap := 131064191241508690
  degCap := 260
  widCap := 3785

private def p_all5_a3s9_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5241, 393, 113, 0],
  ![5241, 393, 113, 0],
  ![6930, 521, 149, 0],
  ![6930, 521, 149, 0],
  ![6930, 521, 149, 0],
  ![13860, 1042, 298, 0],
  ![13860, 1042, 298, 0],
  ![13860, 1042, 298, 0],
  ![13860, 1042, 298, 0],
  ![13860, 1042, 298, 0],
  ![26642, 1940, 560, 0],
  ![26642, 1940, 560, 0],
  ![37176, 1940, 560, 0],
  ![65287, 2283, 645, 0],
  ![65287, 2283, 645, 0],
  ![65287, 3880, 1120, 0],
  ![65287, 4566, 1290, 0],
  ![65287, 4566, 1290, 0],
  ![77484, 5820, 1680, 0],
  ![90639, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_all5_a3s9_seedTab (i : ℕ) : Mass := p_all5_a3s9_seedTabList.getD i (fun _ => 0)
private theorem p_all5_a3s9_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_all5_a3s9.cutWeight 0) i k = p_all5_a3s9_seedTab i k :=
  running_eq_table 21 (p_all5_a3s9.cutWeight 0) p_all5_a3s9_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_all5_a3s9_seedLimit_eq : p_all5_a3s9.seedLimit = 511835193 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_all5_a3s9.cutWeight 0) p_all5_a3s9.history p_all5_a3s9_seedTab p_all5_a3s9_seedRun]
  decide +kernel

private def p_all5_a3s9_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5241, 506],
  ![0, 0, 5241, 506],
  ![0, 0, 6930, 670],
  ![0, 0, 6930, 670],
  ![0, 0, 6930, 670],
  ![0, 0, 13860, 1340],
  ![0, 0, 13860, 1340],
  ![0, 0, 13860, 1340],
  ![0, 0, 13860, 1340],
  ![0, 0, 13860, 1340],
  ![0, 0, 26642, 2500],
  ![0, 0, 26642, 2500],
  ![0, 0, 37176, 2500],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 5000],
  ![0, 0, 65287, 5856],
  ![0, 0, 65287, 5856],
  ![0, 0, 77484, 7500],
  ![0, 0, 90639, 8784],
  ![0, 0, 530820, 8784]
]
private def p_all5_a3s9_pointTab (i : ℕ) : Mass := p_all5_a3s9_pointTabList.getD i (fun _ => 0)
private theorem p_all5_a3s9_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_all5_a3s9.cutWeight 2) i k = p_all5_a3s9_pointTab i k :=
  running_eq_table 21 (p_all5_a3s9.cutWeight 2) p_all5_a3s9_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_all5_a3s9_pointLimit_eq : p_all5_a3s9.pointLimit = 410594901696 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_all5_a3s9.cutWeight 2) (fun _ => p_all5_a3s9.initialMass) p_all5_a3s9_pointTab p_all5_a3s9_pointRun]
  decide +kernel

private def p_all5_a3s9_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1102628560668, 91977592155, 23773521724, 200433863],
  ![1102628560668, 91977592155, 23773521724, 301006349],
  ![1102628560668, 91977592155, 23773521724, 479407053],
  ![1102628560668, 91977592155, 23773521724, 688607225],
  ![1102628560668, 91977592155, 23773521724, 968328650],
  ![1102628560668, 152171175036, 23773521724, 1656093578],
  ![1102628560668, 152171175036, 23773521724, 1656093578],
  ![1102628560668, 152171175036, 23773521724, 1701969640],
  ![1102628560668, 161516965122, 23773521724, 2572475640],
  ![1102628560668, 169844178938, 23773521724, 2838336760],
  ![1502760925820, 300140051236, 31587197600, 4008680480],
  ![1502760925820, 300140051236, 31587197600, 4034147600],
  ![2033192616000, 380747645528, 31587197600, 4137141680],
  ![4409692506678, 542441421479, 43565360130, 4137141680],
  ![4409692506678, 542441421479, 43565360130, 4969270920],
  ![4409692506678, 566641287520, 81988121600, 6127542400],
  ![5132761488180, 671130494496, 109576379700, 6127542400],
  ![5132761488180, 671130494496, 109576379700, 6127542400],
  ![8216578473840, 905025909276, 178150996800, 6241349520],
  ![11154191692275, 1130868319680, 238124437875, 6241349520],
  ![97153191955980, 1702519605836, 238124437875, 6241349520]
]
private def p_all5_a3s9_chTab (i : ℕ) : Mass := p_all5_a3s9_chTabList.getD i (fun _ => 0)
private theorem p_all5_a3s9_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_all5_a3s9.chargedWeight i k = p_all5_a3s9_chTab i k :=
  running_eq_table 21 p_all5_a3s9.chargedWeight p_all5_a3s9_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_all5_a3s9_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 153516, 712900, [(153516, 91977592155), (95601, 0), (46333, 0), (36994, 0), (25330, 0), (14762, 60193582881), (14762, 0), (14762, 0), (9222, 9345790086), (8941, 8327213816), (6122, 130295872298), (6122, 0), (5384, 80607594292), (5384, 161693775951), (5384, 0), (3980, 24199866041), (3980, 104489206976), (3980, 0), (3855, 233895414780), (3855, 225842410404), ((1246371287 / 329219 : ℚ), 571651286156)], [(712900, 23773521724), (560448, 0), (467973, 0), (295840, 0), (221880, 0), (129598, 0), (129598, 0), (127701, 0), (92321, 0), (92321, 0), (58821, 7813675876), (58821, 0), (50133, 0), (50133, 11978162530), (50133, 0), (39581, 38422761470), (39581, 27588258100), (39581, 0), (37774, 68574617100), (37774, 59973441075), ((252015363 / 6962 : ℚ), 0)]⟩
private def p_all5_a3s9_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_all5_a3s9_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨152452, (31738013990311468753 / 925074009882624 : ℚ), 91977592155⟩,
  ⟨244927, (117284233054207123153 / 925074009882624 : ℚ), 91977592155⟩,
  ⟨417060, 147394, (249461933026322117749 / 1188249132 : ℚ)⟩,
  ⟨491020, 147394, (317880406797240988789 / 1188249132 : ℚ)⟩,
  ⟨583302, 148132, (402565381957935920245 / 1188249132 : ℚ)⟩,
  ⟨585199, 148132, (404320247354683257973 / 1188249132 : ℚ)⟩,
  ⟨620579, 148132, (437049365824330495093 / 1188249132 : ℚ)⟩,
  ⟨654079, 148132, (468039345155398399093 / 1188249132 : ℚ)⟩,
  ⟨662767, 148132, (476076388153258636405 / 1188249132 : ℚ)⟩,
  ⟨673319, 148132, (485837769105540084853 / 1188249132 : ℚ)⟩,
  ⟨675126, 148132, (487509377841397986421 / 1188249132 : ℚ)⟩,
  ⟨(4711194437 / 6962 : ℚ), 148132, (1702092891669923871230701 / 4136295228492 : ℚ)⟩,
  ⟨712900, 148132, (522453123490704225397 / 1188249132 : ℚ)⟩
]
private theorem p_all5_a3s9_pointwise : p_all5_a3s9.Pointwise :=
  pointwise_of_checked p_all5_a3s9 p_all5_a3s9_chTab p_all5_a3s9_chRun p_all5_a3s9_frame p_all5_a3s9_v0 p_all5_a3s9_rest 85681517643487194
    (by decide +kernel) (by decide +kernel) (by rw [p_all5_a3s9_seedLimit_eq]; decide +kernel)

private theorem p_all5_a3s9_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_all5_a3s9.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_all5_a3s9.movingShape j) (WideData.reserve j) true k) ≤
      p_all5_a3s9.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 13 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 21 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 61 (by decide)).trans (by decide +kernel))

private theorem p_all5_a3s9_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_all5_a3s9.degreeRate i.val) (p_all5_a3s9.heightRate i.val) ∧
    min p_all5_a3s9.seedLimit (P1_7_4.dotQ (p_all5_a3s9.cutWeight 0 i.val) (p_all5_a3s9.history i.val)) ≤ p_all5_a3s9.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_all5_a3s9.degreeRate i.val : ℚ) ∧
      min p_all5_a3s9.seedLimit (P1_7_4.dotQ (p_all5_a3s9.cutWeight 0 i.val) (p_all5_a3s9.history i.val)) ≤ (p_all5_a3s9.degreeRate i.val : ℚ) := by
    rw [p_all5_a3s9_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 0) (p_all5_a3s9.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 1) (p_all5_a3s9.heightRate 1) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 2) (p_all5_a3s9.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 3) (p_all5_a3s9.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 4) (p_all5_a3s9.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 5) (p_all5_a3s9.heightRate 5) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 6) (p_all5_a3s9.heightRate 6) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 7) (p_all5_a3s9.heightRate 7) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 8) (p_all5_a3s9.heightRate 8) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 9) (p_all5_a3s9.heightRate 9) 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 10) (p_all5_a3s9.heightRate 10) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 11) (p_all5_a3s9.heightRate 11) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 12) (p_all5_a3s9.heightRate 12) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 13) (p_all5_a3s9.heightRate 13) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 14) (p_all5_a3s9.heightRate 14) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 15) (p_all5_a3s9.heightRate 15) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 16) (p_all5_a3s9.heightRate 16) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 17) (p_all5_a3s9.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 18) (p_all5_a3s9.heightRate 18) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 19) (p_all5_a3s9.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s9.degreeRate 20) (p_all5_a3s9.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_all5_a3s9_valid : p_all5_a3s9.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_all5_a3s9_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_all5_a3s9_seedLimit_eq]; decide +kernel
  rate_spec := p_all5_a3s9_rate_spec
  pointwise := p_all5_a3s9_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_all5_a3s9_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_all5_a3s9

section Prof_p_all5_a3s15
def p_all5_a3s15 : Profile where
  helperShape := ![⟨310, 430, 95, 4049⟩, ⟨365, 506, 113, 4844⟩, ⟨483, 670, 149, 6411⟩, ⟨901, 1250, 280, 11938⟩, ⟨2100, 2928, 645, 28016⟩]
  historyTable := [
    ![13260, 152220, 706096, 3576535],
    ![8382, 91928, 560448, 2782224],
    ![4007, 44569, 450108, 2222185],
    ![3277, 35567, 284422, 1371954],
    ![2261, 24355, 221880, 1065024],
    ![1307, 14190, 125481, 609961],
    ![1307, 14190, 125481, 609961],
    ![1240, 14190, 123112, 609961],
    ![728, 8901, 89120, 477162],
    ![435, 8751, 89120, 477162],
    ![435, 5886, 58821, 243296],
    ![435, 5886, 58821, 243296],
    ![435, 5159, 48042, 214524],
    ![351, 5159, 48042, 214524],
    ![260, 5159, 48042, 214524],
    ![260, 3813, 37936, 160292],
    ![260, 3813, 37936, 160292],
    ![260, 3813, 37936, 160292],
    ![260, 3725, 36616, 160292],
    ![260, 3725, 36616, 160292],
    ![260, (1192213040 / 329219 : ℚ), (160711808 / 4563 : ℚ), (533702404 / 3969 : ℚ)]
  ]
  degreeRates := [203842748, 140060736, 115975418, 81918132, 60244346, 68937672, 68937672, 63038780, 42278434, 38635100, 55947870, 54744660, 53083540, 65680824, 50049247, 69698280, 80915918, 80915918, 101817660, 118216965, 181604254]
  heightRates := [1827537, 2768371, 3375719, 4867662, 6690280, 5820311, 5820311, 6384779, 9612006, 10539575, 7217159, 7380107, 7616814, 6115429, 8088412, 5751389, 4927168, 4927168, 3877604, 3313064, 2092156]
  retainedCredit := ![96399170108280, 1706946618056, 228749827275, 6514374720]
  lossCap := 125797436068484389
  prefixCap := 127351242644722061
  degCap := 260
  widCap := 3621

private def p_all5_a3s15_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![4844, 393, 113, 0],
  ![4844, 393, 113, 0],
  ![6411, 521, 149, 0],
  ![6411, 521, 149, 0],
  ![6411, 521, 149, 0],
  ![12822, 1042, 298, 0],
  ![12822, 1042, 298, 0],
  ![12822, 1042, 298, 0],
  ![12822, 1042, 298, 0],
  ![12822, 1042, 298, 0],
  ![26642, 1940, 560, 0],
  ![26642, 1940, 560, 0],
  ![37176, 1940, 560, 0],
  ![65287, 2283, 645, 0],
  ![65287, 2283, 645, 0],
  ![65287, 3880, 1120, 0],
  ![65287, 4566, 1290, 0],
  ![65287, 4566, 1290, 0],
  ![71628, 5820, 1680, 0],
  ![84048, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_all5_a3s15_seedTab (i : ℕ) : Mass := p_all5_a3s15_seedTabList.getD i (fun _ => 0)
private theorem p_all5_a3s15_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_all5_a3s15.cutWeight 0) i k = p_all5_a3s15_seedTab i k :=
  running_eq_table 21 (p_all5_a3s15.cutWeight 0) p_all5_a3s15_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_all5_a3s15_seedLimit_eq : p_all5_a3s15.seedLimit = 499843935 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_all5_a3s15.cutWeight 0) p_all5_a3s15.history p_all5_a3s15_seedTab p_all5_a3s15_seedRun]
  decide +kernel

private def p_all5_a3s15_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 4844, 506],
  ![0, 0, 4844, 506],
  ![0, 0, 6411, 670],
  ![0, 0, 6411, 670],
  ![0, 0, 6411, 670],
  ![0, 0, 12822, 1340],
  ![0, 0, 12822, 1340],
  ![0, 0, 12822, 1340],
  ![0, 0, 12822, 1340],
  ![0, 0, 12822, 1340],
  ![0, 0, 26642, 2500],
  ![0, 0, 26642, 2500],
  ![0, 0, 37176, 2500],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 2928],
  ![0, 0, 65287, 5000],
  ![0, 0, 65287, 5856],
  ![0, 0, 65287, 5856],
  ![0, 0, 71628, 7500],
  ![0, 0, 84048, 8784],
  ![0, 0, 530820, 8784]
]
private def p_all5_a3s15_pointTab (i : ℕ) : Mass := p_all5_a3s15_pointTabList.getD i (fun _ => 0)
private theorem p_all5_a3s15_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_all5_a3s15.cutWeight 2) i k = p_all5_a3s15_pointTab i k :=
  running_eq_table 21 (p_all5_a3s15.cutWeight 2) p_all5_a3s15_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_all5_a3s15_pointLimit_eq : p_all5_a3s15.pointLimit = 406226162160 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_all5_a3s15.cutWeight 2) (fun _ => p_all5_a3s15.initialMass) p_all5_a3s15_pointTab p_all5_a3s15_pointRun]
  decide +kernel

private def p_all5_a3s15_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![987414271312, 88962789192, 23034230524, 206511681],
  ![987414271312, 88962789192, 23034230524, 312825923],
  ![987414271312, 88962789192, 23034230524, 502982131],
  ![987414271312, 88962789192, 23034230524, 725281638],
  ![987414271312, 88962789192, 23034230524, 996851720],
  ![987414271312, 146461081866, 23034230524, 1734452678],
  ![987414271312, 146461081866, 23034230524, 1734452678],
  ![987414271312, 146461081866, 23034230524, 1787738120],
  ![987414271312, 155758208608, 23034230524, 2691361680],
  ![987414271312, 163297493350, 23034230524, 2951081000],
  ![1490563152540, 300818417878, 31330807200, 4041609040],
  ![1490563152540, 300818417878, 31330807200, 4132859920],
  ![1973433683040, 386144744864, 31330807200, 4265415840],
  ![4288103956488, 549207334315, 42364131480, 4265415840],
  ![4288103956488, 549207334315, 42364131480, 5217025740],
  ![4288103956488, 549207334315, 78062073600, 6441555680],
  ![4533880717376, 645541158964, 104381534220, 6441555680],
  ![4533880717376, 645541158964, 104381534220, 6441555680],
  ![7292995350480, 870323800512, 171053668800, 6514374720],
  ![9935899474320, 1088124396357, 228749827275, 6514374720],
  ![96399170108280, 1706946618056, 228749827275, 6514374720]
]
private def p_all5_a3s15_chTab (i : ℕ) : Mass := p_all5_a3s15_chTabList.getD i (fun _ => 0)
private theorem p_all5_a3s15_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_all5_a3s15.chargedWeight i k = p_all5_a3s15_chTab i k :=
  running_eq_table 21 p_all5_a3s15.chargedWeight p_all5_a3s15_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_all5_a3s15_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 152220, 706096, [(152220, 88962789192), (91928, 0), (44569, 0), (35567, 0), (24355, 0), (14190, 57498292674), (14190, 0), (14190, 0), (8901, 9297126742), (8751, 7539284742), (5886, 137520924528), (5886, 0), (5159, 85326326986), (5159, 163062589451), (5159, 0), (3813, 0), (3813, 96333824649), (3813, 0), (3725, 224782641548), (3725, 217800595845), ((1192213040 / 329219 : ℚ), 618822221699)], [(706096, 23034230524), (560448, 0), (450108, 0), (284422, 0), (221880, 0), (125481, 0), (125481, 0), (123112, 0), (89120, 0), (89120, 0), (58821, 8296576676), (58821, 0), (48042, 0), (48042, 11033324280), (48042, 0), (37936, 35697942120), (37936, 26319460620), (37936, 0), (36616, 66672134580), (36616, 57696158475), ((160711808 / 4563 : ℚ), 0)]⟩
private def p_all5_a3s15_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_all5_a3s15_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨145648, (29026147431005873173 / 925074009882624 : ℚ), 88962789192⟩,
  ⟨255988, 138030, (109120805135048995957 / 1188249132 : ℚ)⟩,
  ⟨421674, 146334, (254710802958396126325 / 1188249132 : ℚ)⟩,
  ⟨484216, 146334, (312566781684475196533 / 1188249132 : ℚ)⟩,
  ⟨580615, 147061, (401070462357965599861 / 1188249132 : ℚ)⟩,
  ⟨582984, 147061, (403261962687377536117 / 1188249132 : ℚ)⟩,
  ⟨616976, 147061, (434707078431307691125 / 1188249132 : ℚ)⟩,
  ⟨647275, 147061, (462735895856741315701 / 1188249132 : ℚ)⟩,
  ⟨658054, 147061, (472707268609266119797 / 1188249132 : ℚ)⟩,
  ⟨668160, 147061, (482056066553139917941 / 1188249132 : ℚ)⟩,
  ⟨669480, 147061, (483277164246184981621 / 1188249132 : ℚ)⟩,
  ⟨(3061204240 / 4563 : ℚ), 147061, (737027882225421579381541 / 1807326929772 : ℚ)⟩,
  ⟨706096, 147061, (517149674192047142005 / 1188249132 : ℚ)⟩
]
private theorem p_all5_a3s15_pointwise : p_all5_a3s15.Pointwise :=
  pointwise_of_checked p_all5_a3s15 p_all5_a3s15_chTab p_all5_a3s15_chRun p_all5_a3s15_frame p_all5_a3s15_v0 p_all5_a3s15_rest 83697346295013697
    (by decide +kernel) (by decide +kernel) (by rw [p_all5_a3s15_seedLimit_eq]; decide +kernel)

private theorem p_all5_a3s15_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_all5_a3s15.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_all5_a3s15.movingShape j) (WideData.reserve j) true k) ≤
      p_all5_a3s15.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 22 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 21 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))

private theorem p_all5_a3s15_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_all5_a3s15.degreeRate i.val) (p_all5_a3s15.heightRate i.val) ∧
    min p_all5_a3s15.seedLimit (P1_7_4.dotQ (p_all5_a3s15.cutWeight 0 i.val) (p_all5_a3s15.history i.val)) ≤ p_all5_a3s15.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_all5_a3s15.degreeRate i.val : ℚ) ∧
      min p_all5_a3s15.seedLimit (P1_7_4.dotQ (p_all5_a3s15.cutWeight 0 i.val) (p_all5_a3s15.history i.val)) ≤ (p_all5_a3s15.degreeRate i.val : ℚ) := by
    rw [p_all5_a3s15_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 0) (p_all5_a3s15.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 1) (p_all5_a3s15.heightRate 1) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 2) (p_all5_a3s15.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 3) (p_all5_a3s15.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 4) (p_all5_a3s15.heightRate 4) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 5) (p_all5_a3s15.heightRate 5) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 6) (p_all5_a3s15.heightRate 6) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 7) (p_all5_a3s15.heightRate 7) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 8) (p_all5_a3s15.heightRate 8) 25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 9) (p_all5_a3s15.heightRate 9) 28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 10) (p_all5_a3s15.heightRate 10) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 11) (p_all5_a3s15.heightRate 11) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 12) (p_all5_a3s15.heightRate 12) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 13) (p_all5_a3s15.heightRate 13) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 14) (p_all5_a3s15.heightRate 14) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 15) (p_all5_a3s15.heightRate 15) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 16) (p_all5_a3s15.heightRate 16) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 17) (p_all5_a3s15.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 18) (p_all5_a3s15.heightRate 18) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 19) (p_all5_a3s15.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_all5_a3s15.degreeRate 20) (p_all5_a3s15.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_all5_a3s15_valid : p_all5_a3s15.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_all5_a3s15_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_all5_a3s15_seedLimit_eq]; decide +kernel
  rate_spec := p_all5_a3s15_rate_spec
  pointwise := p_all5_a3s15_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_all5_a3s15_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_all5_a3s15
end
end Koala6972.Band2316.WideProfiles
