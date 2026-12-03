import ProximityPrize.SubmissionLower.Band2295_WideShrink

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Koala6971.Band2295.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969
open Koala6971.Band2295.WideShrink
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open P1_7_4 (Mass)

section Prof_pC_h234_24
def pC_h234_24 : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 5835⟩, ⟨1200, 1673, 368, 11620⟩, ⟨2387, 3322, 747, 25380⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3439, 35407, 282045, 1279162],
    ![2373, 24234, 227040, 1115136],
    ![1372, 14098, 128159, 636273],
    ![1372, 14098, 128159, 636273],
    ![1301, 14098, 122668, 636273],
    ![966, 10507, 106490, 474910],
    ![523, 10078, 105154, 474910],
    ![523, 6154, 62380, 249376],
    ![523, 6154, 62380, 249376],
    ![523, 5586, 52734, 210946],
    ![443, 5586, 52734, 210946],
    ![292, 5586, 52734, 210946],
    ![292, 3897, 38405, 149131],
    ![292, 3897, 38405, 149131],
    ![292, 3897, 38405, 149131],
    ![292, 3897, 38017, 149131],
    ![292, 3897, 38017, 149131],
    ![292, (30525391 / 8410 : ℚ), (161535572 / 4563 : ℚ), (7499790 / 59 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 145026140, 83609038, 62675031, 71591790, 71591790, 78657334, 64124875, 57925722, 77369171, 74128140, 74917841, 86194102, 61187208, 90446660, 93256084, 92268540, 134813286, 137533302, 198780284]
  heightRates := [1421676, 2109004, 2658963, 4766277, 6420727, 5597956, 5597956, 5077129, 6272164, 6961696, 5166068, 5396433, 5335314, 4612822, 6580395, 4391518, 4249889, 4299673, 2882812, 2823193, 1884663]
  retainedCredit := ![105516550352880, 1653211266316, 308212129782, 6464314496]
  lossCap := 158262985693429601
  prefixCap := 159967176900633546
  degCap := 292
  widCap := 3629

private def pC_h234_24_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![11670, 1088, 314, 0],
  ![11670, 1088, 314, 0],
  ![11670, 1305, 368, 0],
  ![11670, 1305, 368, 0],
  ![11670, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 7830, 2208, 0],
  ![76140, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_h234_24_seedTab (i : ℕ) : Mass := pC_h234_24_seedTabList.getD i (fun _ => 0)
private theorem pC_h234_24_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h234_24.cutWeight 0) i k = pC_h234_24_seedTab i k :=
  running_eq_table 21 (pC_h234_24.cutWeight 0) pC_h234_24_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h234_24_seedLimit_eq : pC_h234_24.seedLimit = 599255929 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_h234_24.cutWeight 0) pC_h234_24.history pC_h234_24_seedTab pC_h234_24_seedRun]
  decide +kernel

private def pC_h234_24_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 11670, 1402],
  ![0, 0, 11670, 1402],
  ![0, 0, 11670, 1673],
  ![0, 0, 11670, 1673],
  ![0, 0, 11670, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 10038],
  ![0, 0, 76140, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_h234_24_pointTab (i : ℕ) : Mass := pC_h234_24_pointTabList.getD i (fun _ => 0)
private theorem pC_h234_24_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h234_24.cutWeight 2) i k = pC_h234_24_pointTab i k :=
  running_eq_table 21 (pC_h234_24.cutWeight 2) pC_h234_24_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h234_24_pointLimit_eq : pC_h234_24.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_h234_24.cutWeight 2) (fun _ => pC_h234_24.initialMass) pC_h234_24_pointTab pC_h234_24_pointRun]
  decide +kernel

private def pC_h234_24_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1806807819740, 115019796064, 30563425200, 170601120],
  ![1806807819740, 115019796064, 30563425200, 253080480],
  ![1806807819740, 115019796064, 30563425200, 417457191],
  ![1806807819740, 115019796064, 30563425200, 748305489],
  ![1806807819740, 115019796064, 30563425200, 1008054139],
  ![1806807819740, 143220014040, 30563425200, 1757758184],
  ![1806807819740, 143220014040, 30563425200, 1757758184],
  ![1806807819740, 161644059850, 30563425200, 1868383472],
  ![1806807819740, 161644059850, 30563425200, 2308156352],
  ![1806807819740, 161644059850, 30563425200, 2561904128],
  ![2277516286727, 354007080026, 56943709856, 3802226048],
  ![2277516286727, 354007080026, 56943709856, 3971774688],
  ![3083543417719, 415131753936, 56943709856, 3971774688],
  ![6307511996156, 559506900966, 64386994194, 3971774688],
  ![6307511996156, 559506900966, 64386994194, 4915555065],
  ![6307511996156, 676249321840, 133137483520, 6464314496],
  ![6307511996156, 710366322838, 139324589496, 6464314496],
  ![6307511996156, 710366322838, 139324589496, 6464314496],
  ![9399182299920, 1256577682020, 297667735488, 6464314496],
  ![10471785614280, 1277402672970, 308212129782, 6464314496],
  ![105516550352880, 1653211266316, 308212129782, 6464314496]
]
private def pC_h234_24_chTab (i : ℕ) : Mass := pC_h234_24_chTabList.getD i (fun _ => 0)
private theorem pC_h234_24_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_h234_24.chargedWeight i k = pC_h234_24_chTab i k :=
  running_eq_table 21 pC_h234_24.chargedWeight pC_h234_24_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_h234_24_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 0), (35407, 0), (24234, 0), (14098, 28200217976), (14098, 0), (14098, 18424045810), (10507, 0), (10078, 0), (6154, 192363020176), (6154, 0), (5586, 61124673910), (5586, 144375147030), (5586, 0), (3897, 116742420874), (3897, 34117000998), (3897, 0), (3897, 546211359182), (3897, 20824990950), ((30525391 / 8410 : ℚ), 375808593346)], [(767142, 30563425200), (576240, 0), (570068, 0), (282045, 0), (227040, 0), (128159, 0), (128159, 0), (122668, 0), (106490, 0), (105154, 0), (62380, 26380284656), (62380, 0), (52734, 0), (52734, 7443284338), (52734, 0), (38405, 68750489326), (38405, 6187105976), (38405, 0), (38017, 158343145992), (38017, 10544394294), ((161535572 / 4563 : ℚ), 0)]⟩
private def pC_h234_24_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_h234_24_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨485097, 157820, (132520906227359217457 / 520222005 : ℚ)⟩,
  ⟨540102, 157820, (154793446535465334577 / 520222005 : ℚ)⟩,
  ⟨638983, 158388, (194602195836634986289 / 520222005 : ℚ)⟩,
  ⟨644474, 158388, (196825603142003783473 / 520222005 : ℚ)⟩,
  ⟨660652, 158388, (40675274822036028989 / 104044401 : ℚ)⟩,
  ⟨661988, 158388, (203917345182839535409 / 520222005 : ℚ)⟩,
  ⟨704762, 158388, (44247465542845267517 / 104044401 : ℚ)⟩,
  ⟨714408, 158388, (225143171252304541489 / 520222005 : ℚ)⟩,
  ⟨728737, 158388, (46189049594792705597 / 104044401 : ℚ)⟩,
  ⟨729125, 158388, (231102356339376584497 / 520222005 : ℚ)⟩,
  ⟨(3338933374 / 4563 : ℚ), 158388, (9054300499149112584311 / 20288658195 : ℚ)⟩,
  ⟨767142, 158388, (49299228344116641341 / 104044401 : ℚ)⟩
]
private theorem pC_h234_24_pointwise : pC_h234_24.Pointwise :=
  pointwise_of_checked pC_h234_24 pC_h234_24_chTab pC_h234_24_chRun pC_h234_24_frame pC_h234_24_v0 pC_h234_24_rest 99136961709413365
    (by decide +kernel) (by decide +kernel) (by rw [pC_h234_24_seedLimit_eq]; decide +kernel)

private theorem pC_h234_24_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_h234_24.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_h234_24.movingShape j) (WideData.reserve j) true k) ≤
      pC_h234_24.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))

private theorem pC_h234_24_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_h234_24.degreeRate i.val) (pC_h234_24.heightRate i.val) ∧
    min pC_h234_24.seedLimit (P1_7_4.dotQ (pC_h234_24.cutWeight 0 i.val) (pC_h234_24.history i.val)) ≤ pC_h234_24.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_h234_24.degreeRate i.val : ℚ) ∧
      min pC_h234_24.seedLimit (P1_7_4.dotQ (pC_h234_24.cutWeight 0 i.val) (pC_h234_24.history i.val)) ≤ (pC_h234_24.degreeRate i.val : ℚ) := by
    rw [pC_h234_24_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_h234_24.degreeRate 0) (pC_h234_24.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 1) (pC_h234_24.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 2) (pC_h234_24.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 3) (pC_h234_24.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 4) (pC_h234_24.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 5) (pC_h234_24.heightRate 5) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 6) (pC_h234_24.heightRate 6) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 7) (pC_h234_24.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 8) (pC_h234_24.heightRate 8) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 9) (pC_h234_24.heightRate 9) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 10) (pC_h234_24.heightRate 10) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 11) (pC_h234_24.heightRate 11) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 12) (pC_h234_24.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 13) (pC_h234_24.heightRate 13) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 14) (pC_h234_24.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 15) (pC_h234_24.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 16) (pC_h234_24.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 17) (pC_h234_24.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 18) (pC_h234_24.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 19) (pC_h234_24.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h234_24.degreeRate 20) (pC_h234_24.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_h234_24_valid : pC_h234_24.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_h234_24_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_h234_24_seedLimit_eq]; decide +kernel
  rate_spec := pC_h234_24_rate_spec
  pointwise := pC_h234_24_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_h234_24_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_h234_24

section Prof_pC_t0_234_24
def pC_t0_234_24 : Profile where
  helperShape := ![⟨325, 453, 98, 5450⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 5835⟩, ⟨1200, 1673, 368, 11620⟩, ⟨2387, 3322, 747, 25380⟩]
  historyTable := [
    ![13403, 162458, 759183, 4130717],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3439, 35407, 282045, 1279162],
    ![2373, 24234, 227040, 1115136],
    ![1372, 14098, 128159, 636273],
    ![1372, 14098, 128159, 636273],
    ![1301, 14098, 122668, 636273],
    ![966, 10507, 106490, 474910],
    ![523, 10078, 105154, 474910],
    ![523, 6154, 62380, 249376],
    ![523, 6154, 62380, 249376],
    ![523, 5586, 52734, 210946],
    ![443, 5586, 52734, 210946],
    ![292, 5586, 52734, 210946],
    ![292, 3897, 38405, 149131],
    ![292, 3897, 38405, 149131],
    ![292, 3897, 38405, 149131],
    ![292, 3897, 38017, 149131],
    ![292, 3897, 38017, 149131],
    ![292, (30525391 / 8410 : ℚ), (161535572 / 4563 : ℚ), (7499790 / 59 : ℚ)]
  ]
  degreeRates := [253115538, 180170634, 145026140, 83609038, 62675031, 71591790, 71591790, 78657334, 64124875, 57925722, 77369171, 74128140, 74917841, 86194102, 61187208, 90446660, 93256084, 92268540, 134813286, 137533302, 198780284]
  heightRates := [1429755, 2109004, 2658963, 4766277, 6420727, 5597956, 5597956, 5077129, 6272164, 6961696, 5166068, 5396433, 5335314, 4612822, 6580395, 4391518, 4249889, 4299673, 2882812, 2823193, 1884663]
  retainedCredit := ![105516550352880, 1653211266316, 308212129782, 6464314496]
  lossCap := 156456386637023221
  prefixCap := 158143614292022148
  degCap := 292
  widCap := 3629

private def pC_t0_234_24_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![11670, 1088, 314, 0],
  ![11670, 1088, 314, 0],
  ![11670, 1305, 368, 0],
  ![11670, 1305, 368, 0],
  ![11670, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 7830, 2208, 0],
  ![76140, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_t0_234_24_seedTab (i : ℕ) : Mass := pC_t0_234_24_seedTabList.getD i (fun _ => 0)
private theorem pC_t0_234_24_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_t0_234_24.cutWeight 0) i k = pC_t0_234_24_seedTab i k :=
  running_eq_table 21 (pC_t0_234_24.cutWeight 0) pC_t0_234_24_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_t0_234_24_seedLimit_eq : pC_t0_234_24.seedLimit = 597676257 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_t0_234_24.cutWeight 0) pC_t0_234_24.history pC_t0_234_24_seedTab pC_t0_234_24_seedRun]
  decide +kernel

private def pC_t0_234_24_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 11670, 1402],
  ![0, 0, 11670, 1402],
  ![0, 0, 11670, 1673],
  ![0, 0, 11670, 1673],
  ![0, 0, 11670, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 10038],
  ![0, 0, 76140, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_t0_234_24_pointTab (i : ℕ) : Mass := pC_t0_234_24_pointTabList.getD i (fun _ => 0)
private theorem pC_t0_234_24_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_t0_234_24.cutWeight 2) i k = pC_t0_234_24_pointTab i k :=
  running_eq_table 21 (pC_t0_234_24.cutWeight 2) pC_t0_234_24_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_t0_234_24_pointLimit_eq : pC_t0_234_24.pointLimit = 444453657306 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_t0_234_24.cutWeight 2) (fun _ => pC_t0_234_24.initialMass) pC_t0_234_24_pointTab pC_t0_234_24_pointRun]
  decide +kernel

private def pC_t0_234_24_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1795601626572, 114426283626, 30373864560, 171570600],
  ![1795601626572, 114426283626, 30373864560, 253080480],
  ![1795601626572, 114426283626, 30373864560, 417457191],
  ![1795601626572, 114426283626, 30373864560, 748305489],
  ![1795601626572, 114426283626, 30373864560, 1008054139],
  ![1795601626572, 143220014040, 30373864560, 1757758184],
  ![1795601626572, 143220014040, 30373864560, 1757758184],
  ![1795601626572, 161644059850, 30373864560, 1868383472],
  ![1795601626572, 161644059850, 30373864560, 2308156352],
  ![1795601626572, 161644059850, 30373864560, 2561904128],
  ![2277516286727, 354007080026, 56943709856, 3802226048],
  ![2277516286727, 354007080026, 56943709856, 3971774688],
  ![3083543417719, 415131753936, 56943709856, 3971774688],
  ![6307511996156, 559506900966, 64386994194, 3971774688],
  ![6307511996156, 559506900966, 64386994194, 4915555065],
  ![6307511996156, 676249321840, 133137483520, 6464314496],
  ![6307511996156, 710366322838, 139324589496, 6464314496],
  ![6307511996156, 710366322838, 139324589496, 6464314496],
  ![9399182299920, 1256577682020, 297667735488, 6464314496],
  ![10471785614280, 1277402672970, 308212129782, 6464314496],
  ![105516550352880, 1653211266316, 308212129782, 6464314496]
]
private def pC_t0_234_24_chTab (i : ℕ) : Mass := pC_t0_234_24_chTabList.getD i (fun _ => 0)
private theorem pC_t0_234_24_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_t0_234_24.chargedWeight i k = pC_t0_234_24_chTab i k :=
  running_eq_table 21 pC_t0_234_24.chargedWeight pC_t0_234_24_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_t0_234_24_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 162458, 759183, [(162458, 114426283626), (117070, 0), (56676, 0), (35407, 0), (24234, 0), (14098, 28793730414), (14098, 0), (14098, 18424045810), (10507, 0), (10078, 0), (6154, 192363020176), (6154, 0), (5586, 61124673910), (5586, 144375147030), (5586, 0), (3897, 116742420874), (3897, 34117000998), (3897, 0), (3897, 546211359182), (3897, 20824990950), ((30525391 / 8410 : ℚ), 375808593346)], [(759183, 30373864560), (576240, 0), (570068, 0), (282045, 0), (227040, 0), (128159, 0), (128159, 0), (122668, 0), (106490, 0), (105154, 0), (62380, 26569845296), (62380, 0), (52734, 0), (52734, 7443284338), (52734, 0), (38405, 68750489326), (38405, 6187105976), (38405, 0), (38017, 158343145992), (38017, 10544394294), ((161535572 / 4563 : ℚ), 0)]⟩
private def pC_t0_234_24_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_t0_234_24_rest : List Research6970.ExactRank.Vertex := [
  ⟨182943, (2078619062574417673 / 57845495365632 : ℚ), 114426283626⟩,
  ⟨189115, (2435641459971098377 / 57845495365632 : ℚ), 114426283626⟩,
  ⟨477138, 156304, (25982403308174769725 / 104044401 : ℚ)⟩,
  ⟨532143, 156304, (30436911369795993149 / 104044401 : ℚ)⟩,
  ⟨631024, 156872, (191993306150149617457 / 520222005 : ℚ)⟩,
  ⟨636515, 156872, (194216713455518414641 / 520222005 : ℚ)⟩,
  ⟨652693, 156872, (200767484423694776113 / 520222005 : ℚ)⟩,
  ⟨654029, 156872, (201308455496354166577 / 520222005 : ℚ)⟩,
  ⟨696803, 156872, (218628438027740968753 / 520222005 : ℚ)⟩,
  ⟨706449, 156872, (222534281565819172657 / 520222005 : ℚ)⟩,
  ⟨720778, 156872, (228336358287478159153 / 520222005 : ℚ)⟩,
  ⟨721166, 156872, (45698693330578243133 / 104044401 : ℚ)⟩,
  ⟨(3302616457 / 4563 : ℚ), 156872, (8952553801376183199863 / 20288658195 : ℚ)⟩,
  ⟨759183, 156872, (243887252034097837873 / 520222005 : ℚ)⟩
]
private theorem pC_t0_234_24_pointwise : pC_t0_234_24.Pointwise :=
  pointwise_of_checked pC_t0_234_24 pC_t0_234_24_chTab pC_t0_234_24_chRun pC_t0_234_24_frame pC_t0_234_24_v0 pC_t0_234_24_rest 97491229428134337
    (by decide +kernel) (by decide +kernel) (by rw [pC_t0_234_24_seedLimit_eq]; decide +kernel)

private theorem pC_t0_234_24_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_t0_234_24.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_t0_234_24.movingShape j) (WideData.reserve j) true k) ≤
      pC_t0_234_24.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))

private theorem pC_t0_234_24_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_t0_234_24.degreeRate i.val) (pC_t0_234_24.heightRate i.val) ∧
    min pC_t0_234_24.seedLimit (P1_7_4.dotQ (pC_t0_234_24.cutWeight 0 i.val) (pC_t0_234_24.history i.val)) ≤ pC_t0_234_24.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_t0_234_24.degreeRate i.val : ℚ) ∧
      min pC_t0_234_24.seedLimit (P1_7_4.dotQ (pC_t0_234_24.cutWeight 0 i.val) (pC_t0_234_24.history i.val)) ≤ (pC_t0_234_24.degreeRate i.val : ℚ) := by
    rw [pC_t0_234_24_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 0) (pC_t0_234_24.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 1) (pC_t0_234_24.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 2) (pC_t0_234_24.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 3) (pC_t0_234_24.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 4) (pC_t0_234_24.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 5) (pC_t0_234_24.heightRate 5) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 6) (pC_t0_234_24.heightRate 6) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 7) (pC_t0_234_24.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 8) (pC_t0_234_24.heightRate 8) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 9) (pC_t0_234_24.heightRate 9) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 10) (pC_t0_234_24.heightRate 10) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 11) (pC_t0_234_24.heightRate 11) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 12) (pC_t0_234_24.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 13) (pC_t0_234_24.heightRate 13) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 14) (pC_t0_234_24.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 15) (pC_t0_234_24.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 16) (pC_t0_234_24.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 17) (pC_t0_234_24.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 18) (pC_t0_234_24.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 19) (pC_t0_234_24.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_t0_234_24.degreeRate 20) (pC_t0_234_24.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_t0_234_24_valid : pC_t0_234_24.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_t0_234_24_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_t0_234_24_seedLimit_eq]; decide +kernel
  rate_spec := pC_t0_234_24_rate_spec
  pointwise := pC_t0_234_24_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_t0_234_24_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_t0_234_24

section Prof_pC_h0H_234_24
def pC_h0H_234_24 : Profile where
  helperShape := ![⟨325, 453, 98, 4280⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 5835⟩, ⟨1200, 1673, 368, 11620⟩, ⟨2387, 3322, 747, 25380⟩]
  historyTable := [
    ![13403, 157778, 734613, 3812477],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3439, 35407, 282045, 1279162],
    ![2373, 24234, 227040, 1115136],
    ![1372, 14098, 128159, 636273],
    ![1372, 14098, 128159, 636273],
    ![1301, 14098, 122668, 636273],
    ![966, 10507, 106490, 474910],
    ![523, 10078, 105154, 474910],
    ![523, 6154, 62380, 249376],
    ![523, 6154, 62380, 249376],
    ![523, 5586, 52734, 210946],
    ![443, 5586, 52734, 210946],
    ![292, 5586, 52734, 210946],
    ![292, 3897, 38405, 149131],
    ![292, 3897, 38405, 149131],
    ![292, 3897, 38405, 149131],
    ![292, 3897, 38017, 149131],
    ![292, 3897, 38017, 149131],
    ![292, (30525391 / 8410 : ℚ), (161535572 / 4563 : ℚ), (7499790 / 59 : ℚ)]
  ]
  degreeRates := [248238978, 180170634, 145026140, 83609038, 62675031, 71591790, 71591790, 78657334, 64124875, 57925722, 77369171, 74128140, 74917841, 86194102, 61187208, 90446660, 93256084, 92268540, 134813286, 137533302, 198780284]
  heightRates := [1462248, 2109004, 2658963, 4766277, 6420727, 5597956, 5597956, 5077129, 6272164, 6961696, 5166068, 5396433, 5335314, 4612822, 6580395, 4391518, 4249889, 4299673, 2882812, 2823193, 1884663]
  retainedCredit := ![105516550352880, 1653211266316, 308212129782, 6464314496]
  lossCap := 150985933794791586
  prefixCap := 152620793755648373
  degCap := 292
  widCap := 3629

private def pC_h0H_234_24_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![11670, 1088, 314, 0],
  ![11670, 1088, 314, 0],
  ![11670, 1305, 368, 0],
  ![11670, 1305, 368, 0],
  ![11670, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 7830, 2208, 0],
  ![76140, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_h0H_234_24_seedTab (i : ℕ) : Mass := pC_h0H_234_24_seedTabList.getD i (fun _ => 0)
private theorem pC_h0H_234_24_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h0H_234_24.cutWeight 0) i k = pC_h0H_234_24_seedTab i k :=
  running_eq_table 21 (pC_h0H_234_24.cutWeight 0) pC_h0H_234_24_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h0H_234_24_seedLimit_eq : pC_h0H_234_24.seedLimit = 592799697 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_h0H_234_24.cutWeight 0) pC_h0H_234_24.history pC_h0H_234_24_seedTab pC_h0H_234_24_seedRun]
  decide +kernel

private def pC_h0H_234_24_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 11670, 1402],
  ![0, 0, 11670, 1402],
  ![0, 0, 11670, 1673],
  ![0, 0, 11670, 1673],
  ![0, 0, 11670, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 10038],
  ![0, 0, 76140, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_h0H_234_24_pointTab (i : ℕ) : Mass := pC_h0H_234_24_pointTabList.getD i (fun _ => 0)
private theorem pC_h0H_234_24_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h0H_234_24.cutWeight 2) i k = pC_h0H_234_24_pointTab i k :=
  running_eq_table 21 (pC_h0H_234_24.cutWeight 2) pC_h0H_234_24_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h0H_234_24_pointLimit_eq : pC_h0H_234_24.pointLimit = 428216916786 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_h0H_234_24.cutWeight 2) (fun _ => pC_h0H_234_24.initialMass) pC_h0H_234_24_pointTab pC_h0H_234_24_pointRun]
  decide +kernel

private def pC_h0H_234_24_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1761007309932, 112647646248, 29788677360, 175469760],
  ![1761007309932, 112647646248, 29788677360, 253080480],
  ![1761007309932, 112647646248, 29788677360, 417457191],
  ![1761007309932, 112647646248, 29788677360, 748305489],
  ![1761007309932, 112647646248, 29788677360, 1008054139],
  ![1761007309932, 143220014040, 29788677360, 1757758184],
  ![1761007309932, 143220014040, 29788677360, 1757758184],
  ![1761007309932, 161644059850, 29788677360, 1868383472],
  ![1761007309932, 161644059850, 29788677360, 2308156352],
  ![1761007309932, 161644059850, 29788677360, 2561904128],
  ![2277516286727, 354007080026, 56943709856, 3802226048],
  ![2277516286727, 354007080026, 56943709856, 3971774688],
  ![3083543417719, 415131753936, 56943709856, 3971774688],
  ![6307511996156, 559506900966, 64386994194, 3971774688],
  ![6307511996156, 559506900966, 64386994194, 4915555065],
  ![6307511996156, 676249321840, 133137483520, 6464314496],
  ![6307511996156, 710366322838, 139324589496, 6464314496],
  ![6307511996156, 710366322838, 139324589496, 6464314496],
  ![9399182299920, 1256577682020, 297667735488, 6464314496],
  ![10471785614280, 1277402672970, 308212129782, 6464314496],
  ![105516550352880, 1653211266316, 308212129782, 6464314496]
]
private def pC_h0H_234_24_chTab (i : ℕ) : Mass := pC_h0H_234_24_chTabList.getD i (fun _ => 0)
private theorem pC_h0H_234_24_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_h0H_234_24.chargedWeight i k = pC_h0H_234_24_chTab i k :=
  running_eq_table 21 pC_h0H_234_24.chargedWeight pC_h0H_234_24_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_h0H_234_24_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157778, 734613, [(157778, 112647646248), (117070, 0), (56676, 0), (35407, 0), (24234, 0), (14098, 30572367792), (14098, 0), (14098, 18424045810), (10507, 0), (10078, 0), (6154, 192363020176), (6154, 0), (5586, 61124673910), (5586, 144375147030), (5586, 0), (3897, 116742420874), (3897, 34117000998), (3897, 0), (3897, 546211359182), (3897, 20824990950), ((30525391 / 8410 : ℚ), 375808593346)], [(734613, 29788677360), (576240, 0), (570068, 0), (282045, 0), (227040, 0), (128159, 0), (128159, 0), (122668, 0), (106490, 0), (105154, 0), (62380, 27155032496), (62380, 0), (52734, 0), (52734, 7443284338), (52734, 0), (38405, 68750489326), (38405, 6187105976), (38405, 0), (38017, 158343145992), (38017, 10544394294), ((161535572 / 4563 : ℚ), 0)]⟩
private def pC_h0H_234_24_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_h0H_234_24_rest : List Research6970.ExactRank.Vertex := [
  ⟨158373, (789538999005282703 / 57845495365632 : ℚ), 112647646248⟩,
  ⟨164545, (1146561396401963407 / 57845495365632 : ℚ), 112647646248⟩,
  ⟨452568, 151624, (24371637644223381053 / 104044401 : ℚ)⟩,
  ⟨507573, 151624, (28826145705844604477 / 104044401 : ℚ)⟩,
  ⟨606454, (61402556289875359375 / 404918467559424 : ℚ), 354007080026⟩,
  ⟨611945, 152192, (186162885135761471281 / 520222005 : ℚ)⟩,
  ⟨628123, 152192, (192713656103937832753 / 520222005 : ℚ)⟩,
  ⟨629459, 152192, (193254627176597223217 / 520222005 : ℚ)⟩,
  ⟨672233, 152192, (210574609707984025393 / 520222005 : ℚ)⟩,
  ⟨681879, 152192, (214480453246062229297 / 520222005 : ℚ)⟩,
  ⟨696208, 152192, (220282529967721215793 / 520222005 : ℚ)⟩,
  ⟨696596, 152192, (44087927666626854461 / 104044401 : ℚ)⟩,
  ⟨(3190503547 / 4563 : ℚ), 152192, (8638454496905662408823 / 20288658195 : ℚ)⟩,
  ⟨734613, 152192, (235833423714340894513 / 520222005 : ℚ)⟩
]
private theorem pC_h0H_234_24_pointwise : pC_h0H_234_24.Pointwise :=
  pointwise_of_checked pC_h0H_234_24 pC_h0H_234_24_chTab pC_h0H_234_24_chRun pC_h0H_234_24_frame pC_h0H_234_24_v0 pC_h0H_234_24_rest 92517946060822622
    (by decide +kernel) (by decide +kernel) (by rw [pC_h0H_234_24_seedLimit_eq]; decide +kernel)

private theorem pC_h0H_234_24_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_h0H_234_24.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_h0H_234_24.movingShape j) (WideData.reserve j) true k) ≤
      pC_h0H_234_24.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))

private theorem pC_h0H_234_24_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_h0H_234_24.degreeRate i.val) (pC_h0H_234_24.heightRate i.val) ∧
    min pC_h0H_234_24.seedLimit (P1_7_4.dotQ (pC_h0H_234_24.cutWeight 0 i.val) (pC_h0H_234_24.history i.val)) ≤ pC_h0H_234_24.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_h0H_234_24.degreeRate i.val : ℚ) ∧
      min pC_h0H_234_24.seedLimit (P1_7_4.dotQ (pC_h0H_234_24.cutWeight 0 i.val) (pC_h0H_234_24.history i.val)) ≤ (pC_h0H_234_24.degreeRate i.val : ℚ) := by
    rw [pC_h0H_234_24_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 0) (pC_h0H_234_24.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 1) (pC_h0H_234_24.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 2) (pC_h0H_234_24.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 3) (pC_h0H_234_24.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 4) (pC_h0H_234_24.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 5) (pC_h0H_234_24.heightRate 5) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 6) (pC_h0H_234_24.heightRate 6) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 7) (pC_h0H_234_24.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 8) (pC_h0H_234_24.heightRate 8) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 9) (pC_h0H_234_24.heightRate 9) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 10) (pC_h0H_234_24.heightRate 10) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 11) (pC_h0H_234_24.heightRate 11) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 12) (pC_h0H_234_24.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 13) (pC_h0H_234_24.heightRate 13) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 14) (pC_h0H_234_24.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 15) (pC_h0H_234_24.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 16) (pC_h0H_234_24.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 17) (pC_h0H_234_24.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 18) (pC_h0H_234_24.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 19) (pC_h0H_234_24.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_24.degreeRate 20) (pC_h0H_234_24.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_h0H_234_24_valid : pC_h0H_234_24.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_h0H_234_24_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_h0H_234_24_seedLimit_eq]; decide +kernel
  rate_spec := pC_h0H_234_24_rate_spec
  pointwise := pC_h0H_234_24_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_h0H_234_24_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_h0H_234_24

section Prof_pC_h0H_234_26
def pC_h0H_234_26 : Profile where
  helperShape := ![⟨325, 453, 98, 4280⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 5750⟩, ⟨1200, 1673, 368, 11460⟩, ⟨2387, 3322, 747, 25010⟩]
  historyTable := [
    ![13403, 157778, 734613, 3812477],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3439, 35173, 280175, 1260528],
    ![2373, 24074, 227040, 1115136],
    ![1372, 14005, 128159, 636273],
    ![1372, 14005, 128159, 636273],
    ![1301, 14005, 121916, 636273],
    ![966, 10454, 105965, 468371],
    ![523, 10050, 105154, 468371],
    ![523, 6115, 61991, 249376],
    ![523, 6115, 61991, 249376],
    ![523, 5551, 52734, 208041],
    ![443, 5551, 52734, 208041],
    ![292, 5551, 52734, 208041],
    ![292, 3869, 38249, 149131],
    ![292, 3869, 38249, 149131],
    ![292, 3869, 38249, 149131],
    ![292, 3869, 37804, 149131],
    ![292, 3869, 37804, 149131],
    ![292, (15147533 / 4205 : ℚ), (12331264 / 351 : ℚ), (7390455 / 59 : ℚ)]
  ]
  degreeRates := [248238978, 180170634, 144666420, 82895837, 62386286, 71257366, 71257366, 78051073, 63707950, 57805502, 76981077, 73572686, 74826491, 86103977, 60989043, 89883988, 92878820, 91675196, 133843422, 136515549, 198447911]
  heightRates := [1462248, 2109004, 2666847, 4808614, 6450314, 5624527, 5624527, 5118987, 6314885, 6977133, 5192863, 5440566, 5341621, 4618172, 6603198, 4419884, 4268907, 4329585, 2904069, 2845501, 1888670]
  retainedCredit := ![105340120117020, 1654246749124, 305931345309, 6506069248]
  lossCap := 150778135176133350
  prefixCap := 152412995136990137
  degCap := 292
  widCap := 3602

private def pC_h0H_234_26_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![11500, 1088, 314, 0],
  ![11500, 1088, 314, 0],
  ![11500, 1305, 368, 0],
  ![11500, 1305, 368, 0],
  ![11500, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 7830, 2208, 0],
  ![75030, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_h0H_234_26_seedTab (i : ℕ) : Mass := pC_h0H_234_26_seedTabList.getD i (fun _ => 0)
private theorem pC_h0H_234_26_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h0H_234_26.cutWeight 0) i k = pC_h0H_234_26_seedTab i k :=
  running_eq_table 21 (pC_h0H_234_26.cutWeight 0) pC_h0H_234_26_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h0H_234_26_seedLimit_eq : pC_h0H_234_26.seedLimit = 591928136 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_h0H_234_26.cutWeight 0) pC_h0H_234_26.history pC_h0H_234_26_seedTab pC_h0H_234_26_seedRun]
  decide +kernel

private def pC_h0H_234_26_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 11500, 1402],
  ![0, 0, 11500, 1402],
  ![0, 0, 11500, 1673],
  ![0, 0, 11500, 1673],
  ![0, 0, 11500, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 10038],
  ![0, 0, 75030, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_h0H_234_26_pointTab (i : ℕ) : Mass := pC_h0H_234_26_pointTabList.getD i (fun _ => 0)
private theorem pC_h0H_234_26_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h0H_234_26.cutWeight 2) i k = pC_h0H_234_26_pointTab i k :=
  running_eq_table 21 (pC_h0H_234_26.cutWeight 2) pC_h0H_234_26_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h0H_234_26_pointLimit_eq : pC_h0H_234_26.pointLimit = 428216916786 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_h0H_234_26.cutWeight 2) (fun _ => pC_h0H_234_26.initialMass) pC_h0H_234_26_pointTab pC_h0H_234_26_pointRun]
  decide +kernel

private def pC_h0H_234_26_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1761007309932, 112647646248, 29788677360, 175469760],
  ![1761007309932, 112647646248, 29788677360, 253080480],
  ![1761007309932, 112647646248, 29788677360, 418694979],
  ![1761007309932, 112647646248, 29788677360, 754952398],
  ![1761007309932, 112647646248, 29788677360, 1012699298],
  ![1761007309932, 142210074708, 29788677360, 1766101478],
  ![1761007309932, 142210074708, 29788677360, 1766101478],
  ![1761007309932, 160520241285, 29788677360, 1883787216],
  ![1761007309932, 160520241285, 29788677360, 2323877680],
  ![1761007309932, 160520241285, 29788677360, 2567584944],
  ![2266091963649, 353782919101, 56658072672, 3821947168],
  ![2266091963649, 353782919101, 56658072672, 4004256576],
  ![3079783543069, 415152920249, 56658072672, 4004256576],
  ![6300916828906, 559666331391, 64319670819, 4004256576],
  ![6300916828906, 559666331391, 64319670819, 4932588906],
  ![6300916828906, 671801899920, 132309230336, 6506069248],
  ![6300916828906, 709453085794, 138760957080, 6506069248],
  ![6300916828906, 709453085794, 138760957080, 6506069248],
  ![9203073696720, 1247677778700, 295526275776, 6506069248],
  ![10242761641470, 1268080556055, 305931345309, 6506069248],
  ![105340120117020, 1654246749124, 305931345309, 6506069248]
]
private def pC_h0H_234_26_chTab (i : ℕ) : Mass := pC_h0H_234_26_chTabList.getD i (fun _ => 0)
private theorem pC_h0H_234_26_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_h0H_234_26.chargedWeight i k = pC_h0H_234_26_chTab i k :=
  running_eq_table 21 pC_h0H_234_26.chargedWeight pC_h0H_234_26_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_h0H_234_26_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157778, 734613, [(157778, 112647646248), (117070, 0), (56676, 0), (35173, 0), (24074, 0), (14005, 29562428460), (14005, 0), (14005, 18310166577), (10454, 0), (10050, 0), (6115, 193262677816), (6115, 0), (5551, 61370001148), (5551, 144513411142), (5551, 0), (3869, 112135568529), (3869, 37651185874), (3869, 0), (3869, 538224692906), (3869, 20402777355), ((15147533 / 4205 : ℚ), 386166193069)], [(734613, 29788677360), (576240, 0), (570068, 0), (280175, 0), (227040, 0), (128159, 0), (128159, 0), (121916, 0), (105965, 0), (105154, 0), (61991, 26869395312), (61991, 0), (52734, 0), (52734, 7661598147), (52734, 0), (38249, 67989559517), (38249, 6451726744), (38249, 0), (37804, 156765318696), (37804, 10405069533), ((12331264 / 351 : ℚ), 0)]⟩
private def pC_h0H_234_26_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_h0H_234_26_rest : List Research6970.ExactRank.Vertex := [
  ⟨158373, (789538999005282703 / 57845495365632 : ℚ), 112647646248⟩,
  ⟨164545, (1146561396401963407 / 57845495365632 : ℚ), 112647646248⟩,
  ⟨454438, 151663, (122599593935218210609 / 520222005 : ℚ)⟩,
  ⟨507573, 151663, (144114936708988204849 / 520222005 : ℚ)⟩,
  ⟨606454, (3844948108482594625 / 25307404222464 : ℚ), 353782919101⟩,
  ⟨612697, 152227, (186453211677001578289 / 520222005 : ℚ)⟩,
  ⟨628648, 152227, (192912066153041950513 / 520222005 : ℚ)⟩,
  ⟨629459, 152227, (193240455030232643377 / 520222005 : ℚ)⟩,
  ⟨672622, 152227, (210717950845500061489 / 520222005 : ℚ)⟩,
  ⟨681879, 152227, (214466281099697649457 / 520222005 : ℚ)⟩,
  ⟨696364, 152227, (220331525102295906097 / 520222005 : ℚ)⟩,
  ⟨696809, 152227, (220511713820359849777 / 520222005 : ℚ)⟩,
  ⟨(245517899 / 351 : ℚ), 152227, (664781203234264901011 / 1560666015 : ℚ)⟩,
  ⟨734613, 152227, (235819251567976314673 / 520222005 : ℚ)⟩
]
private theorem pC_h0H_234_26_pointwise : pC_h0H_234_26.Pointwise :=
  pointwise_of_checked pC_h0H_234_26 pC_h0H_234_26_chTab pC_h0H_234_26_chRun pC_h0H_234_26_frame pC_h0H_234_26_v0 pC_h0H_234_26_rest 92358604619283963
    (by decide +kernel) (by decide +kernel) (by rw [pC_h0H_234_26_seedLimit_eq]; decide +kernel)

private theorem pC_h0H_234_26_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_h0H_234_26.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_h0H_234_26.movingShape j) (WideData.reserve j) true k) ≤
      pC_h0H_234_26.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))

private theorem pC_h0H_234_26_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_h0H_234_26.degreeRate i.val) (pC_h0H_234_26.heightRate i.val) ∧
    min pC_h0H_234_26.seedLimit (P1_7_4.dotQ (pC_h0H_234_26.cutWeight 0 i.val) (pC_h0H_234_26.history i.val)) ≤ pC_h0H_234_26.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_h0H_234_26.degreeRate i.val : ℚ) ∧
      min pC_h0H_234_26.seedLimit (P1_7_4.dotQ (pC_h0H_234_26.cutWeight 0 i.val) (pC_h0H_234_26.history i.val)) ≤ (pC_h0H_234_26.degreeRate i.val : ℚ) := by
    rw [pC_h0H_234_26_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 0) (pC_h0H_234_26.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 1) (pC_h0H_234_26.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 2) (pC_h0H_234_26.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 3) (pC_h0H_234_26.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 4) (pC_h0H_234_26.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 5) (pC_h0H_234_26.heightRate 5) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 6) (pC_h0H_234_26.heightRate 6) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 7) (pC_h0H_234_26.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 8) (pC_h0H_234_26.heightRate 8) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 9) (pC_h0H_234_26.heightRate 9) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 10) (pC_h0H_234_26.heightRate 10) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 11) (pC_h0H_234_26.heightRate 11) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 12) (pC_h0H_234_26.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 13) (pC_h0H_234_26.heightRate 13) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 14) (pC_h0H_234_26.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 15) (pC_h0H_234_26.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 16) (pC_h0H_234_26.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 17) (pC_h0H_234_26.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 18) (pC_h0H_234_26.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 19) (pC_h0H_234_26.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0H_234_26.degreeRate 20) (pC_h0H_234_26.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_h0H_234_26_valid : pC_h0H_234_26.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_h0H_234_26_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_h0H_234_26_seedLimit_eq]; decide +kernel
  rate_spec := pC_h0H_234_26_rate_spec
  pointwise := pC_h0H_234_26_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_h0H_234_26_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_h0H_234_26

section Prof_pC_h0_3700_234_26
def pC_h0_3700_234_26 : Profile where
  helperShape := ![⟨325, 453, 98, 3700⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 5750⟩, ⟨1200, 1673, 368, 11460⟩, ⟨2387, 3322, 747, 25010⟩]
  historyTable := [
    ![13403, 157006, 730560, 3759981],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3439, 35173, 280175, 1260528],
    ![2373, 24074, 227040, 1115136],
    ![1372, 14005, 128159, 636273],
    ![1372, 14005, 128159, 636273],
    ![1301, 14005, 121916, 636273],
    ![966, 10454, 105965, 468371],
    ![523, 10050, 105154, 468371],
    ![523, 6115, 61991, 249376],
    ![523, 6115, 61991, 249376],
    ![523, 5551, 52734, 208041],
    ![443, 5551, 52734, 208041],
    ![292, 5551, 52734, 208041],
    ![292, 3869, 38249, 149131],
    ![292, 3869, 38249, 149131],
    ![292, 3869, 38249, 149131],
    ![292, 3869, 37804, 149131],
    ![292, 3869, 37804, 149131],
    ![292, (15147533 / 4205 : ℚ), (12331264 / 351 : ℚ), (7390455 / 59 : ℚ)]
  ]
  degreeRates := [247434554, 180170634, 144666420, 82895837, 62386286, 71257366, 71257366, 78051073, 63707950, 57805502, 76981077, 73572686, 74826491, 86103977, 60989043, 89883988, 92878820, 91675196, 133843422, 136515549, 198447911]
  heightRates := [1468860, 2109004, 2666847, 4808614, 6450314, 5624527, 5624527, 5118987, 6314885, 6977133, 5192863, 5440566, 5341621, 4618172, 6603198, 4419884, 4268907, 4329585, 2904069, 2845501, 1888670]
  retainedCredit := ![105340120117020, 1654246749124, 305931345309, 6506069248]
  lossCap := 149890992006101866
  prefixCap := 151517213535360847
  degCap := 292
  widCap := 3602

private def pC_h0_3700_234_26_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![7094, 544, 157, 0],
  ![11500, 1088, 314, 0],
  ![11500, 1088, 314, 0],
  ![11500, 1305, 368, 0],
  ![11500, 1305, 368, 0],
  ![11500, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 7830, 2208, 0],
  ![75030, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_h0_3700_234_26_seedTab (i : ℕ) : Mass := pC_h0_3700_234_26_seedTabList.getD i (fun _ => 0)
private theorem pC_h0_3700_234_26_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h0_3700_234_26.cutWeight 0) i k = pC_h0_3700_234_26_seedTab i k :=
  running_eq_table 21 (pC_h0_3700_234_26.cutWeight 0) pC_h0_3700_234_26_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h0_3700_234_26_seedLimit_eq : pC_h0_3700_234_26.seedLimit = 591123712 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_h0_3700_234_26.cutWeight 0) pC_h0_3700_234_26.history pC_h0_3700_234_26_seedTab pC_h0_3700_234_26_seedRun]
  decide +kernel

private def pC_h0_3700_234_26_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 7094, 701],
  ![0, 0, 11500, 1402],
  ![0, 0, 11500, 1402],
  ![0, 0, 11500, 1673],
  ![0, 0, 11500, 1673],
  ![0, 0, 11500, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 10038],
  ![0, 0, 75030, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_h0_3700_234_26_pointTab (i : ℕ) : Mass := pC_h0_3700_234_26_pointTabList.getD i (fun _ => 0)
private theorem pC_h0_3700_234_26_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_h0_3700_234_26.cutWeight 2) i k = pC_h0_3700_234_26_pointTab i k :=
  running_eq_table 21 (pC_h0_3700_234_26.cutWeight 2) pC_h0_3700_234_26_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_h0_3700_234_26_pointLimit_eq : pC_h0_3700_234_26.pointLimit = 425538548478 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_h0_3700_234_26.cutWeight 2) (fun _ => pC_h0_3700_234_26.initialMass) pC_h0_3700_234_26_pointTab pC_h0_3700_234_26_pointRun]
  decide +kernel

private def pC_h0_3700_234_26_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1755300726076, 112363129088, 29692146480, 176263200],
  ![1755300726076, 112363129088, 29692146480, 253080480],
  ![1755300726076, 112363129088, 29692146480, 418694979],
  ![1755300726076, 112363129088, 29692146480, 754952398],
  ![1755300726076, 112363129088, 29692146480, 1012699298],
  ![1755300726076, 142210074708, 29692146480, 1766101478],
  ![1755300726076, 142210074708, 29692146480, 1766101478],
  ![1755300726076, 160520241285, 29692146480, 1883787216],
  ![1755300726076, 160520241285, 29692146480, 2323877680],
  ![1755300726076, 160520241285, 29692146480, 2567584944],
  ![2266091963649, 353782919101, 56658072672, 3821947168],
  ![2266091963649, 353782919101, 56658072672, 4004256576],
  ![3079783543069, 415152920249, 56658072672, 4004256576],
  ![6300916828906, 559666331391, 64319670819, 4004256576],
  ![6300916828906, 559666331391, 64319670819, 4932588906],
  ![6300916828906, 671801899920, 132309230336, 6506069248],
  ![6300916828906, 709453085794, 138760957080, 6506069248],
  ![6300916828906, 709453085794, 138760957080, 6506069248],
  ![9203073696720, 1247677778700, 295526275776, 6506069248],
  ![10242761641470, 1268080556055, 305931345309, 6506069248],
  ![105340120117020, 1654246749124, 305931345309, 6506069248]
]
private def pC_h0_3700_234_26_chTab (i : ℕ) : Mass := pC_h0_3700_234_26_chTabList.getD i (fun _ => 0)
private theorem pC_h0_3700_234_26_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_h0_3700_234_26.chargedWeight i k = pC_h0_3700_234_26_chTab i k :=
  running_eq_table 21 pC_h0_3700_234_26.chargedWeight pC_h0_3700_234_26_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_h0_3700_234_26_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157006, 730560, [(157006, 112363129088), (117070, 0), (56676, 0), (35173, 0), (24074, 0), (14005, 29846945620), (14005, 0), (14005, 18310166577), (10454, 0), (10050, 0), (6115, 193262677816), (6115, 0), (5551, 61370001148), (5551, 144513411142), (5551, 0), (3869, 112135568529), (3869, 37651185874), (3869, 0), (3869, 538224692906), (3869, 20402777355), ((15147533 / 4205 : ℚ), 386166193069)], [(730560, 29692146480), (576240, 0), (570068, 0), (280175, 0), (227040, 0), (128159, 0), (128159, 0), (121916, 0), (105965, 0), (105154, 0), (61991, 26965926192), (61991, 0), (52734, 0), (52734, 7661598147), (52734, 0), (38249, 67989559517), (38249, 6451726744), (38249, 0), (37804, 156765318696), (37804, 10405069533), ((12331264 / 351 : ℚ), 0)]⟩
private def pC_h0_3700_234_26_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_h0_3700_234_26_rest : List Research6970.ExactRank.Vertex := [
  ⟨154320, (4033650531450739249 / 404918467559424 : ℚ), 112363129088⟩,
  ⟨160492, (6532807313227504177 / 404918467559424 : ℚ), 112363129088⟩,
  ⟨450385, 150891, (24254211288631148093 / 104044401 : ℚ)⟩,
  ⟨503520, 150891, (28557279843385146941 / 104044401 : ℚ)⟩,
  ⟨602401, 150891, (182825142207669139249 / 520222005 : ℚ)⟩,
  ⟨608644, 151455, (37024934836987821629 / 104044401 : ℚ)⟩,
  ⟨624595, 151455, (191583528660979480369 / 520222005 : ℚ)⟩,
  ⟨625406, 151455, (191911917538170173233 / 520222005 : ℚ)⟩,
  ⟨668569, 151455, (41877882670687518269 / 104044401 : ℚ)⟩,
  ⟨677826, 151455, (213137743607635179313 / 520222005 : ℚ)⟩,
  ⟨692311, 151455, (219002987610233435953 / 520222005 : ℚ)⟩,
  ⟨692756, 151455, (219183176328297379633 / 520222005 : ℚ)⟩,
  ⟨(244095296 / 351 : ℚ), 151455, (660795590758077490579 / 1560666015 : ℚ)⟩,
  ⟨730560, 151455, (234490714075913844529 / 520222005 : ℚ)⟩
]
private theorem pC_h0_3700_234_26_pointwise : pC_h0_3700_234_26.Pointwise :=
  pointwise_of_checked pC_h0_3700_234_26 pC_h0_3700_234_26_chTab pC_h0_3700_234_26_chRun pC_h0_3700_234_26_frame pC_h0_3700_234_26_v0 pC_h0_3700_234_26_rest 91553603681130823
    (by decide +kernel) (by decide +kernel) (by rw [pC_h0_3700_234_26_seedLimit_eq]; decide +kernel)

private theorem pC_h0_3700_234_26_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_h0_3700_234_26.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_h0_3700_234_26.movingShape j) (WideData.reserve j) true k) ≤
      pC_h0_3700_234_26.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))

private theorem pC_h0_3700_234_26_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_h0_3700_234_26.degreeRate i.val) (pC_h0_3700_234_26.heightRate i.val) ∧
    min pC_h0_3700_234_26.seedLimit (P1_7_4.dotQ (pC_h0_3700_234_26.cutWeight 0 i.val) (pC_h0_3700_234_26.history i.val)) ≤ pC_h0_3700_234_26.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_h0_3700_234_26.degreeRate i.val : ℚ) ∧
      min pC_h0_3700_234_26.seedLimit (P1_7_4.dotQ (pC_h0_3700_234_26.cutWeight 0 i.val) (pC_h0_3700_234_26.history i.val)) ≤ (pC_h0_3700_234_26.degreeRate i.val : ℚ) := by
    rw [pC_h0_3700_234_26_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 0) (pC_h0_3700_234_26.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 1) (pC_h0_3700_234_26.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 2) (pC_h0_3700_234_26.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 3) (pC_h0_3700_234_26.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 4) (pC_h0_3700_234_26.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 5) (pC_h0_3700_234_26.heightRate 5) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 6) (pC_h0_3700_234_26.heightRate 6) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 7) (pC_h0_3700_234_26.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 8) (pC_h0_3700_234_26.heightRate 8) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 9) (pC_h0_3700_234_26.heightRate 9) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 10) (pC_h0_3700_234_26.heightRate 10) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 11) (pC_h0_3700_234_26.heightRate 11) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 12) (pC_h0_3700_234_26.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 13) (pC_h0_3700_234_26.heightRate 13) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 14) (pC_h0_3700_234_26.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 15) (pC_h0_3700_234_26.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 16) (pC_h0_3700_234_26.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 17) (pC_h0_3700_234_26.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 18) (pC_h0_3700_234_26.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 19) (pC_h0_3700_234_26.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_h0_3700_234_26.degreeRate 20) (pC_h0_3700_234_26.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_h0_3700_234_26_valid : pC_h0_3700_234_26.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_h0_3700_234_26_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_h0_3700_234_26_seedLimit_eq]; decide +kernel
  rate_spec := pC_h0_3700_234_26_rate_spec
  pointwise := pC_h0_3700_234_26_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_h0_3700_234_26_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_h0_3700_234_26

section Prof_pC_kH0_h14H
def pC_kH0_h14H : Profile where
  helperShape := ![⟨384, 532, 120, 5450⟩, ⟨384, 532, 120, 5040⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 28840⟩]
  historyTable := [
    ![14093, 168442, 780671, 4130717],
    ![8851, 98070, 576240, 2941225],
    ![4232, 47547, 477638, 2376360],
    ![3439, 44713, 356493, 2021010],
    ![2373, 30596, 227040, 1216908],
    ![1372, 17828, 155971, 882443],
    ![1372, 17828, 155971, 882443],
    ![1301, 17828, 152595, 882443],
    ![966, 12438, 107243, 668143],
    ![523, 11117, 107243, 668143],
    ![523, 7578, 76670, 325715],
    ![523, 7578, 76670, 325715],
    ![523, 6871, 61159, 275255],
    ![443, 6871, 61159, 275255],
    ![292, 6871, 61159, 275255],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4118, 39000, 162996],
    ![292, 4118, 39000, 162996],
    ![292, (32679241 / 8410 : ℚ), (519089076 / 14161 : ℚ), (2011243920 / 14641 : ℚ)]
  ]
  degreeRates := [234107344, 154162680, 139869542, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 71799878, 102486748, 99509434, 99509434, 149001924, 144474390, 200750896]
  heightRates := [1578401, 2496935, 2771987, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5581423, 3848569, 3974190, 3974190, 2582714, 2671056, 1860907]
  retainedCredit := ![106562590614720, 1647072596204, 328996248192, 5985836496]
  lossCap := 157522218351140645
  prefixCap := 159255255282109642
  degCap := 292
  widCap := 3885

private def pC_kH0_h14H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5040, 412, 120, 0],
  ![5040, 412, 120, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![18438, 1305, 368, 0],
  ![34984, 2610, 736, 0],
  ![34984, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![104952, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_kH0_h14H_seedTab (i : ℕ) : Mass := pC_kH0_h14H_seedTabList.getD i (fun _ => 0)
private theorem pC_kH0_h14H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_kH0_h14H.cutWeight 0) i k = pC_kH0_h14H_seedTab i k :=
  running_eq_table 21 (pC_kH0_h14H.cutWeight 0) pC_kH0_h14H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_kH0_h14H_seedLimit_eq : pC_kH0_h14H.seedLimit = 614520380 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_kH0_h14H.cutWeight 0) pC_kH0_h14H.history pC_kH0_h14H_seedTab pC_kH0_h14H_seedRun]
  decide +kernel

private def pC_kH0_h14H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5040, 532],
  ![0, 0, 5040, 532],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 18438, 1673],
  ![0, 0, 34984, 3346],
  ![0, 0, 34984, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 104952, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_kH0_h14H_pointTab (i : ℕ) : Mass := pC_kH0_h14H_pointTabList.getD i (fun _ => 0)
private theorem pC_kH0_h14H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_kH0_h14H.cutWeight 2) i k = pC_kH0_h14H_pointTab i k :=
  running_eq_table 21 (pC_kH0_h14H.cutWeight 2) pC_kH0_h14H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_kH0_h14H_pointLimit_eq : pC_kH0_h14H.pointLimit = 455859917466 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_kH0_h14H.cutWeight 2) (fun _ => pC_kH0_h14H.initialMass) pC_kH0_h14H_pointTab pC_kH0_h14H_pointRun]
  decide +kernel

private def pC_kH0_h14H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1179901013760, 104407366768, 28092881280, 189408120],
  ![1179901013760, 104407366768, 28092881280, 299632200],
  ![1289457307698, 104407366768, 28092881280, 435201959],
  ![1289457307698, 104407366768, 28092881280, 550701207],
  ![1289457307698, 104407366768, 28092881280, 846765213],
  ![1727063379972, 179887463616, 29411969916, 1327933632],
  ![1727063379972, 179887463616, 29411969916, 1327933632],
  ![1787290439264, 200889092156, 37601353856, 1421073584],
  ![1787290439264, 200889092156, 37601353856, 2030735872],
  ![1787290439264, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 4169322981],
  ![7170792784064, 804257500352, 150860493056, 5665093568],
  ![7170792784064, 804257500352, 150860493056, 5937439860],
  ![7170792784064, 804257500352, 150860493056, 5937439860],
  ![15638049927648, 1437746064648, 328996248192, 5937439860],
  ![15638049927648, 1437746064648, 328996248192, 5985836496],
  ![106562590614720, 1647072596204, 328996248192, 5985836496]
]
private def pC_kH0_h14H_chTab (i : ℕ) : Mass := pC_kH0_h14H_chTabList.getD i (fun _ => 0)
private theorem pC_kH0_h14H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_kH0_h14H.chargedWeight i k = pC_kH0_h14H_chTab i k :=
  running_eq_table 21 pC_kH0_h14H.chargedWeight pC_kH0_h14H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_kH0_h14H_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 168442, 780671, [(168442, 104407366768), (98070, 0), (47547, 0), (44713, 0), (30596, 0), (17828, 75480096848), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (4159, 255294221974), (4159, 0), (4159, 0), (4118, 633488564296), (4118, 0), ((32679241 / 8410 : ℚ), 209326531556)], [(780671, 28092881280), (576240, 0), (477638, 0), (356493, 0), (227040, 0), (155971, 1319088636), (155971, 0), (152595, 8189383940), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (40996, 79300543412), (40996, 0), (40996, 0), (39000, 178135755136), (39000, 0), ((519089076 / 14161 : ℚ), 0)]⟩
private def pC_kH0_h14H_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_kH0_h14H_rest : List Research6970.ExactRank.Vertex := [
  ⟨204431, (28463282484734886913 / 404918467559424 : ℚ), 104407366768⟩,
  ⟨303033, 150614, (12343534565370691133 / 104044401 : ℚ)⟩,
  ⟨424178, 160864, (21324221257371156029 / 104044401 : ℚ)⟩,
  ⟨553631, 160864, (159039016667825895217 / 520222005 : ℚ)⟩,
  ⟨624700, 160864, (187816167238806599473 / 520222005 : ℚ)⟩,
  ⟨628076, 160864, (189183171985287214897 / 520222005 : ℚ)⟩,
  ⟨673428, 161571, (207260756969477699377 / 520222005 : ℚ)⟩,
  ⟨704001, 161571, (219640329278171969329 / 520222005 : ℚ)⟩,
  ⟨719512, 161571, (225921019628486194993 / 520222005 : ℚ)⟩,
  ⟨739675, 161571, (46817078137977372221 / 104044401 : ℚ)⟩,
  ⟨741671, 161571, (234893607951135471409 / 520222005 : ℚ)⟩,
  ⟨(10535992955 / 14161 : ℚ), 161571, (95421931296014947390475 / 210481823223 : ℚ)⟩,
  ⟨780671, 161571, (250685428185953007409 / 520222005 : ℚ)⟩
]
private theorem pC_kH0_h14H_pointwise : pC_kH0_h14H.Pointwise :=
  pointwise_of_checked pC_kH0_h14H pC_kH0_h14H_chTab pC_kH0_h14H_chRun pC_kH0_h14H_frame pC_kH0_h14H_v0 pC_kH0_h14H_rest 104250959613175797
    (by decide +kernel) (by decide +kernel) (by rw [pC_kH0_h14H_seedLimit_eq]; decide +kernel)

private theorem pC_kH0_h14H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_kH0_h14H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_kH0_h14H.movingShape j) (WideData.reserve j) true k) ≤
      pC_kH0_h14H.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 64 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))

private theorem pC_kH0_h14H_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_kH0_h14H.degreeRate i.val) (pC_kH0_h14H.heightRate i.val) ∧
    min pC_kH0_h14H.seedLimit (P1_7_4.dotQ (pC_kH0_h14H.cutWeight 0 i.val) (pC_kH0_h14H.history i.val)) ≤ pC_kH0_h14H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_kH0_h14H.degreeRate i.val : ℚ) ∧
      min pC_kH0_h14H.seedLimit (P1_7_4.dotQ (pC_kH0_h14H.cutWeight 0 i.val) (pC_kH0_h14H.history i.val)) ≤ (pC_kH0_h14H.degreeRate i.val : ℚ) := by
    rw [pC_kH0_h14H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 0) (pC_kH0_h14H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 1) (pC_kH0_h14H.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 2) (pC_kH0_h14H.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 3) (pC_kH0_h14H.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 4) (pC_kH0_h14H.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 5) (pC_kH0_h14H.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 6) (pC_kH0_h14H.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 7) (pC_kH0_h14H.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 8) (pC_kH0_h14H.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 9) (pC_kH0_h14H.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 10) (pC_kH0_h14H.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 11) (pC_kH0_h14H.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 12) (pC_kH0_h14H.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 13) (pC_kH0_h14H.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 14) (pC_kH0_h14H.heightRate 14) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 15) (pC_kH0_h14H.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 16) (pC_kH0_h14H.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 17) (pC_kH0_h14H.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 18) (pC_kH0_h14H.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 19) (pC_kH0_h14H.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH0_h14H.degreeRate 20) (pC_kH0_h14H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_kH0_h14H_valid : pC_kH0_h14H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_kH0_h14H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_kH0_h14H_seedLimit_eq]; decide +kernel
  rate_spec := pC_kH0_h14H_rate_spec
  pointwise := pC_kH0_h14H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_kH0_h14H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_kH0_h14H

section Prof_pC_kH1_h24H
def pC_kH1_h24H : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨506, 701, 157, 6600⟩, ⟨506, 701, 157, 6600⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 28840⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![11626, 128364, 577754, 2941225],
    ![5558, 62234, 577754, 2941225],
    ![3439, 37511, 298875, 1446867],
    ![2373, 25672, 227040, 1115136],
    ![1372, 14941, 130724, 636273],
    ![1372, 14941, 130724, 636273],
    ![1301, 14941, 129433, 636273],
    ![966, 12438, 107243, 636273],
    ![523, 11117, 107243, 636273],
    ![523, 7578, 76670, 325715],
    ![523, 7578, 76670, 325715],
    ![523, 6871, 61159, 275255],
    ![443, 6871, 61159, 275255],
    ![292, 6871, 61159, 275255],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4118, 39000, 162996],
    ![292, 4118, 39000, 162996],
    ![292, (32679241 / 8410 : ℚ), (519089076 / 14161 : ℚ), (2011243920 / 14641 : ℚ)]
  ]
  degreeRates := [298102950, 237268994, 161245474, 90026759, 65272648, 75413544, 75413544, 89886441, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 71799878, 102486748, 99509434, 99509434, 149001924, 144474390, 200750896]
  heightRates := [1199677, 1552414, 2379209, 4412686, 6154554, 5301090, 5301090, 4419760, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5581423, 3848569, 3974190, 3974190, 2582714, 2671056, 1860907]
  retainedCredit := ![106562590614720, 1647072596204, 328996248192, 5985836496]
  lossCap := 162194382897777672
  prefixCap := 163898637994502333
  degCap := 292
  widCap := 3885

private def pC_kH1_h24H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6600, 544, 157, 0],
  ![6600, 544, 157, 0],
  ![6600, 544, 157, 0],
  ![6600, 544, 157, 0],
  ![6600, 544, 157, 0],
  ![13200, 1088, 314, 0],
  ![13200, 1088, 314, 0],
  ![17492, 1305, 368, 0],
  ![17492, 1305, 368, 0],
  ![17492, 1305, 368, 0],
  ![34984, 2610, 736, 0],
  ![34984, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![104952, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_kH1_h24H_seedTab (i : ℕ) : Mass := pC_kH1_h24H_seedTabList.getD i (fun _ => 0)
private theorem pC_kH1_h24H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_kH1_h24H.cutWeight 0) i k = pC_kH1_h24H_seedTab i k :=
  running_eq_table 21 (pC_kH1_h24H.cutWeight 0) pC_kH1_h24H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_kH1_h24H_seedLimit_eq : pC_kH1_h24H.seedLimit = 631955496 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_kH1_h24H.cutWeight 0) pC_kH1_h24H.history pC_kH1_h24H_seedTab pC_kH1_h24H_seedRun]
  decide +kernel

private def pC_kH1_h24H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6600, 701],
  ![0, 0, 6600, 701],
  ![0, 0, 6600, 701],
  ![0, 0, 6600, 701],
  ![0, 0, 6600, 701],
  ![0, 0, 13200, 1402],
  ![0, 0, 13200, 1402],
  ![0, 0, 17492, 1673],
  ![0, 0, 17492, 1673],
  ![0, 0, 17492, 1673],
  ![0, 0, 34984, 3346],
  ![0, 0, 34984, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 104952, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_kH1_h24H_pointTab (i : ℕ) : Mass := pC_kH1_h24H_pointTabList.getD i (fun _ => 0)
private theorem pC_kH1_h24H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_kH1_h24H.cutWeight 2) i k = pC_kH1_h24H_pointTab i k :=
  running_eq_table 21 (pC_kH1_h24H.cutWeight 2) pC_kH1_h24H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_kH1_h24H_pointLimit_eq : pC_kH1_h24H.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_kH1_h24H.cutWeight 2) (fun _ => pC_kH1_h24H.initialMass) pC_kH1_h24H_pointTab pC_kH1_h24H_pointRun]
  decide +kernel

private def pC_kH1_h24H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1967479470000, 170085873000, 46802163150, 188349289],
  ![1967479470000, 170085873000, 46802163150, 243728998],
  ![1967479470000, 170085873000, 46802163150, 373535813],
  ![1967479470000, 170085873000, 46802163150, 692791702],
  ![1967479470000, 170085873000, 46802163150, 966264978],
  ![1967479470000, 170085873000, 46802163150, 1664542260],
  ![1967479470000, 170085873000, 46802163150, 1664542260],
  ![1967479470000, 194612247425, 46802163150, 1664542260],
  ![1967479470000, 194612247425, 46802163150, 2030735872],
  ![1967479470000, 194612247425, 46802163150, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 4169322981],
  ![7170792784064, 804257500352, 150860493056, 5665093568],
  ![7170792784064, 804257500352, 150860493056, 5937439860],
  ![7170792784064, 804257500352, 150860493056, 5937439860],
  ![15638049927648, 1437746064648, 328996248192, 5937439860],
  ![15638049927648, 1437746064648, 328996248192, 5985836496],
  ![106562590614720, 1647072596204, 328996248192, 5985836496]
]
private def pC_kH1_h24H_chTab (i : ℕ) : Mass := pC_kH1_h24H_chTabList.getD i (fun _ => 0)
private theorem pC_kH1_h24H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_kH1_h24H.chargedWeight i k = pC_kH1_h24H_chTab i k :=
  running_eq_table 21 pC_kH1_h24H.chargedWeight pC_kH1_h24H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_kH1_h24H_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 170085873000), (128364, 0), (62234, 0), (37511, 0), (25672, 0), (14941, 0), (14941, 0), (14941, 24526374425), (12438, 0), (11117, 0), (7578, 198520737703), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (4159, 255294221974), (4159, 0), (4159, 0), (4118, 633488564296), (4118, 0), ((32679241 / 8410 : ℚ), 209326531556)], [(767142, 46802163150), (577754, 0), (577754, 0), (298875, 0), (227040, 0), (130724, 0), (130724, 0), (129433, 0), (107243, 0), (107243, 0), (76670, 22753025202), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (40996, 79300543412), (40996, 0), (40996, 0), (39000, 178135755136), (39000, 0), ((519089076 / 14161 : ℚ), 0)]⟩
private def pC_kH1_h24H_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_kH1_h24H_rest : List Research6970.ExactRank.Vertex := [
  ⟨189388, 0, (76687103654057801521 / 520222005 : ℚ)⟩,
  ⟨468267, 156396, (126282732316138731313 / 520222005 : ℚ)⟩,
  ⟨540102, 156396, (155370050433269954353 / 520222005 : ℚ)⟩,
  ⟨636418, 156396, (194370177554723436337 / 520222005 : ℚ)⟩,
  ⟨637709, 156396, (194892927296342652721 / 520222005 : ℚ)⟩,
  ⟨659899, 156396, (203878068091486271281 / 520222005 : ℚ)⟩,
  ⟨690472, 157103, (43194272608723205693 / 104044401 : ℚ)⟩,
  ⟨705983, 157103, (222252053393930254129 / 520222005 : ℚ)⟩,
  ⟨726146, 157103, (230416424455330920241 / 520222005 : ℚ)⟩,
  ⟨728142, 157103, (46244928343315906109 / 104044401 : ℚ)⟩,
  ⟨(10344408786 / 14161 : ℚ), 157103, (469687337787568068584503 / 1052409116115 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem pC_kH1_h24H_pointwise : pC_kH1_h24H.Pointwise :=
  pointwise_of_checked pC_kH1_h24H pC_kH1_h24H_chTab pC_kH1_h24H_chRun pC_kH1_h24H_frame pC_kH1_h24H_v0 pC_kH1_h24H_rest 100578328438564711
    (by decide +kernel) (by decide +kernel) (by rw [pC_kH1_h24H_seedLimit_eq]; decide +kernel)

private theorem pC_kH1_h24H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_kH1_h24H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_kH1_h24H.movingShape j) (WideData.reserve j) true k) ≤
      pC_kH1_h24H.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 12 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 64 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))

private theorem pC_kH1_h24H_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_kH1_h24H.degreeRate i.val) (pC_kH1_h24H.heightRate i.val) ∧
    min pC_kH1_h24H.seedLimit (P1_7_4.dotQ (pC_kH1_h24H.cutWeight 0 i.val) (pC_kH1_h24H.history i.val)) ≤ pC_kH1_h24H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_kH1_h24H.degreeRate i.val : ℚ) ∧
      min pC_kH1_h24H.seedLimit (P1_7_4.dotQ (pC_kH1_h24H.cutWeight 0 i.val) (pC_kH1_h24H.history i.val)) ≤ (pC_kH1_h24H.degreeRate i.val : ℚ) := by
    rw [pC_kH1_h24H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 0) (pC_kH1_h24H.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 1) (pC_kH1_h24H.heightRate 1) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 2) (pC_kH1_h24H.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 3) (pC_kH1_h24H.heightRate 3) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 4) (pC_kH1_h24H.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 5) (pC_kH1_h24H.heightRate 5) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 6) (pC_kH1_h24H.heightRate 6) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 7) (pC_kH1_h24H.heightRate 7) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 8) (pC_kH1_h24H.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 9) (pC_kH1_h24H.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 10) (pC_kH1_h24H.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 11) (pC_kH1_h24H.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 12) (pC_kH1_h24H.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 13) (pC_kH1_h24H.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 14) (pC_kH1_h24H.heightRate 14) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 15) (pC_kH1_h24H.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 16) (pC_kH1_h24H.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 17) (pC_kH1_h24H.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 18) (pC_kH1_h24H.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 19) (pC_kH1_h24H.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h24H.degreeRate 20) (pC_kH1_h24H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_kH1_h24H_valid : pC_kH1_h24H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_kH1_h24H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_kH1_h24H_seedLimit_eq]; decide +kernel
  rate_spec := pC_kH1_h24H_rate_spec
  pointwise := pC_kH1_h24H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_kH1_h24H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_kH1_h24H

section Prof_pC_kH1_h0234H
def pC_kH1_h0234H : Profile where
  helperShape := ![⟨325, 453, 98, 4280⟩, ⟨506, 701, 157, 6600⟩, ⟨506, 701, 157, 6600⟩, ⟨1200, 1673, 368, 13180⟩, ⟨2387, 3322, 747, 28840⟩]
  historyTable := [
    ![13403, 157778, 734613, 3812477],
    ![11626, 128364, 577754, 2941225],
    ![5558, 62234, 577754, 2941225],
    ![3439, 37511, 298875, 1446867],
    ![2373, 25672, 227040, 1115136],
    ![1372, 14941, 130724, 636273],
    ![1372, 14941, 130724, 636273],
    ![1301, 14941, 129433, 636273],
    ![966, 11020, 107243, 538667],
    ![523, 10354, 105599, 538667],
    ![523, 6532, 66176, 268644],
    ![523, 6532, 66176, 268644],
    ![523, 5927, 54500, 223392],
    ![443, 5927, 54500, 223392],
    ![292, 5927, 54500, 223392],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4159, 40996, 162996],
    ![292, 4118, 39000, 162996],
    ![292, 4118, 39000, 162996],
    ![292, (32679241 / 8410 : ℚ), (519089076 / 14161 : ℚ), (2011243920 / 14641 : ℚ)]
  ]
  degreeRates := [289625273, 237268994, 161245474, 90026759, 65272648, 75413544, 75413544, 84276529, 66578404, 59265542, 81149607, 79540336, 77107627, 88391379, 64394805, 97450332, 99509434, 99509434, 141447300, 144474390, 200750896]
  heightRates := [1243034, 1552414, 2379209, 4412686, 6154554, 5301090, 5301090, 4726653, 6032844, 6801524, 4912274, 5016164, 5184125, 4495129, 6244505, 4061070, 3974190, 3974190, 2737405, 2671056, 1860907]
  retainedCredit := ![106562590614720, 1647072596204, 323767107990, 6044190240]
  lossCap := 154327557104214115
  prefixCap := 155962480954591618
  degCap := 292
  widCap := 3885

private def pC_kH1_h0234H_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6600, 544, 157, 0],
  ![6600, 544, 157, 0],
  ![6600, 544, 157, 0],
  ![6600, 544, 157, 0],
  ![6600, 544, 157, 0],
  ![13200, 1088, 314, 0],
  ![13200, 1088, 314, 0],
  ![13200, 1305, 368, 0],
  ![13200, 1305, 368, 0],
  ![13200, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![79080, 7830, 2208, 0],
  ![86520, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_kH1_h0234H_seedTab (i : ℕ) : Mass := pC_kH1_h0234H_seedTabList.getD i (fun _ => 0)
private theorem pC_kH1_h0234H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_kH1_h0234H.cutWeight 0) i k = pC_kH1_h0234H_seedTab i k :=
  running_eq_table 21 (pC_kH1_h0234H.cutWeight 0) pC_kH1_h0234H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_kH1_h0234H_seedLimit_eq : pC_kH1_h0234H.seedLimit = 614838572 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_kH1_h0234H.cutWeight 0) pC_kH1_h0234H.history pC_kH1_h0234H_seedTab pC_kH1_h0234H_seedRun]
  decide +kernel

private def pC_kH1_h0234H_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6600, 701],
  ![0, 0, 6600, 701],
  ![0, 0, 6600, 701],
  ![0, 0, 6600, 701],
  ![0, 0, 6600, 701],
  ![0, 0, 13200, 1402],
  ![0, 0, 13200, 1402],
  ![0, 0, 13200, 1673],
  ![0, 0, 13200, 1673],
  ![0, 0, 13200, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 79080, 10038],
  ![0, 0, 86520, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_kH1_h0234H_pointTab (i : ℕ) : Mass := pC_kH1_h0234H_pointTabList.getD i (fun _ => 0)
private theorem pC_kH1_h0234H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_kH1_h0234H.cutWeight 2) i k = pC_kH1_h0234H_pointTab i k :=
  running_eq_table 21 (pC_kH1_h0234H.cutWeight 2) pC_kH1_h0234H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_kH1_h0234H_pointLimit_eq : pC_kH1_h0234H.pointLimit = 428216916786 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_kH1_h0234H.cutWeight 2) (fun _ => pC_kH1_h0234H.initialMass) pC_kH1_h0234H_pointTab pC_kH1_h0234H_pointRun]
  decide +kernel

private def pC_kH1_h0234H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1911526801800, 165760172912, 45471167861, 195156338],
  ![1911526801800, 165760172912, 45471167861, 243728998],
  ![1911526801800, 165760172912, 45471167861, 373535813],
  ![1911526801800, 165760172912, 45471167861, 692791702],
  ![1911526801800, 165760172912, 45471167861, 966264978],
  ![1911526801800, 165760172912, 45471167861, 1664542260],
  ![1911526801800, 165760172912, 45471167861, 1664542260],
  ![1911526801800, 172278156885, 45471167861, 1739408304],
  ![1911526801800, 172278156885, 45471167861, 2220086592],
  ![1911526801800, 172278156885, 45471167861, 2502960832],
  ![2388800981259, 356403084008, 59726110752, 3615433664],
  ![2388800981259, 356403084008, 59726110752, 3691896704],
  ![3173672819693, 414624307345, 59726110752, 3815516000],
  ![6468304332462, 556552350887, 66028360113, 3815516000],
  ![6468304332462, 556552350887, 66028360113, 4664645235],
  ![6468304332462, 722790343440, 143446888704, 5977895040],
  ![6468304332462, 741704864300, 148667094396, 5977895040],
  ![6468304332462, 741704864300, 148667094396, 5977895040],
  ![11185652484000, 1324006346400, 312315638400, 6044190240],
  ![12499924222800, 1347164427870, 323767107990, 6044190240],
  ![106562590614720, 1647072596204, 323767107990, 6044190240]
]
private def pC_kH1_h0234H_chTab (i : ℕ) : Mass := pC_kH1_h0234H_chTabList.getD i (fun _ => 0)
private theorem pC_kH1_h0234H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_kH1_h0234H.chargedWeight i k = pC_kH1_h0234H_chTab i k :=
  running_eq_table 21 pC_kH1_h0234H.chargedWeight pC_kH1_h0234H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_kH1_h0234H_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157778, 734613, [(157778, 165760172912), (128364, 0), (62234, 0), (37511, 0), (25672, 0), (14941, 0), (14941, 0), (14941, 6517983973), (11020, 0), (10354, 0), (6532, 184124927123), (6532, 0), (5927, 58221223337), (5927, 141928043542), (5927, 0), (4159, 166237992553), (4159, 18914520860), (4159, 0), (4118, 582301482100), (4118, 23158081470), ((32679241 / 8410 : ℚ), 299908168334)], [(734613, 45471167861), (577754, 0), (577754, 0), (298875, 0), (227040, 0), (130724, 0), (130724, 0), (129433, 0), (107243, 0), (105599, 0), (66176, 14254942891), (66176, 0), (54500, 0), (54500, 6302249361), (54500, 0), (40996, 77418528591), (40996, 5220205692), (40996, 0), (39000, 163648544004), (39000, 11451469590), ((519089076 / 14161 : ℚ), 0)]⟩
private def pC_kH1_h0234H_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_kH1_h0234H_rest : List Research6970.ExactRank.Vertex := [
  ⟨156859, 0, (12703102164563459645 / 104044401 : ℚ)⟩,
  ⟨435738, 151246, (115196469592829261617 / 520222005 : ℚ)⟩,
  ⟨507573, 151246, (144283787709960484657 / 520222005 : ℚ)⟩,
  ⟨603889, 151246, (183283914831413966641 / 520222005 : ℚ)⟩,
  ⟨605180, 151246, (36761332914606636605 / 104044401 : ℚ)⟩,
  ⟨627370, 151851, (38509365939060670013 / 104044401 : ℚ)⟩,
  ⟨629014, 151851, (193212515655971043121 / 520222005 : ℚ)⟩,
  ⟨668437, 151851, (209175616402566215473 / 520222005 : ℚ)⟩,
  ⟨680113, 151851, (213903444429790050097 / 520222005 : ℚ)⟩,
  ⟨693617, 151851, (219371463415712511793 / 520222005 : ℚ)⟩,
  ⟨695613, 151851, (220179680676961122097 / 520222005 : ℚ)⟩,
  ⟨(9883765617 / 14161 : ℚ), 151851, (447343381604420028294199 / 1052409116115 : ℚ)⟩,
  ⟨734613, 151851, (235971500911778658097 / 520222005 : ℚ)⟩
]
private theorem pC_kH1_h0234H_pointwise : pC_kH1_h0234H.Pointwise :=
  pointwise_of_checked pC_kH1_h0234H pC_kH1_h0234H_chTab pC_kH1_h0234H_chRun pC_kH1_h0234H_frame pC_kH1_h0234H_v0 pC_kH1_h0234H_rest 93659847297140827
    (by decide +kernel) (by decide +kernel) (by rw [pC_kH1_h0234H_seedLimit_eq]; decide +kernel)

private theorem pC_kH1_h0234H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_kH1_h0234H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_kH1_h0234H.movingShape j) (WideData.reserve j) true k) ≤
      pC_kH1_h0234H.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 43 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 64 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))

private theorem pC_kH1_h0234H_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_kH1_h0234H.degreeRate i.val) (pC_kH1_h0234H.heightRate i.val) ∧
    min pC_kH1_h0234H.seedLimit (P1_7_4.dotQ (pC_kH1_h0234H.cutWeight 0 i.val) (pC_kH1_h0234H.history i.val)) ≤ pC_kH1_h0234H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_kH1_h0234H.degreeRate i.val : ℚ) ∧
      min pC_kH1_h0234H.seedLimit (P1_7_4.dotQ (pC_kH1_h0234H.cutWeight 0 i.val) (pC_kH1_h0234H.history i.val)) ≤ (pC_kH1_h0234H.degreeRate i.val : ℚ) := by
    rw [pC_kH1_h0234H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 0) (pC_kH1_h0234H.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 1) (pC_kH1_h0234H.heightRate 1) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 2) (pC_kH1_h0234H.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 3) (pC_kH1_h0234H.heightRate 3) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 4) (pC_kH1_h0234H.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 5) (pC_kH1_h0234H.heightRate 5) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 6) (pC_kH1_h0234H.heightRate 6) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 7) (pC_kH1_h0234H.heightRate 7) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 8) (pC_kH1_h0234H.heightRate 8) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 9) (pC_kH1_h0234H.heightRate 9) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 10) (pC_kH1_h0234H.heightRate 10) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 11) (pC_kH1_h0234H.heightRate 11) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 12) (pC_kH1_h0234H.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 13) (pC_kH1_h0234H.heightRate 13) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 14) (pC_kH1_h0234H.heightRate 14) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 15) (pC_kH1_h0234H.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 16) (pC_kH1_h0234H.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 17) (pC_kH1_h0234H.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 18) (pC_kH1_h0234H.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 19) (pC_kH1_h0234H.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0234H.degreeRate 20) (pC_kH1_h0234H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_kH1_h0234H_valid : pC_kH1_h0234H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_kH1_h0234H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_kH1_h0234H_seedLimit_eq]; decide +kernel
  rate_spec := pC_kH1_h0234H_rate_spec
  pointwise := pC_kH1_h0234H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_kH1_h0234H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_kH1_h0234H

section Prof_pC_kH1_h234D
def pC_kH1_h234D : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨506, 701, 157, 6570⟩, ⟨506, 701, 157, 5925⟩, ⟨1200, 1673, 368, 11780⟩, ⟨2387, 3322, 747, 25750⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![11626, 128087, 576494, 2941225],
    ![5558, 62101, 576494, 2941225],
    ![3439, 35654, 284025, 1298892],
    ![2373, 24403, 227040, 1115136],
    ![1372, 14197, 128159, 636273],
    ![1372, 14197, 128159, 636273],
    ![1301, 14197, 123464, 636273],
    ![966, 10559, 107014, 481449],
    ![523, 10107, 105154, 481449],
    ![523, 6192, 62769, 249376],
    ![523, 6192, 62769, 249376],
    ![523, 5621, 52734, 213850],
    ![443, 5621, 52734, 213850],
    ![292, 5621, 52734, 213850],
    ![292, 3925, 38682, 150370],
    ![292, 3925, 38682, 150370],
    ![292, 3925, 38682, 150370],
    ![292, 3925, 38230, 150370],
    ![292, 3925, 38230, 150370],
    ![292, (15377858 / 4205 : ℚ), (3510146 / 99 : ℚ), (540376516 / 4225 : ℚ)]
  ]
  degreeRates := [297700860, 236571706, 157223652, 84363776, 62980537, 71946462, 71946462, 79287617, 64540127, 58047247, 77754655, 74680984, 75009191, 86284227, 61385373, 91187444, 93814122, 93042658, 135783150, 138551055, 198919582]
  heightRates := [1201733, 1558146, 2446058, 4721474, 6389422, 5569776, 5569776, 5033613, 6229614, 6946092, 5139453, 5352507, 5329007, 4607472, 6557592, 4354173, 4221757, 4260648, 2861554, 2800886, 1882984]
  retainedCredit := ![105590492517240, 1652777474168, 310492914255, 6409342656]
  lossCap := 160310635528381358
  prefixCap := 162014890625106019
  degCap := 292
  widCap := 3657

private def pC_kH1_h234D_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6570, 544, 157, 0],
  ![6570, 544, 157, 0],
  ![6570, 544, 157, 0],
  ![6570, 544, 157, 0],
  ![6570, 544, 157, 0],
  ![11850, 1088, 314, 0],
  ![11850, 1088, 314, 0],
  ![11850, 1305, 368, 0],
  ![11850, 1305, 368, 0],
  ![11850, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 7830, 2208, 0],
  ![77250, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_kH1_h234D_seedTab (i : ℕ) : Mass := pC_kH1_h234D_seedTabList.getD i (fun _ => 0)
private theorem pC_kH1_h234D_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_kH1_h234D.cutWeight 0) i k = pC_kH1_h234D_seedTab i k :=
  running_eq_table 21 (pC_kH1_h234D.cutWeight 0) pC_kH1_h234D_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_kH1_h234D_seedLimit_eq : pC_kH1_h234D.seedLimit = 615382834 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_kH1_h234D.cutWeight 0) pC_kH1_h234D.history pC_kH1_h234D_seedTab pC_kH1_h234D_seedRun]
  decide +kernel

private def pC_kH1_h234D_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6570, 701],
  ![0, 0, 6570, 701],
  ![0, 0, 6570, 701],
  ![0, 0, 6570, 701],
  ![0, 0, 6570, 701],
  ![0, 0, 11850, 1402],
  ![0, 0, 11850, 1402],
  ![0, 0, 11850, 1673],
  ![0, 0, 11850, 1673],
  ![0, 0, 11850, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 10038],
  ![0, 0, 77250, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_kH1_h234D_pointTab (i : ℕ) : Mass := pC_kH1_h234D_pointTabList.getD i (fun _ => 0)
private theorem pC_kH1_h234D_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_kH1_h234D.cutWeight 2) i k = pC_kH1_h234D_pointTab i k :=
  running_eq_table 21 (pC_kH1_h234D.cutWeight 2) pC_kH1_h234D_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_kH1_h234D_pointLimit_eq : pC_kH1_h234D.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_kH1_h234D.cutWeight 2) (fun _ => pC_kH1_h234D.initialMass) pC_kH1_h234D_pointTab pC_kH1_h234D_pointRun]
  decide +kernel

private def pC_kH1_h234D_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1955894650200, 169844653650, 46739035020, 188672081],
  ![1955894650200, 169844653650, 46739035020, 244628922],
  ![1955894650200, 169844653650, 46739035020, 384031106],
  ![1955894650200, 169844653650, 46739035020, 741271418],
  ![1955894650200, 169844653650, 46739035020, 1003139254],
  ![1955894650200, 169844653650, 46739035020, 1748909664],
  ![1955894650200, 169844653650, 46739035020, 1748909664],
  ![1955894650200, 169844653650, 46739035020, 1852369584],
  ![1955894650200, 169844653650, 46739035020, 2292497952],
  ![1955894650200, 169844653650, 46739035020, 2556161856],
  ![2288863779235, 354229727511, 57227426080, 3782637408],
  ![2288863779235, 354229727511, 57227426080, 3939445152],
  ![3087303292369, 415110587623, 57227426080, 3939445152],
  ![6314107163406, 559347470541, 64454317569, 3939445152],
  ![6314107163406, 559347470541, 64454317569, 4898521224],
  ![6314107163406, 681167089440, 134227917568, 6409342656],
  ![6314107163406, 711717095794, 140158298268, 6409342656],
  ![6314107163406, 711717095794, 140158298268, 6409342656],
  ![9597153042000, 1265436701220, 299809195200, 6409342656],
  ![10703068998750, 1286675343375, 310492914255, 6409342656],
  ![105590492517240, 1652777474168, 310492914255, 6409342656]
]
private def pC_kH1_h234D_chTab (i : ℕ) : Mass := pC_kH1_h234D_chTabList.getD i (fun _ => 0)
private theorem pC_kH1_h234D_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_kH1_h234D.chargedWeight i k = pC_kH1_h234D_chTab i k :=
  running_eq_table 21 pC_kH1_h234D.chargedWeight pC_kH1_h234D_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_kH1_h234D_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 169844653650), (128087, 0), (62101, 0), (35654, 0), (24403, 0), (14197, 0), (14197, 0), (14197, 0), (10559, 0), (10107, 0), (6192, 184385073861), (6192, 0), (5621, 60880860112), (5621, 144236882918), (5621, 0), (3925, 121819618899), (3925, 30550006354), (3925, 0), (3925, 553719605426), (3925, 21238642155), ((15377858 / 4205 : ℚ), 366102130793)], [(767142, 46739035020), (576494, 0), (576494, 0), (284025, 0), (227040, 0), (128159, 0), (128159, 0), (123464, 0), (107014, 0), (105154, 0), (62769, 10488391060), (62769, 0), (52734, 0), (52734, 7226891489), (52734, 0), (38682, 69773599999), (38682, 5930380700), (38682, 0), (38230, 159650896932), (38230, 10683719055), ((3510146 / 99 : ℚ), 0)]⟩
private def pC_kH1_h234D_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_kH1_h234D_rest : List Research6970.ExactRank.Vertex := [
  ⟨190648, 0, (77197300923182675761 / 520222005 : ℚ)⟩,
  ⟨483117, 157782, (131734554563358816049 / 520222005 : ℚ)⟩,
  ⟨540102, 157782, (154808833437232592689 / 520222005 : ℚ)⟩,
  ⟨638983, 158353, (194616367982999566129 / 520222005 : ℚ)⟩,
  ⟨643678, 158353, (196517460188191061809 / 520222005 : ℚ)⟩,
  ⟨660128, 158353, (203178368979543586609 / 520222005 : ℚ)⟩,
  ⟨661988, 158353, (203931517329204115249 / 520222005 : ℚ)⟩,
  ⟨704373, 158353, (221093986576710301489 / 520222005 : ℚ)⟩,
  ⟨714408, 158353, (225157343398669121329 / 520222005 : ℚ)⟩,
  ⟨728460, 158353, (230847257704814147377 / 520222005 : ℚ)⟩,
  ⟨728912, 158353, (46206056170430201405 / 104044401 : ℚ)⟩,
  ⟨(72436912 / 99 : ℚ), 158353, (2553688681510887661339 / 5722442055 : ℚ)⟩,
  ⟨767142, 158353, (49302062773389557309 / 104044401 : ℚ)⟩
]
private theorem pC_kH1_h234D_pointwise : pC_kH1_h234D.Pointwise :=
  pointwise_of_checked pC_kH1_h234D pC_kH1_h234D_chTab pC_kH1_h234D_chRun pC_kH1_h234D_frame pC_kH1_h234D_v0 pC_kH1_h234D_rest 99300022368348234
    (by decide +kernel) (by decide +kernel) (by rw [pC_kH1_h234D_seedLimit_eq]; decide +kernel)

private theorem pC_kH1_h234D_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_kH1_h234D.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_kH1_h234D.movingShape j) (WideData.reserve j) true k) ≤
      pC_kH1_h234D.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 64 (by decide)).trans (by decide +kernel))

private theorem pC_kH1_h234D_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_kH1_h234D.degreeRate i.val) (pC_kH1_h234D.heightRate i.val) ∧
    min pC_kH1_h234D.seedLimit (P1_7_4.dotQ (pC_kH1_h234D.cutWeight 0 i.val) (pC_kH1_h234D.history i.val)) ≤ pC_kH1_h234D.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_kH1_h234D.degreeRate i.val : ℚ) ∧
      min pC_kH1_h234D.seedLimit (P1_7_4.dotQ (pC_kH1_h234D.cutWeight 0 i.val) (pC_kH1_h234D.history i.val)) ≤ (pC_kH1_h234D.degreeRate i.val : ℚ) := by
    rw [pC_kH1_h234D_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 0) (pC_kH1_h234D.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 1) (pC_kH1_h234D.heightRate 1) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 2) (pC_kH1_h234D.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 3) (pC_kH1_h234D.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 4) (pC_kH1_h234D.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 5) (pC_kH1_h234D.heightRate 5) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 6) (pC_kH1_h234D.heightRate 6) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 7) (pC_kH1_h234D.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 8) (pC_kH1_h234D.heightRate 8) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 9) (pC_kH1_h234D.heightRate 9) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 10) (pC_kH1_h234D.heightRate 10) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 11) (pC_kH1_h234D.heightRate 11) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 12) (pC_kH1_h234D.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 13) (pC_kH1_h234D.heightRate 13) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 14) (pC_kH1_h234D.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 15) (pC_kH1_h234D.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 16) (pC_kH1_h234D.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 17) (pC_kH1_h234D.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 18) (pC_kH1_h234D.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 19) (pC_kH1_h234D.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h234D.degreeRate 20) (pC_kH1_h234D.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_kH1_h234D_valid : pC_kH1_h234D.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_kH1_h234D_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_kH1_h234D_seedLimit_eq]; decide +kernel
  rate_spec := pC_kH1_h234D_rate_spec
  pointwise := pC_kH1_h234D_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_kH1_h234D_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_kH1_h234D

section Prof_pC_kH1_h0H_234_24
def pC_kH1_h0H_234_24 : Profile where
  helperShape := ![⟨325, 453, 98, 4280⟩, ⟨506, 701, 157, 6570⟩, ⟨506, 701, 157, 5835⟩, ⟨1200, 1673, 368, 11620⟩, ⟨2387, 3322, 747, 25380⟩]
  historyTable := [
    ![13403, 157778, 734613, 3812477],
    ![11626, 128087, 576494, 2941225],
    ![5558, 62101, 576494, 2941225],
    ![3439, 35407, 282045, 1279162],
    ![2373, 24234, 227040, 1115136],
    ![1372, 14098, 128159, 636273],
    ![1372, 14098, 128159, 636273],
    ![1301, 14098, 122668, 636273],
    ![966, 10507, 106490, 474910],
    ![523, 10078, 105154, 474910],
    ![523, 6154, 62380, 249376],
    ![523, 6154, 62380, 249376],
    ![523, 5586, 52734, 210946],
    ![443, 5586, 52734, 210946],
    ![292, 5586, 52734, 210946],
    ![292, 3897, 38405, 149131],
    ![292, 3897, 38405, 149131],
    ![292, 3897, 38405, 149131],
    ![292, 3897, 38017, 149131],
    ![292, 3897, 38017, 149131],
    ![292, (30525391 / 8410 : ℚ), (161535572 / 4563 : ℚ), (7499790 / 59 : ℚ)]
  ]
  degreeRates := [289223183, 236571706, 156723432, 83609038, 62675031, 71591790, 71591790, 78657334, 64124875, 57925722, 77369171, 74128140, 74917841, 86194102, 61187208, 90446660, 93256084, 92268540, 134813286, 137533302, 198780284]
  heightRates := [1245090, 1558146, 2454372, 4766277, 6420727, 5597956, 5597956, 5077129, 6272164, 6961696, 5166068, 5396433, 5335314, 4612822, 6580395, 4391518, 4249889, 4299673, 2882812, 2823193, 1884663]
  retainedCredit := ![105516550352880, 1653211266316, 308212129782, 6464314496]
  lossCap := 152718456475599902
  prefixCap := 154353380325977405
  degCap := 292
  widCap := 3629

private def pC_kH1_h0H_234_24_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6570, 544, 157, 0],
  ![6570, 544, 157, 0],
  ![6570, 544, 157, 0],
  ![6570, 544, 157, 0],
  ![6570, 544, 157, 0],
  ![11670, 1088, 314, 0],
  ![11670, 1088, 314, 0],
  ![11670, 1305, 368, 0],
  ![11670, 1305, 368, 0],
  ![11670, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 7830, 2208, 0],
  ![76140, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def pC_kH1_h0H_234_24_seedTab (i : ℕ) : Mass := pC_kH1_h0H_234_24_seedTabList.getD i (fun _ => 0)
private theorem pC_kH1_h0H_234_24_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_kH1_h0H_234_24.cutWeight 0) i k = pC_kH1_h0H_234_24_seedTab i k :=
  running_eq_table 21 (pC_kH1_h0H_234_24.cutWeight 0) pC_kH1_h0H_234_24_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_kH1_h0H_234_24_seedLimit_eq : pC_kH1_h0H_234_24.seedLimit = 605929082 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (pC_kH1_h0H_234_24.cutWeight 0) pC_kH1_h0H_234_24.history pC_kH1_h0H_234_24_seedTab pC_kH1_h0H_234_24_seedRun]
  decide +kernel

private def pC_kH1_h0H_234_24_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6570, 701],
  ![0, 0, 6570, 701],
  ![0, 0, 6570, 701],
  ![0, 0, 6570, 701],
  ![0, 0, 6570, 701],
  ![0, 0, 11670, 1402],
  ![0, 0, 11670, 1402],
  ![0, 0, 11670, 1673],
  ![0, 0, 11670, 1673],
  ![0, 0, 11670, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 10038],
  ![0, 0, 76140, 10038],
  ![0, 0, 530820, 10038]
]
private def pC_kH1_h0H_234_24_pointTab (i : ℕ) : Mass := pC_kH1_h0H_234_24_pointTabList.getD i (fun _ => 0)
private theorem pC_kH1_h0H_234_24_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (pC_kH1_h0H_234_24.cutWeight 2) i k = pC_kH1_h0H_234_24_pointTab i k :=
  running_eq_table 21 (pC_kH1_h0H_234_24.cutWeight 2) pC_kH1_h0H_234_24_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem pC_kH1_h0H_234_24_pointLimit_eq : pC_kH1_h0H_234_24.pointLimit = 428216916786 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (pC_kH1_h0H_234_24.cutWeight 2) (fun _ => pC_kH1_h0H_234_24.initialMass) pC_kH1_h0H_234_24_pointTab pC_kH1_h0H_234_24_pointRun]
  decide +kernel

private def pC_kH1_h0H_234_24_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1900196312310, 165517652852, 45408039731, 195479130],
  ![1900196312310, 165517652852, 45408039731, 244628922],
  ![1900196312310, 165517652852, 45408039731, 385336404],
  ![1900196312310, 165517652852, 45408039731, 748305489],
  ![1900196312310, 165517652852, 45408039731, 1008054139],
  ![1900196312310, 165517652852, 45408039731, 1757758184],
  ![1900196312310, 165517652852, 45408039731, 1757758184],
  ![1900196312310, 165517652852, 45408039731, 1868383472],
  ![1900196312310, 165517652852, 45408039731, 2308156352],
  ![1900196312310, 165517652852, 45408039731, 2561904128],
  ![2277516286727, 354007080026, 56943709856, 3802226048],
  ![2277516286727, 354007080026, 56943709856, 3971774688],
  ![3083543417719, 415131753936, 56943709856, 3971774688],
  ![6307511996156, 559506900966, 64386994194, 3971774688],
  ![6307511996156, 559506900966, 64386994194, 4915555065],
  ![6307511996156, 676249321840, 133137483520, 6464314496],
  ![6307511996156, 710366322838, 139324589496, 6464314496],
  ![6307511996156, 710366322838, 139324589496, 6464314496],
  ![9399182299920, 1256577682020, 297667735488, 6464314496],
  ![10471785614280, 1277402672970, 308212129782, 6464314496],
  ![105516550352880, 1653211266316, 308212129782, 6464314496]
]
private def pC_kH1_h0H_234_24_chTab (i : ℕ) : Mass := pC_kH1_h0H_234_24_chTabList.getD i (fun _ => 0)
private theorem pC_kH1_h0H_234_24_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running pC_kH1_h0H_234_24.chargedWeight i k = pC_kH1_h0H_234_24_chTab i k :=
  running_eq_table 21 pC_kH1_h0H_234_24.chargedWeight pC_kH1_h0H_234_24_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def pC_kH1_h0H_234_24_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157778, 734613, [(157778, 165517652852), (128087, 0), (62101, 0), (35407, 0), (24234, 0), (14098, 0), (14098, 0), (14098, 0), (10507, 0), (10078, 0), (6154, 188489427174), (6154, 0), (5586, 61124673910), (5586, 144375147030), (5586, 0), (3897, 116742420874), (3897, 34117000998), (3897, 0), (3897, 546211359182), (3897, 20824990950), ((30525391 / 8410 : ℚ), 375808593346)], [(734613, 45408039731), (576494, 0), (576494, 0), (282045, 0), (227040, 0), (128159, 0), (128159, 0), (122668, 0), (106490, 0), (105154, 0), (62380, 11535670125), (62380, 0), (52734, 0), (52734, 7443284338), (52734, 0), (38405, 68750489326), (38405, 6187105976), (38405, 0), (38017, 158343145992), (38017, 10544394294), ((161535572 / 4563 : ℚ), 0)]⟩
private def pC_kH1_h0H_234_24_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def pC_kH1_h0H_234_24_rest : List Research6970.ExactRank.Vertex := [
  ⟨158119, 0, (12805141618388434493 / 104044401 : ℚ)⟩,
  ⟨452568, 151624, (24371637644223381053 / 104044401 : ℚ)⟩,
  ⟨507573, 151624, (28826145705844604477 / 104044401 : ℚ)⟩,
  ⟨606454, (61402556289875359375 / 404918467559424 : ℚ), 354007080026⟩,
  ⟨611945, 152192, (186162885135761471281 / 520222005 : ℚ)⟩,
  ⟨628123, 152192, (192713656103937832753 / 520222005 : ℚ)⟩,
  ⟨629459, 152192, (193254627176597223217 / 520222005 : ℚ)⟩,
  ⟨672233, 152192, (210574609707984025393 / 520222005 : ℚ)⟩,
  ⟨681879, 152192, (214480453246062229297 / 520222005 : ℚ)⟩,
  ⟨696208, 152192, (220282529967721215793 / 520222005 : ℚ)⟩,
  ⟨696596, 152192, (44087927666626854461 / 104044401 : ℚ)⟩,
  ⟨(3190503547 / 4563 : ℚ), 152192, (8638454496905662408823 / 20288658195 : ℚ)⟩,
  ⟨734613, 152192, (235833423714340894513 / 520222005 : ℚ)⟩
]
private theorem pC_kH1_h0H_234_24_pointwise : pC_kH1_h0H_234_24.Pointwise :=
  pointwise_of_checked pC_kH1_h0H_234_24 pC_kH1_h0H_234_24_chTab pC_kH1_h0H_234_24_chRun pC_kH1_h0H_234_24_frame pC_kH1_h0H_234_24_v0 pC_kH1_h0H_234_24_rest 92517946060822622
    (by decide +kernel) (by decide +kernel) (by rw [pC_kH1_h0H_234_24_seedLimit_eq]; decide +kernel)

private theorem pC_kH1_h0H_234_24_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pC_kH1_h0H_234_24.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pC_kH1_h0H_234_24.movingShape j) (WideData.reserve j) true k) ≤
      pC_kH1_h0H_234_24.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 7 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 14 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 44 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 66 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 65 (by decide)).trans (by decide +kernel))

private theorem pC_kH1_h0H_234_24_rate_spec (i : Fin 21) :
    Band.near.RateOK (pC_kH1_h0H_234_24.degreeRate i.val) (pC_kH1_h0H_234_24.heightRate i.val) ∧
    min pC_kH1_h0H_234_24.seedLimit (P1_7_4.dotQ (pC_kH1_h0H_234_24.cutWeight 0 i.val) (pC_kH1_h0H_234_24.history i.val)) ≤ pC_kH1_h0H_234_24.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (pC_kH1_h0H_234_24.degreeRate i.val : ℚ) ∧
      min pC_kH1_h0H_234_24.seedLimit (P1_7_4.dotQ (pC_kH1_h0H_234_24.cutWeight 0 i.val) (pC_kH1_h0H_234_24.history i.val)) ≤ (pC_kH1_h0H_234_24.degreeRate i.val : ℚ) := by
    rw [pC_kH1_h0H_234_24_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 0) (pC_kH1_h0H_234_24.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 1) (pC_kH1_h0H_234_24.heightRate 1) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 2) (pC_kH1_h0H_234_24.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 3) (pC_kH1_h0H_234_24.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 4) (pC_kH1_h0H_234_24.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 5) (pC_kH1_h0H_234_24.heightRate 5) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 6) (pC_kH1_h0H_234_24.heightRate 6) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 7) (pC_kH1_h0H_234_24.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 8) (pC_kH1_h0H_234_24.heightRate 8) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 9) (pC_kH1_h0H_234_24.heightRate 9) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 10) (pC_kH1_h0H_234_24.heightRate 10) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 11) (pC_kH1_h0H_234_24.heightRate 11) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 12) (pC_kH1_h0H_234_24.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 13) (pC_kH1_h0H_234_24.heightRate 13) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 14) (pC_kH1_h0H_234_24.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 15) (pC_kH1_h0H_234_24.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 16) (pC_kH1_h0H_234_24.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 17) (pC_kH1_h0H_234_24.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 18) (pC_kH1_h0H_234_24.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 19) (pC_kH1_h0H_234_24.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (pC_kH1_h0H_234_24.degreeRate 20) (pC_kH1_h0H_234_24.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pC_kH1_h0H_234_24_valid : pC_kH1_h0H_234_24.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := pC_kH1_h0H_234_24_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pC_kH1_h0H_234_24_seedLimit_eq]; decide +kernel
  rate_spec := pC_kH1_h0H_234_24_rate_spec
  pointwise := pC_kH1_h0H_234_24_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pC_kH1_h0H_234_24_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pC_kH1_h0H_234_24

end
end Koala6971.Band2295.WideProfiles
