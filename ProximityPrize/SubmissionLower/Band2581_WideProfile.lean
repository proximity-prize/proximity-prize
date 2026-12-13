import ProximityPrize.SubmissionLower.Band2581_WideShrink

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Koala6978.Band2581.WideProfile

open _root_.Lower6960 _root_.Research6969
open Koala6978.Band2581.WideShrink
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open P1_7_4 (Mass)

section Prof_p0_raw
def p0_raw : Profile where
  helperShape := ![⟨310, 430, 95, 3576⟩, ⟨365, 506, 113, 4324⟩, ⟨483, 670, 149, 5783⟩, ⟨901, 1250, 280, 11019⟩, ⟨2100, 2928, 645, 25896⟩]
  historyTable := [
    ![13260, 100331, 467757, 1603364],
    ![8382, 69971, 356496, 1146941],
    ![4007, 33871, 342206, 1146941],
    ![3277, 27637, 221026, 809620],
    ![2261, 19038, 147275, 495170],
    ![1307, 11132, 97691, 362016],
    ![1307, 11132, 97691, 362016],
    ![1240, 11074, 94087, 362016],
    ![728, 6785, 66650, 258064],
    ![435, 5051, 46112, 258064],
    ![435, 4873, 45331, 163205],
    ![435, 4873, 45331, 163205],
    ![435, 4322, 38995, 137541],
    ![351, 4322, 38995, 137541],
    ![260, 4138, 38995, 137541],
    ![260, 3262, 31874, 104324],
    ![260, 3262, 31874, 104324],
    ![260, 3262, 31874, 104324],
    ![260, 2950, 27517, 104324],
    ![260, 2950, 27517, 104324],
    ![260, 2950, 27517, (37589161 / 400 : ℚ)]
  ]
  degreeRates := [149622864, 104026419, 91807966, 66282642, 44938136, 55828224, 55828224, 50749700, 33265282, 26305018, 44425510, 44425510, 39808410, 44108397, 41331789, 59815200, 69477672, 69477672, 80587200, 93648825, 172466300]
  heightRates := [2582128, 3798597, 4339250, 6082569, 9066910, 7258388, 7258388, 8005437, 12315529, 15626091, 9172927, 9172927, 10260226, 9238510, 9874923, 6763772, 5792017, 5792017, 4964374, 4246097, 2210213]
  retainedCredit := ![91548561366000, 1739604593860, 181210476375, 8340148320]
  lossCap := 75142970226037837
  prefixCap := 76187678508384320
  degCap := 260
  widCap := 2950

private def p0_raw_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![4324, 393, 113, 0],
  ![4324, 393, 113, 0],
  ![5783, 521, 149, 0],
  ![5783, 521, 149, 0],
  ![5783, 521, 149, 0],
  ![11566, 1042, 298, 0],
  ![11566, 1042, 298, 0],
  ![11566, 1042, 298, 0],
  ![11566, 1042, 298, 0],
  ![11566, 1042, 298, 0],
  ![22038, 1940, 560, 0],
  ![22038, 1940, 560, 0],
  ![22038, 1940, 560, 0],
  ![25896, 2283, 645, 0],
  ![25896, 2283, 645, 0],
  ![44076, 3880, 1120, 0],
  ![51792, 4566, 1290, 0],
  ![51792, 4566, 1290, 0],
  ![66114, 5820, 1680, 0],
  ![77688, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p0_raw_seedTab (i : ℕ) : Mass := p0_raw_seedTabList.getD i (fun _ => 0)
private theorem p0_raw_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p0_raw.cutWeight 0) i k = p0_raw_seedTab i k :=
  running_eq_table 21 (p0_raw.cutWeight 0) p0_raw_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p0_raw_seedLimit_eq : p0_raw.seedLimit = 410766699 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p0_raw.cutWeight 0) p0_raw.history p0_raw_seedTab p0_raw_seedRun]
  decide +kernel

private def p0_raw_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 4324, 506],
  ![0, 0, 4324, 506],
  ![0, 0, 5783, 670],
  ![0, 0, 5783, 670],
  ![0, 0, 5783, 670],
  ![0, 0, 11566, 1340],
  ![0, 0, 11566, 1340],
  ![0, 0, 11566, 1340],
  ![0, 0, 11566, 1340],
  ![0, 0, 11566, 1340],
  ![0, 0, 22038, 2500],
  ![0, 0, 22038, 2500],
  ![0, 0, 22038, 2500],
  ![0, 0, 25896, 2928],
  ![0, 0, 25896, 2928],
  ![0, 0, 44076, 5000],
  ![0, 0, 51792, 5856],
  ![0, 0, 51792, 5856],
  ![0, 0, 66114, 7500],
  ![0, 0, 77688, 8784],
  ![0, 0, 530820, 8784]
]
private def p0_raw_pointTab (i : ℕ) : Mass := p0_raw_pointTabList.getD i (fun _ => 0)
private theorem p0_raw_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p0_raw.cutWeight 2) i k = p0_raw_pointTab i k :=
  running_eq_table 21 (p0_raw.cutWeight 2) p0_raw_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p0_raw_pointLimit_eq : p0_raw.pointLimit = 262378720116 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p0_raw.cutWeight 2) (fun _ => p0_raw.initialMass) p0_raw_pointTab p0_raw_pointRun]
  decide +kernel

private def p0_raw_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![646969263936, 69966907024, 16907383632, 291780464],
  ![646969263936, 69966907024, 16907383632, 429241461],
  ![646969263936, 72925833036, 16907383632, 646548250],
  ![646969263936, 72925833036, 16907383632, 906302781],
  ![646969263936, 75846709386, 16907383632, 1350969590],
  ![646969263936, 142123525016, 16907383632, 2162999624],
  ![646969263936, 142123525016, 16907383632, 2162999624],
  ![646969263936, 142123525016, 16907383632, 2241522360],
  ![646969263936, 167972137591, 16907383632, 3448348120],
  ![646969263936, 197699764189, 16907383632, 4375305480],
  ![979049389380, 288338454626, 24878285600, 5136839120],
  ![979049389380, 288338454626, 24878285600, 5136839120],
  ![979049389380, 303343175988, 24878285600, 5745726560],
  ![1142231048712, 339939925311, 28449916065, 5958838950],
  ![1142231048712, 350081480295, 28449916065, 6369325335],
  ![2636414755200, 530202990672, 66993024000, 7575424640],
  ![3598387588224, 617215194816, 89626196880, 7575424640],
  ![3598387588224, 617215194816, 89626196880, 7575424640],
  ![5327942140800, 797232126636, 135386496000, 8340148320],
  ![7275389916600, 971271586161, 181210476375, 8340148320],
  ![91548561366000, 1739604593860, 181210476375, 8340148320]
]
private def p0_raw_chTab (i : ℕ) : Mass := p0_raw_chTabList.getD i (fun _ => 0)
private theorem p0_raw_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p0_raw.chargedWeight i k = p0_raw_chTab i k :=
  running_eq_table 21 p0_raw.chargedWeight p0_raw_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p0_raw_frame : Koala6978.Band2429.ExactRank.Frame :=
  ⟨Band.middle.lambda, Band.middle.mu, 100331, 467757, [(100331, 69966907024), (69971, 0), (33871, 2958926012), (27637, 0), (19038, 2920876350), (11132, 66276815630), (11132, 0), (11074, 0), (6785, 25848612575), (5051, 29727626598), (4873, 90638690437), (4873, 0), (4322, 15004721362), (4322, 36596749323), (4138, 10141554984), (3262, 180121510377), (3262, 87012204144), (3262, 0), (2950, 180016931820), (2950, 174039459525), (2950, 768333007699)], [(467757, 16907383632), (356496, 0), (342206, 0), (221026, 0), (147275, 0), (97691, 0), (97691, 0), (94087, 0), (66650, 0), (46112, 0), (45331, 7970901968), (45331, 0), (38995, 0), (38995, 3571630465), (38995, 0), (31874, 38543107935), (31874, 22633172880), (31874, 0), (27517, 45760299120), (27517, 45823980375), (27517, 0)]⟩
private def p0_raw_v0 : Koala6978.Band2429.ExactRank.Vertex := ⟨0, 0, (6426123337368586 / 8224856171 : ℚ)⟩
private def p0_raw_rest : List Koala6978.Band2429.ExactRank.Vertex := [
  ⟨111261, (69756511788729418477 / 3213050145406976 : ℚ), 69966907024⟩,
  ⟨125551, (115670998366595105517 / 3213050145406976 : ℚ), 69966907024⟩,
  ⟨246731, 89199, (1012322857135840855050 / 8224856171 : ℚ)⟩,
  ⟨320482, 95280, (1447177063815220986890 / 8224856171 : ℚ)⟩,
  ⟨370066, 95458, (1764664974783175099402 / 8224856171 : ℚ)⟩,
  ⟨373670, 95458, (1787824640231268582410 / 8224856171 : ℚ)⟩,
  ⟨401107, 95458, (1964137553910330983434 / 8224856171 : ℚ)⟩,
  ⟨421645, 95458, (2096116801683067929610 / 8224856171 : ℚ)⟩,
  ⟨422426, 95458, (2101135586010193626122 / 8224856171 : ℚ)⟩,
  ⟨428762, 95458, (2141851357452790825994 / 8224856171 : ℚ)⟩,
  ⟨435883, 95458, (2187611617623676978186 / 8224856171 : ℚ)⟩,
  ⟨440240, 95458, (2215610136590753367050 / 8224856171 : ℚ)⟩,
  ⟨467757, 96009, (2388896357032842396682 / 8224856171 : ℚ)⟩
]
private theorem p0_raw_pointwise : p0_raw.Pointwise :=
  pointwise_of_checked p0_raw p0_raw_chTab p0_raw_chRun p0_raw_frame p0_raw_v0 p0_raw_rest 40179109157702299
    (by decide +kernel) (by decide +kernel) (by rw [p0_raw_seedLimit_eq]; decide +kernel)

private theorem p0_raw_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p0_raw.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p0_raw.movingShape j) (WideData.reserve j) true k) ≤
      p0_raw.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 3 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 59 (by decide)).trans (by decide +kernel))

private theorem p0_raw_rate_spec (i : Fin 21) :
    Band.middle.RateOK (p0_raw.degreeRate i.val) (p0_raw.heightRate i.val) ∧
    min p0_raw.seedLimit (P1_7_4.dotQ (p0_raw.cutWeight 0 i.val) (p0_raw.history i.val)) ≤ p0_raw.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p0_raw.degreeRate i.val : ℚ) ∧
      min p0_raw.seedLimit (P1_7_4.dotQ (p0_raw.cutWeight 0 i.val) (p0_raw.history i.val)) ≤ (p0_raw.degreeRate i.val : ℚ) := by
    rw [p0_raw_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p0_raw.degreeRate 0) (p0_raw.heightRate 0) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 1) (p0_raw.heightRate 1) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 2) (p0_raw.heightRate 2) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 3) (p0_raw.heightRate 3) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 4) (p0_raw.heightRate 4) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 5) (p0_raw.heightRate 5) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 6) (p0_raw.heightRate 6) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 7) (p0_raw.heightRate 7) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 8) (p0_raw.heightRate 8) 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 9) (p0_raw.heightRate 9) 41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 10) (p0_raw.heightRate 10) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 11) (p0_raw.heightRate 11) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 12) (p0_raw.heightRate 12) 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 13) (p0_raw.heightRate 13) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 14) (p0_raw.heightRate 14) 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 15) (p0_raw.heightRate 15) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 16) (p0_raw.heightRate 16) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 17) (p0_raw.heightRate 17) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 18) (p0_raw.heightRate 18) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 19) (p0_raw.heightRate 19) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 20) (p0_raw.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p0_raw_valid : p0_raw.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p0_raw_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p0_raw_seedLimit_eq]; decide +kernel
  rate_spec := p0_raw_rate_spec
  pointwise := p0_raw_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p0_raw_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p0_raw


end Koala6978.Band2581.WideProfile
