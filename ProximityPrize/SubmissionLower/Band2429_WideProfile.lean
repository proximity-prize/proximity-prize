import ProximityPrize.SubmissionLower.Band2429_WideShrink

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Koala6978.Band2429.WideProfile

open _root_.Lower6960 _root_.Research6969
open Koala6978.Band2429.WideShrink
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open P1_7_4 (Mass)

section Prof_p0_raw
def p0_raw : Profile where
  helperShape := ![⟨310, 430, 95, 5523⟩, ⟨365, 506, 113, 6721⟩, ⟨483, 670, 149, 8918⟩, ⟨901, 1250, 280, 16868⟩, ⟨2100, 2928, 662, 40650⟩]
  historyTable := [
    ![13260, 147784, 690075, 3502776],
    ![8382, 105562, 516096, 2580864],
    ![4007, 51191, 516096, 2580864],
    ![3277, 41306, 330345, 1785582],
    ![2261, 28359, 209088, 1084095],
    ![1307, 16588, 145546, 792989],
    ![1307, 16588, 145546, 792989],
    ![1240, 16588, 142100, 792989],
    ![728, 10311, 100421, 585838],
    ![435, 9190, 92193, 585838],
    ![435, 7033, 65803, 307392],
    ![435, 7033, 65803, 307392],
    ![435, 6236, 54392, 261465],
    ![351, 6236, 54392, 261465],
    ![260, 6236, 54392, 261465],
    ![260, 4816, 45066, 203089],
    ![260, 4816, 45066, 203089],
    ![260, 4816, 45066, 203089],
    ![260, 4541, 41753, 203089],
    ![260, 4541, 41753, 203089],
    ![260, 4541, (152371611 / 3721 : ℚ), (709322175 / 4096 : ℚ)]
  ]
  degreeRates := [225178047, 156140136, 139303241, 99966117, 66092749, 83969056, 83969056, 76794680, 50399454, 42065920, 65168860, 65168860, 57232520, 71753562, 60707280, 86702720, 102631496, 102631496, 122887740, 145498176, 189780037]
  heightRates := [1658799, 2474517, 2796208, 3971694, 6102613, 4765028, 4765028, 5227809, 8064395, 9700858, 6191335, 6191335, 7080608, 5608788, 6663762, 4602063, 3858757, 3858757, 3195342, 2659849, 2001615]
  retainedCredit := ![100739039240340, 1684805980808, 288959377536, 5363480640]
  lossCap := 134580238469985207
  prefixCap := 136100351003497354
  degCap := 260
  widCap := 4541

private def p0_raw_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6721, 393, 113, 0],
  ![6721, 393, 113, 0],
  ![8918, 521, 149, 0],
  ![8918, 521, 149, 0],
  ![8918, 521, 149, 0],
  ![17836, 1042, 298, 0],
  ![17836, 1042, 298, 0],
  ![17836, 1042, 298, 0],
  ![17836, 1042, 298, 0],
  ![17836, 1042, 298, 0],
  ![33736, 1940, 560, 0],
  ![33736, 1940, 560, 0],
  ![33736, 1940, 560, 0],
  ![61582, 2266, 662, 0],
  ![61582, 2266, 662, 0],
  ![67472, 3880, 1120, 0],
  ![81300, 4532, 1324, 0],
  ![81300, 4532, 1324, 0],
  ![101208, 5820, 1680, 0],
  ![121950, 6798, 1986, 0],
  ![530820, 6798, 1986, 0]
]
private def p0_raw_seedTab (i : ℕ) : Mass := p0_raw_seedTabList.getD i (fun _ => 0)
private theorem p0_raw_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p0_raw.cutWeight 0) i k = p0_raw_seedTab i k :=
  running_eq_table 21 (p0_raw.cutWeight 0) p0_raw_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p0_raw_seedLimit_eq : p0_raw.seedLimit = 549604264 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p0_raw.cutWeight 0) p0_raw.history p0_raw_seedTab p0_raw_seedRun]
  decide +kernel

private def p0_raw_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6721, 506],
  ![0, 0, 6721, 506],
  ![0, 0, 8918, 670],
  ![0, 0, 8918, 670],
  ![0, 0, 8918, 670],
  ![0, 0, 17836, 1340],
  ![0, 0, 17836, 1340],
  ![0, 0, 17836, 1340],
  ![0, 0, 17836, 1340],
  ![0, 0, 17836, 1340],
  ![0, 0, 33736, 2500],
  ![0, 0, 33736, 2500],
  ![0, 0, 33736, 2500],
  ![0, 0, 61582, 2928],
  ![0, 0, 61582, 2928],
  ![0, 0, 67472, 5000],
  ![0, 0, 81300, 5856],
  ![0, 0, 81300, 5856],
  ![0, 0, 101208, 7500],
  ![0, 0, 121950, 8784],
  ![0, 0, 530820, 8784]
]
private def p0_raw_pointTab (i : ℕ) : Mass := p0_raw_pointTabList.getD i (fun _ => 0)
private theorem p0_raw_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p0_raw.cutWeight 2) i k = p0_raw_pointTab i k :=
  running_eq_table 21 (p0_raw.cutWeight 2) p0_raw_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p0_raw_pointLimit_eq : p0_raw.pointLimit = 397073995884 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p0_raw.cutWeight 2) (fun _ => p0_raw.initialMass) p0_raw_pointTab p0_raw_pointRun]
  decide +kernel

private def p0_raw_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1513421653887, 99643760550, 25445119311, 187444287],
  ![1513421653887, 99643760550, 25445119311, 279620421],
  ![1513421653887, 99643760550, 25445119311, 416634992],
  ![1513421653887, 99643760550, 25445119311, 591782406],
  ![1513421653887, 99643760550, 25445119311, 909289337],
  ![1513421653887, 172484795760, 25445119311, 1419978344],
  ![1513421653887, 172484795760, 25445119311, 1419978344],
  ![1513421653887, 172484795760, 25445119311, 1463786520],
  ![1513421653887, 184917685240, 25445119311, 2258030600],
  ![1513421653887, 204438015144, 25445119311, 2716240240],
  ![2198536660960, 335298465960, 36494561600, 3467147600],
  ![2198536660960, 335298465960, 36494561600, 3467147600],
  ![2198536660960, 349902480288, 36494561600, 3965140480],
  ![4418727855084, 507993954108, 47500858044, 3965140480],
  ![4418727855084, 507993954108, 47500858044, 4411410444],
  ![5850005923840, 646916948336, 97107046400, 5154310560],
  ![8343940624800, 778842883972, 135884100704, 5154310560],
  ![8343940624800, 778842883972, 135884100704, 5154310560],
  ![12437222389920, 1038600819936, 206451403200, 5368174560],
  ![17743502563200, 1313465185998, 288959377536, 5368174560],
  ![100739039240340, 1685734915808, 288959377536, 5368174560]
]
private def p0_raw_chTab (i : ℕ) : Mass := p0_raw_chTabList.getD i (fun _ => 0)
private theorem p0_raw_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p0_raw.chargedWeight i k = p0_raw_chTab i k :=
  running_eq_table 21 p0_raw.chargedWeight p0_raw_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p0_raw_frame : Koala6978.Band2429.ExactRank.Frame :=
  ⟨Band.middle.lambda, Band.middle.mu, 147784, 690075, [(147784, 99643760550), (105562, 0), (51191, 0), (41306, 0), (28359, 0), (16588, 72841035210), (16588, 0), (16588, 0), (10311, 12432889480), (9190, 19520329904), (7033, 130860450816), (7033, 0), (6236, 14604014328), (6236, 158091473820), (6236, 0), (4816, 138922994228), (4816, 131925935636), (4816, 0), (4541, 259757935964), (4541, 274864366062), (4541, 372269729810)], [(690075, 25445119311), (516096, 0), (516096, 0), (330345, 0), (209088, 0), (145546, 0), (145546, 0), (142100, 0), (100421, 0), (92193, 0), (65803, 11049442289), (65803, 0), (54392, 0), (54392, 11006296444), (54392, 0), (45066, 49606188356), (45066, 38777054304), (45066, 0), (41753, 70567302496), (41753, 82507974336), ((152371611 / 3721 : ℚ), 0)]⟩
private def p0_raw_v0 : Koala6978.Band2429.ExactRank.Vertex := ⟨0, 0, (6419065707514508 / 8212085973 : ℚ)⟩
private def p0_raw_rest : List Koala6978.Band2429.ExactRank.Vertex := [
  ⟨173979, (149250957875545884343 / 3209521335894016 : ℚ), 99643760550⟩,
  ⟨359730, 137473, (475561195389766714244 / 2737361991 : ℚ)⟩,
  ⟨480987, 140751, (2183995821544180370060 / 8212085973 : ℚ)⟩,
  ⟨544529, 140751, (863958210331645166468 / 2737361991 : ℚ)⟩,
  ⟨547975, 140751, (373427807434559579668 / 1173155139 : ℚ)⟩,
  ⟨589654, 141548, (958805984849985127300 / 2737361991 : ℚ)⟩,
  ⟨597882, 141548, (2929233837653427309196 / 8212085973 : ℚ)⟩,
  ⟨624272, 141548, (3098632373761913473676 / 8212085973 : ℚ)⟩,
  ⟨635683, 141548, (352431118854409634092 / 912453997 : ℚ)⟩,
  ⟨645009, 141548, (3231744061646781893260 / 8212085973 : ℚ)⟩,
  ⟨648322, 141548, (1084336783339471881092 / 2737361991 : ℚ)⟩,
  ⟨(2415397464 / 3721 : ℚ), 141548, (12123652807600729492327660 / 30557171905533 : ℚ)⟩,
  ⟨690075, 141548, (3521024638693581343372 / 8212085973 : ℚ)⟩
]
private theorem p0_raw_pointwise : p0_raw.Pointwise :=
  pointwise_of_checked p0_raw p0_raw_chTab p0_raw_chRun p0_raw_frame p0_raw_v0 p0_raw_rest 84641172540468008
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 21 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 19 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 61 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 55 (by decide)).trans (by decide +kernel))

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
  · exact height_from_critical_near (p0_raw.degreeRate 0) (p0_raw.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 1) (p0_raw.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 2) (p0_raw.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 3) (p0_raw.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 4) (p0_raw.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 5) (p0_raw.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 6) (p0_raw.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 7) (p0_raw.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 8) (p0_raw.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 9) (p0_raw.heightRate 9) 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 10) (p0_raw.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 11) (p0_raw.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 12) (p0_raw.heightRate 12) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 13) (p0_raw.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 14) (p0_raw.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 15) (p0_raw.heightRate 15) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 16) (p0_raw.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 17) (p0_raw.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 18) (p0_raw.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 19) (p0_raw.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

section Prof_p1_t234
def p1_t234 : Profile where
  helperShape := ![⟨310, 430, 95, 5523⟩, ⟨365, 506, 113, 6721⟩, ⟨483, 670, 149, 7928⟩, ⟨901, 1250, 280, 14953⟩, ⟨2100, 2928, 662, 35866⟩]
  historyTable := [
    ![13260, 147784, 690075, 3502776],
    ![8382, 105562, 516096, 2580864],
    ![4007, 51191, 516096, 2580864],
    ![3277, 38584, 308565, 1587362],
    ![2261, 26497, 209088, 963748],
    ![1307, 15497, 136003, 704958],
    ![1307, 15497, 136003, 704958],
    ![1240, 15497, 133345, 704958],
    ![728, 9681, 96884, 572252],
    ![435, 8817, 92193, 572252],
    ![435, 6568, 61142, 296085],
    ![435, 6568, 61142, 296085],
    ![435, 5818, 51945, 248632],
    ![351, 5818, 51945, 248632],
    ![260, 5818, 51945, 248632],
    ![260, 4454, 41660, 188036],
    ![260, 4454, 41660, 188036],
    ![260, 4454, 41660, 188036],
    ![260, 4259, 40135, 188036],
    ![260, 4259, 40135, 188036],
    ![260, (126581982 / 29929 : ℚ), (154579304 / 3969 : ℚ), (2503375068 / 15625 : ℚ)]
  ]
  degreeRates := [225178047, 156140136, 135336311, 92058505, 62884257, 77400560, 77400560, 70910410, 47403874, 40871085, 59990550, 59990550, 54962540, 69186460, 56896338, 79491840, 93993688, 93993688, 115540860, 136636272, 186954576]
  heightRates := [1658799, 2474517, 2883525, 4328541, 6426427, 5185800, 5185800, 5676064, 8587850, 9991472, 6746587, 6746587, 7378695, 5821147, 7123959, 5040800, 4230570, 4230570, 3401527, 2854911, 2035820]
  retainedCredit := ![99239228032320, 1693668471204, 271359636192, 5709570720]
  lossCap := 132734789391438548
  prefixCap := 134254901924950695
  degCap := 260
  widCap := 4229

private def p1_t234_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6721, 393, 113, 0],
  ![6721, 393, 113, 0],
  ![7928, 521, 149, 0],
  ![7928, 521, 149, 0],
  ![7928, 521, 149, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![29906, 1940, 560, 0],
  ![29906, 1940, 560, 0],
  ![33532, 1940, 560, 0],
  ![61582, 2266, 662, 0],
  ![61582, 2266, 662, 0],
  ![61582, 3880, 1120, 0],
  ![71732, 4532, 1324, 0],
  ![71732, 4532, 1324, 0],
  ![89718, 5820, 1680, 0],
  ![107598, 6798, 1986, 0],
  ![530820, 6798, 1986, 0]
]
private def p1_t234_seedTab (i : ℕ) : Mass := p1_t234_seedTabList.getD i (fun _ => 0)
private theorem p1_t234_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p1_t234.cutWeight 0) i k = p1_t234_seedTab i k :=
  running_eq_table 21 (p1_t234.cutWeight 0) p1_t234_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p1_t234_seedLimit_eq : p1_t234.seedLimit = 536387444 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p1_t234.cutWeight 0) p1_t234.history p1_t234_seedTab p1_t234_seedRun]
  decide +kernel

private def p1_t234_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6721, 506],
  ![0, 0, 6721, 506],
  ![0, 0, 7928, 670],
  ![0, 0, 7928, 670],
  ![0, 0, 7928, 670],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 29906, 2500],
  ![0, 0, 29906, 2500],
  ![0, 0, 33532, 2500],
  ![0, 0, 61582, 2928],
  ![0, 0, 61582, 2928],
  ![0, 0, 61582, 5000],
  ![0, 0, 71732, 5856],
  ![0, 0, 71732, 5856],
  ![0, 0, 89718, 7500],
  ![0, 0, 107598, 8784],
  ![0, 0, 530820, 8784]
]
private def p1_t234_pointTab (i : ℕ) : Mass := p1_t234_pointTabList.getD i (fun _ => 0)
private theorem p1_t234_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p1_t234.cutWeight 2) i k = p1_t234_pointTab i k :=
  running_eq_table 21 (p1_t234.cutWeight 2) p1_t234_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p1_t234_pointLimit_eq : p1_t234.pointLimit = 397073995884 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p1_t234.cutWeight 2) (fun _ => p1_t234.initialMass) p1_t234_pointTab p1_t234_pointRun]
  decide +kernel

private def p1_t234_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1513421653887, 99643760550, 25445119311, 187444287],
  ![1513421653887, 99643760550, 25445119311, 279620421],
  ![1513421653887, 99643760550, 25445119311, 429645225],
  ![1513421653887, 99643760550, 25445119311, 644952609],
  ![1513421653887, 99643760550, 25445119311, 957537623],
  ![1513421653887, 162877428320, 25445119311, 1545368400],
  ![1513421653887, 162877428320, 25445119311, 1545368400],
  ![1513421653887, 162877428320, 25445119311, 1589297920],
  ![1513421653887, 174395878830, 25445119311, 2404598000],
  ![1513421653887, 189047433266, 25445119311, 2797612160],
  ![1794077388300, 318145097822, 33594708000, 3778088720],
  ![1794077388300, 318145097822, 33594708000, 3778088720],
  ![1843003891280, 354049728340, 33594708000, 4132069200],
  ![4260640579720, 515254392914, 45801436520, 4132069200],
  ![4260640579720, 515254392914, 45801436520, 4716060858],
  ![4754565934080, 609928668800, 89030860800, 5645696000],
  ![6742355227616, 729446641256, 124447642912, 5645696000],
  ![6742355227616, 729446641256, 124447642912, 5645696000],
  ![10366094877480, 977626004586, 194108644800, 5714565360],
  ![14701789594656, 1236036090834, 271359636192, 5714565360],
  ![99239228032320, 1694612799984, 271359636192, 5714565360]
]
private def p1_t234_chTab (i : ℕ) : Mass := p1_t234_chTabList.getD i (fun _ => 0)
private theorem p1_t234_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p1_t234.chargedWeight i k = p1_t234_chTab i k :=
  running_eq_table 21 p1_t234.chargedWeight p1_t234_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p1_t234_frame : Koala6978.Band2429.ExactRank.Frame :=
  ⟨Band.middle.lambda, Band.middle.mu, 147784, 690075, [(147784, 99643760550), (105562, 0), (51191, 0), (38584, 0), (26497, 0), (15497, 63233667770), (15497, 0), (15497, 0), (9681, 11518450510), (8817, 14651554436), (6568, 129097664556), (6568, 0), (5818, 35904630518), (5818, 161204664574), (5818, 0), (4454, 94674275886), (4454, 119517972456), (4454, 0), (4259, 248179363330), (4259, 258410086248), ((126581982 / 29929 : ℚ), 458576709150)], [(690075, 25445119311), (516096, 0), (516096, 0), (308565, 0), (209088, 0), (136003, 0), (136003, 0), (133345, 0), (96884, 0), (92193, 0), (61142, 8149588689), (61142, 0), (51945, 0), (51945, 12206728520), (51945, 0), (41660, 43229424280), (41660, 35416782112), (41660, 0), (40135, 69661001888), (40135, 77250991392), ((154579304 / 3969 : ℚ), 0)]⟩
private def p1_t234_v0 : Koala6978.Band2429.ExactRank.Vertex := ⟨0, 0, (6419065707514508 / 8212085973 : ℚ)⟩
private def p1_t234_rest : List Koala6978.Band2429.ExactRank.Vertex := [
  ⟨173979, (149250957875545884343 / 3209521335894016 : ℚ), 99643760550⟩,
  ⟨381510, (448230806912093712505 / 3209521335894016 : ℚ), 189047433266⟩,
  ⟨480987, 141216, (2181010966701798935180 / 8212085973 : ℚ)⟩,
  ⟨554072, 141966, (881777472788528743300 / 2737361991 : ℚ)⟩,
  ⟨556730, 141966, (295821581531910979884 / 912453997 : ℚ)⟩,
  ⟨593191, 141966, (2896438948643262253708 / 8212085973 : ℚ)⟩,
  ⟨597882, 141966, (418078668259517130260 / 1173155139 : ℚ)⟩,
  ⟨628933, 141966, (3125868371818310093452 / 8212085973 : ℚ)⟩,
  ⟨638130, 141966, (3184904307270744623756 / 8212085973 : ℚ)⟩,
  ⟨648415, 141966, (464417737307154933268 / 1173155139 : ℚ)⟩,
  ⟨649940, 141966, (1086904400408187093892 / 2737361991 : ℚ)⟩,
  ⟨(2584328371 / 3969 : ℚ), 141966, (12972046181031241369568396 / 32593769226837 : ℚ)⟩,
  ⟨690075, 141966, (3518341478856773945996 / 8212085973 : ℚ)⟩
]
private theorem p1_t234_pointwise : p1_t234.Pointwise :=
  pointwise_of_checked p1_t234 p1_t234_chTab p1_t234_chRun p1_t234_frame p1_t234_v0 p1_t234_rest 83207645463338571
    (by decide +kernel) (by decide +kernel) (by rw [p1_t234_seedLimit_eq]; decide +kernel)

private theorem p1_t234_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p1_t234.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p1_t234.movingShape j) (WideData.reserve j) true k) ≤
      p1_t234.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 58 (by decide)).trans (by decide +kernel))

private theorem p1_t234_rate_spec (i : Fin 21) :
    Band.middle.RateOK (p1_t234.degreeRate i.val) (p1_t234.heightRate i.val) ∧
    min p1_t234.seedLimit (P1_7_4.dotQ (p1_t234.cutWeight 0 i.val) (p1_t234.history i.val)) ≤ p1_t234.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p1_t234.degreeRate i.val : ℚ) ∧
      min p1_t234.seedLimit (P1_7_4.dotQ (p1_t234.cutWeight 0 i.val) (p1_t234.history i.val)) ≤ (p1_t234.degreeRate i.val : ℚ) := by
    rw [p1_t234_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p1_t234.degreeRate 0) (p1_t234.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 1) (p1_t234.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 2) (p1_t234.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 3) (p1_t234.heightRate 3) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 4) (p1_t234.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 5) (p1_t234.heightRate 5) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 6) (p1_t234.heightRate 6) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 7) (p1_t234.heightRate 7) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 8) (p1_t234.heightRate 8) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 9) (p1_t234.heightRate 9) 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 10) (p1_t234.heightRate 10) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 11) (p1_t234.heightRate 11) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 12) (p1_t234.heightRate 12) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 13) (p1_t234.heightRate 13) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 14) (p1_t234.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 15) (p1_t234.heightRate 15) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 16) (p1_t234.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 17) (p1_t234.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 18) (p1_t234.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 19) (p1_t234.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_t234.degreeRate 20) (p1_t234.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p1_t234_valid : p1_t234.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p1_t234_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p1_t234_seedLimit_eq]; decide +kernel
  rate_spec := p1_t234_rate_spec
  pointwise := p1_t234_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p1_t234_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p1_t234

section Prof_p2_tAll
def p2_tAll : Profile where
  helperShape := ![⟨310, 430, 95, 4932⟩, ⟨365, 506, 113, 5968⟩, ⟨483, 670, 149, 7928⟩, ⟨901, 1250, 280, 14953⟩, ⟨2100, 2928, 662, 35866⟩]
  historyTable := [
    ![13260, 145420, 677664, 3352071],
    ![8382, 98596, 516096, 2359296],
    ![4007, 47844, 483357, 2359296],
    ![3277, 38584, 308565, 1587362],
    ![2261, 26497, 209088, 963748],
    ![1307, 15497, 136003, 704958],
    ![1307, 15497, 136003, 704958],
    ![1240, 15497, 133345, 704958],
    ![728, 9681, 96884, 572252],
    ![435, 8817, 92193, 572252],
    ![435, 6568, 61142, 296085],
    ![435, 6568, 61142, 296085],
    ![435, 5818, 51945, 248632],
    ![351, 5818, 51945, 248632],
    ![260, 5818, 51945, 248632],
    ![260, 4454, 41660, 188036],
    ![260, 4454, 41660, 188036],
    ![260, 4454, 41660, 188036],
    ![260, 4259, 40135, 188036],
    ![260, 4259, 40135, 188036],
    ![260, (126581982 / 29929 : ℚ), (154579304 / 3969 : ℚ), (2503375068 / 15625 : ℚ)]
  ]
  degreeRates := [212861772, 147090852, 128714413, 92058505, 62884257, 77400560, 77400560, 70910410, 47403874, 40871085, 59990550, 59990550, 54962540, 69186460, 56896338, 79491840, 93993688, 93993688, 115540860, 136636272, 186954576]
  heightRates := [1760461, 2625567, 3031819, 4328541, 6426427, 5185800, 5185800, 5676064, 8587850, 9991472, 6746587, 6746587, 7378695, 5821147, 7123959, 5040800, 4230570, 4230570, 3401527, 2854911, 2035820]
  retainedCredit := ![99239228032320, 1693668471204, 271359636192, 5709570720]
  lossCap := 127271711014633230
  prefixCap := 128765371438642558
  degCap := 260
  widCap := 4229

private def p2_tAll_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5968, 393, 113, 0],
  ![5968, 393, 113, 0],
  ![7928, 521, 149, 0],
  ![7928, 521, 149, 0],
  ![7928, 521, 149, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![15856, 1042, 298, 0],
  ![29906, 1940, 560, 0],
  ![29906, 1940, 560, 0],
  ![33532, 1940, 560, 0],
  ![61582, 2266, 662, 0],
  ![61582, 2266, 662, 0],
  ![61582, 3880, 1120, 0],
  ![71732, 4532, 1324, 0],
  ![71732, 4532, 1324, 0],
  ![89718, 5820, 1680, 0],
  ![107598, 6798, 1986, 0],
  ![530820, 6798, 1986, 0]
]
private def p2_tAll_seedTab (i : ℕ) : Mass := p2_tAll_seedTabList.getD i (fun _ => 0)
private theorem p2_tAll_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p2_tAll.cutWeight 0) i k = p2_tAll_seedTab i k :=
  running_eq_table 21 (p2_tAll.cutWeight 0) p2_tAll_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p2_tAll_seedLimit_eq : p2_tAll.seedLimit = 525481420 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p2_tAll.cutWeight 0) p2_tAll.history p2_tAll_seedTab p2_tAll_seedRun]
  decide +kernel

private def p2_tAll_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5968, 506],
  ![0, 0, 5968, 506],
  ![0, 0, 7928, 670],
  ![0, 0, 7928, 670],
  ![0, 0, 7928, 670],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 15856, 1340],
  ![0, 0, 29906, 2500],
  ![0, 0, 29906, 2500],
  ![0, 0, 33532, 2500],
  ![0, 0, 61582, 2928],
  ![0, 0, 61582, 2928],
  ![0, 0, 61582, 5000],
  ![0, 0, 71732, 5856],
  ![0, 0, 71732, 5856],
  ![0, 0, 89718, 7500],
  ![0, 0, 107598, 8784],
  ![0, 0, 530820, 8784]
]
private def p2_tAll_pointTab (i : ℕ) : Mass := p2_tAll_pointTabList.getD i (fun _ => 0)
private theorem p2_tAll_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p2_tAll.cutWeight 2) i k = p2_tAll_pointTab i k :=
  running_eq_table 21 (p2_tAll.cutWeight 2) p2_tAll_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p2_tAll_pointLimit_eq : p2_tAll.pointLimit = 389162196144 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p2_tAll.cutWeight 2) (fun _ => p2_tAll.initialMass) p2_tAll_pointTab p2_tAll_pointRun]
  decide +kernel

private def p2_tAll_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1270359055296, 94161107644, 24053380236, 198932093],
  ![1270359055296, 94161107644, 24053380236, 296689071],
  ![1270359055296, 94161107644, 24053380236, 451741031],
  ![1270359055296, 94161107644, 24053380236, 644952609],
  ![1270359055296, 94161107644, 24053380236, 957537623],
  ![1270359055296, 162877428320, 24053380236, 1545368400],
  ![1270359055296, 162877428320, 24053380236, 1545368400],
  ![1270359055296, 162877428320, 24053380236, 1589297920],
  ![1270359055296, 174395878830, 24053380236, 2404598000],
  ![1270359055296, 189047433266, 24053380236, 2797612160],
  ![1794077388300, 318145097822, 33594708000, 3778088720],
  ![1794077388300, 318145097822, 33594708000, 3778088720],
  ![1843003891280, 354049728340, 33594708000, 4132069200],
  ![4260640579720, 515254392914, 45801436520, 4132069200],
  ![4260640579720, 515254392914, 45801436520, 4716060858],
  ![4754565934080, 609928668800, 89030860800, 5645696000],
  ![6742355227616, 729446641256, 124447642912, 5645696000],
  ![6742355227616, 729446641256, 124447642912, 5645696000],
  ![10366094877480, 977626004586, 194108644800, 5714565360],
  ![14701789594656, 1236036090834, 271359636192, 5714565360],
  ![99239228032320, 1694612799984, 271359636192, 5714565360]
]
private def p2_tAll_chTab (i : ℕ) : Mass := p2_tAll_chTabList.getD i (fun _ => 0)
private theorem p2_tAll_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p2_tAll.chargedWeight i k = p2_tAll_chTab i k :=
  running_eq_table 21 p2_tAll.chargedWeight p2_tAll_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p2_tAll_frame : Koala6978.Band2429.ExactRank.Frame :=
  ⟨Band.middle.lambda, Band.middle.mu, 145420, 677664, [(145420, 94161107644), (98596, 0), (47844, 0), (38584, 0), (26497, 0), (15497, 68716320676), (15497, 0), (15497, 0), (9681, 11518450510), (8817, 14651554436), (6568, 129097664556), (6568, 0), (5818, 35904630518), (5818, 161204664574), (5818, 0), (4454, 94674275886), (4454, 119517972456), (4454, 0), (4259, 248179363330), (4259, 258410086248), ((126581982 / 29929 : ℚ), 458576709150)], [(677664, 24053380236), (516096, 0), (483357, 0), (308565, 0), (209088, 0), (136003, 0), (136003, 0), (133345, 0), (96884, 0), (92193, 0), (61142, 9541327764), (61142, 0), (51945, 0), (51945, 12206728520), (51945, 0), (41660, 43229424280), (41660, 35416782112), (41660, 0), (40135, 69661001888), (40135, 77250991392), ((154579304 / 3969 : ℚ), 0)]⟩
private def p2_tAll_v0 : Koala6978.Band2429.ExactRank.Vertex := ⟨0, 0, (6419065707514508 / 8212085973 : ℚ)⟩
private def p2_tAll_rest : List Koala6978.Band2429.ExactRank.Vertex := [
  ⟨161568, (8245599817991274721 / 200595083493376 : ℚ), 94161107644⟩,
  ⟨194307, (14812882256480911585 / 200595083493376 : ℚ), 94161107644⟩,
  ⟨369099, 136603, (165823129342859755820 / 912453997 : ℚ)⟩,
  ⟨468576, 138852, (2116518844978344577676 / 8212085973 : ℚ)⟩,
  ⟨541661, 138852, (861884859548657632132 / 2737361991 : ℚ)⟩,
  ⟨544319, 138852, (41312958635993420404 / 130350571 : ℚ)⟩,
  ⟨580780, 139602, (2831946826919807896204 / 8212085973 : ℚ)⟩,
  ⟨585471, 139602, (2862058556093165554316 / 8212085973 : ℚ)⟩,
  ⟨616522, 139602, (3061376250094855735948 / 8212085973 : ℚ)⟩,
  ⟨625719, 139602, (3120412185547290266252 / 8212085973 : ℚ)⟩,
  ⟨636004, 139602, (3186432039426630175372 / 8212085973 : ℚ)⟩,
  ⟨637529, 139602, (1065407026500368974724 / 2737361991 : ℚ)⟩,
  ⟨(2535069112 / 3969 : ℚ), 139602, (12716076949910851024635020 / 32593769226837 : ℚ)⟩,
  ⟨677664, 139602, (3453849357133319588492 / 8212085973 : ℚ)⟩
]
private theorem p2_tAll_pointwise : p2_tAll.Pointwise :=
  pointwise_of_checked p2_tAll p2_tAll_chTab p2_tAll_chRun p2_tAll_frame p2_tAll_v0 p2_tAll_rest 80915296382561517
    (by decide +kernel) (by decide +kernel) (by rw [p2_tAll_seedLimit_eq]; decide +kernel)

private theorem p2_tAll_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p2_tAll.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p2_tAll.movingShape j) (WideData.reserve j) true k) ≤
      p2_tAll.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 58 (by decide)).trans (by decide +kernel))

private theorem p2_tAll_rate_spec (i : Fin 21) :
    Band.middle.RateOK (p2_tAll.degreeRate i.val) (p2_tAll.heightRate i.val) ∧
    min p2_tAll.seedLimit (P1_7_4.dotQ (p2_tAll.cutWeight 0 i.val) (p2_tAll.history i.val)) ≤ p2_tAll.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p2_tAll.degreeRate i.val : ℚ) ∧
      min p2_tAll.seedLimit (P1_7_4.dotQ (p2_tAll.cutWeight 0 i.val) (p2_tAll.history i.val)) ≤ (p2_tAll.degreeRate i.val : ℚ) := by
    rw [p2_tAll_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p2_tAll.degreeRate 0) (p2_tAll.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 1) (p2_tAll.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 2) (p2_tAll.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 3) (p2_tAll.heightRate 3) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 4) (p2_tAll.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 5) (p2_tAll.heightRate 5) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 6) (p2_tAll.heightRate 6) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 7) (p2_tAll.heightRate 7) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 8) (p2_tAll.heightRate 8) 23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 9) (p2_tAll.heightRate 9) 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 10) (p2_tAll.heightRate 10) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 11) (p2_tAll.heightRate 11) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 12) (p2_tAll.heightRate 12) 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 13) (p2_tAll.heightRate 13) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 14) (p2_tAll.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 15) (p2_tAll.heightRate 15) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 16) (p2_tAll.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 17) (p2_tAll.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 18) (p2_tAll.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 19) (p2_tAll.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_tAll.degreeRate 20) (p2_tAll.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p2_tAll_valid : p2_tAll.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p2_tAll_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p2_tAll_seedLimit_eq]; decide +kernel
  rate_spec := p2_tAll_rate_spec
  pointwise := p2_tAll_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p2_tAll_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p2_tAll

end Koala6978.Band2429.WideProfile
