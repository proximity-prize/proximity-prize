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

section Prof_p0_raw
def p0_raw : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 39591⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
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
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4742, 42830, 199347],
    ![292, 4742, 42830, 199347],
    ![292, (78743477 / 16820 : ℚ), (154446424 / 3721 : ℚ), (2760997158 / 16129 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 74939170, 113931768, 117283458, 117283458, 162344484, 167295696, 207729641]
  heightRates := [1421676, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5333842, 3440521, 3338464, 3338464, 2360942, 2278646, 1795210]
  retainedCredit := ![110267048035620, 1635117513244, 374909654736, 5212959936]
  lossCap := 164904440631216235
  prefixCap := 166608631838420180
  degCap := 292
  widCap := 4681

private def p0_raw_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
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
  ![79182, 5220, 1494, 0],
  ![79182, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![118773, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p0_raw_seedTab (i : ℕ) : Mass := p0_raw_seedTabList.getD i (fun _ => 0)
private theorem p0_raw_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p0_raw.cutWeight 0) i k = p0_raw_seedTab i k :=
  running_eq_table 21 (p0_raw.cutWeight 0) p0_raw_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p0_raw_seedLimit_eq : p0_raw.seedLimit = 641306551 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p0_raw.cutWeight 0) p0_raw.history p0_raw_seedTab p0_raw_seedRun]
  decide +kernel

private def p0_raw_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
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
  ![0, 0, 79182, 6692],
  ![0, 0, 79182, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 118773, 10038],
  ![0, 0, 530820, 10038]
]
private def p0_raw_pointTab (i : ℕ) : Mass := p0_raw_pointTabList.getD i (fun _ => 0)
private theorem p0_raw_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p0_raw.cutWeight 2) i k = p0_raw_pointTab i k :=
  running_eq_table 21 (p0_raw.cutWeight 2) p0_raw_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p0_raw_pointLimit_eq : p0_raw.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p0_raw.cutWeight 2) (fun _ => p0_raw.initialMass) p0_raw_pointTab p0_raw_pointRun]
  decide +kernel

private def p0_raw_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1806807819740, 115019796064, 30563425200, 170601120],
  ![1806807819740, 115019796064, 30563425200, 253080480],
  ![1806807819740, 115019796064, 30563425200, 378489477],
  ![1806807819740, 115019796064, 30563425200, 550701207],
  ![1806807819740, 115019796064, 30563425200, 846765213],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 200889092156, 37601353856, 1421073584],
  ![1806807819740, 200889092156, 37601353856, 2030735872],
  ![1806807819740, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3984379974],
  ![7971577943424, 835450202288, 167707562496, 5064446912],
  ![9286738771356, 868356065148, 175221486252, 5064446912],
  ![9286738771356, 868356065148, 175221486252, 5064446912],
  ![17038378284768, 1518942894504, 358456620672, 5212959936],
  ![19870211701008, 1563000872958, 374909654736, 5212959936],
  ![110267048035620, 1635117513244, 374909654736, 5212959936]
]
private def p0_raw_chTab (i : ℕ) : Mass := p0_raw_chTabList.getD i (fun _ => 0)
private theorem p0_raw_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p0_raw.chargedWeight i k = p0_raw_chTab i k :=
  running_eq_table 21 p0_raw.chargedWeight p0_raw_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p0_raw_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 64867667552), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (4974, 286486923910), (4974, 32905862860), (4974, 0), (4742, 650586829356), (4742, 44057978454), ((78743477 / 16820 : ℚ), 72116640286)], [(767142, 30563425200), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 7037928656), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (45881, 96147612852), (45881, 7513923756), (45881, 0), (42830, 183235134420), (42830, 16453034064), ((154446424 / 3721 : ℚ), 0)]⟩
private def p0_raw_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p0_raw_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨410649, (8824691771528488915 / 57845495365632 : ℚ), 200889092156⟩,
  ⟨540102, 156396, (155370050433269954353 / 520222005 : ℚ)⟩,
  ⟨611171, 156396, (184147201004250658609 / 520222005 : ℚ)⟩,
  ⟨614547, 156396, (185514205750731274033 / 520222005 : ℚ)⟩,
  ⟨659899, 156396, (203878068091486271281 / 520222005 : ℚ)⟩,
  ⟨690472, 157103, (43194272608723205693 / 104044401 : ℚ)⟩,
  ⟨705983, 157103, (222252053393930254129 / 520222005 : ℚ)⟩,
  ⟨721261, 157103, (228438397741303134001 / 520222005 : ℚ)⟩,
  ⟨724312, 157103, (45934760797165387325 / 104044401 : ℚ)⟩,
  ⟨(2700088958 / 3721 : ℚ), 157103, (856610045595035440314169 / 1935746080605 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem p0_raw_pointwise : p0_raw.Pointwise :=
  pointwise_of_checked p0_raw p0_raw_chTab p0_raw_chRun p0_raw_frame p0_raw_v0 p0_raw_rest 104177393923748610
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 56 (by decide)).trans (by decide +kernel))

private theorem p0_raw_rate_spec (i : Fin 21) :
    Band.near.RateOK (p0_raw.degreeRate i.val) (p0_raw.heightRate i.val) ∧
    min p0_raw.seedLimit (P1_7_4.dotQ (p0_raw.cutWeight 0 i.val) (p0_raw.history i.val)) ≤ p0_raw.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p0_raw.degreeRate i.val : ℚ) ∧
      min p0_raw.seedLimit (P1_7_4.dotQ (p0_raw.cutWeight 0 i.val) (p0_raw.history i.val)) ≤ (p0_raw.degreeRate i.val : ℚ) := by
    rw [p0_raw_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p0_raw.degreeRate 0) (p0_raw.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 1) (p0_raw.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 2) (p0_raw.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 3) (p0_raw.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 4) (p0_raw.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 5) (p0_raw.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 6) (p0_raw.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 7) (p0_raw.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 8) (p0_raw.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 9) (p0_raw.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 10) (p0_raw.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 11) (p0_raw.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 12) (p0_raw.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 13) (p0_raw.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 14) (p0_raw.heightRate 14) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 15) (p0_raw.heightRate 15) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 16) (p0_raw.heightRate 16) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 17) (p0_raw.heightRate 17) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 18) (p0_raw.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 19) (p0_raw.heightRate 19) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 20) (p0_raw.heightRate 20) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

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

section Prof_p1_killH0
def p1_killH0 : Profile where
  helperShape := ![⟨384, 532, 120, 7094⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 39591⟩]
  historyTable := [
    ![14093, 175018, 815195, 4577885],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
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
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4742, 42830, 199347],
    ![292, 4742, 42830, 199347],
    ![292, (78743477 / 16820 : ℚ), (154446424 / 3721 : ℚ), (2760997158 / 16129 : ℚ)]
  ]
  degreeRates := [269906558, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 74939170, 113931768, 117283458, 117283458, 162344484, 167295696, 207729641]
  heightRates := [1343881, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5333842, 3440521, 3338464, 3338464, 2360942, 2278646, 1795210]
  retainedCredit := ![110267048035620, 1635117513244, 374909654736, 5212959936]
  lossCap := 178751175987220528
  prefixCap := 180557796242266173
  degCap := 292
  widCap := 4681

private def p1_killH0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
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
  ![79182, 5220, 1494, 0],
  ![79182, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![118773, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p1_killH0_seedTab (i : ℕ) : Mass := p1_killH0_seedTabList.getD i (fun _ => 0)
private theorem p1_killH0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p1_killH0.cutWeight 0) i k = p1_killH0_seedTab i k :=
  running_eq_table 21 (p1_killH0.cutWeight 0) p1_killH0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p1_killH0_seedLimit_eq : p1_killH0.seedLimit = 656517899 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p1_killH0.cutWeight 0) p1_killH0.history p1_killH0_seedTab p1_killH0_seedRun]
  decide +kernel

private def p1_killH0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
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
  ![0, 0, 79182, 6692],
  ![0, 0, 79182, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 118773, 10038],
  ![0, 0, 530820, 10038]
]
private def p1_killH0_pointTab (i : ℕ) : Mass := p1_killH0_pointTabList.getD i (fun _ => 0)
private theorem p1_killH0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p1_killH0.cutWeight 2) i k = p1_killH0_pointTab i k :=
  running_eq_table 21 (p1_killH0.cutWeight 2) p1_killH0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p1_killH0_pointLimit_eq : p1_killH0.pointLimit = 478674619530 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p1_killH0.cutWeight 2) (fun _ => p1_killH0.initialMass) p1_killH0_pointTab p1_killH0_pointRun]
  decide +kernel

private def p1_killH0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1914717122452, 120734993710, 32388786960, 161265720],
  ![1914717122452, 120734993710, 32388786960, 253080480],
  ![1914717122452, 120734993710, 32388786960, 378489477],
  ![1914717122452, 120734993710, 32388786960, 550701207],
  ![1914717122452, 120734993710, 32388786960, 846765213],
  ![1914717122452, 179887463616, 32388786960, 1327933632],
  ![1914717122452, 179887463616, 32388786960, 1327933632],
  ![1914717122452, 200889092156, 37601353856, 1421073584],
  ![1914717122452, 200889092156, 37601353856, 2030735872],
  ![1914717122452, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3984379974],
  ![7971577943424, 835450202288, 167707562496, 5064446912],
  ![9286738771356, 868356065148, 175221486252, 5064446912],
  ![9286738771356, 868356065148, 175221486252, 5064446912],
  ![17038378284768, 1518942894504, 358456620672, 5212959936],
  ![19870211701008, 1563000872958, 374909654736, 5212959936],
  ![110267048035620, 1635117513244, 374909654736, 5212959936]
]
private def p1_killH0_chTab (i : ℕ) : Mass := p1_killH0_chTabList.getD i (fun _ => 0)
private theorem p1_killH0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p1_killH0.chargedWeight i k = p1_killH0_chTab i k :=
  running_eq_table 21 p1_killH0.chargedWeight p1_killH0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p1_killH0_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 175018, 815195, [(175018, 120734993710), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 59152469906), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (4974, 286486923910), (4974, 32905862860), (4974, 0), (4742, 650586829356), (4742, 44057978454), ((78743477 / 16820 : ℚ), 72116640286)], [(815195, 32388786960), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 5212566896), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (45881, 96147612852), (45881, 7513923756), (45881, 0), (42830, 183235134420), (42830, 16453034064), ((154446424 / 3721 : ℚ), 0)]⟩
private def p1_killH0_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p1_killH0_rest : List Research6970.ExactRank.Vertex := [
  ⟨238955, (33948696834097182379 / 404918467559424 : ℚ), 120734993710⟩,
  ⟨245127, (36447853615873947307 / 404918467559424 : ℚ), 120734993710⟩,
  ⟨458702, 167440, (117937767618206562097 / 520222005 : ℚ)⟩,
  ⟨588155, 167440, (170355677999176677169 / 520222005 : ℚ)⟩,
  ⟨659224, 167440, (39826565714031476285 / 104044401 : ℚ)⟩,
  ⟨662600, 167440, (200499833316637996849 / 520222005 : ℚ)⟩,
  ⟨707952, 168147, (218577418300828481329 / 520222005 : ℚ)⟩,
  ⟨738525, 168147, (230956990609522751281 / 520222005 : ℚ)⟩,
  ⟨754036, 168147, (47447536191967395389 / 104044401 : ℚ)⟩,
  ⟨769314, 168147, (243424025307209856817 / 520222005 : ℚ)⟩,
  ⟨772365, 168147, (244659431551733659441 / 520222005 : ℚ)⟩,
  ⟨(2878894171 / 3721 : ℚ), 168147, (182474313153554871182501 / 387149216121 : ℚ)⟩,
  ⟨815195, 168147, (262002089517303789361 / 520222005 : ℚ)⟩
]
private theorem p1_killH0_pointwise : p1_killH0.Pointwise :=
  pointwise_of_checked p1_killH0 p1_killH0_chTab p1_killH0_chRun p1_killH0_frame p1_killH0_v0 p1_killH0_rest 115268744471502315
    (by decide +kernel) (by decide +kernel) (by rw [p1_killH0_seedLimit_eq]; decide +kernel)

private theorem p1_killH0_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p1_killH0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p1_killH0.movingShape j) (WideData.reserve j) true k) ≤
      p1_killH0.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 56 (by decide)).trans (by decide +kernel))

private theorem p1_killH0_rate_spec (i : Fin 21) :
    Band.near.RateOK (p1_killH0.degreeRate i.val) (p1_killH0.heightRate i.val) ∧
    min p1_killH0.seedLimit (P1_7_4.dotQ (p1_killH0.cutWeight 0 i.val) (p1_killH0.history i.val)) ≤ p1_killH0.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p1_killH0.degreeRate i.val : ℚ) ∧
      min p1_killH0.seedLimit (P1_7_4.dotQ (p1_killH0.cutWeight 0 i.val) (p1_killH0.history i.val)) ≤ (p1_killH0.degreeRate i.val : ℚ) := by
    rw [p1_killH0_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p1_killH0.degreeRate 0) (p1_killH0.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 1) (p1_killH0.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 2) (p1_killH0.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 3) (p1_killH0.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 4) (p1_killH0.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 5) (p1_killH0.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 6) (p1_killH0.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 7) (p1_killH0.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 8) (p1_killH0.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 9) (p1_killH0.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 10) (p1_killH0.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 11) (p1_killH0.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 12) (p1_killH0.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 13) (p1_killH0.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 14) (p1_killH0.heightRate 14) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 15) (p1_killH0.heightRate 15) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 16) (p1_killH0.heightRate 16) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 17) (p1_killH0.heightRate 17) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 18) (p1_killH0.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 19) (p1_killH0.heightRate 19) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 20) (p1_killH0.heightRate 20) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p1_killH0_valid : p1_killH0.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p1_killH0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p1_killH0_seedLimit_eq]; decide +kernel
  rate_spec := p1_killH0_rate_spec
  pointwise := p1_killH0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p1_killH0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p1_killH0

section Prof_p2_killH1
def p2_killH1 : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨506, 701, 157, 9219⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 39591⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![11626, 152590, 687752, 3952647],
    ![5558, 73874, 678960, 3556996],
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
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4742, 42830, 199347],
    ![292, 4742, 42830, 199347],
    ![292, (78743477 / 16820 : ℚ), (154446424 / 3721 : ℚ), (2760997158 / 16129 : ℚ)]
  ]
  degreeRates := [333205407, 298166118, 198023378, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 74939170, 113931768, 117283458, 117283458, 162344484, 167295696, 207729641]
  heightRates := [1032986, 1199354, 1893788, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5333842, 3440521, 3338464, 3338464, 2360942, 2278646, 1795210]
  retainedCredit := ![110267048035620, 1635117513244, 374909654736, 5212959936]
  lossCap := 181184926565660243
  prefixCap := 182889181662384904
  degCap := 292
  widCap := 4681

private def p2_killH1_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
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
  ![79182, 5220, 1494, 0],
  ![79182, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![118773, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p2_killH1_seedTab (i : ℕ) : Mass := p2_killH1_seedTabList.getD i (fun _ => 0)
private theorem p2_killH1_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p2_killH1.cutWeight 0) i k = p2_killH1_seedTab i k :=
  running_eq_table 21 (p2_killH1.cutWeight 0) p2_killH1_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p2_killH1_seedLimit_eq : p2_killH1.seedLimit = 682250000 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p2_killH1.cutWeight 0) p2_killH1.history p2_killH1_seedTab p2_killH1_seedRun]
  decide +kernel

private def p2_killH1_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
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
  ![0, 0, 79182, 6692],
  ![0, 0, 79182, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 118773, 10038],
  ![0, 0, 530820, 10038]
]
private def p2_killH1_pointTab (i : ℕ) : Mass := p2_killH1_pointTabList.getD i (fun _ => 0)
private theorem p2_killH1_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p2_killH1.cutWeight 2) i k = p2_killH1_pointTab i k :=
  running_eq_table 21 (p2_killH1.cutWeight 2) p2_killH1_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p2_killH1_pointLimit_eq : p2_killH1.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p2_killH1.cutWeight 2) (fun _ => p2_killH1.initialMass) p2_killH1_pointTab p2_killH1_pointRun]
  decide +kernel

private def p2_killH1_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![3071820647133, 190786839342, 52313248899, 162178802],
  ![3071820647133, 190786839342, 52313248899, 188298578],
  ![3071820647133, 190786839342, 52313248899, 297324716],
  ![3071820647133, 190786839342, 52313248899, 550701207],
  ![3071820647133, 190786839342, 52313248899, 846765213],
  ![3071820647133, 190786839342, 52313248899, 1327933632],
  ![3071820647133, 190786839342, 52313248899, 1327933632],
  ![3071820647133, 200889092156, 52313248899, 1421073584],
  ![3071820647133, 200889092156, 52313248899, 2030735872],
  ![3071820647133, 200889092156, 52313248899, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3984379974],
  ![7971577943424, 835450202288, 167707562496, 5064446912],
  ![9286738771356, 868356065148, 175221486252, 5064446912],
  ![9286738771356, 868356065148, 175221486252, 5064446912],
  ![17038378284768, 1518942894504, 358456620672, 5212959936],
  ![19870211701008, 1563000872958, 374909654736, 5212959936],
  ![110267048035620, 1635117513244, 374909654736, 5212959936]
]
private def p2_killH1_chTab (i : ℕ) : Mass := p2_killH1_chTabList.getD i (fun _ => 0)
private theorem p2_killH1_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p2_killH1.chargedWeight i k = p2_killH1_chTab i k :=
  running_eq_table 21 p2_killH1.chargedWeight p2_killH1_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p2_killH1_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 190786839342), (152590, 0), (73874, 0), (44713, 0), (30596, 0), (17828, 0), (17828, 0), (17828, 10102252814), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (4974, 286486923910), (4974, 32905862860), (4974, 0), (4742, 650586829356), (4742, 44057978454), ((78743477 / 16820 : ℚ), 72116640286)], [(767142, 52313248899), (687752, 0), (678960, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 0), (107243, 0), (107243, 0), (76670, 17241939453), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (45881, 96147612852), (45881, 7513923756), (45881, 0), (42830, 183235134420), (42830, 16453034064), ((154446424 / 3721 : ℚ), 0)]⟩
private def p2_killH1_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p2_killH1_rest : List Research6970.ExactRank.Vertex := [
  ⟨79390, 0, (32146882059456280369 / 520222005 : ℚ)⟩,
  ⟨88182, 0, (35706925226238736177 / 520222005 : ℚ)⟩,
  ⟨410649, (8824691771528488915 / 57845495365632 : ℚ), 200889092156⟩,
  ⟨540102, 156396, (155370050433269954353 / 520222005 : ℚ)⟩,
  ⟨611171, 156396, (184147201004250658609 / 520222005 : ℚ)⟩,
  ⟨614547, 156396, (185514205750731274033 / 520222005 : ℚ)⟩,
  ⟨659899, 156396, (203878068091486271281 / 520222005 : ℚ)⟩,
  ⟨690472, 157103, (43194272608723205693 / 104044401 : ℚ)⟩,
  ⟨705983, 157103, (222252053393930254129 / 520222005 : ℚ)⟩,
  ⟨721261, 157103, (228438397741303134001 / 520222005 : ℚ)⟩,
  ⟨724312, 157103, (45934760797165387325 / 104044401 : ℚ)⟩,
  ⟨(2700088958 / 3721 : ℚ), 157103, (856610045595035440314169 / 1935746080605 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem p2_killH1_pointwise : p2_killH1.Pointwise :=
  pointwise_of_checked p2_killH1 p2_killH1_chTab p2_killH1_chRun p2_killH1_frame p2_killH1_v0 p2_killH1_rest 104177393923748610
    (by decide +kernel) (by decide +kernel) (by rw [p2_killH1_seedLimit_eq]; decide +kernel)

private theorem p2_killH1_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p2_killH1.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p2_killH1.movingShape j) (WideData.reserve j) true k) ≤
      p2_killH1.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 56 (by decide)).trans (by decide +kernel))

private theorem p2_killH1_rate_spec (i : Fin 21) :
    Band.near.RateOK (p2_killH1.degreeRate i.val) (p2_killH1.heightRate i.val) ∧
    min p2_killH1.seedLimit (P1_7_4.dotQ (p2_killH1.cutWeight 0 i.val) (p2_killH1.history i.val)) ≤ p2_killH1.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p2_killH1.degreeRate i.val : ℚ) ∧
      min p2_killH1.seedLimit (P1_7_4.dotQ (p2_killH1.cutWeight 0 i.val) (p2_killH1.history i.val)) ≤ (p2_killH1.degreeRate i.val : ℚ) := by
    rw [p2_killH1_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p2_killH1.degreeRate 0) (p2_killH1.heightRate 0) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 1) (p2_killH1.heightRate 1) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 2) (p2_killH1.heightRate 2) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 3) (p2_killH1.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 4) (p2_killH1.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 5) (p2_killH1.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 6) (p2_killH1.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 7) (p2_killH1.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 8) (p2_killH1.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 9) (p2_killH1.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 10) (p2_killH1.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 11) (p2_killH1.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 12) (p2_killH1.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 13) (p2_killH1.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 14) (p2_killH1.heightRate 14) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 15) (p2_killH1.heightRate 15) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 16) (p2_killH1.heightRate 16) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 17) (p2_killH1.heightRate 17) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 18) (p2_killH1.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 19) (p2_killH1.heightRate 19) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 20) (p2_killH1.heightRate 20) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p2_killH1_valid : p2_killH1.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p2_killH1_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p2_killH1_seedLimit_eq]; decide +kernel
  rate_spec := p2_killH1_rate_spec
  pointwise := p2_killH1_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p2_killH1_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p2_killH1

section Prof_p3_killH2
def p3_killH2 : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨680, 945, 211, 22000⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 39591⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3195, 56676, 420365, 2904000],
    ![1847, 34550, 288357, 1462389],
    ![1847, 34550, 288357, 1462389],
    ![1752, 34223, 229422, 1462389],
    ![966, 12438, 107243, 668143],
    ![523, 11117, 107243, 668143],
    ![523, 7578, 76670, 325715],
    ![523, 7578, 76670, 325715],
    ![523, 6871, 61159, 275255],
    ![443, 6871, 61159, 275255],
    ![292, 6871, 61159, 275255],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4742, 42830, 199347],
    ![292, 4742, 42830, 199347],
    ![292, (78743477 / 16820 : ℚ), (154446424 / 3721 : ℚ), (2760997158 / 16129 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 254988532, 254988532, 200587199, 253674054, 253674054, 159734295, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 74939170, 113931768, 117283458, 117283458, 162344484, 167295696, 207729641]
  heightRates := [1421676, 2109004, 1420176, 1420176, 1862881, 1426899, 1426899, 2404327, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5333842, 3440521, 3338464, 3338464, 2360942, 2278646, 1795210]
  retainedCredit := ![110267048035620, 1635117513244, 374909654736, 5212959936]
  lossCap := 188618613106396563
  prefixCap := 190323483746281579
  degCap := 292
  widCap := 4681

private def p3_killH2_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![22000, 734, 211, 0],
  ![22000, 734, 211, 0],
  ![22000, 734, 211, 0],
  ![44000, 1468, 422, 0],
  ![44000, 1468, 422, 0],
  ![44000, 1468, 422, 0],
  ![44000, 1468, 422, 0],
  ![44000, 1468, 422, 0],
  ![44000, 2610, 736, 0],
  ![44000, 2610, 736, 0],
  ![44000, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![79182, 5220, 1494, 0],
  ![79182, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![118773, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p3_killH2_seedTab (i : ℕ) : Mass := p3_killH2_seedTabList.getD i (fun _ => 0)
private theorem p3_killH2_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p3_killH2.cutWeight 0) i k = p3_killH2_seedTab i k :=
  running_eq_table 21 (p3_killH2.cutWeight 0) p3_killH2_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p3_killH2_seedLimit_eq : p3_killH2.seedLimit = 786324689 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p3_killH2.cutWeight 0) p3_killH2.history p3_killH2_seedTab p3_killH2_seedRun]
  decide +kernel

private def p3_killH2_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 22000, 945],
  ![0, 0, 22000, 945],
  ![0, 0, 22000, 945],
  ![0, 0, 44000, 1890],
  ![0, 0, 44000, 1890],
  ![0, 0, 44000, 1890],
  ![0, 0, 44000, 1890],
  ![0, 0, 44000, 1890],
  ![0, 0, 44000, 3346],
  ![0, 0, 44000, 3346],
  ![0, 0, 44000, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 79182, 6692],
  ![0, 0, 79182, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 118773, 10038],
  ![0, 0, 530820, 10038]
]
private def p3_killH2_pointTab (i : ℕ) : Mass := p3_killH2_pointTabList.getD i (fun _ => 0)
private theorem p3_killH2_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p3_killH2.cutWeight 2) i k = p3_killH2_pointTab i k :=
  running_eq_table 21 (p3_killH2.cutWeight 2) p3_killH2_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p3_killH2_pointLimit_eq : p3_killH2.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p3_killH2.cutWeight 2) (fun _ => p3_killH2.initialMass) p3_killH2_pointTab p3_killH2_pointRun]
  decide +kernel

private def p3_killH2_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1806807819740, 115019796064, 30563425200, 170601120],
  ![1806807819740, 115019796064, 30563425200, 253080480],
  ![5609747704000, 218405454488, 53802580252, 299657136],
  ![5609747704000, 218405454488, 53802580252, 299657136],
  ![5609747704000, 218405454488, 53802580252, 393067891],
  ![11161658376000, 435177067272, 107050450788, 602151378],
  ![11161658376000, 435177067272, 107050450788, 602151378],
  ![11161658376000, 435177067272, 107050450788, 884792336],
  ![11161658376000, 435177067272, 107050450788, 2030735872],
  ![11161658376000, 435177067272, 107050450788, 2345994848],
  ![11161658376000, 435177067272, 107050450788, 3081604032],
  ![11161658376000, 435177067272, 107050450788, 3081604032],
  ![11161658376000, 435177067272, 107050450788, 3470254720],
  ![11161658376000, 548963278378, 107050450788, 3470254720],
  ![11161658376000, 548963278378, 107050450788, 3984379974],
  ![11161658376000, 835450202288, 167707562496, 5064446912],
  ![11161658376000, 868356065148, 175221486252, 5064446912],
  ![11161658376000, 868356065148, 175221486252, 5064446912],
  ![17038378284768, 1518942894504, 358456620672, 5212959936],
  ![19870211701008, 1563000872958, 374909654736, 5212959936],
  ![110267048035620, 1635117513244, 374909654736, 5212959936]
]
private def p3_killH2_chTab (i : ℕ) : Mass := p3_killH2_chTabList.getD i (fun _ => 0)
private theorem p3_killH2_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p3_killH2.chargedWeight i k = p3_killH2_chTab i k :=
  running_eq_table 21 p3_killH2.chargedWeight p3_killH2_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p3_killH2_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 103385658424), (56676, 0), (56676, 0), (34550, 216771612784), (34550, 0), (34223, 0), (12438, 0), (11117, 0), (7578, 0), (7578, 0), (6871, 0), (6871, 113786211106), (6871, 0), (4974, 286486923910), (4974, 32905862860), (4974, 0), (4742, 650586829356), (4742, 44057978454), ((78743477 / 16820 : ℚ), 72116640286)], [(767142, 30563425200), (576240, 0), (570068, 23239155052), (570068, 0), (420365, 0), (288357, 53247870536), (288357, 0), (229422, 0), (107243, 0), (107243, 0), (76670, 0), (76670, 0), (61159, 0), (61159, 0), (61159, 0), (45881, 60657111708), (45881, 7513923756), (45881, 0), (42830, 183235134420), (42830, 16453034064), ((154446424 / 3721 : ℚ), 0)]⟩
private def p3_killH2_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p3_killH2_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨346777, 107298, (19393974922515381821 / 104044401 : ℚ)⟩,
  ⟨478785, 129424, (141463125664941537073 / 520222005 : ℚ)⟩,
  ⟨537720, 129424, (165326995550556190513 / 520222005 : ℚ)⟩,
  ⟨659899, 129424, (214799528998499055409 / 520222005 : ℚ)⟩,
  ⟨690472, (53196582586344496777 / 404918467559424 : ℚ), 435177067272⟩,
  ⟨705983, (59477272936658722441 / 404918467559424 : ℚ), 435177067272⟩,
  ⟨721261, 157103, (228438397741303134001 / 520222005 : ℚ)⟩,
  ⟨724312, 157103, (45934760797165387325 / 104044401 : ℚ)⟩,
  ⟨(2700088958 / 3721 : ℚ), 157103, (856610045595035440314169 / 1935746080605 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem p3_killH2_pointwise : p3_killH2.Pointwise :=
  pointwise_of_checked p3_killH2 p3_killH2_chTab p3_killH2_chRun p3_killH2_frame p3_killH2_v0 p3_killH2_rest 105300294393759941
    (by decide +kernel) (by decide +kernel) (by rw [p3_killH2_seedLimit_eq]; decide +kernel)

private theorem p3_killH2_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p3_killH2.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p3_killH2.movingShape j) (WideData.reserve j) true k) ≤
      p3_killH2.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 56 (by decide)).trans (by decide +kernel))

private theorem p3_killH2_rate_spec (i : Fin 21) :
    Band.near.RateOK (p3_killH2.degreeRate i.val) (p3_killH2.heightRate i.val) ∧
    min p3_killH2.seedLimit (P1_7_4.dotQ (p3_killH2.cutWeight 0 i.val) (p3_killH2.history i.val)) ≤ p3_killH2.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p3_killH2.degreeRate i.val : ℚ) ∧
      min p3_killH2.seedLimit (P1_7_4.dotQ (p3_killH2.cutWeight 0 i.val) (p3_killH2.history i.val)) ≤ (p3_killH2.degreeRate i.val : ℚ) := by
    rw [p3_killH2_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p3_killH2.degreeRate 0) (p3_killH2.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 1) (p3_killH2.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 2) (p3_killH2.heightRate 2) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 3) (p3_killH2.heightRate 3) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 4) (p3_killH2.heightRate 4) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 5) (p3_killH2.heightRate 5) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 6) (p3_killH2.heightRate 6) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 7) (p3_killH2.heightRate 7) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 8) (p3_killH2.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 9) (p3_killH2.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 10) (p3_killH2.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 11) (p3_killH2.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 12) (p3_killH2.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 13) (p3_killH2.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 14) (p3_killH2.heightRate 14) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 15) (p3_killH2.heightRate 15) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 16) (p3_killH2.heightRate 16) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 17) (p3_killH2.heightRate 17) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 18) (p3_killH2.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 19) (p3_killH2.heightRate 19) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p3_killH2.degreeRate 20) (p3_killH2.heightRate 20) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p3_killH2_valid : p3_killH2.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p3_killH2_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p3_killH2_seedLimit_eq]; decide +kernel
  rate_spec := p3_killH2_rate_spec
  pointwise := p3_killH2_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p3_killH2_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p3_killH2

section Prof_p4_killH3
def p4_killH3 : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1400, 1946, 434, 30000⟩, ⟨2387, 3322, 747, 39591⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3439, 44713, 356493, 2021010],
    ![2373, 30596, 227040, 1216908],
    ![1372, 17828, 155971, 882443],
    ![1372, 17828, 155971, 882443],
    ![1301, 17828, 152595, 882443],
    ![1130, 17751, 147053, 882443],
    ![612, 14768, 137343, 882443],
    ![612, 11211, 98153, 468165],
    ![612, 11211, 98153, 468165],
    ![612, 10153, 80682, 413133],
    ![518, 10153, 80682, 413133],
    ![292, 10153, 80682, 413133],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4742, 42830, 199347],
    ![292, 4742, 42830, 199347],
    ![292, (78743477 / 16820 : ℚ), (154446424 / 3721 : ℚ), (2760997158 / 16129 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 132212166, 124560514, 100296078, 155818868, 155818868, 137454648, 124319633, 97974001, 144772168, 117283458, 117283458, 207108744, 167295696, 207729641]
  heightRates := [1421676, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 2939824, 3135101, 3941000, 2469407, 2469407, 2824917, 3141832, 4038975, 2664529, 3338464, 3338464, 1800313, 2278646, 1795210]
  retainedCredit := ![110267048035620, 2202946865568, 539311169376, 5106445686]
  lossCap := 179580312943309007
  prefixCap := 181295066815778344
  degCap := 292
  widCap := 4681

private def p4_killH3_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![9219, 544, 157, 0],
  ![18438, 1088, 314, 0],
  ![18438, 1088, 314, 0],
  ![30000, 1512, 434, 0],
  ![30000, 1512, 434, 0],
  ![30000, 1512, 434, 0],
  ![60000, 3024, 868, 0],
  ![60000, 3024, 868, 0],
  ![60000, 3024, 868, 0],
  ![73178, 3024, 868, 0],
  ![73178, 3024, 868, 0],
  ![120000, 6048, 1736, 0],
  ![120000, 6048, 1736, 0],
  ![120000, 6048, 1736, 0],
  ![180000, 9072, 2604, 0],
  ![180000, 9072, 2604, 0],
  ![530820, 9072, 2604, 0]
]
private def p4_killH3_seedTab (i : ℕ) : Mass := p4_killH3_seedTabList.getD i (fun _ => 0)
private theorem p4_killH3_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p4_killH3.cutWeight 0) i k = p4_killH3_seedTab i k :=
  running_eq_table 21 (p4_killH3.cutWeight 0) p4_killH3_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p4_killH3_seedLimit_eq : p4_killH3.seedLimit = 704758373 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p4_killH3.cutWeight 0) p4_killH3.history p4_killH3_seedTab p4_killH3_seedRun]
  decide +kernel

private def p4_killH3_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 9219, 701],
  ![0, 0, 18438, 1402],
  ![0, 0, 18438, 1402],
  ![0, 0, 30000, 1946],
  ![0, 0, 30000, 1946],
  ![0, 0, 30000, 1946],
  ![0, 0, 60000, 3892],
  ![0, 0, 60000, 3892],
  ![0, 0, 60000, 3892],
  ![0, 0, 73178, 3892],
  ![0, 0, 73178, 3892],
  ![0, 0, 120000, 7784],
  ![0, 0, 120000, 7784],
  ![0, 0, 120000, 7784],
  ![0, 0, 180000, 11676],
  ![0, 0, 180000, 11676],
  ![0, 0, 530820, 11676]
]
private def p4_killH3_pointTab (i : ℕ) : Mass := p4_killH3_pointTabList.getD i (fun _ => 0)
private theorem p4_killH3_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p4_killH3.cutWeight 2) i k = p4_killH3_pointTab i k :=
  running_eq_table 21 (p4_killH3.cutWeight 2) p4_killH3_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p4_killH3_pointLimit_eq : p4_killH3.pointLimit = 456648223620 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p4_killH3.cutWeight 2) (fun _ => p4_killH3.initialMass) p4_killH3_pointTab p4_killH3_pointRun]
  decide +kernel

private def p4_killH3_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1806807819740, 115019796064, 30563425200, 170601120],
  ![1806807819740, 115019796064, 30563425200, 253080480],
  ![1806807819740, 115019796064, 30563425200, 378489477],
  ![1806807819740, 115019796064, 30563425200, 550701207],
  ![1806807819740, 115019796064, 30563425200, 846765213],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![3966364980000, 288099514992, 57380080044, 1327933632],
  ![3966364980000, 288099514992, 57380080044, 1360633834],
  ![3966364980000, 288099514992, 57380080044, 1710394000],
  ![9349132080000, 619360676832, 135250777424, 2143445276],
  ![9349132080000, 619360676832, 135250777424, 2143445276],
  ![9349132080000, 619360676832, 135250777424, 2452027956],
  ![9349132080000, 619360676832, 135250777424, 2452027956],
  ![9349132080000, 619360676832, 135250777424, 3017114325],
  ![17372660160000, 1195325552064, 251324483648, 4625622344],
  ![17372660160000, 1195325552064, 251324483648, 4987665216],
  ![17372660160000, 1195325552064, 251324483648, 4987665216],
  ![37279573920000, 2202946865568, 539311169376, 4987665216],
  ![37279573920000, 2202946865568, 539311169376, 5106445686],
  ![110267048035620, 2202946865568, 539311169376, 5106445686]
]
private def p4_killH3_chTab (i : ℕ) : Mass := p4_killH3_chTabList.getD i (fun _ => 0)
private theorem p4_killH3_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p4_killH3.chargedWeight i k = p4_killH3_chTab i k :=
  running_eq_table 21 p4_killH3.chargedWeight p4_killH3_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p4_killH3_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 64867667552), (17828, 0), (17828, 108212051376), (17751, 0), (14768, 0), (11211, 331261161840), (11211, 0), (10153, 0), (10153, 0), (10153, 0), (4974, 575964875232), (4974, 0), (4974, 0), (4742, 1007621313504), (4742, 0), ((78743477 / 16820 : ℚ), 0)], [(767142, 30563425200), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 26816654844), (147053, 0), (137343, 0), (98153, 77870697380), (98153, 0), (80682, 0), (80682, 0), (80682, 0), (45881, 116073706224), (45881, 0), (45881, 0), (42830, 287986685728), (42830, 0), ((154446424 / 3721 : ℚ), 0)]⟩
private def p4_killH3_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p4_killH3_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨410649, 146146, (107102554344783935281 / 520222005 : ℚ)⟩,
  ⟨540102, 152763, (31368223845182668349 / 104044401 : ℚ)⟩,
  ⟨611171, 152763, (185618269796894046001 / 520222005 : ℚ)⟩,
  ⟨614547, 152763, (37397054908674932285 / 104044401 : ℚ)⟩,
  ⟨620089, 152763, (189229332690588989233 / 520222005 : ℚ)⟩,
  ⟨629799, 152763, (193161091010590996273 / 520222005 : ℚ)⟩,
  ⟨668989, 152763, (209029845754244822833 / 520222005 : ℚ)⟩,
  ⟨686460, 152763, (216104176300975519537 / 520222005 : ℚ)⟩,
  ⟨721261, 152763, (230195743890511034161 / 520222005 : ℚ)⟩,
  ⟨724312, 152763, (46286230027006967357 / 104044401 : ℚ)⟩,
  ⟨(2700088958 / 3721 : ℚ), 152763, (863149130616238036809529 / 1935746080605 : ℚ)⟩,
  ⟨767142, 152763, (49754761620120993341 / 104044401 : ℚ)⟩
]
private theorem p4_killH3_pointwise : p4_killH3.Pointwise :=
  pointwise_of_checked p4_killH3 p4_killH3_chTab p4_killH3_chRun p4_killH3_frame p4_killH3_v0 p4_killH3_rest 115986592541858380
    (by decide +kernel) (by decide +kernel) (by rw [p4_killH3_seedLimit_eq]; decide +kernel)

private theorem p4_killH3_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p4_killH3.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p4_killH3.movingShape j) (WideData.reserve j) true k) ≤
      p4_killH3.history (i.val + 1) k := by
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
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 11 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 56 (by decide)).trans (by decide +kernel))

private theorem p4_killH3_rate_spec (i : Fin 21) :
    Band.near.RateOK (p4_killH3.degreeRate i.val) (p4_killH3.heightRate i.val) ∧
    min p4_killH3.seedLimit (P1_7_4.dotQ (p4_killH3.cutWeight 0 i.val) (p4_killH3.history i.val)) ≤ p4_killH3.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p4_killH3.degreeRate i.val : ℚ) ∧
      min p4_killH3.seedLimit (P1_7_4.dotQ (p4_killH3.cutWeight 0 i.val) (p4_killH3.history i.val)) ≤ (p4_killH3.degreeRate i.val : ℚ) := by
    rw [p4_killH3_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p4_killH3.degreeRate 0) (p4_killH3.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 1) (p4_killH3.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 2) (p4_killH3.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 3) (p4_killH3.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 4) (p4_killH3.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 5) (p4_killH3.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 6) (p4_killH3.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 7) (p4_killH3.heightRate 7) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 8) (p4_killH3.heightRate 8) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 9) (p4_killH3.heightRate 9) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 10) (p4_killH3.heightRate 10) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 11) (p4_killH3.heightRate 11) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 12) (p4_killH3.heightRate 12) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 13) (p4_killH3.heightRate 13) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 14) (p4_killH3.heightRate 14) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 15) (p4_killH3.heightRate 15) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 16) (p4_killH3.heightRate 16) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 17) (p4_killH3.heightRate 17) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 18) (p4_killH3.heightRate 18) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 19) (p4_killH3.heightRate 19) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p4_killH3.degreeRate 20) (p4_killH3.heightRate 20) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p4_killH3_valid : p4_killH3.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p4_killH3_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p4_killH3_seedLimit_eq]; decide +kernel
  rate_spec := p4_killH3_rate_spec
  pointwise := p4_killH3_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p4_killH3_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p4_killH3

section Prof_p5_killH2H3
def p5_killH2H3 : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨680, 945, 211, 22000⟩, ⟨1400, 1946, 434, 30000⟩, ⟨2387, 3322, 747, 39591⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![4232, 56676, 570068, 3041553],
    ![3195, 56676, 420365, 2904000],
    ![1847, 34550, 288357, 1462389],
    ![1847, 34550, 288357, 1462389],
    ![1752, 34223, 229422, 1462389],
    ![1130, 17751, 147053, 1013306],
    ![612, 14768, 137343, 1013306],
    ![612, 11211, 98153, 468165],
    ![612, 11211, 98153, 468165],
    ![612, 10153, 80682, 413133],
    ![518, 10153, 80682, 413133],
    ![292, 10153, 80682, 413133],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4974, 45881, 199347],
    ![292, 4742, 42830, 199347],
    ![292, 4742, 42830, 199347],
    ![292, (78743477 / 16820 : ℚ), (154446424 / 3721 : ℚ), (2760997158 / 16129 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 254988532, 254988532, 200587199, 253674054, 253674054, 203874324, 124560514, 100296078, 155818868, 155818868, 137454648, 124319633, 97974001, 144772168, 117283458, 117283458, 207108744, 167295696, 207729641]
  heightRates := [1421676, 2109004, 1420176, 1420176, 1862881, 1426899, 1426899, 1826898, 3135101, 3941000, 2469407, 2469407, 2824917, 3141832, 4038975, 2664529, 3338464, 3338464, 1800313, 2278646, 1795210]
  retainedCredit := ![110267048035620, 2202946865568, 539311169376, 5106445686]
  lossCap := 201138164914018552
  prefixCap := 202853598219168960
  degCap := 292
  widCap := 4681

private def p5_killH2H3_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
  ![22000, 734, 211, 0],
  ![22000, 734, 211, 0],
  ![22000, 734, 211, 0],
  ![44000, 1468, 422, 0],
  ![44000, 1468, 422, 0],
  ![44000, 1512, 434, 0],
  ![44000, 1512, 434, 0],
  ![44000, 1512, 434, 0],
  ![60000, 3024, 868, 0],
  ![60000, 3024, 868, 0],
  ![60000, 3024, 868, 0],
  ![73178, 3024, 868, 0],
  ![73178, 3024, 868, 0],
  ![120000, 6048, 1736, 0],
  ![120000, 6048, 1736, 0],
  ![120000, 6048, 1736, 0],
  ![180000, 9072, 2604, 0],
  ![180000, 9072, 2604, 0],
  ![530820, 9072, 2604, 0]
]
private def p5_killH2H3_seedTab (i : ℕ) : Mass := p5_killH2H3_seedTabList.getD i (fun _ => 0)
private theorem p5_killH2H3_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p5_killH2H3.cutWeight 0) i k = p5_killH2H3_seedTab i k :=
  running_eq_table 21 (p5_killH2H3.cutWeight 0) p5_killH2H3_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p5_killH2H3_seedLimit_eq : p5_killH2H3.seedLimit = 835180599 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p5_killH2H3.cutWeight 0) p5_killH2H3.history p5_killH2H3_seedTab p5_killH2H3_seedRun]
  decide +kernel

private def p5_killH2H3_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
  ![0, 0, 22000, 945],
  ![0, 0, 22000, 945],
  ![0, 0, 22000, 945],
  ![0, 0, 44000, 1890],
  ![0, 0, 44000, 1890],
  ![0, 0, 44000, 1946],
  ![0, 0, 44000, 1946],
  ![0, 0, 44000, 1946],
  ![0, 0, 60000, 3892],
  ![0, 0, 60000, 3892],
  ![0, 0, 60000, 3892],
  ![0, 0, 73178, 3892],
  ![0, 0, 73178, 3892],
  ![0, 0, 120000, 7784],
  ![0, 0, 120000, 7784],
  ![0, 0, 120000, 7784],
  ![0, 0, 180000, 11676],
  ![0, 0, 180000, 11676],
  ![0, 0, 530820, 11676]
]
private def p5_killH2H3_pointTab (i : ℕ) : Mass := p5_killH2H3_pointTabList.getD i (fun _ => 0)
private theorem p5_killH2H3_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p5_killH2H3.cutWeight 2) i k = p5_killH2H3_pointTab i k :=
  running_eq_table 21 (p5_killH2H3.cutWeight 2) p5_killH2H3_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p5_killH2H3_pointLimit_eq : p5_killH2H3.pointLimit = 456648223620 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p5_killH2H3.cutWeight 2) (fun _ => p5_killH2H3.initialMass) p5_killH2H3_pointTab p5_killH2H3_pointRun]
  decide +kernel

private def p5_killH2H3_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1806807819740, 115019796064, 30563425200, 170601120],
  ![1806807819740, 115019796064, 30563425200, 253080480],
  ![5609747704000, 218405454488, 53802580252, 299657136],
  ![5609747704000, 218405454488, 53802580252, 299657136],
  ![5609747704000, 218405454488, 53802580252, 393067891],
  ![11161658376000, 435177067272, 107050450788, 602151378],
  ![11161658376000, 435177067272, 107050450788, 602151378],
  ![11161658376000, 435177067272, 107050450788, 792873732],
  ![11161658376000, 435177067272, 107050450788, 1360633834],
  ![11161658376000, 435177067272, 107050450788, 1710394000],
  ![11161658376000, 619360676832, 135250777424, 2143445276],
  ![11161658376000, 619360676832, 135250777424, 2143445276],
  ![11161658376000, 619360676832, 135250777424, 2452027956],
  ![11161658376000, 619360676832, 135250777424, 2452027956],
  ![11161658376000, 619360676832, 135250777424, 3017114325],
  ![17372660160000, 1195325552064, 251324483648, 4625622344],
  ![17372660160000, 1195325552064, 251324483648, 4987665216],
  ![17372660160000, 1195325552064, 251324483648, 4987665216],
  ![37279573920000, 2202946865568, 539311169376, 4987665216],
  ![37279573920000, 2202946865568, 539311169376, 5106445686],
  ![110267048035620, 2202946865568, 539311169376, 5106445686]
]
private def p5_killH2H3_chTab (i : ℕ) : Mass := p5_killH2H3_chTabList.getD i (fun _ => 0)
private theorem p5_killH2H3_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p5_killH2H3.chargedWeight i k = p5_killH2H3_chTab i k :=
  running_eq_table 21 p5_killH2H3.chargedWeight p5_killH2H3_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p5_killH2H3_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 103385658424), (56676, 0), (56676, 0), (34550, 216771612784), (34550, 0), (34223, 0), (17751, 0), (14768, 0), (11211, 184183609560), (11211, 0), (10153, 0), (10153, 0), (10153, 0), (4974, 575964875232), (4974, 0), (4974, 0), (4742, 1007621313504), (4742, 0), ((78743477 / 16820 : ℚ), 0)], [(767142, 30563425200), (576240, 0), (570068, 23239155052), (570068, 0), (420365, 0), (288357, 53247870536), (288357, 0), (229422, 0), (147053, 0), (137343, 0), (98153, 28200326636), (98153, 0), (80682, 0), (80682, 0), (80682, 0), (45881, 116073706224), (45881, 0), (45881, 0), (42830, 287986685728), (42830, 0), ((154446424 / 3721 : ℚ), 0)]⟩
private def p5_killH2H3_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p5_killH2H3_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨346777, 107298, (19393974922515381821 / 104044401 : ℚ)⟩,
  ⟨478785, 129424, (141463125664941537073 / 520222005 : ℚ)⟩,
  ⟨537720, 129424, (165326995550556190513 / 520222005 : ℚ)⟩,
  ⟨620089, 129424, (198679724804958385969 / 520222005 : ℚ)⟩,
  ⟨629799, 129424, (202611483124960393009 / 520222005 : ℚ)⟩,
  ⟨668989, 129424, (218480237868614219569 / 520222005 : ℚ)⟩,
  ⟨686460, 129424, (225554568415344916273 / 520222005 : ℚ)⟩,
  ⟨721261, 152763, (230195743890511034161 / 520222005 : ℚ)⟩,
  ⟨724312, 152763, (46286230027006967357 / 104044401 : ℚ)⟩,
  ⟨(2700088958 / 3721 : ℚ), 152763, (863149130616238036809529 / 1935746080605 : ℚ)⟩,
  ⟨767142, 152763, (49754761620120993341 / 104044401 : ℚ)⟩
]
private theorem p5_killH2H3_pointwise : p5_killH2H3.Pointwise :=
  pointwise_of_checked p5_killH2H3 p5_killH2H3_chTab p5_killH2H3_chRun p5_killH2H3_frame p5_killH2H3_v0 p5_killH2H3_rest 117753653707496444
    (by decide +kernel) (by decide +kernel) (by rw [p5_killH2H3_seedLimit_eq]; decide +kernel)

private theorem p5_killH2H3_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p5_killH2H3.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p5_killH2H3.movingShape j) (WideData.reserve j) true k) ≤
      p5_killH2H3.history (i.val + 1) k := by
  fin_cases i <;> fin_cases k
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 2 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 4 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 1 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 11 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 10 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 20 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 60 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 56 (by decide)).trans (by decide +kernel))

private theorem p5_killH2H3_rate_spec (i : Fin 21) :
    Band.near.RateOK (p5_killH2H3.degreeRate i.val) (p5_killH2H3.heightRate i.val) ∧
    min p5_killH2H3.seedLimit (P1_7_4.dotQ (p5_killH2H3.cutWeight 0 i.val) (p5_killH2H3.history i.val)) ≤ p5_killH2H3.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p5_killH2H3.degreeRate i.val : ℚ) ∧
      min p5_killH2H3.seedLimit (P1_7_4.dotQ (p5_killH2H3.cutWeight 0 i.val) (p5_killH2H3.history i.val)) ≤ (p5_killH2H3.degreeRate i.val : ℚ) := by
    rw [p5_killH2H3_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p5_killH2H3.degreeRate 0) (p5_killH2H3.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 1) (p5_killH2H3.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 2) (p5_killH2H3.heightRate 2) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 3) (p5_killH2H3.heightRate 3) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 4) (p5_killH2H3.heightRate 4) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 5) (p5_killH2H3.heightRate 5) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 6) (p5_killH2H3.heightRate 6) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 7) (p5_killH2H3.heightRate 7) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 8) (p5_killH2H3.heightRate 8) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 9) (p5_killH2H3.heightRate 9) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 10) (p5_killH2H3.heightRate 10) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 11) (p5_killH2H3.heightRate 11) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 12) (p5_killH2H3.heightRate 12) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 13) (p5_killH2H3.heightRate 13) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 14) (p5_killH2H3.heightRate 14) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 15) (p5_killH2H3.heightRate 15) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 16) (p5_killH2H3.heightRate 16) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 17) (p5_killH2H3.heightRate 17) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 18) (p5_killH2H3.heightRate 18) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 19) (p5_killH2H3.heightRate 19) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p5_killH2H3.degreeRate 20) (p5_killH2H3.heightRate 20) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p5_killH2H3_valid : p5_killH2H3.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p5_killH2H3_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p5_killH2H3_seedLimit_eq]; decide +kernel
  rate_spec := p5_killH2H3_rate_spec
  pointwise := p5_killH2H3_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p5_killH2H3_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p5_killH2H3

section Prof_p6_H4shr25k
def p6_H4shr25k : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 25000⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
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
    ![292, 3868, 38249, 149131],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 37799, 149131],
    ![292, 3868, 37799, 149131],
    ![292, (30288841 / 8410 : ℚ), (53424404 / 1521 : ℚ), (7387500 / 59 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 70678598, 96924144, 92873670, 91664206, 144392616, 136487859, 198438928]
  heightRates := [1421676, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5670513, 4083271, 4269167, 4330139, 2672849, 2846108, 1888778]
  retainedCredit := ![105335351760960, 1654274577512, 318818896128, 6469227666]
  lossCap := 159068556839361474
  prefixCap := 160772748046565419
  degCap := 292
  widCap := 3601

private def p6_H4shr25k_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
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
private def p6_H4shr25k_seedTab (i : ℕ) : Mass := p6_H4shr25k_seedTabList.getD i (fun _ => 0)
private theorem p6_H4shr25k_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p6_H4shr25k.cutWeight 0) i k = p6_H4shr25k_seedTab i k :=
  running_eq_table 21 (p6_H4shr25k.cutWeight 0) p6_H4shr25k_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p6_H4shr25k_seedLimit_eq : p6_H4shr25k.seedLimit = 626679490 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p6_H4shr25k.cutWeight 0) p6_H4shr25k.history p6_H4shr25k_seedTab p6_H4shr25k_seedRun]
  decide +kernel

private def p6_H4shr25k_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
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
private def p6_H4shr25k_pointTab (i : ℕ) : Mass := p6_H4shr25k_pointTabList.getD i (fun _ => 0)
private theorem p6_H4shr25k_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p6_H4shr25k.cutWeight 2) i k = p6_H4shr25k_pointTab i k :=
  running_eq_table 21 (p6_H4shr25k.cutWeight 2) p6_H4shr25k_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p6_H4shr25k_pointLimit_eq : p6_H4shr25k.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p6_H4shr25k.cutWeight 2) (fun _ => p6_H4shr25k.initialMass) p6_H4shr25k_pointTab p6_H4shr25k_pointRun]
  decide +kernel

private def p6_H4shr25k_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1806807819740, 115019796064, 30563425200, 170601120],
  ![1806807819740, 115019796064, 30563425200, 253080480],
  ![1806807819740, 115019796064, 30563425200, 378489477],
  ![1806807819740, 115019796064, 30563425200, 550701207],
  ![1806807819740, 115019796064, 30563425200, 846765213],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 200889092156, 37601353856, 1421073584],
  ![1806807819740, 200889092156, 37601353856, 2030735872],
  ![1806807819740, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 4235873211],
  ![7010192764456, 791642337008, 142672339968, 6010574912],
  ![7010192764456, 791642337008, 142672339968, 6378135498],
  ![7010192764456, 791642337008, 142672339968, 6469227666],
  ![15154293834432, 1411115031528, 318818896128, 6469227666],
  ![15154293834432, 1411115031528, 318818896128, 6469227666],
  ![105335351760960, 1654274577512, 318818896128, 6469227666]
]
private def p6_H4shr25k_chTab (i : ℕ) : Mass := p6_H4shr25k_chTabList.getD i (fun _ => 0)
private theorem p6_H4shr25k_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p6_H4shr25k.chargedWeight i k = p6_H4shr25k_chTab i k :=
  running_eq_table 21 p6_H4shr25k.chargedWeight p6_H4shr25k_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p6_H4shr25k_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 64867667552), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (3868, 242679058630), (3868, 0), (3868, 0), (3868, 619472694520), (3868, 0), ((30288841 / 8410 : ℚ), 243159545984)], [(767142, 30563425200), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 7037928656), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (38249, 71112390324), (38249, 0), (38249, 0), (37799, 176146556160), (37799, 0), ((53424404 / 1521 : ℚ), 0)]⟩
private def p6_H4shr25k_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p6_H4shr25k_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨410649, (8824691771528488915 / 57845495365632 : ℚ), 200889092156⟩,
  ⟨540102, 156396, (155370050433269954353 / 520222005 : ℚ)⟩,
  ⟨611171, 156396, (184147201004250658609 / 520222005 : ℚ)⟩,
  ⟨614547, 156396, (185514205750731274033 / 520222005 : ℚ)⟩,
  ⟨659899, 156396, (203878068091486271281 / 520222005 : ℚ)⟩,
  ⟨690472, 157103, (43194272608723205693 / 104044401 : ℚ)⟩,
  ⟨705983, 157103, (222252053393930254129 / 520222005 : ℚ)⟩,
  ⟨728893, 157103, (231528735485716657969 / 520222005 : ℚ)⟩,
  ⟨729343, 157103, (231710948796118398769 / 520222005 : ℚ)⟩,
  ⟨(1113398578 / 1521 : ℚ), 157103, (1008773535128545231999 / 2254295355 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem p6_H4shr25k_pointwise : p6_H4shr25k.Pointwise :=
  pointwise_of_checked p6_H4shr25k p6_H4shr25k_chTab p6_H4shr25k_chRun p6_H4shr25k_frame p6_H4shr25k_v0 p6_H4shr25k_rest 99624192034227404
    (by decide +kernel) (by decide +kernel) (by rw [p6_H4shr25k_seedLimit_eq]; decide +kernel)

private theorem p6_H4shr25k_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p6_H4shr25k.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p6_H4shr25k.movingShape j) (WideData.reserve j) true k) ≤
      p6_H4shr25k.history (i.val + 1) k := by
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

private theorem p6_H4shr25k_rate_spec (i : Fin 21) :
    Band.near.RateOK (p6_H4shr25k.degreeRate i.val) (p6_H4shr25k.heightRate i.val) ∧
    min p6_H4shr25k.seedLimit (P1_7_4.dotQ (p6_H4shr25k.cutWeight 0 i.val) (p6_H4shr25k.history i.val)) ≤ p6_H4shr25k.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p6_H4shr25k.degreeRate i.val : ℚ) ∧
      min p6_H4shr25k.seedLimit (P1_7_4.dotQ (p6_H4shr25k.cutWeight 0 i.val) (p6_H4shr25k.history i.val)) ≤ (p6_H4shr25k.degreeRate i.val : ℚ) := by
    rw [p6_H4shr25k_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 0) (p6_H4shr25k.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 1) (p6_H4shr25k.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 2) (p6_H4shr25k.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 3) (p6_H4shr25k.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 4) (p6_H4shr25k.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 5) (p6_H4shr25k.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 6) (p6_H4shr25k.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 7) (p6_H4shr25k.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 8) (p6_H4shr25k.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 9) (p6_H4shr25k.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 10) (p6_H4shr25k.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 11) (p6_H4shr25k.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 12) (p6_H4shr25k.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 13) (p6_H4shr25k.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 14) (p6_H4shr25k.heightRate 14) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 15) (p6_H4shr25k.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 16) (p6_H4shr25k.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 17) (p6_H4shr25k.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 18) (p6_H4shr25k.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 19) (p6_H4shr25k.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6_H4shr25k.degreeRate 20) (p6_H4shr25k.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p6_H4shr25k_valid : p6_H4shr25k.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p6_H4shr25k_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p6_H4shr25k_seedLimit_eq]; decide +kernel
  rate_spec := p6_H4shr25k_rate_spec
  pointwise := p6_H4shr25k_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p6_H4shr25k_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p6_H4shr25k

section Prof_p6b_H4shr20400
def p6b_H4shr20400 : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 20400⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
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
    ![292, 3519, 36525, 132355],
    ![292, 3519, 36525, 132355],
    ![292, 3519, 36525, 132355],
    ![292, 3519, 36073, 132355],
    ![292, 3519, 36073, 132355],
    ![292, (27425341 / 8410 : ℚ), (434976036 / 13225 : ℚ), (135094129 / 1225 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 69335398, 92564636, 88500664, 84604800, 137848938, 125894268, 195310088]
  heightRates := [1421676, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5783072, 4284746, 4489620, 4707166, 2816275, 3097828, 1926497]
  retainedCredit := ![103674500912160, 1664021466532, 304370455104, 7032506004]
  lossCap := 157408179908109779
  prefixCap := 159112371115313724
  degCap := 292
  widCap := 3261

private def p6b_H4shr20400_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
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
private def p6b_H4shr20400_seedTab (i : ℕ) : Mass := p6b_H4shr20400_seedTabList.getD i (fun _ => 0)
private theorem p6b_H4shr20400_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p6b_H4shr20400.cutWeight 0) i k = p6b_H4shr20400_seedTab i k :=
  running_eq_table 21 (p6b_H4shr20400.cutWeight 0) p6b_H4shr20400_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p6b_H4shr20400_seedLimit_eq : p6b_H4shr20400.seedLimit = 622280560 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p6b_H4shr20400.cutWeight 0) p6b_H4shr20400.history p6b_H4shr20400_seedTab p6b_H4shr20400_seedRun]
  decide +kernel

private def p6b_H4shr20400_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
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
private def p6b_H4shr20400_pointTab (i : ℕ) : Mass := p6b_H4shr20400_pointTabList.getD i (fun _ => 0)
private theorem p6b_H4shr20400_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p6b_H4shr20400.cutWeight 2) i k = p6b_H4shr20400_pointTab i k :=
  running_eq_table 21 (p6b_H4shr20400.cutWeight 2) p6b_H4shr20400_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p6b_H4shr20400_pointLimit_eq : p6b_H4shr20400.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p6b_H4shr20400.cutWeight 2) (fun _ => p6b_H4shr20400.initialMass) p6b_H4shr20400_pointTab p6b_H4shr20400_pointRun]
  decide +kernel

private def p6b_H4shr20400_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1806807819740, 115019796064, 30563425200, 170601120],
  ![1806807819740, 115019796064, 30563425200, 253080480],
  ![1806807819740, 115019796064, 30563425200, 378489477],
  ![1806807819740, 115019796064, 30563425200, 550701207],
  ![1806807819740, 115019796064, 30563425200, 846765213],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 200889092156, 37601353856, 1421073584],
  ![1806807819740, 200889092156, 37601353856, 2030735872],
  ![1806807819740, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 4319954784],
  ![7010192764456, 782982508048, 136255144192, 6307146112],
  ![7010192764456, 782982508048, 136255144192, 6707492280],
  ![7010192764456, 782982508048, 136255144192, 7032506004],
  ![14467521740976, 1374930878340, 304370455104, 7032506004],
  ![14467521740976, 1374930878340, 304370455104, 7032506004],
  ![103674500912160, 1664021466532, 304370455104, 7032506004]
]
private def p6b_H4shr20400_chTab (i : ℕ) : Mass := p6b_H4shr20400_chTabList.getD i (fun _ => 0)
private theorem p6b_H4shr20400_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p6b_H4shr20400.chargedWeight i k = p6b_H4shr20400_chTab i k :=
  running_eq_table 21 p6b_H4shr20400.chargedWeight p6b_H4shr20400_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p6b_H4shr20400_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 64867667552), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (3519, 234019229670), (3519, 0), (3519, 0), (3519, 591948370292), (3519, 0), ((27425341 / 8410 : ℚ), 289090588192)], [(767142, 30563425200), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 7037928656), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (36525, 64695194548), (36525, 0), (36525, 0), (36073, 168115310912), (36073, 0), ((434976036 / 13225 : ℚ), 0)]⟩
private def p6b_H4shr20400_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p6b_H4shr20400_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨410649, (8824691771528488915 / 57845495365632 : ℚ), 200889092156⟩,
  ⟨540102, 156396, (155370050433269954353 / 520222005 : ℚ)⟩,
  ⟨611171, 156396, (184147201004250658609 / 520222005 : ℚ)⟩,
  ⟨614547, 156396, (185514205750731274033 / 520222005 : ℚ)⟩,
  ⟨659899, 156396, (203878068091486271281 / 520222005 : ℚ)⟩,
  ⟨690472, 157103, (43194272608723205693 / 104044401 : ℚ)⟩,
  ⟨705983, 157103, (222252053393930254129 / 520222005 : ℚ)⟩,
  ⟨730617, 157103, (46445362984757820989 / 104044401 : ℚ)⟩,
  ⟨731069, 157103, (232409838071125964593 / 520222005 : ℚ)⟩,
  ⟨(9710476914 / 13225 : ℚ), 157103, (3090662879385033359094361 / 6879936016125 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem p6b_H4shr20400_pointwise : p6b_H4shr20400.Pointwise :=
  pointwise_of_checked p6b_H4shr20400 p6b_H4shr20400_chTab p6b_H4shr20400_chRun p6b_H4shr20400_frame p6b_H4shr20400_v0 p6b_H4shr20400_rest 98399682348353629
    (by decide +kernel) (by decide +kernel) (by rw [p6b_H4shr20400_seedLimit_eq]; decide +kernel)

private theorem p6b_H4shr20400_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p6b_H4shr20400.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p6b_H4shr20400.movingShape j) (WideData.reserve j) true k) ≤
      p6b_H4shr20400.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 23 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 24 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 45 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 68 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 69 (by decide)).trans (by decide +kernel))

private theorem p6b_H4shr20400_rate_spec (i : Fin 21) :
    Band.near.RateOK (p6b_H4shr20400.degreeRate i.val) (p6b_H4shr20400.heightRate i.val) ∧
    min p6b_H4shr20400.seedLimit (P1_7_4.dotQ (p6b_H4shr20400.cutWeight 0 i.val) (p6b_H4shr20400.history i.val)) ≤ p6b_H4shr20400.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p6b_H4shr20400.degreeRate i.val : ℚ) ∧
      min p6b_H4shr20400.seedLimit (P1_7_4.dotQ (p6b_H4shr20400.cutWeight 0 i.val) (p6b_H4shr20400.history i.val)) ≤ (p6b_H4shr20400.degreeRate i.val : ℚ) := by
    rw [p6b_H4shr20400_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 0) (p6b_H4shr20400.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 1) (p6b_H4shr20400.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 2) (p6b_H4shr20400.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 3) (p6b_H4shr20400.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 4) (p6b_H4shr20400.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 5) (p6b_H4shr20400.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 6) (p6b_H4shr20400.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 7) (p6b_H4shr20400.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 8) (p6b_H4shr20400.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 9) (p6b_H4shr20400.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 10) (p6b_H4shr20400.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 11) (p6b_H4shr20400.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 12) (p6b_H4shr20400.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 13) (p6b_H4shr20400.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 14) (p6b_H4shr20400.heightRate 14) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 15) (p6b_H4shr20400.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 16) (p6b_H4shr20400.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 17) (p6b_H4shr20400.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 18) (p6b_H4shr20400.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 19) (p6b_H4shr20400.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6b_H4shr20400.degreeRate 20) (p6b_H4shr20400.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p6b_H4shr20400_valid : p6b_H4shr20400.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p6b_H4shr20400_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p6b_H4shr20400_seedLimit_eq]; decide +kernel
  rate_spec := p6b_H4shr20400_rate_spec
  pointwise := p6b_H4shr20400_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p6b_H4shr20400_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p6b_H4shr20400

section Prof_p6c_H4shr26500
def p6c_H4shr26500 : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 26500⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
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
    ![292, 3982, 39244, 154749],
    ![292, 3982, 39244, 154749],
    ![292, 3982, 39244, 154749],
    ![292, 3982, 38661, 154749],
    ![292, 3982, 38661, 154749],
    ![292, (31222591 / 8410 : ℚ), (123942159 / 3481 : ℚ), (1848057000 / 14161 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 71116598, 98983864, 94947300, 94613836, 147188532, 140614251, 199236271]
  heightRates := [1421676, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5635712, 3996366, 4166680, 4181441, 2612855, 2755664, 1879166]
  retainedCredit := ![105758597372220, 1651790810084, 324992278656, 6247072854]
  lossCap := 159700005563179001
  prefixCap := 161404196770382946
  degCap := 292
  widCap := 3712

private def p6c_H4shr26500_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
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
private def p6c_H4shr26500_seedTab (i : ℕ) : Mass := p6c_H4shr26500_seedTabList.getD i (fun _ => 0)
private theorem p6c_H4shr26500_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p6c_H4shr26500.cutWeight 0) i k = p6c_H4shr26500_seedTab i k :=
  running_eq_table 21 (p6c_H4shr26500.cutWeight 0) p6c_H4shr26500_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p6c_H4shr26500_seedLimit_eq : p6c_H4shr26500.seedLimit = 628661749 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p6c_H4shr26500.cutWeight 0) p6c_H4shr26500.history p6c_H4shr26500_seedTab p6c_H4shr26500_seedRun]
  decide +kernel

private def p6c_H4shr26500_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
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
private def p6c_H4shr26500_pointTab (i : ℕ) : Mass := p6c_H4shr26500_pointTabList.getD i (fun _ => 0)
private theorem p6c_H4shr26500_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p6c_H4shr26500.cutWeight 2) i k = p6c_H4shr26500_pointTab i k :=
  running_eq_table 21 (p6c_H4shr26500.cutWeight 2) p6c_H4shr26500_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p6c_H4shr26500_pointLimit_eq : p6c_H4shr26500.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p6c_H4shr26500.cutWeight 2) (fun _ => p6c_H4shr26500.initialMass) p6c_H4shr26500_pointTab p6c_H4shr26500_pointRun]
  decide +kernel

private def p6c_H4shr26500_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1806807819740, 115019796064, 30563425200, 170601120],
  ![1806807819740, 115019796064, 30563425200, 253080480],
  ![1806807819740, 115019796064, 30563425200, 378489477],
  ![1806807819740, 115019796064, 30563425200, 550701207],
  ![1806807819740, 115019796064, 30563425200, 846765213],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 200889092156, 37601353856, 1421073584],
  ![1806807819740, 200889092156, 37601353856, 2030735872],
  ![1806807819740, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 4209876864],
  ![7010192764456, 796313506368, 145704247808, 5882650752],
  ![7010192764456, 796313506368, 145704247808, 6225019920],
  ![7010192764456, 796313506368, 145704247808, 6247072854],
  ![15447730810464, 1426710563520, 324992278656, 6247072854],
  ![15447730810464, 1426710563520, 324992278656, 6247072854],
  ![105758597372220, 1651790810084, 324992278656, 6247072854]
]
private def p6c_H4shr26500_chTab (i : ℕ) : Mass := p6c_H4shr26500_chTabList.getD i (fun _ => 0)
private theorem p6c_H4shr26500_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p6c_H4shr26500.chargedWeight i k = p6c_H4shr26500_chTab i k :=
  running_eq_table 21 p6c_H4shr26500.chargedWeight p6c_H4shr26500_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p6c_H4shr26500_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 64867667552), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (3982, 247350227990), (3982, 0), (3982, 0), (3982, 630397057152), (3982, 0), ((31222591 / 8410 : ℚ), 225080246564)], [(767142, 30563425200), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 7037928656), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (39244, 74144298164), (39244, 0), (39244, 0), (38661, 179288030848), (38661, 0), ((123942159 / 3481 : ℚ), 0)]⟩
private def p6c_H4shr26500_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p6c_H4shr26500_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨410649, (8824691771528488915 / 57845495365632 : ℚ), 200889092156⟩,
  ⟨540102, 156396, (155370050433269954353 / 520222005 : ℚ)⟩,
  ⟨611171, 156396, (184147201004250658609 / 520222005 : ℚ)⟩,
  ⟨614547, 156396, (185514205750731274033 / 520222005 : ℚ)⟩,
  ⟨659899, 156396, (203878068091486271281 / 520222005 : ℚ)⟩,
  ⟨690472, 157103, (43194272608723205693 / 104044401 : ℚ)⟩,
  ⟨705983, 157103, (222252053393930254129 / 520222005 : ℚ)⟩,
  ⟨727898, 157103, (231125841610495031089 / 520222005 : ℚ)⟩,
  ⟨728481, 157103, (231361909077082175281 / 520222005 : ℚ)⟩,
  ⟨(2546479143 / 3481 : ℚ), 157103, (809677834964526717286729 / 1810892799405 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem p6c_H4shr26500_pointwise : p6c_H4shr26500.Pointwise :=
  pointwise_of_checked p6c_H4shr26500 p6c_H4shr26500_chTab p6c_H4shr26500_chRun p6c_H4shr26500_frame p6c_H4shr26500_v0 p6c_H4shr26500_rest 100157017003040332
    (by decide +kernel) (by decide +kernel) (by rw [p6c_H4shr26500_seedLimit_eq]; decide +kernel)

private theorem p6c_H4shr26500_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p6c_H4shr26500.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p6c_H4shr26500.movingShape j) (WideData.reserve j) true k) ≤
      p6c_H4shr26500.history (i.val + 1) k := by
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

private theorem p6c_H4shr26500_rate_spec (i : Fin 21) :
    Band.near.RateOK (p6c_H4shr26500.degreeRate i.val) (p6c_H4shr26500.heightRate i.val) ∧
    min p6c_H4shr26500.seedLimit (P1_7_4.dotQ (p6c_H4shr26500.cutWeight 0 i.val) (p6c_H4shr26500.history i.val)) ≤ p6c_H4shr26500.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p6c_H4shr26500.degreeRate i.val : ℚ) ∧
      min p6c_H4shr26500.seedLimit (P1_7_4.dotQ (p6c_H4shr26500.cutWeight 0 i.val) (p6c_H4shr26500.history i.val)) ≤ (p6c_H4shr26500.degreeRate i.val : ℚ) := by
    rw [p6c_H4shr26500_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 0) (p6c_H4shr26500.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 1) (p6c_H4shr26500.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 2) (p6c_H4shr26500.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 3) (p6c_H4shr26500.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 4) (p6c_H4shr26500.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 5) (p6c_H4shr26500.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 6) (p6c_H4shr26500.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 7) (p6c_H4shr26500.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 8) (p6c_H4shr26500.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 9) (p6c_H4shr26500.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 10) (p6c_H4shr26500.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 11) (p6c_H4shr26500.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 12) (p6c_H4shr26500.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 13) (p6c_H4shr26500.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 14) (p6c_H4shr26500.heightRate 14) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 15) (p6c_H4shr26500.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 16) (p6c_H4shr26500.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 17) (p6c_H4shr26500.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 18) (p6c_H4shr26500.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 19) (p6c_H4shr26500.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p6c_H4shr26500.degreeRate 20) (p6c_H4shr26500.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p6c_H4shr26500_valid : p6c_H4shr26500.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p6c_H4shr26500_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p6c_H4shr26500_seedLimit_eq]; decide +kernel
  rate_spec := p6c_H4shr26500_rate_spec
  pointwise := p6c_H4shr26500_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p6c_H4shr26500_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p6c_H4shr26500

section Prof_p7_H4shr19750
def p7_H4shr19750 : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 19750⟩]
  historyTable := [
    ![13403, 163974, 767142, 4233805],
    ![8851, 117070, 576240, 3041553],
    ![4232, 56676, 570068, 3041553],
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
    ![292, 3470, 36012, 128137],
    ![292, 3470, 36012, 128137],
    ![292, 3470, 36012, 128137],
    ![292, 3470, 35689, 128137],
    ![292, 3470, 35689, 128137],
    ![292, (13510358 / 4205 : ℚ), (154446424 / 4761 : ℚ), (1377325500 / 12769 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 69145598, 91553720, 87481892, 83206428, 136617396, 124085799, 194746614]
  heightRates := [1421676, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5800267, 4335709, 4540978, 4790176, 2843269, 3148367, 1933289]
  retainedCredit := ![103375397643480, 1665776347356, 301651210368, 7156522944]
  lossCap := 157107436462194196
  prefixCap := 158811627669398141
  degCap := 292
  widCap := 3212

private def p7_H4shr19750_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7094, 412, 120, 0],
  ![7094, 412, 120, 0],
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
private def p7_H4shr19750_seedTab (i : ℕ) : Mass := p7_H4shr19750_seedTabList.getD i (fun _ => 0)
private theorem p7_H4shr19750_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p7_H4shr19750.cutWeight 0) i k = p7_H4shr19750_seedTab i k :=
  running_eq_table 21 (p7_H4shr19750.cutWeight 0) p7_H4shr19750_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p7_H4shr19750_seedLimit_eq : p7_H4shr19750.seedLimit = 621354721 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p7_H4shr19750.cutWeight 0) p7_H4shr19750.history p7_H4shr19750_seedTab p7_H4shr19750_seedRun]
  decide +kernel

private def p7_H4shr19750_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7094, 532],
  ![0, 0, 7094, 532],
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
private def p7_H4shr19750_pointTab (i : ℕ) : Mass := p7_H4shr19750_pointTabList.getD i (fun _ => 0)
private theorem p7_H4shr19750_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p7_H4shr19750.cutWeight 2) i k = p7_H4shr19750_pointTab i k :=
  running_eq_table 21 (p7_H4shr19750.cutWeight 2) p7_H4shr19750_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p7_H4shr19750_pointLimit_eq : p7_H4shr19750.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p7_H4shr19750.cutWeight 2) (fun _ => p7_H4shr19750.initialMass) p7_H4shr19750_pointTab p7_H4shr19750_pointRun]
  decide +kernel

private def p7_H4shr19750_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1806807819740, 115019796064, 30563425200, 170601120],
  ![1806807819740, 115019796064, 30563425200, 253080480],
  ![1806807819740, 115019796064, 30563425200, 378489477],
  ![1806807819740, 115019796064, 30563425200, 550701207],
  ![1806807819740, 115019796064, 30563425200, 846765213],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 179887463616, 30563425200, 1327933632],
  ![1806807819740, 200889092156, 37601353856, 1421073584],
  ![1806807819740, 200889092156, 37601353856, 2030735872],
  ![1806807819740, 200889092156, 37601353856, 2345994848],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3306139550688, 393132985128, 69555188352, 3081604032],
  ![3476803257069, 414538709690, 69555188352, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 3470254720],
  ![7010192764456, 548963278378, 71559949644, 4332799449],
  ![7010192764456, 781271305712, 134767075840, 6382163648],
  ![7010192764456, 781271305712, 134767075840, 6784221132],
  ![7010192764456, 781271305712, 134767075840, 7156522944],
  ![14338268944992, 1368120978768, 301651210368, 7156522944],
  ![14338268944992, 1368120978768, 301651210368, 7156522944],
  ![103375397643480, 1665776347356, 301651210368, 7156522944]
]
private def p7_H4shr19750_chTab (i : ℕ) : Mass := p7_H4shr19750_chTabList.getD i (fun _ => 0)
private theorem p7_H4shr19750_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p7_H4shr19750.chargedWeight i k = p7_H4shr19750_chTab i k :=
  running_eq_table 21 p7_H4shr19750.chargedWeight p7_H4shr19750_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p7_H4shr19750_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 64867667552), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (3470, 232308027334), (3470, 0), (3470, 0), (3470, 586849673056), (3470, 0), ((13510358 / 4205 : ℚ), 297655368588)], [(767142, 30563425200), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 7037928656), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (36012, 63207126196), (36012, 0), (36012, 0), (35689, 166884134528), (35689, 0), ((154446424 / 4761 : ℚ), 0)]⟩
private def p7_H4shr19750_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p7_H4shr19750_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨410649, (8824691771528488915 / 57845495365632 : ℚ), 200889092156⟩,
  ⟨540102, 156396, (155370050433269954353 / 520222005 : ℚ)⟩,
  ⟨611171, 156396, (184147201004250658609 / 520222005 : ℚ)⟩,
  ⟨614547, 156396, (185514205750731274033 / 520222005 : ℚ)⟩,
  ⟨659899, 156396, (203878068091486271281 / 520222005 : ℚ)⟩,
  ⟨690472, 157103, (43194272608723205693 / 104044401 : ℚ)⟩,
  ⟨705983, 157103, (222252053393930254129 / 520222005 : ℚ)⟩,
  ⟨731130, 157103, (232434538097647089457 / 520222005 : ℚ)⟩,
  ⟨731453, 157103, (232565326762668783409 / 520222005 : ℚ)⟩,
  ⟨(3497916638 / 4761 : ℚ), 157103, (123723018447165376613441 / 275197440645 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem p7_H4shr19750_pointwise : p7_H4shr19750.Pointwise :=
  pointwise_of_checked p7_H4shr19750 p7_H4shr19750_chTab p7_H4shr19750_chRun p7_H4shr19750_frame p7_H4shr19750_v0 p7_H4shr19750_rest 98179937758798155
    (by decide +kernel) (by decide +kernel) (by rw [p7_H4shr19750_seedLimit_eq]; decide +kernel)

private theorem p7_H4shr19750_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p7_H4shr19750.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p7_H4shr19750.movingShape j) (WideData.reserve j) true k) ≤
      p7_H4shr19750.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 23 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 24 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 45 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 68 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 70 (by decide)).trans (by decide +kernel))

private theorem p7_H4shr19750_rate_spec (i : Fin 21) :
    Band.near.RateOK (p7_H4shr19750.degreeRate i.val) (p7_H4shr19750.heightRate i.val) ∧
    min p7_H4shr19750.seedLimit (P1_7_4.dotQ (p7_H4shr19750.cutWeight 0 i.val) (p7_H4shr19750.history i.val)) ≤ p7_H4shr19750.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p7_H4shr19750.degreeRate i.val : ℚ) ∧
      min p7_H4shr19750.seedLimit (P1_7_4.dotQ (p7_H4shr19750.cutWeight 0 i.val) (p7_H4shr19750.history i.val)) ≤ (p7_H4shr19750.degreeRate i.val : ℚ) := by
    rw [p7_H4shr19750_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 0) (p7_H4shr19750.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 1) (p7_H4shr19750.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 2) (p7_H4shr19750.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 3) (p7_H4shr19750.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 4) (p7_H4shr19750.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 5) (p7_H4shr19750.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 6) (p7_H4shr19750.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 7) (p7_H4shr19750.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 8) (p7_H4shr19750.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 9) (p7_H4shr19750.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 10) (p7_H4shr19750.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 11) (p7_H4shr19750.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 12) (p7_H4shr19750.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 13) (p7_H4shr19750.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 14) (p7_H4shr19750.heightRate 14) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 15) (p7_H4shr19750.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 16) (p7_H4shr19750.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 17) (p7_H4shr19750.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 18) (p7_H4shr19750.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 19) (p7_H4shr19750.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7_H4shr19750.degreeRate 20) (p7_H4shr19750.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p7_H4shr19750_valid : p7_H4shr19750.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p7_H4shr19750_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p7_H4shr19750_seedLimit_eq]; decide +kernel
  rate_spec := p7_H4shr19750_rate_spec
  pointwise := p7_H4shr19750_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p7_H4shr19750_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p7_H4shr19750

end
end Koala6971.Band2295.WideProfiles
