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

section Prof_p0_raw
def p0_raw : Profile where
  helperShape := ![⟨310, 430, 95, 5701⟩, ⟨365, 506, 113, 6886⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 38658⟩]
  historyTable := [
    ![13260, 158828, 740788, 4015967],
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
    ![260, 4620, 43639, 193953],
    ![260, 4620, 43639, 193953],
    ![260, 4620, 43639, 193953],
    ![260, 4354, 40525, 193953],
    ![260, 4354, 40525, 193953],
    ![260, 4354, (38372422 / 961 : ℚ), (2679231348 / 16129 : ℚ)]
  ]
  degreeRates := [237436808, 164600157, 144905464, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 59360388, 84282640, 97491390, 97491390, 119644320, 138389661, 188248448]
  heightRates := [1551357, 2323932, 2662160, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 6792019, 4727271, 4060180, 4060180, 3273167, 2805005, 2012043]
  retainedCredit := ![99926041167360, 1686240568492, 267783994035, 5498920560]
  lossCap := 144914552961605806
  prefixCap := 146542300281069366
  degCap := 260
  widCap := 4354

private def p0_raw_seedTabList : List Mass := [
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
  ![77316, 4566, 1290, 0],
  ![77316, 4566, 1290, 0],
  ![100854, 5820, 1680, 0],
  ![115974, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p0_raw_seedTab (i : ℕ) : Mass := p0_raw_seedTabList.getD i (fun _ => 0)
private theorem p0_raw_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p0_raw.cutWeight 0) i k = p0_raw_seedTab i k :=
  running_eq_table 21 (p0_raw.cutWeight 0) p0_raw_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p0_raw_seedLimit_eq : p0_raw.seedLimit = 559870517 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p0_raw.cutWeight 0) p0_raw.history p0_raw_seedTab p0_raw_seedRun]
  decide +kernel

private def p0_raw_pointTabList : List Mass := [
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
  ![0, 0, 77316, 5856],
  ![0, 0, 77316, 5856],
  ![0, 0, 100854, 7500],
  ![0, 0, 115974, 8784],
  ![0, 0, 530820, 8784]
]
private def p0_raw_pointTab (i : ℕ) : Mass := p0_raw_pointTabList.getD i (fun _ => 0)
private theorem p0_raw_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p0_raw.cutWeight 2) i k = p0_raw_pointTab i k :=
  running_eq_table 21 (p0_raw.cutWeight 2) p0_raw_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p0_raw_pointLimit_eq : p0_raw.pointLimit = 428501340288 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p0_raw.cutWeight 2) (fun _ => p0_raw.initialMass) p0_raw_pointTab p0_raw_pointRun]
  decide +kernel

private def p0_raw_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1634989859888, 103995309846, 26830359304, 175303341],
  ![1634989859888, 103995309846, 26830359304, 262604316],
  ![1634989859888, 103995309846, 26830359304, 396661840],
  ![1634989859888, 103995309846, 26830359304, 571146651],
  ![1634989859888, 103995309846, 26830359304, 869841289],
  ![1634989859888, 173179584716, 26830359304, 1376963534],
  ![1634989859888, 173179584716, 26830359304, 1376963534],
  ![1634989859888, 173179584716, 26830359304, 1427287680],
  ![1634989859888, 181566616250, 26830359304, 2187637200],
  ![1634989859888, 195746142154, 26830359304, 2536479680],
  ![2196440434500, 333481418470, 36587740000, 3443672400],
  ![2196440434500, 333481418470, 36587740000, 3443672400],
  ![2196440434500, 369157063704, 36587740000, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 4380852255],
  ![5666827583040, 644859436156, 94396556800, 5294543520],
  ![7537644309240, 759062563620, 125763893100, 5294543520],
  ![7537644309240, 759062563620, 125763893100, 5294543520],
  ![12066608249280, 1026441927018, 201002457600, 5498920560],
  ![16049602544814, 1273138438059, 267783994035, 5498920560],
  ![99926041167360, 1686240568492, 267783994035, 5498920560]
]
private def p0_raw_chTab (i : ℕ) : Mass := p0_raw_chTabList.getD i (fun _ => 0)
private theorem p0_raw_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p0_raw.chargedWeight i k = p0_raw_chTab i k :=
  running_eq_table 21 p0_raw.chargedWeight p0_raw_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p0_raw_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 158828, 740788, [(158828, 103995309846), (110817, 0), (53644, 0), (42780, 0), (29286, 0), (17081, 69184274870), (17081, 0), (17081, 0), (10503, 8387031534), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (4620, 117705675117), (4620, 114203127464), (4620, 0), (4354, 267379363398), (4354, 246696511041), (4354, 413102130433)], [(740788, 26830359304), (560448, 0), (541998, 0), (342128, 0), (221880, 0), (149881, 0), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 9757380696), (66074, 0), (54376, 0), (54376, 9997414025), (54376, 0), (43639, 47811402775), (43639, 31367336300), (43639, 0), (40525, 75238564500), (40525, 66781536435), ((38372422 / 961 : ℚ), 0)]⟩
private def p0_raw_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p0_raw_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨180340, (43256435362966292653 / 925074009882624 : ℚ), 103995309846⟩,
  ⟨198790, (60324050845300705453 / 925074009882624 : ℚ), 103995309846⟩,
  ⟨398660, 149127, (230837417985355248757 / 1188249132 : ℚ)⟩,
  ⟨518908, 151761, (339639072583690187893 / 1188249132 : ℚ)⟩,
  ⟨590907, 152592, (405474739719016772725 / 1188249132 : ℚ)⟩,
  ⟨594479, 152592, (408779104082317505653 / 1188249132 : ℚ)⟩,
  ⟨635906, 152592, (447102145089724970101 / 1188249132 : ℚ)⟩,
  ⟨640436, 152592, (451292730354493256821 / 1188249132 : ℚ)⟩,
  ⟨674714, 152592, (483002417265249842293 / 1188249132 : ℚ)⟩,
  ⟨686412, 152592, (493823933032856777845 / 1188249132 : ℚ)⟩,
  ⟨697149, 152592, (503756452676966511733 / 1188249132 : ℚ)⟩,
  ⟨700263, 152592, (506637133143741002869 / 1188249132 : ℚ)⟩,
  ⟨(673524846 / 961 : ℚ), 152592, (487407522567410982595381 / 1141907415852 : ℚ)⟩,
  ⟨740788, 152592, (544125757394234340469 / 1188249132 : ℚ)⟩
]
private theorem p0_raw_pointwise : p0_raw.Pointwise :=
  pointwise_of_checked p0_raw p0_raw_chTab p0_raw_chRun p0_raw_frame p0_raw_v0 p0_raw_rest 93395075054391898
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
  · exact height_from_critical_near (p0_raw.degreeRate 0) (p0_raw.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 1) (p0_raw.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 2) (p0_raw.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 3) (p0_raw.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 4) (p0_raw.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 5) (p0_raw.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 6) (p0_raw.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 7) (p0_raw.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 8) (p0_raw.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 9) (p0_raw.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 10) (p0_raw.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 11) (p0_raw.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p0_raw.degreeRate 12) (p0_raw.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

section Prof_p1_killH0
def p1_killH0 : Profile where
  helperShape := ![⟨365, 506, 113, 6886⟩, ⟨365, 506, 113, 6886⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 38658⟩]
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
    ![260, 4620, 43639, 193953],
    ![260, 4620, 43639, 193953],
    ![260, 4620, 43639, 193953],
    ![260, 4354, 40525, 193953],
    ![260, 4354, 40525, 193953],
    ![260, 4354, (38372422 / 961 : ℚ), (2679231348 / 16129 : ℚ)]
  ]
  degreeRates := [250478185, 164600157, 144905464, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 59360388, 84282640, 97491390, 97491390, 119644320, 138389661, 188248448]
  heightRates := [1444142, 2323932, 2662160, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 6792019, 4727271, 4060180, 4060180, 3273167, 2805005, 2012043]
  retainedCredit := ![99926041167360, 1686240568492, 267783994035, 5498920560]
  lossCap := 156853873771019305
  prefixCap := 158577756027036364
  degCap := 260
  widCap := 4354

private def p1_killH0_seedTabList : List Mass := [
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
  ![77316, 4566, 1290, 0],
  ![77316, 4566, 1290, 0],
  ![100854, 5820, 1680, 0],
  ![115974, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p1_killH0_seedTab (i : ℕ) : Mass := p1_killH0_seedTabList.getD i (fun _ => 0)
private theorem p1_killH0_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p1_killH0.cutWeight 0) i k = p1_killH0_seedTab i k :=
  running_eq_table 21 (p1_killH0.cutWeight 0) p1_killH0_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p1_killH0_seedLimit_eq : p1_killH0.seedLimit = 572911894 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p1_killH0.cutWeight 0) p1_killH0.history p1_killH0_seedTab p1_killH0_seedRun]
  decide +kernel

private def p1_killH0_pointTabList : List Mass := [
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
  ![0, 0, 77316, 5856],
  ![0, 0, 77316, 5856],
  ![0, 0, 100854, 7500],
  ![0, 0, 115974, 8784],
  ![0, 0, 530820, 8784]
]
private def p1_killH0_pointTab (i : ℕ) : Mass := p1_killH0_pointTabList.getD i (fun _ => 0)
private theorem p1_killH0_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p1_killH0.cutWeight 2) i k = p1_killH0_pointTab i k :=
  running_eq_table 21 (p1_killH0.cutWeight 2) p1_killH0_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p1_killH0_pointLimit_eq : p1_killH0.pointLimit = 455210657748 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p1_killH0.cutWeight 2) (fun _ => p1_killH0.initialMass) p1_killH0_pointTab p1_killH0_pointRun]
  decide +kernel

private def p1_killH0_chTabList : List Mass := [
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
  ![4715356512915, 527153761039, 46585154025, 4380852255],
  ![5666827583040, 644859436156, 94396556800, 5294543520],
  ![7537644309240, 759062563620, 125763893100, 5294543520],
  ![7537644309240, 759062563620, 125763893100, 5294543520],
  ![12066608249280, 1026441927018, 201002457600, 5498920560],
  ![16049602544814, 1273138438059, 267783994035, 5498920560],
  ![99926041167360, 1686240568492, 267783994035, 5498920560]
]
private def p1_killH0_chTab (i : ℕ) : Mass := p1_killH0_chTabList.getD i (fun _ => 0)
private theorem p1_killH0_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p1_killH0.chargedWeight i k = p1_killH0_chTab i k :=
  running_eq_table 21 p1_killH0.chargedWeight p1_killH0_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p1_killH0_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 168356, 785889, [(168356, 108382288517), (110817, 0), (53644, 0), (42780, 0), (29286, 0), (17081, 64797296199), (17081, 0), (17081, 0), (10503, 8387031534), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (4620, 117705675117), (4620, 114203127464), (4620, 0), (4354, 267379363398), (4354, 246696511041), (4354, 413102130433)], [(785889, 28304034905), (560448, 0), (541998, 0), (342128, 0), (221880, 0), (149881, 0), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 8283705095), (66074, 0), (54376, 0), (54376, 9997414025), (54376, 0), (43639, 47811402775), (43639, 31367336300), (43639, 0), (40525, 75238564500), (40525, 66781536435), ((38372422 / 961 : ℚ), 0)]⟩
private def p1_killH0_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p1_killH0_rest : List Koala6972.Band2316.ExactRank.Vertex := [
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
  ⟨742250, 162120, (536664110430521095285 / 1188249132 : ℚ)⟩,
  ⟨745364, 162120, (539544790897295586421 / 1188249132 : ℚ)⟩,
  ⟨(716866907 / 961 : ℚ), 162120, (519031781668576937388853 / 1141907415852 : ℚ)⟩,
  ⟨785889, 162120, (577033415147788924021 / 1188249132 : ℚ)⟩
]
private theorem p1_killH0_pointwise : p1_killH0.Pointwise :=
  pointwise_of_checked p1_killH0 p1_killH0_chTab p1_killH0_chRun p1_killH0_frame p1_killH0_v0 p1_killH0_rest 103092977290591085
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
  · exact height_from_critical_near (p1_killH0.degreeRate 0) (p1_killH0.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 1) (p1_killH0.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 2) (p1_killH0.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 3) (p1_killH0.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 4) (p1_killH0.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 5) (p1_killH0.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 6) (p1_killH0.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 7) (p1_killH0.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 8) (p1_killH0.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 9) (p1_killH0.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 10) (p1_killH0.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 11) (p1_killH0.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 12) (p1_killH0.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 13) (p1_killH0.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 14) (p1_killH0.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 15) (p1_killH0.heightRate 15) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 16) (p1_killH0.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 17) (p1_killH0.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 18) (p1_killH0.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 19) (p1_killH0.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p1_killH0.degreeRate 20) (p1_killH0.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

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
  helperShape := ![⟨310, 430, 95, 5701⟩, ⟨483, 670, 149, 9034⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 38658⟩]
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
    ![260, 4620, 43639, 193953],
    ![260, 4620, 43639, 193953],
    ![260, 4620, 43639, 193953],
    ![260, 4354, 40525, 193953],
    ![260, 4354, 40525, 193953],
    ![260, 4354, (38372422 / 961 : ℚ), (2679231348 / 16129 : ℚ)]
  ]
  degreeRates := [312917640, 274151192, 182754597, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 59360388, 84282640, 97491390, 97491390, 119644320, 138389661, 188248448]
  heightRates := [1124143, 1322447, 2078285, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 6792019, 4727271, 4060180, 4060180, 3273167, 2805005, 2012043]
  retainedCredit := ![99926041167360, 1686240568492, 267783994035, 5498920560]
  lossCap := 160245477797305204
  prefixCap := 161873284107063450
  degCap := 260
  widCap := 4354

private def p2_killH1_seedTabList : List Mass := [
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
  ![77316, 4566, 1290, 0],
  ![77316, 4566, 1290, 0],
  ![100854, 5820, 1680, 0],
  ![115974, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p2_killH1_seedTab (i : ℕ) : Mass := p2_killH1_seedTabList.getD i (fun _ => 0)
private theorem p2_killH1_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p2_killH1.cutWeight 0) i k = p2_killH1_seedTab i k :=
  running_eq_table 21 (p2_killH1.cutWeight 0) p2_killH1_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p2_killH1_seedLimit_eq : p2_killH1.seedLimit = 600365953 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p2_killH1.cutWeight 0) p2_killH1.history p2_killH1_seedTab p2_killH1_seedRun]
  decide +kernel

private def p2_killH1_pointTabList : List Mass := [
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
  ![0, 0, 77316, 5856],
  ![0, 0, 77316, 5856],
  ![0, 0, 100854, 7500],
  ![0, 0, 115974, 8784],
  ![0, 0, 530820, 8784]
]
private def p2_killH1_pointTab (i : ℕ) : Mass := p2_killH1_pointTabList.getD i (fun _ => 0)
private theorem p2_killH1_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p2_killH1.cutWeight 2) i k = p2_killH1_pointTab i k :=
  running_eq_table 21 (p2_killH1.cutWeight 2) p2_killH1_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p2_killH1_pointLimit_eq : p2_killH1.pointLimit = 428501340288 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p2_killH1.cutWeight 2) (fun _ => p2_killH1.initialMass) p2_killH1_pointTab p2_killH1_pointRun]
  decide +kernel

private def p2_killH1_chTabList : List Mass := [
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
  ![4715356512915, 527153761039, 46624728360, 4380852255],
  ![5666827583040, 644859436156, 94396556800, 5294543520],
  ![7537644309240, 759062563620, 125763893100, 5294543520],
  ![7537644309240, 759062563620, 125763893100, 5294543520],
  ![12066608249280, 1026441927018, 201002457600, 5498920560],
  ![16049602544814, 1273138438059, 267783994035, 5498920560],
  ![99926041167360, 1686240568492, 267783994035, 5498920560]
]
private def p2_killH1_chTab (i : ℕ) : Mass := p2_killH1_chTabList.getD i (fun _ => 0)
private theorem p2_killH1_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p2_killH1.chargedWeight i k = p2_killH1_chTab i k :=
  running_eq_table 21 p2_killH1.chargedWeight p2_killH1_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p2_killH1_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 158828, 740788, [(158828, 173185598302), (145698, 0), (70531, 0), (42780, 0), (29286, 0), (17081, 0), (17081, 0), (17081, 0), (10503, 8381017948), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (4620, 117705675117), (4620, 114203127464), (4620, 0), (4354, 267379363398), (4354, 246696511041), (4354, 413102130433)], [(740788, 46624728360), (658818, 0), (658818, 0), (342128, 0), (221880, 0), (149881, 0), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 0), (66074, 0), (54376, 0), (54376, 0), (54376, 0), (43639, 47771828440), (43639, 31367336300), (43639, 0), (40525, 75238564500), (40525, 66781536435), ((38372422 / 961 : ℚ), 0)]⟩
private def p2_killH1_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p2_killH1_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨81970, 0, (75829241667393123445 / 1188249132 : ℚ)⟩,
  ⟨398660, 149127, (230837417985355248757 / 1188249132 : ℚ)⟩,
  ⟨518908, 151761, (339639072583690187893 / 1188249132 : ℚ)⟩,
  ⟨590907, 152592, (405474739719016772725 / 1188249132 : ℚ)⟩,
  ⟨594479, 152592, (408779104082317505653 / 1188249132 : ℚ)⟩,
  ⟨635906, 152592, (447102145089724970101 / 1188249132 : ℚ)⟩,
  ⟨640436, 152592, (451292730354493256821 / 1188249132 : ℚ)⟩,
  ⟨674714, 152592, (483002417265249842293 / 1188249132 : ℚ)⟩,
  ⟨686412, 152592, (493823933032856777845 / 1188249132 : ℚ)⟩,
  ⟨697149, 152592, (503756452676966511733 / 1188249132 : ℚ)⟩,
  ⟨700263, 152592, (506637133143741002869 / 1188249132 : ℚ)⟩,
  ⟨(673524846 / 961 : ℚ), 152592, (487407522567410982595381 / 1141907415852 : ℚ)⟩,
  ⟨740788, 152592, (544125757394234340469 / 1188249132 : ℚ)⟩
]
private theorem p2_killH1_pointwise : p2_killH1.Pointwise :=
  pointwise_of_checked p2_killH1 p2_killH1_chTab p2_killH1_chRun p2_killH1_frame p2_killH1_v0 p2_killH1_rest 93395075054391898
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
  · exact height_from_critical_near (p2_killH1.degreeRate 0) (p2_killH1.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 1) (p2_killH1.heightRate 1) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 2) (p2_killH1.heightRate 2) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 3) (p2_killH1.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 4) (p2_killH1.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 5) (p2_killH1.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 6) (p2_killH1.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 7) (p2_killH1.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 8) (p2_killH1.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 9) (p2_killH1.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 10) (p2_killH1.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 11) (p2_killH1.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 12) (p2_killH1.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 13) (p2_killH1.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 14) (p2_killH1.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 15) (p2_killH1.heightRate 15) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 16) (p2_killH1.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 17) (p2_killH1.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 18) (p2_killH1.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 19) (p2_killH1.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p2_killH1.degreeRate 20) (p2_killH1.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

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

section Prof_p_kH0_t1
def p_kH0_t1 : Profile where
  helperShape := ![⟨365, 506, 113, 6412⟩, ⟨365, 506, 113, 6412⟩, ⟨483, 670, 149, 8457⟩, ⟨901, 1250, 280, 15797⟩, ⟨2100, 2928, 645, 36650⟩]
  historyTable := [
    ![13870, 166460, 775935, 4205093],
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
  degreeRates := [242033875, 158903784, 138318029, 98260808, 66874118, 82249052, 82249052, 75077610, 49862676, 44188165, 62600230, 62600230, 57162260, 70420182, 57033445, 81034920, 93903932, 93903932, 116662380, 135189885, 186847768]
  heightRates := [1513564, 2418633, 2806576, 4027709, 6007300, 4848014, 4848014, 5325388, 8120656, 9189153, 6429725, 6429725, 7061193, 5692226, 7077737, 4920103, 4218104, 4218104, 3356517, 2875154, 2028932]
  retainedCredit := ![99182532209760, 1690605754352, 261592427475, 5638948560]
  lossCap := 151764037193236290
  prefixCap := 153466704005979093
  degCap := 260
  widCap := 4235

private def p_kH0_t1_seedTabList : List Mass := [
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
private def p_kH0_t1_seedTab (i : ℕ) : Mass := p_kH0_t1_seedTabList.getD i (fun _ => 0)
private theorem p_kH0_t1_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_kH0_t1.cutWeight 0) i k = p_kH0_t1_seedTab i k :=
  running_eq_table 21 (p_kH0_t1.cutWeight 0) p_kH0_t1_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_kH0_t1_seedLimit_eq : p_kH0_t1.seedLimit = 558676383 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_kH0_t1.cutWeight 0) p_kH0_t1.history p_kH0_t1_seedTab p_kH0_t1_seedRun]
  decide +kernel

private def p_kH0_t1_pointTabList : List Mass := [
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
private def p_kH0_t1_pointTab (i : ℕ) : Mass := p_kH0_t1_pointTabList.getD i (fun _ => 0)
private theorem p_kH0_t1_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_kH0_t1.cutWeight 2) i k = p_kH0_t1_pointTab i k :=
  running_eq_table 21 (p_kH0_t1.cutWeight 2) p_kH0_t1_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_kH0_t1_pointLimit_eq : p_kH0_t1.pointLimit = 448819353612 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_kH0_t1.cutWeight 2) (fun _ => p_kH0_t1.initialMass) p_kH0_t1_pointTab p_kH0_t1_pointRun]
  decide +kernel

private def p_kH0_t1_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1551921206500, 104824285243, 27349827875, 171032732],
  ![1551921206500, 104824285243, 27349827875, 273305529],
  ![1551921206500, 104824285243, 27349827875, 418179824],
  ![1551921206500, 104824285243, 27349827875, 600128641],
  ![1551921206500, 104824285243, 27349827875, 895087700],
  ![1551921206500, 167702820980, 27349827875, 1444708172],
  ![1551921206500, 167702820980, 27349827875, 1444708172],
  ![1551921206500, 167702820980, 27349827875, 1491108640],
  ![1551921206500, 176648798552, 27349827875, 2273783680],
  ![1551921206500, 188023569991, 27349827875, 2572962840],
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
private def p_kH0_t1_chTab (i : ℕ) : Mass := p_kH0_t1_chTabList.getD i (fun _ => 0)
private theorem p_kH0_t1_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_kH0_t1.chargedWeight i k = p_kH0_t1_chTab i k :=
  running_eq_table 21 p_kH0_t1.chargedWeight p_kH0_t1_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_kH0_t1_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 166460, 775935, [(166460, 104824285243), (106432, 0), (51538, 0), (41193, 0), (28201, 0), (16445, 62878535737), (16445, 0), (16445, 0), (10170, 8945977572), (9503, 11374771439), (6822, 136561607859), (6822, 0), (6015, 48816517518), (6015, 158995939000), (6015, 0), (4467, 92909323596), (4467, 112645418748), (4467, 0), (4235, 259160069182), (4235, 244926258771), (4235, 448567049687)], [(775935, 27349827875), (560448, 0), (520668, 0), (329434, 0), (221880, 0), (144318, 0), (144318, 0), (141206, 0), (101777, 0), (100352, 0), (63611, 7706300925), (63611, 0), (52360, 0), (52360, 10364888590), (52360, 0), (42209, 45338093010), (42209, 30376961880), (42209, 0), (40102, 74856726120), (40102, 65599629075), ((568181868 / 14641 : ℚ), 0)]⟩
private def p_kH0_t1_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_kH0_t1_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨215487, (74784982292376272977 / 925074009882624 : ℚ), 104824285243⟩,
  ⟨255267, (111584426405507055697 / 925074009882624 : ℚ), 104824285243⟩,
  ⟨446501, 159638, (265370430774273602677 / 1188249132 : ℚ)⟩,
  ⟨554055, 159638, (364865840833189344373 / 1188249132 : ℚ)⟩,
  ⟨631617, 160445, (435869896461730149493 / 1188249132 : ℚ)⟩,
  ⟨634729, 160445, (438748726780484875381 / 1188249132 : ℚ)⟩,
  ⟨674158, 160445, (475223469916146857077 / 1188249132 : ℚ)⟩,
  ⟨675583, 160445, (476541700380229596277 / 1188249132 : ℚ)⟩,
  ⟨712324, 160445, (510529844577327084661 / 1188249132 : ℚ)⟩,
  ⟨723575, 160445, (520937852262516487285 / 1188249132 : ℚ)⟩,
  ⟨733726, 160445, (530328278536835003509 / 1188249132 : ℚ)⟩,
  ⟨735833, 160445, (532277409475657692277 / 1188249132 : ℚ)⟩,
  ⟨(10792282467 / 14641 : ℚ), 160445, (7810605105182430959720293 / 17397155541612 : ℚ)⟩,
  ⟨775935, 160445, (569374727419970679925 / 1188249132 : ℚ)⟩
]
private theorem p_kH0_t1_pointwise : p_kH0_t1.Pointwise :=
  pointwise_of_checked p_kH0_t1 p_kH0_t1_chTab p_kH0_t1_chRun p_kH0_t1_frame p_kH0_t1_v0 p_kH0_t1_rest 100538612184403536
    (by decide +kernel) (by decide +kernel) (by rw [p_kH0_t1_seedLimit_eq]; decide +kernel)

private theorem p_kH0_t1_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_kH0_t1.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_kH0_t1.movingShape j) (WideData.reserve j) true k) ≤
      p_kH0_t1.history (i.val + 1) k := by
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

private theorem p_kH0_t1_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_kH0_t1.degreeRate i.val) (p_kH0_t1.heightRate i.val) ∧
    min p_kH0_t1.seedLimit (P1_7_4.dotQ (p_kH0_t1.cutWeight 0 i.val) (p_kH0_t1.history i.val)) ≤ p_kH0_t1.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_kH0_t1.degreeRate i.val : ℚ) ∧
      min p_kH0_t1.seedLimit (P1_7_4.dotQ (p_kH0_t1.cutWeight 0 i.val) (p_kH0_t1.history i.val)) ≤ (p_kH0_t1.degreeRate i.val : ℚ) := by
    rw [p_kH0_t1_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_kH0_t1.degreeRate 0) (p_kH0_t1.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 1) (p_kH0_t1.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 2) (p_kH0_t1.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 3) (p_kH0_t1.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 4) (p_kH0_t1.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 5) (p_kH0_t1.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 6) (p_kH0_t1.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 7) (p_kH0_t1.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 8) (p_kH0_t1.heightRate 8) 22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 9) (p_kH0_t1.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 10) (p_kH0_t1.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 11) (p_kH0_t1.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 12) (p_kH0_t1.heightRate 12) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 13) (p_kH0_t1.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 14) (p_kH0_t1.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 15) (p_kH0_t1.heightRate 15) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 16) (p_kH0_t1.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 17) (p_kH0_t1.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 18) (p_kH0_t1.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 19) (p_kH0_t1.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_kH0_t1.degreeRate 20) (p_kH0_t1.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_kH0_t1_valid : p_kH0_t1.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_kH0_t1_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_kH0_t1_seedLimit_eq]; decide +kernel
  rate_spec := p_kH0_t1_rate_spec
  pointwise := p_kH0_t1_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_kH0_t1_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_kH0_t1

section Prof_p_h0H
def p_h0H : Profile where
  helperShape := ![⟨310, 430, 95, 3996⟩, ⟨365, 506, 113, 6886⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 38658⟩]
  historyTable := [
    ![13260, 152012, 705004, 3562703],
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
    ![260, 4620, 43639, 193953],
    ![260, 4620, 43639, 193953],
    ![260, 4620, 43639, 193953],
    ![260, 4354, 40525, 193953],
    ![260, 4354, 40525, 193953],
    ![260, 4354, (38372422 / 961 : ℚ), (2679231348 / 16129 : ℚ)]
  ]
  degreeRates := [230714528, 164600157, 144905464, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 59360388, 84282640, 97491390, 97491390, 119644320, 138389661, 188248448]
  heightRates := [1606621, 2323932, 2662160, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 6792019, 4727271, 4060180, 4060180, 3273167, 2805005, 2012043]
  retainedCredit := ![99926041167360, 1686240568492, 267783994035, 5498920560]
  lossCap := 137276850965445799
  prefixCap := 138828330109087983
  degCap := 260
  widCap := 4354

private def p_h0H_seedTabList : List Mass := [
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
  ![77316, 4566, 1290, 0],
  ![77316, 4566, 1290, 0],
  ![100854, 5820, 1680, 0],
  ![115974, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_h0H_seedTab (i : ℕ) : Mass := p_h0H_seedTabList.getD i (fun _ => 0)
private theorem p_h0H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h0H.cutWeight 0) i k = p_h0H_seedTab i k :=
  running_eq_table 21 (p_h0H.cutWeight 0) p_h0H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h0H_seedLimit_eq : p_h0H.seedLimit = 553148237 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_h0H.cutWeight 0) p_h0H.history p_h0H_seedTab p_h0H_seedRun]
  decide +kernel

private def p_h0H_pointTabList : List Mass := [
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
  ![0, 0, 77316, 5856],
  ![0, 0, 77316, 5856],
  ![0, 0, 100854, 7500],
  ![0, 0, 115974, 8784],
  ![0, 0, 530820, 8784]
]
private def p_h0H_pointTab (i : ℕ) : Mass := p_h0H_pointTabList.getD i (fun _ => 0)
private theorem p_h0H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h0H.cutWeight 2) i k = p_h0H_pointTab i k :=
  running_eq_table 21 (p_h0H.cutWeight 2) p_h0H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h0H_pointLimit_eq : p_h0H.pointLimit = 405525006432 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_h0H.cutWeight 2) (fun _ => p_h0H.initialMass) p_h0H_pointTab p_h0H_pointRun]
  decide +kernel

private def p_h0H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1588700239808, 101734001710, 26070741664, 181548173],
  ![1588700239808, 101734001710, 26070741664, 262604316],
  ![1588700239808, 101734001710, 26070741664, 396661840],
  ![1588700239808, 101734001710, 26070741664, 571146651],
  ![1588700239808, 101734001710, 26070741664, 869841289],
  ![1588700239808, 173179584716, 26070741664, 1376963534],
  ![1588700239808, 173179584716, 26070741664, 1376963534],
  ![1588700239808, 173179584716, 26070741664, 1427287680],
  ![1588700239808, 181566616250, 26070741664, 2187637200],
  ![1588700239808, 195746142154, 26070741664, 2536479680],
  ![2196440434500, 333481418470, 36587740000, 3443672400],
  ![2196440434500, 333481418470, 36587740000, 3443672400],
  ![2196440434500, 369157063704, 36587740000, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 4380852255],
  ![5666827583040, 644859436156, 94396556800, 5294543520],
  ![7537644309240, 759062563620, 125763893100, 5294543520],
  ![7537644309240, 759062563620, 125763893100, 5294543520],
  ![12066608249280, 1026441927018, 201002457600, 5498920560],
  ![16049602544814, 1273138438059, 267783994035, 5498920560],
  ![99926041167360, 1686240568492, 267783994035, 5498920560]
]
private def p_h0H_chTab (i : ℕ) : Mass := p_h0H_chTabList.getD i (fun _ => 0)
private theorem p_h0H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_h0H.chargedWeight i k = p_h0H_chTab i k :=
  running_eq_table 21 p_h0H.chargedWeight p_h0H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_h0H_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 152012, 705004, [(152012, 101734001710), (110817, 0), (53644, 0), (42780, 0), (29286, 0), (17081, 71445583006), (17081, 0), (17081, 0), (10503, 8387031534), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (4620, 117705675117), (4620, 114203127464), (4620, 0), (4354, 267379363398), (4354, 246696511041), (4354, 413102130433)], [(705004, 26070741664), (560448, 0), (541998, 0), (342128, 0), (221880, 0), (149881, 0), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 10516998336), (66074, 0), (54376, 0), (54376, 9997414025), (54376, 0), (43639, 47811402775), (43639, 31367336300), (43639, 0), (40525, 75238564500), (40525, 66781536435), ((38372422 / 961 : ℚ), 0)]⟩
private def p_h0H_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_h0H_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨144556, (12840584423113013389 / 925074009882624 : ℚ), 101734001710⟩,
  ⟨163006, (29908199905447426189 / 925074009882624 : ℚ), 101734001710⟩,
  ⟨362876, (129907590268574034277 / 925074009882624 : ℚ), 173179584716⟩,
  ⟨483124, 144945, (312841528665410335861 / 1188249132 : ℚ)⟩,
  ⟨555123, 144945, (379445932302949381237 / 1188249132 : ℚ)⟩,
  ⟨558695, 144945, (382750296666250114165 / 1188249132 : ℚ)⟩,
  ⟨600122, 145776, (420304601171445118069 / 1188249132 : ℚ)⟩,
  ⟨604652, 145776, (424495186436213404789 / 1188249132 : ℚ)⟩,
  ⟨638930, 145776, (456204873346969990261 / 1188249132 : ℚ)⟩,
  ⟨650628, 145776, (467026389114576925813 / 1188249132 : ℚ)⟩,
  ⟨661365, 145776, (476958908758686659701 / 1188249132 : ℚ)⟩,
  ⟨664479, 145776, (479839589225461150837 / 1188249132 : ℚ)⟩,
  ⟨(639136422 / 961 : ℚ), 145776, (461655082861944044792629 / 1141907415852 : ℚ)⟩,
  ⟨705004, 145776, (517328213475954488437 / 1188249132 : ℚ)⟩
]
private theorem p_h0H_pointwise : p_h0H.Pointwise :=
  pointwise_of_checked p_h0H p_h0H_chTab p_h0H_chRun p_h0H_frame p_h0H_v0 p_h0H_rest 86426179452118683
    (by decide +kernel) (by decide +kernel) (by rw [p_h0H_seedLimit_eq]; decide +kernel)

private theorem p_h0H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_h0H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_h0H.movingShape j) (WideData.reserve j) true k) ≤
      p_h0H.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 56 (by decide)).trans (by decide +kernel))

private theorem p_h0H_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_h0H.degreeRate i.val) (p_h0H.heightRate i.val) ∧
    min p_h0H.seedLimit (P1_7_4.dotQ (p_h0H.cutWeight 0 i.val) (p_h0H.history i.val)) ≤ p_h0H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_h0H.degreeRate i.val : ℚ) ∧
      min p_h0H.seedLimit (P1_7_4.dotQ (p_h0H.cutWeight 0 i.val) (p_h0H.history i.val)) ≤ (p_h0H.degreeRate i.val : ℚ) := by
    rw [p_h0H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_h0H.degreeRate 0) (p_h0H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 1) (p_h0H.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 2) (p_h0H.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 3) (p_h0H.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 4) (p_h0H.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 5) (p_h0H.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 6) (p_h0H.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 7) (p_h0H.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 8) (p_h0H.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 9) (p_h0H.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 10) (p_h0H.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 11) (p_h0H.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 12) (p_h0H.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 13) (p_h0H.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 14) (p_h0H.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 15) (p_h0H.heightRate 15) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 16) (p_h0H.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 17) (p_h0H.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 18) (p_h0H.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 19) (p_h0H.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h0H.degreeRate 20) (p_h0H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_h0H_valid : p_h0H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_h0H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_h0H_seedLimit_eq]; decide +kernel
  rate_spec := p_h0H_rate_spec
  pointwise := p_h0H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_h0H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_h0H

section Prof_p_h1H
def p_h1H : Profile where
  helperShape := ![⟨310, 430, 95, 5701⟩, ⟨365, 506, 113, 4780⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 38658⟩]
  historyTable := [
    ![13260, 158828, 740788, 4015967],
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
    ![260, 4620, 43639, 193953],
    ![260, 4620, 43639, 193953],
    ![260, 4620, 43639, 193953],
    ![260, 4354, 40525, 193953],
    ![260, 4354, 40525, 193953],
    ![260, 4354, (38372422 / 961 : ℚ), (2679231348 / 16129 : ℚ)]
  ]
  degreeRates := [209511248, 139291632, 125908174, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 59360388, 84282640, 97491390, 97491390, 119644320, 138389661, 188248448]
  heightRates := [1780935, 2785232, 3098082, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 6792019, 4727271, 4060180, 4060180, 3273167, 2805005, 2012043]
  retainedCredit := ![99926041167360, 1686240568492, 267783994035, 5498920560]
  lossCap := 137620481730218730
  prefixCap := 139248229049682290
  degCap := 260
  widCap := 4354

private def p_h1H_seedTabList : List Mass := [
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
  ![77316, 4566, 1290, 0],
  ![77316, 4566, 1290, 0],
  ![100854, 5820, 1680, 0],
  ![115974, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_h1H_seedTab (i : ℕ) : Mass := p_h1H_seedTabList.getD i (fun _ => 0)
private theorem p_h1H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h1H.cutWeight 0) i k = p_h1H_seedTab i k :=
  running_eq_table 21 (p_h1H.cutWeight 0) p_h1H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h1H_seedLimit_eq : p_h1H.seedLimit = 535773899 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_h1H.cutWeight 0) p_h1H.history p_h1H_seedTab p_h1H_seedRun]
  decide +kernel

private def p_h1H_pointTabList : List Mass := [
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
  ![0, 0, 77316, 5856],
  ![0, 0, 77316, 5856],
  ![0, 0, 100854, 7500],
  ![0, 0, 115974, 8784],
  ![0, 0, 530820, 8784]
]
private def p_h1H_pointTab (i : ℕ) : Mass := p_h1H_pointTabList.getD i (fun _ => 0)
private theorem p_h1H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h1H.cutWeight 2) i k = p_h1H_pointTab i k :=
  running_eq_table 21 (p_h1H.cutWeight 2) p_h1H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h1H_pointLimit_eq : p_h1H.pointLimit = 428501340288 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_h1H.cutWeight 2) (fun _ => p_h1H.initialMass) p_h1H_pointTab p_h1H_pointRun]
  decide +kernel

private def p_h1H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1001463765440, 90850789764, 23674771024, 201245655],
  ![1001463765440, 90850789764, 23674771024, 314731216],
  ![1137454443916, 93586231442, 23674771024, 461614218],
  ![1137454443916, 93586231442, 23674771024, 571146651],
  ![1137454443916, 93586231442, 23674771024, 869841289],
  ![1555253979488, 173179584716, 25651189168, 1376963534],
  ![1555253979488, 173179584716, 25651189168, 1376963534],
  ![1555253979488, 173179584716, 25651189168, 1427287680],
  ![1555253979488, 181566616250, 25651189168, 2187637200],
  ![1555253979488, 195746142154, 25651189168, 2536479680],
  ![2196440434500, 333481418470, 36587740000, 3443672400],
  ![2196440434500, 333481418470, 36587740000, 3443672400],
  ![2196440434500, 369157063704, 36587740000, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 3844808240],
  ![4715356512915, 527153761039, 46585154025, 4380852255],
  ![5666827583040, 644859436156, 94396556800, 5294543520],
  ![7537644309240, 759062563620, 125763893100, 5294543520],
  ![7537644309240, 759062563620, 125763893100, 5294543520],
  ![12066608249280, 1026441927018, 201002457600, 5498920560],
  ![16049602544814, 1273138438059, 267783994035, 5498920560],
  ![99926041167360, 1686240568492, 267783994035, 5498920560]
]
private def p_h1H_chTab (i : ℕ) : Mass := p_h1H_chTabList.getD i (fun _ => 0)
private theorem p_h1H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_h1H.chargedWeight i k = p_h1H_chTab i k :=
  running_eq_table 21 p_h1H.chargedWeight p_h1H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_h1H_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 158828, 740788, [(158828, 90850789764), (91336, 0), (44284, 2735441678), (42780, 0), (29286, 0), (17081, 79593353274), (17081, 0), (17081, 0), (10503, 8387031534), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (4620, 117705675117), (4620, 114203127464), (4620, 0), (4354, 267379363398), (4354, 246696511041), (4354, 413102130433)], [(740788, 23674771024), (560448, 0), (447228, 0), (342128, 0), (221880, 0), (149881, 1976418144), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 10936550832), (66074, 0), (54376, 0), (54376, 9997414025), (54376, 0), (43639, 47811402775), (43639, 31367336300), (43639, 0), (40525, 75238564500), (40525, 66781536435), ((38372422 / 961 : ℚ), 0)]⟩
private def p_h1H_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_h1H_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨180340, (58875399940959361477 / 925074009882624 : ℚ), 90850789764⟩,
  ⟨293560, 141747, (140439185739625231477 / 1188249132 : ℚ)⟩,
  ⟨398660, 149127, (230837417985355248757 / 1188249132 : ℚ)⟩,
  ⟨518908, 151761, (339639072583690187893 / 1188249132 : ℚ)⟩,
  ⟨590907, 152592, (405474739719016772725 / 1188249132 : ℚ)⟩,
  ⟨594479, 152592, (408779104082317505653 / 1188249132 : ℚ)⟩,
  ⟨635906, 152592, (447102145089724970101 / 1188249132 : ℚ)⟩,
  ⟨640436, 152592, (451292730354493256821 / 1188249132 : ℚ)⟩,
  ⟨674714, 152592, (483002417265249842293 / 1188249132 : ℚ)⟩,
  ⟨686412, 152592, (493823933032856777845 / 1188249132 : ℚ)⟩,
  ⟨697149, 152592, (503756452676966511733 / 1188249132 : ℚ)⟩,
  ⟨700263, 152592, (506637133143741002869 / 1188249132 : ℚ)⟩,
  ⟨(673524846 / 961 : ℚ), 152592, (487407522567410982595381 / 1141907415852 : ℚ)⟩,
  ⟨740788, 152592, (544125757394234340469 / 1188249132 : ℚ)⟩
]
private theorem p_h1H_pointwise : p_h1H.Pointwise :=
  pointwise_of_checked p_h1H p_h1H_chTab p_h1H_chRun p_h1H_frame p_h1H_v0 p_h1H_rest 93395075054391898
    (by decide +kernel) (by decide +kernel) (by rw [p_h1H_seedLimit_eq]; decide +kernel)

private theorem p_h1H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_h1H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_h1H.movingShape j) (WideData.reserve j) true k) ≤
      p_h1H.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 56 (by decide)).trans (by decide +kernel))

private theorem p_h1H_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_h1H.degreeRate i.val) (p_h1H.heightRate i.val) ∧
    min p_h1H.seedLimit (P1_7_4.dotQ (p_h1H.cutWeight 0 i.val) (p_h1H.history i.val)) ≤ p_h1H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_h1H.degreeRate i.val : ℚ) ∧
      min p_h1H.seedLimit (P1_7_4.dotQ (p_h1H.cutWeight 0 i.val) (p_h1H.history i.val)) ≤ (p_h1H.degreeRate i.val : ℚ) := by
    rw [p_h1H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_h1H.degreeRate 0) (p_h1H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 1) (p_h1H.heightRate 1) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 2) (p_h1H.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 3) (p_h1H.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 4) (p_h1H.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 5) (p_h1H.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 6) (p_h1H.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 7) (p_h1H.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 8) (p_h1H.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 9) (p_h1H.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 10) (p_h1H.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 11) (p_h1H.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 12) (p_h1H.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 13) (p_h1H.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 14) (p_h1H.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 15) (p_h1H.heightRate 15) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 16) (p_h1H.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 17) (p_h1H.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 18) (p_h1H.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 19) (p_h1H.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h1H.degreeRate 20) (p_h1H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_h1H_valid : p_h1H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_h1H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_h1H_seedLimit_eq]; decide +kernel
  rate_spec := p_h1H_rate_spec
  pointwise := p_h1H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_h1H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_h1H

section Prof_p_h4H
def p_h4H : Profile where
  helperShape := ![⟨310, 430, 95, 5701⟩, ⟨365, 506, 113, 6886⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 27660⟩]
  historyTable := [
    ![13260, 158828, 740788, 4015967],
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
  degreeRates := [237436808, 164600157, 144905464, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 56500908, 74652640, 80599776, 80599776, 109294200, 117795456, 181283454]
  heightRates := [1551357, 2323932, 2662160, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 7146132, 5355870, 4945939, 4945939, 3602210, 3324846, 2096024]
  retainedCredit := ![96228883052280, 1707946322616, 227934207360, 6433577010]
  lossCap := 141232243007727463
  prefixCap := 142859990327191023
  degCap := 260
  widCap := 3594

private def p_h4H_seedTabList : List Mass := [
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
private def p_h4H_seedTab (i : ℕ) : Mass := p_h4H_seedTabList.getD i (fun _ => 0)
private theorem p_h4H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h4H.cutWeight 0) i k = p_h4H_seedTab i k :=
  running_eq_table 21 (p_h4H.cutWeight 0) p_h4H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h4H_seedLimit_eq : p_h4H.seedLimit = 550278935 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_h4H.cutWeight 0) p_h4H.history p_h4H_seedTab p_h4H_seedRun]
  decide +kernel

private def p_h4H_pointTabList : List Mass := [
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
private def p_h4H_pointTab (i : ℕ) : Mass := p_h4H_pointTabList.getD i (fun _ => 0)
private theorem p_h4H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h4H.cutWeight 2) i k = p_h4H_pointTab i k :=
  running_eq_table 21 (p_h4H.cutWeight 2) p_h4H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h4H_pointLimit_eq : p_h4H.pointLimit = 428501340288 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_h4H.cutWeight 2) (fun _ => p_h4H.initialMass) p_h4H_pointTab p_h4H_pointRun]
  decide +kernel

private def p_h4H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1634989859888, 103995309846, 26830359304, 175303341],
  ![1634989859888, 103995309846, 26830359304, 262604316],
  ![1634989859888, 103995309846, 26830359304, 396661840],
  ![1634989859888, 103995309846, 26830359304, 571146651],
  ![1634989859888, 103995309846, 26830359304, 869841289],
  ![1634989859888, 173179584716, 26830359304, 1376963534],
  ![1634989859888, 173179584716, 26830359304, 1376963534],
  ![1634989859888, 173179584716, 26830359304, 1427287680],
  ![1634989859888, 181566616250, 26830359304, 2187637200],
  ![1634989859888, 195746142154, 26830359304, 2536479680],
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
private def p_h4H_chTab (i : ℕ) : Mass := p_h4H_chTabList.getD i (fun _ => 0)
private theorem p_h4H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_h4H.chargedWeight i k = p_h4H_chTab i k :=
  running_eq_table 21 p_h4H.chargedWeight p_h4H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_h4H_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 158828, 740788, [(158828, 103995309846), (110817, 0), (53644, 0), (42780, 0), (29286, 0), (17081, 69184274870), (17081, 0), (17081, 0), (10503, 8387031534), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (3786, 122605757481), (3786, 0), (3786, 0), (3704, 349630012820), (3704, 83287267884), ((1183437284 / 329219 : ℚ), 625269523392)], [(740788, 26830359304), (560448, 0), (541998, 0), (342128, 0), (221880, 0), (149881, 0), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 9757380696), (66074, 0), (54376, 0), (54376, 9997414025), (54376, 0), (37930, 37025802775), (37930, 20362754240), (37930, 0), (36616, 79640544960), (36616, 44319951360), ((5908488 / 169 : ℚ), 0)]⟩
private def p_h4H_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_h4H_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨180340, (43256435362966292653 / 925074009882624 : ℚ), 103995309846⟩,
  ⟨198790, (60324050845300705453 / 925074009882624 : ℚ), 103995309846⟩,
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
private theorem p_h4H_pointwise : p_h4H.Pointwise :=
  pointwise_of_checked p_h4H p_h4H_chTab p_h4H_chRun p_h4H_frame p_h4H_v0 p_h4H_rest 90538860194516077
    (by decide +kernel) (by decide +kernel) (by rw [p_h4H_seedLimit_eq]; decide +kernel)

private theorem p_h4H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_h4H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_h4H.movingShape j) (WideData.reserve j) true k) ≤
      p_h4H.history (i.val + 1) k := by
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

private theorem p_h4H_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_h4H.degreeRate i.val) (p_h4H.heightRate i.val) ∧
    min p_h4H.seedLimit (P1_7_4.dotQ (p_h4H.cutWeight 0 i.val) (p_h4H.history i.val)) ≤ p_h4H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_h4H.degreeRate i.val : ℚ) ∧
      min p_h4H.seedLimit (P1_7_4.dotQ (p_h4H.cutWeight 0 i.val) (p_h4H.history i.val)) ≤ (p_h4H.degreeRate i.val : ℚ) := by
    rw [p_h4H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_h4H.degreeRate 0) (p_h4H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 1) (p_h4H.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 2) (p_h4H.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 3) (p_h4H.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 4) (p_h4H.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 5) (p_h4H.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 6) (p_h4H.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 7) (p_h4H.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 8) (p_h4H.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 9) (p_h4H.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 10) (p_h4H.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 11) (p_h4H.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 12) (p_h4H.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 13) (p_h4H.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 14) (p_h4H.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 15) (p_h4H.heightRate 15) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 16) (p_h4H.heightRate 16) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 17) (p_h4H.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 18) (p_h4H.heightRate 18) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 19) (p_h4H.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h4H.degreeRate 20) (p_h4H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_h4H_valid : p_h4H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_h4H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_h4H_seedLimit_eq]; decide +kernel
  rate_spec := p_h4H_rate_spec
  pointwise := p_h4H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_h4H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_h4H

section Prof_p_h01H
def p_h01H : Profile where
  helperShape := ![⟨310, 430, 95, 3996⟩, ⟨365, 506, 113, 4780⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 38658⟩]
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
    ![260, 4620, 43639, 193953],
    ![260, 4620, 43639, 193953],
    ![260, 4620, 43639, 193953],
    ![260, 4354, 40525, 193953],
    ![260, 4354, 40525, 193953],
    ![260, 4354, (38372422 / 961 : ℚ), (2679231348 / 16129 : ℚ)]
  ]
  degreeRates := [202788968, 139291632, 125908174, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 59360388, 84282640, 97491390, 97491390, 119644320, 138389661, 188248448]
  heightRates := [1836719, 2785232, 3098082, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 6792019, 4727271, 4060180, 4060180, 3273167, 2805005, 2012043]
  retainedCredit := ![99926041167360, 1686240568492, 267783994035, 5498920560]
  lossCap := 130267966524140683
  prefixCap := 131819445667782867
  degCap := 260
  widCap := 4354

private def p_h01H_seedTabList : List Mass := [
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
  ![77316, 4566, 1290, 0],
  ![77316, 4566, 1290, 0],
  ![100854, 5820, 1680, 0],
  ![115974, 6849, 1935, 0],
  ![530820, 6849, 1935, 0]
]
private def p_h01H_seedTab (i : ℕ) : Mass := p_h01H_seedTabList.getD i (fun _ => 0)
private theorem p_h01H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h01H.cutWeight 0) i k = p_h01H_seedTab i k :=
  running_eq_table 21 (p_h01H.cutWeight 0) p_h01H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h01H_seedLimit_eq : p_h01H.seedLimit = 529051619 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_h01H.cutWeight 0) p_h01H.history p_h01H_seedTab p_h01H_seedRun]
  decide +kernel

private def p_h01H_pointTabList : List Mass := [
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
  ![0, 0, 77316, 5856],
  ![0, 0, 77316, 5856],
  ![0, 0, 100854, 7500],
  ![0, 0, 115974, 8784],
  ![0, 0, 530820, 8784]
]
private def p_h01H_pointTab (i : ℕ) : Mass := p_h01H_pointTabList.getD i (fun _ => 0)
private theorem p_h01H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h01H.cutWeight 2) i k = p_h01H_pointTab i k :=
  running_eq_table 21 (p_h01H.cutWeight 2) p_h01H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h01H_pointLimit_eq : p_h01H.pointLimit = 405525006432 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_h01H.cutWeight 2) (fun _ => p_h01H.initialMass) p_h01H_pointTab p_h01H_pointRun]
  decide +kernel

private def p_h01H_chTabList : List Mass := [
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
  ![4715356512915, 527153761039, 46585154025, 4380852255],
  ![5666827583040, 644859436156, 94396556800, 5294543520],
  ![7537644309240, 759062563620, 125763893100, 5294543520],
  ![7537644309240, 759062563620, 125763893100, 5294543520],
  ![12066608249280, 1026441927018, 201002457600, 5498920560],
  ![16049602544814, 1273138438059, 267783994035, 5498920560],
  ![99926041167360, 1686240568492, 267783994035, 5498920560]
]
private def p_h01H_chTab (i : ℕ) : Mass := p_h01H_chTabList.getD i (fun _ => 0)
private theorem p_h01H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_h01H.chargedWeight i k = p_h01H_chTab i k :=
  running_eq_table 21 p_h01H.chargedWeight p_h01H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_h01H_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 152012, 705004, [(152012, 88475581244), (91336, 0), (44284, 5110650198), (42780, 0), (29286, 0), (17081, 79593353274), (17081, 0), (17081, 0), (10503, 8387031534), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (4620, 117705675117), (4620, 114203127464), (4620, 0), (4354, 267379363398), (4354, 246696511041), (4354, 413102130433)], [(705004, 22915153384), (560448, 0), (447228, 0), (342128, 0), (221880, 0), (149881, 2736035784), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 10936550832), (66074, 0), (54376, 0), (54376, 9997414025), (54376, 0), (43639, 47811402775), (43639, 31367336300), (43639, 0), (40525, 75238564500), (40525, 66781536435), ((38372422 / 961 : ℚ), 0)]⟩
private def p_h01H_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_h01H_rest : List Koala6972.Band2316.ExactRank.Vertex := [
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
  ⟨661365, 145776, (476958908758686659701 / 1188249132 : ℚ)⟩,
  ⟨664479, 145776, (479839589225461150837 / 1188249132 : ℚ)⟩,
  ⟨(639136422 / 961 : ℚ), 145776, (461655082861944044792629 / 1141907415852 : ℚ)⟩,
  ⟨705004, 145776, (517328213475954488437 / 1188249132 : ℚ)⟩
]
private theorem p_h01H_pointwise : p_h01H.Pointwise :=
  pointwise_of_checked p_h01H p_h01H_chTab p_h01H_chRun p_h01H_frame p_h01H_v0 p_h01H_rest 86426179452118683
    (by decide +kernel) (by decide +kernel) (by rw [p_h01H_seedLimit_eq]; decide +kernel)

private theorem p_h01H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_h01H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_h01H.movingShape j) (WideData.reserve j) true k) ≤
      p_h01H.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 56 (by decide)).trans (by decide +kernel))

private theorem p_h01H_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_h01H.degreeRate i.val) (p_h01H.heightRate i.val) ∧
    min p_h01H.seedLimit (P1_7_4.dotQ (p_h01H.cutWeight 0 i.val) (p_h01H.history i.val)) ≤ p_h01H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_h01H.degreeRate i.val : ℚ) ∧
      min p_h01H.seedLimit (P1_7_4.dotQ (p_h01H.cutWeight 0 i.val) (p_h01H.history i.val)) ≤ (p_h01H.degreeRate i.val : ℚ) := by
    rw [p_h01H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_h01H.degreeRate 0) (p_h01H.heightRate 0) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 1) (p_h01H.heightRate 1) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 2) (p_h01H.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 3) (p_h01H.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 4) (p_h01H.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 5) (p_h01H.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 6) (p_h01H.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 7) (p_h01H.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 8) (p_h01H.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 9) (p_h01H.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 10) (p_h01H.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 11) (p_h01H.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 12) (p_h01H.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 13) (p_h01H.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 14) (p_h01H.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 15) (p_h01H.heightRate 15) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 16) (p_h01H.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 17) (p_h01H.heightRate 17) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 18) (p_h01H.heightRate 18) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 19) (p_h01H.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h01H.degreeRate 20) (p_h01H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_h01H_valid : p_h01H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_h01H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_h01H_seedLimit_eq]; decide +kernel
  rate_spec := p_h01H_rate_spec
  pointwise := p_h01H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_h01H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_h01H

section Prof_p_h04H
def p_h04H : Profile where
  helperShape := ![⟨310, 430, 95, 3996⟩, ⟨365, 506, 113, 6886⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 27660⟩]
  historyTable := [
    ![13260, 152012, 705004, 3562703],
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
  degreeRates := [230714528, 164600157, 144905464, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 56500908, 74652640, 80599776, 80599776, 109294200, 117795456, 181283454]
  heightRates := [1606621, 2323932, 2662160, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 7146132, 5355870, 4945939, 4945939, 3602210, 3324846, 2096024]
  retainedCredit := ![96228883052280, 1707946322616, 227934207360, 6433577010]
  lossCap := 133557273784342473
  prefixCap := 135108752927984657
  degCap := 260
  widCap := 3594

private def p_h04H_seedTabList : List Mass := [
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
private def p_h04H_seedTab (i : ℕ) : Mass := p_h04H_seedTabList.getD i (fun _ => 0)
private theorem p_h04H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h04H.cutWeight 0) i k = p_h04H_seedTab i k :=
  running_eq_table 21 (p_h04H.cutWeight 0) p_h04H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h04H_seedLimit_eq : p_h04H.seedLimit = 543556655 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_h04H.cutWeight 0) p_h04H.history p_h04H_seedTab p_h04H_seedRun]
  decide +kernel

private def p_h04H_pointTabList : List Mass := [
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
private def p_h04H_pointTab (i : ℕ) : Mass := p_h04H_pointTabList.getD i (fun _ => 0)
private theorem p_h04H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h04H.cutWeight 2) i k = p_h04H_pointTab i k :=
  running_eq_table 21 (p_h04H.cutWeight 2) p_h04H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h04H_pointLimit_eq : p_h04H.pointLimit = 405525006432 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_h04H.cutWeight 2) (fun _ => p_h04H.initialMass) p_h04H_pointTab p_h04H_pointRun]
  decide +kernel

private def p_h04H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1588700239808, 101734001710, 26070741664, 181548173],
  ![1588700239808, 101734001710, 26070741664, 262604316],
  ![1588700239808, 101734001710, 26070741664, 396661840],
  ![1588700239808, 101734001710, 26070741664, 571146651],
  ![1588700239808, 101734001710, 26070741664, 869841289],
  ![1588700239808, 173179584716, 26070741664, 1376963534],
  ![1588700239808, 173179584716, 26070741664, 1376963534],
  ![1588700239808, 173179584716, 26070741664, 1427287680],
  ![1588700239808, 181566616250, 26070741664, 2187637200],
  ![1588700239808, 195746142154, 26070741664, 2536479680],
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
private def p_h04H_chTab (i : ℕ) : Mass := p_h04H_chTabList.getD i (fun _ => 0)
private theorem p_h04H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_h04H.chargedWeight i k = p_h04H_chTab i k :=
  running_eq_table 21 p_h04H.chargedWeight p_h04H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_h04H_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 152012, 705004, [(152012, 101734001710), (110817, 0), (53644, 0), (42780, 0), (29286, 0), (17081, 71445583006), (17081, 0), (17081, 0), (10503, 8387031534), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (3786, 122605757481), (3786, 0), (3786, 0), (3704, 349630012820), (3704, 83287267884), ((1183437284 / 329219 : ℚ), 625269523392)], [(705004, 26070741664), (560448, 0), (541998, 0), (342128, 0), (221880, 0), (149881, 0), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 10516998336), (66074, 0), (54376, 0), (54376, 9997414025), (54376, 0), (37930, 37025802775), (37930, 20362754240), (37930, 0), (36616, 79640544960), (36616, 44319951360), ((5908488 / 169 : ℚ), 0)]⟩
private def p_h04H_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_h04H_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨144556, (12840584423113013389 / 925074009882624 : ℚ), 101734001710⟩,
  ⟨163006, (29908199905447426189 / 925074009882624 : ℚ), 101734001710⟩,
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
private theorem p_h04H_pointwise : p_h04H.Pointwise :=
  pointwise_of_checked p_h04H p_h04H_chTab p_h04H_chRun p_h04H_frame p_h04H_v0 p_h04H_rest 83532697365017879
    (by decide +kernel) (by decide +kernel) (by rw [p_h04H_seedLimit_eq]; decide +kernel)

private theorem p_h04H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_h04H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_h04H.movingShape j) (WideData.reserve j) true k) ≤
      p_h04H.history (i.val + 1) k := by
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

private theorem p_h04H_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_h04H.degreeRate i.val) (p_h04H.heightRate i.val) ∧
    min p_h04H.seedLimit (P1_7_4.dotQ (p_h04H.cutWeight 0 i.val) (p_h04H.history i.val)) ≤ p_h04H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_h04H.degreeRate i.val : ℚ) ∧
      min p_h04H.seedLimit (P1_7_4.dotQ (p_h04H.cutWeight 0 i.val) (p_h04H.history i.val)) ≤ (p_h04H.degreeRate i.val : ℚ) := by
    rw [p_h04H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_h04H.degreeRate 0) (p_h04H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 1) (p_h04H.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 2) (p_h04H.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 3) (p_h04H.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 4) (p_h04H.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 5) (p_h04H.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 6) (p_h04H.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 7) (p_h04H.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 8) (p_h04H.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 9) (p_h04H.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 10) (p_h04H.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 11) (p_h04H.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 12) (p_h04H.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 13) (p_h04H.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 14) (p_h04H.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 15) (p_h04H.heightRate 15) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 16) (p_h04H.heightRate 16) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 17) (p_h04H.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 18) (p_h04H.heightRate 18) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 19) (p_h04H.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h04H.degreeRate 20) (p_h04H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_h04H_valid : p_h04H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_h04H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_h04H_seedLimit_eq]; decide +kernel
  rate_spec := p_h04H_rate_spec
  pointwise := p_h04H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_h04H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_h04H

section Prof_p_h14H
def p_h14H : Profile where
  helperShape := ![⟨310, 430, 95, 5701⟩, ⟨365, 506, 113, 4780⟩, ⟨483, 670, 149, 9034⟩, ⟨901, 1250, 280, 16809⟩, ⟨2100, 2928, 645, 27660⟩]
  historyTable := [
    ![13260, 158828, 740788, 4015967],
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
  degreeRates := [209511248, 139291632, 125908174, 102869870, 68744000, 86077816, 86077816, 78378250, 51791822, 44820445, 65335250, 65335250, 58719960, 72225045, 56500908, 74652640, 80599776, 80599776, 109294200, 117795456, 181283454]
  heightRates := [1780935, 2785232, 3098082, 3833199, 5837861, 4620683, 4620683, 5097456, 7812990, 9058856, 6149415, 6149415, 6865729, 5548792, 7146132, 5355870, 4945939, 4945939, 3602210, 3324846, 2096024]
  retainedCredit := ![96228883052280, 1707946322616, 227934207360, 6433577010]
  lossCap := 133938171776340387
  prefixCap := 135565919095803947
  degCap := 260
  widCap := 3594

private def p_h14H_seedTabList : List Mass := [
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
private def p_h14H_seedTab (i : ℕ) : Mass := p_h14H_seedTabList.getD i (fun _ => 0)
private theorem p_h14H_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h14H.cutWeight 0) i k = p_h14H_seedTab i k :=
  running_eq_table 21 (p_h14H.cutWeight 0) p_h14H_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h14H_seedLimit_eq : p_h14H.seedLimit = 526182317 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p_h14H.cutWeight 0) p_h14H.history p_h14H_seedTab p_h14H_seedRun]
  decide +kernel

private def p_h14H_pointTabList : List Mass := [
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
private def p_h14H_pointTab (i : ℕ) : Mass := p_h14H_pointTabList.getD i (fun _ => 0)
private theorem p_h14H_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p_h14H.cutWeight 2) i k = p_h14H_pointTab i k :=
  running_eq_table 21 (p_h14H.cutWeight 2) p_h14H_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p_h14H_pointLimit_eq : p_h14H.pointLimit = 428501340288 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p_h14H.cutWeight 2) (fun _ => p_h14H.initialMass) p_h14H_pointTab p_h14H_pointRun]
  decide +kernel

private def p_h14H_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1001463765440, 90850789764, 23674771024, 201245655],
  ![1001463765440, 90850789764, 23674771024, 314731216],
  ![1137454443916, 93586231442, 23674771024, 461614218],
  ![1137454443916, 93586231442, 23674771024, 571146651],
  ![1137454443916, 93586231442, 23674771024, 869841289],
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
private def p_h14H_chTab (i : ℕ) : Mass := p_h14H_chTabList.getD i (fun _ => 0)
private theorem p_h14H_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p_h14H.chargedWeight i k = p_h14H_chTab i k :=
  running_eq_table 21 p_h14H.chargedWeight p_h14H_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p_h14H_frame : Koala6972.Band2316.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 158828, 740788, [(158828, 90850789764), (91336, 0), (44284, 2735441678), (42780, 0), (29286, 0), (17081, 79593353274), (17081, 0), (17081, 0), (10503, 8387031534), (9701, 14179525904), (7067, 137735276316), (7067, 0), (6236, 35675645234), (6236, 157996697335), (6236, 0), (3786, 122605757481), (3786, 0), (3786, 0), (3704, 349630012820), (3704, 83287267884), ((1183437284 / 329219 : ℚ), 625269523392)], [(740788, 23674771024), (560448, 0), (447228, 0), (342128, 0), (221880, 0), (149881, 1976418144), (149881, 0), (146309, 0), (104882, 0), (100352, 0), (66074, 10936550832), (66074, 0), (54376, 0), (54376, 9997414025), (54376, 0), (37930, 37025802775), (37930, 20362754240), (37930, 0), (36616, 79640544960), (36616, 44319951360), ((5908488 / 169 : ℚ), 0)]⟩
private def p_h14H_v0 : Koala6972.Band2316.ExactRank.Vertex := ⟨0, 0, (925077314434165 / 1188249132 : ℚ)⟩
private def p_h14H_rest : List Koala6972.Band2316.ExactRank.Vertex := [
  ⟨180340, (58875399940959361477 / 925074009882624 : ℚ), 90850789764⟩,
  ⟨293560, 141747, (140439185739625231477 / 1188249132 : ℚ)⟩,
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
private theorem p_h14H_pointwise : p_h14H.Pointwise :=
  pointwise_of_checked p_h14H p_h14H_chTab p_h14H_chRun p_h14H_frame p_h14H_v0 p_h14H_rest 90538860194516077
    (by decide +kernel) (by decide +kernel) (by rw [p_h14H_seedLimit_eq]; decide +kernel)

private theorem p_h14H_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p_h14H.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p_h14H.movingShape j) (WideData.reserve j) true k) ≤
      p_h14H.history (i.val + 1) k := by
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

private theorem p_h14H_rate_spec (i : Fin 21) :
    Band.near.RateOK (p_h14H.degreeRate i.val) (p_h14H.heightRate i.val) ∧
    min p_h14H.seedLimit (P1_7_4.dotQ (p_h14H.cutWeight 0 i.val) (p_h14H.history i.val)) ≤ p_h14H.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p_h14H.degreeRate i.val : ℚ) ∧
      min p_h14H.seedLimit (P1_7_4.dotQ (p_h14H.cutWeight 0 i.val) (p_h14H.history i.val)) ≤ (p_h14H.degreeRate i.val : ℚ) := by
    rw [p_h14H_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p_h14H.degreeRate 0) (p_h14H.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 1) (p_h14H.heightRate 1) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 2) (p_h14H.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 3) (p_h14H.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 4) (p_h14H.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 5) (p_h14H.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 6) (p_h14H.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 7) (p_h14H.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 8) (p_h14H.heightRate 8) 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 9) (p_h14H.heightRate 9) 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 10) (p_h14H.heightRate 10) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 11) (p_h14H.heightRate 11) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 12) (p_h14H.heightRate 12) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 13) (p_h14H.heightRate 13) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 14) (p_h14H.heightRate 14) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 15) (p_h14H.heightRate 15) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 16) (p_h14H.heightRate 16) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 17) (p_h14H.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 18) (p_h14H.heightRate 18) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 19) (p_h14H.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p_h14H.degreeRate 20) (p_h14H.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p_h14H_valid : p_h14H.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p_h14H_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_h14H_seedLimit_eq]; decide +kernel
  rate_spec := p_h14H_rate_spec
  pointwise := p_h14H_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p_h14H_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p_h14H
end
end Koala6972.Band2316.WideProfiles
