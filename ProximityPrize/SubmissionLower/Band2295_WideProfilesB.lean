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

section Prof_p7b_H4shr19900
def p7b_H4shr19900 : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 19900⟩]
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
    ![292, 3481, 36131, 129111],
    ![292, 3481, 36131, 129111],
    ![292, 3481, 36131, 129111],
    ![292, 3481, 35778, 129111],
    ![292, 3481, 35778, 129111],
    ![292, (27114091 / 8410 : ℚ), (429993036 / 13225 : ℚ), (1387786200 / 12769 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 69189398, 91786308, 87716328, 83528464, 136900038, 124501623, 194849441]
  heightRates := [1421676, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5796299, 4323983, 4529160, 4771060, 2837073, 3136746, 1932050]
  retainedCredit := ![103429980271620, 1665456345244, 302275283904, 7127963640]
  lossCap := 157172476925407940
  prefixCap := 158876668132611885
  degCap := 292
  widCap := 3224

private def p7b_H4shr19900_seedTabList : List Mass := [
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
private def p7b_H4shr19900_seedTab (i : ℕ) : Mass := p7b_H4shr19900_seedTabList.getD i (fun _ => 0)
private theorem p7b_H4shr19900_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p7b_H4shr19900.cutWeight 0) i k = p7b_H4shr19900_seedTab i k :=
  running_eq_table 21 (p7b_H4shr19900.cutWeight 0) p7b_H4shr19900_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p7b_H4shr19900_seedLimit_eq : p7b_H4shr19900.seedLimit = 621567517 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p7b_H4shr19900.cutWeight 0) p7b_H4shr19900.history p7b_H4shr19900_seedTab p7b_H4shr19900_seedRun]
  decide +kernel

private def p7b_H4shr19900_pointTabList : List Mass := [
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
private def p7b_H4shr19900_pointTab (i : ℕ) : Mass := p7b_H4shr19900_pointTabList.getD i (fun _ => 0)
private theorem p7b_H4shr19900_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p7b_H4shr19900.cutWeight 2) i k = p7b_H4shr19900_pointTab i k :=
  running_eq_table 21 (p7b_H4shr19900.cutWeight 2) p7b_H4shr19900_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p7b_H4shr19900_pointLimit_eq : p7b_H4shr19900.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p7b_H4shr19900.cutWeight 2) (fun _ => p7b_H4shr19900.initialMass) p7b_H4shr19900_pointTab p7b_H4shr19900_pointRun]
  decide +kernel

private def p7b_H4shr19900_chTabList : List Mass := [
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
  ![7010192764456, 548963278378, 71559949644, 4329835353],
  ![7010192764456, 781664970304, 135109445376, 6364902976],
  ![7010192764456, 781664970304, 135109445376, 6766565040],
  ![7010192764456, 781664970304, 135109445376, 7127963640],
  ![14367932788176, 1369683783036, 302275283904, 7127963640],
  ![14367932788176, 1369683783036, 302275283904, 7127963640],
  ![103429980271620, 1665456345244, 302275283904, 7127963640]
]
private def p7b_H4shr19900_chTab (i : ℕ) : Mass := p7b_H4shr19900_chTabList.getD i (fun _ => 0)
private theorem p7b_H4shr19900_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p7b_H4shr19900.chargedWeight i k = p7b_H4shr19900_chTab i k :=
  running_eq_table 21 p7b_H4shr19900.chargedWeight p7b_H4shr19900_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p7b_H4shr19900_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 64867667552), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (3481, 232701691926), (3481, 0), (3481, 0), (3481, 588018812732), (3481, 0), ((27114091 / 8410 : ℚ), 295772562208)], [(767142, 30563425200), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 7037928656), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (36131, 63549495732), (36131, 0), (36131, 0), (35778, 167165838528), (35778, 0), ((429993036 / 13225 : ℚ), 0)]⟩
private def p7b_H4shr19900_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p7b_H4shr19900_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨410649, (8824691771528488915 / 57845495365632 : ℚ), 200889092156⟩,
  ⟨540102, 156396, (155370050433269954353 / 520222005 : ℚ)⟩,
  ⟨611171, 156396, (184147201004250658609 / 520222005 : ℚ)⟩,
  ⟨614547, 156396, (185514205750731274033 / 520222005 : ℚ)⟩,
  ⟨659899, 156396, (203878068091486271281 / 520222005 : ℚ)⟩,
  ⟨690472, 157103, (43194272608723205693 / 104044401 : ℚ)⟩,
  ⟨705983, 157103, (222252053393930254129 / 520222005 : ℚ)⟩,
  ⟨731011, 157103, (232386352800007518001 / 520222005 : ℚ)⟩,
  ⟨731364, 157103, (232529289019055994673 / 520222005 : ℚ)⟩,
  ⟨(9715459914 / 13225 : ℚ), 157103, (3092680588108881968886361 / 6879936016125 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem p7b_H4shr19900_pointwise : p7b_H4shr19900.Pointwise :=
  pointwise_of_checked p7b_H4shr19900 p7b_H4shr19900_chTab p7b_H4shr19900_chRun p7b_H4shr19900_frame p7b_H4shr19900_v0 p7b_H4shr19900_rest 98230410292842661
    (by decide +kernel) (by decide +kernel) (by rw [p7b_H4shr19900_seedLimit_eq]; decide +kernel)

private theorem p7b_H4shr19900_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p7b_H4shr19900.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p7b_H4shr19900.movingShape j) (WideData.reserve j) true k) ≤
      p7b_H4shr19900.history (i.val + 1) k := by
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

private theorem p7b_H4shr19900_rate_spec (i : Fin 21) :
    Band.near.RateOK (p7b_H4shr19900.degreeRate i.val) (p7b_H4shr19900.heightRate i.val) ∧
    min p7b_H4shr19900.seedLimit (P1_7_4.dotQ (p7b_H4shr19900.cutWeight 0 i.val) (p7b_H4shr19900.history i.val)) ≤ p7b_H4shr19900.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p7b_H4shr19900.degreeRate i.val : ℚ) ∧
      min p7b_H4shr19900.seedLimit (P1_7_4.dotQ (p7b_H4shr19900.cutWeight 0 i.val) (p7b_H4shr19900.history i.val)) ≤ (p7b_H4shr19900.degreeRate i.val : ℚ) := by
    rw [p7b_H4shr19900_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 0) (p7b_H4shr19900.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 1) (p7b_H4shr19900.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 2) (p7b_H4shr19900.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 3) (p7b_H4shr19900.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 4) (p7b_H4shr19900.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 5) (p7b_H4shr19900.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 6) (p7b_H4shr19900.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 7) (p7b_H4shr19900.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 8) (p7b_H4shr19900.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 9) (p7b_H4shr19900.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 10) (p7b_H4shr19900.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 11) (p7b_H4shr19900.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 12) (p7b_H4shr19900.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 13) (p7b_H4shr19900.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 14) (p7b_H4shr19900.heightRate 14) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 15) (p7b_H4shr19900.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 16) (p7b_H4shr19900.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 17) (p7b_H4shr19900.heightRate 17) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 18) (p7b_H4shr19900.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 19) (p7b_H4shr19900.heightRate 19) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p7b_H4shr19900.degreeRate 20) (p7b_H4shr19900.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p7b_H4shr19900_valid : p7b_H4shr19900.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p7b_H4shr19900_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p7b_H4shr19900_seedLimit_eq]; decide +kernel
  rate_spec := p7b_H4shr19900_rate_spec
  pointwise := p7b_H4shr19900_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p7b_H4shr19900_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p7b_H4shr19900

section Prof_p8_all5_mid
def p8_all5_mid : Profile where
  helperShape := ![⟨325, 453, 98, 3850⟩, ⟨384, 532, 120, 4500⟩, ⟨506, 701, 157, 5950⟩, ⟨1200, 1673, 368, 12200⟩, ⟨2387, 3322, 747, 25000⟩]
  historyTable := [
    ![13403, 157006, 730560, 3759981],
    ![8851, 93075, 576240, 2941225],
    ![4232, 45147, 453338, 2121750],
    ![3439, 35723, 284575, 1304373],
    ![2373, 24450, 227040, 1115136],
    ![1372, 14225, 128159, 636273],
    ![1372, 14225, 128159, 636273],
    ![1301, 14225, 123685, 636273],
    ![966, 10697, 107243, 498614],
    ![523, 10181, 105154, 498614],
    ![523, 6294, 63791, 249376],
    ![523, 6294, 63791, 249376],
    ![523, 5713, 52734, 221475],
    ![443, 5713, 52734, 221475],
    ![292, 5713, 52734, 221475],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 37799, 149131],
    ![292, 3868, 37799, 149131],
    ![292, (30288841 / 8410 : ℚ), (53424404 / 1521 : ℚ), (7387500 / 59 : ℚ)]
  ]
  degreeRates := [212667172, 147325200, 120914434, 84573637, 63065430, 72045526, 72045526, 79951905, 65210209, 58363477, 78773067, 76138716, 75249311, 86521127, 61403273, 90743088, 92873670, 91664206, 135121032, 136487859, 198438928]
  heightRates := [1754626, 2610584, 3236993, 4709016, 6380723, 5561905, 5561905, 4987749, 6160952, 6905486, 5069139, 5251022, 5312429, 4593409, 6555532, 4376574, 4269167, 4330139, 2876066, 2846108, 1888778]
  retainedCredit := ![105335351760960, 1654274577512, 305869292019, 6469227666]
  lossCap := 139650024217502617
  prefixCap := 141276245746761598
  degCap := 292
  widCap := 3601

private def p8_all5_mid_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![4500, 412, 120, 0],
  ![4500, 412, 120, 0],
  ![5950, 544, 157, 0],
  ![5950, 544, 157, 0],
  ![5950, 544, 157, 0],
  ![11900, 1088, 314, 0],
  ![11900, 1088, 314, 0],
  ![12200, 1305, 368, 0],
  ![12200, 1305, 368, 0],
  ![12200, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![73200, 7830, 2208, 0],
  ![75000, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p8_all5_mid_seedTab (i : ℕ) : Mass := p8_all5_mid_seedTabList.getD i (fun _ => 0)
private theorem p8_all5_mid_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p8_all5_mid.cutWeight 0) i k = p8_all5_mid_seedTab i k :=
  running_eq_table 21 (p8_all5_mid.cutWeight 0) p8_all5_mid_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p8_all5_mid_seedLimit_eq : p8_all5_mid.seedLimit = 559944446 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p8_all5_mid.cutWeight 0) p8_all5_mid.history p8_all5_mid_seedTab p8_all5_mid_seedRun]
  decide +kernel

private def p8_all5_mid_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 4500, 532],
  ![0, 0, 4500, 532],
  ![0, 0, 5950, 701],
  ![0, 0, 5950, 701],
  ![0, 0, 5950, 701],
  ![0, 0, 11900, 1402],
  ![0, 0, 11900, 1402],
  ![0, 0, 12200, 1673],
  ![0, 0, 12200, 1673],
  ![0, 0, 12200, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73200, 10038],
  ![0, 0, 75000, 10038],
  ![0, 0, 530820, 10038]
]
private def p8_all5_mid_pointTab (i : ℕ) : Mass := p8_all5_mid_pointTabList.getD i (fun _ => 0)
private theorem p8_all5_mid_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p8_all5_mid.cutWeight 2) i k = p8_all5_mid_pointTab i k :=
  running_eq_table 21 (p8_all5_mid.cutWeight 2) p8_all5_mid_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p8_all5_mid_pointLimit_eq : p8_all5_mid.pointLimit = 425538548478 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p8_all5_mid.cutWeight 2) (fun _ => p8_all5_mid.initialMass) p8_all5_mid_pointTab p8_all5_mid_pointRun]
  decide +kernel

private def p8_all5_mid_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![957002274000, 95514691864, 25520060640, 210555120],
  ![957002274000, 95514691864, 25520060640, 313270080],
  ![957002274000, 95514691864, 25520060640, 508207901],
  ![957002274000, 95514691864, 25520060640, 739315512],
  ![957002274000, 95514691864, 25520060640, 1001773511],
  ![957002274000, 144572201788, 25520060640, 1746438170],
  ![957002274000, 144572201788, 25520060640, 1746438170],
  ![975413241000, 165187773825, 29422301040, 1835491632],
  ![975413241000, 165187773825, 29422301040, 2267230336],
  ![975413241000, 165187773825, 29422301040, 2541218848],
  ![2318842773279, 354817949613, 57976977312, 3730886304],
  ![2318842773279, 354817949613, 57976977312, 3864752192],
  ![3097186391449, 415054966921, 57976977312, 3909947744],
  ![6331443031606, 558928385827, 64631281869, 3909947744],
  ![6331443031606, 558928385827, 64631281869, 4896982404],
  ![6331443031606, 687255730560, 133573825536, 6442316928],
  ![6331443031606, 709440640214, 138753262980, 6442316928],
  ![6331443031606, 709440640214, 138753262980, 6469227666],
  ![9890859542400, 1268525711760, 298347238656, 6469227666],
  ![10236589425000, 1268525711760, 305869292019, 6469227666],
  ![105335351760960, 1654274577512, 305869292019, 6469227666]
]
private def p8_all5_mid_chTab (i : ℕ) : Mass := p8_all5_mid_chTabList.getD i (fun _ => 0)
private theorem p8_all5_mid_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p8_all5_mid.chargedWeight i k = p8_all5_mid_chTab i k :=
  running_eq_table 21 p8_all5_mid.chargedWeight p8_all5_mid_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p8_all5_mid_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157006, 730560, [(157006, 95514691864), (93075, 0), (45147, 0), (35723, 0), (24450, 0), (14225, 49057509924), (14225, 0), (14225, 20615572037), (10697, 0), (10181, 0), (6294, 189630175788), (6294, 0), (5713, 60237017308), (5713, 143873418906), (5713, 0), (3868, 128327344733), (3868, 22184909654), (3868, 0), (3868, 559085071546), (3868, 0), ((30288841 / 8410 : ℚ), 385748865752)], [(730560, 25520060640), (576240, 0), (453338, 0), (284575, 0), (227040, 0), (128159, 0), (128159, 0), (123685, 3902240400), (107243, 0), (105154, 0), (63791, 28554676272), (63791, 0), (52734, 0), (52734, 6654304557), (52734, 0), (38249, 68942543667), (38249, 5179437444), (38249, 0), (37799, 159593975676), (37799, 7522053363), ((53424404 / 1521 : ℚ), 0)]⟩
private def p8_all5_mid_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p8_all5_mid_rest : List Research6970.ExactRank.Vertex := [
  ⟨154320, (1828368332176664767 / 57845495365632 : ℚ), 95514691864⟩,
  ⟨277222, 142781, (54438048617070130993 / 520222005 : ℚ)⟩,
  ⟨445985, 150712, (119561895591587411761 / 520222005 : ℚ)⟩,
  ⟨503520, 150712, (142858879622618871601 / 520222005 : ℚ)⟩,
  ⟨602401, 150712, (36579524522672455229 / 104044401 : ℚ)⟩,
  ⟨606875, (1910974836324225467 / 12653702111232 : ℚ), 354817949613⟩,
  ⟨623317, 151293, (38226327930236632637 / 104044401 : ℚ)⟩,
  ⟨625406, 151293, (191977514329914799921 / 520222005 : ℚ)⟩,
  ⟨666769, 151293, (208726156903575254833 / 520222005 : ℚ)⟩,
  ⟨677826, 151293, (213203340399379806001 / 520222005 : ℚ)⟩,
  ⟨692311, 151293, (219068584401978062641 / 520222005 : ℚ)⟩,
  ⟨692761, 151293, (219250797712379803441 / 520222005 : ℚ)⟩,
  ⟨(1057757356 / 1521 : ℚ), 151293, (954779547099011318911 / 2254295355 : ℚ)⟩,
  ⟨730560, 151293, (234556310867658471217 / 520222005 : ℚ)⟩
]
private theorem p8_all5_mid_pointwise : p8_all5_mid.Pointwise :=
  pointwise_of_checked p8_all5_mid p8_all5_mid_chTab p8_all5_mid_chRun p8_all5_mid_frame p8_all5_mid_v0 p8_all5_mid_rest 91570738895537165
    (by decide +kernel) (by decide +kernel) (by rw [p8_all5_mid_seedLimit_eq]; decide +kernel)

private theorem p8_all5_mid_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p8_all5_mid.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p8_all5_mid.movingShape j) (WideData.reserve j) true k) ≤
      p8_all5_mid.history (i.val + 1) k := by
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

private theorem p8_all5_mid_rate_spec (i : Fin 21) :
    Band.near.RateOK (p8_all5_mid.degreeRate i.val) (p8_all5_mid.heightRate i.val) ∧
    min p8_all5_mid.seedLimit (P1_7_4.dotQ (p8_all5_mid.cutWeight 0 i.val) (p8_all5_mid.history i.val)) ≤ p8_all5_mid.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p8_all5_mid.degreeRate i.val : ℚ) ∧
      min p8_all5_mid.seedLimit (P1_7_4.dotQ (p8_all5_mid.cutWeight 0 i.val) (p8_all5_mid.history i.val)) ≤ (p8_all5_mid.degreeRate i.val : ℚ) := by
    rw [p8_all5_mid_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p8_all5_mid.degreeRate 0) (p8_all5_mid.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 1) (p8_all5_mid.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 2) (p8_all5_mid.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 3) (p8_all5_mid.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 4) (p8_all5_mid.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 5) (p8_all5_mid.heightRate 5) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 6) (p8_all5_mid.heightRate 6) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 7) (p8_all5_mid.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 8) (p8_all5_mid.heightRate 8) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 9) (p8_all5_mid.heightRate 9) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 10) (p8_all5_mid.heightRate 10) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 11) (p8_all5_mid.heightRate 11) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 12) (p8_all5_mid.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 13) (p8_all5_mid.heightRate 13) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 14) (p8_all5_mid.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 15) (p8_all5_mid.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 16) (p8_all5_mid.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 17) (p8_all5_mid.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 18) (p8_all5_mid.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 19) (p8_all5_mid.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p8_all5_mid.degreeRate 20) (p8_all5_mid.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p8_all5_mid_valid : p8_all5_mid.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p8_all5_mid_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p8_all5_mid_seedLimit_eq]; decide +kernel
  rate_spec := p8_all5_mid_rate_spec
  pointwise := p8_all5_mid_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p8_all5_mid_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p8_all5_mid

section Prof_p9_all5_a3s1
def p9_all5_a3s1 : Profile where
  helperShape := ![⟨325, 453, 98, 5000⟩, ⟨384, 532, 120, 5950⟩, ⟨506, 701, 157, 7800⟩, ⟨1200, 1673, 368, 15400⟩, ⟨2387, 3322, 747, 34100⟩]
  historyTable := [
    ![13403, 160658, 749733, 4008317],
    ![8851, 106488, 576240, 2941225],
    ![4232, 51592, 518588, 2805425],
    ![3439, 40811, 325275, 1709934],
    ![2373, 27928, 227040, 1115136],
    ![1372, 16264, 142292, 746616],
    ![1372, 16264, 142292, 746616],
    ![1301, 16264, 140046, 746616],
    ![966, 11750, 107243, 629398],
    ![523, 10747, 107243, 629398],
    ![523, 7071, 71579, 313893],
    ![523, 7071, 71579, 313893],
    ![523, 6413, 58923, 259081],
    ![443, 6413, 58923, 259081],
    ![292, 6413, 58923, 259081],
    ![292, 4558, 42717, 180177],
    ![292, 4558, 42717, 180177],
    ![292, 4558, 42717, 180177],
    ![292, 4423, 40906, 180177],
    ![292, 4423, 40906, 180177],
    ![292, (42751 / 10 : ℚ), (51955476 / 1331 : ℚ), (9588975 / 62 : ℚ)]
  ]
  degreeRates := [235906906, 165685306, 142493964, 100093559, 69347512, 83778120, 83778120, 92796848, 69675574, 61544459, 87245854, 87245854, 81631415, 92946810, 70486156, 104659384, 107207298, 107207298, 151933338, 155709621, 204170295]
  heightRates := [1563610, 2305413, 2714464, 3949544, 5781974, 4756239, 4756239, 4273040, 5752253, 6539286, 4552878, 4552878, 4883673, 4265480, 5685803, 3762310, 3673887, 3673887, 2533990, 2471223, 1824465]
  retainedCredit := ![108377675991900, 1638957760080, 348945260661, 5595049920]
  lossCap := 153461491535800100
  prefixCap := 155128577769975127
  degCap := 292
  widCap := 4275

private def p9_all5_a3s1_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5950, 412, 120, 0],
  ![5950, 412, 120, 0],
  ![7800, 544, 157, 0],
  ![7800, 544, 157, 0],
  ![7800, 544, 157, 0],
  ![15600, 1088, 314, 0],
  ![15600, 1088, 314, 0],
  ![15600, 1305, 368, 0],
  ![15600, 1305, 368, 0],
  ![15600, 1305, 368, 0],
  ![30800, 2610, 736, 0],
  ![30800, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![92400, 7830, 2208, 0],
  ![102300, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p9_all5_a3s1_seedTab (i : ℕ) : Mass := p9_all5_a3s1_seedTabList.getD i (fun _ => 0)
private theorem p9_all5_a3s1_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p9_all5_a3s1.cutWeight 0) i k = p9_all5_a3s1_seedTab i k :=
  running_eq_table 21 (p9_all5_a3s1.cutWeight 0) p9_all5_a3s1_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p9_all5_a3s1_seedLimit_eq : p9_all5_a3s1.seedLimit = 606021747 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p9_all5_a3s1.cutWeight 0) p9_all5_a3s1.history p9_all5_a3s1_seedTab p9_all5_a3s1_seedRun]
  decide +kernel

private def p9_all5_a3s1_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5950, 532],
  ![0, 0, 5950, 532],
  ![0, 0, 7800, 701],
  ![0, 0, 7800, 701],
  ![0, 0, 7800, 701],
  ![0, 0, 15600, 1402],
  ![0, 0, 15600, 1402],
  ![0, 0, 15600, 1673],
  ![0, 0, 15600, 1673],
  ![0, 0, 15600, 1673],
  ![0, 0, 30800, 3346],
  ![0, 0, 30800, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 92400, 10038],
  ![0, 0, 102300, 10038],
  ![0, 0, 530820, 10038]
]
private def p9_all5_a3s1_pointTab (i : ℕ) : Mass := p9_all5_a3s1_pointTabList.getD i (fun _ => 0)
private theorem p9_all5_a3s1_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p9_all5_a3s1.cutWeight 2) i k = p9_all5_a3s1_pointTab i k :=
  running_eq_table 21 (p9_all5_a3s1.cutWeight 2) p9_all5_a3s1_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p9_all5_a3s1_pointLimit_eq : p9_all5_a3s1.pointLimit = 438208757106 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p9_all5_a3s1.cutWeight 2) (fun _ => p9_all5_a3s1.initialMass) p9_all5_a3s1_pointTab p9_all5_a3s1_pointRun]
  decide +kernel

private def p9_all5_a3s1_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1403646090700, 106497124772, 28308828720, 187633200],
  ![1403646090700, 106497124772, 28308828720, 276649560],
  ![1403646090700, 106497124772, 28308828720, 426170848],
  ![1403646090700, 106497124772, 28308828720, 620078408],
  ![1403646090700, 106497124772, 28308828720, 907769918],
  ![1403646090700, 165347922960, 28308828720, 1493459046],
  ![1403646090700, 165347922960, 28308828720, 1493459046],
  ![1429071459200, 186904702640, 34149240064, 1572478720],
  ![1429071459200, 186904702640, 34149240064, 2116829104],
  ![1429071459200, 186904702640, 34149240064, 2406457248],
  ![2687172303200, 367940321340, 64212948544, 3350918208],
  ![2687172303200, 367940321340, 64212948544, 3350918208],
  ![3359867409985, 414065090157, 64212948544, 3594383328],
  ![6801661662180, 551477331190, 69431267070, 3594383328],
  ![6801661662180, 551477331190, 69431267070, 4247294841],
  ![6801661662180, 778080280480, 154058613248, 5538120320],
  ![7311537723600, 802676678100, 160167703212, 5538120320],
  ![7311537723600, 802676678100, 160167703212, 5538120320],
  ![14038640431200, 1423778712540, 335468810304, 5595049920],
  ![15929094228300, 1455662935125, 348945260661, 5595049920],
  ![108377675991900, 1638957760080, 348945260661, 5595049920]
]
private def p9_all5_a3s1_chTab (i : ℕ) : Mass := p9_all5_a3s1_chTabList.getD i (fun _ => 0)
private theorem p9_all5_a3s1_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p9_all5_a3s1.chargedWeight i k = p9_all5_a3s1_chTab i k :=
  running_eq_table 21 p9_all5_a3s1.chargedWeight p9_all5_a3s1_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p9_all5_a3s1_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 160658, 749733, [(160658, 106497124772), (106488, 0), (51592, 0), (40811, 0), (27928, 0), (16264, 58850798188), (16264, 0), (16264, 21556779680), (11750, 0), (10747, 0), (7071, 181035618700), (7071, 0), (6413, 46124768817), (6413, 137412241033), (6413, 0), (4558, 226602949290), (4558, 24596397620), (4558, 0), (4423, 621102034440), (4423, 31884222585), ((42751 / 10 : ℚ), 183294824955)], [(749733, 28308828720), (576240, 0), (518588, 0), (325275, 0), (227040, 0), (142292, 0), (142292, 0), (140046, 5840411344), (107243, 0), (107243, 0), (71579, 30063708480), (71579, 0), (58923, 0), (58923, 5218318526), (58923, 0), (42717, 84627346178), (42717, 6109089964), (42717, 0), (40906, 175301107092), (40906, 13476450357), ((51955476 / 1331 : ℚ), 0)]⟩
private def p9_all5_a3s1_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p9_all5_a3s1_rest : List Research6970.ExactRank.Vertex := [
  ⟨173493, (14848776836575749181 / 404918467559424 : ℚ), 106497124772⟩,
  ⟨231145, (38193136328311661629 / 404918467559424 : ℚ), 106497124772⟩,
  ⟨424458, 153587, (109681075146202347313 / 520222005 : ℚ)⟩,
  ⟨522693, 153587, (149458240806902363953 / 520222005 : ℚ)⟩,
  ⟨607441, 153587, (36754854219125685821 / 104044401 : ℚ)⟩,
  ⟨609687, 153587, (184683717973766895409 / 520222005 : ℚ)⟩,
  ⟨642490, 154245, (197699822113464579889 / 520222005 : ℚ)⟩,
  ⟨678154, 154245, (42428166868100775485 / 104044401 : ℚ)⟩,
  ⟨690810, 154245, (217265482465935947569 / 520222005 : ℚ)⟩,
  ⟨707016, 154245, (223827591151203972913 / 520222005 : ℚ)⟩,
  ⟨708827, 154245, (224560898495954089777 / 520222005 : ℚ)⟩,
  ⟨(945939147 / 1331 : ℚ), 154245, (299898968898909558617027 / 692415488655 : ℚ)⟩,
  ⟨749733, 154245, (241124493329939887921 / 520222005 : ℚ)⟩
]
private theorem p9_all5_a3s1_pointwise : p9_all5_a3s1.Pointwise :=
  pointwise_of_checked p9_all5_a3s1 p9_all5_a3s1_chTab p9_all5_a3s1_chRun p9_all5_a3s1_frame p9_all5_a3s1_v0 p9_all5_a3s1_rest 98542146163976661
    (by decide +kernel) (by decide +kernel) (by rw [p9_all5_a3s1_seedLimit_eq]; decide +kernel)

private theorem p9_all5_a3s1_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p9_all5_a3s1.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p9_all5_a3s1.movingShape j) (WideData.reserve j) true k) ≤
      p9_all5_a3s1.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 5 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 0 (by decide)).trans (by decide +kernel))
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 42 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 62 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 59 (by decide)).trans (by decide +kernel))

private theorem p9_all5_a3s1_rate_spec (i : Fin 21) :
    Band.near.RateOK (p9_all5_a3s1.degreeRate i.val) (p9_all5_a3s1.heightRate i.val) ∧
    min p9_all5_a3s1.seedLimit (P1_7_4.dotQ (p9_all5_a3s1.cutWeight 0 i.val) (p9_all5_a3s1.history i.val)) ≤ p9_all5_a3s1.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p9_all5_a3s1.degreeRate i.val : ℚ) ∧
      min p9_all5_a3s1.seedLimit (P1_7_4.dotQ (p9_all5_a3s1.cutWeight 0 i.val) (p9_all5_a3s1.history i.val)) ≤ (p9_all5_a3s1.degreeRate i.val : ℚ) := by
    rw [p9_all5_a3s1_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 0) (p9_all5_a3s1.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 1) (p9_all5_a3s1.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 2) (p9_all5_a3s1.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 3) (p9_all5_a3s1.heightRate 3) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 4) (p9_all5_a3s1.heightRate 4) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 5) (p9_all5_a3s1.heightRate 5) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 6) (p9_all5_a3s1.heightRate 6) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 7) (p9_all5_a3s1.heightRate 7) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 8) (p9_all5_a3s1.heightRate 8) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 9) (p9_all5_a3s1.heightRate 9) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 10) (p9_all5_a3s1.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 11) (p9_all5_a3s1.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 12) (p9_all5_a3s1.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 13) (p9_all5_a3s1.heightRate 13) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 14) (p9_all5_a3s1.heightRate 14) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 15) (p9_all5_a3s1.heightRate 15) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 16) (p9_all5_a3s1.heightRate 16) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 17) (p9_all5_a3s1.heightRate 17) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 18) (p9_all5_a3s1.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 19) (p9_all5_a3s1.heightRate 19) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p9_all5_a3s1.degreeRate 20) (p9_all5_a3s1.heightRate 20) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p9_all5_a3s1_valid : p9_all5_a3s1.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p9_all5_a3s1_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p9_all5_a3s1_seedLimit_eq]; decide +kernel
  rate_spec := p9_all5_a3s1_rate_spec
  pointwise := p9_all5_a3s1_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p9_all5_a3s1_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p9_all5_a3s1

section Prof_p10_all5_a2s1
def p10_all5_a2s1 : Profile where
  helperShape := ![⟨325, 453, 98, 5450⟩, ⟨384, 532, 120, 6570⟩, ⟨506, 701, 157, 8585⟩, ⟨1200, 1673, 368, 16620⟩, ⟨2387, 3322, 747, 37290⟩]
  historyTable := [
    ![13403, 162458, 759183, 4130717],
    ![8851, 112223, 576240, 2941225],
    ![4232, 54347, 546488, 2941225],
    ![3439, 42969, 342545, 1882023],
    ![2373, 29404, 227040, 1133220],
    ![1372, 17129, 149860, 821757],
    ![1372, 17129, 149860, 821757],
    ![1301, 17129, 146988, 821757],
    ![966, 12151, 107243, 668143],
    ![523, 10963, 107243, 668143],
    ![523, 7367, 74548, 325715],
    ![523, 7367, 74548, 325715],
    ![523, 6680, 61159, 261533],
    ![443, 6680, 61159, 261533],
    ![292, 6680, 61159, 261533],
    ![292, 4799, 44988, 197032],
    ![292, 4799, 44988, 197032],
    ![292, 4799, 44988, 197032],
    ![292, 4609, 42536, 197032],
    ![292, 4609, 42536, 197032],
    ![292, (654127 / 145 : ℚ), (150825444 / 3721 : ℚ), (72236945 / 441 : ℚ)]
  ]
  degreeRates := [246092366, 173535746, 151695104, 106678516, 72013261, 89249632, 89249632, 98067549, 71377399, 62464399, 91479718, 91479718, 83973981, 95304627, 73775453, 110685276, 113704282, 113704282, 159126198, 163593741, 206294510]
  heightRates := [1479892, 2188988, 2537950, 3692238, 5564468, 4451863, 4451863, 4035027, 5614990, 6442310, 4339439, 4339439, 4744613, 4151603, 5424455, 3553187, 3448415, 3448415, 2414435, 2340178, 1807005]
  retainedCredit := ![109505251798200, 1636665564940, 366613573581, 5331072480]
  lossCap := 159926589367915862
  prefixCap := 161613817022914789
  degCap := 292
  widCap := 4511

private def p10_all5_a2s1_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6570, 412, 120, 0],
  ![6570, 412, 120, 0],
  ![8585, 544, 157, 0],
  ![8585, 544, 157, 0],
  ![8585, 544, 157, 0],
  ![17170, 1088, 314, 0],
  ![17170, 1088, 314, 0],
  ![17170, 1305, 368, 0],
  ![17170, 1305, 368, 0],
  ![17170, 1305, 368, 0],
  ![33240, 2610, 736, 0],
  ![33240, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![74580, 5220, 1494, 0],
  ![74580, 5220, 1494, 0],
  ![99720, 7830, 2208, 0],
  ![111870, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p10_all5_a2s1_seedTab (i : ℕ) : Mass := p10_all5_a2s1_seedTabList.getD i (fun _ => 0)
private theorem p10_all5_a2s1_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p10_all5_a2s1.cutWeight 0) i k = p10_all5_a2s1_seedTab i k :=
  running_eq_table 21 (p10_all5_a2s1.cutWeight 0) p10_all5_a2s1_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p10_all5_a2s1_seedLimit_eq : p10_all5_a2s1.seedLimit = 626310651 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p10_all5_a2s1.cutWeight 0) p10_all5_a2s1.history p10_all5_a2s1_seedTab p10_all5_a2s1_seedRun]
  decide +kernel

private def p10_all5_a2s1_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6570, 532],
  ![0, 0, 6570, 532],
  ![0, 0, 8585, 701],
  ![0, 0, 8585, 701],
  ![0, 0, 8585, 701],
  ![0, 0, 17170, 1402],
  ![0, 0, 17170, 1402],
  ![0, 0, 17170, 1673],
  ![0, 0, 17170, 1673],
  ![0, 0, 17170, 1673],
  ![0, 0, 33240, 3346],
  ![0, 0, 33240, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 74580, 6692],
  ![0, 0, 74580, 6692],
  ![0, 0, 99720, 10038],
  ![0, 0, 111870, 10038],
  ![0, 0, 530820, 10038]
]
private def p10_all5_a2s1_pointTab (i : ℕ) : Mass := p10_all5_a2s1_pointTabList.getD i (fun _ => 0)
private theorem p10_all5_a2s1_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p10_all5_a2s1.cutWeight 2) i k = p10_all5_a2s1_pointTab i k :=
  running_eq_table 21 (p10_all5_a2s1.cutWeight 2) p10_all5_a2s1_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p10_all5_a2s1_pointLimit_eq : p10_all5_a2s1.pointLimit = 444453657306 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p10_all5_a2s1.cutWeight 2) (fun _ => p10_all5_a2s1.initialMass) p10_all5_a2s1_pointTab p10_all5_a2s1_pointRun]
  decide +kernel

private def p10_all5_a2s1_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1616826844620, 111112945232, 29531083920, 177587040],
  ![1616826844620, 111112945232, 29531083920, 262678560],
  ![1616826844620, 111112945232, 29531083920, 398458150],
  ![1616826844620, 111112945232, 29531083920, 579681366],
  ![1616826844620, 111112945232, 29531083920, 873621476],
  ![1616826844620, 173542087326, 29531083920, 1397884982],
  ![1616826844620, 173542087326, 29531083920, 1397884982],
  ![1629882664380, 195040300185, 36088858032, 1484889936],
  ![1629882664380, 195040300185, 36088858032, 2066316320],
  ![1629882664380, 195040300185, 36088858032, 2370770080],
  ![3040785826320, 383005016340, 67329072448, 3193827104],
  ![3040785826320, 383005016340, 67329072448, 3193827104],
  ![3456285083979, 414455616877, 67329072448, 3492035168],
  ![6974201994606, 549215418859, 71192556369, 3492035168],
  ![6974201994606, 549215418859, 71192556369, 4052067885],
  ![7358357148480, 813993012480, 162928726272, 5230291264],
  ![8480065351560, 842759843000, 169874197308, 5230291264],
  ![8480065351560, 842759843000, 169874197308, 5230291264],
  ![15868064464560, 1486725588540, 351350645184, 5331072480],
  ![18301231805670, 1525557362085, 366613573581, 5331072480],
  ![109505251798200, 1636665564940, 366613573581, 5331072480]
]
private def p10_all5_a2s1_chTab (i : ℕ) : Mass := p10_all5_a2s1_chTabList.getD i (fun _ => 0)
private theorem p10_all5_a2s1_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p10_all5_a2s1.chargedWeight i k = p10_all5_a2s1_chTab i k :=
  running_eq_table 21 p10_all5_a2s1.chargedWeight p10_all5_a2s1_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p10_all5_a2s1_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 162458, 759183, [(162458, 111112945232), (112223, 0), (54347, 0), (42969, 0), (29404, 0), (17129, 62429142094), (17129, 0), (17129, 21498212859), (12151, 0), (10963, 0), (7367, 187964716155), (7367, 0), (6680, 31450600537), (6680, 134759801982), (6680, 0), (4799, 264777593621), (4799, 28766830520), (4799, 0), (4609, 643965745540), (4609, 38831773545), ((654127 / 145 : ℚ), 111108202855)], [(759183, 29531083920), (576240, 0), (546488, 0), (342545, 0), (227040, 0), (149860, 0), (149860, 0), (146988, 6557774112), (107243, 0), (107243, 0), (74548, 31240214416), (74548, 0), (61159, 0), (61159, 3863483921), (61159, 0), (44988, 91736169903), (44988, 6945471036), (44988, 0), (42536, 181476447876), (42536, 15262928397), ((150825444 / 3721 : ℚ), 0)]⟩
private def p10_all5_a2s1_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p10_all5_a2s1_rest : List Research6970.ExactRank.Vertex := [
  ⟨182943, (16274004980591083681 / 404918467559424 : ℚ), 111112945232⟩,
  ⟨212695, (28321139227419066529 / 404918467559424 : ℚ), 111112945232⟩,
  ⟨416638, 155091, (105905615354678277937 / 520222005 : ℚ)⟩,
  ⟨532143, 155091, (152675722950129547057 / 520222005 : ℚ)⟩,
  ⟨609323, 155091, (183927330276365891377 / 520222005 : ℚ)⟩,
  ⟨612195, 155091, (37018051223039311421 / 104044401 : ℚ)⟩,
  ⟨651940, 155778, (200905561621132539697 / 520222005 : ℚ)⟩,
  ⟨684635, 155778, (214144370917987907377 / 520222005 : ℚ)⟩,
  ⟨698024, 155778, (219565824280141035313 / 520222005 : ℚ)⟩,
  ⟨714195, 155778, (226113760819044480817 / 520222005 : ℚ)⟩,
  ⟨716647, 155778, (45421324180300037693 / 104044401 : ℚ)⟩,
  ⟨(2674094499 / 3721 : ℚ), 155778, (848080788735289080215353 / 1935746080605 : ℚ)⟩,
  ⟨759183, 155778, (244330232837607847729 / 520222005 : ℚ)⟩
]
private theorem p10_all5_a2s1_pointwise : p10_all5_a2s1.Pointwise :=
  pointwise_of_checked p10_all5_a2s1 p10_all5_a2s1_chTab p10_all5_a2s1_chRun p10_all5_a2s1_frame p10_all5_a2s1_v0 p10_all5_a2s1_rest 101890448323382222
    (by decide +kernel) (by decide +kernel) (by rw [p10_all5_a2s1_seedLimit_eq]; decide +kernel)

private theorem p10_all5_a2s1_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p10_all5_a2s1.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p10_all5_a2s1.movingShape j) (WideData.reserve j) true k) ≤
      p10_all5_a2s1.history (i.val + 1) k := by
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
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 6 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 41 (by decide)).trans (by decide +kernel))
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_left _ _).trans (by decide +kernel)
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 9 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 61 (by decide)).trans (by decide +kernel))
  · exact (min_le_right _ _).trans ((pairedCap_le_witness _ _ _ _ _ 57 (by decide)).trans (by decide +kernel))

private theorem p10_all5_a2s1_rate_spec (i : Fin 21) :
    Band.near.RateOK (p10_all5_a2s1.degreeRate i.val) (p10_all5_a2s1.heightRate i.val) ∧
    min p10_all5_a2s1.seedLimit (P1_7_4.dotQ (p10_all5_a2s1.cutWeight 0 i.val) (p10_all5_a2s1.history i.val)) ≤ p10_all5_a2s1.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p10_all5_a2s1.degreeRate i.val : ℚ) ∧
      min p10_all5_a2s1.seedLimit (P1_7_4.dotQ (p10_all5_a2s1.cutWeight 0 i.val) (p10_all5_a2s1.history i.val)) ≤ (p10_all5_a2s1.degreeRate i.val : ℚ) := by
    rw [p10_all5_a2s1_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 0) (p10_all5_a2s1.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 1) (p10_all5_a2s1.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 2) (p10_all5_a2s1.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 3) (p10_all5_a2s1.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 4) (p10_all5_a2s1.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 5) (p10_all5_a2s1.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 6) (p10_all5_a2s1.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 7) (p10_all5_a2s1.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 8) (p10_all5_a2s1.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 9) (p10_all5_a2s1.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 10) (p10_all5_a2s1.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 11) (p10_all5_a2s1.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 12) (p10_all5_a2s1.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 13) (p10_all5_a2s1.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 14) (p10_all5_a2s1.heightRate 14) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 15) (p10_all5_a2s1.heightRate 15) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 16) (p10_all5_a2s1.heightRate 16) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 17) (p10_all5_a2s1.heightRate 17) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 18) (p10_all5_a2s1.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 19) (p10_all5_a2s1.heightRate 19) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10_all5_a2s1.degreeRate 20) (p10_all5_a2s1.heightRate 20) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p10_all5_a2s1_valid : p10_all5_a2s1.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p10_all5_a2s1_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p10_all5_a2s1_seedLimit_eq]; decide +kernel
  rate_spec := p10_all5_a2s1_rate_spec
  pointwise := p10_all5_a2s1_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p10_all5_a2s1_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p10_all5_a2s1

section Prof_p10b_all5_a2s25
def p10b_all5_a2s25 : Profile where
  helperShape := ![⟨325, 453, 98, 3950⟩, ⟨384, 532, 120, 4620⟩, ⟨506, 701, 157, 6080⟩, ⟨1200, 1673, 368, 12050⟩, ⟨2387, 3322, 747, 26500⟩]
  historyTable := [
    ![13403, 157006, 730560, 3759981],
    ![8851, 94185, 576240, 2941225],
    ![4232, 45680, 458738, 2178330],
    ![3439, 36081, 287435, 1332872],
    ![2373, 24694, 227040, 1115136],
    ![1372, 14368, 128159, 636273],
    ![1372, 14368, 128159, 636273],
    ![1301, 14368, 124834, 636273],
    ![966, 10648, 107243, 492484],
    ![523, 10154, 105154, 492484],
    ![523, 6258, 63426, 249376],
    ![523, 6258, 63426, 249376],
    ![523, 5680, 52734, 218752],
    ![443, 5680, 52734, 218752],
    ![292, 5680, 52734, 218752],
    ![292, 3982, 39244, 154749],
    ![292, 3982, 39244, 154749],
    ![292, 3982, 39244, 154749],
    ![292, 3982, 38661, 154749],
    ![292, 3982, 38661, 154749],
    ![292, (31222591 / 8410 : ℚ), (123942159 / 3481 : ℚ), (1848057000 / 14161 : ℚ)]
  ]
  degreeRates := [214275532, 148844640, 122602346, 85664479, 63506656, 72557830, 72557830, 80366202, 65001364, 58249792, 78410467, 75619216, 75163181, 86436152, 61756298, 92627608, 94947300, 94613836, 137654148, 140614251, 199236271]
  heightRates := [1741406, 2585329, 3189823, 4644261, 6335512, 5521200, 5521200, 4959144, 6182352, 6920084, 5094174, 5286889, 5318375, 4598453, 6514909, 4281572, 4166680, 4181441, 2820545, 2755664, 1879166]
  retainedCredit := ![105758597372220, 1651790810084, 315116536491, 6302473984]
  lossCap := 140803502603702281
  prefixCap := 142429724132961262
  degCap := 292
  widCap := 3712

private def p10b_all5_a2s25_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![4620, 412, 120, 0],
  ![4620, 412, 120, 0],
  ![6080, 544, 157, 0],
  ![6080, 544, 157, 0],
  ![6080, 544, 157, 0],
  ![12160, 1088, 314, 0],
  ![12160, 1088, 314, 0],
  ![12160, 1305, 368, 0],
  ![12160, 1305, 368, 0],
  ![12160, 1305, 368, 0],
  ![29437, 2610, 736, 0],
  ![29437, 2610, 736, 0],
  ![41159, 2610, 736, 0],
  ![73178, 2610, 747, 0],
  ![73178, 2610, 747, 0],
  ![73178, 5220, 1472, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![73178, 7830, 2208, 0],
  ![79500, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p10b_all5_a2s25_seedTab (i : ℕ) : Mass := p10b_all5_a2s25_seedTabList.getD i (fun _ => 0)
private theorem p10b_all5_a2s25_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p10b_all5_a2s25.cutWeight 0) i k = p10b_all5_a2s25_seedTab i k :=
  running_eq_table 21 (p10b_all5_a2s25.cutWeight 0) p10b_all5_a2s25_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p10b_all5_a2s25_seedLimit_eq : p10b_all5_a2s25.seedLimit = 563646090 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p10b_all5_a2s25.cutWeight 0) p10b_all5_a2s25.history p10b_all5_a2s25_seedTab p10b_all5_a2s25_seedRun]
  decide +kernel

private def p10b_all5_a2s25_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 4620, 532],
  ![0, 0, 4620, 532],
  ![0, 0, 6080, 701],
  ![0, 0, 6080, 701],
  ![0, 0, 6080, 701],
  ![0, 0, 12160, 1402],
  ![0, 0, 12160, 1402],
  ![0, 0, 12160, 1673],
  ![0, 0, 12160, 1673],
  ![0, 0, 12160, 1673],
  ![0, 0, 29437, 3346],
  ![0, 0, 29437, 3346],
  ![0, 0, 41159, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 3346],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 10038],
  ![0, 0, 79500, 10038],
  ![0, 0, 530820, 10038]
]
private def p10b_all5_a2s25_pointTab (i : ℕ) : Mass := p10b_all5_a2s25_pointTabList.getD i (fun _ => 0)
private theorem p10b_all5_a2s25_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p10b_all5_a2s25.cutWeight 2) i k = p10b_all5_a2s25_pointTab i k :=
  running_eq_table 21 (p10b_all5_a2s25.cutWeight 2) p10b_all5_a2s25_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p10b_all5_a2s25_pointLimit_eq : p10b_all5_a2s25.pointLimit = 425538548478 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p10b_all5_a2s25.cutWeight 2) (fun _ => p10b_all5_a2s25.initialMass) p10b_all5_a2s25_pointTab p10b_all5_a2s25_pointRun]
  decide +kernel

private def p10b_all5_a2s25_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![989952957840, 96326814904, 25713063840, 208968720],
  ![989952957840, 96326814904, 25713063840, 310239480],
  ![989952957840, 96326814904, 25713063840, 500802211],
  ![989952957840, 96326814904, 25713063840, 729148977],
  ![989952957840, 96326814904, 25713063840, 994675384],
  ![989952957840, 146080711040, 25713063840, 1733656800],
  ![989952957840, 146080711040, 25713063840, 1733656800],
  ![989952957840, 164635578810, 29574762336, 1824964992],
  ![989952957840, 164635578810, 29574762336, 2275105536],
  ![989952957840, 164635578810, 29574762336, 2546590912],
  ![2308168917079, 354608518908, 57710103712, 3749312064],
  ![2308168917079, 354608518908, 57710103712, 3891150304],
  ![3093641366779, 415074899035, 57710103712, 3914324000],
  ![6325224731056, 559078685034, 64567805544, 3914324000],
  ![6325224731056, 559078685034, 64567805544, 4866637023],
  ![6325224731056, 689887884160, 136347838976, 6302473984],
  ![6325224731056, 714570983560, 141851266200, 6302473984],
  ![6325224731056, 714570983560, 141851266200, 6302473984],
  ![9952394900400, 1281757382340, 303940358784, 6302473984],
  ![11178832954500, 1305320376975, 315116536491, 6302473984],
  ![105758597372220, 1651790810084, 315116536491, 6302473984]
]
private def p10b_all5_a2s25_chTab (i : ℕ) : Mass := p10b_all5_a2s25_chTabList.getD i (fun _ => 0)
private theorem p10b_all5_a2s25_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p10b_all5_a2s25.chargedWeight i k = p10b_all5_a2s25_chTab i k :=
  running_eq_table 21 p10b_all5_a2s25.chargedWeight p10b_all5_a2s25_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p10b_all5_a2s25_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157006, 730560, [(157006, 96326814904), (94185, 0), (45680, 0), (36081, 0), (24694, 0), (14368, 49753896136), (14368, 0), (14368, 18554867770), (10648, 0), (10154, 0), (6258, 189972940098), (6258, 0), (5680, 60466380127), (5680, 144003785999), (5680, 0), (3982, 130809199126), (3982, 24683099400), (3982, 0), (3982, 567186398780), (3982, 23562994635), ((31222591 / 8410 : ℚ), 346470433109)], [(730560, 25713063840), (576240, 0), (458738, 0), (287435, 0), (227040, 0), (128159, 0), (128159, 0), (124834, 3861698496), (107243, 0), (105154, 0), (63426, 28135341376), (63426, 0), (52734, 0), (52734, 6857701832), (52734, 0), (39244, 71780033432), (39244, 5503427224), (39244, 0), (38661, 162089092584), (38661, 11176177707), ((123942159 / 3481 : ℚ), 0)]⟩
private def p10b_all5_a2s25_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p10b_all5_a2s25_rest : List Research6970.ExactRank.Vertex := [
  ⟨154320, (952007234543166013 / 31147574427648 : ℚ), 96326814904⟩,
  ⟨271822, 142638, (10461878446622047805 / 104044401 : ℚ)⟩,
  ⟨443125, 150748, (118389251709535319857 / 520222005 : ℚ)⟩,
  ⟨503520, 150748, (142844302557786732337 / 520222005 : ℚ)⟩,
  ⟨602401, 150748, (182883045548530136881 / 520222005 : ℚ)⟩,
  ⟨605726, 150748, (184229399453165221681 / 520222005 : ℚ)⟩,
  ⟨623317, 151326, (191118277341753702193 / 520222005 : ℚ)⟩,
  ⟨625406, 151326, (191964152020485338929 / 520222005 : ℚ)⟩,
  ⟨667134, 151326, (208860589834804983601 / 520222005 : ℚ)⟩,
  ⟨677826, 151326, (213189978089950345009 / 520222005 : ℚ)⟩,
  ⟨691316, 151326, (218652328217326974769 / 520222005 : ℚ)⟩,
  ⟨691899, 151326, (218888395683914118961 / 520222005 : ℚ)⟩,
  ⟨(2419137201 / 3481 : ℚ), 151326, (766257534842908713236809 / 1810892799405 : ℚ)⟩,
  ⟨730560, 151326, (46908589711645802045 / 104044401 : ℚ)⟩
]
private theorem p10b_all5_a2s25_pointwise : p10b_all5_a2s25.Pointwise :=
  pointwise_of_checked p10b_all5_a2s25 p10b_all5_a2s25_chTab p10b_all5_a2s25_chRun p10b_all5_a2s25_frame p10b_all5_a2s25_v0 p10b_all5_a2s25_rest 92215090251965988
    (by decide +kernel) (by decide +kernel) (by rw [p10b_all5_a2s25_seedLimit_eq]; decide +kernel)

private theorem p10b_all5_a2s25_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p10b_all5_a2s25.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p10b_all5_a2s25.movingShape j) (WideData.reserve j) true k) ≤
      p10b_all5_a2s25.history (i.val + 1) k := by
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

private theorem p10b_all5_a2s25_rate_spec (i : Fin 21) :
    Band.near.RateOK (p10b_all5_a2s25.degreeRate i.val) (p10b_all5_a2s25.heightRate i.val) ∧
    min p10b_all5_a2s25.seedLimit (P1_7_4.dotQ (p10b_all5_a2s25.cutWeight 0 i.val) (p10b_all5_a2s25.history i.val)) ≤ p10b_all5_a2s25.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p10b_all5_a2s25.degreeRate i.val : ℚ) ∧
      min p10b_all5_a2s25.seedLimit (P1_7_4.dotQ (p10b_all5_a2s25.cutWeight 0 i.val) (p10b_all5_a2s25.history i.val)) ≤ (p10b_all5_a2s25.degreeRate i.val : ℚ) := by
    rw [p10b_all5_a2s25_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 0) (p10b_all5_a2s25.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 1) (p10b_all5_a2s25.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 2) (p10b_all5_a2s25.heightRate 2) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 3) (p10b_all5_a2s25.heightRate 3) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 4) (p10b_all5_a2s25.heightRate 4) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 5) (p10b_all5_a2s25.heightRate 5) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 6) (p10b_all5_a2s25.heightRate 6) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 7) (p10b_all5_a2s25.heightRate 7) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 8) (p10b_all5_a2s25.heightRate 8) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 9) (p10b_all5_a2s25.heightRate 9) 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 10) (p10b_all5_a2s25.heightRate 10) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 11) (p10b_all5_a2s25.heightRate 11) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 12) (p10b_all5_a2s25.heightRate 12) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 13) (p10b_all5_a2s25.heightRate 13) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 14) (p10b_all5_a2s25.heightRate 14) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 15) (p10b_all5_a2s25.heightRate 15) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 16) (p10b_all5_a2s25.heightRate 16) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 17) (p10b_all5_a2s25.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 18) (p10b_all5_a2s25.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 19) (p10b_all5_a2s25.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p10b_all5_a2s25.degreeRate 20) (p10b_all5_a2s25.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p10b_all5_a2s25_valid : p10b_all5_a2s25.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p10b_all5_a2s25_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p10b_all5_a2s25_seedLimit_eq]; decide +kernel
  rate_spec := p10b_all5_a2s25_rate_spec
  pointwise := p10b_all5_a2s25_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p10b_all5_a2s25_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p10b_all5_a2s25

section Prof_p11_H0H1shr
def p11_H0H1shr : Profile where
  helperShape := ![⟨325, 453, 98, 4250⟩, ⟨384, 532, 120, 5000⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 39591⟩]
  historyTable := [
    ![13403, 157658, 733983, 3804317],
    ![8851, 97700, 576240, 2941225],
    ![4232, 47369, 475838, 2357500],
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
  degreeRates := [220048056, 153656200, 139490110, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 74939170, 113931768, 117283458, 117283458, 162344484, 167295696, 207729641]
  heightRates := [1693960, 2505354, 2780303, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5333842, 3440521, 3338464, 3338464, 2360942, 2278646, 1795210]
  retainedCredit := ![110267048035620, 1635117513244, 374909654736, 5212959936]
  lossCap := 150141385686447632
  prefixCap := 151774902885916159
  degCap := 292
  widCap := 4681

private def p11_H0H1shr_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5000, 412, 120, 0],
  ![5000, 412, 120, 0],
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
private def p11_H0H1shr_seedTab (i : ℕ) : Mass := p11_H0H1shr_seedTabList.getD i (fun _ => 0)
private theorem p11_H0H1shr_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p11_H0H1shr.cutWeight 0) i k = p11_H0H1shr_seedTab i k :=
  running_eq_table 21 (p11_H0H1shr.cutWeight 0) p11_H0H1shr_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p11_H0H1shr_seedLimit_eq : p11_H0H1shr.seedLimit = 610806171 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p11_H0H1shr.cutWeight 0) p11_H0H1shr.history p11_H0H1shr_seedTab p11_H0H1shr_seedRun]
  decide +kernel

private def p11_H0H1shr_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5000, 532],
  ![0, 0, 5000, 532],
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
private def p11_H0H1shr_pointTab (i : ℕ) : Mass := p11_H0H1shr_pointTabList.getD i (fun _ => 0)
private theorem p11_H0H1shr_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p11_H0H1shr.cutWeight 2) i k = p11_H0H1shr_pointTab i k :=
  running_eq_table 21 (p11_H0H1shr.cutWeight 2) p11_H0H1shr_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p11_H0H1shr_pointLimit_eq : p11_H0H1shr.pointLimit = 427800590106 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p11_H0H1shr.cutWeight 2) (fun _ => p11_H0H1shr.initialMass) p11_H0H1shr_pointTab p11_H0H1shr_pointRun]
  decide +kernel

private def p11_H0H1shr_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1100240280000, 99129599072, 26405766720, 203275200],
  ![1100240280000, 99129599072, 26405766720, 300642480],
  ![1285959324090, 101514233197, 26405766720, 436507571],
  ![1285959324090, 101514233197, 26405766720, 550701207],
  ![1285959324090, 101514233197, 26405766720, 846765213],
  ![1727063379972, 179887463616, 29411969916, 1327933632],
  ![1727063379972, 179887463616, 29411969916, 1327933632],
  ![1787290439264, 200889092156, 37601353856, 1421073584],
  ![1787290439264, 200889092156, 37601353856, 2030735872],
  ![1787290439264, 200889092156, 37601353856, 2345994848],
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
private def p11_H0H1shr_chTab (i : ℕ) : Mass := p11_H0H1shr_chTabList.getD i (fun _ => 0)
private theorem p11_H0H1shr_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p11_H0H1shr.chargedWeight i k = p11_H0H1shr_chTab i k :=
  running_eq_table 21 p11_H0H1shr.chargedWeight p11_H0H1shr_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p11_H0H1shr_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 157658, 733983, [(157658, 99129599072), (97700, 0), (47369, 2384634125), (44713, 0), (30596, 0), (17828, 78373230419), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (4974, 286486923910), (4974, 32905862860), (4974, 0), (4742, 650586829356), (4742, 44057978454), ((78743477 / 16820 : ℚ), 72116640286)], [(733983, 26405766720), (576240, 0), (475838, 0), (356493, 0), (227040, 0), (155971, 3006203196), (155971, 0), (152595, 8189383940), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (45881, 96147612852), (45881, 7513923756), (45881, 0), (42830, 183235134420), (42830, 16453034064), ((154446424 / 3721 : ℚ), 0)]⟩
private def p11_H0H1shr_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p11_H0H1shr_rest : List Research6970.ExactRank.Vertex := [
  ⟨157743, (12304059964057849681 / 404918467559424 : ℚ), 99129599072⟩,
  ⟨258145, (1616192024945631797 / 12653702111232 : ℚ), 101514233197⟩,
  ⟨377490, 139830, (96233327920086316849 / 520222005 : ℚ)⟩,
  ⟨506943, 150080, (144500824008572335921 / 520222005 : ℚ)⟩,
  ⟨578012, 150080, (173277974579553040177 / 520222005 : ℚ)⟩,
  ⟨581388, 150080, (174644979326033655601 / 520222005 : ℚ)⟩,
  ⟨626740, 150080, (193008841666788652849 / 520222005 : ℚ)⟩,
  ⟨657313, 150787, (205102136618918410033 / 520222005 : ℚ)⟩,
  ⟨672824, 150787, (211382826969232635697 / 520222005 : ℚ)⟩,
  ⟨688102, 150787, (217569171316605515569 / 520222005 : ℚ)⟩,
  ⟨691153, 150787, (218804577561129318193 / 520222005 : ℚ)⟩,
  ⟨(2576704319 / 3721 : ℚ), 150787, (816165654068735602128697 / 1935746080605 : ℚ)⟩,
  ⟨733983, 150787, (236147235526699448113 / 520222005 : ℚ)⟩
]
private theorem p11_H0H1shr_pointwise : p11_H0H1shr.Pointwise :=
  pointwise_of_checked p11_H0H1shr p11_H0H1shr_chTab p11_H0H1shr_chRun p11_H0H1shr_frame p11_H0H1shr_v0 p11_H0H1shr_rest 97496589140954844
    (by decide +kernel) (by decide +kernel) (by rw [p11_H0H1shr_seedLimit_eq]; decide +kernel)

private theorem p11_H0H1shr_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p11_H0H1shr.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p11_H0H1shr.movingShape j) (WideData.reserve j) true k) ≤
      p11_H0H1shr.history (i.val + 1) k := by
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

private theorem p11_H0H1shr_rate_spec (i : Fin 21) :
    Band.near.RateOK (p11_H0H1shr.degreeRate i.val) (p11_H0H1shr.heightRate i.val) ∧
    min p11_H0H1shr.seedLimit (P1_7_4.dotQ (p11_H0H1shr.cutWeight 0 i.val) (p11_H0H1shr.history i.val)) ≤ p11_H0H1shr.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p11_H0H1shr.degreeRate i.val : ℚ) ∧
      min p11_H0H1shr.seedLimit (P1_7_4.dotQ (p11_H0H1shr.cutWeight 0 i.val) (p11_H0H1shr.history i.val)) ≤ (p11_H0H1shr.degreeRate i.val : ℚ) := by
    rw [p11_H0H1shr_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 0) (p11_H0H1shr.heightRate 0) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 1) (p11_H0H1shr.heightRate 1) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 2) (p11_H0H1shr.heightRate 2) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 3) (p11_H0H1shr.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 4) (p11_H0H1shr.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 5) (p11_H0H1shr.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 6) (p11_H0H1shr.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 7) (p11_H0H1shr.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 8) (p11_H0H1shr.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 9) (p11_H0H1shr.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 10) (p11_H0H1shr.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 11) (p11_H0H1shr.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 12) (p11_H0H1shr.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 13) (p11_H0H1shr.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 14) (p11_H0H1shr.heightRate 14) 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 15) (p11_H0H1shr.heightRate 15) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 16) (p11_H0H1shr.heightRate 16) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 17) (p11_H0H1shr.heightRate 17) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 18) (p11_H0H1shr.heightRate 18) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 19) (p11_H0H1shr.heightRate 19) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p11_H0H1shr.degreeRate 20) (p11_H0H1shr.heightRate 20) 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p11_H0H1shr_valid : p11_H0H1shr.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p11_H0H1shr_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p11_H0H1shr_seedLimit_eq]; decide +kernel
  rate_spec := p11_H0H1shr_rate_spec
  pointwise := p11_H0H1shr_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p11_H0H1shr_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p11_H0H1shr

section Prof_p12_killH2_H4shr25k
def p12_killH2_H4shr25k : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨680, 945, 211, 22000⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 25000⟩]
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
    ![292, 3868, 38249, 149131],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 37799, 149131],
    ![292, 3868, 37799, 149131],
    ![292, (30288841 / 8410 : ℚ), (53424404 / 1521 : ℚ), (7387500 / 59 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 254988532, 254988532, 200587199, 253674054, 253674054, 159734295, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 70678598, 96924144, 92873670, 91664206, 144392616, 136487859, 198438928]
  heightRates := [1421676, 2109004, 1420176, 1420176, 1862881, 1426899, 1426899, 2404327, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5670513, 4083271, 4269167, 4330139, 2672849, 2846108, 1888778]
  retainedCredit := ![105335351760960, 1654274577512, 318818896128, 6469227666]
  lossCap := 182666463380148762
  prefixCap := 184371334020033778
  degCap := 292
  widCap := 3601

private def p12_killH2_H4shr25k_seedTabList : List Mass := [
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
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![104952, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p12_killH2_H4shr25k_seedTab (i : ℕ) : Mass := p12_killH2_H4shr25k_seedTabList.getD i (fun _ => 0)
private theorem p12_killH2_H4shr25k_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p12_killH2_H4shr25k.cutWeight 0) i k = p12_killH2_H4shr25k_seedTab i k :=
  running_eq_table 21 (p12_killH2_H4shr25k.cutWeight 0) p12_killH2_H4shr25k_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p12_killH2_H4shr25k_seedLimit_eq : p12_killH2_H4shr25k.seedLimit = 771697628 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p12_killH2_H4shr25k.cutWeight 0) p12_killH2_H4shr25k.history p12_killH2_H4shr25k_seedTab p12_killH2_H4shr25k_seedRun]
  decide +kernel

private def p12_killH2_H4shr25k_pointTabList : List Mass := [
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
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 104952, 10038],
  ![0, 0, 530820, 10038]
]
private def p12_killH2_H4shr25k_pointTab (i : ℕ) : Mass := p12_killH2_H4shr25k_pointTabList.getD i (fun _ => 0)
private theorem p12_killH2_H4shr25k_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p12_killH2_H4shr25k.cutWeight 2) i k = p12_killH2_H4shr25k_pointTab i k :=
  running_eq_table 21 (p12_killH2_H4shr25k.cutWeight 2) p12_killH2_H4shr25k_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p12_killH2_H4shr25k_pointLimit_eq : p12_killH2_H4shr25k.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p12_killH2_H4shr25k.cutWeight 2) (fun _ => p12_killH2_H4shr25k.initialMass) p12_killH2_H4shr25k_pointTab p12_killH2_H4shr25k_pointRun]
  decide +kernel

private def p12_killH2_H4shr25k_chTabList : List Mass := [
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
  ![11161658376000, 548963278378, 107050450788, 4235873211],
  ![11161658376000, 791642337008, 142672339968, 6010574912],
  ![11161658376000, 791642337008, 142672339968, 6378135498],
  ![11161658376000, 791642337008, 142672339968, 6469227666],
  ![15154293834432, 1411115031528, 318818896128, 6469227666],
  ![15154293834432, 1411115031528, 318818896128, 6469227666],
  ![105335351760960, 1654274577512, 318818896128, 6469227666]
]
private def p12_killH2_H4shr25k_chTab (i : ℕ) : Mass := p12_killH2_H4shr25k_chTabList.getD i (fun _ => 0)
private theorem p12_killH2_H4shr25k_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p12_killH2_H4shr25k.chargedWeight i k = p12_killH2_H4shr25k_chTab i k :=
  running_eq_table 21 p12_killH2_H4shr25k.chargedWeight p12_killH2_H4shr25k_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p12_killH2_H4shr25k_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 103385658424), (56676, 0), (56676, 0), (34550, 216771612784), (34550, 0), (34223, 0), (12438, 0), (11117, 0), (7578, 0), (7578, 0), (6871, 0), (6871, 113786211106), (6871, 0), (3868, 242679058630), (3868, 0), (3868, 0), (3868, 619472694520), (3868, 0), ((30288841 / 8410 : ℚ), 243159545984)], [(767142, 30563425200), (576240, 0), (570068, 23239155052), (570068, 0), (420365, 0), (288357, 53247870536), (288357, 0), (229422, 0), (107243, 0), (107243, 0), (76670, 0), (76670, 0), (61159, 0), (61159, 0), (61159, 0), (38249, 35621889180), (38249, 0), (38249, 0), (37799, 176146556160), (37799, 0), ((53424404 / 1521 : ℚ), 0)]⟩
private def p12_killH2_H4shr25k_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p12_killH2_H4shr25k_rest : List Research6970.ExactRank.Vertex := [
  ⟨190902, (17464321290837581137 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨197074, (19963478072614346065 / 404918467559424 : ℚ), 115019796064⟩,
  ⟨346777, 107298, (19393974922515381821 / 104044401 : ℚ)⟩,
  ⟨478785, 129424, (141463125664941537073 / 520222005 : ℚ)⟩,
  ⟨537720, 129424, (165326995550556190513 / 520222005 : ℚ)⟩,
  ⟨659899, 129424, (214799528998499055409 / 520222005 : ℚ)⟩,
  ⟨690472, (53196582586344496777 / 404918467559424 : ℚ), 435177067272⟩,
  ⟨705983, (59477272936658722441 / 404918467559424 : ℚ), 435177067272⟩,
  ⟨728893, 157103, (231528735485716657969 / 520222005 : ℚ)⟩,
  ⟨729343, 157103, (231710948796118398769 / 520222005 : ℚ)⟩,
  ⟨(1113398578 / 1521 : ℚ), 157103, (1008773535128545231999 / 2254295355 : ℚ)⟩,
  ⟨767142, 157103, (49403292390279413309 / 104044401 : ℚ)⟩
]
private theorem p12_killH2_H4shr25k_pointwise : p12_killH2_H4shr25k.Pointwise :=
  pointwise_of_checked p12_killH2_H4shr25k p12_killH2_H4shr25k_chTab p12_killH2_H4shr25k_chRun p12_killH2_H4shr25k_frame p12_killH2_H4shr25k_v0 p12_killH2_H4shr25k_rest 100630826569845695
    (by decide +kernel) (by decide +kernel) (by rw [p12_killH2_H4shr25k_seedLimit_eq]; decide +kernel)

private theorem p12_killH2_H4shr25k_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p12_killH2_H4shr25k.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p12_killH2_H4shr25k.movingShape j) (WideData.reserve j) true k) ≤
      p12_killH2_H4shr25k.history (i.val + 1) k := by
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

private theorem p12_killH2_H4shr25k_rate_spec (i : Fin 21) :
    Band.near.RateOK (p12_killH2_H4shr25k.degreeRate i.val) (p12_killH2_H4shr25k.heightRate i.val) ∧
    min p12_killH2_H4shr25k.seedLimit (P1_7_4.dotQ (p12_killH2_H4shr25k.cutWeight 0 i.val) (p12_killH2_H4shr25k.history i.val)) ≤ p12_killH2_H4shr25k.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p12_killH2_H4shr25k.degreeRate i.val : ℚ) ∧
      min p12_killH2_H4shr25k.seedLimit (P1_7_4.dotQ (p12_killH2_H4shr25k.cutWeight 0 i.val) (p12_killH2_H4shr25k.history i.val)) ≤ (p12_killH2_H4shr25k.degreeRate i.val : ℚ) := by
    rw [p12_killH2_H4shr25k_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 0) (p12_killH2_H4shr25k.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 1) (p12_killH2_H4shr25k.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 2) (p12_killH2_H4shr25k.heightRate 2) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 3) (p12_killH2_H4shr25k.heightRate 3) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 4) (p12_killH2_H4shr25k.heightRate 4) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 5) (p12_killH2_H4shr25k.heightRate 5) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 6) (p12_killH2_H4shr25k.heightRate 6) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 7) (p12_killH2_H4shr25k.heightRate 7) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 8) (p12_killH2_H4shr25k.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 9) (p12_killH2_H4shr25k.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 10) (p12_killH2_H4shr25k.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 11) (p12_killH2_H4shr25k.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 12) (p12_killH2_H4shr25k.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 13) (p12_killH2_H4shr25k.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 14) (p12_killH2_H4shr25k.heightRate 14) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 15) (p12_killH2_H4shr25k.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 16) (p12_killH2_H4shr25k.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 17) (p12_killH2_H4shr25k.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 18) (p12_killH2_H4shr25k.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 19) (p12_killH2_H4shr25k.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p12_killH2_H4shr25k.degreeRate 20) (p12_killH2_H4shr25k.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p12_killH2_H4shr25k_valid : p12_killH2_H4shr25k.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p12_killH2_H4shr25k_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p12_killH2_H4shr25k_seedLimit_eq]; decide +kernel
  rate_spec := p12_killH2_H4shr25k_rate_spec
  pointwise := p12_killH2_H4shr25k_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p12_killH2_H4shr25k_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p12_killH2_H4shr25k

section Prof_p13_killH3_H4shr25k
def p13_killH3_H4shr25k : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1400, 1946, 434, 30000⟩, ⟨2387, 3322, 747, 25000⟩]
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
    ![292, 3868, 38249, 149131],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 37799, 149131],
    ![292, 3868, 37799, 149131],
    ![292, (30288841 / 8410 : ℚ), (53424404 / 1521 : ℚ), (7387500 / 59 : ℚ)]
  ]
  degreeRates := [254695210, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 132212166, 124560514, 100296078, 155818868, 155818868, 137454648, 124319633, 93713429, 124833928, 92873670, 91664206, 186079092, 136487859, 198438928]
  heightRates := [1421676, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 2939824, 3135101, 3941000, 2469407, 2469407, 2824917, 3141832, 4226833, 3127460, 4269167, 4330139, 2037777, 2846108, 1888778]
  retainedCredit := ![105335351760960, 2054909382624, 484549955568, 6469227666]
  lossCap := 171765102591436331
  prefixCap := 173479856463905668
  degCap := 292
  widCap := 3601

private def p13_killH3_H4shr25k_seedTabList : List Mass := [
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
private def p13_killH3_H4shr25k_seedTab (i : ℕ) : Mass := p13_killH3_H4shr25k_seedTabList.getD i (fun _ => 0)
private theorem p13_killH3_H4shr25k_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p13_killH3_H4shr25k.cutWeight 0) i k = p13_killH3_H4shr25k_seedTab i k :=
  running_eq_table 21 (p13_killH3_H4shr25k.cutWeight 0) p13_killH3_H4shr25k_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p13_killH3_H4shr25k_seedLimit_eq : p13_killH3_H4shr25k.seedLimit = 687779369 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p13_killH3_H4shr25k.cutWeight 0) p13_killH3_H4shr25k.history p13_killH3_H4shr25k_seedTab p13_killH3_H4shr25k_seedRun]
  decide +kernel

private def p13_killH3_H4shr25k_pointTabList : List Mass := [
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
private def p13_killH3_H4shr25k_pointTab (i : ℕ) : Mass := p13_killH3_H4shr25k_pointTabList.getD i (fun _ => 0)
private theorem p13_killH3_H4shr25k_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p13_killH3_H4shr25k.cutWeight 2) i k = p13_killH3_H4shr25k_pointTab i k :=
  running_eq_table 21 (p13_killH3_H4shr25k.cutWeight 2) p13_killH3_H4shr25k_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p13_killH3_H4shr25k_pointLimit_eq : p13_killH3_H4shr25k.pointLimit = 456648223620 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p13_killH3_H4shr25k.cutWeight 2) (fun _ => p13_killH3_H4shr25k.initialMass) p13_killH3_H4shr25k_pointTab p13_killH3_H4shr25k_pointRun]
  decide +kernel

private def p13_killH3_H4shr25k_chTabList : List Mass := [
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
  ![9349132080000, 619360676832, 135250777424, 3157444251],
  ![14980071360000, 1130290796544, 216711699008, 5429270560],
  ![14980071360000, 1130290796544, 216711699008, 6378135498],
  ![14980071360000, 1130290796544, 216711699008, 6469227666],
  ![33494236560000, 2054909382624, 484549955568, 6469227666],
  ![33494236560000, 2054909382624, 484549955568, 6469227666],
  ![105335351760960, 2054909382624, 484549955568, 6469227666]
]
private def p13_killH3_H4shr25k_chTab (i : ℕ) : Mass := p13_killH3_H4shr25k_chTabList.getD i (fun _ => 0)
private theorem p13_killH3_H4shr25k_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p13_killH3_H4shr25k.chargedWeight i k = p13_killH3_H4shr25k_chTab i k :=
  running_eq_table 21 p13_killH3_H4shr25k.chargedWeight p13_killH3_H4shr25k_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p13_killH3_H4shr25k_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 115019796064), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 64867667552), (17828, 0), (17828, 108212051376), (17751, 0), (14768, 0), (11211, 331261161840), (11211, 0), (10153, 0), (10153, 0), (10153, 0), (3868, 510930119712), (3868, 0), (3868, 0), (3868, 924618586080), (3868, 0), ((30288841 / 8410 : ℚ), 0)], [(767142, 30563425200), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 26816654844), (147053, 0), (137343, 0), (98153, 77870697380), (98153, 0), (80682, 0), (80682, 0), (80682, 0), (38249, 81460921584), (38249, 0), (38249, 0), (37799, 267838256560), (37799, 0), ((53424404 / 1521 : ℚ), 0)]⟩
private def p13_killH3_H4shr25k_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p13_killH3_H4shr25k_rest : List Research6970.ExactRank.Vertex := [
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
  ⟨728893, 152763, (233286081634924558129 / 520222005 : ℚ)⟩,
  ⟨729343, 152763, (233468294945326298929 / 520222005 : ℚ)⟩,
  ⟨(1113398578 / 1521 : ℚ), 152763, (1016388701775112799359 / 2254295355 : ℚ)⟩,
  ⟨767142, 152763, (49754761620120993341 / 104044401 : ℚ)⟩
]
private theorem p13_killH3_H4shr25k_pointwise : p13_killH3_H4shr25k.Pointwise :=
  pointwise_of_checked p13_killH3_H4shr25k p13_killH3_H4shr25k_chTab p13_killH3_H4shr25k_chRun p13_killH3_H4shr25k_frame p13_killH3_H4shr25k_v0 p13_killH3_H4shr25k_rest 109476074962206172
    (by decide +kernel) (by decide +kernel) (by rw [p13_killH3_H4shr25k_seedLimit_eq]; decide +kernel)

private theorem p13_killH3_H4shr25k_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p13_killH3_H4shr25k.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p13_killH3_H4shr25k.movingShape j) (WideData.reserve j) true k) ≤
      p13_killH3_H4shr25k.history (i.val + 1) k := by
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

private theorem p13_killH3_H4shr25k_rate_spec (i : Fin 21) :
    Band.near.RateOK (p13_killH3_H4shr25k.degreeRate i.val) (p13_killH3_H4shr25k.heightRate i.val) ∧
    min p13_killH3_H4shr25k.seedLimit (P1_7_4.dotQ (p13_killH3_H4shr25k.cutWeight 0 i.val) (p13_killH3_H4shr25k.history i.val)) ≤ p13_killH3_H4shr25k.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p13_killH3_H4shr25k.degreeRate i.val : ℚ) ∧
      min p13_killH3_H4shr25k.seedLimit (P1_7_4.dotQ (p13_killH3_H4shr25k.cutWeight 0 i.val) (p13_killH3_H4shr25k.history i.val)) ≤ (p13_killH3_H4shr25k.degreeRate i.val : ℚ) := by
    rw [p13_killH3_H4shr25k_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 0) (p13_killH3_H4shr25k.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 1) (p13_killH3_H4shr25k.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 2) (p13_killH3_H4shr25k.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 3) (p13_killH3_H4shr25k.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 4) (p13_killH3_H4shr25k.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 5) (p13_killH3_H4shr25k.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 6) (p13_killH3_H4shr25k.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 7) (p13_killH3_H4shr25k.heightRate 7) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 8) (p13_killH3_H4shr25k.heightRate 8) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 9) (p13_killH3_H4shr25k.heightRate 9) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 10) (p13_killH3_H4shr25k.heightRate 10) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 11) (p13_killH3_H4shr25k.heightRate 11) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 12) (p13_killH3_H4shr25k.heightRate 12) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 13) (p13_killH3_H4shr25k.heightRate 13) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 14) (p13_killH3_H4shr25k.heightRate 14) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 15) (p13_killH3_H4shr25k.heightRate 15) 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 16) (p13_killH3_H4shr25k.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 17) (p13_killH3_H4shr25k.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 18) (p13_killH3_H4shr25k.heightRate 18) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 19) (p13_killH3_H4shr25k.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p13_killH3_H4shr25k.degreeRate 20) (p13_killH3_H4shr25k.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p13_killH3_H4shr25k_valid : p13_killH3_H4shr25k.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p13_killH3_H4shr25k_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p13_killH3_H4shr25k_seedLimit_eq]; decide +kernel
  rate_spec := p13_killH3_H4shr25k_rate_spec
  pointwise := p13_killH3_H4shr25k_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p13_killH3_H4shr25k_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p13_killH3_H4shr25k

section Prof_p14_killH0_H4shr25k
def p14_killH0_H4shr25k : Profile where
  helperShape := ![⟨384, 532, 120, 7094⟩, ⟨384, 532, 120, 7094⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 25000⟩]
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
    ![292, 3868, 38249, 149131],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 37799, 149131],
    ![292, 3868, 37799, 149131],
    ![292, (30288841 / 8410 : ℚ), (53424404 / 1521 : ℚ), (7387500 / 59 : ℚ)]
  ]
  degreeRates := [269906558, 180170634, 159347228, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 70678598, 96924144, 92873670, 91664206, 144392616, 136487859, 198438928]
  heightRates := [1343881, 2109004, 2410761, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5670513, 4083271, 4269167, 4330139, 2672849, 2846108, 1888778]
  retainedCredit := ![105335351760960, 1654274577512, 318818896128, 6469227666]
  lossCap := 172980898938821872
  prefixCap := 174787519193867517
  degCap := 292
  widCap := 3601

private def p14_killH0_H4shr25k_seedTabList : List Mass := [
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
private def p14_killH0_H4shr25k_seedTab (i : ℕ) : Mass := p14_killH0_H4shr25k_seedTabList.getD i (fun _ => 0)
private theorem p14_killH0_H4shr25k_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p14_killH0_H4shr25k.cutWeight 0) i k = p14_killH0_H4shr25k_seedTab i k :=
  running_eq_table 21 (p14_killH0_H4shr25k.cutWeight 0) p14_killH0_H4shr25k_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p14_killH0_H4shr25k_seedLimit_eq : p14_killH0_H4shr25k.seedLimit = 641890838 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p14_killH0_H4shr25k.cutWeight 0) p14_killH0_H4shr25k.history p14_killH0_H4shr25k_seedTab p14_killH0_H4shr25k_seedRun]
  decide +kernel

private def p14_killH0_H4shr25k_pointTabList : List Mass := [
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
private def p14_killH0_H4shr25k_pointTab (i : ℕ) : Mass := p14_killH0_H4shr25k_pointTabList.getD i (fun _ => 0)
private theorem p14_killH0_H4shr25k_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p14_killH0_H4shr25k.cutWeight 2) i k = p14_killH0_H4shr25k_pointTab i k :=
  running_eq_table 21 (p14_killH0_H4shr25k.cutWeight 2) p14_killH0_H4shr25k_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p14_killH0_H4shr25k_pointLimit_eq : p14_killH0_H4shr25k.pointLimit = 478674619530 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p14_killH0_H4shr25k.cutWeight 2) (fun _ => p14_killH0_H4shr25k.initialMass) p14_killH0_H4shr25k_pointTab p14_killH0_H4shr25k_pointRun]
  decide +kernel

private def p14_killH0_H4shr25k_chTabList : List Mass := [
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
  ![7010192764456, 548963278378, 71559949644, 4235873211],
  ![7010192764456, 791642337008, 142672339968, 6010574912],
  ![7010192764456, 791642337008, 142672339968, 6378135498],
  ![7010192764456, 791642337008, 142672339968, 6469227666],
  ![15154293834432, 1411115031528, 318818896128, 6469227666],
  ![15154293834432, 1411115031528, 318818896128, 6469227666],
  ![105335351760960, 1654274577512, 318818896128, 6469227666]
]
private def p14_killH0_H4shr25k_chTab (i : ℕ) : Mass := p14_killH0_H4shr25k_chTabList.getD i (fun _ => 0)
private theorem p14_killH0_H4shr25k_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p14_killH0_H4shr25k.chargedWeight i k = p14_killH0_H4shr25k_chTab i k :=
  running_eq_table 21 p14_killH0_H4shr25k.chargedWeight p14_killH0_H4shr25k_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p14_killH0_H4shr25k_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 175018, 815195, [(175018, 120734993710), (117070, 0), (56676, 0), (44713, 0), (30596, 0), (17828, 59152469906), (17828, 0), (17828, 21001628540), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (3868, 242679058630), (3868, 0), (3868, 0), (3868, 619472694520), (3868, 0), ((30288841 / 8410 : ℚ), 243159545984)], [(815195, 32388786960), (576240, 0), (570068, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 5212566896), (107243, 0), (107243, 0), (76670, 31953834496), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (38249, 71112390324), (38249, 0), (38249, 0), (37799, 176146556160), (37799, 0), ((53424404 / 1521 : ℚ), 0)]⟩
private def p14_killH0_H4shr25k_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p14_killH0_H4shr25k_rest : List Research6970.ExactRank.Vertex := [
  ⟨238955, (33948696834097182379 / 404918467559424 : ℚ), 120734993710⟩,
  ⟨245127, (36447853615873947307 / 404918467559424 : ℚ), 120734993710⟩,
  ⟨458702, 167440, (117937767618206562097 / 520222005 : ℚ)⟩,
  ⟨588155, 167440, (170355677999176677169 / 520222005 : ℚ)⟩,
  ⟨659224, 167440, (39826565714031476285 / 104044401 : ℚ)⟩,
  ⟨662600, 167440, (200499833316637996849 / 520222005 : ℚ)⟩,
  ⟨707952, 168147, (218577418300828481329 / 520222005 : ℚ)⟩,
  ⟨738525, 168147, (230956990609522751281 / 520222005 : ℚ)⟩,
  ⟨754036, 168147, (47447536191967395389 / 104044401 : ℚ)⟩,
  ⟨776946, 168147, (49302872610324676157 / 104044401 : ℚ)⟩,
  ⟨777396, 168147, (49339315272405024317 / 104044401 : ℚ)⟩,
  ⟨(1186487191 / 1521 : ℚ), 168147, (214742250916161539507 / 450859071 : ℚ)⟩,
  ⟨815195, 168147, (262002089517303789361 / 520222005 : ℚ)⟩
]
private theorem p14_killH0_H4shr25k_pointwise : p14_killH0_H4shr25k.Pointwise :=
  pointwise_of_checked p14_killH0_H4shr25k p14_killH0_H4shr25k_chTab p14_killH0_H4shr25k_chRun p14_killH0_H4shr25k_frame p14_killH0_H4shr25k_v0 p14_killH0_H4shr25k_rest 110781149325437214
    (by decide +kernel) (by decide +kernel) (by rw [p14_killH0_H4shr25k_seedLimit_eq]; decide +kernel)

private theorem p14_killH0_H4shr25k_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p14_killH0_H4shr25k.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p14_killH0_H4shr25k.movingShape j) (WideData.reserve j) true k) ≤
      p14_killH0_H4shr25k.history (i.val + 1) k := by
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

private theorem p14_killH0_H4shr25k_rate_spec (i : Fin 21) :
    Band.near.RateOK (p14_killH0_H4shr25k.degreeRate i.val) (p14_killH0_H4shr25k.heightRate i.val) ∧
    min p14_killH0_H4shr25k.seedLimit (P1_7_4.dotQ (p14_killH0_H4shr25k.cutWeight 0 i.val) (p14_killH0_H4shr25k.history i.val)) ≤ p14_killH0_H4shr25k.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p14_killH0_H4shr25k.degreeRate i.val : ℚ) ∧
      min p14_killH0_H4shr25k.seedLimit (P1_7_4.dotQ (p14_killH0_H4shr25k.cutWeight 0 i.val) (p14_killH0_H4shr25k.history i.val)) ≤ (p14_killH0_H4shr25k.degreeRate i.val : ℚ) := by
    rw [p14_killH0_H4shr25k_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 0) (p14_killH0_H4shr25k.heightRate 0) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 1) (p14_killH0_H4shr25k.heightRate 1) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 2) (p14_killH0_H4shr25k.heightRate 2) 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 3) (p14_killH0_H4shr25k.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 4) (p14_killH0_H4shr25k.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 5) (p14_killH0_H4shr25k.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 6) (p14_killH0_H4shr25k.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 7) (p14_killH0_H4shr25k.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 8) (p14_killH0_H4shr25k.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 9) (p14_killH0_H4shr25k.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 10) (p14_killH0_H4shr25k.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 11) (p14_killH0_H4shr25k.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 12) (p14_killH0_H4shr25k.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 13) (p14_killH0_H4shr25k.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 14) (p14_killH0_H4shr25k.heightRate 14) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 15) (p14_killH0_H4shr25k.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 16) (p14_killH0_H4shr25k.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 17) (p14_killH0_H4shr25k.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 18) (p14_killH0_H4shr25k.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 19) (p14_killH0_H4shr25k.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p14_killH0_H4shr25k.degreeRate 20) (p14_killH0_H4shr25k.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p14_killH0_H4shr25k_valid : p14_killH0_H4shr25k.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p14_killH0_H4shr25k_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p14_killH0_H4shr25k_seedLimit_eq]; decide +kernel
  rate_spec := p14_killH0_H4shr25k_rate_spec
  pointwise := p14_killH0_H4shr25k_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p14_killH0_H4shr25k_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p14_killH0_H4shr25k

section Prof_p15_killH1_H4shr25k
def p15_killH1_H4shr25k : Profile where
  helperShape := ![⟨325, 453, 98, 5829⟩, ⟨506, 701, 157, 9219⟩, ⟨506, 701, 157, 9219⟩, ⟨1200, 1673, 368, 17492⟩, ⟨2387, 3322, 747, 25000⟩]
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
    ![292, 3868, 38249, 149131],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 38249, 149131],
    ![292, 3868, 37799, 149131],
    ![292, 3868, 37799, 149131],
    ![292, (30288841 / 8410 : ℚ), (53424404 / 1521 : ℚ), (7387500 / 59 : ℚ)]
  ]
  degreeRates := [333205407, 298166118, 198023378, 111997414, 74166191, 93668694, 93668694, 102177592, 72594286, 63121425, 94504332, 94504332, 84472491, 95796452, 70678598, 96924144, 92873670, 91664206, 144392616, 136487859, 198438928]
  heightRates := [1032986, 1199354, 1893788, 3507651, 5393409, 4229088, 4229088, 3861613, 5518304, 6374986, 4186962, 4186962, 4715020, 4130851, 5670513, 4083271, 4269167, 4330139, 2672849, 2846108, 1888778]
  retainedCredit := ![105335351760960, 1654274577512, 318818896128, 6469227666]
  lossCap := 175349042773805482
  prefixCap := 177053297870530143
  degCap := 292
  widCap := 3601

private def p15_killH1_H4shr25k_seedTabList : List Mass := [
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
  ![73178, 5220, 1494, 0],
  ![73178, 5220, 1494, 0],
  ![104952, 7830, 2208, 0],
  ![104952, 7830, 2241, 0],
  ![530820, 7830, 2241, 0]
]
private def p15_killH1_H4shr25k_seedTab (i : ℕ) : Mass := p15_killH1_H4shr25k_seedTabList.getD i (fun _ => 0)
private theorem p15_killH1_H4shr25k_seedRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p15_killH1_H4shr25k.cutWeight 0) i k = p15_killH1_H4shr25k_seedTab i k :=
  running_eq_table 21 (p15_killH1_H4shr25k.cutWeight 0) p15_killH1_H4shr25k_seedTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p15_killH1_H4shr25k_seedLimit_eq : p15_killH1_H4shr25k.seedLimit = 667622939 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 21 (p15_killH1_H4shr25k.cutWeight 0) p15_killH1_H4shr25k.history p15_killH1_H4shr25k_seedTab p15_killH1_H4shr25k_seedRun]
  decide +kernel

private def p15_killH1_H4shr25k_pointTabList : List Mass := [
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
  ![0, 0, 73178, 6692],
  ![0, 0, 73178, 6692],
  ![0, 0, 104952, 10038],
  ![0, 0, 104952, 10038],
  ![0, 0, 530820, 10038]
]
private def p15_killH1_H4shr25k_pointTab (i : ℕ) : Mass := p15_killH1_H4shr25k_pointTabList.getD i (fun _ => 0)
private theorem p15_killH1_H4shr25k_pointRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running (p15_killH1_H4shr25k.cutWeight 2) i k = p15_killH1_H4shr25k_pointTab i k :=
  running_eq_table 21 (p15_killH1_H4shr25k.cutWeight 2) p15_killH1_H4shr25k_pointTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)
private theorem p15_killH1_H4shr25k_pointLimit_eq : p15_killH1_H4shr25k.pointLimit = 449713251030 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 21 (p15_killH1_H4shr25k.cutWeight 2) (fun _ => p15_killH1_H4shr25k.initialMass) p15_killH1_H4shr25k_pointTab p15_killH1_H4shr25k_pointRun]
  decide +kernel

private def p15_killH1_H4shr25k_chTabList : List Mass := [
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
  ![7010192764456, 548963278378, 71559949644, 4235873211],
  ![7010192764456, 791642337008, 142672339968, 6010574912],
  ![7010192764456, 791642337008, 142672339968, 6378135498],
  ![7010192764456, 791642337008, 142672339968, 6469227666],
  ![15154293834432, 1411115031528, 318818896128, 6469227666],
  ![15154293834432, 1411115031528, 318818896128, 6469227666],
  ![105335351760960, 1654274577512, 318818896128, 6469227666]
]
private def p15_killH1_H4shr25k_chTab (i : ℕ) : Mass := p15_killH1_H4shr25k_chTabList.getD i (fun _ => 0)
private theorem p15_killH1_H4shr25k_chRun : ∀ i ≤ 21, ∀ k : Fin 4, P1_7_4.running p15_killH1_H4shr25k.chargedWeight i k = p15_killH1_H4shr25k_chTab i k :=
  running_eq_table 21 p15_killH1_H4shr25k.chargedWeight p15_killH1_H4shr25k_chTab (fun k => by fin_cases k <;> decide) (fun i k => by fin_cases i <;> fin_cases k <;> decide +kernel)

private def p15_killH1_H4shr25k_frame : Research6970.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 163974, 767142, [(163974, 190786839342), (152590, 0), (73874, 0), (44713, 0), (30596, 0), (17828, 0), (17828, 0), (17828, 10102252814), (12438, 0), (11117, 0), (7578, 192243892972), (7578, 0), (6871, 21405724562), (6871, 134424568688), (6871, 0), (3868, 242679058630), (3868, 0), (3868, 0), (3868, 619472694520), (3868, 0), ((30288841 / 8410 : ℚ), 243159545984)], [(767142, 52313248899), (687752, 0), (678960, 0), (356493, 0), (227040, 0), (155971, 0), (155971, 0), (152595, 0), (107243, 0), (107243, 0), (76670, 17241939453), (76670, 0), (61159, 0), (61159, 2004761292), (61159, 0), (38249, 71112390324), (38249, 0), (38249, 0), (37799, 176146556160), (37799, 0), ((53424404 / 1521 : ℚ), 0)]⟩
private def p15_killH1_H4shr25k_v0 : Research6970.ExactRank.Vertex := ⟨0, 0, (404919913609009 / 520222005 : ℚ)⟩
private def p15_killH1_H4shr25k_rest : List Research6970.ExactRank.Vertex := [
  ⟨79390, 0, (32146882059456280369 / 520222005 : ℚ)⟩,
  ⟨88182, 0, (35706925226238736177 / 520222005 : ℚ)⟩,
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
private theorem p15_killH1_H4shr25k_pointwise : p15_killH1_H4shr25k.Pointwise :=
  pointwise_of_checked p15_killH1_H4shr25k p15_killH1_H4shr25k_chTab p15_killH1_H4shr25k_chRun p15_killH1_H4shr25k_frame p15_killH1_H4shr25k_v0 p15_killH1_H4shr25k_rest 99624192034227404
    (by decide +kernel) (by decide +kernel) (by rw [p15_killH1_H4shr25k_seedLimit_eq]; decide +kernel)

private theorem p15_killH1_H4shr25k_history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (p15_killH1_H4shr25k.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (p15_killH1_H4shr25k.movingShape j) (WideData.reserve j) true k) ≤
      p15_killH1_H4shr25k.history (i.val + 1) k := by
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

private theorem p15_killH1_H4shr25k_rate_spec (i : Fin 21) :
    Band.near.RateOK (p15_killH1_H4shr25k.degreeRate i.val) (p15_killH1_H4shr25k.heightRate i.val) ∧
    min p15_killH1_H4shr25k.seedLimit (P1_7_4.dotQ (p15_killH1_H4shr25k.cutWeight 0 i.val) (p15_killH1_H4shr25k.history i.val)) ≤ p15_killH1_H4shr25k.degreeRate i.val := by
  have h1 : ((K1.p + 1 : ℕ) : ℚ) / 81 ≤ (p15_killH1_H4shr25k.degreeRate i.val : ℚ) ∧
      min p15_killH1_H4shr25k.seedLimit (P1_7_4.dotQ (p15_killH1_H4shr25k.cutWeight 0 i.val) (p15_killH1_H4shr25k.history i.val)) ≤ (p15_killH1_H4shr25k.degreeRate i.val : ℚ) := by
    rw [p15_killH1_H4shr25k_seedLimit_eq, dotQ_eq_dot4]
    refine ⟨by fin_cases i <;> decide +kernel, min_le_of_disj ?_⟩
    fin_cases i <;> decide +kernel
  refine ⟨⟨h1.1, Nat.cast_nonneg _, ?_⟩, h1.2⟩
  fin_cases i
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 0) (p15_killH1_H4shr25k.heightRate 0) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 1) (p15_killH1_H4shr25k.heightRate 1) 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 2) (p15_killH1_H4shr25k.heightRate 2) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 3) (p15_killH1_H4shr25k.heightRate 3) 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 4) (p15_killH1_H4shr25k.heightRate 4) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 5) (p15_killH1_H4shr25k.heightRate 5) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 6) (p15_killH1_H4shr25k.heightRate 6) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 7) (p15_killH1_H4shr25k.heightRate 7) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 8) (p15_killH1_H4shr25k.heightRate 8) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 9) (p15_killH1_H4shr25k.heightRate 9) 17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 10) (p15_killH1_H4shr25k.heightRate 10) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 11) (p15_killH1_H4shr25k.heightRate 11) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 12) (p15_killH1_H4shr25k.heightRate 12) 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 13) (p15_killH1_H4shr25k.heightRate 13) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 14) (p15_killH1_H4shr25k.heightRate 14) 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 15) (p15_killH1_H4shr25k.heightRate 15) 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 16) (p15_killH1_H4shr25k.heightRate 16) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 17) (p15_killH1_H4shr25k.heightRate 17) 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 18) (p15_killH1_H4shr25k.heightRate 18) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 19) (p15_killH1_H4shr25k.heightRate 19) 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact height_from_critical_near (p15_killH1_H4shr25k.degreeRate 20) (p15_killH1_H4shr25k.heightRate 20) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem p15_killH1_H4shr25k_valid : p15_killH1_H4shr25k.Valid where
  initial_small := fun k => by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small := fun i => by fin_cases i <;> decide +kernel
  history_zero := fun k => by fin_cases k <;> decide +kernel
  history_step_le := p15_killH1_H4shr25k_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p15_killH1_H4shr25k_seedLimit_eq]; decide +kernel
  rate_spec := p15_killH1_H4shr25k_rate_spec
  pointwise := p15_killH1_H4shr25k_pointwise
  fee_bound := by unfold Profile.totalFee; rw [p15_killH1_H4shr25k_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_p15_killH1_H4shr25k

end
end Koala6971.Band2295.WideProfiles
