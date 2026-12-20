import ProximityPrize.SubmissionLower.MiddleEarlyAssembly7045
import ProximityPrize.SubmissionLower.MiddleFunding7045W1
import ProximityPrize.SubmissionLower.MiddleFunding7045W2
import ProximityPrize.SubmissionLower.MiddleFunding7045W3
import ProximityPrize.SubmissionLower.MiddleFunding7045W4
import ProximityPrize.SubmissionLower.MiddleFunding7045W5
import ProximityPrize.SubmissionLower.MiddleFunding7045W61
import ProximityPrize.SubmissionLower.MiddleFunding7045W62
import ProximityPrize.SubmissionLower.MiddleFunding7045W7
import ProximityPrize.SubmissionLower.MiddleFunding7045W8
import ProximityPrize.SubmissionLower.MiddleFunding7045W91
import ProximityPrize.SubmissionLower.MiddleFunding7045W92
import ProximityPrize.SubmissionLower.MiddleFunding7045W101
import ProximityPrize.SubmissionLower.MiddleFunding7045W102
import ProximityPrize.SubmissionLower.MiddleFunding7045W103
import ProximityPrize.SubmissionLower.MiddleFunding7045W104
import ProximityPrize.SubmissionLower.MiddleFunding7045W105
import ProximityPrize.SubmissionLower.MiddleFunding7045W111
import ProximityPrize.SubmissionLower.MiddleFunding7045W112
import ProximityPrize.SubmissionLower.MiddleFunding7045W113
import ProximityPrize.SubmissionLower.MiddleFunding7045W114
import ProximityPrize.SubmissionLower.MiddleFunding7045W12

set_option autoImplicit false
set_option Elab.async false

namespace Koala7039

open Koala7000.MiddleBanks

theorem early_cells_7045_1760 (m : ℕ) (hl : 122 ≤ m) (hh : m ≤ 1760) :
    ∃ W : WindowCert, W.lo ≤ m ∧ m ≤ W.hi ∧ EarlyCell7045 1760 W := by
  by_cases stop1 : m ≤ 160
  · have size := w1_7045_sizes
    refine ⟨win704501, ?_, ?_, w1_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w1_7045_plain, by decide⟩
    · change 122 ≤ m; omega
    · change m ≤ 160; omega
  by_cases stop2 : m ≤ 180
  · have size := w2_7045_sizes
    refine ⟨win704502, ?_, ?_, w2_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w2_7045_plain, by decide⟩
    · change 161 ≤ m; omega
    · change m ≤ 180; omega
  by_cases stop3 : m ≤ 210
  · have size := w3_7045_sizes
    refine ⟨win704503, ?_, ?_, w3_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w3_7045_plain, by decide⟩
    · change 181 ≤ m; omega
    · change m ≤ 210; omega
  by_cases stop4 : m ≤ 250
  · have size := w4_7045_sizes
    refine ⟨win704504, ?_, ?_, w4_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w4_7045_plain, by decide⟩
    · change 211 ≤ m; omega
    · change m ≤ 250; omega
  by_cases stop5 : m ≤ 310
  · have size := w5_7045_sizes
    refine ⟨win704505, ?_, ?_, w5_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w5_7045_plain, by decide⟩
    · change 251 ≤ m; omega
    · change m ≤ 310; omega
  by_cases stop61 : m ≤ 350
  · have size := w61_7045_sizes
    refine ⟨win704561, ?_, ?_, w61_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w61_7045_plain, by decide⟩
    · change 311 ≤ m; omega
    · change m ≤ 350; omega
  by_cases stop62 : m ≤ 390
  · have size := w62_7045_sizes
    refine ⟨win704562, ?_, ?_, w62_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w62_7045_plain, by decide⟩
    · change 351 ≤ m; omega
    · change m ≤ 390; omega
  by_cases stop7 : m ≤ 500
  · have size := w7_7045_sizes
    refine ⟨win704507, ?_, ?_, w7_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w7_7045_plain, by decide⟩
    · change 391 ≤ m; omega
    · change m ≤ 500; omega
  by_cases stop8 : m ≤ 650
  · have size := w8_7045_sizes
    refine ⟨win704508, ?_, ?_, w8_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w8_7045_plain, by decide⟩
    · change 501 ≤ m; omega
    · change m ≤ 650; omega
  by_cases stop91 : m ≤ 743
  · have size := w91_7045_sizes
    refine ⟨win704591, ?_, ?_, w91_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w91_7045_plain, by decide⟩
    · change 651 ≤ m; omega
    · change m ≤ 743; omega
  by_cases stop92 : m ≤ 875
  · have size := w92_7045_sizes
    refine ⟨win704592, ?_, ?_, w92_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w92_7045_plain, by decide⟩
    · change 744 ≤ m; omega
    · change m ≤ 875; omega
  by_cases stop101 : m ≤ 1000
  · have size := w101_7045_sizes
    refine ⟨win704601, ?_, ?_, w101_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w101_7045_plain, by decide⟩
    · change 876 ≤ m; omega
    · change m ≤ 1000; omega
  by_cases stop102 : m ≤ 1050
  · have size := w102_7045_sizes
    refine ⟨win704602, ?_, ?_, w102_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w102_7045_plain, by decide⟩
    · change 1001 ≤ m; omega
    · change m ≤ 1050; omega
  by_cases stop103 : m ≤ 1080
  · have size := w103_7045_sizes
    refine ⟨win704603, ?_, ?_, w103_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w103_7045_plain, by decide⟩
    · change 1051 ≤ m; omega
    · change m ≤ 1080; omega
  by_cases stop104 : m ≤ 1130
  · have size := w104_7045_sizes
    refine ⟨win704604, ?_, ?_, w104_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w104_7045_plain, by decide⟩
    · change 1081 ≤ m; omega
    · change m ≤ 1130; omega
  by_cases stop105 : m ≤ 1180
  · have size := w105_7045_sizes
    refine ⟨win704605, ?_, ?_, w105_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w105_7045_plain, by decide⟩
    · change 1131 ≤ m; omega
    · change m ≤ 1180; omega
  by_cases stop111 : m ≤ 1260
  · have size := w111_7045_sizes
    refine ⟨win704611, ?_, ?_, w111_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w111_7045_plain, by decide⟩
    · change 1181 ≤ m; omega
    · change m ≤ 1260; omega
  by_cases stop112 : m ≤ 1357
  · have size := w112_7045_sizes
    refine ⟨win704612, ?_, ?_, w112_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w112_7045_plain, by decide⟩
    · change 1261 ≤ m; omega
    · change m ≤ 1357; omega
  by_cases stop113 : m ≤ 1418
  · have size := w113_7045_sizes
    refine ⟨win704613, ?_, ?_, w113_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w113_7045_plain, by decide⟩
    · change 1358 ≤ m; omega
    · change m ≤ 1418; omega
  by_cases stop114 : m ≤ 1480
  · have size := w114_7045_sizes
    refine ⟨win704614, ?_, ?_, w114_7045_window_dimensions, size.1,
      size.2.1, size.2.2.1, size.2.2.2, w114_7045_plain, by decide⟩
    · change 1419 ≤ m; omega
    · change m ≤ 1480; omega
  have size := w12_7045_sizes
  refine ⟨win704512, ?_, ?_, w12_7045_window_dimensions, size.1,
    size.2.1, size.2.2.1, size.2.2.2, w12_7045_plain, by decide⟩
  · change 1481 ≤ m; omega
  · change m ≤ 1760; omega

#print axioms early_cells_7045_1760
end Koala7039
