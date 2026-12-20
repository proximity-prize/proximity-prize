import ProximityPrize.SubmissionLower.CostThree7039
import ProximityPrize.SubmissionLower.Funded7039W1
import ProximityPrize.SubmissionLower.Funded7039W2
import ProximityPrize.SubmissionLower.Funded7039W3
import ProximityPrize.SubmissionLower.Funded7039W4
import ProximityPrize.SubmissionLower.Funded7039W5
import ProximityPrize.SubmissionLower.Funded7039W6
import ProximityPrize.SubmissionLower.Funded7039W7
import ProximityPrize.SubmissionLower.Funded7039W8
import ProximityPrize.SubmissionLower.Funded7039W9
import ProximityPrize.SubmissionLower.Funded7039W10
import ProximityPrize.SubmissionLower.Funded7039W11
import ProximityPrize.SubmissionLower.Funded7039W12
import ProximityPrize.SubmissionLower.Funded7039W13
import ProximityPrize.SubmissionLower.Funded7039W14
import ProximityPrize.SubmissionLower.Funded7039W15
import ProximityPrize.SubmissionLower.Funded7039W16
import ProximityPrize.SubmissionLower.Funded7039W17
import ProximityPrize.SubmissionLower.Funded7039W18
import ProximityPrize.SubmissionLower.Funded7039W19

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace Koala7039
open Koala7000.MiddleBanks Koala7000.Cascade26A

theorem funded_cover (bounds : TriBounds) (m : ℕ) (hlo : 391 ≤ m) (hhi : m ≤ 3322) :
    ∃ W : WindowCert, W.lo ≤ m ∧ m ≤ W.hi ∧ windowCheck W = true ∧ Budget39 W := by
  by_cases h1 : m ≤ 500
  · exact ⟨cell1, by change 391 ≤ m; omega, by change m ≤ 500; omega, window1_ok,
      makeBudget bounds funding1 cells1 schedule1_ok⟩
  by_cases h2 : m ≤ 650
  · exact ⟨cell2, by change 501 ≤ m; omega, by change m ≤ 650; omega, window2_ok,
      makeBudget bounds funding2 cells2 schedule2_ok⟩
  by_cases h3 : m ≤ 760
  · exact ⟨cell3, by change 651 ≤ m; omega, by change m ≤ 760; omega, window3_ok,
      makeBudget bounds funding3 cells3 schedule3_ok⟩
  by_cases h4 : m ≤ 875
  · exact ⟨cell4, by change 761 ≤ m; omega, by change m ≤ 875; omega, window4_ok,
      makeBudget bounds funding4 cells4 schedule4_ok⟩
  by_cases h5 : m ≤ 1025
  · exact ⟨cell5, by change 876 ≤ m; omega, by change m ≤ 1025; omega, window5_ok,
      makeBudget bounds funding5 cells5 schedule5_ok⟩
  by_cases h6 : m ≤ 1180
  · exact ⟨cell6, by change 1026 ≤ m; omega, by change m ≤ 1180; omega, window6_ok,
      makeBudget bounds funding6 cells6 schedule6_ok⟩
  by_cases h7 : m ≤ 1480
  · exact ⟨cell7, by change 1181 ≤ m; omega, by change m ≤ 1480; omega, window7_ok,
      makeBudget bounds funding7 cells7 schedule7_ok⟩
  by_cases h8 : m ≤ 1760
  · exact ⟨cell8, by change 1481 ≤ m; omega, by change m ≤ 1760; omega, window8_ok,
      makeBudget bounds funding8 cells8 schedule8_ok⟩
  by_cases h9 : m ≤ 2030
  · exact ⟨cell9, by change 1761 ≤ m; omega, by change m ≤ 2030; omega, window9_ok,
      makeBudget bounds funding9 cells9 schedule9_ok⟩
  by_cases h10 : m ≤ 2185
  · exact ⟨cell10, by change 2031 ≤ m; omega, by change m ≤ 2185; omega, window10_ok,
      makeBudget bounds funding10 cells10 schedule10_ok⟩
  by_cases h11 : m ≤ 2340
  · exact ⟨cell11, by change 2186 ≤ m; omega, by change m ≤ 2340; omega, window11_ok,
      makeBudget bounds funding11 cells11 schedule11_ok⟩
  by_cases h12 : m ≤ 2600
  · exact ⟨cell12, by change 2341 ≤ m; omega, by change m ≤ 2600; omega, window12_ok,
      makeBudget bounds funding12 cells12 schedule12_ok⟩
  by_cases h13 : m ≤ 2750
  · exact ⟨cell13, by change 2601 ≤ m; omega, by change m ≤ 2750; omega, window13_ok,
      makeBudget bounds funding13 cells13 schedule13_ok⟩
  by_cases h14 : m ≤ 2900
  · exact ⟨cell14, by change 2751 ≤ m; omega, by change m ≤ 2900; omega, window14_ok,
      makeBudget bounds funding14 cells14 schedule14_ok⟩
  by_cases h15 : m ≤ 3000
  · exact ⟨cell15, by change 2901 ≤ m; omega, by change m ≤ 3000; omega, window15_ok,
      makeBudget bounds funding15 cells15 schedule15_ok⟩
  by_cases h16 : m ≤ 3100
  · exact ⟨cell16, by change 3001 ≤ m; omega, by change m ≤ 3100; omega, window16_ok,
      makeBudget bounds funding16 cells16 schedule16_ok⟩
  by_cases h17 : m ≤ 3200
  · exact ⟨cell17, by change 3101 ≤ m; omega, by change m ≤ 3200; omega, window17_ok,
      makeBudget bounds funding17 cells17 schedule17_ok⟩
  by_cases h18 : m ≤ 3265
  · exact ⟨cell18, by change 3201 ≤ m; omega, by change m ≤ 3265; omega, window18_ok,
      makeBudget bounds funding18 cells18 schedule18_ok⟩
  · exact ⟨cell19, by change 3266 ≤ m; omega, by change m ≤ 3322; omega, window19_ok,
      makeBudget bounds funding19 cells19 schedule19_ok⟩

end Koala7039
