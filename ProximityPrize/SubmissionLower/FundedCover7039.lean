import ProximityPrize.SubmissionLower.CostThree7039
import ProximityPrize.SubmissionLower.Costs7044B4
import ProximityPrize.SubmissionLower.Costs7044B5
import ProximityPrize.SubmissionLower.Costs7044B6

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace Koala7039
open Koala7000.MiddleBanks Koala7000.Cascade26A

theorem funded_cover (bounds : TriBounds) (m : ℕ) (hlo : 151 ≤ m) (hhi : m ≤ 3429) :
    ∃ W : WindowCert, W.lo ≤ m ∧ m ≤ W.hi ∧ windowCheck W = true ∧ Budget39 W := by
  by_cases h1 : m ≤ 160
  · exact ⟨cell1, by change 151 ≤ m; omega, by change m ≤ 160; omega, window1_ok,
      makeBudget bounds funding1 cells1 schedule1_ok⟩
  by_cases h2 : m ≤ 180
  · exact ⟨cell2, by change 161 ≤ m; omega, by change m ≤ 180; omega, window2_ok,
      makeBudget bounds funding2 cells2 schedule2_ok⟩
  by_cases h3 : m ≤ 210
  · exact ⟨cell3, by change 181 ≤ m; omega, by change m ≤ 210; omega, window3_ok,
      makeBudget bounds funding3 cells3 schedule3_ok⟩
  by_cases h4 : m ≤ 250
  · exact ⟨cell4, by change 211 ≤ m; omega, by change m ≤ 250; omega, window4_ok,
      makeBudget bounds funding4 cells4 schedule4_ok⟩
  by_cases h5 : m ≤ 310
  · exact ⟨cell5, by change 251 ≤ m; omega, by change m ≤ 310; omega, window5_ok,
      makeBudget bounds funding5 cells5 schedule5_ok⟩
  by_cases h6 : m ≤ 390
  · exact ⟨cell6, by change 311 ≤ m; omega, by change m ≤ 390; omega, window6_ok,
      makeBudget bounds funding6 cells6 schedule6_ok⟩
  by_cases h7 : m ≤ 500
  · exact ⟨cell7, by change 391 ≤ m; omega, by change m ≤ 500; omega, window7_ok,
      makeBudget bounds funding7 cells7 schedule7_ok⟩
  by_cases h8 : m ≤ 650
  · exact ⟨cell8, by change 501 ≤ m; omega, by change m ≤ 650; omega, window8_ok,
      makeBudget bounds funding8 cells8 schedule8_ok⟩
  by_cases h9 : m ≤ 875
  · exact ⟨cell9, by change 651 ≤ m; omega, by change m ≤ 875; omega, window9_ok,
      makeBudget bounds funding9 cells9 schedule9_ok⟩
  by_cases h10 : m ≤ 1180
  · exact ⟨cell10, by change 876 ≤ m; omega, by change m ≤ 1180; omega, window10_ok,
      makeBudget bounds funding10 cells10 schedule10_ok⟩
  by_cases h11 : m ≤ 1480
  · exact ⟨cell11, by change 1181 ≤ m; omega, by change m ≤ 1480; omega, window11_ok,
      makeBudget bounds funding11 cells11 schedule11_ok⟩
  by_cases h12 : m ≤ 1760
  · exact ⟨cell12, by change 1481 ≤ m; omega, by change m ≤ 1760; omega, window12_ok,
      makeBudget bounds funding12 cells12 schedule12_ok⟩
  by_cases h13 : m ≤ 2030
  · exact ⟨cell13, by change 1761 ≤ m; omega, by change m ≤ 2030; omega, window13_ok,
      makeBudget bounds funding13 cells13 schedule13_ok⟩
  by_cases h14 : m ≤ 2340
  · exact ⟨cell14, by change 2031 ≤ m; omega, by change m ≤ 2340; omega, window14_ok,
      makeBudget bounds funding14 cells14 schedule14_ok⟩
  by_cases h15 : m ≤ 2600
  · exact ⟨cell15, by change 2341 ≤ m; omega, by change m ≤ 2600; omega, window15_ok,
      makeBudget bounds funding15 cells15 schedule15_ok⟩
  by_cases h16 : m ≤ 2750
  · exact ⟨cell16, by change 2601 ≤ m; omega, by change m ≤ 2750; omega, window16_ok,
      makeBudget bounds funding16 cells16 schedule16_ok⟩
  by_cases h17 : m ≤ 2900
  · exact ⟨cell17, by change 2751 ≤ m; omega, by change m ≤ 2900; omega, window17_ok,
      makeBudget bounds funding17 cells17 schedule17_ok⟩
  by_cases h18 : m ≤ 3000
  · exact ⟨cell18, by change 2901 ≤ m; omega, by change m ≤ 3000; omega, window18_ok,
      makeBudget bounds funding18 cells18 schedule18_ok⟩
  by_cases h19 : m ≤ 3100
  · exact ⟨cell19, by change 3001 ≤ m; omega, by change m ≤ 3100; omega, window19_ok,
      makeBudget bounds funding19 cells19 schedule19_ok⟩
  by_cases h20 : m ≤ 3200
  · exact ⟨cell20, by change 3101 ≤ m; omega, by change m ≤ 3200; omega, window20_ok,
      makeBudget bounds funding20 cells20 schedule20_ok⟩
  by_cases h21 : m ≤ 3280
  · exact ⟨cell21, by change 3201 ≤ m; omega, by change m ≤ 3280; omega, window21_ok,
      makeBudget bounds funding21 cells21 schedule21_ok⟩
  by_cases h22 : m ≤ 3349
  · exact ⟨cell22, by change 3281 ≤ m; omega, by change m ≤ 3349; omega, window22_ok,
      makeBudget bounds funding22 cells22 schedule22_ok⟩
  · exact ⟨cell23, by change 3350 ≤ m; omega, by change m ≤ 3429; omega, window23_ok,
      makeBudget bounds funding23 cells23 schedule23_ok⟩

end Koala7039
