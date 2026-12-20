import ProximityPrize.SubmissionLower.UpperRegular7045Bundle000
import ProximityPrize.SubmissionLower.UpperRegular7045Bundle001
import ProximityPrize.SubmissionLower.UpperRegular7045Bundle002
import ProximityPrize.SubmissionLower.UpperRegular7045Bundle003
import ProximityPrize.SubmissionLower.UpperRegular7045Bundle004

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperRegular7045

theorem quote {m d r h : ℕ} (hl : 2901 ≤ m) (hh : m ≤ 3200)
    (reg : ¬(h = 1 ∧ (r = 2 ∧ d ≤ 11 ∨ r = 3 ∧ 5 ≤ d ∧ d ≤ 11))) :
    Quote true m d r h (tierBankHi d r h) := by
  intro hLo hHi hrLo hrHi hdLo hdHi
  change h ≤ 7 at hHi
  change r ≤ 16 at hrHi
  change d ≤ 50 at hdHi
  have book : Quote true m d r h (tierBankHi d r h) := by
    interval_cases h
    · norm_num at hrLo hrHi
      interval_cases r
      · exact UpperRegular7045R2H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R3H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R4H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R5H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R6H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R7H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R8H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R9H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R10H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R11H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R12H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R13H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R14H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R15H1.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R16H1.quote hl hh (by omega) (by omega) reg
    · norm_num at hrLo hrHi
      interval_cases r
      · exact UpperRegular7045R4H2.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R5H2.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R6H2.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R7H2.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R8H2.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R9H2.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R10H2.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R11H2.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R12H2.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R13H2.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R14H2.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R15H2.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R16H2.quote hl hh (by omega) (by omega) reg
    · norm_num at hrLo hrHi
      interval_cases r
      · exact UpperRegular7045R6H3.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R7H3.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R8H3.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R9H3.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R10H3.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R11H3.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R12H3.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R13H3.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R14H3.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R15H3.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R16H3.quote hl hh (by omega) (by omega) reg
    · norm_num at hrLo hrHi
      interval_cases r
      · exact UpperRegular7045R8H4.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R9H4.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R10H4.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R11H4.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R12H4.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R13H4.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R14H4.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R15H4.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R16H4.quote hl hh (by omega) (by omega) reg
    · norm_num at hrLo hrHi
      interval_cases r
      · exact UpperRegular7045R10H5.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R11H5.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R12H5.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R13H5.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R14H5.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R15H5.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R16H5.quote hl hh (by omega) (by omega) reg
    · norm_num at hrLo hrHi
      interval_cases r
      · exact UpperRegular7045R12H6.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R13H6.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R14H6.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R15H6.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R16H6.quote hl hh (by omega) (by omega) reg
    · norm_num at hrLo hrHi
      interval_cases r
      · exact UpperRegular7045R14H7.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R15H7.quote hl hh (by omega) (by omega) reg
      · exact UpperRegular7045R16H7.quote hl hh (by omega) (by omega) reg
  exact book hLo hHi hrLo hrHi hdLo hdHi

#print axioms quote

end Koala7000.Anchor25QCert.UpperRegular7045
