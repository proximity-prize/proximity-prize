import ProximityPrize.SubmissionLower.Regular7045Bundle001
import ProximityPrize.SubmissionLower.Regular7045Bundle002
import ProximityPrize.SubmissionLower.Regular7045Bundle003
import ProximityPrize.SubmissionLower.Regular7045R9H4
import ProximityPrize.SubmissionLower.Regular7045Bundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

namespace Koala7000.Anchor25QCert.Regular7045

theorem quote {m d r h : ℕ} (hl : 122 ≤ m) (hh : m ≤ 2600)
    (reg : ¬(h = 1 ∧ (r = 2 ∧ d ≤ 11 ∨ r = 3 ∧ 5 ≤ d ∧ d ≤ 11))) :
    Quote false m d r h (tierBankLo d r h) := by
  intro hLo hHi hrLo hrHi hdLo hdHi
  change h ≤ 6 at hHi
  change r ≤ 13 at hrHi
  change d ≤ 41 at hdHi
  have book : Quote false m d r h (tierBankLo d r h) := by
    interval_cases h
    · norm_num at hrLo hrHi
      interval_cases r
      · exact Regular7045R2H1.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R3H1.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R4H1.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R5H1.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R6H1.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R7H1.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R8H1.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R9H1.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R10H1.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R11H1.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R12H1.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R13H1.quote hl hh (by omega) (by omega) reg
    · norm_num at hrLo hrHi
      interval_cases r
      · exact Regular7045R4H2.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R5H2.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R6H2.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R7H2.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R8H2.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R9H2.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R10H2.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R11H2.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R12H2.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R13H2.quote hl hh (by omega) (by omega) reg
    · norm_num at hrLo hrHi
      interval_cases r
      · exact Regular7045R6H3.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R7H3.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R8H3.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R9H3.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R10H3.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R11H3.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R12H3.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R13H3.quote hl hh (by omega) (by omega) reg
    · norm_num at hrLo hrHi
      interval_cases r
      · exact Regular7045R8H4.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R9H4.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R10H4.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R11H4.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R12H4.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R13H4.quote hl hh (by omega) (by omega) reg
    · norm_num at hrLo hrHi
      interval_cases r
      · exact Regular7045R10H5.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R11H5.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R12H5.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R13H5.quote hl hh (by omega) (by omega) reg
    · norm_num at hrLo hrHi
      interval_cases r
      · exact Regular7045R12H6.quote hl hh (by omega) (by omega) reg
      · exact Regular7045R13H6.quote hl hh (by omega) (by omega) reg
  exact book hLo hHi hrLo hrHi hdLo hdHi

#print axioms quote
end Koala7000.Anchor25QCert.Regular7045
