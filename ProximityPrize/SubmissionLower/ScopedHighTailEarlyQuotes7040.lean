import ProximityPrize.SubmissionLower.ScopedHighTailBudget7040
import ProximityPrize.SubmissionLower.RegularHighRatedQuote7040
import ProximityPrize.SubmissionLower.HighRouteRatedQuote7040

set_option autoImplicit false

namespace Koala7039

open Koala7000.Cascade26A Koala7024
open Koala7000.Anchor25QCert

theorem high_tail_rated_early : HighTailRatedGroup 2901 3100 44 14 6 6093272 where
  regular := by
    intro m d r h H hl hh Hmax hd _ hLayer hRegular
    apply RegularHigh7040.regular_quote_within hl hh Hmax hd hLayer
    unfold RegularHigh7040.Regular
    unfold exceptional bonus wideCase at hRegular
    dsimp only at hRegular
    omega
  cheap := by
    intro m d r h H hl hh Hmax hCheap
    apply HighRoute7040.cheap_quote_within hl hh Hmax
    unfold HighRoute7040.CheapProfile HighTailCheap at *
    omega

#print axioms high_tail_rated_early

end Koala7039
