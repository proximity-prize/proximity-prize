import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportSmallRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLogRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLossRows
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

theorem TerminalComparisonRows.exclude_transport_small {x : ℕ→ℚ}
    (z : TerminalComparisonRows x) (row : terminalTransportSmall.Predicate18 x)
    (rowTight : terminalTransportSmall.Predicate30 x) : False :=
  terminalTransportSmall.exclude_rows x z.intercept ⟨z.base0, z.base1, z.base2, z.base3, z.base4, z.base5, z.base6, z.base7, z.base8, z.base9,
    z.base10, z.base11, z.base12, z.base13, z.base14, z.base15, z.base16, z.base17, row, rowTight, z.dyNonneg⟩ z.price z.first z.fourth z.companion

theorem TerminalComparisonRows.exclude_transport_log {x : ℕ→ℚ}
    (z : TerminalComparisonRows x) (row : terminalTransportLog.Predicate18 x) : False :=
  terminalTransportLog.exclude_rows x z.intercept ⟨z.base0, z.base1, z.base2, z.base3, z.base4, z.base5, z.base6, z.base7, z.base8, z.base9,
    z.base10, z.base11, z.base12, z.base13, z.base14, z.base15, z.base16, z.base17, row⟩ z.price z.second

theorem TerminalComparisonRows.exclude_transport_loss {x : ℕ→ℚ}
    (z : TerminalComparisonRows x) (row : terminalTransportLoss.Predicate17 x)
    (rowTight : terminalTransportLoss.Predicate26 x)
    (rowF1 : terminalTransportLoss.Predicate28 x)
    (rowF3 : terminalTransportLoss.Predicate29 x)
    (rowF4 : terminalTransportLoss.Predicate30 x) : False :=
  terminalTransportLoss.exclude_rows x z.intercept ⟨z.base0, z.base1, z.base2, z.base4, z.base5, z.base6, z.base7, z.base8, z.base9, z.base10,
    z.base11, z.base12, z.base13, z.base14, z.base15, z.base16, z.base17, row, rowTight, z.base3, rowF1, rowF3, rowF4⟩ z.price6410 z.first

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
