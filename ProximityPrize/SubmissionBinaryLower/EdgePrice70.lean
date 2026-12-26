import ProximityPrize.SubmissionBinaryLower.EdgeDue0x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue1x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue2x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue3x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue4x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue5x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue6x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue7x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue8x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue9x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue10x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue11x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue12x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue13x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue14x70
import ProximityPrize.SubmissionBinaryLower.EdgeDue15x70
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table
theorem edgeFit70 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:EdgeBill70 x 0 0) : FitsBare69 x z := by
 rcases pay with p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0
 ·exact edgeFit0 base gate p0
 ·exact edgeFit1 base gate p0
 ·exact edgeFit2 base gate p0
 ·exact edgeFit3 base gate p0
 ·exact edgeFit4 base gate p0
 ·exact edgeFit5 base gate p0
 ·exact edgeFit6 base gate p0
 ·exact edgeFit7 base gate p0
 ·exact edgeFit8 base gate p0
 ·exact edgeFit9 base gate p0
 ·exact edgeFit10 base gate p0
 ·exact edgeFit11 base gate p0
 ·exact edgeFit12 base gate p0
 ·exact edgeFit13 base gate p0
 ·exact edgeFit14 base gate p0
 ·exact edgeFit15 base gate p0
theorem edgePrice70 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:EdgeBill70 x db (2*dt+du)) :
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0|p0
 ·exact edgePrice0 gate fit mv bound p0
 ·exact edgePrice1 gate fit mv bound p0
 ·exact edgePrice2 gate fit mv bound p0
 ·exact edgePrice3 gate fit mv bound p0
 ·exact edgePrice4 gate fit mv bound p0
 ·exact edgePrice5 gate fit mv bound p0
 ·exact edgePrice6 gate fit mv bound p0
 ·exact edgePrice7 gate fit mv bound p0
 ·exact edgePrice8 gate fit mv bound p0
 ·exact edgePrice9 gate fit mv bound p0
 ·exact edgePrice10 gate fit mv bound p0
 ·exact edgePrice11 gate fit mv bound p0
 ·exact edgePrice12 gate fit mv bound p0
 ·exact edgePrice13 gate fit mv bound p0
 ·exact edgePrice14 gate fit mv bound p0
 ·exact edgePrice15 gate fit mv bound p0
end ProximityPrize.SubmissionBinaryLower.T60
