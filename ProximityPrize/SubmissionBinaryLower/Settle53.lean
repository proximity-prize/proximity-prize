import ProximityPrize.SubmissionBinaryLower.CostsL16x53
import ProximityPrize.SubmissionBinaryLower.CostsL128x53
import ProximityPrize.SubmissionBinaryLower.CostsL64x53
import ProximityPrize.SubmissionBinaryLower.CostsL32x53
import ProximityPrize.SubmissionBinaryLower.CostsL256x53
import ProximityPrize.SubmissionBinaryLower.CostsL512x53
import ProximityPrize.SubmissionBinaryLower.CostsL1024x53
import ProximityPrize.SubmissionBinaryLower.CostsL2048x53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 3800000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem Move48.settle53 (m:Move48 x z ee db dt du ix sl back)
  (extra:Strong53 x z db (2*dt+du) back dt) (bad:Miss53 x db dt du ix back):False:=by
 have b:=m.base53
 have c:=main53 b bad
 rcases extra with ⟨ri,le,ex⟩|⟨ri,le,ev⟩
 ·rcases ex with early|⟨mode,P,ne,lev,guards,w⟩
  ·exact caps16x53 b c ri le early
  cases mode with
  | even=>exact ne rfl
  | g=>
   have rg:=regular53 m b bad ri le
   have guard:=guards rfl
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact capsG32x53 b c rg ri le guard w
   ·exact capsG64x53 b c rg ri le guard w
   ·exact capsG128x53 b c rg ri le guard w
   ·exact capsG256x53 b c rg ri le w
   ·exact capsG512x53 b c rg ri le w
   ·exact capsG1024x53 b c rg ri le w
   ·exact capsG2048x53 b c rg ri le w
  | f=>
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact capsF32x53 b c ri le w
   ·exact capsF64x53 b c ri le w
   ·exact capsF128x53 b c ri le w
   ·exact capsF256x53 b c ri le w
   ·exact capsF512x53 b c ri le w
   ·exact capsF1024x53 b c ri le w
   ·exact capsF2048x53 b c ri le w
  | p=>
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact capsP32x53 b c ri le w
   ·exact capsP64x53 b c ri le w
   ·exact capsP128x53 b c ri le w
   ·exact capsP256x53 b c ri le w
   ·exact capsP512x53 b c ri le w
   ·exact capsP1024x53 b c ri le w
   ·exact capsP2048x53 b c ri le w
  | a=>
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact capsA32x53 b c ri le w
   ·exact capsA64x53 b c ri le w
   ·exact capsA128x53 b c ri le w
   ·exact capsA256x53 b c ri le w
   ·exact capsA512x53 b c ri le w
   ·exact capsA1024x53 b c ri le w
   ·exact capsA2048x53 b c ri le w
 obtain ⟨P,lev,large,w⟩:=ev
 unfold uDegree yDegree at w
 rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·omega
 ·omega
 ·exact capsE128x53 b c ri le w
 ·exact capsE256x53 b c ri le w
 ·exact capsE512x53 b c ri le w
 ·exact capsE1024x53 b c ri le w
 ·exact capsE2048x53 b c ri le w
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
