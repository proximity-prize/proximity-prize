import ProximityPrize.SubmissionBinaryLower.PriceCaseG32y60
import ProximityPrize.SubmissionBinaryLower.PriceCaseG64y60
import ProximityPrize.SubmissionBinaryLower.PriceCaseP32y60
import ProximityPrize.SubmissionBinaryLower.PriceProofF3263
import ProximityPrize.SubmissionBinaryLower.PriceProofE3263
import ProximityPrize.SubmissionBinaryLower.PriceProofP6463
import ProximityPrize.SubmissionBinaryLower.PriceProofG12863
import ProximityPrize.SubmissionBinaryLower.PriceProofG25663
import ProximityPrize.SubmissionBinaryLower.PriceProofF12863
import ProximityPrize.SubmissionBinaryLower.PriceProofF6463
import ProximityPrize.SubmissionBinaryLower.PriceProofA3263
import ProximityPrize.SubmissionBinaryLower.PriceProofE6463
import ProximityPrize.SubmissionBinaryLower.PriceProofA6463
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
theorem spend60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<277833000000) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
  (pr:Strong53 x z db (2*dt+du) back dt):
   Price65 (gap65 x) (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,gg,w⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·exact Price60.extend65 ((early60 gate mv.core.plain53 ri le early mv.dn mv.tn (by linarith only[mv.un])).2 rfl mv.base53 low bound)
 ·cases m with
  | g =>
   have split:P=32∨P=64∨P=128∨256≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|rfl|hp
   ·exact Price60.extend65 (activeG32y60 low crs3 mv bound ri le ((gg rfl).2))
   ·exact Price60.extend65 (activeG64y60 low crs3 mv bound ri le ((gg rfl).2))
   ·exact Price60.extend65 (activeG128y60 low crs3 mv bound ri le ((gg rfl).2))
   exact activeG256y60 hp lev low crs3 mv bound ri le w
  | f =>
   have split:P=32∨P=64∨128≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|hp
   ·exact Price60.extend65 (activeF32y60 low crs3 mv bound ri le w)
   ·exact Price60.extend65 (activeF64y60 low crs3 mv bound ri le w)
   exact Price60.extend65 (activeF128y60 hp lev low crs3 mv bound ri le w)
  | p =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact Price60.extend65 (activeP32y60 low crs3 mv bound ri le w)
   exact Price60.extend65 (activeP64y60 hp lev low crs3 mv bound ri le w)
  | a =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact Price60.extend65 (activeA32y60 low crs3 mv bound ri le w)
   exact Price60.extend65 (activeA64y60 hp lev low crs3 mv bound ri le w)
  | even => exact (ne rfl).elim
 have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
 rcases split with rfl|hp
 ·exact Price60.extend65 (activeE32y60 gate low crs3 mv bound ri le w)
 exact Price60.extend65 (activeE64y60 hp lev low crs3 mv bound ri le w)
