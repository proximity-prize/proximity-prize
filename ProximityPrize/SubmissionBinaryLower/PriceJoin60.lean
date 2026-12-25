import ProximityPrize.SubmissionBinaryLower.H16PassP367
import ProximityPrize.SubmissionBinaryLower.H16PassF367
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
import ProximityPrize.SubmissionBinaryLower.PriceEarly65
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
theorem spend60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<278761000000) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
  (pr:Strong53 x z db (2*dt+du) back dt):
   Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  exact passF367 gate fit65 mv.base53 bound ri le band fee prices band.cap
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  exact passP367 gate fit65 mv.base53 bound ri le band fee prices band.cap
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,gg,w⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·exact priceEarly65 gate fit65 mv bound early
 ·cases m with
  | g =>
   have split:P=32∨P=64∨P=128∨256≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|rfl|hp
   ·exact activeG32y60 fit65 low crs3 mv bound ri le ((gg rfl).2)
   ·exact activeG64y60 fit65 low crs3 mv bound ri le ((gg rfl).2)
   ·exact activeG128y60 fit65 low crs3 mv bound ri le ((gg rfl).2)
   exact activeG256y60 hp lev fit65 low crs3 mv bound ri le ((gg rfl).2)
  | f =>
   have split:P=32∨P=64∨128≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|hp
   ·exact activeF32y60 fit65 low crs3 mv bound ri le w
   ·exact activeF64y60 fit65 low crs3 mv bound ri le w
   exact activeF128y60 hp lev gate.short63 fit65 low crs3 mv bound ri le w
  | p =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact activeP32y60 fit65 low crs3 mv bound ri le w
   exact activeP64y60 hp lev fit65 low crs3 mv bound ri le w
  | a =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact activeA32y60 fit65 low crs3 mv bound ri le w
   exact activeA64y60 hp lev fit65 low crs3 mv bound ri le w
  | even => exact (ne rfl).elim
 have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
 rcases split with rfl|hp
 ·exact activeE32y60 fit65 low crs3 mv bound ri le w
 exact activeE64y60 hp lev fit65 low crs3 mv bound ri le w
