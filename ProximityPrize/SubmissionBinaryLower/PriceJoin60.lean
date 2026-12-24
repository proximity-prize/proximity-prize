import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
import ProximityPrize.SubmissionBinaryLower.PriceActiveF3263
import ProximityPrize.SubmissionBinaryLower.PriceActiveF6463
import ProximityPrize.SubmissionBinaryLower.PriceActiveF12863
import ProximityPrize.SubmissionBinaryLower.PriceActiveA3263
import ProximityPrize.SubmissionBinaryLower.PriceActiveA6463
import ProximityPrize.SubmissionBinaryLower.PriceActiveP3263
import ProximityPrize.SubmissionBinaryLower.PriceActiveP6463
import ProximityPrize.SubmissionBinaryLower.PriceActiveG3263
import ProximityPrize.SubmissionBinaryLower.PriceActiveG6463
import ProximityPrize.SubmissionBinaryLower.PriceActiveG12863
import ProximityPrize.SubmissionBinaryLower.PriceActiveG25663
import ProximityPrize.SubmissionBinaryLower.PriceActiveE3263
import ProximityPrize.SubmissionBinaryLower.PriceActiveE6463
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600
theorem spend60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
  (pr:Strong53 x z db (2*dt+du) back dt):
   Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,gg,w⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·exfalso
  refine early60 (back:=back) short41b mv.core.plain53 ri le ?_
  obtain ⟨low,⟨c,h⟩|⟨c,h⟩⟩:=early
  ·exact ⟨low,.inl ⟨c,by linarith only[h,mv.dn,mv.tn,mv.un]⟩⟩
  exact ⟨low,.inr ⟨c,by linarith only[h,mv.dn,mv.tn,mv.un]⟩⟩
 ·cases m with
  | g =>
   have split:P=32∨P=64∨P=128∨256≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|rfl|hp
   ·exact activeG32y60 short41b extra low crs3 mv bound ri le ((gg rfl).2)
   ·exact activeG64y60 short41b extra low crs3 mv bound ri le ((gg rfl).2)
   ·exact activeG128y60 short41b extra low crs3 mv bound ri le w
   exact activeG256y60 hp lev short41b extra low crs3 mv bound ri le w
  | f =>
   have split:P=32∨P=64∨128≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|hp
   ·exact activeF32y60 short41b extra low crs3 mv bound ri le w
   ·exact activeF64y60 short41b extra low crs3 mv bound ri le w
   exact activeF128y60 hp short41b extra low crs3 mv bound ri le w
  | p =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact activeP32y60 short41b extra low crs3 mv bound ri le w
   exact activeP64y60 hp lev short41b extra low crs3 mv bound ri le w
  | a =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact activeA32y60 short41b extra low crs3 mv bound ri le w
   exact activeA64y60 hp lev short41b extra low crs3 mv bound ri le w
  | even => exact (ne rfl).elim
 have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
 rcases split with rfl|hp
 ·exact activeE32y60 short41b extra low crs3 mv bound ri le w
 exact activeE64y60 hp lev short41b extra low crs3 mv bound ri le w
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
