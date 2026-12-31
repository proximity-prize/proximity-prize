import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x13
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x14
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x16
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x18
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x19
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x20
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x5
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.PriceLift85x0
import ProximityPrize.SubmissionBinaryLower.PriceLift85x1
import ProximityPrize.SubmissionBinaryLower.PriceLift85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85x11
import ProximityPrize.SubmissionBinaryLower.PriceLift85x2
import ProximityPrize.SubmissionBinaryLower.PriceLift85x3
import ProximityPrize.SubmissionBinaryLower.PriceLift85x4
import ProximityPrize.SubmissionBinaryLower.PriceLift85x5
import ProximityPrize.SubmissionBinaryLower.PriceLift85x6
import ProximityPrize.SubmissionBinaryLower.PriceLift85x7
import ProximityPrize.SubmissionBinaryLower.PriceLift85x8
import ProximityPrize.SubmissionBinaryLower.PriceLift85x9
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
private theorem useAtom78x5003 (q:Site74) (h:q.x1+3*(q.x4+q.x5)≤348200) : F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))≤0
 linarith only[h]
private theorem useAtom78x5156 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))≤2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0≤q.x6) : F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))≤0
 linarith only[h,nn]
private theorem shift76 (d:Line53) (g:ℤ): d.total g 0 0 = d.total g 0 (2*0+0):=by norm_num
theorem uDfa {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d → 0≤d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 128 d C S74 → 0≤d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q fine128
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a178:=uARr q mFee
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a371:=give22 q (by simpa only [q,shift76] using duo)
 have a372:=give23 q (by simpa only [q,shift76] using duo)
 have a386:=give40 q (by simpa only [q,shift76] using prices)
 have a584:=uCKB q (by simpa only [q,shift76] using spduo)
 have a737:=uAf5 q (by simpa only [q,shift76] using prices)
 have a868:=uAAu q (by simpa only [q,shift76] using prices)
 have a897:=uAge q (by simpa only [q,shift76] using duo)
 have a997:=uATc q geo.tr.2
 have a1001:=uqG q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1116:=uAvg q band
 have a1117:=uCFu q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5M (z:=q) a19 a28 a115 a118 a127 a130 a151 a152 a178 (ui4 q gFee pos) (ugS q bad) a294 a302 a307 a320 a331 a337 a348 a350 a386 a897
  ·exact uB5N (z:=q) a19 a28 a115 a118 a127 a130 a151 a178 (ui5 q gFee neg) (ugS q bad) a293 a294 a302 a307 a320 a331 a337 a348 a350 a386 a897
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5O (z:=q) a18 (uAvb q band) a20 a115 a118 a122 a127 a129 a130 a134 a139 a151 a152 a178 (ui4 q gFee pos) (uf9 q bad) a294 a298 a302 a320 (ubz q pos) a327 a330 a337 a348 a349 a371 a372 a1116 a1001 a1011
  ·exact uB5P (z:=q) (uAvb q band) a18 a331 (BF9050 q band) a20 a115 a118 a122 a127 a129 a130 a134 a139 a151 a152 a178 (ui5 q gFee neg) (uf9 q bad) a293 a294 a298 a302 a320 a327 a332 a337 a341 a348 a349 a371 a372 a1116 a1117 a997
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5Q (z:=q) a349 (boost77x173492 q (by simpa only [q,shift76] using prices)) a293 (BF9039 q band) (BF9002 q geo.tr.1) a134 a327 (LF5211 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a130 a298 a897 a330 a28 a1001 a1011 (BF9028 q band) (BF9017 q gate.crossEven75) a13 (atom34 q bad) a115 a118 a127 a151 a152 a178 (ui4 q gFee pos) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a371 a737
  ·exact uB5R (z:=q) (boost77x173492 q (by simpa only [q,shift76] using prices)) (BF9039 q band) (BF9048 q band) a349 (LF5211 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a122 a129 a28 a386 a897 a333 (LF6259 q (by simpa only [q,shift76] using duo)) a330 a293 a140 a139 a997 a1001 a1011 a1116 a1117 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9028 q band) (BF9039 q band) (BF9017 q gate.crossEven75) a13 (atom34 q bad) a115 a118 a127 a130 a134 a151 a152 a178 (ui5 q gFee neg) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a371 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5S (z:=q) a341 a134 a139 a327 (uqA q b.hz) (LF6086 q (by simpa only [q,shift76] using duo)) (guard77x9640 q gate.nqFour76) (BF9028 q band) (BF9003 q geo.tr.2) a122 a330 a332 (u2A q geo.tr.1) a293 a130 a20 a28 (BF9020 q band) a18 a115 a118 a127 a151 a152 a178 (ui4 q gFee pos) (ugA q bad) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a348 a371 a372 a897
  ·exact uB5T (z:=q) (atom9 q gate.crossPlus73) (uqA q b.hz) (LF6086 q (by simpa only [q,shift76] using duo)) (uCEl q band) a20 a28 a341 (BF9020 q band) a18 a115 a118 a127 a130 a151 a178 (ui5 q gFee neg) (ugA q bad) a293 a294 a298 a302 a307 a320 a331 a337 a348 a371 a372 a897
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5U (z:=q) (split145014 q gate.cross145014) a737 (atom140972 q gate.crossRear9) (atom12 q gate.cross3) a293 a341 a1116 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a151 a152 a178 (ui4 q gFee pos) (ugL q bad) a294 a298 a302 a307 a320 a331 a337 a348 a349 a371 a372
  ·exact uB5V (z:=q) (uAAm q band) a737 (atom140972 q gate.crossRear9) (atom12 q gate.cross3) a341 a1116 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a151 a178 (ui5 q gFee neg) (ugL q bad) a293 a294 a298 a302 a307 a320 a331 a337 a348 a349 a371 a372
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5W (z:=q) a122 a139 (boost77x173492 q (by simpa only [q,shift76] using prices)) (boost77x241069 q (by simpa only [q,shift76] using prices)) a1001 (BF18176 q gate.crossEven75x77) a293 a330 a349 (atom11130 q gate.crossEven73x77) a1011 (u2A q geo.tr.1) (uCEm q band) (uAve q band) a897 a130 a134 a298 a327 a28 (BF9028 q band) (BF9017 q gate.crossEven75) (atom12 q gate.cross3) (LF5211 q (by simpa only [q,shift76] using duo)) a13 a115 a118 a127 a151 a152 a178 (ui4 q gFee pos) (ugK q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a371 a737
  ·exact uB5X (z:=q) a139 a330 a331 a372 (boost77x173492 q (by simpa only [q,shift76] using prices)) (boost77x241069 q (by simpa only [q,shift76] using prices)) (uCGA q band) (uAez q band) a997 (BF18176 q gate.crossEven75x77) a122 a129 a140 a332 a333 (uCEh q band) (uCE8 q band) (uCFj q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (atom11130 q gate.crossEven73x77) a897 a298 a349 a293 a28 (BF9028 q band) (BF9017 q gate.crossEven75) (atom12 q gate.cross3) (LF5211 q (by simpa only [q,shift76] using duo)) a13 a115 a118 a127 a130 a134 a151 a152 a178 (ui5 q gFee neg) (ugK q bad) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a371 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5Y (z:=q) a134 a293 a327 (boost77x173492 q (by simpa only [q,shift76] using prices)) (uCGA q band) a330 (LF5211 q (by simpa only [q,mul_zero,add_zero] using duo)) (LF6259 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom11130 q gate.crossEven73x77) a1011 (u2A q geo.tr.1) (uCEm q band) (atom12 q gate.cross3) a130 a298 a28 a341 a1116 (BF9017 q gate.crossEven75) a13 a115 a118 a127 a151 a152 a178 (ui4 q gFee pos) (ugJ q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a348 a350 a371 a737 a897
  ·exact uB5Z (z:=q) (boost77x173492 q (by simpa only [q,shift76] using prices)) a349 (BF9028 q band) (row68950 q band) (BF9039 q band) (BF9048 q band) (LF5211 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom11130 q gate.crossEven73x77) (uCEl q band) (atom12 q gate.cross3) a293 a298 a331 a28 a341 a1116 (BF9017 q gate.crossEven75) a13 a115 a118 a127 a130 a134 a151 a152 a178 (ui5 q gFee neg) (ugJ q bad) a294 a300 a302 a307 a320 a327 a337 a348 a350 a371 a737 a897
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5a (z:=q) a122 a330 a332 (uqA q b.hz) a1001 (uAAm q band) (BF8048 q band) a130 (atom9 q gate.crossPlus73) a371 (LF6086 q (by simpa only [q,shift76] using duo)) a293 a28 (BF9028 q band) a20 a115 a118 a127 a151 a152 a178 (ui4 q gFee pos) (ugC q bad) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a348 a897
  ·exact uB5b (z:=q) (uAFF q band) (uAAm q band) (BF8010 q band) (BF8048 q band) (atom9 q gate.crossPlus73) a371 (LF6086 q (by simpa only [q,shift76] using duo)) a341 a28 (BF9028 q band) a20 a115 a118 a127 a130 a151 a178 (ui5 q gFee neg) (ugC q bad) a293 a294 a298 a302 a307 a320 a331 a337 a348 a897
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5c (z:=q) a13 a127 a130 a134 a151 a152 a178 (ui4 q gFee pos) (ugE q bad) a294 a302 a307 a320 (ubz q pos) a327 a337 a348 a350 a372 a737 a868 a897
  ·exact uB5d (z:=q) a13 a127 a130 a134 a140 a151 a152 a178 (ui5 q gFee neg) (ugE q bad) a294 a302 a307 a320 a327 a333 a337 a348 a350 a372 a737 a868 a897
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBth (z:=q) a19 a115 a118 a127 a130 a134 a151 a152 a178 (ui4 q gFee pos) (ugB q bad) a294 a298 a302 a320 a327 a337 a348 a349 a350 a372
  ·exact uBti (z:=q) a19 a127 a130 a134 a140 a151 a152 a178 (ui5 q gFee neg) (ugB q bad) a294 a298 a302 a320 a327 a333 a337 a348 a349 a350 a372
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5e (z:=q) (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) a122 a330 a332 a1001 a130 a28 a298 a372 (LF5212 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) a18 a20 a115 a118 a127 a151 a152 a178 (ui4 q gFee pos) (ulDWide q b.n3 badx23) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a348 a349 a371 a584
  ·exact uB5f (z:=q) (uqA q b.hz) a897 (guard77x9640 q gate.nqFour76) (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) a293 (BF9020 q band) a28 a298 a372 (LF5212 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) a18 a20 a115 a118 a127 a130 a151 a152 a178 (ui5 q gFee neg) (ulDWide q b.n3 badx23) a294 a300 a302 a307 a320 a331 a337 a348 a349 a371 a584
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5g (z:=q) a349 (ui6 q rfl) a13 a127 a130 a134 a151 a152 a178 (ui4 q gFee pos) (ugj q badL) a294 a302 a307 a320 (ubz q pos) a327 a337 a348 a350 a371 a372 a737 a868
  ·exact uB5h (z:=q) a349 (ui6 q rfl) a13 a127 a130 a134 a140 a151 a152 a178 (ui5 q gFee neg) (ugj q badL) a294 a302 a307 a320 a327 a333 a337 a348 a350 a371 a372 a737 a868
theorem uCYN {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d → 0≤d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 128 d C S74 → 0≤d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 128 d C → 0≤d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a28:=atom28 q fine128
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a178:=uARr q mFee
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a371:=give22 q duo
 have a372:=give23 q duo
 have a449:=uAfd q duo
 have a604:=uAwx q duo
 have a609:=uAwz q duo
 have a711:=uAf2 q duo
 have a761:=uAxu q duo
 have a769:=uAxy q duo
 have a868:=uAAu q prices
 have a892:=uAyr q duo
 have a897:=uAge q duo
 have a912:=uAgl q duo
 have a969:=uAFF q band
 have a970:=u0O q band
 have a988:=uAvk q band
 have a989:=uAvl q band
 have a1001:=uqG q geo.tr.1
 have a1015:=uCEl q band
 have a1016:=uCEm q band
 have a1017:=uCEn q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvA (z:=q) a1001 (BF8048 q band) a118 (uz4 q r.r5) a122 a130 a294 a330 a331 a332 (BF9002 q geo.tr.1) (BF9018 q band) a125 a133 a327 (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a349 a350 (give13 q prices) a28 a293 a341 (uATx q prices) a1015 a10 a19 a115 a117 a126 a151 a152 a178 (ui4 q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a337 a348 a371 a372 a868 a897
  ·exact uBvB (z:=q) (uAFF q band) (u0O q band) (BF8010 q band) (BF8048 q band) a294 (uAvb q band) (uAAm q band) (atom11 q gate.crossFour73) a349 a350 (give13 q prices) a28 a293 a341 a1015 a10 a19 a115 a117 a125 a126 a133 a151 a152 a178 (ui5 q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a337 a348 a371 a372 a868 a897
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvC (z:=q) a19 a115 a118 a127 a130 a151 a152 a178 (ui4 q gFee pos) (ugb q bad) a294 a297 a307 a320 a331 a337 a346 a349 a350 a371 a372
  ·exact uBvD (z:=q) a19 a115 a118 a127 a130 a151 a178 (ui5 q gFee neg) (ugb q bad) a293 a294 a298 a302 a307 a320 a331 a337 a349 a350 a371 a372
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvE (z:=q) (urv q mv.roof.ldeg) (LF6227 q duo) (LF6228 q duo) (uoP q b.r1) a1001 (uiy q b.r0) a1001 a19 a28 a115 a118 a122 a127 a130 a151 a152 a178 (ui4 q gFee pos) a293 a294 a297 a298 a302 a307 a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a348 a349 a350 a371 a372 a449 a604 a609 a711 a761 a769 a892 a897 a912 a1015 a1016 a969 a970 a1001 (uhm q ⟨ht,bad⟩)
  ·exact uBvF (z:=q) a122 (uiy q b.r0) a152 a327 a330 a332 a1001 (uAAm q band) a897 (uAFh q prices) a350 (LF6227 q duo) (LF6246 q duo) (LF6228 q duo) (BF9039 q band) (BF9020 q band) a297 a346 a1015 a19 a28 a115 a118 a127 a130 a151 a178 (ui5 q gFee neg) a293 a294 a298 a302 a307 a320 a331 a337 a341 a348 a349 a371 a372 a449 a609 a711 a769 a912 a988 a989 a1017 a970 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=atom17 q failB
   have a28:=atom28 q fine128
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a178:=uARr q mFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a330:=uiN q b.p16
   have a331:=ud3 q b.p8
   have a332:=ujf q b.p13
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a371:=give22 q duo
   have a372:=give23 q duo
   have a449:=uAfd q duo
   have a604:=uAwx q duo
   have a609:=uAwz q duo
   have a691:=uCK6 q duo
   have a711:=uAf2 q duo
   have a761:=uAxu q duo
   have a769:=uAxy q duo
   have a892:=uAyr q duo
   have a912:=uAgl q duo
   have a1001:=uqG q geo.tr.1
   have a1018:=uCEo q band
   have a1019:=uCEp q band
   have a1020:=uCEq q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvG (z:=q) (atom180567 q failB) (atom180591 q failB) (atom180607 q failB) (boost77x241077 q duo) (BF9002 q geo.tr.1) (payJC401262 q prices) (BF9018 q band) (BF9020 q band) (BF9039 q band) (BF9055 q band) (BF9057 q band) (BF9003 q geo.tr.2) (BF9039 q band) (uf5 q r.tn) (atom2 q bad3) (uADr q r.r1) (atom4817 q failB) (LF6227 q duo) (LF6228 q duo) (urv q mv.roof.ldeg) (u0O q band) (BF9003 q geo.tr.2) (BF9038 q band) (BF9049 q band) (BF9060 q band) (BF9020 q band) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))≤0;dsimp only [q];linarith only [mv.roof.lq]) (ufd q r.ha) (ufe q r.sn) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) a1001 (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a28 a115 a117 a118 a122 a125 a126 a127 a130 a133 a138 a151 a152 a178 (ui4 q gFee pos) a285 a293 a294 a295 a296 a303 a306 a311 a312 a320 (ubz q pos) a327 a330 a331 a332 a337 a341 a348 a349 a350 a371 a372 a604 a609 a691 a711 a761 a769 a892 a912 a1018 a1019 a1001
   ·exact uBvH (z:=q) (uADr q r.r1) a122 a138 a152 (ufd q r.ha) (ufe q r.sn) a330 a332 (uAFh q prices) (atom180567 q failB) (boost77x241077 q duo) (payJC401262 q prices) (atom791719 q failB) (atom792422 q failB) (atom792426 q failB) (uCGA q band) (uAez q band) a1001 (row68950 q band) (split145014 q gate.cross145014) (atom4818 q bad8) (atom180591 q failB) (atom180607 q failB)  (atom2 q bad3) (uAge q duo) (atom6 q bad6) (LF6227 q duo) (LF6228 q duo) (LF6246 q duo) (atom4817 q failB) (uf5 q r.tn) (atom7 q bad7) (uiE q gn) (u0O q band) (BF9039 q band) (BF9057 q band) (BF9055 q band) (BF9020 q band) a350 a133 a327 a28 (uAvk q band) (uCEm q band) a1019 (BF8036 q band) (atom3 q bad4) a17 a115 a117 a118 a125 a126 a151 a178 (ui5 q gFee neg) a285 a293 a294 a295 a296 a306 a311 a312 a320 (u6I q neg) a331 a337 a341 a348 a349 a371 a372 a449 a609 a691 a711 a761 a769 a912 a1020
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a178:=uARr q mFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a449:=uAfd q duo
   have a711:=uAf2 q duo
   have a897:=uAge q duo
   have a912:=uAgl q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvI (z:=q) (atom28 q fine128) a293 (ujr q hoff) (ug5 q rfl) (udt q b.n3) (uAxy q duo) (useAtom78x5003 q fit.range) a17 a19 a115 a117 a125 a126 a133 a151 a178 (ui4 q gFee pos) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 (ubz q pos) a327 a337 a348 a449 a711 a897 a912
   ·exact uBvJ (z:=q) (atom28 q fine128) (uf5 q r.tn) (udt q b.n3) (useAtom78x5003 q fit.range) a17 a19 a115 a117 a125 a126 a133 a151 a178 (ui5 q gFee neg) (ugM q bad) a285 a293 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a348 a449 a711 a897 a912
theorem uDfb {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d → 0≤d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 128 d C S74 → 0≤d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q fine128
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a361:=give12 q (by simpa only [q,shift76] using duo)
 have a362:=give13 q (by simpa only [q,shift76] using prices)
 have a386:=give40 q (by simpa only [q,shift76] using prices)
 have a393:=give47 q (by simpa only [q,shift76] using prices)
 have a427:=give81 q (by simpa only [q,shift76] using duo) rfl (by norm_num [q])
 have a562:=uCJr q (by simpa only [q,shift76] using spduo)
 have a737:=uAf5 q (by simpa only [q,shift76] using prices)
 have a767:=uATx q (by simpa only [q,shift76] using prices)
 have a852:=uAye q (by simpa only [q,shift76] using prices)
 have a853:=uCLx q (by simpa only [q,shift76] using prices)
 have a887:=uCL3 q (by simpa only [q,shift76] using prices)
 have a888:=uAgZ q (by simpa only [q,shift76] using prices)
 have a966:=uml q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1030:=uAer q band
 have a1080:=uAAm q band
 have a1081:=uAet q band
 have a1082:=uAvc q band
 have a1099:=uvs q geo.tr.1
 have a1105:=uAve q band
 have a1118:=uCFv q band
 have a1119:=uCFw q band
 have a1120:=uCFx q band
 have a1121:=uCFy q band
 have a1122:=uCFz q band
 have a1123:=uCF0 q band
 have a1124:=uCF1 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5i (z:=q) a19 a28 a115 a118 a127 a130 a151 a152 (ui4 q gFee pos) (ugS q bad) a294 a302 a307 a320 a331 a348 a350 a361 a386
  ·exact uB5j (z:=q) a19 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugS q bad) a294 a302 a307 a320 a327 a348 a350 a361 a386
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5k (z:=q) a115 a122 a127 a331 (ujf q b.p13) a341 (uqA q b.hz) (guard77x9642 q gate.cross22) (uCEl q band) (BF8004 q geo.tr.2) (row68950 q band) a18 a1120 a1122 (BF9020 q band) a20 a28 a118 a130 a151 a152 (ui4 q gFee pos) (uf9 q bad) a293 a294 a298 a300 a302 a320 (ubz q pos) a330 a337 a348 a349 a361 a362 a393 a852 a853 a887 a888 a1118 a1119 a1080 a1081 a1120 a1099 a1011
  ·exact uB5l (z:=q) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9057 q band) (row68950 q band) a18 a393 (BF9048 q band) (BF9055 q band) (BF9050 q band) (BF9020 q band) a20 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (uf9 q bad) a293 a294 a298 a300 a302 a320 a327 a337 a341 a348 a349 a362 a852 a853 a887 a888 a1121 a1122 a1105 a1081 a1030
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5m (z:=q) (LF6242 q (by simpa only [q,shift76] using duo)) (atom12 q gate.cross3) a130 a28 a298 (BF9017 q gate.crossEven75) a13 (atom34 q bad) a115 a118 a127 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a345 a348 a350 a361 a427 a737
  ·exact uB5n (z:=q) a293 (LF6242 q (by simpa only [q,shift76] using duo)) (atom12 q gate.cross3) a28 a298 (BF9017 q gate.crossEven75) a13 (atom34 q bad) a115 a118 a127 a130 a134 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) a294 a300 a302 a320 a327 a337 a341 a345 a348 a350 a361 a427 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5o (z:=q) a341 (BF8048 q band) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9018 q band) a293 (u0O q band) (u2A q geo.tr.1) a18 a20 a28 a115 a118 a122 a127 a129 a130 a134 a139 a151 a152 (ui4 q gFee pos) (ugA q bad) a294 a298 a302 a320 (ubz q pos) a327 a330 a331 a337 a348 a361 a362 a393 a852 a853 a887 a888 a1082 a1080 a966 a1011
  ·exact uB5p (z:=q) a300 (boost77x241070 q (by simpa only [q,shift76] using prices)) (uAez q band) (uAFF q band) (uAvb q band) (BF8010 q band) (BF8011 q band) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9018 q band) (BF9020 q band) (BF9048 q band) (u0O q band) a18 a20 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugA q bad) a293 a294 a298 a302 a320 a327 a337 a341 a348 a361 a362 a393 a852 a853 a887 a888 a1082 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5q (z:=q) a122 (ujf q b.p13) a341 a966 (uCGA q band) (BF8010 q band) (atom140972 q gate.crossRear9) a134 a327 a330 a393 (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (u0O q band) a1011 (u2A q geo.tr.1) (uAvb q band) a1081 a737 a1080 (atom12 q gate.cross3) a130 a348 a349 a887 a13 a298 a293 a28 (BF8039 q band) (atom11 q gate.crossFour73) a115 a118 a127 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) (ugL q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a345 a362 a427 a852 a853 a888
  ·exact uB5r (z:=q) (uCGA q band) (BF8010 q band) (BF8011 q band) (BF8048 q band) (BF9039 q band) (span128x77 q band) (row68950 q band) (split145014 q gate.cross145014) (atom140972 q gate.crossRear9) a341 a393 (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (u0O q band) (uAvb q band) a1081 a737 a1080 (atom12 q gate.cross3) a348 a349 a887 a13 a298 a293 a28 (BF8039 q band) (atom11 q gate.crossFour73) a115 a118 a127 a130 a134 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) (ugL q bad) a294 a300 a302 a307 a320 a327 a337 a345 a362 a427 a852 a853 a888
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5s (z:=q) a28 a293 (BF8048 q band) (atom11130 q gate.crossEven73x77) a307 (LF6242 q (by simpa only [q,shift76] using duo)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) a13 a115 a118 a127 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) (ugK q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a345 a348 a350 a361 a427 a737
  ·exact uB5t (z:=q) a28 a349 a362 (uCEl q band) (atom11130 q gate.crossEven73x77) a293 a307 (LF6242 q (by simpa only [q,shift76] using duo)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) a13 a115 a118 a127 a130 a134 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) (ugK q bad) a294 a300 a302 a320 a327 a337 a341 a345 a348 a350 a361 a427 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5u (z:=q) (boost77x173492 q (by simpa only [q,shift76] using prices)) (LF6242 q (by simpa only [q,shift76] using duo)) (atom11130 q gate.crossEven73x77) a13 a115 a118 a127 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) (ugJ q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a345 a348 a350 a361 a427 a737
  ·exact uB5v (z:=q) a293 (boost77x173492 q (by simpa only [q,shift76] using prices)) (LF6242 q (by simpa only [q,shift76] using duo)) (atom11130 q gate.crossEven73x77) a13 a115 a118 a127 a130 a134 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) (ugJ q bad) a294 a300 a302 a320 a327 a337 a341 a345 a348 a350 a361 a427 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5w (z:=q) (atom9 q gate.crossPlus73) (ujf q b.p13) (uqA q b.hz) (u0O q band) (BF8048 q band) a293 a341 a1120 a18 a20 a28 a115 a118 a122 a127 a129 a130 a134 a139 a151 a152 (ui4 q gFee pos) (ugC q bad) a294 a298 a302 a320 (ubz q pos) a327 a330 a331 a337 a348 a361 a362 a852 a887 a888 a1123 a1080 a966 a1011
  ·exact uB5x (z:=q) (boost77x241070 q (by simpa only [q,shift76] using prices)) (uAFF q band) (u0O q band) (BF8048 q band) (BF208008 q band) a293 a341 a1030 a18 a20 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugC q bad) a294 a298 a302 a320 a327 a337 a348 a361 a362 a852 a887 a888 a1124 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5y (z:=q) a13 a28 a127 a130 a134 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a345 a348 a349 a427 a767 a852 a888
  ·exact uB5z (z:=q) a13 a28 a127 a130 a134 a140 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a345 a348 a349 a427 a767 a852 a888
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtj (z:=q) a19 a28 a115 a118 a127 a130 a134 a151 a152 (ui4 q gFee pos) (ugB q bad) a294 a298 a302 a320 a327 a337 a350 a361 a362 a767
  ·exact uBtk (z:=q) a19 a28 a127 a130 a134 a140 a151 a152 (ui5 q gFee neg) (ugB q bad) a294 a298 a302 a320 a327 a333 a337 a350 a361 a362 a767
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB50 (z:=q) a298 (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) a130 a330 a966 a1011 a1080 a307 a888 (LF5212 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) a18 a20 a28 a115 a118 a127 a151 a152 (ui4 q gFee pos) (ulDWide q b.n3 badx23) a294 a300 a302 a320 (ubz q pos) a331 a337 a348 a349 a562 a852
  ·exact uB51 (z:=q) (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) a298 a362 a293 (BF9048 q band) a307 a888 (LF5212 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) a18 a20 a28 a115 a118 a127 a130 a151 a152 (ui5 q gFee neg) (ulDWide q b.n3 badx23) a294 a300 a302 a320 a331 a337 a348 a349 a562 a852
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB52 (z:=q) a115 a118 a852 (ui6 q rfl) a13 a28 a127 a130 a134 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) (ugj q badL) a294 a302 a320 (ubz q pos) a327 a337 a345 a348 a349 a427 a737 a767 a888
  ·exact uB53 (z:=q) a122 (atom140972 q gate.crossRear9) a1099 (atom12 q gate.cross3) a852 (ui6 q rfl) a13 a28 a127 a130 a134 a140 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) (ugj q badL) a294 a302 a320 a327 a333 a337 a345 a348 a349 a427 a737 a767 a888
theorem uCYO {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d → 0≤d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 128 d C S74 → 0≤d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 128 d C → 0≤d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have env:(x 15-2*x 19)<512∨512<(x 15-2*x 19)∨joint≤64:=by
  rcases lt_trichotomy (x 15-2*x 19) 512 with h|h|h
  ·exact .inl h
  ·exact .inr (.inr ((band.envelope128 rfl).1 h))
  ·exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q fine128
 have a114:=urv q r.r2
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a275:=ury q ri
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a361:=give12 q duo
 have a362:=give13 q prices
 have a393:=give47 q prices
 have a652:=uCKl q duo
 have a767:=uATx q prices
 have a772:=uAx1 q duo
 have a815:=uAgF q duo
 have a852:=uAye q prices
 have a868:=uAAu q prices
 have a962:=uAFh q prices
 have a966:=uml q geo.tr.1
 have a969:=uAFF q band
 have a970:=u0O q band
 have a994:=uww q geo.tr.2
 have a1000:=uAep q band
 have a1014:=uATZ q geo.tr.1
 have a1021:=uAvR q band
 have a1022:=uCEr q band
 have a1023:=uCEs q band
 have a1024:=uCEt q band
 have a1025:=uCEu q env
 have a1026:=uAeq q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvK (z:=q) (uCGA q band) (BF8010 q band) (BF9018 q band) a125 a133 a327 (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a349 a350 a362 a28 (uAgZ q prices) a293 a341 a1022 a9 a10 a19 a115 a117 a126 a151 a152 (ui4 q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a337 a348 a361 a767 a868
  ·exact uBvL (z:=q) (boost77x241122 q prices) (uCGA q band) (uAvb q band) (BF8010 q band) (BF8011 q band) (BF8048 q band) (span128x77 q band) (BF9018 q band) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a349 a350 a362 a28 (uAgZ q prices) a293 a341 a1022 a9 a10 a19 a115 a117 a125 a126 a133 a151 a152 (ui5 q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a337 a348 a361 a767 a868
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvM (z:=q) a19 a28 a115 a118 a127 a130 a151 a152 (ui4 q gFee pos) (ugb q bad) a294 a297 a298 a307 a320 a331 a346 a349 a350 a362
  ·exact uBvN (z:=q) a19 a28 a115 a118 a127 a130 a133 a151 a152 (ui5 q gFee neg) (ugb q bad) a294 a297 a298 a304 a307 a320 a327 a346 a349 a350 a362
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvO (z:=q) (uwd q b.r2) (boost77x20603 q duo) (boost77x151234 q duo) (boost77x153823 q duo) (boost77x161408 q duo) (boost77x161494 q duo) (boost77x241197 q duo) (atom790115 q bad.1) (BF8010 q band) (boost77x28542 q duo) (boost77x29010 q duo) (LF6037 q duo) a994 a1014 (BF9003 q geo.tr.2) (BF9039 q band) (BF9057 q band) (BF9020 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl (LF6172 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d => exact (Or.inr (Or.inl (LF6036 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z => exact (Or.inr (Or.inr (LF6173 q J75 jf75 jp75)))) (u3s q boostT) (uoP q b.r1) (uCL3 q prices) (uiy q b.r0) a327 a341 a1025 (BF8004 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF5179j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5180j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5181j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5182j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF5183j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5184j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5185j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF5186j q J75 jf75 jp75),(LF5187j q J75 jf75 jp75)⟩))) a19 a20 a28 a114 a115 a118 a122 a127 a130 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) a275 a293 a294 a297 a298 a302 a307 a320 (ubz q pos) a330 a331 a332 a337 a346 a348 a349 a350 a361 a362 a393 a652 a767 a772 a815 a852 a962 a1021 a1022 a1000 a970 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBvP (z:=q) (uwd q b.r2) (boost77x151234 q duo) (boost77x161494 q duo) (boost77x241070 q prices) (boost77x241197 q duo) (atom790117 q mv.bn geo.degrees.n0 geo.degrees.n1 geo.degrees.n3 bad) (BF208008 q band) (bandU791354 q band) (BF9020 q band) (BF9050 q band) (boost77x161408 q duo) (boost77x20603 q duo) (boost77x28542 q duo) (boost77x29010 q duo) (u2A q geo.tr.1) (uAvb q band) (LF6037 q duo) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl (LF6172 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d => exact (Or.inr (Or.inl (LF6036 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z => exact (Or.inr (Or.inr (LF6173 q J75 jf75 jp75)))) (u3s q boostT) a331 (uiy q b.r0) (uCL3 q prices) (uCLx q prices) a966 a970 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF5179j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5180j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5181j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5182j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF5183j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5184j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5185j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF5186j q J75 jf75 jp75),(LF5187j q J75 jf75 jp75)⟩))) a19 a28 a115 a118 a122 a127 a130 a133 a138 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) a293 a294 a297 a298 a302 a304 a307 a320 a327 a330 a337 a341 a346 a348 a349 a350 a361 a362 a393 a652 a767 a772 a815 a852 a962 a1023 a1024 a1025 a969 a1026 a1014 a994 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·obtain ⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have shape:=c128 rfl
    have jetE:JB+2*cash≤8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
    have gCash:4*sr+21*cash≤21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have mCash:2*mix+5*cash≤28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine128:=band.fine (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a17:=atom17 q failB
    have a28:=atom28 q fine128
    have a114:=urv q r.r2
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a121:=uz4 q r.r5
    have a122:=ug9 q b.p12
    have a125:=ud8 q r.r0
    have a126:=uen q r.r4
    have a130:=ueR q b.p17
    have a133:=ueE q r.r6
    have a150:=uApQ q cashmin
    have a151:=umS q cut
    have a152:=uoQ q mn
    have a275:=ury q ri
    have a282:=uApT q jetE
    have a285:=uft q boost0
    have a286:=u3s q boostT
    have a287:=uBUC q cashlo
    have a293:=uej q band.cc
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a303:=uiE q gn
    have a305:=ufd q r.ha
    have a306:=ug3 q jn
    have a311:=umJ q ln
    have a312:=uge q lm
    have a313:=ufe q r.sn
    have a320:=udX q b.p9
    have a327:=udY q b.p16
    have a330:=uiN q b.p16
    have a331:=ud3 q b.p8
    have a332:=ujf q b.p13
    have a337:=ueI q band.xx
    have a341:=ueC q b.p14
    have a348:=udh q b.n0
    have a349:=ueh q b.n1
    have a350:=udt q b.n3
    have a361:=give12 q duo
    have a362:=give13 q prices
    have a665:=uCKp q jetPay
    have a673:=uCKw q jetPay
    have a677:=uCKx q jetPay
    have a683:=uCK0 q jetPay
    have a772:=uAx1 q duo
    have a815:=uAgF q duo
    have a888:=uAgZ q prices
    have a962:=uAFh q prices
    have a1001:=uqG q geo.tr.1
    have a1029:=uAvS q band
    have a1030:=uAer q band
    have a1031:=uAvT q shape
    have a1034:=uCEz q band
    have a1035:=uCE0 q band
    have a1036:=uCE1 q
    have a1037:=uCE2 q shape
    have a1038:=uCE3 q band
    have a1039:=uCE4 q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBvU (z:=q) a133 a327 (boost77x153243 q duo) (boost77x155479 q jetPay) (boost77x160714 q jetPay) (lift78x231962 q jetPay) (boost77x241070 q prices) (boost77x241121 q prices) (boost77x241197 q duo) (boost77x241215 q jetPay) (atom792429 q failB) (atom792431 q failB) (uCEf q band) (row68950 q band) (gridBand791120 q band) (bandU791334 q band) (bandU791339 q band) (bandU791349 q band) (bandU791354 q band) (cut128x792839 q band) (rect79x793404 q band) (lift78x191214 q jetPay) (lift78x192214 q jetPay) (boost77x152936 q duo) (boost77x153823 q duo) (boost77x157390 q duo) (atom180591 q failB) (atom180607 q failB) (atom180627 q failB) (uk5 q r.r7) a287 (BF9002 q geo.tr.1) a28 (uf5 q r.tn) (boost77x20603 q duo) (boost77x20608 q duo) (boost77x20613 q jetPay) (boost77x20615 q jetPay) (boost77x28542 q duo) (boost77x29018 q jetPay) (boost77x29112 q jetPay) (boost77x161408 q duo) (boost77x161494 q duo) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8010 q band) (BF8037 q band) (LF6175i q jetPay) (LF6037 q duo) (atom4817 q failB) (atom4818 q bad8) a1001 (uATZ q geo.tr.1) (uCEu q env) (BF9003 q geo.tr.2) (BF9058 q band) (BF9039 q band) (LF5222 q jetPay) (LF5223 q jetPay) (udr q b.p10) a1001 (uATZ q geo.tr.1) (BF8004 q geo.tr.2) (BF8048 q band) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a114 a115 a117 a121 a122 a125 a126 a130 a150 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) a275 a282 a285 a286 (uAZp q mCash pos) (uAZq q gCash pos) a293 a294 a295 a296 a303 a305 a306 a311 a312 a313 a320 (ubz q pos) a330 a331 a332 a337 a341 a348 a349 a350 a361 a362 a665 a673 a677 a683 a772 a815 a888 a962 a1034 a1035 a1029 a1030 a1036 a1001 a1037
    ·exact uBvV (z:=q) (atom1 q bad1) (atom13 q gate.crossEven73) (uADq q r.hb) (ueo q b.p11) (uwd q b.r2) (uiy q b.r0) (uoP q b.r1) (uiz q b.r3) (udy q r.un) (ujs q r.ixn) (uqA q b.hz) a665 (boost77x153823 q duo) (boost77x157390 q duo) (lift78x191214 q jetPay) (lift78x192214 q jetPay) (boost77x241069 q prices) (boost77x241070 q prices) (boost77x241120 q prices) (boost77x241121 q prices) (boost77x241125 q prices) (boost77x241128 q prices) (boost77x241197 q duo) (boost77x241215 q jetPay) (boost77x241237 q prices) (boost77x241239 q prices) (atom791729 q failB) (atom792419 q failB) (atom792422 q failB) (atom792426 q failB) (atom792429 q failB) (atom792431 q failB) (BF9057 q band) (span128x77 q band) (bandU791329 q band) (bandU791334 q band) (bandU791339 q band) (bandU791349 q band) (bandU791354 q band) (zero792159 q band) (cut128x792629 q band) (cut128x792839 q band) (rect79x793404 q band) (hasse794304 q (rebate.2.2 rfl) neg) (rect79x794504 q band) (deep794564 q (rebate.2.1.2 rfl rfl neg)) (lift78x231961 q jetPay) (lift78x231962 q jetPay) (uADr q r.r1) a332 (boost77x161408 q duo) (boost77x161494 q duo) (atom180591 q failB) (atom180607 q failB) (atom180627 q failB) a130 a330 (uhS q b.p13) (boost77x20603 q duo) (boost77x20608 q duo) (boost77x20613 q jetPay) (boost77x20615 q jetPay) (boost77x28542 q duo) (boost77x29018 q jetPay) (boost77x29112 q jetPay) (boost77x155479 q jetPay) (boost77x160714 q jetPay) (uAAn q geo.tr.2) (u2A q geo.tr.1) (uAeu q geo.tr.1) (uAve q band) (BF8010 q band) (BF8020 q mv.roof.sh) (BF9039 q band) (atom4817 q failB) (atom4818 q bad8) (udr q b.p10) (umJ q ln) (LF6037 q duo) (LF6175i q jetPay) (uf5 q r.tn) a349 a331 (LF5223 q jetPay) (LF5222 q jetPay) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) a350 (uATx q prices) (uCEu q env) a1029 (BF8048 q band) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a28 a115 a117 a125 a126 a133 a150 a151 a152 (uz5 q mFee neg) (ui5 q gFee neg) a282 a285 a286 a287 (uBUD q mCash neg) (uApU q gCash neg) a293 a294 a295 a296 a303 a305 a306 a312 a313 a320 a327 a337 a348 a361 a362 a673 a677 a683 a772 a815 a888 a962 a1038 a1039 a1031
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have shape:=c128 rfl
    have jetD:JB+cash≤4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    have gCash:4*sr+21*cash≤21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have mCash:2*mix+5*cash≤28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine128:=band.fine (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a17:=atom17 q failB
    have a28:=atom28 q fine128
    have a114:=urv q r.r2
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a118:=udr q b.p10
    have a121:=uz4 q r.r5
    have a122:=ug9 q b.p12
    have a125:=ud8 q r.r0
    have a126:=uen q r.r4
    have a130:=ueR q b.p17
    have a133:=ueE q r.r6
    have a138:=uk5 q r.r7
    have a150:=uApQ q cashmin
    have a151:=umS q cut
    have a152:=uoQ q mn
    have a281:=uApS q jetD
    have a286:=u3s q boostT
    have a293:=uej q band.cc
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a303:=uiE q gn
    have a305:=ufd q r.ha
    have a306:=ug3 q jn
    have a311:=umJ q ln
    have a312:=uge q lm
    have a313:=ufe q r.sn
    have a320:=udX q b.p9
    have a327:=udY q b.p16
    have a330:=uiN q b.p16
    have a331:=ud3 q b.p8
    have a332:=ujf q b.p13
    have a337:=ueI q band.xx
    have a341:=ueC q b.p14
    have a350:=udt q b.n3
    have a361:=give12 q duo
    have a654:=uCKm q jetPay
    have a663:=uCKo q jetPay
    have a687:=uCK4 q jetPay
    have a767:=uATx q prices
    have a962:=uAFh q prices
    have a1001:=uqG q geo.tr.1
    have a1027:=uCEv q band
    have a1028:=uCEw q band
    have a1029:=uAvS q band
    have a1030:=uAer q band
    have a1031:=uAvT q shape
    have a1032:=uCEx q band
    have a1033:=uCEy q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBvS (z:=q) (boost77x20598 q jetPay) (boost77x20599 q jetPay) (boost77x241121 q prices) (boost77x241197 q duo) (atom791729 q failB) (atom792426 q failB) (atom792429 q failB) (atom792431 q failB) (bandU791349 q band) (bandU791354 q band) (boost77x151234 q duo) (boost77x153823 q duo) (boost77x161494 q duo) (atom180627 q failB) (lift78x181213 q jetPay) (lift78x187213 q jetPay) (atom180591 q failB) (atom180607 q failB) (boost77x161408 q duo) (BF9002 q geo.tr.1) (boost77x20608 q duo) (boost77x28542 q duo) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8037 q band) (uft q boost0) (LF6036i q jetPay) (LF6037 q duo) (atom4817 q failB) (atom4818 q bad8) (LF6038i q jetPay) (uml q geo.tr.1) a1001 (uATZ q geo.tr.1) (uCEu q env) (BF9003 q geo.tr.2) (BF9039 q band) (BF9020 q band) (udh q b.n0) (ueh q b.n1) (LF5183 q jetPay) (LF5185 q jetPay) (LF5188 q jetPay) (give13 q prices) (uf5 q r.tn) a767 (LF5184 q jetPay) a133 a1001 (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a28 a114 a115 a117 a118 a121 a122 a125 a126 a130 a138 a150 a151 a152 (u1g q mFee pos) (ui4 q gFee pos) a281 a286 (uAZp q mCash pos) (uAZq q gCash pos) a293 a294 a295 a296 a303 a305 a306 a311 a312 a313 a320 (ubz q pos) a327 a330 a331 a332 a337 a341 a350 a361 a654 a663 a687 a962 a1027 a1028 a1029 a1030 a1001 a1031
    ·exact uBvT (z:=q) (ueo q b.p11) a138 (uBUD q mCash neg) (uApU q gCash neg) (ujs q r.ixn) (atom4820 q bad10) (atom180567 q failB) (boost77x241121 q prices) (boost77x241197 q duo) (atom791719 q failB) (atom791729 q failB) (atom792419 q failB) (atom792422 q failB) (atom792426 q failB) (atom792429 q failB) (atom792431 q failB) (span128x77 q band) (bandU791339 q band) (bandU791349 q band) (bandU791354 q band) (zero792159 q band) (cut128x792629 q band) (cut128x792829 q band) (cut128x792839 q band) (uiy q b.r0) a331 (atom180591 q failB) (atom180607 q failB) (atom180627 q failB) (lift78x181213 q jetPay) (lift78x187213 q jetPay) a130 (uiz q b.r3) a152 (uft q boost0) (uhS q b.p13) (boost77x20598 q jetPay) (boost77x20599 q jetPay) (boost77x20608 q duo) (boost77x28542 q duo) (boost77x151234 q duo) (boost77x152936 q duo) (boost77x153243 q duo) (boost77x153823 q duo) (boost77x157390 q duo) (boost77x161408 q duo) (boost77x161494 q duo) (u0O q band) (uAAn q geo.tr.2) a1031 (uAvb q band) (uAAm q band) (uAeu q geo.tr.1) (BF8010 q band) (BF8011 q band) (BF8048 q band) (BF9039 q band) (BF9057 q band) (atom4817 q failB) (atom4818 q bad8) (LF6036i q jetPay) (LF6037 q duo) (umJ q ln) (uf5 q r.tn) (LF6038i q jetPay) (atom4819 q bad9) a118 (udh q b.n0) (ueh q b.n1) (LF5183 q jetPay) (LF5185 q jetPay) (uCEu q env) (BF8036 q band) (atom0 q bad5) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a28 a115 a117 a125 a126 a133 a150 a151 (uz5 q mFee neg) (ui5 q gFee neg) a281 a286 a293 a294 a295 a296 a303 a305 a306 a312 a313 a320 a327 a337 a341 a350 a361 a654 a687 a767 a962 a1032 a1033
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a17:=atom17 q failB
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a118:=udr q b.p10
    have a125:=ud8 q r.r0
    have a133:=ueE q r.r6
    have a151:=umS q cut
    have a293:=uej q band.cc
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a306:=ug3 q jn
    have a307:=ueb q band.cap
    have a311:=umJ q ln
    have a320:=udX q b.p9
    have a327:=udY q b.p16
    have a331:=ud3 q b.p8
    have a337:=ueI q band.xx
    have a348:=udh q b.n0
    have a349:=ueh q b.n1
    have a362:=give13 q prices
    have a668:=uCKr q jetPay
    have a722:=uCLL q jetPay
    have a729:=uCLP q jetPay
    have a767:=uATx q prices
    have a815:=uAgF q duo
    have a868:=uAAu q prices
    have a888:=uAgZ q prices
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBvW (z:=q) (uz4 q r.r5) (ug9 q b.p12) (uen q r.r4) (atom28 q fine128) a294 (uiN q b.p16) (ujf q b.p13) (give12 q duo) (uge q lm) (uiE q gn) (atom7 q bad7) jf75 (LF5225 q jetPay) a133 (ufd q r.ha) (ufe q r.sn) a327 (uqG q geo.tr.1) (atom6 q bad6) a17 a115 a117 a118 a125 a151 (ui4 q gFee pos) a293 a295 a296 a306 a307 a311 a320 a331 a337 a348 a349 a362 a668 a729 a767 a868 a888
    ·exact uBvX (z:=q) (ufd q r.ha) (ufe q r.sn) (uz4 q r.r5) (ug9 q b.p12) a151 (uiN q b.p16) (ujf q b.p13) (give12 q duo) (uiE q gn) (uml q geo.tr.1) (uen q r.r4) (atom28 q fine128) a307 (ueC q b.p14) (udt q b.n3) (uAx1 q duo) (uAFh q prices) (uge q lm) (atom2 q bad3) (atom7 q bad7) jf75 (LF5225 q jetPay) (atom3 q bad4) (atom6 q bad6) a17 a115 a117 a118 a125 a133 (uz5 q mFee neg) (ui5 q gFee neg) a293 a294 a295 a296 a306 a311 a320 a327 a331 a337 a348 a349 a362 a668 a722 a767 a815 a888
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a28:=atom28 q fine128
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a361:=give12 q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvQ (z:=q) a17 a19 a28 a115 a117 a118 a125 a126 a133 a151 a152 (ui4 q gFee pos) (ugM q bad) a284 a285 a294 a299 a302 a303 a307 a312 a320 a327 a348 a350 a361
   ·exact uBvR (z:=q) a17 a19 a28 a115 a117 a125 a126 a133 a151 a152 (ui5 q gFee neg) (ugM q bad) a284 a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a348 a350 a361
theorem uDfc {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d → 0≤d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 128 d C S74 → 0≤d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q fine128
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a367:=give18 q (by simpa only [q,shift76] using duo)
 have a386:=give40 q (by simpa only [q,shift76] using prices)
 have a393:=give47 q (by simpa only [q,shift76] using prices)
 have a486:=uCI0 q (by simpa only [q,shift76] using duo) rfl (by norm_num [q])
 have a535:=uCJZ q (by simpa only [q,shift76] using duo) rfl
 have a557:=uCJo q (by simpa only [q,shift76] using duo) rfl
 have a564:=uCJt q (by simpa only [q,shift76] using spduo) rfl
 have a730:=uATt q (by simpa only [q,shift76] using duo)
 have a737:=uAf5 q (by simpa only [q,shift76] using prices)
 have a868:=uAAu q (by simpa only [q,shift76] using prices)
 have a1001:=uqG q geo.tr.1
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1080:=uAAm q band
 have a1116:=uAvg q band
 have a1125:=uCF2 q band
 have a1126:=uCF3 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB54 (z:=q) a19 a28 a115 a118 a127 a130 a151 a152 (ui4 q gFee pos) (ugS q bad) a294 a302 a307 a320 a331 a348 a350 a367 a386
  ·exact uB55 (z:=q) a19 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugS q bad) a294 a302 a307 a320 a327 a348 a350 a367 a386
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB56 (z:=q) (u0O q band) a18 a298 a331 (BF9018 q band) (BF9020 q band) a9 a20 a28 a118 a122 a127 a130 a134 a139 a151 a152 (ui4 q gFee pos) (uf9 q bad) a293 a294 a300 a302 a320 (ubz q pos) a327 a330 a337 a346 a348 a349 a367 a393 a535 a557 a730 a1116 a1080 a1010 a1011
  ·exact uB57 (z:=q) (u0O q band) (uAAn q geo.tr.2) a1011 (u2A q geo.tr.1) (uCEm q band) a18 a298 a341 (uAye q (by simpa only [q,shift76] using prices)) a330 a122 a139 a333 a140 a1001 a1010 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9048 q band) (BF9038 q band) (BF9049 q band) (BF9018 q band) (BF9020 q band) a9 a20 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (uf9 q bad) a293 a294 a300 a302 a320 a327 a337 a346 a348 a349 a367 a393 a535 a557 a730 a1125 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB58 (z:=q) (atom12 q gate.cross3) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6105 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) a13 (atom34 q bad) a115 a118 a127 a151 a152 (ui4 q gFee pos) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a367 a737
  ·exact uB59 (z:=q) (atom12 q gate.cross3) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6105 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) a13 (atom34 q bad) a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a367 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6A (z:=q) a293 a300 a349 (u0O q band) (BF8048 q band) a9 a18 a28 a115 a118 a122 a127 a129 a130 a134 a139 a151 a152 (ui4 q gFee pos) (ugA q bad) a294 a298 a302 a320 (ubz q pos) a327 a330 a331 a337 a346 a348 a367 a393 a535 a557 a730 a1126 a1080 a1001 a1011
  ·exact uB6B (z:=q) a300 a349 (uAez q band) (uAFF q band) (u0O q band) (BF8048 q band) a9 a18 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugA q bad) a293 a294 a298 a302 a320 a327 a337 a341 a346 a348 a367 a393 a535 a557 a730 a1126 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6C (z:=q) a139 a1001 (BF8048 q band) (BF9039 q band) a737 (atom140972 q gate.crossRear9) a122 a134 a327 a330 (ujf q b.p13) (give13 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (u0O q band) a1011 (u2A q geo.tr.1) (uAvb q band) (uAet q band) (uAve q band) a1080 (atom12 q gate.cross3) a28 a349 (uAye q (by simpa only [q,shift76] using prices)) a293 a341 a346 a557 a130 a1126 (atom11 q gate.crossFour73) a13 a115 a118 a127 a151 a152 (ui4 q gFee pos) (ugL q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a345 a348 a367 a486 a535 a730
  ·exact uB6D (z:=q) (uAez q band) (u0O q band) (uAvb q band) (BF8048 q band) a737 (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (uCEl q band) (uAve q band) a1080 (atom12 q gate.cross3) a28 a349 (uAye q (by simpa only [q,shift76] using prices)) a293 a341 a346 a557 a1126 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugL q bad) a294 a300 a302 a320 a327 a337 a345 a348 a367 a486 a535 a730
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6E (z:=q) (uCEl q band) a134 a293 a327 a346 a349 a557 (uCL3 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a130 a298 (BF9017 q gate.crossEven75) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6105 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) (LF5213 q (by simpa only [q,shift76] using prices)) a28 a730 (BF8034 q band) a13 a115 a118 a127 a151 a152 (ui4 q gFee pos) (ugK q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a367 a737
  ·exact uB6F (z:=q) (atom11130 q gate.crossEven73x77) (uCEl q band) (atom12 q gate.cross3) a298 a331 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6105 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) (LF5213 q (by simpa only [q,shift76] using prices)) a28 a730 (BF8034 q band) a13 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugK q bad) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a367 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6G (z:=q) a28 (uCEl q band) (atom11130 q gate.crossEven73x77) (boost77x173492 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom12 q gate.cross3) a298 a730 (BF9017 q gate.crossEven75) a13 a115 a118 a127 a151 a152 (ui4 q gFee pos) (ugJ q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a367 a737
  ·exact uB6H (z:=q) a346 a557 (payJC435474 q (by simpa only [q,shift76] using prices))  a28 a293 (atom11130 q gate.crossEven73x77) (uCEl q band) (BF18176 q gate.crossEven75x77) (atom12 q gate.cross3) a298 a730 (BF9017 q gate.crossEven75) a13 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugJ q bad) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a367 a737
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6I (z:=q) a293 (u0O q band) a9 a18 a20 a28 a115 a118 a122 a127 a129 a130 a134 a139 a151 a152 (ui4 q gFee pos) (ugC q bad) a294 a298 a302 a320 (ubz q pos) a327 a330 a331 a337 a346 a348 a367 a535 a557 a730 a1126 a1080 a1001 a1011
  ·exact uB6J (z:=q) (uCGA q band) (u0O q band) (BF8048 q band) a9 a18 a20 a28 a115 a118 a127 a130 a134 a151 a152 (ui5 q gFee neg) (ugC q bad) a293 a294 a298 a302 a320 a327 a337 a341 a346 a348 a367 a535 a557 a730 a1126 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6K (z:=q) a307 a346 a557 a737 (uATx q (by simpa only [q,shift76] using prices)) a13 a28 a127 a130 a134 a151 a152 (ui4 q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a345 a348 a350 a486 a535 a730 a868
  ·exact uB6L (z:=q) a127 a134 a307 a346 a557 (uATx q (by simpa only [q,shift76] using prices)) a13 a28 a130 a140 a151 a152 (ui5 q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a345 a348 a350 a486 a535 a730 a737 a868
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtm (z:=q) a115 a118 a298 a320 (uATx q (by simpa only [q,shift76] using prices)) a10 a19 a28 a127 a130 a134 a151 a152 (ui4 q gFee pos) (ugB q bad) a294 a302 (ubz q pos) a327 a337 a346 a347 a348 a349 a350 a535 a730
  ·exact uBtn (z:=q) a298 a320 (uATx q (by simpa only [q,shift76] using prices)) a10 a19 a28 a127 a130 a134 a140 a151 a152 (ui5 q gFee neg) (ugB q bad) a294 a302 a327 a333 a337 a346 a347 a348 a349 a350 a535 a730
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6M (z:=q) a298 (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) a122 a330 (ujf q b.p13) a130 a1001 a1080 a18 a28 a730 (uAye q (by simpa only [q,shift76] using prices)) (LF5212 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) a9 a20 a115 a118 a127 a151 a152 (ui4 q gFee pos) (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a346 a348 a349 a557 a564
  ·exact uB6N (z:=q) (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) a298 a367 a293 (BF9048 q band) a18 a28 a730 (uAye q (by simpa only [q,shift76] using prices)) (LF5212 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) a9 a20 a115 a118 a127 a130 a151 a152 (ui5 q gFee neg) (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) a294 a300 a302 a307 a320 a331 a337 a346 a348 a349 a557 a564
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6O (z:=q) a307 a13 a28 a127 a130 a134 a151 a152 (ui4 q gFee pos) (ugj q badL) a294 a300 a302 a320 (ubz q pos) a327 a337 a345 a348 a349 a486 a730 a737
  ·exact uB6P (z:=q) a122 a127 a134 (atom140972 q gate.crossRear9) a1010 (atom12 q gate.cross3) a307 (uATx q (by simpa only [q,shift76] using prices)) (uAye q (by simpa only [q,shift76] using prices)) (uAgZ q (by simpa only [q,shift76] using prices)) a13 a28 a130 a140 a151 a152 (ui5 q gFee neg) (ugj q badL) a294 a300 a302 a320 a327 a333 a337 a345 a348 a349 a486 a730 a737 a868
theorem uCYP {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d → 0≤d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 128 d C S74 → 0≤d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 128 d C → 0≤d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a28:=atom28 q fine128
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a367:=give18 q duo
 have a379:=give33 q duo
 have a674:=uAxN q duo
 have a689:=uAxU q duo
 have a730:=uATt q duo
 have a812:=uAyK q duo
 have a868:=uAAu q prices
 have a962:=uAFh q prices
 have a966:=uml q geo.tr.1
 have a969:=uAFF q band
 have a970:=u0O q band
 have a986:=u4T q geo.tr.1
 have a994:=uww q geo.tr.2
 have a1000:=uAep q band
 have a1021:=uAvR q band
 have a1026:=uAeq q band
 have a1040:=uAvU q band
 have a1041:=uCE5 q band
 have a1042:=uCE6 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvY (z:=q) a367 (uCGA q band) (BF8010 q band) (uAgZ q prices) (BF9018 q band) a125 a133 a327 a346 (uCJo q duo rfl) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a349 a350 (give13 q prices) (uATx q prices) a293 a341 a1041 a9 a10 a19 a28 a115 a117 a126 a151 a152 (ui4 q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a337 a348 a730 a868
  ·exact uBvZ (z:=q) a367 (uCGA q band) (uAvb q band) (BF8011 q band) (BF8048 q band) (span128x77 q band) (BF208008 q band) (uAgZ q prices) (BF9018 q band) a346 (uCJo q duo rfl) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a349 a350 (give13 q prices) (uATx q prices) a293 a341 a1041 a9 a10 a19 a28 a115 a117 a125 a126 a133 a151 a152 (ui5 q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a337 a348 a730 a868
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBva (z:=q) a19 a115 a118 a127 a130 a151 a152 (ui4 q gFee pos) (ugb q bad) a294 a298 a302 a307 a320 a331 a337 a349 a350 a730
  ·exact uBvb (z:=q) a19 a115 a118 a127 a130 a133 a151 a152 (ui5 q gFee neg) (ugb q bad) a294 a298 a302 a304 a307 a320 a327 a337 a349 a350 a730
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvc (z:=q) a348 (uqA q b.hz) (u3s q boostT) (uCJo q duo rfl) (uiy q b.r0) a327 (uCL3 q prices) (give13 q prices) (urv q mv.roof.ldeg) a966 (BF9003 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 jp75),(LF6105 q J75 jf75 jp75)⟩)) a19 a28 a115 a118 a122 a127 a130 a151 a152 (ui4 q gFee pos) a293 a294 a297 a298 a302 a307 a320 (ubz q pos) a330 a331 a332 a337 a346 a349 a350 a367 a379 a674 a689 a730 a812 a962 a1040 a1041 a1000 a970 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBvd (z:=q) (rate78i8x148840 q duo) a331 (uqA q b.hz) a348 (u3s q boostT) (uCJo q duo rfl) (give47 q prices) (uATx q prices) (uAye q prices) (uCL3 q prices) a330 a966 a970 (BF9038 q band) (BF9039 q band) (BF9020 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 jp75),(LF6105 q J75 jf75 jp75)⟩)) (uiy q b.r0) (give13 q prices) (BF8036 q band) a19 a28 a115 a118 a122 a127 a130 a133 a138 a151 a152 (ui5 q gFee neg) a293 a294 a297 a298 a302 a304 a307 a320 a327 a337 a341 a346 a349 a350 a367 a379 a674 a689 a730 a812 a962 a1021 a1042 a969 a1026 a986 a994 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a367:=give18 q duo
   have a379:=give33 q duo
   have a674:=uAxN q duo
   have a689:=uAxU q duo
   have a730:=uATt q duo
   have a812:=uAyK q duo
   have a879:=uAyp q duo
   have a962:=uAFh q prices
   have a1043:=uCE7 q band
   have a1044:=uCE8 q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBve (z:=q) (uk5 q r.r7) (uf5 q r.tn) (atom180591 q failB) (atom180607 q failB) (atom180627 q failB) (ugu q r.ht) (rate78i8x148840 q duo)  (uz4 q r.r5) (u3s q boostT) (uiE q gn) (umJ q ln) (ug5 q rfl) (uCJo q duo rfl) (uATx q prices) (atom4817 q failB) (usA q geo.tr.2) (u2A q geo.tr.1) (uCEm q band) (uCEs q band) (uAve q band) (BF8048 q band) (udt q b.n3) (atom2 q bad3) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) a367 (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (ufd q r.ha) (ufe q r.sn) (uqA q b.hz) (atom7 q bad7) a133 a327 (give13 q prices) (ueC q b.p14) (uml q geo.tr.1) (u0O q band) (BF9002 q geo.tr.1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 jp75),(LF6105 q J75 jf75 jp75)⟩)) (uAFF q band) (u0O q band) (uAvR q band) (uCE6 q band) (BF8036 q band) (atom3 q bad4) (atom6 q bad6) a17 a115 a117 a118 a125 a126 a151 a152 (ui4 q gFee pos) a285 a293 a294 a295 a296 a306 a312 a320 (ubz q pos) a331 a337 a348 a349 a379 a674 a689 a730 a812 a879 a962 a1043
   ·exact uBvf (z:=q) (rate78i8x148840 q duo) (atom180567 q failB) (atom180591 q failB) (uf5 q r.tn) (payJC401262 q prices) (atom4817 q failB) (udt q b.n3) (atom2 q bad3) (ugu q r.ht) (ufd q r.ha) (ufe q r.sn) a349 (uiE q gn) (atom7 q bad7) (uqA q b.hz) (ug5 q rfl) (uCJo q duo rfl) (ueC q b.p14) (u0O q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 jp75),(LF6105 q J75 jf75 jp75)⟩)) (give13 q prices) (u0O q band) (uAvR q band) (BF8037 q band) (atom3 q bad4) (atom6 q bad6) a17 a115 a117 a118 a125 a126 a133 a151 a152 (ui5 q gFee neg) a285 a293 a294 a295 a296 a306 a307 a312 a320 a327 a331 a337 a348 a367 a379 a674 a689 a730 a812 a879 a962 a1044
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a367:=give18 q duo
   have a730:=uATt q duo
   have a879:=uAyp q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvg (z:=q) a17 a19 a43 a115 a117 a125 a126 a133 a151 a152 (ui4 q gFee pos) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a348 a367 a730 a879
   ·exact uBvh (z:=q) a17 a19 a43 a115 a117 a125 a126 a133 a151 a152 (ui5 q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a348 a367 a730 a879
theorem uDfd {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 16 d C S74 → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a132:=uuD q mn
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a147:=uARm q mFee
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a456:=uCIk q (by simpa only [q,shift76] using duo)
 have a623:=uCKa q (by simpa only [q,shift76] using duo) rfl
 have a834:=uAT0 q (by simpa only [q,shift76] using duo)
 have a848:=uAT2 q (by simpa only [q,shift76] using duo)
 have a932:=uAgq q (by simpa only [q,shift76] using duo)
 have a1045:=uAvV q band
 have a1127:=uCF4 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6Q (z:=q) a19 a115 a118 a127 a130 a131 a132 a147 (ujJ q gFee pos) (ugS q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a348 a350 a456 a834 a848 a932 a1045
  ·exact uB6R (z:=q) a19 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugS q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a341 a348 a350 a456 a834 a848 a932 a1045
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6S (z:=q) (atom18 q gate.short63) a132 a298 a456 a932 (BF9053 q band) (uqA q b.hz) (LF6011 q (by simpa only [q,shift76] using duo)) (guard77x9642 q gate.cross22) a9 a20 a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) (uf9 q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a348 a349 a623 a848
  ·exact uB6T (z:=q) (atom18 q gate.short63) a298 a341 a456 a932 (BF9053 q band) (uqA q b.hz) (LF6011 q (by simpa only [q,shift76] using duo)) (guard77x9642 q gate.cross22) a9 a20 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (uf9 q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a348 a349 a623 a848
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6U (z:=q) a12 (atom34 q bad) a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) a293 a294 a298 a302 a307 a320 a331 a337 a346 a348 a350 a623 a848 a932
  ·exact uB6V (z:=q) a12 (atom34 q bad) a115 a118 a127 a130 a131 a147 (ujK q gFee neg) a293 a294 a302 a307 a320 a331 a337 a346 a348 a350 a456 a623 a848 a932
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6W (z:=q) a19 a20 a115 a118 a127 a130 a131 a132 a147 (ujJ q gFee pos) (ugA q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a348 a350 a456 a834 a848 a932 a1127
  ·exact uB6X (z:=q) a19 a20 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugA q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a341 a348 a350 a456 a834 a848 a932 a1045
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6Y (z:=q) a11 a19 a132 a298 a349 a456 (LF6011 q (by simpa only [q,shift76] using duo)) (atom140972 q gate.crossRear9) (BF9053 q band) (uqA q b.hz) (guard77x9642 q gate.cross22) a9 a20 a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) (ugL q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a348 a623 a848 a932
  ·exact uB6Z (z:=q) a11 a19 a298 a341 a349 a456 (LF6011 q (by simpa only [q,shift76] using duo)) (atom140972 q gate.crossRear9) (BF9053 q band) (uqA q b.hz) (guard77x9642 q gate.cross22) a9 a20 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugL q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a348 a623 a848 a932
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6a (z:=q) a12 a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) (ugK q bad) a293 a294 a302 a307 a320 a331 a337 a346 a348 a350 a456 a623 a848 a932
  ·exact uB6b (z:=q) a12 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugK q bad) a293 a294 a302 a307 a320 a331 a337 a346 a348 a350 a456 a623 a848 a932
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6c (z:=q) a10 a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) (ugJ q bad) a293 a294 a298 a302 a307 a320 a331 a337 a346 a348 a350 a623 a848 a932
  ·exact uB6d (z:=q) a10 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugJ q bad) a293 a294 a298 a302 a307 a320 a331 a337 a346 a348 a350 a623 a848 a932
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6e (z:=q) a19 a115 a118 a127 a130 a131 a132 a147 (ujJ q gFee pos) (ugC q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a348 a350 a456 a834 a848 a932 a1045
  ·exact uB6f (z:=q) a19 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugC q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a341 a348 a350 a456 a834 a848 a932 a1045
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6g (z:=q) a9 (atom11 q gate.crossFour73) a115 a118 a127 a130 a131 a132 a134 a147 (ujJ q gFee pos) (ugE q bad) a294 a298 a302 a307 a320 a327 a337 a346 a348 a623 a848 a932
  ·exact uB6h (z:=q) a9 (atom11 q gate.crossFour73) a115 a118 a127 a130 a131 a132 a134 a147 (ujK q gFee neg) (ugE q bad) a294 a298 a302 a307 a320 a327 a337 a346 a348 a623 a848 a932
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBto (z:=q) (atom8 q gate.cross15) (ug9 q b.p12) (uwd q b.r2) a134 (uoP q b.r1) a140 a298 a320 a327 (uiN q b.p16) (uqA q b.hz) a350 a834 (usA q geo.tr.2) (u2A q geo.tr.1) a1045 a19 a115 a118 a127 a130 a131 a132 a147 (ujJ q gFee pos) (ugB q bad) a294 a300 a302 a307 (ubz q pos) a331 a337 a348 a456 a848 a932
  ·exact uBtp (z:=q) (atom8 q gate.cross15) a115 a118 a293 a298 a331 (uqA q b.hz) a350 a834 a1045 a19 a127 a130 a131 a132 a134 a140 a147 (ujK q gFee neg) (ugB q bad) a294 a300 a302 a307 a320 a327 a333 a337 a348 a456 a848 a932
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6i (z:=q) (atom4823 q badx6) (guard77x9640 q gate.nqFour76) (uqA q b.hz) (uCFW q band) (BF9634 q band) (LF6011 q (by simpa only [q,shift76] using duo)) a130 a19 a293 a456 a932 a298 a834 a1045 a9 a20 a115 a118 a127 a131 a132 a147 (ujJ q gFee pos) (uhRWide q b.n3 badx6) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a346 a348 a349 a623 a848
  ·exact uB6j (z:=q) (atom4823 q badx6) (guard77x9640 q gate.nqFour76) (uqA q b.hz) (uCFW q band) (BF9634 q band) (LF6011 q (by simpa only [q,shift76] using duo)) a19 a456 a932 a131 a298 a834 a1045 a9 a20 a115 a118 a127 a130 a147 (ujK q gFee neg) (uhRWide q b.n3 badx6) a293 a294 a300 a302 a307 a320 a331 a337 a341 a346 a348 a349 a623 a848
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6k (z:=q) a10 a115 a118 a127 a130 a131 a132 a147 (ujJ q gFee pos) (umf q badR) a294 a302 a307 a320 a331 a337 a346 a348 a350 a623 a834 a848 a932
  ·exact uB6l (z:=q) a10 a115 a118 a127 a130 a131 a132 a134 a147 (ujK q gFee neg) (umf q badR) a294 a302 a307 a320 a327 a337 a346 a348 a350 a623 a834 a848 a932
theorem uCYQ {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 16 d C S74 → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 16 d C → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have a43:=atom43 q fit.area
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a133:=ueE q r.r6
 have a147:=uARm q mFee
 have a284:=unh q r.bn
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a624:=uAw4 q duo
 have a626:=uAw6 q duo
 have a834:=uAT0 q duo
 have a848:=uAT2 q duo
 have a932:=uAgq q duo
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvi (z:=q) a9 a10 (atom11 q gate.crossFour73) a35 a115 a117 a125 a126 a131 a133 a147 (ujJ q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a307 a320 a327 a337 a348 a834 a932
  ·exact uBvj (z:=q) a9 a10 a35 a115 a117 a125 a126 a131 a133 a147 (ujK q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 a320 a327 a337 a348 a834 a932
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvk (z:=q) a346 (uCKa q duo rfl) a8 a19 a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) (ugb q bad) a293 a294 a302 a307 a320 a331 a337 a349 a350 a624 a834 a848
  ·exact uBvl (z:=q) a346 (uCKa q duo rfl) a8 a19 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) (ugb q bad) a293 a294 a302 a307 a320 a331 a337 a349 a350 a624 a834 a848
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvm (z:=q) (atom46 q fit.high) (uiz q b.r3) (ui6 q ht) a327 (uhS q b.p13) a932 (LF6256 q prices) (guard77x9640 q gate.nqFour76) (BF9053 q band) (atom12 q gate.cross3) (LF6198 q duo) a19 a302 a307 a8 (useAtom78x5003 q fit.range) (uCKa q duo rfl) (LF5138 q duo) a10 a43 a115 a118 a127 a130 a131 a147 (ujJ q gFee pos) a284 a293 a294 a297 a298 a320 a331 a337 a346 a348 a624 a626 a834 a848 (u18 q ⟨ht,bad⟩)
  ·exact uBvn (z:=q) (atom46 q fit.high) (uiy q b.r0) (uiz q b.r3) (ui6 q ht) a327 (uhS q b.p13) (ueC q b.p14) a349 a932 (LF6256 q prices) (guard77x9640 q gate.nqFour76) (BF9053 q band) (atom12 q gate.cross3) (LF6198 q duo) a19 a302 a307 a8 (useAtom78x5003 q fit.range) (uCKa q duo rfl) (LF5138 q duo) a10 a43 a115 a118 a127 a130 a131 a147 (ujK q gFee neg) a284 a293 a294 a297 a298 a320 a331 a337 a346 a348 a624 a626 a834 a848 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a116:=uADq q r.hb
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a131:=up9 q cut
   have a132:=uuD q mn
   have a133:=ueE q r.r6
   have a147:=uARm q mFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a302:=udy q r.un
   have a304:=ujs q r.ixn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a624:=uAw4 q duo
   have a626:=uAw6 q duo
   have a834:=uAT0 q duo
   have a848:=uAT2 q duo
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvo (z:=q) (ueh q b.n1) (LF6166 q prices) (BF186313 q band) (BF9634 q band) (atom4 q bad2) (ue8 q r.r3) (umJ q ln) (atom4817 q failB) (atom4819 q bad9) (LF6177 q prices) (LF6256 q prices) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (uCFW q band) (atom11 q gate.crossFour73) (atom0 q bad5) (LF6198 q duo) (uiE q gn) (udr q b.p10) (ueo q b.p11) (ueR q b.p17) (atom19 q gate.short41b) a293 (ugu q r.ht) (udX q b.p9) (ud3 q b.p8) (udt q b.n3) (atom8 q gate.cross15) (uAgq q duo) a125 a133 (ujr q hoff) (uf5 q r.tn) a327 (ug5 q rfl) (LF5138 q duo) (BF8038 q band) (atom5 q bad0) a9 a10 a17 a115 a116 a126 a131 a132 a147 (ujJ q gFee pos) a285 a294 a296 a302 a304 a305 a306 a307 a312 a313 (ubz q pos) a337 a348 a624 a626 a834 a848
   ·exact uBvp (z:=q) (ueh q b.n1) (LF6166 q prices) (guard77x9642 q gate.cross22) (BF186313 q band) (atom4817 q failB) (atom4819 q bad9) (LF6177 q prices) (LF6256 q prices) (uCFW q band) (BF9634 q band) (atom11 q gate.crossFour73) (atom0 q bad5) (LF6198 q duo) (ue8 q r.r3) (uiE q gn) (udr q b.p10) (ueo q b.p11) (ueR q b.p17) (atom19 q gate.short41b) (ugu q r.ht) (udX q b.p9) (ud3 q b.p8) (ueC q b.p14) (udt q b.n3) (atom8 q gate.cross15) (atom4 q bad2) (uAgq q duo) (umJ q ln) (LF5138 q duo) (ujr q hoff) (uf5 q r.tn) (ug5 q rfl) a132 (BF8038 q band) (atom5 q bad0) a9 a10 a17 a115 a116 a125 a126 a131 a133 a147 (ujK q gFee neg) a285 a293 a294 a296 a302 a304 a305 a306 a307 a312 a313 a327 a337 a348 a624 a626 a834 a848
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:=atom8 q gate.cross15
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a120:=uADr q r.r1
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a131:=up9 q cut
   have a132:=uuD q mn
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a147:=uARm q mFee
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a834:=uAT0 q duo
   have a848:=uAT2 q duo
   have a932:=uAgq q duo
   have a1045:=uAvV q band
   have a1046:=uAvW q
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvq (z:=q) a8 a10 a17 a19 a115 a117 a118 a120 a125 a126 a127 a130 a131 a132 a133 a138 a147 (ujJ q gFee pos) (ugM q bad) a284 a285 a293 a294 a299 a301 a302 a303 a307 a312 a320 a327 a331 a337 a348 a350 a834 a848 a932 a1045 a1046
   ·exact uBvr (z:=q) a8 a10 a17 a19 a115 a117 a118 a125 a126 a127 a130 a131 a133 a147 (ujK q gFee neg) (ugM q bad) a284 a285 a293 a294 a299 a301 a302 a303 a307 a312 a320 a327 a331 a337 a341 a348 a350 a834 a848 a932 a1045
theorem uDfe {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 16 d C S74 → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a132:=uuD q mn
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a263:=uAZn q b.s
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a364:=give15 q (by simpa only [q,shift76] using duo)
 have a368:=give19 q (by simpa only [q,shift76] using duo)
 have a369:=give20 q (by simpa only [q,shift76] using duo)
 have a465:=uATo q (by simpa only [q,shift76] using duo)
 have a502:=uCJC q (by simpa only [q,shift76] using duo) rfl (by norm_num [q])
 have a585:=uCKC q (by simpa only [q,shift76] using duo)
 have a605:=uCKP q (by simpa only [q,shift76] using duo) rfl (by norm_num [q])
 have a610:=uCKS q (by simpa only [q,shift76] using duo) rfl
 have a635:=uCKd q (by simpa only [q,shift76] using spduo) rfl (by norm_num [q])
 have a938:=uAT8 q (by simpa only [q,shift76] using duo)
 have a981:=uwv q shift
 have a1001:=uqG q geo.tr.1
 have a1005:=uyi q band
 have a1013:=u2A q geo.tr.1
 have a1088:=uAev q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6m (z:=q) (BF9634 q band) (BF9053 q band) (uqA q b.hz) a585 (guard77x9640 q gate.nqFour76) a330 (uCFW q band) a307 a8 a10 a19 a115 a118 a122 a127 a129 a130 a131 a132 a134 a139 (urw q mFee pos) (ujJ q gFee pos) (ugS q bad) a293 a294 a298 a300 a302 a320 (ubz q pos) a327 a331 a332 a346 a348 a350 a369 a610 a938 a1005 a1001
  ·exact uB6n (z:=q) (BF186313 q band) (uCFW q band) a8 (BF9053 q band) a307 a10 a19 a115 a118 a127 a130 a131 a132 a134 (urx q mFee neg) (ujK q gFee neg) (ugS q bad) a293 a294 a298 a300 a302 a320 a327 a346 a348 a350 a369 a465 a610 a1005
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6o (z:=q) a293 a298 a938 (LF5139 q (by simpa only [q,shift76] using duo)) a369 a1005 a9 a20 a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (uf9 q bad) a294 a300 a302 a307 a320 a331 a337 a345 a348 a368 a502 a585
  ·exact uB6p (z:=q) a938 (guard77x9642 q gate.cross22) (guard77x9640 q gate.nqFour76) (atom18 q gate.short63) a364 (BF9053 q band) (uqA q b.hz) a585 (LF5139 q (by simpa only [q,shift76] using duo)) a131 a298 a369 a1005 a9 a20 a115 a118 a127 a130 a134 (urx q mFee neg) (ujK q gFee neg) (uf9 q bad) a293 a294 a300 a302 a307 a320 a327 a337 a341 a345 a348 a349 a368 a502
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6q (z:=q) (atom11130 q gate.crossEven73x77) a298 a307 a368 (LF5139 q (by simpa only [q,shift76] using duo)) a12 a13 (atom34 q bad) a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) a294 a302 a320 a331 a337 a345 a348 a350 a364 a369 a465 a605
  ·exact uB6r (z:=q) (atom11130 q gate.crossEven73x77) a298 a307 a368 (LF5139 q (by simpa only [q,shift76] using duo)) a12 a13 (atom34 q bad) a115 a118 a127 a130 a131 a134 (urx q mFee neg) (ujK q gFee neg) a293 a294 a302 a320 a327 a337 a345 a348 a350 a364 a369 a465 a605
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6s (z:=q) (BF186313 q band) (guard77x9642 q gate.cross22) (BF9053 q band) (uqA q b.hz) (uCFW q band) a350 a585 (guard77x9640 q gate.nqFour76) a8 a9 a19 a20 a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ugA q bad) a293 a294 a298 a300 a302 a307 a320 (ubz q pos) a331 a337 a346 a348 a368 a369 a610 a938 a1005
  ·exact uB6t (z:=q) (BF186313 q band) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (uCFW q band) a298 (BF9053 q band) a8 a9 a19 a20 a115 a118 a127 a130 a131 a132 a134 (urx q mFee neg) (ujK q gFee neg) (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a337 a346 a348 a368 a369 a585 a610 a938 a1005
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6u (z:=q) a345 a9 a502 a12 a298 a1005 (LF5139 q (by simpa only [q,shift76] using duo)) (atom11 q gate.crossFour73) a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ugL q bad) a294 a300 a302 a307 a320 a331 a337 a348 a368 a369 a465 a585
  ·exact uB6v (z:=q) a341 a345 a9 a502 a12 a298 a1005 (LF5139 q (by simpa only [q,shift76] using duo)) (atom11 q gate.crossFour73) a115 a118 a127 a130 a131 a134 (urx q mFee neg) (ujK q gFee neg) (ugL q bad) a293 a294 a300 a302 a307 a320 a327 a337 a348 a368 a369 a465 a585
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6w (z:=q) (atom11130 q gate.crossEven73x77) (uyi q band) a349 a585 (uAvV q band) a298 a307 a368 (LF5139 q (by simpa only [q,shift76] using duo)) a12 a13 a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ugK q bad) a294 a302 a320 a331 a337 a345 a348 a350 a364 a369 a465 a605
  ·exact uB6x (z:=q) (atom11130 q gate.crossEven73x77) (uyi q band) a341 a349 a585 (uAvV q band) a298 a307 a368 (LF5139 q (by simpa only [q,shift76] using duo)) a12 a13 a115 a118 a127 a130 a131 a134 (urx q mFee neg) (ujK q gFee neg) (ugK q bad) a293 a294 a302 a320 a327 a337 a345 a348 a350 a364 a369 a465 a605
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6y (z:=q) a349 a585 (atom11130 q gate.crossEven73x77) (uyi q band) a13 a298 a12 a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ugJ q bad) a294 a302 a307 a320 a331 a337 a345 a348 a350 a364 a369 a465 a605
  ·exact uB6z (z:=q) a349 a585 (atom11130 q gate.crossEven73x77) (uyi q band) a13 a298 a341 a12 a115 a118 a127 a130 a131 a134 (urx q mFee neg) (ujK q gFee neg) (ugJ q bad) a293 a294 a302 a307 a320 a327 a337 a345 a348 a350 a364 a369 a465 a605
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB60 (z:=q) (BF186313 q band) (BF9053 q band) a585 (guard77x9640 q gate.nqFour76) (uqA q b.hz) (BF9634 q band) a307 (BF8035 q band) a8 a10 a19 a115 a118 a122 a127 a129 a130 a131 a132 a134 a139 (urw q mFee pos) (ujJ q gFee pos) (ugC q bad) a293 a294 a298 a300 a302 a320 (ubz q pos) a327 a330 a331 a332 a346 a348 a350 a369 a610 a938 a1005 a1001
  ·exact uB61 (z:=q) (BF186313 q band) a585 (guard77x9640 q gate.nqFour76) (uqA q b.hz) (BF9634 q band) a1088 (BF9053 q band) a307 (BF8035 q band) a8 a10 a19 a115 a118 a122 a127 a129 a130 a131 a132 a134 a139 (urx q mFee neg) (ujK q gFee neg) (ugC q bad) a293 a294 a298 a300 a302 a320 a327 a330 a331 a333 a346 a348 a350 a369 a465 a610 a938 a981 a1005 a1013 a1088
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB62 (z:=q) a12 a307 a369 (LF5139 q (by simpa only [q,shift76] using duo)) a13 a127 a130 a131 a132 a134 (urw q mFee pos) (ujJ q gFee pos) (ugE q bad) a294 a300 a302 a320 (ubz q pos) a327 a337 a345 a348 a368 a465 a502 a585 a605
  ·exact uB63 (z:=q) a12 a127 a134 a298 a307 a369 (LF5139 q (by simpa only [q,shift76] using duo)) (atom11 q gate.crossFour73) a13 a130 a131 a132 a140 (urx q mFee neg) (ujK q gFee neg) (ugE q bad) a294 a300 a302 a320 a327 a333 a337 a345 a348 a368 a465 a502 a585 a605
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtq (z:=q) a10 (BF9053 q band) (guard77x9640 q gate.nqFour76) a115 a118 a122 a129 a139 a140 a298 a330 (uqA q b.hz) a369 a981 (usA q geo.tr.2) a1013 (uAvV q band) a8 a19 a127 a130 a131 a132 a134 (urw q mFee pos) (ujJ q gFee pos) (ugB q bad) a294 a300 a302 a320 (ubz q pos) a327 a348 a350 a585 a938
  ·exact uBtr (z:=q) (BF9053 q band) (guard77x9640 q gate.nqFour76) a115 a118 a293 a298 (uqA q b.hz) a369 (uAvV q band) a8 a19 a127 a130 a131 a132 a134 a140 (urx q mFee neg) (ujK q gFee neg) (ugB q bad) a294 a300 a302 a320 a327 a333 a348 a350 a585 a938
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB64 (z:=q) a10 a350 a364 (BF186323 q band) a11 (guard77x9642 q gate.cross22) (BF9053 q band) (uqA q b.hz) a585 (atom4823 q badx6) (guard77x9640 q gate.nqFour76) a130 a19 a293 a298 a8 a938 (LF5139 q (by simpa only [q,shift76] using duo)) (BF8038 q band) a9 a20 a115 a118 a127 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a345 a348 a349 a368 a635
  ·exact uB65 (z:=q) a10 a11 a350 a364 (BF186323 q band) (guard77x9642 q gate.cross22) (uqA q b.hz) (atom4823 q badx6) (guard77x9640 q gate.nqFour76) (BF9053 q band) a307 a585 a8 a938 (LF6239 q (by simpa only [q,shift76] using duo)) a130 a298 a465 (uhRWide q b.n3 badx6) a131 (LF5139 q (by simpa only [q,shift76] using duo)) (BF8038 q band) a9 a19 a20 a115 a118 a127 a134 (urx q mFee neg) (ujK q gFee neg) a263 (ulDWide q b.n3 badx23) a293 a294 a300 a302 a320 a327 a331 a337 a341 a345 a348 a349 a368 a635
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB66 (z:=q) a10 a130 a307 a350 a465 a585 a13 a134 a298 a327 (BF8047 q band) (atom11 q gate.crossFour73) a12 a115 a118 a127 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (umf q badR) a294 a300 a302 a320 (ubz q pos) a331 a337 a345 a348 a364 a368 a369 a605
  ·exact uB67 (z:=q) a10 a307 a350 a465 a585 a13 a298 (BF8047 q band) (atom11 q gate.crossFour73) a12 a115 a118 a127 a130 a131 a132 a134 (urx q mFee neg) (ujK q gFee neg) (umf q badR) a294 a300 a302 a320 a327 a337 a345 a348 a364 a368 a369 a605
theorem uCYR {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 16 d C S74 → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 16 d C → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a43:=atom43 q fit.area
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a132:=uuD q mn
 have a133:=ueE q r.r6
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a364:=give15 q duo
 have a368:=give19 q duo
 have a369:=give20 q duo
 have a465:=uATo q duo
 have a639:=uAxD q duo
 have a717:=uCLH q duo
 have a823:=uAgI q duo
 have a938:=uAT8 q duo
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvs (z:=q) (ugD78a q mv.dn mv.tn bad) a133 a327 (guard77x9640 q gate.nqFour76) a117 a293 (uiY q bound) a304 a305 a313 (LF5139 q duo) (atom11 q gate.crossFour73) a115 a118 a125 a126 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a294 a302 a307 a320 (ubz q pos) a331 a337 a348 a349 a368 a369 a465 a717
  ·exact uBvt (z:=q) a293 (ugu q r.ht) a350 a938 (ugD77a q mv.dn mv.tn bad) (lift78x231400 q prices) (guard77x9640 q gate.nqFour76) (LF5139 q duo) (atom11 q gate.crossFour73) a115 a117 a125 a126 a131 a132 a133 (urx q mFee neg) (ujK q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a294 a302 a305 a307 a313 a320 a327 a337 a348 a349 a368 a369 a465 a717
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvu (z:=q) a8 a19 a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) (ugb q bad) a294 a297 a302 a307 a320 a331 a337 a346 a349 a350 a364 a369
  ·exact uBvv (z:=q) a8 a19 a115 a118 a127 a130 a133 (urx q mFee neg) (ujK q gFee neg) (ugb q bad) a293 a294 a297 a302 a304 a307 a320 a327 a337 a341 a346 a349 a350 a364 a369
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvw (z:=q) a8 a11 (atom27 q fit.size) (uuE q rfl) a348 a349 a350 a465 (uCJC q duo rfl (by norm_num [q,ht,hu])) (uCKC q duo) (LF5139 q duo) (LF6256 q prices) (uAvV q band) (unh q r.bn) a302 a307 a364 (atom9 q gate.crossPlus73) (useAtom78x5003 q fit.range) a19 a43 a115 a118 a127 a130 a131 a132 (urw q mFee pos) (ujJ q gFee pos) a294 a297 a298 a320 a331 a337 a346 a347 a368 a369 a639 a823 a938 (uhm q ⟨ht,bad⟩)
  ·exact uBvx (z:=q) a341 a349 a350 (uCKC q duo) (LF6239 q duo) (LF6256 q prices) (guard77x9640 q gate.nqFour76) (uAvV q band) a131 a132 (uiy q b.r0) (unh q r.bn) a298 (atom9 q gate.crossPlus73) a938 (useAtom78x5003 q fit.range) a19 a43 a115 a118 a127 a130 a133 (urx q mFee neg) (ujK q gFee neg) a293 a294 a297 a302 a304 a307 a320 a327 a337 a346 a347 a364 a368 a369 a639 a823 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a20:=atom20 q gate.wr72
   have a46:=atom46 q fit.high
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a131:=up9 q cut
   have a132:=uuD q mn
   have a133:=ueE q r.r6
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a311:=umJ q ln
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a368:=give19 q duo
   have a369:=give20 q duo
   have a465:=uATo q duo
   have a639:=uAxD q duo
   have a823:=uAgI q duo
   have a938:=uAT8 q duo
   have a1005:=uyi q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvy (z:=q) (atom35 q fit.volume) (ug9 q b.p12) (uiy q b.r0) (uk5 q r.r7) (ujf q b.p13) (atom4819 q bad9) (atom180567 q failB) (boost77x241038 q prices) (BF9002 q geo.tr.1) (BF9053 q band) (atom0 q bad5) (ueR q b.p17) a301 (guard77x9642 q gate.cross22) (BF9634 q band) (BF186313 q band) (atom11 q gate.crossFour73) (LF6166 q prices) (LF6177 q prices) (LF6256 q prices) a10 a125 a126 a284 a293 a302 a307 a9 (give15 q duo) a465 (uge q lm) (uiE q gn) a19 a369 (atom4 q bad2) a117 a20 a368 (useAtom78x5003 q fit.range) a1005 (atom5 q bad0) a8 a17 a46 a115 a118 a127 a131 a132 a133 (urw q mFee pos) (ujJ q gFee pos) a285 a294 a295 a296 a305 a306 a311 a313 a320 a327 a331 a337 a341 a348 a349 a639 a823 a938
   ·exact uBvz (z:=q) (atom11 q gate.crossFour73) a311 (boost77x241038 q prices) (LF6256 q prices) (guard77x9642 q gate.cross22) (BF9634 q band) (BF186313 q band) a8 (ueR q b.p17) a341 (give15 q duo) (LF6166 q prices) (LF6177 q prices) (BF9053 q band) (atom0 q bad5) (atom4 q bad2) (atom5 q bad0) a9 a10 a17 a19 a20 a115 a117 a118 a125 a126 a131 a132 a133 (urx q mFee neg) (ujK q gFee neg) a284 a285 a293 a294 a295 a296 a301 a302 a303 a306 a307 a312 a320 a327 a331 a337 a348 a368 a369 a465 a823 a938 a1005
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a131:=up9 q cut
   have a132:=uuD q mn
   have a133:=ueE q r.r6
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a369:=give20 q duo
   have a465:=uATo q duo
   have a823:=uAgI q duo
   have a938:=uAT8 q duo
   have a1005:=uyi q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBv0 (z:=q) (BF186313 q band) (ugu q r.ht) (uqA q b.hz) (LF6177 q prices) (BF9634 q band) (LF5140 q prices) (LF6166 q prices) (guard77x9640 q gate.nqFour76) (uCFW q band) a8 a9 a10 a17 a19 a43 a115 a118 a125 a126 a127 a130 a131 a132 a133 (urw q mFee pos) (ujJ q gFee pos) (ugM q bad) a284 a285 a293 a294 a299 a302 a303 a306 a307 a312 a320 (ubz q pos) a327 a331 a348 a350 a369 a823 a938 a1005
   ·exact uBv1 (z:=q) (uiy q b.r0) (BF186313 q band) (ugu q r.ht) (uqA q b.hz) (BF9634 q band) (ueI q band.xx) a938 (LF5140 q prices) (LF6166 q prices) (LF6177 q prices) (LF6239 q duo) (guard77x9640 q gate.nqFour76) (uCFW q band) (BF9053 q band) a10 a17 a19 a43 a115 a118 a125 a126 a127 a130 a131 a133 (urx q mFee neg) (ujK q gFee neg) (ugM q bad) a284 a285 a293 a294 a299 a302 a303 a306 a307 a312 a320 a327 a331 a348 a350 a369 a465 a823 a1005
end ProximityPrize.SubmissionBinaryLower.ucl
