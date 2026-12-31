import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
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
import ProximityPrize.SubmissionBinaryLower.PriceLift85x9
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
theorem uDfp {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d → 0≤d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 512 d C S74 → 0≤d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a208:=uARx q mFee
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
 have a388:=give42 q (by simpa only [q,shift76] using prices)
 have a536:=uCJa q (by simpa only [q,shift76] using duo) rfl
 have a540:=uCJc q (by simpa only [q,shift76] using duo)
 have a739:=uAAq q (by simpa only [q,shift76] using prices)
 have a832:=uAyW q (by simpa only [q,shift76] using prices)
 have a948:=uyu q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdI (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugS q bad) (ujN q gFee pos) a294 a302 a307 a320 a331 a341 a348 a350 a388 a948
  ·exact uAdJ (z:=q) a19 a115 a118 a127 a130 a134 a174 a175 (ugS q bad) (ujO q gFee neg) a294 a302 a307 a320 a327 a341 a348 a350 a388 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoV (z:=q) (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (atom18 q gate.short63) a298 (uAFg q (by simpa only [q,shift76] using prices)) (LF6171 q (by simpa only [q,shift76] using duo)) a349 a30 (BF9046 q band) a20 a115 a118 a127 a174 a175 a208 (uf9 q bad) (ujN q gFee pos) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a540 a948
  ·exact uBoW (z:=q) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (rate78i6x186293 q duo) (atom18 q gate.short63) a298 (LF6171 q (by simpa only [q,shift76] using duo)) (uAFg q (by simpa only [q,shift76] using prices)) a349 a134 a30 a327 (BF9046 q band) a20 a115 a118 a127 a130 a174 a175 a208 (uf9 q bad) (ujO q gFee neg) a294 a300 a302 a307 a320 a331 a337 a341 a348 a540 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdK (z:=q) a30 (rate78i8x149360 q (by simpa only [q,shift76] using prices)) (boost77x173531 q (by simpa only [q,shift76] using prices)) a130 (uiN q b.p16) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (atom11130 q gate.crossEven73x77) a13 (atom34 q bad) a115 a118 a127 a174 a175 (ujN q gFee pos) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a739 a948
  ·exact uAdL (z:=q) a30 (uej q band.cc) (rate78i8x149360 q (by simpa only [q,shift76] using prices)) (boost77x173531 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a13 (atom34 q bad) a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a739 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoY (z:=q) (rate78i6x186293 q (by simpa only [q,shift76] using duo)) (guard77x9642 q gate.cross22) (atom18 q gate.short63) a30 (uqA q b.hz) (uAFg q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (BF9046 q band) a20 a115 a118 a127 a174 a175 a208 (ujN q gFee pos) (ugA q bad) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a540 a948
  ·exact uBoZ (z:=q) (rate78i6x186293 q (by simpa only [q,shift76] using duo)) (guard77x9642 q gate.cross22) (atom18 q gate.short63) a30 a134 a327 (uqA q b.hz) (uAFg q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (BF9046 q band) a20 a115 a118 a127 a130 a174 a175 a208 (ujO q gFee neg) (ugA q bad) a294 a298 a302 a307 a320 a331 a337 a341 a348 a540 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoa (z:=q) (rate78i6x186293 q (by simpa only [q,shift76] using duo)) a739 (atom140972 q gate.crossRear9) a30 a298 a349 (uAFg q (by simpa only [q,shift76] using prices)) (LF6171 q (by simpa only [q,shift76] using duo)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (uCFL q band) (atom12 q gate.cross3) (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a174 a175 a208 (ujN q gFee pos) (ugL q bad) a294 a300 a302 a307 a320 a331 a337 a341 a348 a540 a948
  ·exact uBob (z:=q) (rate78i6x186293 q (by simpa only [q,shift76] using duo)) a739 (atom140972 q gate.crossRear9) a30 a134 a298 a327 a349 (uAFg q (by simpa only [q,shift76] using prices)) (LF6171 q (by simpa only [q,shift76] using duo)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (uCFL q band) (atom12 q gate.cross3) (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a174 a175 a208 (ujO q gFee neg) (ugL q bad) a294 a300 a302 a307 a320 a331 a337 a341 a348 a540 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdM (z:=q) a30 (boost77x173531 q (by simpa only [q,shift76] using prices)) a130 (uiN q b.p16) (atom11130 q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (BF18176 q gate.crossEven75x77) (BF9017 q gate.crossEven75) a13 a115 a118 a127 a174 a175 (ujN q gFee pos) (ugK q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a739 a948
  ·exact uAdN (z:=q) (uej q band.cc) (atom140972 q gate.crossRear9) (uATb q band) a349 (uAFg q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (boost77x173531 q (by simpa only [q,mul_zero,add_zero] using prices)) a30 (BF9046 q band) (BF9017 q gate.crossEven75) a13 a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) (ugK q bad) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a739 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdO (z:=q) a298 (rate78i8x149360 q (by simpa only [q,shift76] using prices)) (boost77x173531 q (by simpa only [q,shift76] using prices)) (atom30 q fine512) (ueR q b.p17) (uiN q b.p16) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (uAvn q band) (Or.inl ⟨a208,lift78x231110 q (by simpa only [q,mul_zero,add_zero] using duo)⟩) (atom11130 q gate.crossEven73x77) a13 a115 a118 a127 a174 a175 (ujN q gFee pos) (ugJ q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a739 a948
  ·exact uAdP (z:=q) (rate78i8x149360 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a13 a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) (ugJ q bad) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a739 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoc (z:=q) (atom18 q gate.short63) a30 a130 (uiN q b.p16) (uAFg q (by simpa only [q,shift76] using prices)) (rate78i6x186293 q (by simpa only [q,shift76] using duo)) (uATb q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) a20 a115 a118 a127 a174 a175 a208 (ujN q gFee pos) (ugC q bad) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a540 a948
  ·exact uBod (z:=q) (atom18 q gate.short63) a30 (uej q band.cc) a300 (rate78i6x186293 q (by simpa only [q,shift76] using duo)) (boost77x241023 q (by simpa only [q,shift76] using prices)) (uATb q band) a20 a115 a118 a127 a130 a134 a174 a175 a208 (ujO q gFee neg) (ugC q bad) a294 a298 a302 a307 a320 a327 a337 a341 a348 a540 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBof (z:=q) a30 a739 (uAFg q (by simpa only [q,shift76] using prices)) a13 a127 a130 a134 a174 a175 a208 (ujN q gFee pos) (ugE q bad) a294 a302 a307 a320 (ubz q pos) a327 a337 a346 a348 a350 a536 a540 a832 a948
  ·exact uBog (z:=q) a30 a739 (uAFg q (by simpa only [q,shift76] using prices)) a13 a127 a130 a134 a140 a174 a175 a208 (ujO q gFee neg) (ugE q bad) a294 a302 a307 a320 a327 a333 a337 a346 a348 a350 a536 a540 a832 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBt8 (z:=q) a298 a10 a19 a30 a115 a118 a127 a130 a134 a174 a175 a208 (ujN q gFee pos) (ugB q bad) a294 a302 a320 a327 a337 a346 a348 a350 a536 a832 a948
  ·exact uBt9 (z:=q) a298 a10 a19 a30 a127 a130 a134 a140 a174 a175 a208 (ujO q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a337 a346 a348 a350 a536 a832 a948
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoh (z:=q) a130 (give52 q (by simpa only [q,shift76] using prices)) a948 (atom4823 q badx6) (atom4824 q bad75) a298 a30 (uAFg q (by simpa only [q,shift76] using prices)) (LF5220 q (by simpa only [q,shift76] using spduo)) (ulDWide q b.n3 badx23) (useAtom78x5156 q bad75 b.n3) a9 a20 a115 a118 a127 a174 a175 a208 (ujN q gFee pos) (uhRWide q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a337 a346 a348 a349 a536 a540
  ·exact uBoi (z:=q) (give52 q (by simpa only [q,shift76] using prices)) a948 (atom4823 q badx6) (atom4824 q bad75) a298 a30 (uAFg q (by simpa only [q,shift76] using prices)) (LF5220 q (by simpa only [q,shift76] using spduo)) (ulDWide q b.n3 badx23) (useAtom78x5156 q bad75 b.n3) a9 a20 a115 a118 a127 a130 a174 a175 a208 (ujO q gFee neg) (uhRWide q b.n3 badx6) a294 a300 a302 a320 a331 a337 a346 a348 a349 a536 a540
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoj (z:=q) a307 a331 a739 (uAFg q (by simpa only [q,shift76] using prices)) a13 a30 a127 a130 a134 a174 a175 a208 (ujN q gFee pos) (ugj q badL) a294 a300 a302 a320 (ubz q pos) a327 a337 a346 a348 a350 a536 a540 a948
  ·exact uBok (z:=q) a307 a739 a832 (uAFg q (by simpa only [q,shift76] using prices)) a13 a30 a127 a130 a134 a140 a174 a175 a208 (ujO q gFee neg) (ugj q badL) a294 a300 a302 a320 a327 a333 a337 a346 a348 a350 a536 a540 a948
theorem uCYc {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d → 0≤d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 512 d C S74 → 0≤d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 512 d C → 0≤d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a208:=uARx q mFee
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
 have a537:=uCJb q duo
 have a657:=uAxI q duo
 have a832:=uAyW q prices
 have a895:=uAgd q duo
 have a898:=uAyt q duo
 have a909:=uAyy q duo
 have a933:=uAgr q duo
 have a948:=uyu q prices
 have a966:=uml q geo.tr.1
 have a1061:=uCFI q band
 have a1062:=uAFD q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxL (z:=q) (boost77x241321 q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,gsp75 h⟩)) a11 (uAFg q prices) a1061 a10 a19 a30 a115 a117 a126 a174 a175 (ujN q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a348 a349 a350 a832
  ·exact uBxM (z:=q) a337 (boost77x241321 q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,gsp75 h⟩)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) a11 (uAFg q prices) a293 a1061 a10 a19 a30 a115 a117 a125 a126 a133 a174 a175 (ujO q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a832
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxN (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugb q bad) (ujN q gFee pos) a294 a297 a307 a320 a331 a341 a346 a349 a350 a948
  ·exact uBxO (z:=q) a19 a115 a118 a127 a130 a133 a174 a175 (ugb q bad) (ujO q gFee neg) a294 a298 a302 a304 a307 a320 a327 a341 a349 a350 a948
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxP (z:=q) (rate78i6x186293 q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using duo)) (uAFg q prices) (urv q mv.roof.ldeg) a966 (atom11 q gate.crossFour73) a19 a30 a115 a118 a122 a127 a130 a174 a175 a208 (ujN q gFee pos) a293 a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a337 a346 a348 a349 a350 a537 a657 a895 a898 a909 a933 a948 a1061 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBxQ (z:=q) a122 (uiy q b.r0) a307 a327 a332 a348 (rate78i6x186293 q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using duo)) (lift78x231110 q duo) (lift78x231908 q prices) a966 (uATb q band) a297 a341 a346 (uAFg q prices) (LF6162 q duo) (atom11 q gate.crossFour73) a30 a115 a118 a127 a130 a174 a175 a208 (ujO q gFee neg) a294 a298 a302 a320 a331 a337 a349 a350 a537 a895 a909 a933 a948 a1062 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a208:=uARx q mFee
   have a275:=ury q ri
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a298:=uf5 q r.tn
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a657:=uAxI q duo
   have a895:=uAgd q duo
   have a898:=uAyt q duo
   have a909:=uAyy q duo
   have a933:=uAgr q duo
   have a1063:=uCFJ q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxR (z:=q) a307 (atom180591 q failB) (uk5 q r.r7) (uid q gm) (atom4817 q failB) (LF6162 q duo) (uml q geo.tr.1) (ug9 q b.p12) a298 (uiN q b.p16) (ujf q b.p13) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (ueE q r.r6) (ufd q r.ha) (ufe q r.sn) (udY q b.p16) (udh q b.n0) (uml q geo.tr.1) (BF8003 q geo.tr.1) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a30 a115 a117 a118 a125 a126 a174 a175 a208 (ujN q gFee pos) a275 a285 a293 a294 a295 a303 a306 a312 a320 a331 a337 a341 a349 a350 a657 a895 a898 a909 a933 a1063
   ·exact uBxS (z:=q) (atom6 q bad6) (atom7 q bad7) (atom180591 q failB) (uid q gm) (atom4817 q failB) (atom3 q bad4) a17 a115 a117 a118 a126 a174 a175 a208 (ujO q gFee neg) a285 a294 a295 a298 a303 a306 a307 a312 a320 (u6I q neg) a337 a341 a349 a350 a909 a933
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=atom17 q failB
   have a20:=atom20 q gate.wr72
   have a30:=atom30 q fine512
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a208:=uARx q mFee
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
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a895:=uAgd q duo
   have a933:=uAgr q duo
   have a948:=uyu q prices
   have a1064:=uCFK q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxT (z:=q) a17 a20 a30 a43 a115 a117 a118 a126 a174 a175 a208 (ujN q gFee pos) (ugM q bad) a284 a285 a294 a299 a302 a303 a312 a320 a337 a348 a895 a933 a948 a1064
   ·exact uBxU (z:=q) a17 a20 a43 a115 a117 a125 a126 a133 a174 a175 a208 (ujO q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a341 a348 a933 a948
theorem uDfq {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d → 0≤d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 512 d C S74 → 0≤d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a174:=um3 q cut
 have a175:=un3 q mn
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
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a388:=give42 q (by simpa only [q,shift76] using prices)
 have a475:=uCIr q (by simpa only [q,shift76] using duo) rfl
 have a512:=uCJK q (by simpa only [q,shift76] using duo) rfl
 have a598:=uCKK q (by simpa only [q,shift76] using spduo) rfl
 have a739:=uAAq q (by simpa only [q,shift76] using prices)
 have a764:=uAFg q (by simpa only [q,shift76] using prices)
 have a948:=uyu q (by simpa only [q,shift76] using prices)
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1129:=uAey q band
 have a1130:=uAvh q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdI (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugS q bad) (ujN q gFee pos) a294 a302 a307 a320 a331 a341 a348 a350 a388 a948
  ·exact uAdJ (z:=q) a19 a115 a118 a127 a130 a134 a174 a175 (ugS q bad) (ujO q gFee neg) a294 a302 a307 a320 a327 a341 a348 a350 a388 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBol (z:=q) (LF6199 q (by simpa only [q,shift76] using duo)) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (back77x140770 q (by simpa only [q,mul_zero,add_zero] using duo)) a18 (LF6051 q (by simpa only [q,shift76] using duo)) a9 a20 a30 a118 a130 a174 a175 (uf9 q bad) (ujN q gFee pos) a294 a298 a300 a302 a320 (ubz q pos) a330 a337 a346 a348 a349 a475 a512 a764 a1129 a1010 a1011
  ·exact uBom (z:=q) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (back77x140770 q (by simpa only [q,mul_zero,add_zero] using duo)) a18 (LF6051 q (by simpa only [q,shift76] using duo)) (LF6199 q (by simpa only [q,shift76] using duo)) a9 a20 a30 a115 a118 a127 a130 a134 a174 a175 (uf9 q bad) (ujO q gFee neg) a293 a294 a298 a300 a302 a320 a327 a337 a346 a348 a349 a475 a512 a764 a1130
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdK (z:=q) a30 (rate78i8x149360 q (by simpa only [q,shift76] using prices)) (boost77x173531 q (by simpa only [q,shift76] using prices)) a130 a330 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (atom11130 q gate.crossEven73x77) a13 (atom34 q bad) a115 a118 a127 a174 a175 (ujN q gFee pos) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a739 a948
  ·exact uAdL (z:=q) a30 a293 (rate78i8x149360 q (by simpa only [q,shift76] using prices)) (boost77x173531 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a13 (atom34 q bad) a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a739 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBon (z:=q) a300 (LF6199 q (by simpa only [q,shift76] using duo)) (boost77x241023 q (by simpa only [q,shift76] using prices)) (uATb q band) (uqA q b.hz) (give52 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (BF9046 q band) a130 a330 a1011 (u2A q geo.tr.1) a30 a764 a9 a18 a115 a118 a127 a174 a175 (ujN q gFee pos) (ugA q bad) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a341 a346 a348 a512 a948
  ·exact uBoo (z:=q) a300 (back77x140770 q (by simpa only [q,mul_zero,add_zero] using duo)) (boost77x241023 q (by simpa only [q,shift76] using prices)) a293 (uqA q b.hz) (give52 q (by simpa only [q,shift76] using prices)) (uCFL q band) a30 a764 a9 a18 a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) (ugA q bad) a294 a298 a302 a307 a320 a327 a337 a341 a346 a348 a512 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoq (z:=q) a300 (boost77x173531 q (by simpa only [q,shift76] using prices)) (boost77x241023 q (by simpa only [q,shift76] using prices)) a1010 a1011 (split145014 q gate.cross145014) a739 (atom11130 q gate.crossEven73x77) (back77x140770 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom140972 q gate.crossRear9) (ug9 q b.p12) a130 a330 (ujf q b.p13) (LF6051 q (by simpa only [q,shift76] using duo)) (LF6199 q (by simpa only [q,shift76] using duo)) (u2A q geo.tr.1) a293 a1129 (atom12 q gate.cross3) a298 a30 a349 (atom11 q gate.crossFour73) a13 a115 a118 a127 a174 a175 (ujN q gFee pos) (ugL q bad) a294 a302 a307 a320 (ubz q pos) a331 a337 a341 a346 a348 a512 a764 a948
  ·exact uBor (z:=q) a9 a300 (boost77x241091 q (by simpa only [q,shift76] using prices)) (split145014 q gate.cross145014) a739 (back77x140770 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom140972 q gate.crossRear9) (LF6051 q (by simpa only [q,shift76] using duo)) (LF6199 q (by simpa only [q,shift76] using duo)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) a293 a1129 (atom12 q gate.cross3) a298 a30 a349 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) (ugL q bad) a294 a302 a307 a320 a327 a337 a341 a346 a348 a512 a764 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdM (z:=q) a30 (boost77x173531 q (by simpa only [q,shift76] using prices)) a130 a330 (atom11130 q gate.crossEven73x77) a1011 (u2A q geo.tr.1) (BF18176 q gate.crossEven75x77) (BF9017 q gate.crossEven75) a13 a115 a118 a127 a174 a175 (ujN q gFee pos) (ugK q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a739 a948
  ·exact uAdN (z:=q) a293 (atom140972 q gate.crossRear9) (uATb q band) a349 a764 (atom11130 q gate.crossEven73x77) (boost77x173531 q (by simpa only [q,mul_zero,add_zero] using prices)) a30 (BF9046 q band) (BF9017 q gate.crossEven75) a13 a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) (ugK q bad) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a739 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdO (z:=q) a298 (rate78i8x149360 q (by simpa only [q,shift76] using prices)) (boost77x173531 q (by simpa only [q,shift76] using prices)) (atom30 q fine512) (ueR q b.p17) (uiN q b.p16) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (uAvn q band) (Or.inr (Or.inl (boost77x153744 q (by simpa only [q,mul_zero,add_zero] using duo)))) (atom11130 q gate.crossEven73x77) a13 a115 a118 a127 a174 a175 (ujN q gFee pos) (ugJ q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a739 a948
  ·exact uAdP (z:=q) (rate78i8x149360 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a13 a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) (ugJ q bad) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a739 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBos (z:=q) a30 a300 (give52 q (by simpa only [q,shift76] using prices)) (LF6199 q (by simpa only [q,shift76] using duo)) (boost77x241023 q (by simpa only [q,shift76] using prices)) (uATb q band) a764 a9 a18 a115 a118 a127 a174 a175 (ujN q gFee pos) (ugC q bad) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a341 a346 a348 a512 a948
  ·exact uBot (z:=q) a30 a293 a300 (give52 q (by simpa only [q,shift76] using prices)) (LF6199 q (by simpa only [q,shift76] using duo)) (boost77x241023 q (by simpa only [q,shift76] using prices)) (uATb q band) a764 a9 a18 a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) (ugC q bad) a294 a298 a302 a307 a320 a327 a337 a341 a346 a348 a512 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBou (z:=q) a739 (uAyW q (by simpa only [q,shift76] using prices)) a13 a30 a127 a130 a134 a174 a175 (ujN q gFee pos) (ugE q bad) a294 a302 a307 a320 (ubz q pos) a327 a337 a346 a348 a350 a512 a764 a948
  ·exact uBov (z:=q) a739 (uAyW q (by simpa only [q,shift76] using prices)) a13 a30 a127 a130 a134 a140 a174 a175 (ujO q gFee neg) (ugE q bad) a294 a302 a307 a320 a327 a333 a337 a346 a348 a350 a512 a764 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuA (z:=q) a298 (uAyW q (by simpa only [q,shift76] using prices)) a10 a19 a30 a115 a118 a127 a130 a134 a174 a175 (ujN q gFee pos) (ugB q bad) a294 a302 a320 a327 a337 a346 a348 a349 a350 a512 a948
  ·exact uBuB (z:=q) a298 (uAyW q (by simpa only [q,shift76] using prices)) a10 a19 a30 a127 a130 a134 a140 a174 a175 (ujO q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a337 a346 a348 a349 a350 a512 a948
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBow (z:=q) a130 (give52 q (by simpa only [q,shift76] using prices)) a948 (atom4823 q badx6) (atom4824 q bad75) a20 a298 a30 (LF5220 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) a9 a18 a115 a118 a127 a174 a175 (uAZi q mFee pos) (ujN q gFee pos) (ulDWide q b.n3 badx23) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a346 a348 a349 a512 a598 a764
  ·exact uBox (z:=q) (give52 q (by simpa only [q,shift76] using prices)) a948 (atom4823 q badx6) (atom4824 q bad75) a20 a298 a30 (LF5220 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) a9 a18 a115 a118 a127 a130 a174 a175 (uAZj q mFee neg) (ujO q gFee neg) (ulDWide q b.n3 badx23) a294 a300 a302 a320 a331 a337 a341 a346 a348 a349 a512 a598 a764
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoy (z:=q) a331 a739 (ui6 q rfl) a13 a30 a127 a130 a134 a174 a175 (ujN q gFee pos) (ugj q badL) a294 a302 a307 a320 (ubz q pos) a327 a337 a346 a348 a350 a512 a764 a948
  ·exact uBoz (z:=q) a739 (ui6 q rfl) (uAyW q (by simpa only [q,shift76] using prices)) a13 a30 a127 a130 a134 a140 a174 a175 (ujO q gFee neg) (ugj q badL) a294 a302 a307 a320 a327 a333 a337 a346 a348 a350 a512 a764 a948
theorem uCYd {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d → 0≤d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 512 d C S74 → 0≤d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 512 d C → 0≤d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a27:=atom27 q fit.size
 have a30:=atom30 q fine512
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
 have a174:=um3 q cut
 have a175:=un3 q mn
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
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a398:=give52 q prices
 have a513:=uAwe q duo
 have a739:=uAAq q prices
 have a764:=uAFg q prices
 have a774:=uCLa q duo
 have a809:=uCLq q duo
 have a821:=uAyP q duo
 have a913:=uAy0 q duo
 have a948:=uyu q prices
 have a960:=uAgv q prices
 have a966:=uml q geo.tr.1
 have a977:=uATb q band
 have a987:=uAAn q geo.tr.2
 have a1065:=uCFL q band
 have a1066:=uAva q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAts (z:=q) (boost77x241321 q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,gsp75 h⟩)) a11 (uAyW q prices) a977 a10 a19 a30 a115 a117 a126 a174 a175 (ujN q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a348 a349 a350 a764
  ·exact uAtt (z:=q) a337 (boost77x241321 q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,gsp75 h⟩)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) a11 a293 (uAyW q prices) a977 a10 a19 a30 a115 a117 a125 a126 a133 a174 a175 (ujO q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a764
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtu (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugb q bad) (ujN q gFee pos) a294 a298 a302 a307 a320 a331 a349 a350 a764 a948
  ·exact uAtv (z:=q) a19 a115 a118 a127 a130 a133 a174 a175 (ugb q bad) (ujO q gFee neg) a294 a297 a298 a304 a307 a320 a327 a346 a349 a350 a764 a948
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxV (z:=q) (uiy q b.r0) a327 (boost77x153744 q duo) (lift78x231908 q prices) (u3s q boostT) (uAyW q prices) (BF9003 q geo.tr.2) (BF9041 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6109 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6110 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6111 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6112 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6113 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6114 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF6115 q J75 jf75 jp75)))) a966 (atom11 q gate.crossFour73) a30 a114 a115 a118 a122 a127 a130 a174 a175 (uAZi q mFee pos) (ujN q gFee pos) a275 a293 a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a337 a346 a348 a349 a350 a398 a513 a739 a764 a774 a809 a821 a913 a948 a960 a1065 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBxW (z:=q) (ui6 q ht) (lift78x231908 q prices) (boost77x241045 q prices) (uCFI q band) (uiz q b.r3) (uhS q b.p13) (uwd q b.r2) (BF9041 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6109 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6110 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6111 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6112 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6113 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6114 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF6115 q J75 jf75 jp75)))) (uiy q b.r0) (u3s q boostT) a331 (ueC q b.p14) (uAyW q prices) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF5063j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5064j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩) | d => exact (Or.inr (Or.inl ⟨(LF5065j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5066j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF5067j q J75 jf75 jp75)))) a13 a27 a30 a115 a118 a122 a127 a130 a133 a138 a174 a175 (uAZj q mFee neg) (ujO q gFee neg) a293 a294 a297 a298 a302 a304 a320 a327 a330 a337 a346 a348 a349 a350 a398 a513 a739 a764 a821 a913 a948 a960 a977 a1066 a987 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have a114:=urv q r.r2
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a121:=uz4 q r.r5
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a330:=uiN q b.p16
   have a331:=ud3 q b.p8
   have a332:=ujf q b.p13
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a513:=uAwe q duo
   have a739:=uAAq q prices
   have a764:=uAFg q prices
   have a821:=uAyP q duo
   have a913:=uAy0 q duo
   have a948:=uyu q prices
   have a960:=uAgv q prices
   have a977:=uATb q band
   have a1001:=uqG q geo.tr.1
   have a1062:=uAFD q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxX (z:=q) (atom6 q bad6) (u3s q boostT) (umJ q ln) (atom180607 q failB) (atom180627 q failB) (lift78x231908 q prices) (uf5 q r.tn) (atom4817 q failB) (atom7 q bad7) (uAyW q prices) (BF9003 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6109 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6110 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6111 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6112 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6113 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6114 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF6115 q J75 jf75 jp75)))) (LF5068 q duo) (atom3 q bad4) a13 a17 a30 a114 a117 a121 a122 a126 a130 a174 a175 (uAZi q mFee pos) (ujN q gFee pos) a285 a294 a295 a296 a303 a305 a306 a312 a313 a320 (ubz q pos) a330 a331 a332 a337 a348 a349 a350 a513 a739 a764 a821 a913 a948 a960 a1062 a1001
   ·exact uBxY (z:=q) (atom180591 q failB) (atom180607 q failB) (LF6199 q duo) (payJ282870 q prices) (payJ282880 q prices) (boost77x153744 q duo) (BF8051 q band) (u3s q boostT) (umJ q ln) (atom4817 q failB) (atom7 q bad7) (uf5 q r.tn) (uAyW q prices) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6109 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6110 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6111 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6112 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6113 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6114 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF6115 q J75 jf75 jp75)))) (udr q b.p10) (uid q gm) (atom6 q bad6) (ueC q b.p14) (LF5068 q duo) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF5063j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5064j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩) | d => exact (Or.inr (Or.inl ⟨(LF5065j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5066j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF5067j q J75 jf75 jp75)))) (atom3 q bad4) a17 a30 a115 a117 a125 a126 a133 a174 a175 (uAZj q mFee neg) (ujO q gFee neg) a285 a293 a294 a295 a303 a305 a306 a312 a313 a320 a327 a331 a337 a348 a349 a350 a513 a739 a764 a821 a913 a948 a960 a977
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a30:=atom30 q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a273:=uApR q le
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
   have a350:=udt q b.n3
   have a948:=uyu q prices
   have a960:=uAgv q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxZ (z:=q) a17 a19 a30 a115 a117 a118 a126 a174 a175 (ujN q gFee pos) a273 (ugM q bad) a285 a294 a299 a302 a303 a307 a312 a320 a337 a348 a350 a948 a960
   ·exact uBxa (z:=q) a17 a19 a30 a115 a117 a125 a126 a133 a174 a175 (ujO q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a348 a350 a948 a960
theorem uDfr {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d → 0≤d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 512 d C S74 → 0≤d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a275:=ury q ri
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
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a388:=give42 q (by simpa only [q,shift76] using prices)
 have a468:=uCIn q (by simpa only [q,shift76] using duo) rfl
 have a519:=uCJO q (by simpa only [q,shift76] using duo) rfl
 have a739:=uAAq q (by simpa only [q,shift76] using prices)
 have a764:=uAFg q (by simpa only [q,shift76] using prices)
 have a948:=uyu q (by simpa only [q,shift76] using prices)
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1099:=uvs q geo.tr.1
 have a1111:=u0M q geo.tr.2
 have a1129:=uAey q band
 have a1130:=uAvh q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdI (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugS q bad) (ujN q gFee pos) a294 a302 a307 a320 a331 a341 a348 a350 a388 a948
  ·exact uAdJ (z:=q) a19 a115 a118 a127 a130 a134 a174 a175 (ugS q bad) (ujO q gFee neg) a294 a302 a307 a320 a327 a341 a348 a350 a388 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBo1 (z:=q) a127 a134 a327 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | z => exact (Or.inr ⟨(LF6123 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6124 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) a18 a341 (uCIo q (by simpa only [q,shift76] using duo)) a9 a20 a30 a118 a130 a174 a175 (uf9 q bad) (ujN q gFee pos) a294 a298 a300 a302 a320 (ubz q pos) a330 a337 a346 a348 a349 a468 a519 a764 a948 a1129 a1099 a1011
  ·exact uBo2 (z:=q) a18 (BF8051 q band) a341 a331 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | z => exact (Or.inr ⟨(LF6123 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6124 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) (uCIo q (by simpa only [q,shift76] using duo)) a9 a20 a30 a115 a118 a127 a130 a134 a174 a175 (uf9 q bad) (ujO q gFee neg) a293 a294 a298 a300 a302 a320 a327 a337 a346 a348 a349 a468 a519 a764 a948 a1130
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdK (z:=q) a30 (rate78i8x149360 q (by simpa only [q,shift76] using prices)) (boost77x173531 q (by simpa only [q,shift76] using prices)) a130 a330 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (atom11130 q gate.crossEven73x77) a13 (atom34 q bad) a115 a118 a127 a174 a175 (ujN q gFee pos) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a739 a948
  ·exact uAdL (z:=q) a30 a293 (rate78i8x149360 q (by simpa only [q,shift76] using prices)) (boost77x173531 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a13 (atom34 q bad) a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a739 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBo3 (z:=q) a300 (boost77x241023 q (by simpa only [q,shift76] using prices)) (uATb q band) (guard77x9642 q gate.cross22) a347 (give52 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (back77x140784 q (by simpa only [q,mul_zero,add_zero] using duo)) (BF9046 q band) a130 a330 a1011 (u2A q geo.tr.1) a30 a764 a9 a18 a115 a118 a127 a174 a175 (ujN q gFee pos) (ugA q bad) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a341 a346 a348 a519 a948
  ·exact uBo4 (z:=q) a300 (back77x140784 q (by simpa only [q,mul_zero,add_zero] using duo)) (boost77x241023 q (by simpa only [q,shift76] using prices)) a293 a347 (give52 q (by simpa only [q,shift76] using prices)) (uCFL q band) a30 a764 a9 a18 a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) (ugA q bad) a294 a298 a302 a307 a320 a327 a337 a341 a346 a348 a519 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBo5 (z:=q) (ug9 q b.p12) a130 a300 a330 (ujf q b.p13) (boost77x173531 q (by simpa only [q,shift76] using prices)) (boost77x241023 q (by simpa only [q,shift76] using prices)) a1010 (back77x140784 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a298 a341 a349 a293 a1130 (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a174 a175 (ujN q gFee pos) (ugL q bad) a294 a302 a307 a320 (ubz q pos) a331 a337 a346 a348 a519 a764 a948
  ·exact uBo6 (z:=q) a9 a300 (boost77x241091 q (by simpa only [q,shift76] using prices)) a739 (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (back77x140784 q (by simpa only [q,shift76] using duo)) (atom12 q gate.cross3) a298 a341 a349 a293 a1129 (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) (ugL q bad) a294 a302 a307 a320 a327 a337 a346 a348 a519 a764 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdM (z:=q) a30 (boost77x173531 q (by simpa only [q,shift76] using prices)) a130 a330 (atom11130 q gate.crossEven73x77) a1011 (u2A q geo.tr.1) (BF18176 q gate.crossEven75x77) (BF9017 q gate.crossEven75) a13 a115 a118 a127 a174 a175 (ujN q gFee pos) (ugK q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a739 a948
  ·exact uAdN (z:=q) a293 (atom140972 q gate.crossRear9) (uATb q band) a349 a764 (atom11130 q gate.crossEven73x77) (boost77x173531 q (by simpa only [q,mul_zero,add_zero] using prices)) a30 (BF9046 q band) (BF9017 q gate.crossEven75) a13 a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) (ugK q bad) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a739 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdO (z:=q) a298 (rate78i8x149360 q (by simpa only [q,shift76] using prices)) (boost77x173531 q (by simpa only [q,shift76] using prices)) (atom30 q fine512) (ueR q b.p17) (uiN q b.p16) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (uAvn q band) (Or.inr (Or.inr (lift78x231112 q (by simpa only [q,mul_zero,add_zero] using duo)))) (atom11130 q gate.crossEven73x77) a13 a115 a118 a127 a174 a175 (ujN q gFee pos) (ugJ q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a341 a348 a350 a739 a948
  ·exact uAdP (z:=q) (rate78i8x149360 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a13 a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) (ugJ q bad) a294 a300 a302 a307 a320 a327 a337 a341 a348 a350 a739 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBo7 (z:=q) a30 a300 (give52 q (by simpa only [q,shift76] using prices)) (back77x140784 q (by simpa only [q,mul_zero,add_zero] using duo)) (boost77x241023 q (by simpa only [q,shift76] using prices)) (uATb q band) a764 a9 a18 a115 a118 a127 a174 a175 (ujN q gFee pos) (ugC q bad) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a341 a346 a348 a519 a948
  ·exact uBo8 (z:=q) a30 a293 a300 (give52 q (by simpa only [q,shift76] using prices)) (back77x140784 q (by simpa only [q,mul_zero,add_zero] using duo)) (boost77x241023 q (by simpa only [q,shift76] using prices)) (uATb q band) a764 a9 a18 a115 a118 a127 a130 a134 a174 a175 (ujO q gFee neg) (ugC q bad) a294 a298 a302 a307 a320 a327 a337 a341 a346 a348 a519 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBo9 (z:=q) a739 a764 (uAyW q (by simpa only [q,shift76] using prices)) a13 a30 a127 a130 a134 a174 a175 (ujN q gFee pos) (ugE q bad) a275 a294 a302 a307 a320 (ubz q pos) a327 a337 a346 a348 a350 a519 a948
  ·exact uBpA (z:=q) a739 a764 (uAyW q (by simpa only [q,shift76] using prices)) a13 a30 a127 a130 a134 a140 a174 a175 (ujO q gFee neg) (ugE q bad) a275 a294 a302 a307 a320 a327 a333 a337 a346 a348 a350 a519 a948
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuC (z:=q) a115 a118 a298 (uAyW q (by simpa only [q,shift76] using prices)) a10 a19 a30 a127 a130 a134 a174 a175 (ujN q gFee pos) (ugB q bad) a294 a300 a302 a320 (ubz q pos) a327 a337 a346 a348 a350 a519 a948
  ·exact uBuD (z:=q) a298 a320 (uAyW q (by simpa only [q,shift76] using prices)) a10 a19 a30 a127 a130 a134 a140 a174 a175 (ujO q gFee neg) (ugB q bad) a294 a300 a302 a327 a333 a337 a346 a347 a348 a350 a519 a948
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpC (z:=q) a347 (guard77x9640 q gate.nqFour76) (atom4823 q badx6) (atom4824 q bad75) (ulDWide q b.n3 badx23) (uCJP q (by simpa only [q,shift76] using duo)) (LF5220 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) (give52 q (by simpa only [q,shift76] using prices)) a9 a18 a20 a30 a118 a130 a174 a175 (ujN q gFee pos) (uhRWide q b.n3 badx6) a294 a298 a300 a302 a307 a320 (ubz q pos) a330 a337 a346 a348 a349 a468 a519 a764 a948 a1129 a1010 a1111
  ·exact uBpD (z:=q) a347 (guard77x9640 q gate.nqFour76) (atom4823 q badx6) (atom4824 q bad75) a18 (uCJP q (by simpa only [q,shift76] using duo)) (useAtom78x5156 q bad75 b.n3) (LF5220 q (by simpa only [q,shift76] using spduo)) (ulDWide q b.n3 badx23) (uCIo q (by simpa only [q,shift76] using duo)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) (give52 q (by simpa only [q,shift76] using prices)) a9 a20 a30 a115 a118 a127 a130 a174 a175 (ujO q gFee neg) (uhRWide q b.n3 badx6) a293 a294 a298 a300 a302 a320 a331 a337 a346 a348 a349 a468 a519 a764 a948 a1130
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpE (z:=q) a331 a739 (ui6 q rfl) a13 a30 a127 a130 a134 a174 a175 (ujN q gFee pos) (ugj q badL) a294 a302 a307 a320 (ubz q pos) a327 a337 a346 a348 a350 a519 a764 a948
  ·exact uBpF (z:=q) a739 (ui6 q rfl) (uAyW q (by simpa only [q,shift76] using prices)) a13 a30 a127 a130 a134 a140 a174 a175 (ujO q gFee neg) (ugj q badL) a294 a302 a307 a320 a327 a333 a337 a346 a348 a350 a519 a764 a948
theorem uCYe {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d → 0≤d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 512 d C S74 → 0≤d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 512 d C → 0≤d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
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
 have a174:=um3 q cut
 have a175:=un3 q mn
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
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a398:=give52 q prices
 have a520:=uCJP q duo
 have a650:=uAfx q duo
 have a739:=uAAq q prices
 have a764:=uAFg q prices
 have a811:=uAyJ q duo
 have a948:=uyu q prices
 have a966:=uml q geo.tr.1
 have a987:=uAAn q geo.tr.2
 have a1014:=uATZ q geo.tr.1
 have a1062:=uAFD q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAts (z:=q) (boost77x241321 q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,gsp75 h⟩)) (atom11 q gate.crossFour73) (uAyW q prices) (uATb q band) a10 a19 a30 a115 a117 a126 a174 a175 (ujN q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a348 a349 a350 a764
  ·exact uAtt (z:=q) a337 (boost77x241321 q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,gsp75 h⟩)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a293 (uAyW q prices) (uATb q band) a10 a19 a30 a115 a117 a125 a126 a133 a174 a175 (ujO q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a764
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtu (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugb q bad) (ujN q gFee pos) a294 a298 a302 a307 a320 a331 a349 a350 a764 a948
  ·exact uAtv (z:=q) a19 a115 a118 a127 a130 a133 a174 a175 (ugb q bad) (ujO q gFee neg) a294 a297 a298 a304 a307 a320 a327 a346 a349 a350 a764 a948
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxb (z:=q) (urv q r.r2) (uoP q b.r1) (lift78x231908 q prices) (uCEj q band) (uiy q b.r0) (u3s q boostT) a327 a350 (uAgv q prices) (BF9003 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z => exact (Or.inr ⟨(LF6123 q J75 jf75 jp75),(LF6124 q J75 jf75 jp75)⟩)) a9 a19 a30 a115 a118 a122 a127 a130 a174 a175 (ujN q gFee pos) a293 a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a337 a346 a348 a349 a398 a520 a650 a739 a764 a811 a948 a1062 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBxc (z:=q) (back77x140784 q duo) (lift78x231908 q prices) (BF8051 q band) (bandU791444 q band) (uiy q b.r0) (unh q r.bn) a350 a331 (uAgv q prices) (u3s q boostT) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z => exact (Or.inr ⟨(LF6123 q J75 jf75 jp75),(LF6124 q J75 jf75 jp75)⟩)) a19 a30 a115 a118 a122 a127 a130 a133 a138 a174 a175 (ujO q gFee neg) a293 a294 a297 a298 a302 a304 a320 a327 a330 a337 a346 a348 a349 a398 a520 a650 a739 a764 a811 a948 a1062 a1014 a987 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a285:=uft q boost0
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
   have a350:=udt q b.n3
   have a650:=uAfx q duo
   have a811:=uAyJ q duo
   have a948:=uyu q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxd (z:=q) (atom4818 q bad8) (atom180567 q failB) (atom180591 q failB) (lift78x231908 q prices) (payJX518174 q prices) (BF9003 q geo.tr.2) (gridBand791150 q band) (uz4 q r.r5) (uiE q gn) (uAFg q prices) (atom4817 q failB) (ueh q b.n1) (atom2 q bad3) (uAgv q prices) (uf5 q r.tn) (umJ q ln) (atom7 q bad7) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (ufd q r.ha) (ufe q r.sn) (uml q geo.tr.1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z => exact (Or.inr ⟨(LF6123 q J75 jf75 jp75),(LF6124 q J75 jf75 jp75)⟩)) a117 (atom6 q bad6) (uAFD q band) (atom3 q bad4) a17 a30 a115 a118 a125 a126 a174 a175 (ujN q gFee pos) a285 a294 a295 a296 a306 a307 a312 a320 (ubz q pos) a331 a337 a348 a350 a650 a811 a948
   ·exact uBxe (z:=q) (atom180591 q failB) (atom180607 q failB) (uiE q gn) (payJX518174 q prices) (atom4817 q failB) (ueh q b.n1) (uAFg q prices) (uAgv q prices) (uej q band.cc) (uf5 q r.tn) (atom2 q bad3) (atom7 q bad7) (BF9041 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z => exact (Or.inr ⟨(LF6123 q J75 jf75 jp75),(LF6124 q J75 jf75 jp75)⟩)) a331 (atom6 q bad6) (uAFD q band) (atom3 q bad4) a17 a30 a115 a117 a118 a125 a126 a133 a174 a175 (ujO q gFee neg) a285 a294 a295 a296 a306 a307 a312 a320 a327 a337 a348 a350 a650 a811 a948
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a20:=atom20 q gate.wr72
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a175:=un3 q mn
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
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a469:=uCIo q duo
   have a650:=uAfx q duo
   have a948:=uyu q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxf (z:=q) (uf5 q r.tn) a305 a313 (udt q b.n3) (useAtom78x5003 q fit.range) (by change (23068672+((-12)*q.x10+((-44)*q.x14+((-27)*q.x15+((-60)*q.x17+(16*q.x18+((-22)*q.x19+((-120)*q.x4+((-112)*q.x5+52*q.x6)))))))))≤0;dsimp only [q];unfold lossE at le;linarith only [le]) (uAgv q prices) a9 a17 a20 a43 a115 a117 a118 a126 a174 a175 (ujN q gFee pos) (ugM q bad) a285 a294 a299 a302 a303 a307 a312 a320 a337 a341 a348 a469 a650 a948
   ·exact uBxg (z:=q) a17 a20 a43 a115 a117 a125 a126 a133 a174 a175 (ujO q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a341 a348 a650 a948
theorem uDfs {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d → 0≤d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 64 d C S74 → 0≤d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q triple
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a143:=ume q cut
 have a144:=uph q mn
 have a159:=usm q cutX
 have a166:=uARp q mFee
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
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a360:=give11 q (by simpa only [q,shift76] using duo)
 have a384:=give38 q (by simpa only [q,shift76] using prices)
 have a439:=give93 q (by simpa only [q,shift76] using duo)
 have a567:=uCJw q (by simpa only [q,shift76] using duo) rfl
 have a728:=uwx q (by simpa only [q,shift76] using prices)
 have a777:=uAgA q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpG (z:=q) a159 a298 a348 a360 (LF6018 q (by simpa only [q,shift76] using duo)) a8 a19 a65 a115 a118 a127 a130 a143 a144 a166 (ui2 q gFee pos) (ugS q bad) a294 a300 a302 a307 a320 a331 a346 a350 a567 a728
  ·exact uBpH (z:=q) a293 a298 a337 a348 a360 (LF6018 q (by simpa only [q,shift76] using duo)) a8 a19 a65 a115 a118 a127 a130 a143 a144 a166 (ui3 q gFee neg) (ugS q bad) a294 a300 a302 a307 a320 a331 a346 a350 a567 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpI (z:=q) a349 (uAxf q (by simpa only [q,shift76] using prices)) (LF6018 q (by simpa only [q,shift76] using duo)) (BF9015 q band) (BF9016 q band) a144 (atom18 q gate.short63) (give59 q (by simpa only [q,shift76] using prices)) a20 a65 a115 a118 a127 a130 a143 a159 a166 (ui2 q gFee pos) (uf9 q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a439 a728
  ·exact uBpJ (z:=q) a159 a349 (uAxf q (by simpa only [q,shift76] using prices)) (LF6018 q (by simpa only [q,shift76] using duo)) (BF9015 q band) (BF9016 q band) a134 a144 (atom18 q gate.short63) a327 (give59 q (by simpa only [q,shift76] using prices)) a20 a65 a115 a118 a127 a130 a143 a166 (ui3 q gFee neg) (uf9 q bad) a293 a294 a300 a302 a307 a320 a331 a337 a348 a439 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpK (z:=q) a360 (LF6018 q (by simpa only [q,shift76] using duo)) a12 (atom34 q bad) a65 a115 a118 a127 a130 a143 a144 a159 a166 (ui2 q gFee pos) a294 a300 a302 a320 a331 a346 a348 a350 a567 a728 a777
  ·exact uBpL (z:=q) a360 (LF6018 q (by simpa only [q,shift76] using duo)) a12 (atom34 q bad) a65 a115 a118 a127 a130 a134 a143 a144 a159 a166 (ui3 q gFee neg) a294 a300 a302 a320 a327 a346 a348 a350 a567 a728 a777
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpN (z:=q) a300 (give59 q (by simpa only [q,shift76] using prices)) (atom18 q gate.short63) (LF6018 q (by simpa only [q,shift76] using duo)) a9 a20 a65 a115 a118 a127 a130 a143 a144 a166 (ui2 q gFee pos) (ugA q bad) a294 a298 a302 a307 a320 a331 a346 a348 a567 a728
  ·exact uBpO (z:=q) a300 a331 (give59 q (by simpa only [q,shift76] using prices)) (atom18 q gate.short63) (LF6018 q (by simpa only [q,shift76] using duo)) a9 a20 a65 a115 a118 a127 a130 a134 a143 a144 a166 (ui3 q gFee neg) (ugA q bad) a294 a298 a302 a307 a320 a327 a346 a348 a567 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpP (z:=q) a777 (atom140972 q gate.crossRear9) (give59 q (by simpa only [q,shift76] using prices)) (uAxf q (by simpa only [q,shift76] using prices)) (LF6018 q (by simpa only [q,shift76] using duo)) (uCFM q band) (BF8022 q band) a12 (uoP q b.r1) a327 a333 a349 (atom11 q gate.crossFour73) a13 a65 a115 a118 a127 a130 a143 a144 a159 a166 (ui2 q gFee pos) (ugL q bad) a294 a298 a302 a307 a320 a331 a348 a439 a728
  ·exact uBpQ (z:=q) a777 (atom140972 q gate.crossRear9) a134 (give59 q (by simpa only [q,shift76] using prices)) (uAxf q (by simpa only [q,shift76] using prices)) (LF6018 q (by simpa only [q,shift76] using duo)) (uCFM q band) (BF8022 q band) a12 (uoP q b.r1) a327 a333 a349 (atom11 q gate.crossFour73) a13 a65 a115 a118 a127 a130 a143 a144 a159 a166 (ui3 q gFee neg) (ugL q bad) a294 a298 a302 a307 a320 a331 a348 a439 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpR (z:=q) a13 (LF6018 q (by simpa only [q,shift76] using duo)) a12 a65 a115 a118 a127 a130 a143 a144 a159 a166 (ui2 q gFee pos) (ugK q bad) a294 a300 a302 a307 a320 a331 a346 a348 a567 a728 a777
  ·exact uBpS (z:=q) a13 (LF6018 q (by simpa only [q,shift76] using duo)) a12 a65 a115 a118 a127 a130 a134 a143 a144 a159 a166 (ui3 q gFee neg) (ugK q bad) a294 a300 a302 a307 a320 a327 a346 a348 a567 a728 a777
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpT (z:=q) a360 (LF6018 q (by simpa only [q,shift76] using duo)) a12 a65 a115 a118 a127 a130 a143 a144 a159 a166 (ui2 q gFee pos) (ugJ q bad) a294 a300 a302 a320 a331 a346 a348 a350 a567 a728 a777
  ·exact uBpU (z:=q) a360 (LF6018 q (by simpa only [q,shift76] using duo)) a12 a65 a115 a118 a127 a130 a134 a143 a144 a159 a166 (ui3 q gFee neg) (ugJ q bad) a294 a300 a302 a320 a327 a346 a348 a350 a567 a728 a777
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpV (z:=q) a130 a159 a298 a728 (uAxf q (by simpa only [q,shift76] using prices)) (LF6018 q (by simpa only [q,shift76] using duo)) a9 a19 a20 a65 a115 a118 a127 a143 a144 a166 (ui2 q gFee pos) (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a346 a348 a384 a567
  ·exact uBpW (z:=q) a298 a337 a728 (uAxf q (by simpa only [q,shift76] using prices)) (LF6018 q (by simpa only [q,shift76] using duo)) a9 a19 a20 a65 a115 a118 a127 a130 a143 a166 (ui3 q gFee neg) (ugC q bad) a293 a294 a300 a302 a320 a331 a346 a348 a384 a567
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpY (z:=q) a349 (uAxf q (by simpa only [q,shift76] using prices)) a12 a13 a65 a127 a130 a134 a143 a144 a159 a166 (ui2 q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a348 a360 a384 a439 a728
  ·exact uBpZ (z:=q) a349 (uAxf q (by simpa only [q,shift76] using prices)) a12 a13 a65 a127 a130 a134 a140 a143 a144 a159 a166 (ui3 q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a348 a360 a384 a439 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuE (z:=q) (uAxf q (by simpa only [q,shift76] using prices)) a19 a65 a115 a118 a127 a130 a134 a143 a144 a159 a166 (ui2 q gFee pos) (ugB q bad) a294 a298 a302 a320 a327 a348 a349 a360 a439
  ·exact uBuF (z:=q) (uAxf q (by simpa only [q,shift76] using prices)) a19 a65 a115 a118 a127 a130 a134 a143 a144 a159 a166 (ui3 q gFee neg) (ugB q bad) a294 a298 a302 a320 a327 a348 a349 a360 a439
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpa (z:=q) (atom4822 q badx23) (LF6181 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF6182 q (by simpa only [q,mul_zero,add_zero] using duo)) (guard77x9642 q gate.cross22) (atom18 q gate.short63) a298 a293 (BF9019 q band) a130 a728 a9 (uAxf q (by simpa only [q,shift76] using prices)) (LF5221 q (by simpa only [q,shift76] using spduo)) (ulDWide q b.n3 badx23) (useAtom78x5156 q bad75 b.n3) a19 a20 a65 a115 a118 a127 a143 a144 a159 a166 (ui2 q gFee pos) (uhRWide q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a348 a349 a439
  ·exact uBpb (z:=q) (atom4822 q badx23) (guard77x9642 q gate.cross22) (uiN q b.p16) (LF6181 q (by simpa only [q,shift76] using prices)) a298 (LF6182 q (by simpa only [q,shift76] using duo)) (give59 q (by simpa only [q,shift76] using prices)) (ueC q b.p14) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9056 q band) (BF9005 q band) a144 a159 a728 a9 (uAxf q (by simpa only [q,shift76] using prices)) (LF5221 q (by simpa only [q,shift76] using spduo)) (ulDWide q b.n3 badx23) (useAtom78x5156 q bad75 b.n3) a19 a20 a65 a115 a118 a127 a130 a143 a166 (ui3 q gFee neg) (uhRWide q b.n3 badx6) a293 a294 a300 a302 a320 a331 a337 a348 a349 a439
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpc (z:=q) a293 a337 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (quadPrice76 q band) a300 (uAxf q (by simpa only [q,shift76] using prices)) a777 a331 a349 a12 a13 a65 a127 a130 a134 a143 a144 a159 a166 (ui2 q gFee pos) (ugj q badL) a294 a298 a302 a320 (ubz q pos) a327 a348 a360 a439 a728
  ·exact uBpd (z:=q) a293 a337 (atom140972 q gate.crossRear9) (quadPrice76 q band) a300 (uAxf q (by simpa only [q,shift76] using prices)) a777 (uwd q b.r2) (uoP q b.r1) a349 a12 a13 a65 a127 a130 a134 a140 a143 a144 a159 a166 (ui3 q gFee neg) (ugj q badL) a294 a298 a302 a320 a327 a333 a348 a360 a439 a728
theorem uCYf {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d → 0≤d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 64 d C S74 → 0≤d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a65:=atom65 q triple
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a143:=ume q cut
 have a144:=uph q mn
 have a159:=usm q cutX
 have a166:=uARp q mFee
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
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a360:=give11 q duo
 have a384:=give38 q prices
 have a439:=give93 q duo
 have a699:=uAxW q duo
 have a728:=uwx q prices
 have a924:=uAy7 q duo
 have a961:=uAgw q duo
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxh (z:=q) (BF8022 q band) (stairPrice77 q band) a293 a337 (ueC q b.p14) (BF9005 q band) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a65 a115 a117 a125 a126 a133 a143 a144 a159 a166 (ui2 q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a360 a728
  ·exact uBxi (z:=q) (BF8022 q band) (stairPrice77 q band) a293 a337 (ueC q b.p14) (BF9005 q band) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a65 a115 a117 a125 a126 a133 a143 a144 a159 a166 (ui3 q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a360 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxj (z:=q) a19 a65 a115 a118 a127 a130 a143 a144 (ui2 q gFee pos) (ugb q bad) a294 a297 a298 a307 a320 a331 a346 a349 a350 a728
  ·exact uAtw (z:=q) a19 a65 a115 a118 a127 a130 a133 a143 a144 (ui3 q gFee neg) (ugb q bad) a294 a297 a298 a304 a307 a320 a327 a346 a349 a350 a728
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxk (z:=q) (ug9 q b.p12) a130 (uoP q b.r1) a144 a327 (uiN q b.p16) (ujf q b.p13) (BF9002 q geo.tr.1) (LF6018 q duo) a65 a115 a118 a127 a143 a159 a166 (ui2 q gFee pos) a293 a294 a298 a302 a307 a320 a331 a337 a349 a350 a360 a384 a699 a728 a924 a961 (uhm q ⟨ht,bad⟩)
  ·exact uBxl (z:=q) a348 a65 a115 a118 a127 a130 a143 a166 (ui3 q gFee neg) a293 a294 a297 a298 a302 a320 a331 a337 a346 a349 a350 a360 a384 a439 a728 a924 a961 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=atom17 q failB
   have a65:=atom65 q triple
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a143:=ume q cut
   have a166:=uARp q mFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a298:=uf5 q r.tn
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a360:=give11 q duo
   have a699:=uAxW q duo
   have a924:=uAy7 q duo
   have a961:=uAgw q duo
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxm (z:=q) (ueC q b.p14) (atom180567 q failB) (quadPrice76 q band) (fourGrid78 q band) (lift78x177372 q duo) (boost77x152233 q duo) (uz4 q r.r5) (uk5 q r.r7) (umJ q ln) (atom4817 q failB) (atom4818 q bad8) (atom4821 q bad11) (uph q mn) (usm q cutX) (atom6 q bad6) (atom7 q bad7) (LF6018 q duo) (uADr q mv.roof.lphi) (uwx q prices) (uiE q gn) a125 a133 a327 (ueR q b.p17) (uoP q b.r1) (BF9019 q band) (ug9 q b.p12) a298 a331 (ujf q b.p13) (uiN q b.p16) (ujr q hoff) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (ug5 q rfl) (BF8003 q geo.tr.1) (atom0 q bad5) (atom2 q bad3) a17 a65 a115 a117 a118 a126 a143 a166 (ui2 q gFee pos) a285 a293 a294 a295 a296 a306 a312 a320 a337 a348 a350 a360 a699 a924 a961
   ·exact uBxn (z:=q) (umJ q ln) (uAxf q prices) (atom4818 q bad8) (atom4821 q bad11) (atom180567 q failB) (boost77x241209 q duo) (uiE q gn) (give38 q prices) (uwx q prices) (atom4817 q failB) (boost77x152233 q duo) (fourGrid78 q band) a118 a348 (atom6 q bad6) (atom7 q bad7) (LF6018 q duo) (BF9019 q band) (atom0 q bad5) (atom2 q bad3) a17 a65 a115 a117 a125 a126 a133 a143 a166 (ui3 q gFee neg) a285 a293 a294 a295 a296 a298 a306 a312 a320 a327 a331 a337 a350 a360 a924 a961
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a10:=atom10 q gate.crossFour68
   have a65:=atom65 q triple
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a143:=ume q cut
   have a144:=uph q mn
   have a166:=uARp q mFee
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a568:=uCJx q duo
   have a728:=uwx q prices
   have a961:=uAgw q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxo (z:=q) (ue8 q r.r3) (usm q cutX) (ufd q r.ha) (ufe q r.sn) (give38 q prices) (uAy7 q duo) (by change (-1)*q.back≤0;dsimp only [q];linarith only [mv.bn]) (ulq q jt) (LF6018 q duo) (uen q r.r4) a133 (uft q boost0) a293 a327 (ueI q band.xx) (ug5 q rfl) (give11 q duo) (useAtom78x5003 q fit.range) (uCJw q duo rfl) (uge q lm) (uiE q gn) (atom17 q failB) a10 a65 a115 a118 a125 a127 a130 a143 a144 a166 (ui2 q gFee pos) (ugM q bad) a294 a301 a302 a306 a307 a320 a331 a348 a350 a568 a728 a961
   ·exact uBxp (z:=q) (ufd q r.ha) (ufe q r.sn) (give38 q prices) (uAy7 q duo) (by change (-1)*q.back≤0;dsimp only [q];linarith only [mv.bn]) (ulq q jt) (LF6018 q duo) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ueI q band.xx) (ug5 q rfl) (give11 q duo) (useAtom78x5003 q fit.range) (uCJw q duo rfl) (uge q lm) (uiE q gn) (atom17 q failB) a10 a65 a115 a118 a125 a130 a133 a143 a166 (ui3 q gFee neg) (ugM q bad) a293 a294 a301 a302 a306 a307 a320 a327 a331 a348 a350 a568 a728 a961
theorem uDft {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d → 0≤d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 64 d C S74 → 0≤d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 64 d C → 0≤d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q triple
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a143:=ume q cut
 have a144:=uph q mn
 have a159:=usm q cutX
 have a264:=u1h q b.cor
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a405:=give59 q (by simpa only [q,shift76] using prices)
 have a440:=give94 q (by simpa only [q,shift76] using duo) rfl
 have a602:=uCKO q (by simpa only [q,shift76] using spduo)
 have a714:=uAxf q (by simpa only [q,shift76] using prices)
 have a728:=uwx q (by simpa only [q,shift76] using prices)
 have a777:=uAgA q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpe (z:=q) (give38 q (by simpa only [q,shift76] using prices)) (give95 q (by simpa only [q,shift76] using duo)) a8 a19 a65 a115 a118 a127 a130 a143 a144 a159 (uxe q mFee pos) (ui2 q gFee pos) (ugS q bad) a294 a300 a302 a307 a320 a331 a346 a350 a440 a728
  ·exact uBpf (z:=q) (give38 q (by simpa only [q,shift76] using prices)) (give95 q (by simpa only [q,shift76] using duo)) a8 a19 a65 a115 a118 a127 a130 a134 a143 a144 a159 (uxf q mFee neg) (ui3 q gFee neg) (ugS q bad) a294 a300 a302 a307 a320 a327 a346 a350 a440 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpg (z:=q) a130 a159 (atom18 q gate.short63) a714 a728 a298 (ueC q b.p14) (BF9015 q band) (BF9016 q band) a20 a65 a115 a118 a127 a143 a144 (ui2 q gFee pos) (uf9 q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a349 a405
  ·exact uBph (z:=q) a159 (atom18 q gate.short63) a714 a728 a298 (ueC q b.p14) (BF9015 q band) (BF9016 q band) a20 a65 a115 a118 a127 a130 a134 a143 a144 (ui3 q gFee neg) (uf9 q bad) a294 a300 a302 a307 a320 a327 a348 a349 a405
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpj (z:=q) (give95 q (by simpa only [q,shift76] using duo)) a12 (atom34 q bad) a65 a115 a118 a127 a130 a143 a144 a159 (uxe q mFee pos) (ui2 q gFee pos) a294 a300 a302 a307 a320 a331 a346 a348 a350 a440 a777
  ·exact uBpk (z:=q) (give95 q (by simpa only [q,shift76] using duo)) a12 (atom34 q bad) a65 a115 a118 a127 a130 a134 a143 a144 a159 (uxf q mFee neg) (ui3 q gFee neg) a294 a300 a302 a307 a320 a327 a346 a348 a350 a440 a777
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpl (z:=q) (atom18 q gate.short63) a405 (stairPrice77 q band) a8 a19 (give38 q (by simpa only [q,shift76] using prices)) a714 (uCFM q band) (BF8022 q band) (give95 q (by simpa only [q,shift76] using duo)) a9 a20 a65 a115 a118 a127 a130 a143 a144 a159 (uxe q mFee pos) (ui2 q gFee pos) (ugA q bad) a294 a298 a302 a307 a320 a331 a346 a348 a440 a728
  ·exact uBpm (z:=q) (atom18 q gate.short63) a405 (stairPrice77 q band) a8 a19 (give38 q (by simpa only [q,shift76] using prices)) a714 (uCFM q band) (BF8022 q band) (give95 q (by simpa only [q,shift76] using duo)) a9 a20 a65 a115 a118 a127 a130 a134 a143 a144 a159 (uxf q mFee neg) (ui3 q gFee neg) (ugA q bad) a294 a298 a302 a307 a320 a327 a346 a348 a440 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpn (z:=q) (atom140972 q gate.crossRear9) a300 (ueC q b.p14) a714 (uCFM q band) (BF8022 q band) a12 a159 a298 a777 (atom11 q gate.crossFour73) a13 a65 a115 a118 a127 a130 a143 a144 (ui2 q gFee pos) (ugL q bad) a294 a302 a307 a320 a331 a348 a349 a405 a728
  ·exact uBpo (z:=q) (atom140972 q gate.crossRear9) a300 (ueC q b.p14) a714 (uCFM q band) (BF8022 q band) a12 a159 a298 a777 (atom11 q gate.crossFour73) a13 a65 a115 a118 a127 a130 a134 a143 a144 (ui3 q gFee neg) (ugL q bad) a294 a302 a307 a320 a327 a348 a349 a405 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpp (z:=q) (give95 q (by simpa only [q,shift76] using duo)) a12 a65 a115 a118 a127 a130 a143 a144 a159 (uxe q mFee pos) (ui2 q gFee pos) (ugK q bad) a294 a300 a302 a307 a320 a331 a346 a348 a440 a728 a777
  ·exact uBpq (z:=q) (give95 q (by simpa only [q,shift76] using duo)) a12 a65 a115 a118 a127 a130 a134 a143 a144 a159 (uxf q mFee neg) (ui3 q gFee neg) (ugK q bad) a294 a300 a302 a307 a320 a327 a346 a348 a440 a728 a777
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpr (z:=q) (give95 q (by simpa only [q,shift76] using duo)) a12 a65 a115 a118 a127 a130 a143 a144 a159 (uxe q mFee pos) (ui2 q gFee pos) (ugJ q bad) a294 a300 a302 a307 a320 a331 a346 a348 a350 a440 a777
  ·exact uBps (z:=q) (give95 q (by simpa only [q,shift76] using duo)) a12 a65 a115 a118 a127 a130 a134 a143 a144 a159 (uxf q mFee neg) (ui3 q gFee neg) (ugJ q bad) a294 a300 a302 a307 a320 a327 a346 a348 a350 a440 a777
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpu (z:=q) (atom10 q gate.crossFour68) (ujf q b.p13) (quadPrice76 q band) (stairPrice77 q band) (ug9 q b.p12) (uwd q b.r2) a134 a327 (octPrice77 q band) (uiN q b.p16) (guard77x9642 q gate.cross22) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (ueC q b.p14) (uqA q b.hz) (give38 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (BF9005 q band) a19 a298 a350 a714 (uej q band.cc) (ueI q band.xx) (BF9015 q band) (BF9016 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl (LF6071 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75))) | d => exact (Or.inr (Or.inl (LF6072 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75)))) | z => exact (Or.inr (Or.inr (LF6073 q J75 jf75 (by simpa only [q,shift76] using jp75))))) a130 (give95 q (by simpa only [q,shift76] using duo)) a9 a20 a65 a115 a118 a127 a143 a144 a159 (uxe q mFee pos) (ui2 q gFee pos) (ugC q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a346 a348 a440 a728
  ·exact uBpv (z:=q) (atom18 q gate.short63) (boost77x241025 q (by simpa only [q,shift76] using prices)) (quadPrice76 q band) (stairPrice77 q band) (guard77x9642 q gate.cross22) (ueC q b.p14) (uqA q b.hz) (give38 q (by simpa only [q,shift76] using prices)) a405 (guard77x9640 q gate.nqFour76) (BF9005 q band) (octPrice77 q band) a19 a298 (uej q band.cc) a331 a350 a714 (ueI q band.xx) (BF9015 q band) (BF9016 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl (LF6071 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75))) | d => exact (Or.inr (Or.inl (LF6072 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75)))) | z => exact (Or.inr (Or.inr (LF6073 q J75 jf75 (by simpa only [q,shift76] using jp75))))) (give95 q (by simpa only [q,shift76] using duo)) a9 a20 a65 a115 a118 a127 a130 a134 a143 a144 a159 (uxf q mFee neg) (ui3 q gFee neg) (ugC q bad) a294 a300 a302 a307 a320 a327 a346 a348 a440 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpw (z:=q) a13 a65 a127 a130 a134 a143 a144 a159 (ui2 q gFee pos) a264 (ugE q bad) a294 a302 a320 (ubz q pos) a327 a348 a349 a350 a714 a728
  ·exact uBpx (z:=q) a13 a65 a127 a130 a134 a140 a143 a144 a159 (ui3 q gFee neg) a264 (ugE q bad) a294 a302 a320 a327 a333 a348 a349 a350 a714 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtg (z:=q) a19 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui2 q gFee pos) (ugB q bad) a294 a300 a302 a320 a327 a348 a350 a714 a728
  ·exact uAth (z:=q) a19 a65 a127 a130 a134 a140 a143 a144 a159 (ui3 q gFee neg) (ugB q bad) a294 a300 a302 a320 a327 a333 a348 a350 a714 a728
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpy (z:=q) a159 a714 (atom4822 q badx23) (atom4824 q bad75) (LF6181 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9642 q gate.cross22) (atom18 q gate.short63) (uej q band.cc) (BF9019 q band) a130 a298 a349 a9 (useAtom78x5156 q bad75 b.n3) (LF5221 q (by simpa only [q,shift76] using spduo)) a20 a65 a115 a118 a127 a143 a144 (ui2 q gFee pos) (ulDWide q b.n3 badx23) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a405 a602 a728
  ·exact uBpz (z:=q) a159 (atom4822 q badx23) (atom4824 q bad75) (guard77x9642 q gate.cross22) a714 (uiN q b.p16) (uej q band.cc) (ueI q band.xx) (LF6181 q (by simpa only [q,shift76] using prices)) (ueC q b.p14) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9056 q band) (BF9005 q band) a298 a349 a9 (useAtom78x5156 q bad75 b.n3) (LF5221 q (by simpa only [q,shift76] using spduo)) a20 a65 a115 a118 a127 a130 a143 a144 (ui3 q gFee neg) (ulDWide q b.n3 badx23) a294 a300 a302 a307 a320 a331 a348 a405 a602 a728
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp0 (z:=q) (uej q band.cc) a331 (ueI q band.xx) a405 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (quadPrice76 q band) a115 a118 a12 a777 a13 a65 a127 a130 a134 a143 a144 a159 (ui2 q gFee pos) (ugj q badL) a294 a300 a302 a320 (ubz q pos) a327 a348 a349 a350 a714 a728
  ·exact uBp1 (z:=q) (uej q band.cc) (ueI q band.xx) a405 (quadPrice76 q band) (fourGrid78 q band) (atom140972 q gate.crossRear9) (ug9 q b.p12) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) a12 a777 a13 a65 a127 a130 a134 a140 a143 a144 a159 (ui3 q gFee neg) (ugj q badL) a294 a300 a302 a320 a327 a333 a348 a349 a350 a714 a728
theorem uCYg {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d → 0≤d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 64 d C S74 → 0≤d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 64 d C → 0≤d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q triple
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a143:=ume q cut
 have a144:=uph q mn
 have a284:=unh q r.bn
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
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a405:=give59 q prices
 have a619:=uAw3 q duo
 have a728:=uwx q prices
 have a946:=uAUC q duo
 have a966:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtx (z:=q) (atom11 q gate.crossFour73) (ueC q b.p14) (uCFM q band) (BF8022 q band) a10 a19 a65 a115 a117 a125 a126 a133 a143 a144 (ui2 q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a728
  ·exact uAty (z:=q) (atom11 q gate.crossFour73) (ueC q b.p14) (uCFM q band) (BF8022 q band) a10 a19 a65 a115 a117 a125 a126 a133 a143 a144 (ui3 q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxq (z:=q) a19 a65 a115 a118 a127 a130 a143 a144 (ui2 q gFee pos) (ugb q bad) a294 a302 a307 a320 a331 a349 a350 a405 a728
  ·exact uBxr (z:=q) a19 a65 a115 a118 a127 a130 a133 a143 a144 (ui3 q gFee neg) (ugb q bad) a294 a302 a304 a307 a320 a327 a349 a350 a405 a728
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxs (z:=q) (stairPrice77 q band) a19 (urv q r.r2) (ui6 q ht) (LF6181 q prices) (rate78i6x184381 q duo) (octPrice77 q band) (fourGrid78 q band) (uoP q b.r1) (ueC q b.p14) (uAxf q prices) a966 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) (BF9008 q band) (BF9021 q band) (BF9009 q band) (BF9004 q band) (BF9019 q band) (BF9005 q band) (u3s q boostT) a348 a405 a728 a293 (ueI q band.xx) a350 (uAy9 q duo) (usm q (band.cut64x73 rfl).2) (uwd q b.r2) (uiy q b.r0) a327 (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF5069j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5070j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5071j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF5072j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5073j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF5074j q J75 jf75 jp75)))) (BF8017 q band) (BF8018 q band) (BF8019 q band) a20 a65 a115 a118 a122 a127 a130 a143 a144 (uxe q mFee pos) (ui2 q gFee pos) a284 a294 a297 a298 a302 a307 a320 (ubz q pos) a330 a331 a332 a346 a349 a619 a946 a966 (utf q ⟨ht,bad⟩)
  ·exact uBxt (z:=q) (boost77x241211 q duo) (rate78i6x184381 q duo) (atom8 q gate.cross15) (atom9 q gate.crossPlus73) (uqA q b.hz) (give38 q prices) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (uAxf q prices) a122 (uiz q b.r3) a330 (uwd q b.r2) a966 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) (BF9008 q band) (BF9004 q band) (BF9019 q band) (BF9005 q band) (uiy q b.r0) (u3s q boostT) a297 a346 a348 a728 a10 a331 (ueI q band.xx) (ueC q b.p14) a350 (give95 q duo) (uhS q b.p13) a405 (uAy9 q duo) (BF8020 q mv.roof.sh) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF5069j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5070j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5071j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF5072j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5073j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF5074j q J75 jf75 jp75)))) (BF8017 q band) (BF8021 q band) (BF8018 q band) (BF8019 q band) a20 a65 a115 a118 a127 a130 a133 a143 a144 (uxf q mFee neg) (ui3 q gFee neg) a284 a293 a294 a298 a302 a304 a307 a320 a327 a349 a619 a946 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·obtain ⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have cuts:=c64 rfl
    have jetE:JB+2*cash≤8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
    have gCash:4*sr+21*cash≤21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have mCash:2*mix+5*cash≤28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have triple:=band.triple64x73 rfl
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a17:=atom17 q failB
    have a65:=atom65 q triple
    have a114:=urv q r.r2
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a121:=uz4 q r.r5
    have a122:=ug9 q b.p12
    have a125:=ud8 q r.r0
    have a126:=uen q r.r4
    have a130:=ueR q b.p17
    have a133:=ueE q r.r6
    have a142:=uApP q cashmin
    have a143:=ume q cut
    have a144:=uph q mn
    have a282:=uApT q jetE
    have a285:=uft q boost0
    have a286:=u3s q boostT
    have a293:=uej q band.cc
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a298:=uf5 q r.tn
    have a303:=uiE q gn
    have a305:=ufd q r.ha
    have a306:=ug3 q jn
    have a312:=uge q lm
    have a313:=ufe q r.sn
    have a320:=udX q b.p9
    have a327:=udY q b.p16
    have a330:=uiN q b.p16
    have a331:=ud3 q b.p8
    have a332:=ujf q b.p13
    have a341:=ueC q b.p14
    have a348:=udh q b.n0
    have a349:=ueh q b.n1
    have a350:=udt q b.n3
    have a459:=uCIl q jetPay
    have a615:=uCKU q jetPay
    have a616:=uCKV q jetPay
    have a619:=uAw3 q duo
    have a644:=uCKf q jetPay
    have a648:=uCKj q jetPay
    have a651:=uCKk q jetPay
    have a728:=uwx q prices
    have a927:=uAy9 q duo
    have a946:=uAUC q duo
    have a1001:=uqG q geo.tr.1
    have a1067:=uCFM q band
    have a1068:=uCFN q band
    have a1069:=uCFO q cuts
    have a1070:=uCFP q cuts
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBxy (z:=q) (atom180567 q failB) (boost77x241211 q duo) (atom791719 q failB) (atom792419 q failB) (atom792422 q failB) (layer795059 q cuts) (atom180591 q failB) (lift78x183386 q jetPay) (atom4821 q bad11) (uADr q r.r1) a133 (uk5 q r.r7) a327 (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (atom4817 q failB) (atom4818 q bad8) (atom4819 q bad9) (udr q b.p10) (uml q geo.tr.1) a1001 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9008 q band) (BF9019 q band) (BF9005 q band) (ujs q r.ixn) (unh q r.bn) (udy q r.un) (umJ q ln) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) (LF5098 q jetPay) (uml q geo.tr.1) a1001 a1069 a1070 (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8022 q band) (BF8025 q band) (BF8026 q band) (BF8023 q band) (BF8027 q gate.crossCubic) (BF8017 q band) (BF8019 q band) (BF8028 q band) (BF8029 q (c64 rfl)) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a65 a114 a115 a117 a121 a122 a125 a126 a130 a142 a143 a144 (uxe q mFee pos) (ui2 q gFee pos) a282 a285 a286 (uAZp q mCash pos) (uAZq q gCash pos) a293 a294 a295 a296 a298 a303 a305 a306 a312 a313 a320 (ubz q pos) a330 a331 a332 a341 a348 a349 a350 a459 a615 a616 a619 a644 a648 a651 a728 a927 a1067 a1068 a1001 a1069
    ·exact uBxz (z:=q) a114 (uADq q r.hb) a122 (uiy q b.r0) (u1h q b.cor) (LF6181 q prices) (lift78x183386 q jetPay) (boost77x241211 q duo) (atom791719 q failB) (atom792411 q failB) (atom792416 q failB) (atom792419 q failB) (atom792422 q failB) (atom792426 q failB) (fourGrid78 q band) (gridBand791102 q band) (gridBand791105 q band) (rect795009 q band) (cube795019 q cuts) (tri795029 q cuts) (wide795039 q band) (sq795049 q cuts) (layer795059 q cuts) (gain795069 q cuts) (mid795079 q cuts) (sixteen795089 q cuts) (atom180567 q failB) (atom180591 q failB) (lift78x231850 q jetPay) (lift78x231851 q jetPay) (triJoint78 q cuts) (atom4820 q bad10) (atom4821 q bad11) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (atom4817 q failB) (atom4818 q bad8) (atom4819 q bad9) a130 (uhS q b.p13) a330 (uADr q mv.roof.lphi) a121 (uml q geo.tr.1) (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9004 q band) (BF9005 q band) (udy q r.un) a331 (ujs q r.ixn) (umJ q ln) (unh q r.bn) a341 (atom46 q fit.high) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (ueI q band.xx) a927 (uAxf q prices) (udr q b.p10) a285 (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) (LF5098 q jetPay) (LF5124 q jetPay) (BF8022 q band) (BF8030 q band) (BF8025 q band) (BF8026 q band) (BF8017 q band) (BF8021 q band) (BF8018 q band) (BF8031 q band) (BF8029 q (c64 rfl)) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a65 a115 a117 a125 a126 a133 a142 a143 a144 (uxf q mFee neg) (ui3 q gFee neg) a282 a286 (uApU q gCash neg) a293 a294 a295 a296 a298 a303 a305 a306 a312 a313 a320 a327 a348 a349 a350 a459 a615 a644 a651 a728 a946 a1068 a1070
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have jetD:JB+cash≤4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have triple:=band.triple64x73 rfl
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a17:=atom17 q failB
    have a65:=atom65 q triple
    have a114:=urv q r.r2
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a121:=uz4 q r.r5
    have a122:=ug9 q b.p12
    have a125:=ud8 q r.r0
    have a126:=uen q r.r4
    have a130:=ueR q b.p17
    have a133:=ueE q r.r6
    have a142:=uApP q cashmin
    have a143:=ume q cut
    have a144:=uph q mn
    have a281:=uApS q jetD
    have a286:=u3s q boostT
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a303:=uiE q gn
    have a305:=ufd q r.ha
    have a306:=ug3 q jn
    have a307:=ueb q band.cap
    have a312:=uge q lm
    have a313:=ufe q r.sn
    have a320:=udX q b.p9
    have a327:=udY q b.p16
    have a330:=uiN q b.p16
    have a331:=ud3 q b.p8
    have a332:=ujf q b.p13
    have a348:=udh q b.n0
    have a350:=udt q b.n3
    have a617:=uCKW q jetPay
    have a966:=uml q geo.tr.1
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBxw (z:=q) (atom4821 q bad11) (atom180567 q failB) (atom180591 q failB) (lift20x242346 q jetPay) (atom10 q gate.crossFour68) (uADr q r.r1) (uk5 q r.r7) (unh q r.bn) (ugu q r.ht) (udy q r.un) (uAxf q prices) (uAUC q duo) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (LF6189i q jetPay) (atom4817 q failB) (atom4818 q bad8) (umJ q ln) (ueC q b.p14) (BF9015 q band) (BF9019 q band) a115 a125 a133 (uoP q b.r1) (uft q boost0) a320 a327 (uwx q prices) (uAy9 q duo) (atom2 q bad3) (udr q b.p10) (atom6 q bad6) (LF5073 q jetPay) (uf5 q r.tn) (ueh q b.n1) (uid q gm) (LF5088 q jetPay) (uej q band.cc) (ueI q band.xx) (LF5072 q jetPay) (usm q (band.cut64x73 rfl).2) (uCFM q band) (uCFO q (c64 rfl)) (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8022 q band) (BF8023 q band) (atom0 q bad5) (atom1 q bad1) (atom7 q bad7) a17 a65 a114 a117 a121 a122 a126 a130 a142 a143 a144 (uxe q mFee pos) (ui2 q gFee pos) a281 a286 a294 a295 a303 a305 a306 a307 a312 a313 (ubz q pos) a330 a331 a332 a348 a350 a617 a966
    ·exact uBxx (z:=q) (atom35 q fit.volume) (uADq q r.hb) (uiy q b.r0) (ury q ri) (uBUD q (by dsimp only [q];linear_combination m0 rfl) neg) (uApU q (by dsimp only [q];linear_combination g0) neg) (udy q r.un) (ujs q r.ixn) (give59 q prices) (atom4820 q bad10) (atom4821 q bad11) (LF6189i q jetPay) (atom180567 q failB) (atom180591 q failB) (atom180607 q failB) (boost77x241025 q prices) (boost77x241048 q prices) (boost77x241211 q duo) (boost77x241317 q jetPay) (atom791719 q failB) (atom791729 q failB) (atom792416 q failB) (atom792419 q failB) (atom792422 q failB) (atom792426 q failB) (fourGrid78 q band) (split145002 q gate.cross145002) (split145014 q gate.cross145014) (gridBand791102 q band) (hasse794264 q (rebate.2.2 rfl) neg) (cube795019 q (c64 rfl)) (tri795029 q (c64 rfl)) (sq795049 q (c64 rfl)) (lift20x242346 q jetPay) (lift20x242347 q jetPay) (atom8 q gate.cross15) (uk5 q r.r7) (ugu q r.ht) (uAxf q prices) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (atom4817 q failB) (atom4818 q bad8) (umJ q ln) (usm q (band.cut64x73 rfl).2) a130 (uft q boost0) (uAy9 q duo) (uCFM q band) (uCFO q (c64 rfl)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9004 q band) (BF9019 q band) (udr q b.p10) (uej q band.cc) (atom6 q bad6) (uwx q prices) (LF5073 q jetPay) (ueC q b.p14) (uf5 q r.tn) a331 (ueh q b.n1) (uid q gm) (atom2 q bad3) (LF5088 q jetPay) (ueI q band.xx) (LF5072 q jetPay) a121 a122 (uADr q mv.roof.lphi) (uhS q b.p13) a966 (uCFM q band) (uCFN q band) (uCFO q (c64 rfl)) (BF8020 q mv.roof.sh) (BF8022 q band) (BF8017 q band) (BF8021 q band) (BF8018 q band) (BF8019 q band) (BF8024 q band) (atom0 q bad5) (atom1 q bad1) (atom7 q bad7) a17 a65 a115 a117 a125 a126 a133 a142 a143 a144 (uxf q mFee neg) (ui3 q gFee neg) a281 a286 a294 a295 a303 a305 a306 a307 a312 a313 a320 a327 a348 a350 a617
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have triple:=band.triple64x73 rfl
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a17:=atom17 q failB
    have a65:=atom65 q triple
    have a115:=udf q b.p15
    have a117:=ue8 q r.r3
    have a118:=udr q b.p10
    have a125:=ud8 q r.r0
    have a126:=uen q r.r4
    have a133:=ueE q r.r6
    have a285:=uft q boost0
    have a293:=uej q band.cc
    have a294:=udW q r.dn
    have a295:=uiY q bound
    have a296:=uid q gm
    have a305:=ufd q r.ha
    have a306:=ug3 q jn
    have a311:=umJ q ln
    have a312:=uge q lm
    have a313:=ufe q r.sn
    have a320:=udX q b.p9
    have a327:=udY q b.p16
    have a337:=ueI q band.xx
    have a341:=ueC q b.p14
    have a348:=udh q b.n0
    have a349:=ueh q b.n1
    have a350:=udt q b.n3
    have a606:=uCKQ q jetPay
    have a723:=uCLM q jetPay
    have a728:=uwx q prices
    have a927:=uAy9 q duo
    have a946:=uAUC q duo
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBx0 (z:=q) (uz4 q r.r5) (ume q cut) (u3s q boostT) (ueb q band.cap) (uiN q b.p16) (ujf q b.p13) (atom0 q bad5) (atom1 q bad1) (LF5074 q jetPay) (uqG q geo.tr.1) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a65 a115 a117 a126 (uxe q mFee pos) (ui2 q gFee pos) a285 a293 a295 a296 a305 a306 a312 a313 a320 a337 a341 a348 a349 a723 a728 a927 a946
    ·exact uBx1 (z:=q) (atom2 q bad3) (u3s q boostT) (atom4817 q failB) (atom4818 q bad8) (uf5 q r.tn) a305 (ueb q band.cap) a313 (uge q lm) (uiE q gn) (atom7 q bad7) (LF5074 q jetPay) (atom6 q bad6) a17 a65 a115 a117 a118 a125 a126 a133 (uxf q mFee neg) (ui3 q gFee neg) a293 a294 a295 a296 a306 a311 a320 a327 a337 a341 a348 a349 a350 a606 a723 a728
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a10:=atom10 q gate.crossFour68
   have a65:=atom65 q triple
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a143:=ume q cut
   have a144:=uph q mn
   have a159:=usm q cutX
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a441:=give95 q duo
   have a728:=uwx q prices
   have a946:=uAUC q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxu (z:=q) (unh q r.bn) (useAtom78x5003 q fit.range) a10 a65 a115 a118 a125 a127 a130 a143 a144 a159 (uxe q mFee pos) (ui2 q gFee pos) (ugM q bad) a294 a301 a302 a306 a307 a320 a331 a348 a350 a441 a728 a946
   ·exact uBxv (z:=q) (unh q r.bn) a331 (useAtom78x5003 q fit.range) a10 a65 a115 a118 a125 a127 a130 a133 a143 a144 a159 (uxf q mFee neg) (ui3 q gFee neg) (ugM q bad) a294 a301 a302 a306 a307 a320 a327 a348 a350 a441 a728 a946
end ProximityPrize.SubmissionBinaryLower.ucl
