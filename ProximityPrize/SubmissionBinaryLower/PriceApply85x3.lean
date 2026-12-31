import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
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
import ProximityPrize.SubmissionBinaryLower.PriceLift85x11
import ProximityPrize.SubmissionBinaryLower.PriceLift85x5
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.PriceLift85x0
import ProximityPrize.SubmissionBinaryLower.PriceLift85x1
import ProximityPrize.SubmissionBinaryLower.PriceLift85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85x2
import ProximityPrize.SubmissionBinaryLower.PriceLift85x3
import ProximityPrize.SubmissionBinaryLower.PriceLift85x4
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
private theorem useAtom78x5043 (q:Site74) (h:q.x4+q.x5≤20272) : F5043 q:=by
 change ((-20272)+(q.x4+q.x5))≤0
 linarith only[h]
private theorem useAtom78x5156 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))≤2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0≤q.x6) : F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))≤0
 linarith only[h,nn]
private theorem useAtom78x5237 (q:Site74) (h:2*q.x1+4*(q.x4+q.x5)<3*q.x27+32500) : F5237 q:=by
 change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0
 linarith only[h]
private theorem shift76 (d:Line53) (g:ℤ): d.total g 0 0 = d.total g 0 (2*0+0):=by norm_num
theorem stf128 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine128:=band.fine (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q fine128
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a185:=uARs q tFee
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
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
 have a394:=give48 q (by simpa only [q,shift76] using prices)
 have a396:=give50 q (by simpa only [q,shift76] using prices)
 have a479:=uCIv q (by simpa only [q,shift76] using prices) rfl (by norm_num [q])
 have a483:=uCIx q (by simpa only [q,shift76] using prices) rfl
 have a497:=uCI9 q (by simpa only [q,shift76] using prices) rfl
 have a503:=uCJD q (by simpa only [q,shift76] using prices) rfl
 have a514:=uCJL q (by simpa only [q,shift76] using prices) rfl
 have a599:=uCKL q (by simpa only [q,shift76] using spprices)
 have a781:=uCLc q (by simpa only [q,shift76] using prices)
 have a835:=uAyX q (by simpa only [q,shift76] using prices)
 have a854:=uAgO q (by simpa only [q,shift76] using prices)
 have a859:=uAgR q (by simpa only [q,shift76] using prices)
 have a866:=uAyh q (by simpa only [q,shift76] using prices)
 have a904:=uAgj q (by simpa only [q,shift76] using prices)
 have a922:=uAy6 q (by simpa only [q,shift76] using prices)
 have a966:=uml q geo.tr.1
 have a994:=uww q geo.tr.2
 have a1001:=uqG q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1079:=uAvb q band
 have a1080:=uAAm q band
 have a1081:=uAet q band
 have a1098:=uCFg q band
 have a1099:=uvs q geo.tr.1
 have a1100:=uCFh q band
 have a1101:=uCFi q band
 have a1102:=uCFj q band
 have a1103:=uCFk q band
 have a1104:=uCFl q band
 have a1105:=uAve q band
 have a1106:=uCFm q band
 have a1107:=uCFn q band
 have a1108:=uCFo q band
 have a1109:=uCFp q band
 constructor
 ·by_contra! bad
  exact uB2c (z:=q) a28 (LF6022 q (by simpa only [q,shift76] using prices)) (atom8 q gate.cross15) (uCJM q (by simpa only [q,shift76] using prices)) a10 a19 a115 a118 a127 a130 a151 a185 (ugS q bad) a293 a294 a300 a302 a307 a320 a331 a346 a348 a483 a514 a866
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2d (z:=q) a1081 (atom18 q gate.short63) (LF6022 q (by simpa only [q,shift76] using prices)) (BF9020 q band) a20 a28 a118 a122 a127 a130 a134 a139 a151 a152 a185 (uf9 q bad) a294 a300 a302 a320 (ubz q pos) a327 a330 a331 a348 a349 a394 a854 a904 a922 a1098 a1080 a1099 a1011
  ·exact uB2e (z:=q) (uqA q b.hz) (guard77x9642 q gate.cross22) (u0O q band) (uCEm q band) (atom18 q gate.short63) (LF6022 q (by simpa only [q,shift76] using prices)) a1081 a1105 a20 a28 a115 a118 a127 a130 a151 a185 (uf9 q bad) a293 a294 a300 a302 a320 a331 a341 a348 a349 a394 a854 a904 a922 a1100 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2f (z:=q) a122 a330 a332 a341 (LF6022 q (by simpa only [q,shift76] using prices)) a966 (BF8048 q band) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a152 a28 a13 (atom34 q bad) a115 a118 a127 a130 a151 a185 a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a345 a348 a350 a479 a781 a866
  ·exact uB2g (z:=q) a341 (LF6022 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (uCEl q band) (uCEm q band) (atom12 q gate.cross3) a28 a13 (atom34 q bad) a115 a118 a127 a130 a134 a151 a185 a293 a294 a300 a302 a307 a320 a327 a337 a345 a348 a350 a479 a781 a866
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2h (z:=q) a332 a966 (BF8048 q band) a293 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9018 q band) a348 (LF6022 q (by simpa only [q,shift76] using prices)) (uwd q b.r2) (atom18 q gate.short63) a307 a922 (uf5 q le_rfl) a341 a1079 (uCJM q (by simpa only [q,shift76] using prices)) a9 a20 a28 a115 a118 a122 a127 a130 a134 a139 a151 a152 a185 (ugA q bad) a294 a300 a302 a320 (ubz q pos) a327 a330 a331 a346 a483 a497 a503 a514 a854 a859 a904 a1101 a1080 a1099 a1011
  ·exact uB2i (z:=q) (uAFF q band) (BF8048 q band) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9018 q band) a348 (LF6022 q (by simpa only [q,shift76] using prices)) (atom18 q gate.short63) a307 a922 (uf5 q le_rfl) (uCJM q (by simpa only [q,shift76] using prices)) a9 a20 a28 a115 a118 a127 a130 a151 a185 (ugA q bad) a293 a294 a300 a302 a320 a331 a341 a346 a483 a497 a503 a514 a854 a859 a904 a1102 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2j (z:=q) (LF6240 q (by simpa only [q,shift76] using prices)) a966 (u0O q band) (BF8048 q band) (BF9039 q band) a134 a781 (atom140972 q gate.crossRear9) a122 a330 a332 (LF6022 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (u2A q geo.tr.1) a349 a854 a1079 (atom12 q gate.cross3) a13 a28 a293 a341 a922 a130 a1100 (atom11 q gate.crossFour73) a115 a118 a127 a151 a152 a185 (ugL q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a345 a348 a394 a396 a479 a904
  ·exact uB2k (z:=q) (uAez q band) (u0O q band) (BF8048 q band) (BF9039 q band) (LF6240 q (by simpa only [q,shift76] using prices)) a781 (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) a349 a854 (LF6022 q (by simpa only [q,shift76] using prices)) a1079 a1080 (atom12 q gate.cross3) a13 a28 a331 a341 a922 a1100 (atom11 q gate.crossFour73) a115 a118 a127 a130 a134 a151 a185 (ugL q bad) a293 a294 a300 a302 a307 a320 a327 a337 a345 a348 a394 a396 a479 a904
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2l (z:=q) a134 a327 a349 (atom140972 q gate.crossRear9) (boost77x241159 q (by simpa only [q,shift76] using spprices)) (atom11130 q gate.crossEven73x77) (uf5 q le_rfl) (LF6240 q (by simpa only [q,shift76] using prices)) (LF6022 q (by simpa only [q,shift76] using prices)) a922 a293 (atom12 q gate.cross3) a350 (BF9028 q band) (BF9017 q gate.crossEven75) a127 a28 a331 a859 a13 a115 a118 a130 a151 a152 a185 (ugK q bad) a294 a300 a302 a307 a320 (ubz q pos) a337 a341 a345 a348 a479 a781 a866
  ·exact uB2m (z:=q) a349 (atom140972 q gate.crossRear9) (boost77x241159 q (by simpa only [q,shift76] using spprices)) (BF9028 q band) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) (LF6022 q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) (LF6240 q (by simpa only [q,shift76] using prices)) a152 a331 a922 a350 a1104 (BF9020 q band) (BF9017 q gate.crossEven75) a28 a859 a13 a115 a118 a127 a130 a134 a151 a185 (ugK q bad) a293 a294 a300 a302 a307 a320 a327 a337 a341 a345 a348 a479 a781 a866
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2n (z:=q) a122 (uwd q b.r2) a134 a139 a293 (uf5 q (le_refl 0)) a327 a349 a922 (LF6240 q (by simpa only [q,shift76] using prices)) (atom140972 q gate.crossRear9) (boost77x241159 q (by simpa only [q,shift76] using spprices)) (uCEm q band) (BF9039 q band) (BF18176 q gate.crossEven75x77)  a330 (LF6022 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a1011 (u2A q geo.tr.1) (uCEl q band) (BF9017 q gate.crossEven75) (atom12 q gate.cross3) a152 a28 a13 a115 a118 a127 a130 a151 a185 (ugJ q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a345 a348 a350 a479 a781 a866
  ·exact uB2o (z:=q) a349 a854 a922 (LF6240 q (by simpa only [q,shift76] using prices)) (atom140972 q gate.crossRear9) (boost77x241159 q (by simpa only [q,shift76] using spprices)) (atom11130 q gate.crossEven73x77) a152 (uf5 q (le_refl 0)) a331 a341 (LF6022 q (by simpa only [q,shift76] using prices)) (uCEl q band) a1080 (BF9017 q gate.crossEven75) (atom12 q gate.cross3) a28 a13 a115 a118 a127 a130 a134 a151 a185 (ugJ q bad) a293 a294 a300 a302 a307 a320 a327 a337 a345 a348 a350 a479 a781 a866
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2p (z:=q) a331 a332 (u0O q band) a122 a139 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9018 q band) a19 a28 (uf5 q le_rfl) (LF6022 q (by simpa only [q,shift76] using prices)) a341 a307 a115 a127 a134 a327 a1080 (uCJM q (by simpa only [q,shift76] using prices)) a9 a20 a118 a130 a151 a152 a185 (ugC q bad) a293 a294 a300 a302 a320 (ubz q pos) a330 a346 a348 a483 a497 a503 a514 a904 a1103 a1104 a1079 a1105 a1080 a1099 a1011
  ·exact uB2q (z:=q) (atom18 q gate.short63) (boost77x241061 q (by simpa only [q,shift76] using prices)) (u0O q band) a19 a28 (uf5 q le_rfl) (LF6022 q (by simpa only [q,shift76] using prices)) a307 (BF9018 q band) (uCJM q (by simpa only [q,shift76] using prices)) a9 a20 a115 a118 a127 a130 a151 a185 (ugC q bad) a293 a294 a300 a302 a320 a331 a341 a346 a348 a483 a497 a503 a514 a904 a1106 a1107 a1079 a1108
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2r (z:=q) a13 a28 a127 a130 a134 a151 a152 (ugE q bad) a294 a300 a302 (ukz q fee pos) a320 (ubz q pos) a327 a348 a350 a781 a854 a859
  ·exact uB2s (z:=q) a13 a28 a127 a134 a140 a151 a152 a185 (ugE q bad) a294 a300 a302 a320 a327 a333 a348 a350 a781 a835 a854 a859
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtS (z:=q) (ui6 q rfl) a10 a19 a28 a127 a130 a134 a151 a152 (ugB q bad) a294 a302 (ukz q fee pos) a320 (ubz q pos) a327 a346 a348 a350 a483 a854 a904
  ·exact uBtT (z:=q) (ui6 q rfl) a10 a19 a28 a127 a130 a134 a140 a151 a152 a185 (ugB q bad) a294 a302 a320 a327 a333 a346 a348 a350 a483 a854 a904
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2t (z:=q) (atom4822 q badx23) (atom4824 q bad75) (LF6022 q (by simpa only [q,shift76] using prices)) a293 a341 (BF9018 q band) (useAtom78x5156 q bad75 b.n3) (atom18 q gate.short63) a28 a20 a115 a118 a122 a127 a130 a134 a139 a151 a152 a185 (ulDWide q b.n3 badx23) a294 a300 a302 a320 (ubz q pos) a327 a330 a331 a348 a349 a394 a599 a854 a904 a922 a1109 a1080 a1081 a966 a1011
  ·exact uB2u (z:=q) (LF6022 q (by simpa only [q,shift76] using prices)) (atom4822 q badx23) (atom4824 q bad75) (BF9018 q band) (useAtom78x5156 q bad75 b.n3) (atom18 q gate.short63) a28 a20 a115 a118 a122 a127 a130 a134 a139 a151 a152 a185 (ulDWide q b.n3 badx23) a293 a294 a300 a302 a320 (u6I q neg) a327 a330 a331 a332 a341 a348 a349 a394 a599 a854 a904 a922 a1109 a1080 a1081 a1001 a994
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2v (z:=q) (atom140972 q gate.crossRear9) (lift20x250040 q (by simpa only [q,shift76] using spprices)) (split145014 q gate.cross145014) a185 a331 a859 a13 a28 a127 a130 a134 a151 a152 (ugj q badL) a294 a300 a302 (ukz q fee pos) a320 (ubz q pos) a327 a337 a345 a348 a479 a781 a854 a904
  ·exact uB2w (z:=q) a122 a130 a293 a307 a349 a922 (LF6022 q (by simpa only [q,shift76] using prices)) (LF6240 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (uAAm q band) a1099 (BF8048 q band) a394 a13 a28 a127 a134 a140 a151 a152 a185 (ugj q badL) a294 a300 a302 a320 a327 a333 a348 a781 a835 a854 a859 a904
theorem uCYG {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine128:=band.fine (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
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
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a185:=uARs q tFee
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
 have a394:=give48 q prices
 have a493:=uAwa q prices
 have a586:=uAfq q prices
 have a607:=uAwy q prices
 have a835:=uAyX q prices
 have a854:=uAgO q prices
 have a859:=uAgR q prices
 have a866:=uAyh q prices
 have a904:=uAgj q prices
 have a921:=uAy5 q prices
 have a922:=uAy6 q prices
 have a968:=uAez q band
 have a969:=uAFF q band
 have a970:=u0O q band
 have a999:=uCGJ q band
 have a1000:=uAep q band
 have a1001:=uqG q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done79 (z:=q) a130 a330 (lift78x231606 q prices) (lift20x250040 q spprices) a1001 (BF9003 q geo.tr.2) (BF9039 q band) (row68950 q band) (BF9018 q band) (BF9028 q band) (uqA q b.hz) a866 a904 a922 (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) (LF6022 q prices) (LF6023 q prices) a859 a293 a341 a307 a125 a133 a327 a968 a970 a10 a19 a28 a115 a117 a126 a151 a152 a185 (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 (ubz q pos) a348 a349 a350 a835 a854
  ·exact done80 (z:=q) (lift20x250040 q spprices) (row68950 q band) (ugD78a q mv.dn mv.tn bad) (lift78x231606 q prices) (BF9028 q band) (uqA q b.hz) a866 a904 a922 (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) (LF6022 q prices) (LF6023 q prices) a859 a341 a307 a968 a970 a10 a19 a28 a115 a117 a125 a126 a133 a151 a185 (ugDOld77 q mv.dn mv.tn bad) a293 a301 a302 a305 a313 a320 a327 a348 a349 a350 a835 a854
 ·by_contra! bad
  exact done81 (z:=q) a19 a28 a115 a118 a127 a130 a151 a185 (ugb q bad) a293 a294 a302 a307 a320 a331 a349 a350 a854 a866
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done82 (z:=q) (uoP q b.r1) (lift20x232720 q prices) (lift20x250040 q spprices) (lift20x250041 q prices) (uCGA q band) (LF6174 q prices) (LF6146 q prices) (LF6022 q prices) (LF6023 q prices) a152 (uiy q b.r0) a1001 a28 a114 a115 a118 a122 a127 a130 a151 a185 a293 a294 a297 a298 a302 a307 (ukz q fee pos) a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a348 a349 a350 a394 a493 a586 a607 a854 a859 a904 a921 a922 a999 a968 a1000 a970 a1001 (uhm q ⟨ht,bad⟩)
  ·exact done83 (z:=q) a122 (uiy q b.r0) (uoP q b.r1) a152 a327 a332 (lift20x232720 q prices) (lift20x250040 q spprices) (lift20x250041 q prices) (uCGA q band) a1001 (LF6147 q prices) (LF6148 q prices) (LF6174 q prices) (LF6146 q prices) a922 (LF6022 q prices) (LF6023 q prices) (BF9038 q band) (BF9044 q band) (BF9049 q band) (BF9055 q band) (BF9050 q band) (LF5277 q prices) a28 a115 a118 a127 a130 a151 a185 a293 a294 a297 a298 a302 a307 a320 a331 a337 a341 a346 a348 a349 a350 a394 a493 a586 a607 a854 a859 a904 a921 a999 a968 a969 a970 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have fine128:=band.fine (by decide)
   have a17:=atom17 q failB
   have a28:=atom28 q fine128
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a185:=uARs q tFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a493:=uAwa q prices
   have a586:=uAfq q prices
   have a607:=uAwy q prices
   have a854:=uAgO q prices
   have a904:=uAgj q prices
   have a921:=uAy5 q prices
   have a970:=u0O q band
   have a1002:=uCEf q band
   have a1003:=uCEg q band
   have a1004:=uCEh q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact done84 (z:=q) (uf5 q r.tn) (atom180591 q failB) (atom180607 q failB) (lift20x250040 q spprices) (lift20x250041 q prices) (lift78x231910 q prices) (BF9039 q band) (BF9048 q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF18176 q gate.crossEven75x77) (uz4 q r.r5) (BF9002 q geo.tr.1) (atom2 q bad3) (atom7 q bad7) (atom4817 q failB) (urv q r.r2) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (LF6022 q prices) (LF6146 q prices) (LF6147 q prices) (uADr q mv.roof.lphi) (LF6148 q prices) (uoQ q mn) (uqG q geo.tr.1) (BF9049 q band) (BF9050 q band) (BF9020 q band) (atom6 q bad6) (LF5277 q prices) (uAFF q band) (atom3 q bad4) a17 a28 a115 a117 a118 a125 a126 a133 a151 a185 a285 a293 a294 a295 a296 a303 a305 a306 a312 a313 a320 (ubz q pos) a327 a331 a337 a341 a348 a349 a350 a493 a586 a607 a854 a921 a1002 a1003 a970
   ·exact done85 (z:=q) (uf5 q r.tn) (atom180567 q failB) (atom180591 q failB) (atom180607 q failB) (lift78x231910 q prices) (boost77x241068 q prices) (atom791729 q failB) (atom792422 q failB) (atom792426 q failB) (atom792429 q failB) (uAvb q band) (span128x77 q band) (lift20x232720 q prices) (lift20x250040 q spprices) (lift20x250041 q prices) (uiN q b.p16) (uhS q b.p13) (row68950 q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9039 q band) (BF9057 q band) (atom2 q bad3) (atom4817 q failB) (LF6022 q prices) (LF6146 q prices) (LF6147 q prices) (ueR q b.p17) (uoQ q mn) (atom7 q bad7) (LF6148 q prices) (uCGJ q band) (BF9003 q geo.tr.2) (BF9038 q band) (BF9050 q band) (BF9020 q band) (atom6 q bad6) (LF5277 q prices) a970 (atom3 q bad4) a17 a28 a115 a117 a118 a125 a126 a133 a151 a185 a285 a293 a294 a295 a296 a303 a305 a306 a307 a312 a313 a320 a327 a331 a337 a341 a348 a349 a350 a493 a586 a607 a854 a904 a921 a1004
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a10:=atom10 q gate.crossFour68
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a185:=uARs q tFee
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a484:=uCIy q prices
   have a498:=uCJA q prices
   have a515:=uCJM q prices
   have a586:=uAfq q prices
   have a859:=uAgR q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact done86 (z:=q) (ue8 q r.r3) (atom28 q fine128) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (uge q lm) (uiE q gn) (atom17 q failB) (LF6022 q prices) (atom12 q gate.cross3) (uen q r.r4) a293 (ueb q band.cap) (uAwa q prices) (uAyh q prices) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) a10 a115 a118 a125 a127 a151 a152 a185 (ugM q bad) a294 a301 a302 a306 a320 (ubz q pos) a331 a348 a350 a484 a498 a515 a586 a859
   ·exact done87 (z:=q) (ue8 q r.r3) (atom28 q fine128) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (uge q lm) (uiE q gn) (atom17 q failB) (LF6022 q prices) (atom12 q gate.cross3) (uen q r.r4) (ueb q band.cap) (uAwa q prices) (uAyh q prices) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) a10 a115 a118 a125 a130 a133 a151 a185 (ugM q bad) a293 a294 a301 a302 a306 a320 a327 a331 a348 a350 a484 a498 a515 a586 a859
theorem stf16 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a132:=uuD q mn
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a276:=give0 q (by simpa only [q,shift76] using spprices)
 have a277:=give1 q (by simpa only [q,shift76] using prices)
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a548:=uCJj q (by simpa only [q,shift76] using prices)
 have a756:=uATv q (by simpa only [q,shift76] using prices)
 have a757:=uATw q (by simpa only [q,shift76] using prices)
 have a758:=uAxs q (by simpa only [q,shift76] using prices)
 have a1001:=uqG q geo.tr.1
 have a1005:=uyi q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done88 (z:=q) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) a8 a19 a115 a118 a122 a127 a130 a131 a134 a139 (ugS q bad) a277 a293 a294 a298 a302 a307 (ukz q fee pos) a320 (ubz q pos) a327 a331 a332 a337 a348 a350 a756 a757 a758 a1005 a1001
  ·exact done89 (z:=q) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) a331 (uqA q b.hz) (BF9053 q band) a8 a19 a115 a118 a122 a127 a130 a131 a134 a139 (ugS q bad) a277 a293 a294 a298 a302 a307 (urz q fee neg) a320 a327 a332 a337 a341 a348 a350 a756 a757 a758 a1005 a1001
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done90 (z:=q) (atom18 q gate.short63) a131 a132 a134 a298 a327 (uiN q b.p16) a757 (usA q geo.tr.2) (u2A q geo.tr.1) (uAvV q band) a20 a115 a118 a127 a130 (uf9 q bad) a293 a294 a300 a302 a307 (ukz q fee pos) a320 (ubz q pos) a331 a337 a348 a349 a548 a756
  ·exact done91 (z:=q) (BF9053 q band) a298 a331 a757 (by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))≤0;dsimp only [q];linarith only [tFee]) a131 (atom18 q gate.short63) a1005 a20 a115 a118 a127 a130 a134 (uf9 q bad) a293 a294 a300 a302 a307 (urz q fee neg) a320 a327 a337 a341 a348 a349 a548 a756
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done92 (z:=q) a12 (atom34 q bad) a115 a118 a127 a130 a131 a293 a294 a298 a302 a307 (ukz q fee pos) a320 a331 a348 a350 a756 a757 a758
  ·exact done93 (z:=q) a12 (atom34 q bad) a115 a118 a127 a130 a293 a294 a298 a302 a307 (urz q fee neg) a320 a331 a341 a348 a350 a756 a757 a758
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done94 (z:=q) a122 a134 a139 a327 a332 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) (BF9002 q geo.tr.1) a8 a19 a115 a118 a127 a130 a131 (ugA q bad) a277 a293 a294 a298 a302 a307 (ukz q fee pos) a320 (ubz q pos) a331 a337 a348 a350 a756 a757 a758 a1005
  ·exact done95 (z:=q) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) a331 (uqA q b.hz) (BF9053 q band) a8 a19 a115 a118 a122 a127 a130 a131 a134 a139 (ugA q bad) a277 a293 a294 a298 a302 a307 (urz q fee neg) a320 a327 a332 a337 a341 a348 a350 a756 a757 a758 a1005 a1001
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done96 (z:=q) a8 a19 a277 (atom140972 q gate.crossRear9) (BF9053 q band) (uqA q b.hz) (guard77x9642 q gate.cross22) a12 a20 a341 a349 (uAvV q band) a9 (atom11 q gate.crossFour73) a115 a118 a127 a130 a131 (ugL q bad) a293 a294 a298 a302 a307 (ukz q fee pos) a320 a331 a337 a348 a548 a756 a757
  ·exact done97 (z:=q) a8 a12 a20 a131 a349 (uAvV q band) (BF9053 q band) a9 (atom11 q gate.crossFour73) a115 a118 a127 a130 (ugL q bad) a293 a294 a298 a302 a307 (urz q fee neg) a320 a331 a337 a341 a348 a548 a756 a757
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done98 (z:=q) a12 a115 a118 a127 a130 a131 (ugK q bad) a293 a294 a298 a302 a307 (ukz q fee pos) a320 a331 a348 a350 a756 a757 a758
  ·exact done99 (z:=q) a12 a115 a118 a127 a130 (ugK q bad) a293 a294 a298 a302 a307 (urz q fee neg) a320 a331 a341 a348 a350 a756 a757 a758
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBl4 (z:=q) a12 a115 a118 a127 a130 a131 (ugJ q bad) a293 a294 a298 a302 a307 (ukz q fee pos) a320 a331 a348 a350 a756 a757 a758
  ·exact uBl9 (z:=q) a12 a115 a118 a127 a130 (ugJ q bad) a293 a294 a298 a302 a307 (urz q fee neg) a320 a331 a341 a348 a350 a756 a757 a758
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmK (z:=q) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) a8 a19 a115 a118 a122 a127 a130 a131 a134 a139 (ugC q bad) a277 a293 a294 a298 a302 a307 (ukz q fee pos) a320 (ubz q pos) a327 a331 a332 a337 a348 a350 a756 a757 a1005 a1001
  ·exact uBmV (z:=q) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) a331 (uqA q b.hz) (BF9053 q band) a8 a19 a115 a118 a122 a127 a130 a131 a134 a139 (ugC q bad) a277 a293 a294 a298 a302 a307 (urz q fee neg) a320 a327 a332 a337 a341 a348 a350 a756 a757 a1005 a1001
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmg (z:=q) a9 (atom11 q gate.crossFour73) a115 a118 a127 a130 a131 a132 a134 (ugE q bad) a277 a294 a298 a302 a307 (ukz q fee pos) a320 a327 a337 a348 a756 a757
  ·exact uBmr (z:=q) a9 (atom11 q gate.crossFour73) a115 a118 a127 a130 a131 a132 a134 (ugE q bad) a277 a294 a298 a302 a307 (urz q fee neg) a320 a327 a337 a348 a756 a757
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm2 (z:=q) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) a122 (uwd q b.r2) a139 a140 a320 (uiN q b.p16) (uqA q b.hz) a350 (usA q geo.tr.2) (u2A q geo.tr.1) (uAvV q band) a8 a19 a115 a118 a127 a130 a131 a132 a134 (ugB q bad) a277 a294 a298 a302 a307 (ukz q fee pos) (ubz q pos) a327 a337 a348 a756 a757
  ·exact uBnD (z:=q) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) a115 a118 a293 a320 a350 a758 (uAvV q band) a8 a19 a127 a130 a131 a132 a134 a139 a140 (ugB q bad) a277 a294 a298 a302 a307 (urz q fee neg) a327 a333 a337 a348 a756 a757
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnO (z:=q) (boost77x241021 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (BF9053 q band) (uqA q b.hz) (atom4823 q badx6) (guard77x9642 q gate.cross22) (LF6237 q (by simpa only [q,shift76] using prices)) (uhRWide q b.n3 badx6) a130 a277 a293 a298 a8 a349 (by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))≤0;dsimp only [q];linarith only [tFee]) (BF8038 q band) a9 a19 a20 a115 a118 a127 a131 a132 (ulDWide q b.n3 badx23) a276 a294 a300 a302 a307 (ukz q fee pos) a320 (ubz q pos) a331 a337 a348 a756 a757
  ·exact uBnZ (z:=q) (boost77x241021 q (by simpa only [q,shift76] using prices)) (atom10 q gate.crossFour68) a11 a350 (BF186323 q band) (guard77x9640 q gate.nqFour76) (uqA q b.hz) (atom4823 q badx6) (BF9053 q band) (BF9634 q band) (LF6237 q (by simpa only [q,shift76] using prices)) (uhRWide q b.n3 badx6) a130 a277 a298 a341 a8 (by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))≤0;dsimp only [q];linarith only [tFee]) a349 (BF8038 q band) a9 a19 a20 a115 a118 a127 a131 a134 (ulDWide q b.n3 badx23) a276 a293 a294 a300 a302 a307 (urz q fee neg) a320 a327 a331 a337 a348 a756 a757
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnk (z:=q) a8 a9 a19 a277 a293 a331 a337 a349 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (BF9053 q band) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a115 a118 a127 a130 a131 a132 a134 (umf q badR) a294 a298 a302 a307 (ukz q fee pos) a320 a327 a348 a350 a756 a757 a758
  ·exact uBnt (z:=q) a9 a19 a132 a277 a331 a337 a341 a349 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (BF9053 q band) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a115 a118 a127 a130 a131 a134 (umf q badR) a293 a294 a298 a302 a307 (urz q fee neg) a320 a327 a348 a350 a756 a757 a758
theorem movf16 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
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
 have a264:=u1h q b.cor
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
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a350:=udt q b.n3
 have a756:=uATv q prices
 have a757:=uATw q prices
 have a758:=uAxs q prices
 have a850:=uAgN q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn4 (z:=q) a10 a43 a115 a117 a125 a126 a131 a133 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 (ukz q fee pos) a320 a327 a348 a350 a757 a758
  ·exact uBoF (z:=q) a10 a43 a115 a117 a125 a126 a131 a133 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 (urz q fee neg) a320 a327 a348 a350 a757 a758
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoQ (z:=q) a19 a35 a43 a115 a118 a127 a130 a131 (ugb q bad) a293 a294 a297 a298 a307 (ukz q fee pos) a320 a331 a346 a350 a758
  ·exact uBoX (z:=q) a19 a35 a43 a115 a118 a127 a130 (ugb q bad) a264 a293 a294 a297 a298 a307 (urz q fee neg) a320 a331 a346 a350 a758
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoe (z:=q) (BF186313 q band) a341 (ueh q b.n1) a757 (LF6160 q prices) (BF9053 q band) (BF9634 q band) a19 a43 a115 a118 a127 a130 a131 a293 a294 a298 a302 a307 (ukz q fee pos) a320 a331 a350 a756 a758 a850 (u18 q ⟨ht,bad⟩)
  ·exact uBop (z:=q) (BF186313 q band) a131 (uiy q b.r0) a331 (ueh q b.n1) a756 (LF6160 q prices) (BF9053 q band) (BF9634 q band) a19 a43 a115 a118 a127 a130 a133 a293 a294 a298 a302 a304 a307 (urz q fee neg) a320 a327 a341 a350 a757 a758 a850 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a46:=atom46 q fit.high
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a131:=up9 q cut
   have a133:=ueE q r.r6
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a301:=ugu q r.ht
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a756:=uATv q prices
   have a757:=uATw q prices
   have a850:=uAgN q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBo0 (z:=q) (atom2 q bad3) (BF186313 q band) (BF9634 q band) (ueo q b.p11) (atom8 q gate.cross15) (give1 q prices) (ueI q band.xx) (LF6160 q prices) (BF9053 q band) a117 (ujr q hoff) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) a341 (ug5 q rfl) a757 (useAtom78x5043 q fit.low) (by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))≤0;dsimp only [q];linarith only [tFee]) (atom10 q gate.crossFour68) (ueR q b.p17) (uf5 q r.tn) a9 (uAxs q prices) (LF5279 q prices) (BF8035 q band) (atom0 q bad5) (atom4 q bad2) (atom5 q bad0) a17 a19 a115 a118 a125 a126 a131 a133 a285 a293 a294 a295 a296 a306 a307 (ukz q fee pos) a320 a327 a331 a348 a350 a756 a850
   ·exact uBpB (z:=q) (atom2 q bad3) (BF186313 q band) (BF9634 q band) (uqA q b.hz) (BF9053 q band) a131 (uAxs q prices) (LF6160 q prices) (ueo q b.p11) (ueR q b.p17) a19 (ujr q hoff) (udy q r.un) (ug5 q rfl) a350 (atom8 q gate.cross15) (give1 q prices) (useAtom78x5043 q fit.low) (ueI q band.xx) (by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))≤0;dsimp only [q];linarith only [tFee]) a126 a756 (atom10 q gate.crossFour68) (uf5 q r.tn) (LF5279 q prices) (BF8035 q band) (BF8038 q band) (atom0 q bad5) (atom4 q bad2) (atom5 q bad0) a9 a17 a46 a115 a117 a118 a125 a133 a285 a293 a294 a295 a296 a301 a306 a307 (urz q fee neg) a320 a327 a331 a341 a348 a757 a850
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a131:=up9 q cut
   have a133:=ueE q r.r6
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a297:=ujr q hoff
   have a298:=uf5 q r.tn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a341:=ueC q b.p14
   have a346:=ug5 q rfl
   have a350:=udt q b.n3
   have a756:=uATv q prices
   have a757:=uATw q prices
   have a850:=uAgN q prices
   have a1005:=uyi q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBpM (z:=q) a43 (give1 q prices) (ueI q band.xx) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9053 q band) a17 a19 a35 a115 a118 a125 a127 a130 a131 a133 (ugM q bad) a284 a285 a293 a294 a297 a298 a299 a302 a303 a306 a307 a312 (ukz q fee pos) a320 (ubz q pos) a327 a331 a346 a350 a756 a757 a850 a1005
   ·exact uBpX (z:=q) (atom8 q gate.cross15) (give1 q prices) (ueI q band.xx) (uqA q b.hz) (BF9053 q band) a17 a19 a43 a115 a118 a125 a127 a130 a131 a133 (ugM q bad) a284 a285 a293 a294 a297 a298 a299 a302 a303 a306 a307 a312 (urz q fee neg) a320 a327 a331 a341 a346 a350 a756 a757 a850 a1005
theorem uDfW {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine2048:=band.fine2048 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a250:=uAR3 q tFee
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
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
 have a577:=uCJ4 q (by simpa only [q,shift76] using prices) rfl
 have a785:=uCLf q (by simpa only [q,shift76] using prices)
 have a863:=uAT3 q (by simpa only [q,shift76] using prices)
 have a907:=uAT5 q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2x (z:=q) (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) a8 a19 a115 a118 a127 a204 a205 (ugS q bad) a250 a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a346 a350 a577 a863 a907
  ·exact uB2y (z:=q) (uej q band.cc) (uf5 q (le_refl 0)) (LF6186 q (by simpa only [q,shift76] using prices)) (BF8012 q band) (BF8013 q band) a8 a19 a115 a118 a127 a130 a204 a205 (ugS q bad) a250 a294 a300 a302 a320 a331 a337 a341 a346 a350 a577 a863 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2z (z:=q) a20 a31 a115 a118 a127 a204 a205 (uf9 q bad) a250 a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a349 a907
  ·exact uB20 (z:=q) a20 a31 a115 a118 a127 a130 a204 a205 (uf9 q bad) a250 a294 a300 a302 a320 a331 a341 a348 a349 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB21 (z:=q) a13 a31 (atom34 q bad) a115 a118 a127 a204 a205 a250 a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a785 a907
  ·exact uB22 (z:=q) a13 a31 (atom34 q bad) a115 a118 a127 a130 a134 a204 a205 a250 a294 a300 a302 a320 a327 a341 a348 a350 a785 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB23 (z:=q) a9 a19 a31 a115 a118 a127 a204 a205 (ugA q bad) a250 a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a346 a577 a863 a907
  ·exact uB24 (z:=q) a9 a19 a31 a115 a118 a127 a130 a204 a205 (ugA q bad) a250 a294 a300 a302 a320 a331 a337 a341 a346 a577 a863 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB25 (z:=q) (atom11 q gate.crossFour73) a13 a31 a115 a118 a127 a204 a205 a250 (ugL q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a349 a907
  ·exact uB26 (z:=q) (atom11 q gate.crossFour73) a13 a31 a115 a118 a127 a130 a204 a205 a250 (ugL q bad) a294 a300 a302 a320 a331 a341 a348 a349 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB27 (z:=q) a13 a31 a115 a118 a127 a204 a205 a250 (ugK q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a785 a907
  ·exact uB28 (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 a250 (ugK q bad) a294 a300 a302 a320 a327 a341 a348 a350 a785 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB29 (z:=q) a13 a31 a115 a118 a127 a204 a205 a250 (ugJ q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a785 a907
  ·exact uB3A (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 a250 (ugJ q bad) a294 a300 a302 a320 a327 a341 a348 a350 a785 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3B (z:=q) a8 (uf5 q le_rfl) (LF6186 q (by simpa only [q,shift76] using prices)) (BF9022 q band) a9 a19 a31 a115 a118 a127 a204 a205 a250 (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a346 a348 a577 a907
  ·exact uB3C (z:=q) (uf5 q le_rfl) (LF6186 q (by simpa only [q,shift76] using prices)) (uej q band.cc) (BF9022 q band) a9 a19 a31 a115 a118 a127 a130 a204 a205 a250 (ugC q bad) a294 a300 a302 a320 a331 a337 a341 a346 a348 a577 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3D (z:=q) a13 a31 a127 a130 a134 a204 a205 a250 (ugE q bad) a294 a300 a302 a320 (ubz q pos) a327 a348 a349 a785 a863 a907
  ·exact uB3E (z:=q) a13 a31 a127 a134 a140 a204 a205 a250 (ugE q bad) a294 a300 a302 a320 a327 a333 a348 a349 a350 a785 a863 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtU (z:=q) a19 a31 a127 a130 a134 a204 a205 a250 (ugB q bad) a294 a300 a302 a320 (ubz q pos) a327 a348 a349 a350 a907
  ·exact uBtV (z:=q) a19 a31 a127 a130 a134 a140 a204 a205 a250 (ugB q bad) a294 a300 a302 a320 a327 a333 a348 a349 a350 a907
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3F (z:=q) (atom18 q gate.short63) (atom4823 q badx6) (usA q geo.tr.2) (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) a130 (BF9002 q geo.tr.1) a20 a31 a115 a118 a127 a204 a205 a250 (uhRWide q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a349 a907
  ·exact uB3G (z:=q) (atom4823 q badx6) (LF6257 q (by simpa only [q,shift76] using prices)) (atom18 q gate.short63) (uej q band.cc) (BF8013 q band) a20 a31 a115 a118 a127 a130 a204 a205 a250 (uhRWide q b.n3 badx6) a294 a300 a302 a320 a331 a341 a348 a349 a907
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3H (z:=q) a13 a31 a127 a130 a204 a205 a250 (ugj q badL) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a349 a785 a907
  ·exact uB3I (z:=q) a13 a31 a127 a134 a140 a204 a205 a250 (ugj q badL) a294 a300 a302 a320 a327 a333 a341 a348 a349 a350 a785 a907
theorem uCYH {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine2048:=band.fine2048 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a204:=um5 q cut
 have a205:=unN q mn
 have a250:=uAR3 q tFee
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a863:=uAT3 q prices
 have a907:=uAT5 q prices
 have a928:=uAgo q prices
 have a966:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpi (z:=q) (BF9003 q geo.tr.2) (BF9022 q band) (uz4 q r.r5) a122 a331 (ueI q band.xx) (LF5233 q prices) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a130 a19 a330 a332 (urv q mv.roof.ldeg) a966 a10 a31 a115 a117 a126 a204 a205 a250 (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a349 a350 a863 a907
  ·exact uBpt (z:=q) (ugD78a q mv.dn mv.tn bad) (lift78x231600 q prices) (guard77x9640 q gate.nqFour76) a19 (ueI q band.xx) (LF5233 q prices) (atom11 q gate.crossFour73) (uej q band.cc) (BF8013 q band) a10 a31 a115 a117 a125 a126 a133 a204 a205 a250 (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a863 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp4 (z:=q) a19 a31 a115 a118 a127 a204 a205 (ugb q bad) a250 a294 a297 a298 a320 (ubz q pos) a331 a341 a346 a349 a350 a863
  ·exact uBqF (z:=q) a19 a31 a115 a118 a127 a130 a204 a205 (ugb q bad) a250 a294 a298 a302 a320 a331 a341 a349 a350 a863
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqQ (z:=q) a19 a31 a115 a118 a122 a127 a130 a204 a205 a250 a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a341 a346 a349 a350 a863 a907 a928 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBqb (z:=q) a19 a31 a115 a118 a127 a130 a204 a205 a250 a294 a297 a298 a302 a320 a331 a341 a346 a349 a350 a863 a907 a928 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have fine2048:=band.fine2048 (by decide)
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a250:=uAR3 q tFee
   have a285:=uft q boost0
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a863:=uAT3 q prices
   have a907:=uAT5 q prices
   have a928:=uAgo q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBqm (z:=q) (atom0 q bad5) (uge q lm) (atom4817 q failB) (atom2 q bad3) (atom6 q bad6) a17 a31 a115 a117 a118 a126 a204 a205 a250 a285 a295 a296 a306 a311 a320 (ubz q pos) a341 a348 a350 a863 a907 a928
   ·exact uBqx (z:=q) (atom0 q bad5) (uge q lm) (atom4817 q failB) (atom2 q bad3) (atom6 q bad6) a17 a31 a115 a117 a118 a125 a133 a204 a205 a250 a285 a295 a296 a306 a311 a320 a327 a331 a341 a348 a350 a863 a907 a928
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a10:=atom10 q gate.crossFour68
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a250:=uAR3 q tFee
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a578:=uCJ5 q prices
   have a863:=uAT3 q prices
   have a907:=uAT5 q prices
   have a928:=uAgo q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBq8 (z:=q) (uen q r.r4) (uft q boost0) (ug5 q rfl) (useAtom78x5003 q fit.range) (uCJ4 q prices rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (uge q lm) (uiE q gn) (atom17 q failB) a10 a115 a118 a125 a127 a204 a205 a250 (ugM q bad) a294 a301 a302 a306 a320 (ubz q pos) a331 a337 a341 a348 a350 a578 a863 a907 a928
   ·exact uBrJ (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ug5 q rfl) (useAtom78x5003 q fit.range) (uCJ4 q prices rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (uge q lm) (uiE q gn) (atom17 q failB) a10 a115 a118 a125 a130 a133 a204 a205 a250 (ugM q bad) a294 a301 a302 a306 a320 a327 a331 a337 a341 a348 a350 a578 a863 a907 a928
theorem stf256 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a160:=um2 q cut
 have a161:=upi q mn
 have a200:=uARw q tFee
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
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
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a505:=uCJE q (by simpa only [q,shift76] using prices) rfl
 have a509:=uCJI q (by simpa only [q,shift76] using prices) rfl
 have a543:=uCJf q (by simpa only [q,shift76] using prices) rfl
 have a546:=uCJh q (by simpa only [q,shift76] using prices) rfl
 have a754:=uCLY q (by simpa only [q,shift76] using prices)
 have a782:=uAx6 q (by simpa only [q,shift76] using prices)
 have a836:=uAgK q (by simpa only [q,shift76] using prices)
 have a855:=uAgP q (by simpa only [q,shift76] using prices)
 have a860:=uAyf q (by simpa only [q,shift76] using prices)
 have a867:=uAyi q (by simpa only [q,shift76] using prices)
 have a994:=uww q geo.tr.2
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1013:=u2A q geo.tr.1
 have a1087:=uAFE q band
 have a1099:=uvs q geo.tr.1
 have a1110:=uCFq q band
 have a1111:=u0M q geo.tr.2
 constructor
 ·by_contra! bad
  exact uB3J (z:=q) a348 (atom8 q gate.cross15) (LF6030 q (by simpa only [q,shift76] using prices)) a10 a19 a29 a115 a118 a127 a130 a160 a200 (ugS q bad) a293 a294 a300 a302 a307 a320 a331 a346 a350 a505 a867
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3K (z:=q) (atom18 q gate.short63) (uf5 q le_rfl) (LF6030 q (by simpa only [q,shift76] using prices)) (LF6042 q (by simpa only [q,shift76] using prices)) a341 (LF6127 q (by simpa only [q,shift76] using prices)) a29 (uCJJ q (by simpa only [q,shift76] using prices)) a754 a9 a20 a118 a127 a130 a134 a160 a161 a200 (uf9 q bad) a293 a294 a300 a302 a320 (ubz q pos) a327 a330 a337 a346 a348 a349 a505 a509 a543 a546 a855 a1110 a1087 a1010 a1011
  ·exact uB3L (z:=q) (boost77x241162 q (by simpa only [q,shift76] using spprices)) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (uf5 q le_rfl) (LF6030 q (by simpa only [q,shift76] using prices)) (atom18 q gate.short63) (LF6042 q (by simpa only [q,shift76] using prices)) (LF6127 q (by simpa only [q,shift76] using prices)) a29 (uCJJ q (by simpa only [q,shift76] using prices)) a754 a9 a20 a115 a118 a122 a127 a130 a134 a160 a161 a200 (uf9 q bad) a293 a294 a300 a302 a320 (u6I q neg) a327 a330 a331 a332 a337 a341 a346 a348 a349 a505 a509 a543 a546 a855 a1110 a1087 a1013 a994
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3M (z:=q) (uAFG q band) a341 (atom11130 q gate.crossEven73x77) (BF9062 q band) (atom12 q gate.cross3) a130 a330 a337 (LF6045 q (by simpa only [q,shift76] using prices)) a1011 a1013 a13 a29 (atom34 q bad) a115 a118 a127 a160 a161 a200 a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a350 a782 a867
  ·exact uB3N (z:=q) (atom11130 q gate.crossEven73x77) (uAFG q band) (atom12 q gate.cross3) a161 a337 a341 (LF6045 q (by simpa only [q,shift76] using prices)) (uCFE q band) a13 a29 (atom34 q bad) a115 a118 a127 a130 a134 a160 a200 a293 a294 a300 a302 a307 a320 a327 a348 a350 a782 a867
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3O (z:=q) a11 (gridBand791132 q band) (gridBand791141 q band) a1011 (uCFE q band) a122 a130 (atom18 q gate.short63) a29 a293 a330 a332 (uf5 q le_rfl) (LF6127 q (by simpa only [q,shift76] using prices)) (LF6030 q (by simpa only [q,shift76] using prices)) (LF6045 q (by simpa only [q,shift76] using prices)) (LF6042 q (by simpa only [q,shift76] using prices)) a1010 a1087 a754 (uCJF q (by simpa only [q,shift76] using prices)) (uCJJ q (by simpa only [q,shift76] using prices)) (uCJg q (by simpa only [q,shift76] using prices)) a9 a115 a118 a127 a160 a161 a200 (ugA q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a346 a348 a505 a509 a855 a860
  ·exact uB3P (z:=q) (atom18 q gate.short63) (boost77x241163 q (by simpa only [q,shift76] using spprices)) (gridBand791129 q band) (bandU791414 q band) (LF6045 q (by simpa only [q,shift76] using prices)) (LF6030 q (by simpa only [q,shift76] using prices)) (LF6042 q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) (LF6127 q (by simpa only [q,shift76] using prices)) a161 a348 a860 (uCJF q (by simpa only [q,shift76] using prices)) a341 (uCJg q (by simpa only [q,shift76] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) a20 a29 (uCJJ q (by simpa only [q,shift76] using prices)) a1110 a9 a115 a118 a127 a130 a160 a200 (ugA q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a505 a509 a543 a754 a855
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3Q (z:=q) a122 a293 a300 a330 a332 (boost77x241163 q (by simpa only [q,shift76] using spprices)) a1010 a1011 (BF9062 q band) (BF9066 q band) (gridBand791126 q band) (gridBand791135 q band) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) a782 (LF6042 q (by simpa only [q,shift76] using prices)) (LF6045 q (by simpa only [q,shift76] using prices)) (LF6127 q (by simpa only [q,shift76] using prices)) (atom12 q gate.cross3) (uCJg q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) a341 a130 a29 (uCJJ q (by simpa only [q,shift76] using prices)) a1110 (atom11 q gate.crossFour73) a13 a115 a118 a127 a160 a161 a200 (ugL q bad) a294 a302 a307 a320 (ubz q pos) a331 a337 a346 a348 a509 a543 a754 a860
  ·exact uB3R (z:=q) a300 (boost77x241163 q (by simpa only [q,shift76] using spprices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (LF6045 q (by simpa only [q,shift76] using prices)) (LF6042 q (by simpa only [q,shift76] using prices)) (LF6127 q (by simpa only [q,shift76] using prices)) (atom12 q gate.cross3) (uCJg q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) a341 a161 a29 (uCJJ q (by simpa only [q,shift76] using prices)) a1110 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a160 a200 (ugL q bad) a293 a294 a302 a307 a320 a331 a337 a346 a348 a509 a543 a754 a860
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3S (z:=q) a349 (boost77x241165 q (by simpa only [q,shift76] using spprices)) (uAFG q band) a130 a330 a341 (atom11130 q gate.crossEven73x77) a1011 a1013 a1087 (atom12 q gate.cross3) a337 (uf5 q le_rfl) (LF6045 q (by simpa only [q,shift76] using prices)) a350 (BF9017 q gate.crossEven75) a13 a29 a115 a118 a127 a160 a161 a200 (ugK q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a782 a860 a867
  ·exact uB3T (z:=q) a349 (boost77x241165 q (by simpa only [q,shift76] using spprices)) a161 (atom11130 q gate.crossEven73x77) (uCFE q band) (BF18176 q gate.crossEven75x77) (atom12 q gate.cross3) a337 a341 (uf5 q le_rfl) (LF6045 q (by simpa only [q,shift76] using prices)) a350 (BF9017 q gate.crossEven75) a13 a29 a115 a118 a127 a130 a134 a160 a200 (ugK q bad) a293 a294 a300 a302 a307 a320 a327 a348 a782 a860 a867
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3U (z:=q) a293 (atom11130 q gate.crossEven73x77) (uAFG q band) a130 a330 a341 a1011 a1013 a1087 (atom12 q gate.cross3) a337 (LF6045 q (by simpa only [q,shift76] using prices)) a13 a29 a115 a118 a127 a160 a161 a200 (ugJ q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a350 a782 a867
  ·exact uB3V (z:=q) (uf5 q (le_refl 0)) a349 (atom11130 q gate.crossEven73x77) (boost77x241165 q (by simpa only [q,shift76] using spprices)) a161 (uCFE q band) (atom12 q gate.cross3) a337 a341 (LF6045 q (by simpa only [q,shift76] using prices)) a13 a29 a115 a118 a127 a130 a134 a160 a200 (ugJ q bad) a293 a294 a300 a302 a307 a320 a327 a348 a350 a782 a867
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3W (z:=q) a122 a330 a332 a1010 a130 a20 (uf5 q le_rfl) (LF6030 q (by simpa only [q,shift76] using prices)) (BF9032 q band) a9 a19 a29 a115 a118 a127 a160 a161 a200 (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a346 a348 a505 a860 a867
  ·exact uB3X (z:=q) (gridBand791129 q band) (bandU791414 q band) a20 (uf5 q le_rfl) (LF6030 q (by simpa only [q,shift76] using prices)) a341 a161 a1110 a9 a19 a29 a115 a118 a127 a130 a160 a200 (ugC q bad) a293 a294 a300 a302 a320 a331 a346 a348 a505 a860 a867
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3Y (z:=q) a13 a29 a127 a130 a134 a160 a161 (ugE q bad) a294 a300 a302 (ukz q fee pos) a320 (ubz q pos) a327 a337 a346 a348 a350 a509 a782 a860
  ·exact uB3Z (z:=q) a13 a29 a127 a134 a140 a160 a161 a200 (ugE q bad) a294 a300 a302 a320 a327 a333 a337 a346 a348 a350 a509 a782 a836 a860
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtW (z:=q) a10 a19 a29 a127 a130 a134 a160 a161 (ugB q bad) a294 a300 a302 (ukz q fee pos) a320 (ubz q pos) a327 a337 a346 a348 a350 a509 a867
  ·exact uBtX (z:=q) a10 a19 a29 a127 a130 a134 a140 a160 a161 a200 (ugB q bad) a294 a300 a302 a320 a327 a333 a337 a346 a348 a350 a509 a867
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3a (z:=q) (atom4822 q badx23) (atom4824 q bad75) (guard77x9642 q gate.cross22) (uf5 q le_rfl) (LF6042 q (by simpa only [q,shift76] using prices)) (LF6127 q (by simpa only [q,shift76] using prices)) (ulDWide q b.n3 badx23) (atom18 q gate.short63) (uCJF q (by simpa only [q,shift76] using prices)) (uCJg q (by simpa only [q,shift76] using prices)) (LF5189 q (by simpa only [q,shift76] using spprices)) a115 (uoP q b.r1) a29 (uCJJ q (by simpa only [q,shift76] using prices)) (useAtom78x5156 q bad75 b.n3) a134 a327 a9 a20 a118 a122 a127 a130 a160 a161 a200 (uhRWide q b.n3 badx6) a293 a294 a300 a302 a307 a320 (ubz q pos) a330 a331 a332 a337 a346 a348 a349 a505 a509 a543 a546 a855 a1110 a1087 a1099 a1111
  ·exact uB3b (z:=q) (uqA q b.hz) (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) (uf5 q le_rfl) (LF6042 q (by simpa only [q,shift76] using prices)) (LF6127 q (by simpa only [q,shift76] using prices)) (ulDWide q b.n3 badx23) (uCJF q (by simpa only [q,shift76] using prices)) (uCJg q (by simpa only [q,shift76] using prices)) (LF5189 q (by simpa only [q,shift76] using spprices)) a161 (atom18 q gate.short63) a29 (uCJJ q (by simpa only [q,shift76] using prices)) (useAtom78x5156 q bad75 b.n3) a9 a20 a115 a118 a127 a130 a160 a200 (uhRWide q b.n3 badx6) a293 a294 a300 a302 a320 a331 a337 a341 a346 a348 a349 a505 a509 a543 a546 a855 a1110 a1087
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3c (z:=q) a13 a29 a127 a130 a134 a160 a161 a200 (ugj q badL) a294 a300 a302 a320 (ubz q pos) a327 a337 a346 a348 a509 a782 a860 a867
  ·exact uB3d (z:=q) a13 a29 a127 a134 a140 a160 a161 a200 (ugj q badL) a294 a300 a302 a320 a327 a333 a337 a346 a348 a350 a509 a782 a836 a860
theorem uCYI {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine256:=band.fine256 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a29:=atom29 q fine256
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a160:=um2 q cut
 have a161:=upi q mn
 have a200:=uARw q tFee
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
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a458:=uAfe q prices
 have a510:=uCJJ q prices
 have a544:=uCJg q prices
 have a682:=uAxS q prices
 have a782:=uAx6 q prices
 have a836:=uAgK q prices
 have a855:=uAgP q prices
 have a867:=uAyi q prices
 have a966:=uml q geo.tr.1
 have a992:=uAe0 q band
 have a1007:=uCEi q band
 have a1008:=uAvQ q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrU (z:=q) (urv q r.r2) a337 a510 (boost77x241105 q spprices) (boost77x241229 q spprices) a966 (ugD147 q bad) (uz4 q r.r5) (ug9 q b.p12) a130 a330 a331 (ujf q b.p13) (BF9002 q geo.tr.1) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) (LF6030 q prices) (LF6042 q prices) (LF6127 q prices) a1007 a10 a19 a29 a115 a117 a126 a160 a161 a200 (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 (ubz q pos) a348 a349 a350 a836 a855
  ·exact uBrf (z:=q) a337 a510 (boost77x241105 q spprices) (boost77x241229 q spprices) (ugD147 q bad) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) (LF6030 q prices) (LF6042 q prices) (LF6127 q prices) a341 a992 a10 a19 a29 a115 a117 a125 a126 a133 a160 a200 (ugDOld77 q mv.dn mv.tn bad) a293 a301 a302 a305 a313 a320 a327 a348 a349 a350 a836 a855
 ·by_contra! bad
  exact uBrq (z:=q) a19 a29 a115 a118 a127 a130 a160 a200 (ugb q bad) a293 a294 a302 a307 a320 a331 a349 a350 a855 a867
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr1 (z:=q) (uqA q b.hz) (LF6039 q prices) (LF6040 q prices) (LF6041 q prices) (LF6042 q prices) a348 (LF6043 q prices) a350 (LF5234 q prices) (LF5235 q prices) a19 a29 a115 a118 a127 a130 a160 a161 a200 a293 a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a337 a341 a346 a349 a458 a510 a544 a682 a782 a855 a867 a1007 a966 a1008 (uhm q ⟨ht,bad⟩)
  ·exact uBsC (z:=q) (uqA q b.hz) (uAyf q prices) (LF6039 q prices) (LF6040 q prices) (LF6041 q prices) (LF6042 q prices) a348 (LF6127 q prices) a161 (LF6043 q prices) a1007 a350 (LF5234 q prices) (LF5235 q prices) a19 a29 a115 a118 a127 a130 a160 a200 a293 a294 a297 a298 a302 a320 a331 a337 a341 a346 a349 a458 a510 a544 a682 a782 a855 a867 a992 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a200:=uARw q tFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a458:=uAfe q prices
   have a682:=uAxS q prices
   have a836:=uAgK q prices
   have a855:=uAgP q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBsN (z:=q) (LF6042 q prices) (atom180567 q failB) (atom180591 q failB) (lift78x181138 q prices) (payJC396854 q prices) (atom2 q bad3) (uqA q b.hz) (atom4817 q failB) (atom4818 q bad8) (LF6040 q prices) (LF6127 q prices) (uf5 q r.tn) (ueI q band.xx) (uCJJ q prices) (LF6041 q prices) (LF6045 q prices) (uen q r.r4) (udW q r.dn) (atom6 q bad6) (atom7 q bad7) (uAyf q prices) (uAyi q prices) (uge q lm) (uiE q gn) (LF5234 q prices) (atom29 q fine256) (LF5235 q prices) (uAe0 q band) (atom3 q bad4) a17 a115 a117 a118 a125 a160 a200 a285 a293 a295 a296 a306 a311 a320 (ubz q pos) a331 a341 a348 a349 a350 a458 a682 a836 a855
   ·exact uBsY (z:=q) (atom180567 q failB) (atom180591 q failB) (lift78x181138 q prices) (atom2 q bad3) (uqA q b.hz) (atom4817 q failB) (atom4818 q bad8) (LF6040 q prices) (LF6127 q prices) (uf5 q r.tn) (ueI q band.xx) (uCJJ q prices) (LF6041 q prices) (LF6045 q prices) (uen q r.r4) (udW q r.dn) (atom6 q bad6) (atom7 q bad7) (uAyf q prices) (uAyi q prices) (uge q lm) (uiE q gn) (LF5234 q prices) (atom29 q fine256) (LF5235 q prices) (uAe0 q band) (atom3 q bad4) a17 a115 a117 a118 a125 a133 a160 a200 a285 a293 a295 a296 a306 a311 a320 a327 a331 a341 a348 a349 a350 a458 a682 a836 a855
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a10:=atom10 q gate.crossFour68
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a200:=uARw q tFee
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a458:=uAfe q prices
   have a506:=uCJF q prices
   have a860:=uAyf q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBsj (z:=q) (uen q r.r4) (atom29 q fine256) (ueI q band.xx) (uAyi q prices) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) (LF6041 q prices) (LF6045 q prices) (LF6030 q prices) a10 a115 a118 a125 a127 a160 a200 (ugM q bad) a293 a294 a301 a302 a306 a307 a320 (ubz q pos) a331 a341 a348 a350 a458 a506 a860
   ·exact uBsu (z:=q) (uen q r.r4) (atom29 q fine256) (ueI q band.xx) (uAyi q prices) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) (LF6041 q prices) (LF6045 q prices) (LF6030 q prices) a10 a115 a118 a125 a130 a133 a160 a200 (ugM q bad) a293 a294 a301 a302 a306 a307 a320 a327 a331 a341 a348 a350 a458 a506 a860
theorem stf32 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a136:=umC q cut
 have a137:=uon q mn
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a149:=upJ q cutX
 have a158:=uARo q tFee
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
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a356:=give7 q (by simpa only [q,shift76] using prices)
 have a381:=give35 q (by simpa only [q,shift76] using prices)
 have a390:=give44 q (by simpa only [q,shift76] using prices)
 have a409:=give63 q (by simpa only [q,shift76] using prices)
 have a489:=uCI3 q (by simpa only [q,shift76] using spprices) rfl
 have a592:=uCKF q (by simpa only [q,shift76] using prices) rfl (by norm_num [q])
 have a719:=uCLI q (by simpa only [q,shift76] using prices) rfl
 have a770:=uAxz q (by simpa only [q,shift76] using prices)
 have a826:=uAyS q (by simpa only [q,shift76] using prices)
 have a847:=uAT1 q (by simpa only [q,shift76] using prices)
 have a882:=uAgW q (by simpa only [q,shift76] using prices)
 have a966:=uml q geo.tr.1
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1089:=uATa q band
 have a1090:=u7N q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3e (z:=q) a350 a882 a130 a293 a298 a337 a348 a356 a847 (BF9014 q band) a8 a10 a19 a115 a118 a127 a136 a137 a149 a158 (ugS q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a346 a381 a390 a719
  ·exact uB3f (z:=q) a350 a882 a298 a348 a356 a847 (BF9014 q band) a8 a10 a19 a115 a118 a127 a130 a158 (ugS q bad) a293 a294 a300 a302 a307 a320 a331 a337 a341 a346 a381 a390 a719
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3g (z:=q) a9 a18 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a139 a149 a158 (uf9 q bad) a293 a294 a298 a300 a302 a307 (ukz q fee pos) a320 (ubz q pos) a327 a330 a337 a348 a349 a356 a409 a847 a882 a1090 a966 a1011
  ·exact uB3h (z:=q) a9 a18 a20 a115 a118 a122 a127 a130 a134 a136 a137 a149 a158 (uf9 q bad) a293 a294 a298 a300 a302 a307 a320 a327 a332 a337 a341 a348 a349 a356 a409 a847 a882 a1090 a966
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3i (z:=q) a12 (atom34 q bad) a115 a118 a127 a130 a134 a158 a293 a294 a300 a302 a307 (ukz q fee pos) a320 a327 a348 a350 a770 a847 a882
  ·exact uB3j (z:=q) a12 a356 a882 a13 (atom34 q bad) a115 a118 a127 a130 a134 a158 a293 a294 a300 a302 a307 a320 a327 a337 a341 a346 a348 a350 a381 a719 a770
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3k (z:=q) a390 (lift78x231805 q (by simpa only [q,shift76] using prices)) (stairPrice77x32 q band) a8 a9 a19 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a139 a149 a158 (ugA q bad) a293 a294 a300 a302 a307 (ukz q fee pos) a320 (ubz q pos) a327 a330 a337 a346 a348 a349 a350 a356 a381 a409 a719 a847 a882 a1089 a1010 a1011
  ·exact uB3l (z:=q) a390 (stairPrice77x32 q band) a8 a9 a19 a20 a115 a118 a127 a130 a158 (ugA q bad) a293 a294 a300 a302 a307 a320 a331 a337 a341 a346 a348 a349 a350 a356 a381 a409 a719 a847 a882 a1089
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3m (z:=q) a381 (atom140972 q gate.crossRear9) (BF9027 q band) a137 a149 (ui6 q rfl) (LF5190 q (by simpa only [q,shift76] using prices)) a770 a12 a293 a298 a337 a356 a1089 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a136 a158 (ugL q bad) a294 a302 a307 a320 (ubz q pos) a331 a348 a349 a409 a847 a882
  ·exact uB3n (z:=q) a381 (atom140972 q gate.crossRear9) a134 a327 a847 (LF5190 q (by simpa only [q,shift76] using prices)) a409 a770 (ui6 q rfl) a12 a1089 (BF8005 q band) (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a158 (ugL q bad) a293 a294 a298 a302 a307 a320 a331 a337 a341 a348 a349 a356 a882
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3o (z:=q) (LF5190 q (by simpa only [q,shift76] using prices)) a12 a13 a115 a118 a127 a130 a134 a158 (ugK q bad) a293 a294 a300 a302 a307 (ukz q fee pos) a320 a327 a337 a345 a348 a592 a770 a882
  ·exact uB3p (z:=q) a12 a13 a115 a118 a127 a130 a134 a158 (ugK q bad) a293 a294 a300 a302 a307 a320 a327 a337 a341 a348 a356 a381 a770
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3q (z:=q) a381 a12 a115 a118 a127 a130 a134 a158 (ugJ q bad) a293 a294 a300 a302 a307 (ukz q fee pos) a320 a327 a348 a350 a770 a847 a882
  ·exact uB3r (z:=q) a130 a356 a882 a12 a115 a118 a127 a134 a158 (ugJ q bad) a293 a294 a300 a302 a307 a320 a327 a331 a337 a341 a346 a348 a350 a381 a719 a770
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3s (z:=q) a20 (boost77x241009 q (by simpa only [q,shift76] using prices)) (payJB499614 q (by simpa only [q,shift76] using prices)) (guard77x9642 q gate.cross22) (BF9014 q band) a347 (guard77x9640 q gate.nqFour76) a8 a9 a10 a19 a115 a118 a122 a127 a129 a130 a134 a136 a137 a139 a149 a158 (ugC q bad) a293 a294 a298 a300 a302 a307 (ukz q fee pos) a320 (ubz q pos) a327 a330 a337 a346 a348 a350 a356 a381 a390 a409 a719 a847 a882 a1089 a1010 a1011
  ·exact uB3t (z:=q) (boost77x241009 q (by simpa only [q,shift76] using prices)) (lift78x231805 q (by simpa only [q,mul_zero,add_zero] using prices)) a347 (guard77x9640 q gate.nqFour76) (stairPrice77x32 q band) a8 a9 a10 a19 a115 a118 a127 a130 a158 (ugC q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a341 a346 a348 a350 a356 a381 a390 a409 a719 a847 a882 a1089
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3u (z:=q) (ui6 q rfl) (LF5190 q (by simpa only [q,shift76] using prices)) a13 a127 a130 a134 a136 a137 a149 (ugE q bad) a294 a302 a307 (ukz q fee pos) a320 (ubz q pos) a327 a345 a348 a349 a356 a592 a770 a882
  ·exact uB3v (z:=q) a127 a134 a349 a350 (LF5190 q (by simpa only [q,shift76] using prices)) a12 a13 a136 a140 a158 (ugE q bad) a293 a294 a302 a307 a320 a327 a333 a337 a345 a348 a356 a381 a592 a770 a826 a882
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtY (z:=q) a19 a127 a130 a134 a136 a137 a149 (ugB q bad) a294 a298 a302 (ukz q fee pos) a320 (ubz q pos) a327 a348 a349 a350 a356
  ·exact uBtZ (z:=q) a10 a19 a127 a130 a134 a136 a140 a149 a158 (ugB q bad) a294 a298 a302 a327 a333 a337 a347 a348 a349 a350 a356
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3w (z:=q) a18 a347 (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (stairPrice77x32 q band) a293 a331 (atom4822 q badx23) (atom4824 q bad75) a139 (LF6238 q (by simpa only [q,shift76] using prices)) a356 (LF5205 q (by simpa only [q,shift76] using spprices)) a298 a9 a19 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a149 a158 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) a294 a300 a302 a307 a320 (ubz q pos) a327 a330 a337 a346 a348 a349 a409 a489 a847 a882 a1090 a1010 a1011
  ·exact uB3x (z:=q) a347 (atom4823 q badx6) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) a18 (atom4822 q badx23) (atom4824 q bad75) a381 (LF6238 q (by simpa only [q,shift76] using prices)) (BF9061 q band) a356 (LF5205 q (by simpa only [q,shift76] using spprices)) a298 a9 a19 a20 a115 a118 a122 a127 a130 a134 a136 a137 a149 a158 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) a293 a294 a300 a302 a307 a320 a327 a331 a332 a337 a341 a346 a348 a349 a409 a489 a847 a882 a1090 a966
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3y (z:=q) a115 (rectPrice77 q band) (rate78i6x184758 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (split145002 q gate.cross145002) (boost77x157097 q (by simpa only [q,mul_zero,add_zero] using prices)) (umf q badR) a390 a847 (atom11130 q gate.crossEven73x77) (u2A q geo.tr.1) (uCFG q band) (uAeu q geo.tr.1) a381 a118 a293 a330 a337 a341 a122 a140 a332 a409 a966 a1010 a1011 a1090 (BF9003 q geo.tr.2) (BF9014 q band) (BF9064 q band) (BF9061 q band) (BF9026 q band) (BF9051 q band) a298 a350 (LF5190 q (by simpa only [q,shift76] using prices)) a331 a12 a1089 a13 a127 a130 a134 a136 a137 a149 a158 (ugj q badL) a294 a300 a302 a307 a320 (ubz q pos) a327 a348 a349 a356 a770 a882
  ·exact uB3z (z:=q) a115 (rate78i6x184758 q (by simpa only [q,shift76] using prices)) (lift78x231805 q (by simpa only [q,shift76] using prices)) (boost77x241168 q (by simpa only [q,shift76] using spprices)) (step77x32 q band) (rectPrice77 q band) (contour77 q band) (stairPrice77x32 q band) (panelPrice78 q band) (guard77x9640 q gate.nqFour76) (split145002 q gate.cross145002) a300 a331 a770 a847 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (boost77x157097 q (by simpa only [q,mul_zero,add_zero] using prices)) (u2A q geo.tr.1) (uCFG q band) (uAeu q geo.tr.1) a118 a330 a341 a381 (LF6238 q (by simpa only [q,shift76] using prices)) a122 a129 a390 a409 a966 a1010 a1011 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9014 q band) (BF9064 q band) (BF9061 q band) (BF9026 q band) (BF9051 q band) a350 (LF5190 q (by simpa only [q,shift76] using prices)) a130 a12 a137 a149 a1090 a13 a127 a134 a136 a140 a158 (umf q badR) (ugj q badL) a293 a294 a298 a302 a307 a320 a327 a333 a337 a345 a348 a349 a356 a592 a882
theorem movf32 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ex32:(x 15-2*x 19)<2048∨2048<(x 15-2*x 19)∨((x 18-x 19)/2)<0∨0<((x 18-x 19)/2)∨joint≤1800∨cr≤0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a27:=atom27 q fit.size
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a136:=umC q cut
 have a149:=upJ q cutX
 have a158:=uARo q tFee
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
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a356:=give7 q prices
 have a381:=give35 q prices
 have a390:=give44 q prices
 have a409:=give63 q prices
 have a411:=give65 q prices
 have a418:=give72 q prices
 have a434:=give88 q prices
 have a474:=uAwZ q prices
 have a587:=uAfr q prices
 have a591:=uCKE q prices
 have a693:=uAxV q prices
 have a720:=uCLJ q prices
 have a770:=uAxz q prices
 have a826:=uAyS q prices
 have a847:=uAT1 q prices
 have a882:=uAgW q prices
 have a974:=uwt q band
 have a975:=u4R q ex32
 have a976:=u4S q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs5 (z:=q) (step77x32 q band) (ug9 q b.p12) (uk5 q r.r7) (BF9003 q geo.tr.2) (BF9025 q band) (BF9047 q band) (BF9051 q band) (uz4 q r.r5) a130 (uiN q b.p16) (ujf q b.p13) (guard77x9640 q gate.nqFour76) (u2A q geo.tr.1) (uon q (by have hv:=band.mn;norm_num at hv;exact hv)) a158 (atom8 q gate.cross15) a847 a882 a11 a293 a294 a337 (LF6243 q prices) a974 a10 a19 a115 a117 a125 a126 a133 a136 a149 (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 (ukz q fee pos) a320 (ubz q pos) a327 a348 a349 a350 a356 a826
  ·exact uBtG (z:=q) (step77x32 q band) a976 (uCFf q band) a341 (atom8 q gate.cross15) a847 a882 a11 a294 (LF6243 q prices) a974 a10 a19 a115 a117 a125 a126 a133 a136 a158 (ugDOld77 q mv.dn mv.tn bad) a293 a301 a302 a305 a307 a313 a320 a327 a337 a348 a349 a350 a356 a826
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtR (z:=q) a19 a115 a118 a127 a130 a158 (ugb q bad) a293 a294 a302 a307 (ukz q fee pos) a320 a331 a341 a349 a350 a390 a882
  ·exact uBtc (z:=q) a19 a115 a118 a127 a130 a158 (ugb q bad) a293 a294 a298 a302 a307 a320 a331 a337 a341 a349 a350 a356 a882
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtl (z:=q) (ui6 q ht) (LF5190 q prices) (boost77x157097 q prices) (rate78i6x184758 q prices) (lift78x231904 q prices) (boost77x39652 q prices) (LF6116 q prices) (LF6117 q prices) (LF6118 q prices) a10 (atom11 q gate.crossFour73) a19 a27 a115 a118 a127 a130 a136 a158 a284 a293 a294 a297 a298 a302 a307 (ukz q fee pos) a320 (ubz q pos) a331 a337 a341 a346 a347 a348 a349 a350 a356 a381 a390 a409 a411 a418 a434 a474 a587 a591 a693 a720 a770 a847 a882 a974 a975 a976 (uhm q ⟨ht,bad⟩)
  ·exact uBtu (z:=q) (LF5190 q prices) (rate78i6x184758 q prices) (lift78x231904 q prices) (boost77x39652 q prices) (LF6116 q prices) (LF6117 q prices) (LF6118 q prices) a10 (atom11 q gate.crossFour73) a19 a27 a115 a118 a127 a130 a136 a158 a284 a293 a294 a297 a298 a302 a307 a320 a331 a337 a341 a346 a347 a348 a349 a350 a356 a381 a390 a409 a411 a418 a434 a474 a587 a591 a693 a720 a770 a847 a882 a974 a975 a976 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a158:=uARo q tFee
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
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a356:=give7 q prices
   have a411:=give65 q prices
   have a418:=give72 q prices
   have a474:=uAwZ q prices
   have a587:=uAfr q prices
   have a693:=uAxV q prices
   have a847:=uAT1 q prices
   have a882:=uAgW q prices
   have a974:=uwt q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBt5 (z:=q) (atom10 q gate.crossFour68) (atom180567 q failB) (lift78x231903 q prices) (lift78x231904 q prices) (u4S q band) (BF9002 q geo.tr.1) (boost77x39652 q prices) (atom1 q bad1) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (uiy q b.r0) (uk5 q r.r7) (ugu q r.ht) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (atom4817 q failB) (atom4819 q bad9) (atom4821 q bad11) (LF6238 q prices) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF9051 q band) (atom12 q gate.cross3) (LF6116 q prices) (LF6117 q prices) (LF6118 q prices) (atom11 q gate.crossFour73) (LF5236 q prices) (LF5190 q prices) a341 (umJ q ln) (BF8001 q band) (BF8006 q band) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom7 q bad7) a17 a19 a115 a117 a118 a125 a126 a133 a136 a158 a285 a293 a294 a295 a296 a306 a307 a312 a320 (ubz q pos) a327 a331 a337 a348 a349 a350 a356 a411 a418 a474 a587 a693 a847 a882 a974
   ·exact uBuG (z:=q) (atom10 q gate.crossFour68) (ugu q r.ht) (atom180567 q failB) (boost77x241111 q spprices) (u4S q band) (step77x32 q band) (rectPrice77 q band) (lift78x231903 q prices) (lift78x231904 q prices) (atom1 q bad1) (atom4817 q failB) (atom4821 q bad11) (boost77x39652 q prices) (BF8007 q band) (BF9051 q band) (atom12 q gate.cross3) (LF6116 q prices) (LF6117 q prices) (LF6118 q prices) (atom11 q gate.crossFour73) (LF5236 q prices) (LF5190 q prices) (umJ q ln) (BF8001 q band) (BF8006 q band) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom7 q bad7) a17 a19 a115 a117 a118 a125 a126 a133 a136 a158 a285 a293 a294 a295 a296 a306 a307 a312 a320 a327 a331 a337 a341 a348 a349 a350 a356 a411 a418 a474 a587 a693 a847 a882 a974
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have tFee:=tight rfl
   norm_num at tFee
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a137:=uon q mn
   have a149:=upJ q cutX
   have a158:=uARo q tFee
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
   have a341:=ueC q b.p14
   have a381:=give35 q prices
   have a434:=give88 q prices
   have a587:=uAfr q prices
   have a847:=uAT1 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBuP (z:=q) (LF6117 q prices) (uf5 q r.tn) (udr q b.p10) (atom12 q gate.cross3) a125 (ueR q b.p17) a133 a293 (ujr q hoff) a327 (ud3 q b.p8) (ug5 q rfl) (udh q b.n0) (udt q b.n3) (useAtom78x5237 q fit.width) (LF5236 q prices) (unh q r.bn) a337 (give7 q prices) (uAgW q prices) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) (uwt q band) a8 a9 a17 a19 a43 a115 a117 a126 a136 a137 a149 a158 (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 (ubz q pos) a381 a434 a847
   ·exact uBuW (z:=q) (LF6117 q prices) (uf5 q r.tn) (udr q b.p10) (atom12 q gate.cross3) (ueR q b.p17) (ujr q hoff) a307 (ud3 q b.p8) (ug5 q rfl) (udh q b.n0) (udt q b.n3) (useAtom78x5237 q fit.width) (LF5236 q prices) (unh q r.bn) (give7 q prices) (useAtom78x5003 q fit.range) a136 (uAgW q prices) (useAtom78x5043 q fit.low) (uwt q band) a8 a9 a17 a19 a43 a115 a117 a125 a126 a133 a158 (ugM q bad) a285 a293 a294 a299 a302 a303 a305 a312 a313 a320 a327 a337 a341 a381 a434 a587 a847
end ProximityPrize.SubmissionBinaryLower.ucl
