import ProximityPrize.SubmissionBinaryLower.G5Work77Bridge
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x13
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x14
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x16
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x17
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x18
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x19
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x20
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x5
import ProximityPrize.SubmissionBinaryLower.PriceLift85x11
import ProximityPrize.SubmissionBinaryLower.PriceLift85x5
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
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
import ProximityPrize.SubmissionBinaryLower.G5Gates77Bridge
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
private theorem wcc (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem xcn {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine128:=band.fine (by decide)
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a28:=wmW q fine128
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
 have a185:=XeG q tFee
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
 have a394:=xOi q (by simpa only [q,wcc] using prices)
 have a396:=FTH q (by simpa only [q,wcc] using prices)
 have a479:=uCIv q (by simpa only [q,wcc] using prices) rfl (by norm_num [q])
 have a483:=uCIx q (by simpa only [q,wcc] using prices) rfl
 have a497:=uCI9 q (by simpa only [q,wcc] using prices) rfl
 have a503:=uCJD q (by simpa only [q,wcc] using prices) rfl
 have a514:=uCJL q (by simpa only [q,wcc] using prices) rfl
 have a599:=uCKL q (by simpa only [q,wcc] using spprices)
 have a781:=uCLc q (by simpa only [q,wcc] using prices)
 have a835:=uAyX q (by simpa only [q,wcc] using prices)
 have a854:=uAgO q (by simpa only [q,wcc] using prices)
 have a859:=uAgR q (by simpa only [q,wcc] using prices)
 have a866:=Xd2 q (by simpa only [q,wcc] using prices)
 have a904:=uAgj q (by simpa only [q,wcc] using prices)
 have a922:=uAy6 q (by simpa only [q,wcc] using prices)
 have a966:=uml q geo.tr.1
 have a994:=uww q geo.tr.2
 have a1001:=uqG q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1079:=uAvb q band
 have a1080:=jOU q band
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
  exact uB2c (z:=q) a28 (wtQ q (by simpa only [q,wcc] using prices)) (wii q gate.cross15) (Fe6 q (by simpa only [q,wcc] using prices)) a10 a19 a115 a118 a127 a130 a151 a185 (ugS q bad) a293 a294 a300 a302 a307 a320 a331 a346 a348 a483 a514 a866
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2d (z:=q) (wfk q gate.short63) (wtQ q (by simpa only [q,wcc] using prices)) (wqu q band) a20 a28 a118 a122 a127 a130 a134 a139 a151 a152 a185 (uf9 q bad) a294 a300 a302 a320 (ubz q pos) a327 a330 a331 a348 a349 a394 a854 a904 a922 a1098 a1080 a1099 a1011
  ·exact uB2e (z:=q) (wfk q gate.short63) (wtQ q (by simpa only [q,wcc] using prices)) a1081 a1105 a20 a28 a115 a118 a127 a130 a151 a185 (uf9 q bad) a293 a294 a300 a302 a320 a331 a341 a348 a349 a394 a854 a904 a922 a1100 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2f (z:=q) (wdJ q gate.cross3) a152 a28 a13 (weX q bad) a115 a118 a127 a130 a151 a185 a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a345 a348 a350 a479 a781 a866
  ·exact uB2g (z:=q) (wdJ q gate.cross3) a28 a13 (weX q bad) a115 a118 a127 a130 a134 a151 a185 a293 a294 a300 a302 a307 a320 a327 a337 a345 a348 a350 a479 a781 a866
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2h (z:=q) a348 (wtQ q (by simpa only [q,wcc] using prices)) (uwd q b.r2) (wfk q gate.short63) a307 a922 (by change (-1)*q.dt<=0;norm_num[q]) a341 a1079 (Fe6 q (by simpa only [q,wcc] using prices)) a9 a20 a28 a115 a118 a122 a127 a130 a134 a139 a151 a152 a185 (ugA q bad) a294 a300 a302 a320 (ubz q pos) a327 a330 a331 a346 a483 a497 a503 a514 a854 a859 a904 a1101 a1080 a1099 a1011
  ·exact uB2i (z:=q) ⟨(g5ofgplain_hz q b.hz),(zDe q band)⟩ a348 (wtQ q (by simpa only [q,wcc] using prices)) (wfk q gate.short63) a307 a922 (by change (-1)*q.dt<=0;norm_num[q]) (Fe6 q (by simpa only [q,wcc] using prices)) a9 a20 a28 a115 a118 a127 a130 a151 a185 (ugA q bad) a293 a294 a300 a302 a320 a331 a341 a346 a483 a497 a503 a514 a854 a859 a904 a1102 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2j (z:=q) ⟨(wtQ q (by simpa only [q,wcc] using prices)),(zDe q band)⟩ a349 a854 a1079 (wdJ q gate.cross3) a13 a28 a293 a341 a922 a130 a1100 (wcX q gate.crossFour73) a115 a118 a127 a151 a152 a185 (ugL q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a345 a348 a394 a396 a479 a904
  ·exact uB2k (z:=q) a349 a854 (wtQ q (by simpa only [q,wcc] using prices)) a1079 a1080 (wdJ q gate.cross3) a13 a28 a331 a341 a922 a1100 (wcX q gate.crossFour73) a115 a118 a127 a130 a134 a151 a185 (ugL q bad) a293 a294 a300 a302 a307 a320 a327 a337 a345 a348 a394 a396 a479 a904
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2l (z:=q) ⟨⟨⟨⟨⟨a13,⟨a28,a866⟩⟩,⟨a327,⟨a331,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a341,a302⟩⟩,⟨(ubz q pos),⟨a300,a293⟩⟩⟩,⟨⟨a134,⟨a151,a152⟩⟩,⟨⟨(ugK77_weak q bad),a781⟩,⟨(wtQ q (by simpa only [q,wcc] using prices)),a185⟩⟩⟩⟩⟩,⟨(zeF q band),(wqu q band)⟩⟩
  ·exact uB2m (z:=q) ⟨⟨⟨⟨⟨⟨a13,a28⟩,⟨a866,⟨a327,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a320⟩⟩⟩⟩,⟨⟨⟨a294,a341⟩,⟨a302,⟨a300,a293⟩⟩⟩,⟨⟨a134,⟨a151,(ugK77_weak q bad)⟩⟩,⟨a781,⟨(wtQ q (by simpa only [q,wcc] using prices)),a185⟩⟩⟩⟩⟩,a1104⟩,⟨(zeF q band),(g5bandg5D206 q band)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2n (z:=q) ⟨⟨⟨⟨⟨a13,a28⟩,⟨a866,⟨a327,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a320⟩⟩⟩⟩,⟨⟨⟨a294,a341⟩,⟨a302,⟨a300,a293⟩⟩⟩,⟨⟨a134,⟨a151,(ugJ77_weak q bad)⟩⟩,⟨a781,⟨(wtQ q (by simpa only [q,wcc] using prices)),a185⟩⟩⟩⟩⟩,(zeF q band)⟩
  ·exact uB2o (z:=q) ⟨⟨⟨⟨⟨a13,a28⟩,⟨a866,⟨a327,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a320⟩⟩⟩⟩,⟨⟨⟨a294,a341⟩,⟨a302,⟨a300,a293⟩⟩⟩,⟨⟨a134,⟨a151,(ugJ77_weak q bad)⟩⟩,⟨a781,⟨(wtQ q (by simpa only [q,wcc] using prices)),a185⟩⟩⟩⟩⟩,(zeF q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2p (z:=q) a19 a28 (by change (-1)*q.dt<=0;norm_num[q]) (wtQ q (by simpa only [q,wcc] using prices)) a341 a307 a115 a127 a134 a327 a1080 (Fe6 q (by simpa only [q,wcc] using prices)) a9 a20 a118 a130 a151 a152 a185 (ugC q bad) a293 a294 a300 a302 a320 (ubz q pos) a330 a346 a348 a483 a497 a503 a514 a904 a1103 a1104 a1079 a1105 a1080 a1099 a1011
  ·exact uB2q (z:=q) a19 a28 (by change (-1)*q.dt<=0;norm_num[q]) (wtQ q (by simpa only [q,wcc] using prices)) a307 (zDe q band) (Fe6 q (by simpa only [q,wcc] using prices)) a9 a20 a115 a118 a127 a130 a151 a185 (ugC q bad) a293 a294 a300 a302 a320 a331 a341 a346 a348 a483 a497 a503 a514 a904 a1106 a1107 a1079 a1108
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2r (z:=q) a13 a28 a127 a130 a134 a151 a152 (ugE q bad) a294 a300 a302 (ukz q fee pos) a320 (ubz q pos) a327 a348 a350 a781 a854 a859
  ·exact uB2s (z:=q) a13 a28 a127 a134 a140 a151 a152 a185 (ugE q bad) a294 a300 a302 a320 a327 a333 a348 a350 a781 a835 a854 a859
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtS (z:=q) (by change q.dt<=0;norm_num[q]) a10 a19 a28 a127 a130 a134 a151 a152 (ugB q bad) a294 a302 (ukz q fee pos) a320 (ubz q pos) a327 a346 a348 a350 a483 a854 a904
  ·exact uBtT (z:=q) (by change q.dt<=0;norm_num[q]) a10 a19 a28 a127 a130 a134 a140 a151 a152 a185 (ugB q bad) a294 a302 a320 a327 a333 a346 a348 a350 a483 a854 a904
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2t (z:=q) ⟨⟨⟨⟨a20,a28⟩,⟨a599,⟨a904,a331⟩⟩⟩,⟨⟨a348,a127⟩,⟨a130,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨a320,a294⟩,⟨a341,⟨a302,a349⟩⟩⟩,⟨⟨a293,(g3variation q bad).2.1⟩,⟨(g3variation q bad).1,⟨a854,a185⟩⟩⟩⟩⟩
  ·exact uB2u (z:=q) ⟨⟨⟨⟨a20,a28⟩,⟨a599,⟨a904,a331⟩⟩⟩,⟨⟨a348,a127⟩,⟨a130,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨a320,a294⟩,⟨a341,⟨a302,a349⟩⟩⟩,⟨⟨a293,(zGJ q badx23)⟩,⟨(zGZ q bad75),⟨a854,a185⟩⟩⟩⟩⟩
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2v (z:=q) a185 a331 a859 a13 a28 a127 a130 a134 a151 a152 (ugj q badL) a294 a300 a302 (ukz q fee pos) a320 (ubz q pos) a327 a337 a345 a348 a479 a781 a854 a904
  ·exact uB2w (z:=q) a13 a28 a127 a134 a140 a151 a152 a185 (ugj q badL) a294 a300 a302 a320 a327 a333 a348 a781 a835 a854 a859 a904
theorem uCYG {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine128:=band.fine (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a28:=wmW q fine128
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
 have a185:=XeG q tFee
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
 have a394:=xOi q prices
 have a493:=VNb q prices
 have a586:=uAfq q prices
 have a607:=uAwy q prices
 have a835:=uAyX q prices
 have a854:=uAgO q prices
 have a859:=uAgR q prices
 have a866:=Xd2 q prices
 have a904:=uAgj q prices
 have a921:=uAy5 q prices
 have a922:=uAy6 q prices
 have a968:=uAez q band
 have a969:=jvi q band
 have a970:=u0O q band
 have a999:=uCGJ q band
 have a1000:=uAep q band
 have a1001:=uqG q geo.tr.1
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact FMx (z:=q) (wcX q gate.crossFour73) (wtQ q prices) (qBO q prices) a859 a293 a341 a307 a125 a133 a327 a968 a970 a10 a19 a28 a115 a117 a126 a151 a152 a185 (ugD q bad) a301 a302 a305 a313 a320 (ubz q pos) a348 a349 a350 a835 a854
  ·exact FoR (z:=q) (wcX q gate.crossFour73) (wtQ q prices) (qBO q prices) a859 a341 a307 a968 a970 a10 a19 a28 a115 a117 a125 a126 a133 a151 a185 (ugD q bad) a293 a301 a302 a305 a313 a320 a327 a348 a349 a350 a835 a854
 ·by_contra! bad
  exact Ft6 (z:=q) a19 a28 a115 a118 a127 a130 a151 a185 (ugb q bad) a293 a294 a302 a307 a320 a331 a349 a350 a854 a866
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact FoI (z:=q) ⟨⟨⟨⟨⟨a921,⟨a28,a607⟩⟩,⟨⟨(qAw q prices),a922⟩,⟨a904,a307⟩⟩⟩,⟨⟨a331,⟨a348,a127⟩⟩,⟨⟨a130,a115⟩,⟨a118,a350⟩⟩⟩⟩,⟨⟨⟨a337,⟨a320,a294⟩⟩,⟨⟨a302,a349⟩,⟨a298,a293⟩⟩⟩,⟨⟨⟨a151,(xSt q prices)⟩,⟨(xTw q prices),a394⟩⟩,⟨⟨a493,a854⟩,⟨(wtQ q prices),a185⟩⟩⟩⟩⟩,⟨a968,(uhm q ⟨ht,bad⟩)⟩⟩
  ·exact Vck (z:=q) ⟨⟨⟨⟨⟨a921,⟨a28,a607⟩⟩,⟨⟨(qAw q prices),a922⟩,⟨a904,a307⟩⟩⟩,⟨⟨a331,⟨a348,a127⟩⟩,⟨⟨a130,a115⟩,⟨a118,a350⟩⟩⟩⟩,⟨⟨⟨a337,⟨a320,a294⟩⟩,⟨⟨a302,a349⟩,⟨a298,a293⟩⟩⟩,⟨⟨⟨a151,(xSt q prices)⟩,⟨(xTw q prices),a394⟩⟩,⟨⟨a493,a854⟩,⟨(wtQ q prices),a185⟩⟩⟩⟩⟩,⟨a968,(uhm q ⟨ht,bad⟩)⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have fine128:=band.fine (by decide)
   have a17:=wef q failB
   have a28:=wmW q fine128
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a185:=XeG q tFee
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
   have a493:=VNb q prices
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
   ·exact Fpp (z:=q) ⟨⟨⟨⟨⟨⟨⟨a921,a17⟩,⟨(wiC q bad3),a28⟩⟩,⟨⟨(wjt q bad4),(wg9 q bad6)⟩,⟨(whI q bad7),⟨a607,(xQY q prices)⟩⟩⟩⟩,⟨⟨⟨(qAw q prices),a327⟩,⟨a331,⟨a348,a115⟩⟩⟩,⟨⟨a118,a337⟩,⟨a320,⟨a294,(ubz q pos)⟩⟩⟩⟩⟩,⟨⟨⟨⟨a349,a293⟩,⟨a133,a151⟩⟩,⟨⟨a126,a117⟩,⟨a125,⟨a285,a312⟩⟩⟩⟩,⟨⟨⟨a306,a303⟩,⟨a295,⟨a296,(wix q failB)⟩⟩⟩,⟨⟨(xTw q prices),a493⟩,⟨a854,⟨(wtQ q prices),a185⟩⟩⟩⟩⟩⟩,⟨(zJU q band),a1002⟩⟩,⟨(jvi q band),⟨a1003,a970⟩⟩⟩
   ·exact Fsf (z:=q) ⟨⟨⟨⟨⟨⟨⟨a921,(wiC q bad3)⟩,⟨a28,(wjt q bad4)⟩⟩,⟨⟨(wg9 q bad6),(whI q bad7)⟩,⟨(xQY q prices),(qAw q prices)⟩⟩⟩,⟨⟨⟨a327,a348⟩,⟨a115,a118⟩⟩,⟨⟨a337,a320⟩,⟨a294,⟨a349,a293⟩⟩⟩⟩⟩,⟨⟨⟨⟨a133,a151⟩,⟨a126,a117⟩⟩,⟨⟨a125,a285⟩,⟨a312,a306⟩⟩⟩,⟨⟨⟨a303,a295⟩,⟨a296,(wix q failB)⟩⟩,⟨⟨(xTw q prices),a493⟩,⟨a854,⟨(wtQ q prices),a185⟩⟩⟩⟩⟩⟩,a1004⟩,⟨a970,(uCGJ q band)⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a10:=wei q gate.crossFour68
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a185:=XeG q tFee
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
   have a515:=Fe6 q prices
   have a586:=uAfq q prices
   have a859:=uAgR q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact Fg0 (z:=q) (ue8 q r.r3) (wmW q fine128) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (wef q failB) (wtQ q prices) (wdJ q gate.cross3) (uen q r.r4) a293 (ueb q band.cap) (VNb q prices) (Xd2 q prices) (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) a10 a115 a118 a125 a127 a151 a152 a185 (ugM q bad) a294 a301 a302 a306 a320 (ubz q pos) a331 a348 a350 a484 a498 a515 a586 a859
   ·exact Vse (z:=q) (ue8 q r.r3) (wmW q fine128) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (wef q failB) (wtQ q prices) (wdJ q gate.cross3) (uen q r.r4) (ueb q band.cap) (VNb q prices) (Xd2 q prices) (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) a10 a115 a118 a125 a130 a133 a151 a185 (ugM q bad) a293 a294 a301 a302 a306 a320 a327 a331 a348 a350 a484 a498 a515 a586 a859
theorem stf16 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a8:=wii q gate.cross15
 have a9:=wg1 q gate.crossPlus73
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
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
 have a276:=give0 q (by simpa only [q,wcc] using spprices)
 have a277:=jxA q (by simpa only [q,wcc] using prices)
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
 have a548:=uCJj q (by simpa only [q,wcc] using prices)
 have a756:=VJE q (by simpa only [q,wcc] using prices)
 have a757:=VRA q (by simpa only [q,wcc] using prices)
 have a758:=VXo q (by simpa only [q,wcc] using prices)
 have a1001:=uqG q geo.tr.1
 have a1005:=uyi q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Ve7 (z:=q) a8 a19 a115 a118 a122 a127 a130 a131 a134 a139 (ugS q bad) a277 a293 a294 a298 a302 a307 (ukz q fee pos) a320 (ubz q pos) a327 a331 a332 a337 a348 a350 a756 a757 a758 a1005 a1001
  ·exact FEE (z:=q) ⟨⟨⟨⟨⟨a19,⟨a8,(g5feeF q (tight rfl))⟩⟩,⟨⟨a277,a327⟩,⟨a307,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a341⟩⟩,⟨⟨a302,a298⟩,⟨a293,a134⟩⟩⟩,⟨⟨a122,⟨a131,a139⟩⟩,⟨⟨(ugS q bad),a758⟩,⟨a757,a756⟩⟩⟩⟩⟩,⟨a1001,(g5bandg5D113 q band)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact FIQ (z:=q) a20 a115 a118 a127 a130 (uf9 q bad) a293 a294 a300 a302 a307 (ukz q fee pos) a320 (ubz q pos) a331 a337 a348 a349 a548 a756
  ·exact FW8 (z:=q) ⟨⟨⟨⟨⟨a548,(wfk q gate.short63)⟩,⟨a20,⟨(by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [tFee]),a307⟩⟩⟩,⟨⟨a331,⟨a348,a127⟩⟩,⟨a130,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨a337,⟨a320,a294⟩⟩,⟨a341,⟨a302,a349⟩⟩⟩,⟨⟨a298,⟨a293,a131⟩⟩,⟨(uf9 q bad),⟨a757,a756⟩⟩⟩⟩⟩,(g5bandg5D113 q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Fqm (z:=q) a12 (weX q bad) a115 a118 a127 a130 a131 a293 a294 a298 a302 a307 (ukz q fee pos) a320 a331 a348 a350 a756 a757 a758
  ·exact VC8 (z:=q) a12 (weX q bad) a115 a118 a127 a130 a293 a294 a298 a302 a307 (urz q fee neg) a320 a331 a341 a348 a350 a756 a757 a758
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact FEM (z:=q) a8 a19 a115 a118 a127 a130 a131 (ugA q bad) a277 a293 a294 a298 a302 a307 (ukz q fee pos) a320 (ubz q pos) a331 a337 a348 a350 a756 a757 a758 a1005
  ·exact FFK (z:=q) ⟨⟨⟨⟨⟨a19,⟨a8,(g5feeF q (tight rfl))⟩⟩,⟨⟨a277,a327⟩,⟨a307,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a341⟩⟩,⟨⟨a302,a298⟩,⟨a293,a134⟩⟩⟩,⟨⟨a122,⟨a131,a139⟩⟩,⟨⟨(ugA q bad),a758⟩,⟨a757,a756⟩⟩⟩⟩⟩,⟨a1001,(g5bandg5D113 q band)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact VD7 (z:=q) a9 (wcX q gate.crossFour73) a115 a118 a127 a130 a131 (ugL q bad) a293 a294 a298 a302 a307 (ukz q fee pos) a320 a331 a337 a348 a548 a756 a757
  ·exact Vv8 (z:=q) ⟨⟨(wgk q gate.crossEven73),⟨a349,a131⟩⟩,(zKT q band)⟩ a9 (wcX q gate.crossFour73) a115 a118 a127 a130 (ugL q bad) a293 a294 a298 a302 a307 (urz q fee neg) a320 a331 a337 a341 a348 a548 a756 a757
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact Vlb (z:=q) a12 a115 a118 a127 a130 a131 (ugK77_weak q bad) a293 a294 a298 a302 a307 (ukz q fee pos) a320 a331 a348 a350 a756 a757 a758
  ·exact Fjb (z:=q) a12 a115 a118 a127 a130 (ugK77_weak q bad) a293 a294 a298 a302 a307 (urz q fee neg) a320 a331 a341 a348 a350 a756 a757 a758
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBl4 (z:=q) a12 a115 a118 a127 a130 a131 (ugJ77_weak q bad) a293 a294 a298 a302 a307 (ukz q fee pos) a320 a331 a348 a350 a756 a757 a758
  ·exact uBl9 (z:=q) a12 a115 a118 a127 a130 (ugJ77_weak q bad) a293 a294 a298 a302 a307 (urz q fee neg) a320 a331 a341 a348 a350 a756 a757 a758
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmK (z:=q) a8 a19 a115 a118 a122 a127 a130 a131 a134 a139 (ugC q bad) a277 a293 a294 a298 a302 a307 (ukz q fee pos) a320 (ubz q pos) a327 a331 a332 a337 a348 a350 a756 a757 a1005 a1001
  ·exact uBmV (z:=q) ⟨⟨⟨⟨⟨⟨a19,⟨a8,(g5feeF q (tight rfl))⟩⟩,⟨⟨a277,a327⟩,⟨a307,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨⟨a115,a118⟩,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a341⟩⟩,⟨⟨a302,a298⟩,⟨a293,a134⟩⟩⟩,⟨⟨a122,⟨a131,a139⟩⟩,⟨⟨(ugC q bad),a132⟩,⟨a757,a756⟩⟩⟩⟩⟩,a1005⟩,⟨a1001,(g5bandg5D113 q band)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmg (z:=q) a9 (wcX q gate.crossFour73) a115 a118 a127 a130 a131 a132 a134 (ugE q bad) a277 a294 a298 a302 a307 (ukz q fee pos) a320 a327 a337 a348 a756 a757
  ·exact uBmr (z:=q) a9 (wcX q gate.crossFour73) a115 a118 a127 a130 a131 a132 a134 (ugE q bad) a277 a294 a298 a302 a307 (urz q fee neg) a320 a327 a337 a348 a756 a757
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm2 (z:=q) a8 a19 a115 a118 a127 a130 a131 a132 a134 (ugB q bad) a277 a294 a298 a302 a307 (ukz q fee pos) (ubz q pos) a327 a337 a348 a756 a757
  ·exact uBnD (z:=q) a8 a19 a127 a130 a131 a132 a134 a139 a140 (ugB q bad) a277 a294 a298 a302 a307 (urz q fee neg) a327 a333 a337 a348 a756 a757
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnO (z:=q) (g3variation q bad).2.2 (xTz q (by simpa only [q,wcc] using prices)) (wet q b.n3 badx6) a130 a277 a293 a298 a8 a349 (by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [tFee]) (zKT q band) a9 a19 a20 a115 a118 a127 a131 a132 (wfc q b.n3 badx23) a276 a294 a300 a302 a307 (ukz q fee pos) a320 (ubz q pos) a331 a337 a348 a756 a757
  ·exact uBnZ (z:=q) ⟨⟨⟨⟨⟨a19,⟨a20,a8⟩⟩,⟨a9,⟨(xTz q (by simpa only [q,wcc] using prices)),(by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [tFee])⟩⟩⟩,⟨⟨(g3variation q bad).2.2,⟨a277,a331⟩⟩,⟨a348,⟨a127,a130⟩⟩⟩⟩,⟨⟨⟨a115,⟨a118,a337⟩⟩,⟨a320,⟨a294,a341⟩⟩⟩,⟨⟨a302,⟨a349,a298⟩⟩,⟨⟨a293,a131⟩,⟨a757,a756⟩⟩⟩⟩⟩,(g5bandg5D113 q band)⟩
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnk (z:=q) (wcX q gate.crossFour73) a115 a118 a127 a130 a131 a132 a134 (umf q badR) a294 a298 a302 a307 (ukz q fee pos) a320 a327 a348 a350 a756 a757 a758
  ·exact uBnt (z:=q) (wcX q gate.crossFour73) a115 a118 a127 a130 a131 a134 (umf q badR) a293 a294 a298 a302 a307 (urz q fee neg) a320 a327 a348 a350 a756 a757 a758
theorem FmQ {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a35:=wr6 q fit.volume
 have a43:=wkr q fit.area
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
 have a756:=VJE q prices
 have a757:=VRA q prices
 have a758:=VXo q prices
 have a850:=uAgN q prices
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn4 (z:=q) a10 a43 a115 a117 a125 a126 a131 a133 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 (ukz q fee pos) a320 a327 a348 a350 a757 a758
  ·exact uBoF (z:=q) a10 a43 a115 a117 a125 a126 a131 a133 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 (urz q fee neg) a320 a327 a348 a350 a757 a758
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoQ (z:=q) a19 a35 a43 a115 a118 a127 a130 a131 (ugb q bad) a293 a294 a297 a298 a307 (ukz q fee pos) a320 a331 a346 a350 a758
  ·exact uBoX (z:=q) a19 a35 a43 a115 a118 a127 a130 (ugb q bad) a264 a293 a294 a297 a298 a307 (urz q fee neg) a320 a331 a346 a350 a758
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoe (z:=q) a19 a43 a115 a118 a127 a130 a131 a293 a294 a298 a302 a307 (ukz q fee pos) a320 a331 a350 a756 a758 a850 (u18 q ⟨ht,bad⟩)
  ·exact uBop (z:=q) a19 a43 a115 a118 a127 a130 a133 a293 a294 a298 a302 a304 a307 (urz q fee neg) a320 a327 a341 a350 a757 a758 a850 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=wg1 q gate.crossPlus73
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a46:=zDC q fit.high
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
   have a756:=VJE q prices
   have a757:=VRA q prices
   have a850:=uAgN q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBo0 (z:=q) (ueo q b.p11) (wii q gate.cross15) (jxA q prices) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (xSZ q prices) (qj9 q band) a117 (ujr q hoff) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) a341 (ug5 q rfl) a757 (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [tFee]) (wei q gate.crossFour68) (ueR q b.p17) (uf5 q r.tn) a9 (VXo q prices) (xNw q prices) (zUm q band) (wnp q bad5) (zfL q bad2) (zdH q bad0) a17 a19 a115 a118 a125 a126 a131 a133 a285 a293 a294 a295 a296 a306 a307 (ukz q fee pos) a320 a327 a331 a348 a350 a756 a850
   ·exact uBpB (z:=q) ⟨⟨⟨⟨⟨⟨(wnp q bad5),a17⟩,⟨a19,(zfL q bad2)⟩⟩,⟨⟨(wii q gate.cross15),a850⟩,⟨(by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [tFee]),⟨(jxA q prices),a327⟩⟩⟩⟩,⟨⟨⟨a307,a331⟩,⟨(ueo q b.p11),(ueR q b.p17)⟩⟩,⟨⟨a115,a118⟩,⟨a350,⟨(by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]),a320⟩⟩⟩⟩⟩,⟨⟨⟨⟨a294,a341⟩,⟨(udy q r.un),(ug5 q rfl)⟩⟩,⟨⟨(uf5 q r.tn),a293⟩,⟨a133,⟨a125,a285⟩⟩⟩⟩,⟨⟨⟨a306,a131⟩,⟨a295,⟨(ujr q hoff),a296⟩⟩⟩,⟨⟨(xSZ q prices),(VXo q prices)⟩,⟨(by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]),⟨a757,a756⟩⟩⟩⟩⟩⟩,⟨(zUm q band),(qj9 q band)⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a35:=wr6 q fit.volume
   have a43:=wkr q fit.area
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
   have a756:=VJE q prices
   have a757:=VRA q prices
   have a850:=uAgN q prices
   have a1005:=uyi q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBpM (z:=q) a17 a19 a35 a115 a118 a125 a127 a130 a131 a133 (ugM q bad) a284 a285 a293 a294 a297 a298 a299 a302 a303 a306 a307 a312 (ukz q fee pos) a320 (ubz q pos) a327 a331 a346 a350 a756 a757 a850 a1005
   ·exact uBpX (z:=q) ⟨(g5ofgmove_r4 q r.r4),(g5ofgfits_range q fit.range)⟩ a17 a19 a43 a115 a118 a125 a127 a130 a131 a133 (ugM q bad) a284 a285 a293 a294 a297 a298 a299 a302 a303 a306 a307 a312 (urz q fee neg) a320 a327 a331 a341 a346 a350 a756 a757 a850 a1005
theorem uDfW {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine2048:=band.fine2048 (by decide)
 have a8:=wii q gate.cross15
 have a9:=wg1 q gate.crossPlus73
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a31:=woO q fine2048
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a250:=VVR q tFee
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
 have a577:=uCJ4 q (by simpa only [q,wcc] using prices) rfl
 have a785:=uCLf q (by simpa only [q,wcc] using prices)
 have a863:=Xie q (by simpa only [q,wcc] using prices)
 have a907:=VOe q (by simpa only [q,wcc] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2x (z:=q) (xT7 q (by simpa only [q,wcc] using prices)) a8 a19 a115 a118 a127 a204 a205 (ugS q bad) a250 a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a346 a350 a577 a863 a907
  ·exact uB2y (z:=q) ⟨⟨(g5ofgzerodtrev q rfl),(xT7 q (by simpa only [q,wcc] using prices))⟩,(zKg q band)⟩ a8 a19 a115 a118 a127 a130 a204 a205 (ugS q bad) a250 a294 a300 a302 a320 a331 a337 a341 a346 a350 a577 a863 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2z (z:=q) a20 a31 a115 a118 a127 a204 a205 (uf9 q bad) a250 a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a349 a907
  ·exact uB20 (z:=q) a20 a31 a115 a118 a127 a130 a204 a205 (uf9 q bad) a250 a294 a300 a302 a320 a331 a341 a348 a349 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB21 (z:=q) a13 a31 (weX q bad) a115 a118 a127 a204 a205 a250 a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a785 a907
  ·exact uB22 (z:=q) a13 a31 (weX q bad) a115 a118 a127 a130 a134 a204 a205 a250 a294 a300 a302 a320 a327 a341 a348 a350 a785 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB23 (z:=q) a9 a19 a31 a115 a118 a127 a204 a205 (ugA q bad) a250 a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a346 a577 a863 a907
  ·exact uB24 (z:=q) a9 a19 a31 a115 a118 a127 a130 a204 a205 (ugA q bad) a250 a294 a300 a302 a320 a331 a337 a341 a346 a577 a863 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB25 (z:=q) (wcX q gate.crossFour73) a13 a31 a115 a118 a127 a204 a205 a250 (ugL q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a349 a907
  ·exact uB26 (z:=q) (wcX q gate.crossFour73) a13 a31 a115 a118 a127 a130 a204 a205 a250 (ugL q bad) a294 a300 a302 a320 a331 a341 a348 a349 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB27 (z:=q) a13 a31 a115 a118 a127 a204 a205 a250 (ugK77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a785 a907
  ·exact uB28 (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 a250 (ugK77_weak q bad) a294 a300 a302 a320 a327 a341 a348 a350 a785 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB29 (z:=q) a13 a31 a115 a118 a127 a204 a205 a250 (ugJ77_weak q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a785 a907
  ·exact uB3A (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 a250 (ugJ77_weak q bad) a294 a300 a302 a320 a327 a341 a348 a350 a785 a907
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3B (z:=q) a8 (by change (-1)*q.dt<=0;norm_num[q]) (xT7 q (by simpa only [q,wcc] using prices)) (zoc q band) a9 a19 a31 a115 a118 a127 a204 a205 a250 (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a346 a348 a577 a907
  ·exact uB3C (z:=q) (by change (-1)*q.dt<=0;norm_num[q]) (xT7 q (by simpa only [q,wcc] using prices)) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (zoc q band) a9 a19 a31 a115 a118 a127 a130 a204 a205 a250 (ugC q bad) a294 a300 a302 a320 a331 a337 a341 a346 a348 a577 a907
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
  ·exact uB3F (z:=q) ⟨(VbR q (by simpa only [q,wcc] using prices)),⟨(wfk q gate.short63),(g3variation q bad).2.2⟩⟩ (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) a130 (wiv q geo.tr.1) a20 a31 a115 a118 a127 a204 a205 a250 (wet q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a349 a907
  ·exact uB3G (z:=q) (zew q badx6) (VbR q (by simpa only [q,wcc] using prices)) (wfk q gate.short63) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (zKg q band) a20 a31 a115 a118 a127 a130 a204 a205 a250 (wet q b.n3 badx6) a294 a300 a302 a320 a331 a341 a348 a349 a907
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3H (z:=q) a13 a31 a127 a130 a204 a205 a250 (ugj q badL) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a349 a785 a907
  ·exact uB3I (z:=q) a13 a31 a127 a134 a140 a204 a205 a250 (ugj q badL) a294 a300 a302 a320 a327 a333 a341 a348 a349 a350 a785 a907
theorem uCYH {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine2048:=band.fine2048 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a31:=woO q fine2048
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
 have a250:=VVR q tFee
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
 have a863:=Xie q prices
 have a907:=VOe q prices
 have a928:=uAgo q prices
 have a966:=uml q geo.tr.1
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpi (z:=q) (wcX q gate.crossFour73) a130 a19 a330 a332 (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) a966 a10 a31 a115 a117 a126 a204 a205 a250 (ugD q bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a349 a350 a863 a907
  ·exact uBpt (z:=q) a19 (ueI q band.xx) (FDt q prices) (wcX q gate.crossFour73) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (zKg q band) a10 a31 a115 a117 a125 a126 a133 a204 a205 a250 (ugD q bad) a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a863 a907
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
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have fine2048:=band.fine2048 (by decide)
   have a17:=wef q failB
   have a31:=woO q fine2048
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a250:=VVR q tFee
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
   have a863:=Xie q prices
   have a907:=VOe q prices
   have a928:=uAgo q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBqm (z:=q) (wiC q bad3) (wg9 q bad6) a17 a31 a115 a117 a118 a126 a204 a205 a250 a285 a295 a296 a306 a311 a320 (ubz q pos) a341 a348 a350 a863 a907 a928
   ·exact uBqx (z:=q) (wiC q bad3) (wg9 q bad6) a17 a31 a115 a117 a118 a125 a133 a204 a205 a250 a285 a295 a296 a306 a311 a320 a327 a331 a341 a348 a350 a863 a907 a928
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a10:=wei q gate.crossFour68
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a250:=VVR q tFee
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
   have a863:=Xie q prices
   have a907:=VOe q prices
   have a928:=uAgo q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBq8 (z:=q) (uen q r.r4) (uft q boost0) (ug5 q rfl) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCJ4 q prices rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (wef q failB) a10 a115 a118 a125 a127 a204 a205 a250 (ugM q bad) a294 a301 a302 a306 a320 (ubz q pos) a331 a337 a341 a348 a350 a578 a863 a907 a928
   ·exact uBrJ (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ug5 q rfl) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCJ4 q prices rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (wef q failB) a10 a115 a118 a125 a130 a133 a204 a205 a250 (ugM q bad) a294 a301 a302 a306 a320 a327 a331 a337 a341 a348 a350 a578 a863 a907 a928
theorem FUD {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine256:=band.fine256 (by decide)
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a29:=wm1 q fine256
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a160:=um2 q cut
 have a161:=upi q mn
 have a200:=VOK q tFee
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
 have a505:=uCJE q (by simpa only [q,wcc] using prices) rfl
 have a509:=uCJI q (by simpa only [q,wcc] using prices) rfl
 have a543:=uCJf q (by simpa only [q,wcc] using prices) rfl
 have a546:=uCJh q (by simpa only [q,wcc] using prices) rfl
 have a754:=uCLY q (by simpa only [q,wcc] using prices)
 have a782:=uAx6 q (by simpa only [q,wcc] using prices)
 have a836:=uAgK q (by simpa only [q,wcc] using prices)
 have a855:=uAgP q (by simpa only [q,wcc] using prices)
 have a860:=Xn7 q (by simpa only [q,wcc] using prices)
 have a867:=FbJ q (by simpa only [q,wcc] using prices)
 have a994:=uww q geo.tr.2
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1013:=u2A q geo.tr.1
 have a1087:=VBz q band
 have a1099:=uvs q geo.tr.1
 have a1110:=uCFq q band
 have a1111:=u0M q geo.tr.2
 constructor
 ·by_contra! bad
  exact uB3J (z:=q) a348 (wii q gate.cross15) (zmg q (by simpa only [q,wcc] using prices)) a10 a19 a29 a115 a118 a127 a130 a160 a200 (ugS q bad) a293 a294 a300 a302 a307 a320 a331 a346 a350 a505 a867
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3K (z:=q) (wfk q gate.short63) (by change (-1)*q.dt<=0;norm_num[q]) (zmg q (by simpa only [q,wcc] using prices)) (zku q (by simpa only [q,wcc] using prices)) a341 (zmz q (by simpa only [q,wcc] using prices)) a29 (xfw q (by simpa only [q,wcc] using prices)) a754 a9 a20 a118 a127 a130 a134 a160 a161 a200 (uf9 q bad) a293 a294 a300 a302 a320 (ubz q pos) a327 a330 a337 a346 a348 a349 a505 a509 a543 a546 a855 a1110 a1087 a1010 a1011
  ·exact uB3L (z:=q) (by change (-1)*q.dt<=0;norm_num[q]) (zmg q (by simpa only [q,wcc] using prices)) (wfk q gate.short63) (zku q (by simpa only [q,wcc] using prices)) (zmz q (by simpa only [q,wcc] using prices)) a29 (xfw q (by simpa only [q,wcc] using prices)) a754 a9 a20 a115 a118 a122 a127 a130 a134 a160 a161 a200 (uf9 q bad) a293 a294 a300 a302 a320 (u6I q neg) a327 a330 a331 a332 a337 a341 a346 a348 a349 a505 a509 a543 a546 a855 a1110 a1087 a1013 a994
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3M (z:=q) a13 a29 (weX q bad) a115 a118 a127 a160 a161 a200 a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a350 a782 a867
  ·exact uB3N (z:=q) a13 a29 (weX q bad) a115 a118 a127 a130 a134 a160 a200 a293 a294 a300 a302 a307 a320 a327 a348 a350 a782 a867
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3O (z:=q) ⟨⟨⟨⟨⟨a11,⟨a29,a9⟩⟩,⟨(xfw q (by simpa only [q,wcc] using prices)),⟨a860,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨a115,⟨a118,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨(ubz q pos),⟨(by change (-1)*q.dt<=0;norm_num[q]),a160⟩⟩⟩,⟨⟨a161,⟨(ugA q bad),(zmz q (by simpa only [q,wcc] using prices))⟩⟩,⟨(zmg q (by simpa only [q,wcc] using prices)),⟨a200,(zku q (by simpa only [q,wcc] using prices))⟩⟩⟩⟩⟩,(zIs q band)⟩
  ·exact uB3P (z:=q) (zjX q (by simpa only [q,wcc] using prices)) (zmg q (by simpa only [q,wcc] using prices)) (zku q (by simpa only [q,wcc] using prices)) (by change (-1)*q.dt<=0;norm_num[q]) (zmz q (by simpa only [q,wcc] using prices)) a161 a348 a860 (Vin q (by simpa only [q,wcc] using prices)) a341 (ja4 q (by simpa only [q,wcc] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:=‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a20 a29 (xfw q (by simpa only [q,wcc] using prices)) a1110 a9 a115 a118 a127 a130 a160 a200 (ugA q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a505 a509 a543 a754 a855
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3Q (z:=q) a782 (zku q (by simpa only [q,wcc] using prices)) (zjX q (by simpa only [q,wcc] using prices)) (zmz q (by simpa only [q,wcc] using prices)) (wdJ q gate.cross3) (ja4 q (by simpa only [q,wcc] using prices)) (by change (-1)*q.dt<=0;norm_num[q]) a341 a130 a29 (xfw q (by simpa only [q,wcc] using prices)) a1110 (wcX q gate.crossFour73) a13 a115 a118 a127 a160 a161 a200 (ugL q bad) a294 a302 a307 a320 (ubz q pos) a331 a337 a346 a348 a509 a543 a754 a860
  ·exact uB3R (z:=q) (zjX q (by simpa only [q,wcc] using prices)) (zku q (by simpa only [q,wcc] using prices)) (zmz q (by simpa only [q,wcc] using prices)) (wdJ q gate.cross3) (ja4 q (by simpa only [q,wcc] using prices)) (by change (-1)*q.dt<=0;norm_num[q]) a341 a161 a29 (xfw q (by simpa only [q,wcc] using prices)) a1110 (wcX q gate.crossFour73) a13 a115 a118 a127 a130 a160 a200 (ugL q bad) a293 a294 a302 a307 a320 a331 a337 a346 a348 a509 a543 a754 a860
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3S (z:=q) (zIs q band) (wdJ q gate.cross3) a337 (by change (-1)*q.dt<=0;norm_num[q]) (zjX q (by simpa only [q,wcc] using prices)) a350 (g5EvenOk q gate.crossEven75) a13 a29 a115 a118 a127 a160 a161 a200 (ugK77_weak q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a782 a860 a867
  ·exact uB3T (z:=q) ⟨⟨⟨⟨⟨a13,a29⟩,⟨a782,⟨a327,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,a294⟩,⟨a341,⟨a302,a300⟩⟩⟩,⟨⟨a293,⟨a134,a160⟩⟩,⟨(ugK77_weak q bad),⟨a200,(zjX q (by simpa only [q,wcc] using prices))⟩⟩⟩⟩⟩,(zIs q band)⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3U (z:=q) (wdJ q gate.cross3) a337 (zjX q (by simpa only [q,wcc] using prices)) a13 a29 a115 a118 a127 a160 a161 a200 (ugJ77_weak q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a350 a782 a867
  ·exact uB3V (z:=q) (zIs q band) (wdJ q gate.cross3) a337 a341 (zjX q (by simpa only [q,wcc] using prices)) a13 a29 a115 a118 a127 a130 a134 a160 a200 (ugJ77_weak q bad) a293 a294 a300 a302 a307 a320 a327 a348 a350 a782 a867
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3W (z:=q) a130 a20 (by change (-1)*q.dt<=0;norm_num[q]) (zmg q (by simpa only [q,wcc] using prices)) (zIs q band) a9 a19 a29 a115 a118 a127 a160 a161 a200 (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a346 a348 a505 a860 a867
  ·exact uB3X (z:=q) a20 (by change (-1)*q.dt<=0;norm_num[q]) (zmg q (by simpa only [q,wcc] using prices)) a341 a161 a1110 a9 a19 a29 a115 a118 a127 a130 a160 a200 (ugC q bad) a293 a294 a300 a302 a320 a331 a346 a348 a505 a860 a867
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
  ·exact uB3a (z:=q) ⟨⟨⟨⟨a20,a29⟩,⟨a9,⟨(xfw q (by simpa only [q,wcc] using prices)),a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨a115,⟨a118,a337⟩⟩⟩⟩,⟨⟨⟨a320,a294⟩,⟨a302,⟨(ubz q pos),a300⟩⟩⟩,⟨⟨a349,⟨a293,(xOq q (by simpa only [q,wcc] using spprices))⟩⟩,⟨(g3variation q bad).2.1,⟨(g3variation q bad).1,a200⟩⟩⟩⟩⟩
  ·exact uB3b (z:=q) (by change (-1)*q.dt<=0;norm_num[q]) (zku q (by simpa only [q,wcc] using prices)) (zmz q (by simpa only [q,wcc] using prices)) (wfc q b.n3 badx23) (Vin q (by simpa only [q,wcc] using prices)) (ja4 q (by simpa only [q,wcc] using prices)) (xOq q (by simpa only [q,wcc] using spprices)) a161 (wfk q gate.short63) a29 (xfw q (by simpa only [q,wcc] using prices)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 a20 a115 a118 a127 a130 a160 a200 (wet q b.n3 badx6) a293 a294 a300 a302 a320 a331 a337 a341 a346 a348 a349 a505 a509 a543 a546 a855 a1110 a1087
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3c (z:=q) a13 a29 a127 a130 a134 a160 a161 a200 (ugj q badL) a294 a300 a302 a320 (ubz q pos) a327 a337 a346 a348 a509 a782 a860 a867
  ·exact uB3d (z:=q) a13 a29 a127 a134 a140 a160 a161 a200 (ugj q badL) a294 a300 a302 a320 a327 a333 a337 a346 a348 a350 a509 a782 a836 a860
theorem uCYI {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine256:=band.fine256 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a29:=wm1 q fine256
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
 have a200:=VOK q tFee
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
 have a510:=xfw q prices
 have a544:=ja4 q prices
 have a682:=uAxS q prices
 have a782:=uAx6 q prices
 have a836:=uAgK q prices
 have a855:=uAgP q prices
 have a867:=FbJ q prices
 have a966:=uml q geo.tr.1
 have a992:=Vwk q band
 have a1007:=uCEi q band
 have a1008:=uAvQ q geo.tr.2
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrU (z:=q) (wcX q gate.crossFour73) (zmg q prices) (zku q prices) (zmz q prices) a1007 a10 a19 a29 a115 a117 a126 a160 a161 a200 (ugD q bad) a301 a302 a305 a313 a320 (ubz q pos) a348 a349 a350 a836 a855
  ·exact uBrf (z:=q) (wcX q gate.crossFour73) (zmg q prices) (zku q prices) (zmz q prices) a341 a992 a10 a19 a29 a115 a117 a125 a126 a133 a160 a200 (ugD q bad) a293 a301 a302 a305 a313 a320 a327 a348 a349 a350 a836 a855
 ·by_contra! bad
  exact uBrq (z:=q) a19 a29 a115 a118 a127 a130 a160 a200 (ugb q bad) a293 a294 a302 a307 a320 a331 a349 a350 a855 a867
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr1 (z:=q) ⟨⟨⟨⟨⟨a29,⟨a855,(Xn7 q prices)⟩⟩,⟨(zSR q prices),⟨a307,a331⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨(ubz q pos),⟨a346,a349⟩⟩,⟨a298,⟨a293,a160⟩⟩⟩,⟨⟨a297,⟨(g5ofgplain_hz q b.hz),(xSf q prices)⟩⟩,⟨⟨(xU6 q prices),(qDF q prices)⟩,⟨(zmz q prices),a200⟩⟩⟩⟩⟩,⟨a1007,(uhm q ⟨ht,bad⟩)⟩⟩
  ·exact uBsC (z:=q) ⟨⟨⟨⟨⟨a29,⟨a855,(Xn7 q prices)⟩⟩,⟨(zSR q prices),⟨a307,a331⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨a346,a349⟩⟩,⟨a298,⟨a293,a160⟩⟩⟩,⟨⟨a297,⟨(g5ofgplain_hz q b.hz),(xSf q prices)⟩⟩,⟨⟨(xU6 q prices),(qDF q prices)⟩,⟨(zmz q prices),a200⟩⟩⟩⟩⟩,⟨a992,(uhm q ⟨ht,bad⟩)⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a17:=wef q failB
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a200:=VOK q tFee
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
   ·exact uBsN (z:=q) ⟨⟨(wiC q bad3),a327⟩,⟨a133,⟨(wix q failB),(wth q bad8)⟩⟩⟩ (uf5 q r.tn) (ueI q band.xx) (xfw q prices) (zSR q prices) (zjX q prices) (uen q r.r4) (udW q r.dn) (wg9 q bad6) (whI q bad7) (Xn7 q prices) (FbJ q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (qDF q prices) (wm1 q fine256) (qDR q prices) (Vwk q band) (wjt q bad4) a17 a115 a117 a118 a125 a160 a200 a285 a293 a295 a296 a306 a311 a320 (ubz q pos) a331 a341 a348 a349 a350 a458 a682 a836 a855
   ·exact uBsY (z:=q) ⟨(wiC q bad3),⟨(wix q failB),(wth q bad8)⟩⟩ (uf5 q r.tn) (ueI q band.xx) (xfw q prices) (zSR q prices) (zjX q prices) (uen q r.r4) (udW q r.dn) (wg9 q bad6) (whI q bad7) (Xn7 q prices) (FbJ q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (qDF q prices) (wm1 q fine256) (qDR q prices) (Vwk q band) (wjt q bad4) a17 a115 a117 a118 a125 a133 a160 a200 a285 a293 a295 a296 a306 a311 a320 a327 a331 a341 a348 a349 a350 a458 a682 a836 a855
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a10:=wei q gate.crossFour68
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a200:=VOK q tFee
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
   have a506:=Vin q prices
   have a860:=Xn7 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBsj (z:=q) (uen q r.r4) (wm1 q fine256) (ueI q band.xx) (FbJ q prices) (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (zSR q prices) (zjX q prices) (zmg q prices) a10 a115 a118 a125 a127 a160 a200 (ugM q bad) a293 a294 a301 a302 a306 a307 a320 (ubz q pos) a331 a341 a348 a350 a458 a506 a860
   ·exact uBsu (z:=q) (uen q r.r4) (wm1 q fine256) (ueI q band.xx) (FbJ q prices) (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (zSR q prices) (zjX q prices) (zmg q prices) a10 a115 a118 a125 a130 a133 a160 a200 (ugM q bad) a293 a294 a301 a302 a306 a307 a320 a327 a331 a341 a348 a350 a458 a506 a860
theorem stf32 {x:ℕ->ℚ} {z back:ℚ} (wall32:Wall32At x) (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23))
 :Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have a8:=wii q gate.cross15
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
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
 have a158:=XdG q tFee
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
 have a356:=xdB q (by simpa only [q,wcc] using prices)
 have a381:=xoq q (by simpa only [q,wcc] using prices)
 have a390:=xQC q (by simpa only [q,wcc] using prices)
 have a409:=xTR q (by simpa only [q,wcc] using prices)
 have a489:=uCI3 q (by simpa only [q,wcc] using spprices) rfl
 have a592:=uCKF q (by simpa only [q,wcc] using prices) rfl (by norm_num [q])
 have a719:=uCLI q (by simpa only [q,wcc] using prices) rfl
 have a770:=uAxz q (by simpa only [q,wcc] using prices)
 have a826:=uAyS q (by simpa only [q,wcc] using prices)
 have a847:=Xm9 q (by simpa only [q,wcc] using prices)
 have a882:=FmD q (by simpa only [q,wcc] using prices)
 have a966:=uml q geo.tr.1
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1089:=VSI q band
 have a1090:=u7N q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3e (z:=q) a350 a882 a130 a293 a298 a337 a348 a356 a847 (wsN q band) a8 a10 a19 a115 a118 a127 a136 a137 a149 a158 (ugS q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a346 a381 a390 a719
  ·exact uB3f (z:=q) a350 a882 a298 a348 a356 a847 (wsN q band) a8 a10 a19 a115 a118 a127 a130 a158 (ugS q bad) a293 a294 a300 a302 a307 a320 a331 a337 a341 a346 a381 a390 a719
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3g (z:=q) a9 a18 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a139 a149 a158 (uf9 q bad) a293 a294 a298 a300 a302 a307 (ukz q fee pos) a320 (ubz q pos) a327 a330 a337 a348 a349 a356 a409 a847 a882 a1090 a966 a1011
  ·exact uB3h (z:=q) a9 a18 a20 a115 a118 a122 a127 a130 a134 a136 a137 a149 a158 (uf9 q bad) a293 a294 a298 a300 a302 a307 a320 a327 a332 a337 a341 a348 a349 a356 a409 a847 a882 a1090 a966
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3i (z:=q) a12 (weX q bad) a115 a118 a127 a130 a134 a158 a293 a294 a300 a302 a307 (ukz q fee pos) a320 a327 a348 a350 a770 a847 a882
  ·exact uB3j (z:=q) a12 a356 a882 a13 (weX q bad) a115 a118 a127 a130 a134 a158 a293 a294 a300 a302 a307 a320 a327 a337 a341 a346 a348 a350 a381 a719 a770
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3k (z:=q) a8 a9 a19 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a139 a149 a158 (ugA q bad) a293 a294 a300 a302 a307 (ukz q fee pos) a320 (ubz q pos) a327 a330 a337 a346 a348 a349 a350 a356 a381 a409 a719 a847 a882 a1089 a1010 a1011
  ·exact uB3l (z:=q) a8 a9 a19 a20 a115 a118 a127 a130 a158 (ugA q bad) a293 a294 a300 a302 a307 a320 a331 a337 a341 a346 a348 a349 a350 a356 a381 a409 a719 a847 a882 a1089
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3m (z:=q) (zyj q band) a137 a149 (by change q.dt<=0;norm_num[q]) (zww q (by simpa only [q,wcc] using prices)) a770 a12 a293 a298 a337 a356 a1089 (wcX q gate.crossFour73) a13 a115 a118 a127 a130 a136 a158 (ugL q bad) a294 a302 a307 a320 (ubz q pos) a331 a348 a349 a409 a847 a882
  ·exact uB3n (z:=q) a134 a327 a847 (zww q (by simpa only [q,wcc] using prices)) a409 a770 (by change q.dt<=0;norm_num[q]) a12 a1089 (zEb q band) (wcX q gate.crossFour73) a13 a115 a118 a127 a130 a158 (ugL q bad) a293 a294 a298 a302 a307 a320 a331 a337 a341 a348 a349 a356 a882
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3o (z:=q) (zww q (by simpa only [q,wcc] using prices)) a12 a13 a115 a118 a127 a130 a134 a158 (ugK77_weak q bad) a293 a294 a300 a302 a307 (ukz q fee pos) a320 a327 a337 a345 a348 a592 a770 a882
  ·exact uB3p (z:=q) a12 a13 a115 a118 a127 a130 a134 a158 (ugK77_weak q bad) a293 a294 a300 a302 a307 a320 a327 a337 a341 a348 a356 a381 a770
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3q (z:=q) a381 a12 a115 a118 a127 a130 a134 a158 (ugJ77_weak q bad) a293 a294 a300 a302 a307 (ukz q fee pos) a320 a327 a348 a350 a770 a847 a882
  ·exact uB3r (z:=q) a130 a356 a882 a12 a115 a118 a127 a134 a158 (ugJ77_weak q bad) a293 a294 a300 a302 a307 a320 a327 a331 a337 a341 a346 a348 a350 a381 a719 a770
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3s (z:=q) a8 a9 a10 a19 a115 a118 a122 a127 a129 a130 a134 a136 a137 a139 a149 a158 (ugC q bad) a293 a294 a298 a300 a302 a307 (ukz q fee pos) a320 (ubz q pos) a327 a330 a337 a346 a348 a350 a356 a381 a390 a409 a719 a847 a882 a1089 a1010 a1011
  ·exact uB3t (z:=q) a8 a9 a10 a19 a115 a118 a127 a130 a158 (ugC q bad) a293 a294 a298 a300 a302 a307 a320 a331 a337 a341 a346 a348 a350 a356 a381 a390 a409 a719 a847 a882 a1089
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3u (z:=q) (by change q.dt<=0;norm_num[q]) (zww q (by simpa only [q,wcc] using prices)) a13 a127 a130 a134 a136 a137 a149 (ugE q bad) a294 a302 a307 (ukz q fee pos) a320 (ubz q pos) a327 a345 a348 a349 a356 a592 a770 a882
  ·exact uB3v (z:=q) a127 a134 a349 a350 (zww q (by simpa only [q,wcc] using prices)) a12 a13 a136 a140 a158 (ugE q bad) a293 a294 a302 a307 a320 a327 a333 a337 a345 a348 a356 a381 a592 a770 a826 a882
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
  ·exact uB3w (z:=q) ⟨⟨⟨⟨a9,(xQe q (by simpa only [q,wcc] using spprices))⟩,⟨a307,⟨a331,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,a341⟩,⟨a302,⟨a298,a293⟩⟩⟩,⟨⟨a347,⟨(g3variation q bad).2.1,(xlb q (by simpa only [q,wcc] using prices))⟩⟩,⟨(g3variation q bad).1,⟨a158,a356⟩⟩⟩⟩⟩
  ·exact uB3x (z:=q) ⟨⟨⟨⟨a20,(xQe q (by simpa only [q,wcc] using spprices))⟩,⟨a307,⟨a331,a348⟩⟩⟩,⟨⟨a127,a130⟩,⟨a115,⟨a118,a337⟩⟩⟩⟩,⟨⟨⟨a320,a294⟩,⟨a341,⟨a302,a298⟩⟩⟩,⟨⟨a293,⟨(g3variation q bad).2.1,(xlb q (by simpa only [q,wcc] using prices))⟩⟩,⟨(g3variation q bad).1,⟨a158,a356⟩⟩⟩⟩⟩
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3y (z:=q) ⟨⟨⟨(xQC q (by simpa only [q,wcc] using prices)),(Xm9 q (by simpa only [q,wcc] using prices))⟩,⟨(g5ofG77_gG2tightgaterv10p0f1k24 q gate.g77),(g5ofG77_ggaph20 q gate.g77)⟩⟩,⟨⟨(g5ofG77_ggapp185 q gate.g77),(g5ofG77_ggapp213 q gate.g77)⟩,⟨(g5ofG77_gplaneh25 q gate.g77),⟨(g5ofG77_gplaneh4 q gate.g77),(udf q b.p15)⟩⟩⟩⟩ a381 a118 a293 a330 a337 a341 a122 a140 a332 a409 a966 a1010 a1011 a1090 (wio q geo.tr.2) (wsN q band) (xTQ q band) (zU1 q band) (wwk q band) (qYW q band) a298 a350 (zww q (by simpa only [q,wcc] using prices)) a331 a12 a1089 a13 a127 a130 a134 a136 a137 a149 a158 (ugj q badL) a294 a300 a302 a307 a320 (ubz q pos) a327 a348 a349 a356 a770 a882
  ·exact uB3z (z:=q) ⟨⟨⟨⟨⟨⟨a13,⟨a127,a134⟩⟩,⟨a136,⟨a140,a158⟩⟩⟩,⟨⟨(umf q badR),⟨(ugj q badL),a293⟩⟩,⟨⟨a294,a298⟩,⟨a302,a307⟩⟩⟩⟩,⟨⟨⟨a320,⟨a327,a333⟩⟩,⟨⟨a337,a348⟩,⟨a349,a356⟩⟩⟩,⟨⟨a350,⟨(zww q (by simpa only [q,wcc] using prices)),a130⟩⟩,⟨⟨a149,a341⟩,⟨a390,a409⟩⟩⟩⟩⟩,(g5Wall32_of_prop q (wall32 joint cr xr band))⟩,⟨(from_gb32joint76x32k0 q band),⟨(from_gb32cut75f q band),(from_gb32cut75v10 q band)⟩⟩⟩
theorem VkK {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23))
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ex32:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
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
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a19:=wdN q gate.short41b
 have a27:=zvD q fit.size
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
 have a158:=XdG q tFee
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
 have a356:=xdB q prices
 have a381:=xoq q prices
 have a390:=xQC q prices
 have a409:=xTR q prices
 have a411:=xWU q prices
 have a418:=xVG q prices
 have a434:=xSw q prices
 have a474:=uAwZ q prices
 have a587:=uAfr q prices
 have a591:=uCKE q prices
 have a693:=uAxV q prices
 have a720:=uCLJ q prices
 have a770:=uAxz q prices
 have a826:=uAyS q prices
 have a847:=Xm9 q prices
 have a882:=FmD q prices
 have a974:=uwt q band
 have a975:=u4R q ex32
 have a976:=u4S q band
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs5 (z:=q) (uon q (by have hv:=band.mn;norm_num at hv;exact hv)) a158 (wii q gate.cross15) a847 a882 a11 a293 a294 a337 (xSo q prices) a974 a10 a19 a115 a117 a125 a126 a133 a136 a149 (ugD q bad) a301 a302 a305 a307 a313 (ukz q fee pos) a320 (ubz q pos) a327 a348 a349 a350 a356 a826
  ·exact uBtG (z:=q) a341 (wii q gate.cross15) a847 a882 a11 a294 (xSo q prices) a974 a10 a19 a115 a117 a125 a126 a133 a136 a158 (ugD q bad) a293 a301 a302 a305 a307 a313 a320 a327 a337 a348 a349 a350 a356 a826
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtR (z:=q) a19 a115 a118 a127 a130 a158 (ugb q bad) a293 a294 a302 a307 (ukz q fee pos) a320 a331 a341 a349 a350 a390 a882
  ·exact uBtc (z:=q) a19 a115 a118 a127 a130 a158 (ugb q bad) a293 a294 a298 a302 a307 a320 a331 a337 a341 a349 a350 a356 a882
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtl (z:=q) ⟨⟨⟨⟨⟨⟨a411,(wcX q gate.crossFour73)⟩,⟨a19,a826⟩⟩,⟨⟨(qDj q prices),(qzE q prices)⟩,⟨a409,a770⟩⟩⟩,⟨⟨⟨a307,a331⟩,⟨a348,a127⟩⟩,⟨⟨a130,a115⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩⟩,⟨⟨⟨⟨a320,a294⟩,⟨a341,a302⟩⟩,⟨⟨a346,a349⟩,⟨a298,a293⟩⟩⟩,⟨⟨⟨a136,a297⟩,⟨a284,(xSo q prices)⟩⟩,⟨⟨(xWP q prices),(xlb q prices)⟩,⟨a158,⟨a882,a356⟩⟩⟩⟩⟩⟩,⟨a974,(uhm q ⟨ht,bad⟩)⟩⟩
  ·exact uBtu (z:=q) ⟨⟨⟨⟨⟨⟨a411,(wcX q gate.crossFour73)⟩,⟨a19,a826⟩⟩,⟨⟨(qDj q prices),(qzE q prices)⟩,⟨a409,a770⟩⟩⟩,⟨⟨⟨a307,a331⟩,⟨a348,a127⟩⟩,⟨⟨a130,a115⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩⟩,⟨⟨⟨⟨a320,a294⟩,⟨a341,a302⟩⟩,⟨⟨a346,a349⟩,⟨a298,a293⟩⟩⟩,⟨⟨⟨a136,a297⟩,⟨a284,(xSo q prices)⟩⟩,⟨⟨(xWP q prices),(xlb q prices)⟩,⟨a158,⟨a882,a356⟩⟩⟩⟩⟩⟩,⟨a974,(uhm q ⟨ht,bad⟩)⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a158:=XdG q tFee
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
   have a356:=xdB q prices
   have a411:=xWU q prices
   have a418:=xVG q prices
   have a474:=uAwZ q prices
   have a587:=uAfr q prices
   have a693:=uAxV q prices
   have a847:=Xm9 q prices
   have a882:=FmD q prices
   have a974:=uwt q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBt5 (z:=q) ⟨⟨⟨⟨⟨⟨⟨a411,⟨(wnp q bad5),(zin q bad1)⟩⟩,⟨(wei q gate.crossFour68),⟨(wcX q gate.crossFour73),a17⟩⟩⟩,⟨⟨(wiC q bad3),⟨(zfL q bad2),(zdH q bad0)⟩⟩,⟨⟨(wg1 q gate.crossPlus73),(xHS q bad11)⟩,⟨(qDj q prices),(qzE q prices)⟩⟩⟩⟩,⟨⟨⟨(zeg q bad9),⟨a327,a307⟩⟩,⟨a331,⟨a348,(g5ofgplain_p17 q b.p17)⟩⟩⟩,⟨⟨a115,⟨a118,a350⟩⟩,⟨⟨a337,a320⟩,⟨a294,a341⟩⟩⟩⟩⟩,⟨⟨⟨⟨(ubz q pos),⟨a293,a133⟩⟩,⟨(g5ofgmove_ha q r.ha),⟨(g5ofgmove_sn q r.sn),a126⟩⟩⟩,⟨⟨a117,⟨a125,a136⟩⟩,⟨⟨a285,(g5ofgplain_p12 q b.p12)⟩,⟨a312,a306⟩⟩⟩⟩,⟨⟨⟨(g5ofgplain_p16 q b.p16),⟨(g5ofgmove_ht q r.ht),(g5ofgplain_p13rev q b.p13)⟩⟩,⟨⟨a295,a296⟩,⟨(by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]),(wix q failB)⟩⟩⟩,⟨⟨(xWP q prices),⟨(xlb q prices),a847⟩⟩,⟨⟨(g5ofgmove_r5 q r.r5),(g5ofgmove_r2 q r.r2)⟩,⟨a158,a356⟩⟩⟩⟩⟩⟩,⟨a974,(qkB q band)⟩⟩,⟨⟨(qzY q band),(g5geog5D123 q geo.tr.1)⟩,⟨(g5geog5D128 q geo.tr.2),(g5bandg5D201 q band)⟩⟩⟩
   ·exact uBuG (z:=q) ⟨⟨⟨⟨⟨⟨⟨(wnp q bad5),⟨(wiC q bad3),(zfL q bad2)⟩⟩,⟨(zdH q bad0),⟨a17,a115⟩⟩⟩,⟨⟨a117,⟨a118,a125⟩⟩,⟨a126,⟨a133,a136⟩⟩⟩⟩,⟨⟨⟨a158,⟨a285,a293⟩⟩,⟨a294,⟨a295,a296⟩⟩⟩,⟨⟨a306,⟨a307,a312⟩⟩,⟨⟨a320,a327⟩,⟨a331,a337⟩⟩⟩⟩⟩,⟨⟨⟨⟨a341,⟨a348,a350⟩⟩,⟨a356,⟨a411,a847⟩⟩⟩,⟨⟨(by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]),⟨(xWP q prices),(qzE q prices)⟩⟩,⟨(qDj q prices),⟨(zin q bad1),(g5ofgmove_ht q r.ht)⟩⟩⟩⟩,⟨⟨⟨(g5ofG77_gG2sweep50d45 q gate.g77),⟨(g5ofW77_gG2phi1110 q w77),(g5ofW77_gG2phi1410 q w77)⟩⟩,⟨(g5ofW77_gG2phi1710 q w77),⟨(g5ofW77_gG2phi2010 q w77),(g5ofW77_gG2center11 q w77)⟩⟩⟩,⟨⟨(g5ofW77_gG2center5 q w77),⟨(g5ofW77_gG2center10 q w77),(g5ofW77_gG2center12 q w77)⟩⟩,⟨⟨(g5ofW77_gG2center13 q w77),(g5ofG77_gG2evolvev4p0f1k16 q gate.g77)⟩,⟨(g5ofG77_gG2tightgater34d110 q gate.g77),(g5ofG77_gG2tightgater35d45 q gate.g77)⟩⟩⟩⟩⟩⟩,(g5Wall32_of_prop q (ex.wall32 joint cr xr band))⟩,⟨a974,⟨(qkB q band),(qzY q band)⟩⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have tFee:=tight rfl
   norm_num at tFee
   have a8:=wii q gate.cross15
   have a9:=wg1 q gate.crossPlus73
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a43:=wkr q fit.area
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a137:=uon q mn
   have a149:=upJ q cutX
   have a158:=XdG q tFee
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
   have a381:=xoq q prices
   have a434:=xSw q prices
   have a587:=uAfr q prices
   have a847:=Xm9 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBuP (z:=q) (qzE q prices) (uf5 q r.tn) (udr q b.p10) (wdJ q gate.cross3) a125 (ueR q b.p17) a133 a293 (ujr q hoff) a327 (ud3 q b.p8) (ug5 q rfl) (udh q b.n0) (udt q b.n3) (by change ((-40000)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0;dsimp only [q];linarith only [fit.width]) (qzy q prices) (unh q r.bn) a337 (xdB q prices) (FmD q prices) (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uwt q band) a8 a9 a17 a19 a43 a115 a117 a126 a136 a137 a149 a158 (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 (ubz q pos) a381 a434 a847
   ·exact uBuW (z:=q) (qzE q prices) (uf5 q r.tn) (udr q b.p10) (wdJ q gate.cross3) (ueR q b.p17) (ujr q hoff) a307 (ud3 q b.p8) (ug5 q rfl) (udh q b.n0) (udt q b.n3) (by change ((-40000)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0;dsimp only [q];linarith only [fit.width]) (qzy q prices) (unh q r.bn) (xdB q prices) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) a136 (FmD q prices) (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (uwt q band) a8 a9 a17 a19 a43 a115 a117 a125 a126 a133 a158 (ugM q bad) a285 a293 a294 a299 a302 a303 a305 a312 a313 a320 a327 a337 a341 a381 a434 a587 a847
end ProximityPrize.SubmissionBinaryLower.ucl
