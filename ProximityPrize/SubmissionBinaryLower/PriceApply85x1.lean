import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x20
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
theorem sta512 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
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
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a402:=give56 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a538:=uAwl q (by simpa only [q,mul_zero,add_zero] using prices)
 have a539:=uAwm q (by simpa only [q,mul_zero,add_zero] using prices)
 have a795:=uCLl q (by simpa only [q,mul_zero,add_zero] using prices)
 have a942:=uAT9 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a1091:=uCFa q band
 constructor
 ·by_contra! bad
  exact uB0i (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugS q bad) a294 a298 a302 a317 a320 a331 a341 a348 a350 a402 a942
 ·by_contra! bad
  exact uB0j (z:=q) a20 a115 a118 a127 a130 a174 a175 (uf9 q bad) a294 a300 a302 a317 a320 a331 a341 a348 a349 a402 a538 a539 a942 a1091
 ·by_contra! bad
  exact uB0k (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a174 a293 a294 a300 a302 a317 a320 a331 a341 a348 a350 a402 a795 a942
 ·by_contra! bad
  exact uB0l (z:=q) a18 a115 a118 a127 a130 a174 a175 (ugA q bad) a294 a298 a302 a317 a320 a331 a341 a348 a402 a538 a942
 ·by_contra! bad
  exact uB0m (z:=q) a11 a13 a115 a118 a127 a130 a174 a175 (ugL q bad) a294 a300 a302 a317 a320 a331 a341 a348 a402 a538 a942
 ·by_contra! bad
  exact uB0n (z:=q) a13 a115 a118 a127 a130 a174 (ugK q bad) a293 a294 a300 a302 a317 a320 a331 a341 a348 a402 a539 a795 a942
 ·by_contra! bad
  exact uB0o (z:=q) a13 a115 a118 a127 a130 a174 a175 (ugJ q bad) a294 a300 a302 a317 a320 a331 a341 a348 a350 a402 a795 a942
 ·by_contra! bad
  exact uB0p (z:=q) a18 a115 a118 a127 a130 a174 a175 (ugC q bad) a294 a298 a302 a317 a320 a331 a341 a348 a402 a538 a942
 ·by_contra! bad
  exact uB0q (z:=q) a13 a127 a130 a134 a140 a174 a175 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a402 a795 a942
 ·by_contra! bad
  exact uBtF (z:=q) a19 a115 a118 a127 a130 a134 a174 a175 (ugB q bad) a294 a302 a317 a320 a327 a348 a349 a350 a402 a539 a942
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uB0r (z:=q) a20 a115 a118 a127 a130 a174 a175 (uhR q badx6) a294 a300 a302 a317 a320 a331 a348 a349 a538 a539
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0s (z:=q) a13 a127 a130 a134 a140 a174 a175 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a402 a795 a942
theorem uCXt {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a402:=give56 q prices
 have a538:=uAwl q prices
 have a539:=uAwm q prices
 have a893:=uAgc q prices
 have a919:=uAy4 q prices
 have a942:=uAT9 q prices
 have a977:=uATb q band
 have a978:=uAvj q
 constructor
 ·by_contra! bad
  exact done25 (z:=q) a11 a115 a117 a125 a126 a133 a174 a175 (ugD q bad) a294 a301 a302 a305 a313 a317 a320 a327 a341 a348 a349 a350 a402 a942
 ·by_contra! bad
  exact done26 (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugb q bad) a294 a298 a302 a317 a320 a331 a341 a349 a350 a402 a942
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done27 (z:=q) a30 a115 a118 a127 a130 a174 a175 a293 a294 a297 a298 a302 a317 a320 a331 a337 a341 a346 a349 a350 a402 a538 a539 a893 a919 a942 a977 a978 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a275:=ury q ri
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a460:=uAwU q prices
   have a893:=uAgc q prices
   have a919:=uAy4 q prices
   have a942:=uAT9 q prices
   have a977:=uATb q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done28 (z:=q) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a30 a115 a117 a125 a126 a133 a174 a175 a275 a285 a293 a294 a295 a296 a306 a311 a312 a317 a320 a327 a331 a337 a341 a348 a350 a460 a893 a919 a942 a977
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=atom17 q failB
   have a20:=atom20 q gate.wr72
   have a30:=atom30 q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a298:=uf5 q r.tn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a460:=uAwU q prices
   have a893:=uAgc q prices
   have a942:=uAT9 q prices
   by_contra! bad
   exact done29 (z:=q) a17 a20 a30 a115 a117 a125 a126 a133 a174 (ugM q bad) a285 a294 a298 a299 a302 a303 a307 a312 a317 a320 a327 a337 a341 a348 a460 a893 a942
theorem sta64 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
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
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a317:=um6 q fee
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
 have a373:=give24 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a453:=uCIi q (by simpa only [q,mul_zero,add_zero] using prices)
 have a573:=uCJ0 q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a625:=uAw5 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a752:=uAxp q (by simpa only [q,mul_zero,add_zero] using prices)
 have a800:=uAyE q (by simpa only [q,mul_zero,add_zero] using prices)
 constructor
 ·by_contra! bad
  exact uB0t (z:=q) a19 a65 a115 a118 a127 a130 a143 (ugS q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a350 a373
 ·by_contra! bad
  exact uB0u (z:=q) a9 a65 a115 a118 a127 a130 a143 (uf9 q bad) a293 a294 a300 a302 a307 a317 a320 a331 a337 a348 a453 a625 a752
 ·by_contra! bad
  exact uB0v (z:=q) a12 a13 (atom34 q bad) a115 a118 a127 a130 a143 a293 a294 a300 a302 a317 a320 a331 a348 a350 a752 a800
 ·by_contra! bad
  exact uB0w (z:=q) a9 a20 a65 a115 a118 a127 a130 a143 (ugA q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a373 a625
 ·by_contra! bad
  exact uB0x (z:=q) a11 a13 a115 a118 a127 a130 a143 a159 (ugL q bad) a294 a300 a302 a307 a317 a320 a331 a337 a341 a348 a453 a752
 ·by_contra! bad
  exact uB0y (z:=q) a12 a13 a115 a118 a127 a130 a143 (ugK q bad) a293 a294 a300 a302 a317 a320 a331 a341 a348 a752 a800
 ·by_contra! bad
  exact uB0z (z:=q) a12 a115 a118 a127 a130 a143 (ugJ q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a350 a373 a752 a800
 ·by_contra! bad
  exact uB00 (z:=q) a9 a20 a65 a115 a118 a127 a130 a143 (ugC q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a373 a625
 ·by_contra! bad
  exact uB01 (z:=q) a13 a127 a130 a134 a140 a143 a144 a264 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a348 a349 a752 a800
 ·by_contra! bad
  exact uBtH (z:=q) a19 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ugB q bad) a294 a300 a302 a317 a320 a327 a348 a350 a453 a752
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uB02 (z:=q) a9 a20 a65 a115 a118 a127 a130 (uhR q badx6) a293 a294 a300 a302 a317 a320 a331 a337 a346 a348 a373 a453 a573 a625
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB03 (z:=q) a13 a65 a127 a130 a134 a140 a143 a144 a159 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a348 a350 a453 a752 a800
theorem mova64 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a35:=atom35 q fit.volume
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
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a574:=uCJ1 q prices
 have a625:=uAw5 q prices
 have a647:=uCKi q prices
 have a752:=uAxp q prices
 have a800:=uAyE q prices
 have a829:=uAyU q prices
 have a917:=uAy3 q prices
 have a953:=uAzI q prices
 constructor
 ·by_contra! bad
  exact done30 (z:=q) a10 a11 a35 a65 a115 a117 a125 a126 a133 a143 (ugD q bad) a293 a301 a302 a305 a313 a317 a320 a327 a337 a348 a349 a574 a647
 ·by_contra! bad
  exact done31 (z:=q) a8 a65 a115 a118 a127 a130 a143 (ugb q bad) a293 a294 a302 a317 a320 a331 a337 a349 a350 a625 a647 a752 a800
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done32 (z:=q) a65 a115 a118 a127 a130 a143 a293 a294 a302 a307 a317 a320 a331 a337 a348 a349 a350 a574 a647 a752 a800 a829 a917 a953 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have a17:=atom17 q failB
   have a65:=atom65 q triple
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a143:=ume q cut
   have a275:=ury q ri
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a917:=uAy3 q prices
   have a953:=uAzI q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done33 (z:=q) (atom2 q bad3) (atom7 q bad7) a17 a65 a115 a117 a125 a126 a143 a275 a285 a293 a294 a295 a296 a306 a312 a317 a320 a331 a337 a348 a349 a350 a917 a953
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a65:=atom65 q triple
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a143:=ume q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a829:=uAyU q prices
   by_contra! bad
   exact done34 (z:=q) a8 a17 a35 a43 a65 a115 a117 a125 a126 a133 a143 (ugM q bad) a285 a293 a294 a299 a301 a302 a303 a305 a312 a313 a317 a320 a327 a348 a350 a829
theorem uDfO {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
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
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a189:=um4 q cut
 have a190:=unM q mn
 have a272:=uAZo q le
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a350:=udt q b.n3
 have a378:=give29 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a406:=give60 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a422:=give76 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a495:=uCI8 q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have a521:=uCJQ q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a530:=uCJU q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a603:=uAwv q (by simpa only [q,mul_zero,add_zero] using prices)
 have a840:=uAyZ q (by simpa only [q,mul_zero,add_zero] using prices)
 have a900:=uAyu q (by simpa only [q,mul_zero,add_zero] using prices)
 have a958:=uAzL q (by simpa only [q,mul_zero,add_zero] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 have a1092:=uCFb q band
 constructor
 ·by_contra! bad
  exact uB04 (z:=q) a8 a10 a30 a127 a130 a134 a140 a189 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a346 a350 a378 a422 a521
 ·by_contra! bad
  exact uB05 (z:=q) a9 a30 a127 a130 a134 a140 a189 a190 (uf9 q bad) a294 a300 a302 a320 a327 a333 a341 a346 a406 a422 a521 a530
 ·by_contra! bad
  exact uB06 (z:=q) a12 a30 (atom34 q bad) a127 a130 a134 a139 a140 a189 a190 a294 a300 a302 a327 a333 a341 a350 a422 a603 a900
 ·by_contra! bad
  exact uB07 (z:=q) a9 a20 a127 a130 a134 a140 a189 a190 (ugA q bad) a294 a300 a302 a320 a327 a333 a341 a346 a348 a422 a521 a900
 ·by_contra! bad
  exact uB08 (z:=q) a9 a11 a127 a130 a134 a139 a140 a189 a190 (ugL q bad) a294 a300 a302 a327 a333 a341 a345 a348 a422 a495 a900
 ·by_contra! bad
  exact uB09 (z:=q) a12 a13 a30 a127 a130 a134 a139 a140 a189 a190 (ugK q bad) a294 a300 a302 a327 a333 a341 a348 a350 a603
 ·by_contra! bad
  exact uB1A (z:=q) a12 a30 a127 a130 a134 a140 a189 a190 (ugJ q bad) a294 a300 a302 a320 a327 a333 a341 a350 a422 a603 a900
 ·by_contra! bad
  exact uB1B (z:=q) a9 a19 a30 a127 a130 a134 a140 a189 (ugC q bad) a293 a294 a300 a302 a320 a327 a333 a346 a348 a378 a422 a521
 ·by_contra! bad
  exact uB1C (z:=q) a9 a10 a13 a19 a122 a127 a130 a134 a139 a140 a189 a190 (ugE q bad) a293 a294 a298 a300 a302 a320 a327 a333 a341 a346 a348 a495 a521 a840 a900 a1092 a991
 ·by_contra! bad
  exact uBtI (z:=q) a10 a11 a12 a13 a19 a122 a127 a130 a139 a140 a189 a190 (ugB q bad) a272 a294 a300 a302 a320 a327 a333 a341 a346 a348 a350 a521 a530 a840 a900 a958 a981 a986
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uB1D (z:=q) a9 a115 a118 a127 a130 a134 a189 a190 (uhR q badx6) a294 a300 a302 a320 a327 a341 a346 a348 a422 a521 a530 a900
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1E (z:=q) a12 a30 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a346 a348 a521 a603 a840 a900
theorem uCX8 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a21:=atom21 q fit.spread
 have a30:=atom30 q fine512
 have a35:=atom35 q fit.volume
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a189:=um4 q cut
 have a190:=unM q mn
 have a274:=u3r q ri
 have a294:=udW q r.dn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a378:=give29 q prices
 have a522:=uAwh q prices
 have a603:=uAwv q prices
 have a701:=uCLC q prices
 have a825:=uAyR q prices
 have a840:=uAyZ q prices
 have a900:=uAyu q prices
 have a958:=uAzL q prices
 have a980:=uwu q fst
 have a981:=uwv q shift
 have a982:=uCGC q geo.tr.1
 constructor
 ·by_contra! bad
  exact done35 (z:=q) a10 a11 a30 a125 a126 a130 a133 a138 a189 a190 (ugD q bad) a294 a301 a302 a305 a313 a327 a333 a341 a348 a840 a958
 ·by_contra! bad
  exact done36 (z:=q) a8 a19 a127 a130 a133 a138 a189 a190 (ugb q bad) a274 a294 a301 a302 a304 a320 a327 a333 a341 a350 a522 a900
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done37 (z:=q) a10 a13 a21 a30 a35 a115 a118 a122 a127 a130 a133 a138 a189 a190 a294 a302 a304 a320 a327 a333 a341 a348 a349 a350 a378 a603 a701 a825 a900 a980 a981 a982 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a12:=atom12 q gate.cross3
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q failB
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a120:=uADr q r.r1
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a189:=um4 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a302:=udy q r.un
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a370:=give21 q prices
   have a710:=uCLE q prices
   have a825:=uAyR q prices
   have a980:=uwu q fst
   have a983:=uCGD q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done38 (z:=q) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a12 a13 a17 a117 a118 a120 a122 a125 a127 a130 a133 a138 a189 a285 a293 a294 a295 a296 a302 a305 a306 a311 a313 a320 a327 a341 a348 a349 a350 a370 a710 a825 a980 a983
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a189:=um4 q cut
   have a190:=unM q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a311:=umJ q ln
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a370:=give21 q prices
   have a522:=uAwh q prices
   have a690:=uCK5 q prices
   by_contra! bad
   exact done39 (z:=q) a9 a10 a17 a43 a125 a126 a133 a138 a189 a190 (ugM q bad) a285 a294 a299 a301 a302 a303 a305 a311 a312 a313 a327 a333 a341 a370 a522 a690
theorem uDfP {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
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
 have fine128:=band.fine (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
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
 have a274:=u3r q ri
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a421:=give75 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a448:=uAwQ q (by simpa only [q,mul_zero,add_zero] using prices)
 have a721:=uCLK q (by simpa only [q,mul_zero,add_zero] using prices)
 have a766:=uAxx q (by simpa only [q,mul_zero,add_zero] using prices)
 have a790:=uAx9 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a839:=uCLs q (by simpa only [q,mul_zero,add_zero] using prices)
 have a937:=uAzD q (by simpa only [q,mul_zero,add_zero] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 have a1080:=uAAm q band
 have a1093:=uCFc q band
 constructor
 ·by_contra! bad
  exact uB1F (z:=q) a10 a19 a28 a127 a130 a134 a140 a151 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a421 a790
 ·by_contra! bad
  exact uB1G (z:=q) a9 a20 a28 a127 a130 a134 a140 a151 (uf9 q bad) a293 a294 a300 a302 a307 a320 a327 a333 a421 a448 a721
 ·by_contra! bad
  exact uB1H (z:=q) a13 a28 (atom34 q bad) a127 a130 a134 a139 a140 a151 a293 a294 a300 a302 a327 a333 a348 a350 a448 a766 a839
 ·by_contra! bad
  exact uB1I (z:=q) a9 a20 a127 a130 a134 a140 a151 (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a333 a348 a421 a721 a790
 ·by_contra! bad
  exact uB1J (z:=q) a11 a12 a127 a130 a134 a140 a151 a152 (ugL q bad) a294 a300 a302 a307 a320 a327 a333 a341 a348 a448 a790
 ·by_contra! bad
  exact uB1K (z:=q) a13 a28 a127 a130 a134 a139 a140 a151 (ugK q bad) a293 a294 a300 a302 a327 a333 a348 a350 a448 a766 a839
 ·by_contra! bad
  exact uB1L (z:=q) a12 a13 a28 a127 a130 a134 a139 a140 a151 (ugJ q bad) a293 a294 a300 a302 a327 a333 a348 a350 a766 a839
 ·by_contra! bad
  exact uB1M (z:=q) a10 a19 a28 a127 a130 a134 a140 a151 (ugC q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a421 a790
 ·by_contra! bad
  exact uB1N (z:=q) a13 a28 a122 a127 a130 a134 a140 a151 a152 (ugE q bad) a274 a293 a294 a300 a302 a320 a327 a341 a348 a766 a790 a937 a991
 ·by_contra! bad
  exact uBtJ (z:=q) a10 a13 a19 a28 a122 a127 a130 a134 a139 a151 a152 (ugB q bad) a293 a294 a300 a302 a320 a327 a333 a341 a347 a348 a350 a766 a790 a937 a981 a986
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uB1O (z:=q) a9 a20 a28 a115 a118 a127 a130 a134 a151 a152 (uhR q badx6) a294 a300 a302 a320 a327 a341 a348 a349 a721 a1093 a1080
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1P (z:=q) a13 a28 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a348 a350 a448 a766 a839
theorem uCX9 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a21:=atom21 q fit.spread
 have a28:=atom28 q fine128
 have a35:=atom35 q fit.volume
 have a43:=atom43 q fit.area
 have a115:=udf q b.p15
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
 have a274:=u3r q ri
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a448:=uAwQ q prices
 have a472:=uAwY q prices
 have a473:=uAfh q prices
 have a590:=uAwt q prices
 have a742:=uAxm q prices
 have a766:=uAxx q prices
 have a937:=uAzD q prices
 have a968:=uAez q band
 have a970:=u0O q band
 have a980:=uwu q fst
 have a981:=uwv q shift
 have a984:=uCGE q band
 have a985:=uCGF q band
 have a986:=u4T q geo.tr.1
 have a987:=uAAn q geo.tr.2
 constructor
 ·by_contra! bad
  exact done40 (z:=q) a10 a11 a28 a35 a43 a125 a126 a130 a133 a138 a151 (ugD q bad) a293 a294 a301 a302 a305 a313 a327 a333 a348 a937
 ·by_contra! bad
  exact done41 (z:=q) a19 a43 a127 a130 a133 a138 a152 (ugb q bad) a274 a304 a320 a327 a333 a350
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done42 (z:=q) a8 a10 a11 a12 a13 a21 a28 a35 a115 a118 a122 a127 a130 a133 a138 a151 a274 a293 a294 a298 a302 a304 a307 a320 a327 a332 a333 a341 a348 a349 a350 a448 a472 a473 a590 a742 a766 a980 a981 a984 a968 a985 a970 a986 a987 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have a11:=atom11 q gate.crossFour73
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q failB
   have a21:=atom21 q fit.spread
   have a28:=atom28 q fine128
   have a35:=atom35 q fit.volume
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a120:=uADr q r.r1
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a302:=udy q r.un
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a472:=uAwY q prices
   have a473:=uAfh q prices
   have a590:=uAwt q prices
   have a742:=uAxm q prices
   have a970:=u0O q band
   have a980:=uwu q fst
   have a988:=uAvk q band
   have a989:=uAvl q band
   have a990:=uCGG q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done43 (z:=q) (atom2 q bad3) (atom5 q bad0) (atom6 q bad6) (atom7 q bad7) a11 a13 a17 a21 a28 a35 a117 a118 a120 a122 a125 a127 a130 a133 a138 a151 a152 a285 a293 a294 a296 a302 a305 a306 a311 a312 a313 a320 a327 a333 a341 a348 a349 a350 a472 a473 a590 a742 a980 a988 a989 a990 a970
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a151:=umS q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a464:=uCIm q prices
   have a473:=uAfh q prices
   have a790:=uAx9 q prices
   by_contra! bad
   exact done44 (z:=q) a10 a17 a43 a125 a126 a133 a138 a151 (ugM q bad) a285 a293 a294 a301 a302 a303 a305 a306 a312 a313 a327 a333 a341 a348 a350 a464 a473 a790
theorem uDfQ {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a378:=give30 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a392:=give46 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a431:=give85 q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a603:=uAww q (by simpa only [q,mul_zero,add_zero] using prices)
 have a732:=uCLQ q (by simpa only [q,mul_zero,add_zero] using prices)
 have a790:=uAyA q (by simpa only [q,mul_zero,add_zero] using prices)
 constructor
 ·by_contra! bad
  exact uB1Q (z:=q) a10 a19 a31 a127 a130 a134 a140 a204 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a378 a790
 ·by_contra! bad
  exact uB1R (z:=q) a11 a31 a127 a130 a134 a140 a204 a205 (uf9 q bad) a294 a300 a302 a320 a327 a333 a341 a346 a348 a431 a603 a790
 ·by_contra! bad
  exact uB1S (z:=q) a12 a31 (atom34 q bad) a127 a130 a134 a140 a204 a205 a294 a300 a302 a320 a327 a333 a341 a350 a392 a603 a732
 ·by_contra! bad
  exact uB1T (z:=q) a9 a19 a31 a127 a130 a134 a140 a204 a205 (ugA q bad) a294 a300 a302 a320 a327 a333 a341 a378 a732 a790
 ·by_contra! bad
  exact uB1U (z:=q) a9 a31 a127 a130 a134 a140 a204 a205 (ugL q bad) a294 a300 a302 a320 a327 a333 a341 a346 a348 a431 a603 a790
 ·by_contra! bad
  exact uB1V (z:=q) a12 a13 a31 a127 a130 a134 a139 a140 a204 a205 (ugK q bad) a294 a300 a302 a327 a333 a341 a348 a350 a603
 ·by_contra! bad
  exact uB1W (z:=q) a12 a31 a127 a130 a134 a140 a204 a205 (ugJ q bad) a294 a300 a302 a320 a327 a333 a341 a350 a378 a603 a732
 ·by_contra! bad
  exact uB1X (z:=q) a9 a20 a31 a127 a130 a134 a140 a204 a205 (ugC q bad) a294 a300 a302 a320 a327 a333 a341 a346 a348 a378 a431
 ·by_contra! bad
  exact uB1Y (z:=q) a11 a31 a130 a140 a204 a205 (ugE q bad) a294 a300 a302 a320 a327 a333 a341 a348 a349 a350 a392 a732
 ·by_contra! bad
  exact uBtK (z:=q) a10 a19 a31 a130 a140 a204 a205 (ugB q bad) a294 a300 a302 a327 a333 a341 a347 a348 a349 a350 a732
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uB1Z (z:=q) a9 a20 a115 a118 a127 a130 a134 a204 a205 (uhR q badx6) a294 a300 a302 a320 a327 a341 a346 a348 a349 a431
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1a (z:=q) a12 a13 a31 a130 a140 a204 (umf q badR) a293 a294 a300 a302 a320 a327 a333 a341 a348 a350 a392 a603
theorem uCYA {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a27:=atom27 q fit.size
 have a31:=atom31 q fine2048
 have a43:=atom43 q fit.area
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a204:=um5 q cut
 have a205:=unN q mn
 have a274:=u3r q ri
 have a294:=udW q r.dn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a350:=udt q b.n3
 have a392:=give46 q prices
 have a603:=uAww q prices
 have a622:=uAfs q prices
 have a736:=uAf4 q prices
 have a878:=uAyo q prices
 have a978:=uAvj q
 have a991:=uyj q geo.tr.1
 constructor
 ·by_contra! bad
  exact done45 (z:=q) a10 a11 a31 a43 a125 a126 a130 a133 a138 a204 a205 (ugD q bad) a294 a301 a302 a305 a313 a327 a333 a341 a348 a392
 ·by_contra! bad
  exact done46 (z:=q) a19 a43 a127 a130 a133 a138 a205 (ugb q bad) a274 a304 a320 a327 a333 a350
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done47 (z:=q) a13 a27 a31 a122 a127 a130 a133 a138 a204 a205 a274 a294 a302 a304 a320 a327 a341 a603 a622 a736 a878 a991 a978 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
    rcases geo.degrees.shifted with e|e
    ·left
     unfold terminalSmall.ut8 at e
     linear_combination e
    ·right
     unfold terminalSmall.umR at e
     linear_combination e
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a11:=atom11 q gate.crossFour73
   have a12:=atom12 q gate.cross3
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a116:=uADq q r.hb
   have a120:=uADr q r.r1
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a302:=udy q r.un
   have a304:=ujs q r.ixn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a622:=uAfs q prices
   have a736:=uAf4 q prices
   have a878:=uAyo q prices
   have a980:=uwu q fst
   have a981:=uwv q shift
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done48 (z:=q) (atom0 q bad5) (atom2 q bad3) a11 a12 a17 a115 a116 a120 a126 a127 a133 a204 a205 a285 a294 a296 a302 a304 a305 a306 a312 a313 a320 a327 a333 a341 a348 a622 a736 a878 a980 a981
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a622:=uAfs q prices
   have a686:=uCK3 q prices
   have a736:=uAf4 q prices
   have a790:=uAyA q prices
   by_contra! bad
   exact done49 (z:=q) a9 a17 a43 a125 a126 a133 a138 a204 a205 (ugM q bad) a285 a294 a301 a302 a303 a305 a306 a312 a313 a327 a333 a341 a348 a622 a686 a736 a790
end ProximityPrize.SubmissionBinaryLower.ucl
