import ProximityPrize.SubmissionBinaryLower.BinPack46
import ProximityPrize.SubmissionBinaryLower.BinPack22
import ProximityPrize.SubmissionBinaryLower.BinPack50
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x14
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
import ProximityPrize.SubmissionBinaryLower.BinPack49
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x5
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.BinPack09
import ProximityPrize.SubmissionBinaryLower.PriceApply85x3
import ProximityPrize.SubmissionBinaryLower.PriceApply85x4
import ProximityPrize.SubmissionBinaryLower.PriceApply85x5
import ProximityPrize.SubmissionBinaryLower.PriceApply85x6
import ProximityPrize.SubmissionBinaryLower.PriceApply85x7
import ProximityPrize.SubmissionBinaryLower.PriceApply85x8
import ProximityPrize.SubmissionBinaryLower.PriceApply85x9
set_option linter.all false
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem stp256 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a160:=um2 q cut
 have a161:=upi q mn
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
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a375:=give26 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a430:=give84 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a531:=uCJV q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a744:=uAxn q (by simpa only [q,mul_zero,add_zero] using prices)
 have a749:=uAxo q (by simpa only [q,mul_zero,add_zero] using prices)
 have a1087:=uAFE q band
 have a1099:=uvs q geo.tr.1
 have a1111:=u0M q geo.tr.2
 have a1128:=uAex q band
 have a1135:=uCF9 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrb (z:=q) a19 a115 a118 a127 a130 a160 a161 (ugS q bad) a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a341 a350 a375 a749
  ·exact uBrc (z:=q) a19 a29 a115 a118 a127 a130 a134 (ugS q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a350 a375 a749
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrd (z:=q) a9 a20 a29 a115 a118 a122 a127 a130 a139 a160 a161 (uf9 q bad) a293 a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a348 a349 a375 a531 a1128 a1087 a1099 a1111
  ·exact uBre (z:=q) a9 a20 a29 a115 a118 a127 a130 a134 a160 (uf9 q bad) a293 a294 a298 a300 a302 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a375 a531 a1135
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrg (z:=q) a13 (atom34 q bad) a115 a118 a127 a160 a161 a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a375 a430 a744
  ·exact uBrh (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a134 a160 a161 a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a375 a430 a744
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBri (z:=q) a18 a29 a115 a118 a127 a160 a161 (ugA q bad) a294 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a375 a430
  ·exact uBrj (z:=q) a18 a29 a115 a118 a127 a130 a134 (ugA q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a375 a430
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrk (z:=q) a11 a13 a115 a118 a127 a130 a160 a161 (ugL q bad) a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a346 a348 a375 a430 a531
  ·exact uBrl (z:=q) a11 a13 a115 a118 a127 a130 a134 (ugL q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a346 a348 a375 a430 a531
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrm (z:=q) a13 a115 a118 a127 a160 a161 (ugK q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a375 a430 a744
  ·exact uBrn (z:=q) a13 a115 a118 a127 a130 a134 a160 a161 (ugK q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a375 a430 a744
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBro (z:=q) a13 a115 a118 a127 a160 a161 (ugJ q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a375 a430 a744
  ·exact uBrp (z:=q) a13 a115 a118 a127 a130 a134 a160 a161 (ugJ q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a375 a430 a744
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrr (z:=q) a20 a115 a118 a127 a160 a161 (ugC q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a375 a430
  ·exact uBrs (z:=q) a20 a115 a118 a127 a130 a134 a160 (ugC q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a375 a430
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrt (z:=q) a13 a29 a127 a130 a134 a160 a161 (ugE q bad) a294 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a346 a348 a350 a375 a531 a749
  ·exact uBru (z:=q) a13 a29 a127 a130 a134 a140 a160 a161 (ugE q bad) a294 a302 a307 (ues q fee neg) a320 a327 a333 a337 a346 a348 a350 a375 a531 a749
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuN (z:=q) a10 a19 a29 a127 a130 a134 a160 a161 (ugB q bad) a294 a298 a302 (uer q fee pos) (ubz q pos) a327 a337 a347 a348 a350 a375 a430
  ·exact uBuO (z:=q) a10 a19 a29 a127 a130 a134 a140 a160 (ugB q bad) a293 a294 a298 a302 (ues q fee neg) a327 a333 a337 a347 a348 a350 a375 a430
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrv (z:=q) a9 a18 a20 a29 a118 a122 a127 a130 a160 a161 (uhR q badx6) a293 a294 a298 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a348 a349 a375 a531 a1128 a1087 a1099 a1111
  ·exact uBrw (z:=q) a9 a20 a29 a115 a118 a127 a130 a160 a161 (uhR q badx6) a293 a294 a298 a300 a302 (ues q fee neg) a320 a331 a337 a341 a346 a348 a349 a375 a531 a1128 a1087
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrx (z:=q) a13 a29 a127 a130 a134 a160 a161 (ugj q badL) a294 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a346 a348 a350 a375 a531 a744
  ·exact uBry (z:=q) a13 a29 a127 a130 a134 a140 a160 (ugj q badL) a293 a294 a302 a307 (ues q fee neg) a320 a327 a333 a337 a346 a348 a350 a375 a531 a744
theorem uCYv {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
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
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a375:=give26 q prices
 have a532:=uCJW q prices
 have a658:=uAfz q prices
 have a744:=uAxn q prices
 have a760:=uCLZ q prices
 have a973:=uAFG q band
 have a1050:=uAes q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzB (z:=q) a11 a29 a115 a117 a118 a126 a160 a161 (ugD q bad) a294 a301 a302 a307 (uer q fee pos) a320 (ubz q pos) a337 a348 a349 a350 a375
  ·exact uBzC (z:=q) a11 a29 a115 a117 a125 a126 a133 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 (ues q fee neg) a320 a327 a337 a341 a348 a349 a350 a375
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzD (z:=q) a19 a29 a115 a118 a127 a130 a160 (ugb q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a349 a350 a375
  ·exact uBzE (z:=q) a19 a29 a115 a118 a127 a130 a133 (ugb q bad) a293 a294 a297 a298 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a349 a350 a375
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzF (z:=q) a19 a29 a115 a118 a127 a130 a160 a161 a294 a297 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a346 a348 a349 a350 a375 a532 a658 a744 a760 a1050 (uhm q ⟨ht,bad⟩)
  ·exact uBzG (z:=q) a19 a29 a115 a118 a127 a130 a133 a160 a293 a294 a297 a298 a302 a304 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a350 a375 a532 a658 a744 a760 a973 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have a17:=atom17 q failB
   have a29:=atom29 q fine256
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a161:=upi q mn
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
   have a350:=udt q b.n3
   have a375:=give26 q prices
   have a658:=uAfz q prices
   have a802:=uCLp q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzH (z:=q) (atom3 q bad4) a17 a29 a115 a118 a125 a126 a160 a161 a285 a294 a295 a296 a306 a307 a312 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a350 a375 a658 a802
   ·exact uBzI (z:=q) (atom3 q bad4) a17 a29 a115 a117 a125 a126 a133 a285 a293 a294 a295 a296 a306 a307 a312 (ues q fee neg) a320 a327 a331 a337 a341 a348 a350 a375 a658 a802
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a161:=upi q mn
   have a293:=uej q band.cc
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
   have a375:=give26 q prices
   have a430:=give84 q prices
   have a658:=uAfz q prices
   have a749:=uAxo q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzJ (z:=q) a9 a43 a115 a118 a125 a130 a133 a160 a161 (ugM q bad) a294 a301 a302 a306 (uer q fee pos) a320 a327 a331 a337 a341 a348 a375 a430 a658 a749
   ·exact uBzK (z:=q) a9 a43 a115 a118 a125 a130 a133 a160 (ugM q bad) a293 a294 a301 a302 a306 (ues q fee neg) a320 a327 a331 a337 a341 a348 a375 a430 a658 a749
theorem stp32 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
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
 have a134:=uiy q b.r0
 have a136:=umC q cut
 have a137:=uon q mn
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a149:=upJ q cutX
 have a264:=u1h q b.cor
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
 have a445:=give99 q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a569:=uCJy q (by simpa only [q,mul_zero,add_zero] using spprices)
 have a629:=uAft q (by simpa only [q,mul_zero,add_zero] using prices)
 have a731:=uAxi q (by simpa only [q,mul_zero,add_zero] using prices)
 have a791:=uAyD q (by simpa only [q,mul_zero,add_zero] using prices)
 have a845:=uAgM q (by simpa only [q,mul_zero,add_zero] using prices)
 have a884:=uAyq q (by simpa only [q,mul_zero,add_zero] using prices)
 have a885:=uAgY q (by simpa only [q,mul_zero,add_zero] using prices)
 have a966:=uml q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1089:=uATa q band
 have a1090:=u7N q band
 have a1094:=uAew q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrz (z:=q) a8 a19 a115 a118 a127 a130 a136 (ugS q bad) a293 a294 a300 a302 a307 (uer q fee pos) a320 a331 a337 a346 a350 a445 a629 a884
  ·exact uBr0 (z:=q) a19 a115 a118 a127 a130 a134 (ugS q bad) a264 a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a350 a629 a884
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr2 (z:=q) a9 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a139 a149 (uf9 q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a330 a331 a346 a348 a349 a445 a731 a845 a1090 a966 a1011
  ·exact uBr3 (z:=q) a9 a20 a115 a118 a127 a130 a134 a136 (uf9 q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a445 a731 a845 a1090
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr4 (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a134 a136 a149 a294 a300 a302 a307 (uer q fee pos) a320 a327 a337 a348 a350 a629 a791 a845
  ·exact uBr5 (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a134 a264 a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a629 a791
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr6 (z:=q) a9 a19 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a139 a149 (ugA q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a330 a331 a346 a348 a349 a445 a629 a731 a845 a884 a1089 a966 a1011
  ·exact uBr7 (z:=q) a9 a19 a20 a115 a118 a127 a130 a134 (ugA q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a445 a629 a731 a845 a884 a1089
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr8 (z:=q) a11 a13 a115 a118 a127 a130 a136 (ugL q bad) a294 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a349 a845 a884
  ·exact uBr9 (z:=q) a11 a13 a115 a118 a127 a130 a134 (ugL q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a349 a731 a884
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsA (z:=q) a13 a115 a118 a127 a130 a134 a136 a149 (ugK q bad) a294 a300 a302 a307 (uer q fee pos) a320 a327 a337 a348 a629 a791 a845 a885
  ·exact uBsB (z:=q) a13 a115 a118 a127 a130 a134 (ugK q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a629 a731 a791 a885
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsD (z:=q) a13 a115 a118 a127 a130 a134 a136 a149 (ugJ q bad) a294 a300 a302 a307 (uer q fee pos) a320 a327 a337 a348 a350 a629 a791 a845
  ·exact uBsE (z:=q) a13 a115 a118 a127 a130 a134 (ugJ q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a629 a731 a791
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsF (z:=q) a8 a19 a115 a118 a122 a127 a130 a134 a136 a137 a139 a149 (ugC q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a330 a331 a346 a348 a350 a445 a629 a731 a845 a884 a1094 a966 a1011
  ·exact uBsG (z:=q) a8 a19 a115 a118 a127 a130 a134 (ugC q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a346 a348 a350 a445 a629 a731 a845 a884 a1094
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsH (z:=q) a13 a127 a130 a134 a136 a137 a149 (ugE q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a348 a629 a731 a791 a885
  ·exact uBsI (z:=q) a12 a13 a130 a140 (ugE q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a333 a337 a341 a348 a349 a731 a791 a884
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuQ (z:=q) a10 a19 a127 a130 a134 a136 a137 a149 (ugB q bad) a294 a300 a302 a307 (uer q fee pos) (ubz q pos) a327 a347 a348 a350 a629 a731
  ·exact uBuR (z:=q) a10 a19 a127 a130 a136 a139 a140 (ugB q bad) a293 a294 a300 a302 a307 (ues q fee neg) a327 a333 a337 a347 a348 a350 a629 a731
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsJ (z:=q) a20 a115 a118 a127 a130 a137 (ulD q badx23) (uhR q badx6) a293 a294 a300 a302 (uer q fee pos) a320 a331 a337 a341 a348 a569 a731
  ·exact uBsK (z:=q) a20 a115 a118 a127 a134 (ulD q badx23) (uhR q badx6) a293 a294 a300 a302 (ues q fee neg) a320 a327 a331 a337 a341 a348 a349 a569 a731
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsL (z:=q) a12 a13 a127 a130 a134 a136 a137 a149 (ugj q badL) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a348 a731 a791 a885
  ·exact uBsM (z:=q) a12 a13 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a333 a337 a341 a348 a731 a791 a885
theorem movp32 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ex32:(x 15-2*x 19)<2048∨2048<(x 15-2*x 19)∨((x 18-x 19)/2)<0∨0<((x 18-x 19)/2)∨joint≤1800∨cr≤0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a136:=umC q cut
 have a137:=uon q mn
 have a138:=uk5 q r.r7
 have a149:=upJ q cutX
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
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a410:=give64 q prices
 have a446:=uCIe q prices
 have a482:=uAfj q prices
 have a629:=uAft q prices
 have a705:=uAxa q prices
 have a731:=uAxi q prices
 have a791:=uAyD q prices
 have a792:=uCLi q prices
 have a817:=uAyM q prices
 have a845:=uAgM q prices
 have a884:=uAyq q prices
 have a885:=uAgY q prices
 have a939:=uAzE q prices
 have a974:=uwt q band
 have a975:=u4R q ex32
 have a976:=u4S q band
 have a997:=uATc q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzL (z:=q) a11 a115 a117 a125 a126 a133 a136 a149 (ugD q bad) a294 a301 a302 a305 a307 a313 (uer q fee pos) a320 a327 a337 a341 a348 a350 a792 a885
  ·exact uBzM (z:=q) a11 a35 a115 a117 a125 a126 a133 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 (ues q fee neg) a320 a327 a337 a341 a348 a350 a792 a885
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzN (z:=q) a8 a19 a115 a118 a127 a130 (ugb q bad) a293 a294 a297 a298 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a346 a349 a350 a446 a884
  ·exact uBzO (z:=q) a19 a115 a118 a127 a130 a133 (ugb q bad) a293 a294 a298 a302 a304 a307 (ues q fee neg) a320 a327 a337 a341 a349 a350 a731 a884
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzP (z:=q) a10 a19 a115 a118 a127 a130 a136 a137 a149 a284 a293 a294 a297 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a346 a348 a349 a350 a410 a446 a482 a629 a705 a731 a791 a817 a845 a884 a939 a974 a975 a976 (uhm q ⟨ht,bad⟩)
  ·exact uBzQ (z:=q) a8 a10 a19 a115 a118 a122 a127 a130 a133 a136 a138 a149 a284 a293 a294 a297 a298 a302 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a350 a410 a446 a482 a629 a705 a731 a791 a817 a845 a884 a939 a974 a975 a976 a997 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a137:=uon q mn
   have a149:=upJ q cutX
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a410:=give64 q prices
   have a482:=uAfj q prices
   have a705:=uAxa q prices
   have a817:=uAyM q prices
   have a939:=uAzE q prices
   have a974:=uwt q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzR (z:=q) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) a9 a10 a17 a43 a115 a118 a125 a126 a130 a133 a136 a137 a149 a285 a293 a294 a295 a296 a301 a302 a306 a307 a312 (uer q fee pos) a320 (ubz q pos) a327 a331 a337 a348 a350 a410 a482 a705 a817 a939 a974
   ·exact uBzS (z:=q) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) a9 a10 a17 a43 a115 a117 a118 a125 a126 a130 a133 a136 a285 a293 a294 a295 a296 a301 a302 a306 a307 a312 (ues q fee neg) a320 a327 a331 a337 a341 a348 a350 a410 a482 a705 a817 a939 a974
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a137:=uon q mn
   have a149:=upJ q cutX
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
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
   have a410:=give64 q prices
   have a482:=uAfj q prices
   have a629:=uAft q prices
   have a845:=uAgM q prices
   have a885:=uAgY q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzT (z:=q) a8 a17 a19 a115 a118 a125 a126 a136 a137 a149 (ugM q bad) a285 a294 a299 a302 a303 a307 a312 (uer q fee pos) a320 (ubz q pos) a331 a348 a482 a629 a845 a885
   ·exact uBzU (z:=q) a8 a17 a19 a115 a118 a125 a126 a133 (ugM q bad) a285 a293 a294 a299 a302 a303 a307 a312 (ues q fee neg) a320 a327 a331 a337 a341 a348 a410 a482 a629 a885
theorem stp512 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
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
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a478:=uCIu q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a528:=uAwk q (by simpa only [q,mul_zero,add_zero] using prices)
 have a554:=uCJm q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a612:=uAw1 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a745:=uCLT q (by simpa only [q,mul_zero,add_zero] using prices)
 have a874:=uAym q (by simpa only [q,mul_zero,add_zero] using prices)
 have a943:=uAUA q (by simpa only [q,mul_zero,add_zero] using prices)
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1099:=uvs q geo.tr.1
 have a1111:=u0M q geo.tr.2
 have a1129:=uAey q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsO (z:=q) a10 a19 a30 a115 a118 a127 a130 a174 a175 (ugS q bad) a294 a298 a302 (uer q fee pos) a320 a331 a337 a346 a348 a350 a554 a943
  ·exact uBsP (z:=q) a10 a19 a30 a115 a118 a127 a130 a134 a174 a175 (ugS q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a346 a348 a350 a554 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsQ (z:=q) a9 a20 a30 a118 a130 a174 a175 (uf9 q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a330 a337 a346 a348 a349 a478 a528 a943 a1129 a1099 a1011
  ·exact uBsR (z:=q) a9 a20 a30 a115 a118 a127 a130 a134 a174 a175 (uf9 q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a346 a348 a349 a478 a528 a612 a943 a1129
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsS (z:=q) a13 (atom34 q bad) a115 a118 a127 a174 a175 a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a745 a943
  ·exact uBsT (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a134 a174 a175 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a745 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsU (z:=q) a9 a18 a115 a118 a127 a174 a175 (ugA q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a346 a348 a528 a554 a943
  ·exact uBsV (z:=q) a9 a18 a115 a118 a127 a130 a134 a174 a175 (ugA q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a346 a348 a528 a554 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsW (z:=q) a11 a13 a115 a118 a127 a174 a175 (ugL q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a528 a943
  ·exact uBsX (z:=q) a11 a13 a115 a118 a127 a130 a134 a174 a175 (ugL q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a528 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsZ (z:=q) a13 a115 a118 a127 a174 a175 (ugK q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a745 a943
  ·exact uBsa (z:=q) a13 a115 a118 a127 a130 a134 a174 a175 (ugK q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a745 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsb (z:=q) a13 a115 a118 a127 a174 a175 (ugJ q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a745 a943
  ·exact uBsc (z:=q) a13 a115 a118 a127 a130 a134 a174 a175 (ugJ q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a745 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsd (z:=q) a9 a18 a30 a115 a118 a127 a174 a175 (ugC q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a346 a348 a528 a554 a943
  ·exact uBse (z:=q) a9 a18 a30 a115 a118 a127 a130 a134 a174 a175 (ugC q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a346 a348 a528 a554 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsf (z:=q) a13 a127 a130 a134 a174 a175 (ugE q bad) a294 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a348 a350 a528 a745 a874 a943
  ·exact uBsg (z:=q) a13 a127 a130 a134 a140 a174 a175 (ugE q bad) a294 a302 a307 (ues q fee neg) a320 a327 a333 a337 a348 a350 a528 a745 a874 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuS (z:=q) a10 a19 a30 a127 a130 a134 a174 a175 (ugB q bad) a294 a302 (uer q fee pos) (ubz q pos) a327 a337 a347 a348 a349 a350 a528 a943
  ·exact uBuT (z:=q) a10 a19 a30 a127 a130 a134 a140 a174 a175 (ugB q bad) a294 a302 (ues q fee neg) a327 a333 a337 a347 a348 a349 a350 a528 a943
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsh (z:=q) a9 a18 a20 a30 a118 a130 a174 a175 (uhR q badx6) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a330 a337 a341 a346 a348 a349 a478 a528 a554 a943 a1129 a1010 a1111
  ·exact uBsi (z:=q) a9 a20 a30 a115 a118 a127 a130 a174 a175 (uhR q badx6) a293 a294 a300 a302 (ues q fee neg) a320 a331 a337 a341 a346 a348 a349 a478 a528 a612 a943 a1129
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsk (z:=q) a13 a30 a127 a130 a134 a174 a175 (ugj q badL) a294 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a348 a528 a745 a874 a943
  ·exact uBsl (z:=q) a13 a30 a127 a130 a134 a140 a174 a175 (ugj q badL) a294 a302 a307 (ues q fee neg) a320 a327 a333 a337 a348 a528 a745 a874 a943
theorem uCYw {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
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
 have a380:=give34 q prices
 have a467:=uAwX q prices
 have a528:=uAwk q prices
 have a612:=uAw1 q prices
 have a656:=uAfy q prices
 have a803:=uAyG q prices
 have a874:=uAym q prices
 have a943:=uAUA q prices
 have a994:=uww q geo.tr.2
 have a1001:=uqG q geo.tr.1
 have a1010:=uws q geo.tr.1
 have a1062:=uAFD q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzV (z:=q) a11 a115 a117 a118 a126 a174 a175 (ugD q bad) a294 a301 a302 a307 (uer q fee pos) a320 (ubz q pos) a337 a341 a348 a349 a874 a943
  ·exact uBzW (z:=q) a11 a30 a115 a117 a125 a126 a133 a174 (ugD q bad) a294 a301 a302 a305 a307 a313 (ues q fee neg) a320 a327 a337 a341 a348 a349 a874 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzX (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugb q bad) a294 a297 a298 a307 (uer q fee pos) a320 a331 a337 a341 a346 a349 a350 a943
  ·exact uBzY (z:=q) a19 a30 a115 a118 a127 a130 a133 a174 (ugb q bad) a294 a297 a298 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a349 a350 a943
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzZ (z:=q) a19 a30 a114 a115 a118 a122 a127 a130 a174 a175 a294 a297 a298 a302 (uer q fee pos) a320 (ubz q pos) a330 a331 a332 a337 a346 a348 a349 a350 a380 a467 a528 a612 a656 a803 a874 a943 a1062 a1001 (utf q ⟨ht,bad⟩)
  ·exact uBza (z:=q) a19 a30 a115 a118 a122 a127 a130 a133 a138 a174 a175 a293 a294 a298 a302 a304 (ues q fee neg) a320 a327 a332 a337 a341 a348 a349 a350 a380 a467 a528 a612 a656 a803 a874 a943 a1062 a1010 a994 (utf q ⟨ht,bad⟩)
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
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a380:=give34 q prices
   have a467:=uAwX q prices
   have a656:=uAfy q prices
   have a803:=uAyG q prices
   have a943:=uAUA q prices
   have a1062:=uAFD q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzb (z:=q) (atom3 q bad4) (atom6 q bad6) a17 a30 a115 a117 a118 a125 a126 a174 a175 a285 a294 a295 a296 a303 a306 a312 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a350 a380 a467 a656 a803 a943 a1062
   ·exact uBzc (z:=q) (atom3 q bad4) (atom6 q bad6) a17 a30 a115 a117 a118 a125 a126 a133 a174 a175 a285 a294 a295 a296 a303 a306 a312 (ues q fee neg) a320 a327 a331 a337 a348 a350 a380 a467 a656 a803 a943 a1062
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a30:=atom30 q fine512
   have a115:=udf q b.p15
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
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a555:=uCJn q prices
   have a656:=uAfy q prices
   have a943:=uAUA q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzd (z:=q) a10 a17 a19 a30 a115 a118 a125 a126 a133 a174 a175 (ugM q bad) a285 a294 a299 a302 a303 a312 (uer q fee pos) a320 a327 a331 a337 a348 a350 a555 a656 a943
   ·exact uBze (z:=q) a10 a17 a19 a30 a115 a118 a125 a126 a133 a174 a175 (ugM q bad) a285 a294 a299 a302 a303 a312 (ues q fee neg) a320 a327 a331 a337 a348 a350 a555 a656 a943
theorem stp64 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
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
 have a10:=atom10 q gate.crossFour68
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
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a143:=ume q cut
 have a144:=uph q mn
 have a159:=usm q cutX
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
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
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a385:=give39 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a401:=give55 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a424:=give78 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a476:=uCIs q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a559:=uCJp q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a566:=uCJv q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a707:=uAxc q (by simpa only [q,mul_zero,add_zero] using prices)
 have a751:=uCLX q (by simpa only [q,mul_zero,add_zero] using prices)
 have a843:=uAgL q (by simpa only [q,mul_zero,add_zero] using prices)
 have a872:=uAgU q (by simpa only [q,mul_zero,add_zero] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsm (z:=q) a19 a115 a118 a127 a143 a144 a159 (ugS q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a341 a350 a385 a707
  ·exact uBsn (z:=q) a19 a65 a115 a118 a127 a130 a134 (ugS q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a350 a385 a707
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBso (z:=q) a9 a65 a115 a118 a127 a143 a144 a159 (uf9 q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a346 a348 a349 a559 a566
  ·exact uBsp (z:=q) a9 a65 a115 a118 a127 a130 a134 (uf9 q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a559 a566
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsq (z:=q) a13 (atom34 q bad) a115 a118 a127 a143 a144 a159 a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a341 a348 a350 a751 a843
  ·exact uBsr (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a134 a143 a144 a159 a294 a300 a302 a307 (ues q fee neg) a320 a327 a341 a348 a350 a751 a843
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBss (z:=q) a9 a20 a65 a115 a118 a127 a143 a144 a159 (ugA q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a346 a476 a566 a707
  ·exact uBst (z:=q) a9 a20 a65 a115 a118 a127 a130 a134 (ugA q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a346 a476 a566 a707
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsv (z:=q) a11 a13 a115 a118 a127 a143 a144 a159 (ugL q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a348 a401 a707 a843
  ·exact uBsw (z:=q) a11 a13 a65 a115 a118 a127 a130 a134 (ugL q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a401 a707
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsx (z:=q) a13 a115 a118 a127 a143 a144 a159 (ugK q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a341 a348 a350 a751 a843
  ·exact uBsy (z:=q) a13 a115 a118 a127 a130 a134 a143 a144 a159 (ugK q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a341 a348 a350 a751 a843
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsz (z:=q) a13 a115 a118 a130 a143 a144 a159 (ugJ q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a341 a348 a350 a751 a843
  ·exact uBs0 (z:=q) a13 a115 a118 a127 a130 a134 a143 a144 a159 (ugJ q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a341 a348 a350 a751 a843
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs1 (z:=q) a9 a10 a19 a65 a115 a118 a127 a143 a144 a159 (ugC q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a346 a348 a476
  ·exact uBs2 (z:=q) a9 a10 a19 a65 a115 a118 a127 a130 a134 (ugC q bad) a293 a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a346 a348 a476 a843
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs3 (z:=q) a9 a11 a65 a127 a130 a134 a143 a144 a159 (ugE q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a327 a348 a349 a751 a843
  ·exact uBs4 (z:=q) a9 a11 a65 a130 a140 a143 (ugE q bad) a293 a294 a300 a302 (ues q fee neg) a320 a327 a333 a337 a348 a349 a751 a843 a872
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuU (z:=q) a10 a19 a65 a127 a130 a134 a143 a144 a159 (ugB q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a327 a350 a424 a751 a843
  ·exact uBuV (z:=q) a10 a19 a65 a127 a130 a139 a140 a143 (ugB q bad) a293 a294 a300 a302 (ues q fee neg) a327 a333 a337 a347 a350 a424 a751 a843
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs6 (z:=q) a9 a20 a65 a115 a118 a127 a143 a144 a159 (uhR q badx6) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a346 a348 a401 a566 a843
  ·exact uBs7 (z:=q) a9 a20 a65 a115 a118 a127 a130 (uhR q badx6) a293 a294 a300 a302 (ues q fee neg) a320 a331 a337 a341 a346 a348 a401 a566 a843
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs8 (z:=q) a12 a13 a65 a127 a130 a134 a143 a144 a159 (umf q badR) (ugj q badL) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a327 a348 a751 a843
  ·exact uBs9 (z:=q) a12 a13 a65 a127 a134 a140 a143 (umf q badR) (ugj q badL) a293 a294 a300 a302 (ues q fee neg) a320 a327 a333 a337 a348 a350 a751 a843
theorem movp64 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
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
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a633:=uAfv q prices
 have a646:=uCKh q prices
 have a707:=uAxc q prices
 have a843:=uAgL q prices
 have a872:=uAgU q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzf (z:=q) a9 a11 a65 a115 a117 a125 a126 a133 a143 a144 a159 (ugD q bad) a294 a301 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a348 a349 a872
  ·exact uBzg (z:=q) a9 a11 a65 a115 a117 a125 a126 a133 a143 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 (ues q fee neg) a320 a327 a337 a348 a349 a872
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzh (z:=q) a19 a65 a115 a118 a127 a130 a143 a144 a159 (ugb q bad) a294 a298 a302 a307 (uer q fee pos) a320 a331 a349 a707 a872
  ·exact uBzi (z:=q) a19 a65 a115 a118 a127 a130 a133 a143 (ugb q bad) a293 a294 a298 a302 a304 a307 (ues q fee neg) a320 a327 a337 a349 a707 a872
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzj (z:=q) a65 a115 a118 a127 a130 a143 a159 a294 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a349 a633 a646 a707 a843 (utf q ⟨ht,bad⟩)
  ·exact uBzk (z:=q) a65 a115 a118 a127 a130 a133 a293 a294 a302 a304 a307 (ues q fee neg) a320 a327 a337 a341 a348 a349 a633 a646 a707 a843 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have a17:=atom17 q failB
   have a65:=atom65 q triple
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a143:=ume q cut
   have a144:=uph q mn
   have a159:=usm q cutX
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a350:=udt q b.n3
   have a633:=uAfv q prices
   have a843:=uAgL q prices
   have a872:=uAgU q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzl (z:=q) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a65 a115 a117 a118 a125 a143 a144 a159 a285 a295 a296 a306 a307 a311 (uer q fee pos) a320 (ubz q pos) a331 a350 a633 a843 a872
   ·exact uBzm (z:=q) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a65 a115 a117 a125 a126 a133 a285 a293 a295 a296 a306 a307 a311 (ues q fee neg) a320 a327 a331 a337 a341 a350 a633 a843 a872
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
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
   have a477:=uCIt q prices
   have a633:=uAfv q prices
   have a851:=uCLw q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzn (z:=q) a10 a65 a115 a118 a125 a130 a133 a143 a144 a159 (ugM q bad) a294 a301 a302 a306 a307 (uer q fee pos) a320 a327 a331 a348 a350 a477 a633 a851
   ·exact uBzo (z:=q) a10 a65 a115 a118 a125 a127 a130 a133 a143 a144 a159 (ugM q bad) a294 a301 a302 a306 a307 (ues q fee neg) a320 a327 a348 a350 a477 a633 a851
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem uDfR {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a160:=um2 q cut
 have a161:=upi q mn
 have a264:=u1h q b.cor
 have a272:=uAZo q le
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
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a378:=give31 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a501:=uCJB q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have a547:=uCJi q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a550:=uCJk q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a765:=uAxw q (by simpa only [q,mul_zero,add_zero] using prices)
 have a790:=uAyB q (by simpa only [q,mul_zero,add_zero] using prices)
 have a839:=uCLt q (by simpa only [q,mul_zero,add_zero] using prices)
 have a957:=uCL8 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 constructor
 ·by_contra! bad
  exact uB1b (z:=q) a10 a19 a29 a127 a130 a134 a140 a160 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a378 a790
 ·by_contra! bad
  exact uB1c (z:=q) a9 a20 a127 a129 a130 a134 a160 (uf9 q bad) a264 a293 a294 a300 a302 a320 a327 a333 a346 a348 a349 a550
 ·by_contra! bad
  exact uB1d (z:=q) a13 a29 (atom34 q bad) a127 a129 a130 a134 a139 a160 a274 a293 a294 a300 a302 a327 a333 a349 a350 a765 a839
 ·by_contra! bad
  exact uB1e (z:=q) a9 a20 a127 a130 a134 a140 a160 (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a348 a378 a550 a957
 ·by_contra! bad
  exact uB1f (z:=q) a11 a12 a13 a127 a130 a134 a139 a140 a160 (ugL q bad) a293 a294 a300 a302 a327 a333 a341 a345 a348 a501
 ·by_contra! bad
  exact uB1g (z:=q) a13 a29 a127 a130 a134 a139 a140 a160 (ugK q bad) a293 a294 a300 a302 a327 a333 a348 a349 a350 a765 a839
 ·by_contra! bad
  exact uB1h (z:=q) a12 a13 a29 a127 a130 a134 a139 a140 a160 (ugJ q bad) a293 a294 a300 a302 a327 a333 a348 a350 a765 a839
 ·by_contra! bad
  exact uB1i (z:=q) a9 a20 a127 a130 a134 a140 a160 (ugC q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a348 a378 a547 a550
 ·by_contra! bad
  exact uB1j (z:=q) a12 a29 a122 a127 a130 a134 a139 a160 a161 (ugE q bad) a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a350 a501 a765 a790 a991
 ·by_contra! bad
  exact uBtL (z:=q) a10 a13 a19 a122 a127 a130 a134 a139 a140 a160 a161 (ugB q bad) a272 a293 a294 a300 a302 a320 a327 a333 a341 a347 a348 a350 a765 a790 a957 a981 a986
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uB1k (z:=q) a9 a20 a115 a118 a127 a130 a134 a160 a161 (uhR q badx6) a294 a300 a302 a320 a327 a346 a348 a349 a547 a790 a957
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1l (z:=q) a13 a29 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a348 a349 a350 a765 a839
theorem uCYB {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a21:=atom21 q fit.spread
 have a29:=atom29 q fine256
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
 have a160:=um2 q cut
 have a161:=upi q mn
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
 have a638:=uAxC q prices
 have a688:=uAxT q prices
 have a765:=uAxw q prices
 have a841:=uAya q prices
 have a849:=uAyd q prices
 have a926:=uAgn q prices
 have a929:=uAzA q prices
 have a980:=uwu q fst
 have a987:=uAAn q geo.tr.2
 have a991:=uyj q geo.tr.1
 have a992:=uAe0 q band
 constructor
 ·by_contra! bad
  exact done50 (z:=q) a10 a11 a43 a125 a126 a130 a133 a138 a160 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 a327 a333 a341 a348 a841
 ·by_contra! bad
  exact done51 (z:=q) a19 a43 a127 a130 a133 a138 a161 (ugb q bad) a274 a304 a320 a327 a333 a350
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done52 (z:=q) a9 a10 a11 a21 a29 a35 a115 a118 a122 a127 a130 a133 a138 a160 a161 a274 a293 a294 a298 a302 a304 a320 a327 a332 a333 a341 a348 a349 a350 a638 a688 a765 a849 a926 a929 a980 a992 a991 a987 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have a17:=atom17 q failB
   have a29:=atom29 q fine256
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a160:=um2 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a304:=ujs q r.ixn
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a638:=uAxC q prices
   have a688:=uAxT q prices
   have a841:=uAya q prices
   have a849:=uAyd q prices
   have a926:=uAgn q prices
   have a929:=uAzA q prices
   have a980:=uwu q fst
   have a991:=uyj q geo.tr.1
   have a992:=uAe0 q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done53 (z:=q) (atom3 q bad4) (atom6 q bad6) a17 a29 a115 a118 a122 a127 a130 a133 a138 a160 a285 a293 a294 a295 a296 a304 a306 a311 a320 a327 a341 a348 a349 a638 a688 a841 a849 a926 a929 a980 a992 a991
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a160:=um2 q cut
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
   have a678:=uCKy q prices
   have a790:=uAyB q prices
   have a926:=uAgn q prices
   by_contra! bad
   exact done54 (z:=q) a10 a17 a35 a43 a125 a133 a138 a160 (ugM q bad) a285 a293 a294 a301 a302 a303 a305 a306 a312 a313 a327 a333 a341 a348 a350 a678 a790 a926
theorem uDfS {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 have easy:=T60.uDeG b gate.crossEven73 gate.cross3 aux
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a136:=umC q cut
 have a137:=uon q mn
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a353:=give4 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a423:=give77 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a601:=uCKN q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have a671:=uCKu q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a703:=uAxY q (by simpa only [q,mul_zero,add_zero] using prices)
 have a712:=uCLF q (by simpa only [q,mul_zero,add_zero] using prices)
 have a763:=uAxv q (by simpa only [q,mul_zero,add_zero] using prices)
 have a786:=uCLg q (by simpa only [q,mul_zero,add_zero] using prices)
 have a799:=uCLo q (by simpa only [q,mul_zero,add_zero] using prices)
 have a880:=uCL2 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 have a994:=uww q geo.tr.2
 have a1013:=u2A q geo.tr.1
 have a1066:=uAva q geo.tr.1
 have a1088:=uAev q geo.tr.2
 have a1089:=uATa q band
 have a1090:=u7N q band
 have a1094:=uAew q band
 have a1095:=uCFd q geo.tr.1
 have a1096:=uCFe q band
 have a1097:=uCFf q band
 constructor
 ·by_contra! bad
  exact uB1m (z:=q) a8 a10 a19 a118 a122 a127 a130 a134 a136 a137 a140 (ugS q bad) a293 a294 a300 a302 a307 a320 a327 a330 a333 a346 a348 a350 a423 a671 a703 a763 a981 a1089 a1013 a994
 ·by_contra! bad
  exact uB1n (z:=q) a9 a20 a127 a130 a134 a136 a140 (uf9 q bad) a293 a294 a298 a300 a302 a307 a320 a327 a333 a341 a348 a349 a353 a423 a763 a1094
 ·exact easy.1
 ·by_contra! bad
  exact uB1o (z:=q) a8 a11 a19 a127 a130 a134 a136 a140 (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a348 a353 a423 a671 a703 a763 a799 a880 a1094
 ·by_contra! bad
  exact uB1p (z:=q) a11 a127 a130 a134 a136 a140 (ugL q bad) a293 a294 a300 a302 a307 a320 a327 a333 a345 a348 a349 a601 a763 a880
 ·exact easy.2.1
 ·exact easy.2.2
 ·by_contra! bad
  exact uB1q (z:=q) a8 a9 a10 a19 a118 a122 a127 a130 a134 a136 a137 a140 (ugC q bad) a293 a294 a300 a302 a307 a320 a327 a330 a346 a348 a350 a423 a671 a703 a763 a799 a1089 a1095 a994
 ·by_contra! bad
  exact uB1r (z:=q) a9 a11 a12 a122 a127 a130 a134 a136 a137 a139 (ugE q bad) a293 a294 a300 a302 a307 a320 a327 a333 a341 a345 a347 a348 a353 a601 a703 a880 a991
 ·by_contra! bad
  exact uBtM (z:=q) a8 a11 a12 a19 a122 a127 a130 a134 a136 a137 a139 a140 (ugB q bad) a293 a294 a300 a302 a307 a320 a327 a333 a341 a348 a350 a703 a763 a786 a981 a986
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uB1s (z:=q) a9 a19 a20 a115 a118 a127 a130 a134 a136 a137 (uhR q badx6) a294 a300 a302 a307 a320 a327 a348 a349 a353 a423 a763 a1096 a1094 a1097
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1t (z:=q) a12 a13 a118 a122 a127 a130 a134 a136 a137 a140 (umf q badR) (ugj q badL) a293 a294 a298 a300 a302 a307 a320 a327 a330 a333 a341 a345 a348 a349 a350 a601 a671 a703 a712 a763 a880 a981 a1090 a1066 a1088
theorem uCYC {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a136:=umC q cut
 have a138:=uk5 q r.r7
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
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a353:=give4 q prices
 have a452:=uAwR q prices
 have a594:=uCKH q prices
 have a600:=uCKM q prices
 have a672:=uCKv q prices
 have a703:=uAxY q prices
 have a713:=uCLG q prices
 have a763:=uAxv q prices
 have a771:=uAx0 q prices
 have a808:=uAyH q prices
 have a818:=uAyN q prices
 have a974:=uwt q band
 have a975:=u4R q ex32
 have a976:=u4S q band
 have a986:=u4T q geo.tr.1
 have a993:=uCGH q band
 have a994:=uww q geo.tr.2
 constructor
 ·by_contra! bad
  exact done55 (z:=q) a10 a11 a35 a125 a130 a136 a138 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 a320 a327 a333 a348 a350 a353 a594
 ·by_contra! bad
  exact done56 (z:=q) a8 a10 a127 a130 a133 a136 a138 (ugb q bad) a293 a294 a302 a304 a307 a320 a327 a333 a349 a350 a353 a600 a763
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done57 (z:=q) a8 a9 a10 a11 a12 a19 a35 a115 a118 a122 a127 a130 a133 a136 a138 a293 a294 a297 a298 a302 a304 a307 a320 a327 a330 a333 a341 a346 a349 a350 a353 a452 a672 a703 a713 a763 a771 a808 a818 a974 a975 a976 a993 a986 a994 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
    rcases geo.degrees.shifted with e|e
    ·left
     unfold terminalSmall.ut8 at e
     linear_combination e
    ·right
     unfold terminalSmall.umR at e
     linear_combination e
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have ex32:(x 15-2*x 19)<2048∨2048<(x 15-2*x 19)∨((x 18-x 19)/2)<0∨0<((x 18-x 19)/2)∨joint≤1800∨cr≤0:=by
    rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
    ·exact .inl h
    ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
     ·exact .inr (.inr (.inl z0))
     ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
     ·exact .inr (.inr (.inr (.inl z0)))
    ·exact .inr (.inl h)
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a11:=atom11 q gate.crossFour73
   have a12:=atom12 q gate.cross3
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a35:=atom35 q fit.volume
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a120:=uADr q r.r1
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a137:=uon q mn
   have a138:=uk5 q r.r7
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a452:=uAwR q prices
   have a771:=uAx0 q prices
   have a808:=uAyH q prices
   have a818:=uAyN q prices
   have a974:=uwt q band
   have a975:=u4R q ex32
   have a976:=u4S q band
   have a980:=uwu q fst
   have a981:=uwv q shift
   have a995:=uAvm q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done58 (z:=q) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom7 q bad7) a9 a11 a12 a13 a17 a19 a35 a117 a118 a120 a122 a125 a127 a130 a133 a136 a137 a138 a285 a293 a294 a296 a301 a302 a306 a307 a311 a320 a327 a333 a341 a348 a349 a350 a452 a771 a808 a818 a980 a981 a974 a975 a976 a995
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a138:=uk5 q r.r7
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a348:=udh q b.n0
   have a858:=uCLz q prices
   by_contra! bad
   exact done59 (z:=q) a8 a9 a17 a35 a43 a125 a126 a130 a133 a136 a138 (ugM q bad) a285 a293 a294 a299 a301 a302 a303 a305 a307 a312 a313 a327 a333 a348 a858
theorem uDfT {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
 have fine512:=band.fine512 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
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
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a272:=uAZo q le
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a378:=give32 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a433:=give87 q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have a790:=uAyC q (by simpa only [q,mul_zero,add_zero] using prices)
 have a839:=uCLu q (by simpa only [q,mul_zero,add_zero] using prices)
 have a900:=uAgg q (by simpa only [q,mul_zero,add_zero] using prices)
 have a936:=uAzC q (by simpa only [q,mul_zero,add_zero] using prices)
 have a956:=uAzK q (by simpa only [q,mul_zero,add_zero] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 constructor
 ·by_contra! bad
  exact uB1u (z:=q) a10 a19 a30 a127 a130 a134 a140 a174 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a378 a790
 ·by_contra! bad
  exact uB1v (z:=q) a20 a127 a130 a134 a140 a174 a175 (uf9 q bad) a294 a300 a302 a320 a327 a333 a341 a345 a348 a349 a433 a900 a956
 ·by_contra! bad
  exact uB1w (z:=q) a13 a30 (atom34 q bad) a127 a130 a134 a139 a174 a293 a294 a300 a302 a327 a333 a341 a345 a348 a350 a433 a839 a900
 ·by_contra! bad
  exact uB1x (z:=q) a9 a20 a127 a130 a134 a140 a174 a175 (ugA q bad) a294 a300 a302 a307 a320 a327 a333 a341 a345 a348 a378 a433
 ·by_contra! bad
  exact uB1y (z:=q) a12 a127 a130 a134 a140 a174 a175 (ugL q bad) a294 a300 a302 a307 a320 a327 a333 a341 a345 a348 a378 a433 a839
 ·by_contra! bad
  exact uB1z (z:=q) a13 a30 a127 a130 a134 a139 a174 (ugK q bad) a293 a294 a300 a302 a327 a333 a341 a345 a348 a350 a433 a839 a900
 ·by_contra! bad
  exact uB10 (z:=q) a12 a13 a30 a127 a130 a134 a139 a140 a174 (ugJ q bad) a293 a294 a300 a302 a327 a333 a345 a348 a350 a433 a839
 ·by_contra! bad
  exact uB11 (z:=q) a9 a20 a30 a127 a130 a134 a140 a174 (ugC q bad) a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a378 a433
 ·by_contra! bad
  exact uB12 (z:=q) a12 a30 a122 a127 a130 a134 a139 a174 a175 (ugE q bad) a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a350 a433 a790 a900 a991
 ·by_contra! bad
  exact uBtN (z:=q) a10 a13 a122 a127 a130 a134 a139 a174 a175 (ugB q bad) a272 a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a350 a433 a790 a900 a936 a956 a981 a986
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uB13 (z:=q) a20 a115 a118 a127 a130 a134 a174 a175 (uhR q badx6) a294 a300 a302 a320 a327 a341 a345 a348 a349 a433 a900 a956
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB14 (z:=q) a12 a30 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a350 a433 a839 a900
theorem uCYD {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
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
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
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
 have a174:=um3 q cut
 have a175:=un3 q mn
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
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a432:=give86 q prices
 have a675:=uAxO q prices
 have a676:=uAxP q prices
 have a736:=uAxl q prices
 have a846:=uAyc q prices
 have a869:=uAyj q prices
 have a877:=uAgV q prices
 have a900:=uAgg q prices
 have a936:=uAzC q prices
 have a956:=uAzK q prices
 have a980:=uwu q fst
 have a981:=uwv q shift
 have a995:=uAvm q geo.tr.1
 have a996:=uCGI q band
 have a997:=uATc q geo.tr.2
 constructor
 ·by_contra! bad
  exact done60 (z:=q) a10 a11 a125 a126 a130 a133 a138 a174 a175 (ugD q bad) a294 a301 a302 a305 a307 a313 a327 a333 a341 a348 a350 a936
 ·by_contra! bad
  exact done61 (z:=q) a8 a43 a127 a130 a133 a138 a174 a175 (ugb q bad) a274 a294 a302 a304 a320 a327 a333 a341 a350 a432 a900 a956
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done62 (z:=q) a8 a19 a30 a35 a115 a118 a122 a127 a130 a133 a138 a174 a175 a293 a294 a298 a302 a304 a320 a327 a333 a341 a347 a349 a350 a432 a675 a676 a736 a846 a869 a877 a900 a956 a980 a981 a996 a995 a997 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a174:=um3 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a432:=give86 q prices
   have a675:=uAxO q prices
   have a736:=uAxl q prices
   have a846:=uAyc q prices
   have a869:=uAyj q prices
   have a877:=uAgV q prices
   have a900:=uAgg q prices
   have a980:=uwu q fst
   have a998:=uAvn q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done63 (z:=q) (atom2 q bad3) (atom3 q bad4) (atom7 q bad7) a13 a17 a30 a118 a122 a125 a127 a130 a133 a138 a174 a285 a293 a294 a295 a296 a302 a306 a311 a320 a327 a341 a348 a349 a350 a432 a675 a736 a846 a869 a877 a900 a980 a998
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
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a676:=uAxP q prices
   have a790:=uAyC q prices
   have a877:=uAgV q prices
   by_contra! bad
   exact done64 (z:=q) a9 a10 a17 a43 a125 a126 a133 a138 a174 a175 (ugM q bad) a285 a294 a302 a303 a305 a306 a307 a312 a313 a327 a333 a341 a348 a676 a790 a877
theorem uDfU {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q triple
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a143:=ume q cut
 have a144:=uph q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a383:=give37 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a407:=give61 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a408:=give62 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a425:=give79 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a437:=give91 q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a450:=uCIg q (by simpa only [q,mul_zero,add_zero] using prices)
 have a455:=uCIj q (by simpa only [q,mul_zero,add_zero] using prices)
 have a470:=uCIp q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a660:=uCKn q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])
 have a700:=uAxX q (by simpa only [q,mul_zero,add_zero] using prices)
 have a788:=uAx7 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a857:=uCLy q (by simpa only [q,mul_zero,add_zero] using prices)
 constructor
 ·by_contra! bad
  exact uB15 (z:=q) a9 a19 a65 a127 a130 a134 a140 a143 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a345 a348 a437 a660 a788
 ·by_contra! bad
  exact uB16 (z:=q) a9 a20 a65 a127 a130 a134 a140 a143 (uf9 q bad) a293 a294 a302 a320 a327 a333 a348 a349 a407 a408 a700
 ·by_contra! bad
  exact uB17 (z:=q) a13 (atom34 q bad) a65 a127 a130 a134 a140 a143 a293 a294 a300 a302 a307 a320 a327 a333 a345 a349 a350 a455 a660
 ·by_contra! bad
  exact uB18 (z:=q) a9 a65 a127 a130 a134 a140 a143 (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a407 a437 a660 a700
 ·by_contra! bad
  exact uB19 (z:=q) a11 a65 a127 a130 a134 a139 a140 a143 (ugL q bad) a293 a294 a300 a302 a307 a327 a333 a345 a348 a425 a660 a700
 ·by_contra! bad
  exact uB2A (z:=q) a13 a65 a127 a130 a134 a140 a143 (ugK q bad) a293 a294 a300 a302 a320 a327 a333 a345 a350 a425 a450 a455 a660
 ·by_contra! bad
  exact uB2B (z:=q) a13 a65 a127 a130 a134 a140 a143 (ugJ q bad) a293 a294 a300 a302 a307 a320 a327 a333 a345 a348 a450 a455 a660
 ·by_contra! bad
  exact uB2C (z:=q) a9 a65 a127 a130 a134 a140 a143 (ugC q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a348 a383 a407 a437
 ·by_contra! bad
  exact uB2D (z:=q) a11 a65 a130 a140 (ugE q bad) a293 a294 a302 a320 a327 a333 a341 a345 a348 a350 a450 a660 a700 a788 a857
 ·by_contra! bad
  exact uBtO (z:=q) a10 a65 a130 a140 (ugB q bad) a293 a294 a300 a302 a320 a327 a333 a341 a346 a348 a350 a408 a470 a660 a788
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uB2E (z:=q) a9 a20 a65 a115 a118 a127 a130 a134 a143 a144 (uhR q badx6) a294 a300 a302 a320 a327 a348 a349 a407 a700
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB2F (z:=q) a13 a65 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a345 a349 a450 a455 a660 a857
theorem uCYE {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have a65:=atom65 q triple
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a143:=ume q cut
 have a274:=u3r q ri
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a471:=uCIq q prices
 have a659:=uAxJ q prices
 have a700:=uAxX q prices
 have a768:=uAf9 q prices
 have a788:=uAx7 q prices
 have a801:=uAyF q prices
 have a870:=uAyk q prices
 have a980:=uwu q fst
 constructor
 ·by_contra! bad
  exact done65 (z:=q) a10 a11 a65 a125 a130 a133 a138 a143 (ugD q bad) a293 a294 a301 a302 a305 a313 a320 a327 a333 a348 a350 a700 a788
 ·by_contra! bad
  exact done66 (z:=q) a10 a35 a65 a127 a130 a138 a143 (ugb q bad) a274 a293 a294 a302 a304 a307 a320 a327 a333 a349 a350 a471 a700
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done67 (z:=q) a10 a19 a35 a65 a115 a118 a122 a127 a130 a133 a138 a143 a293 a294 a297 a302 a304 a307 a320 a327 a333 a346 a347 a349 a471 a659 a768 a801 a870 a980 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have a11:=atom11 q gate.crossFour73
   have a17:=atom17 q failB
   have a65:=atom65 q triple
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a143:=ume q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a768:=uAf9 q prices
   have a801:=uAyF q prices
   have a870:=uAyk q prices
   have a980:=uwu q fst
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done68 (z:=q) (atom2 q bad3) (atom4 q bad2) (atom6 q bad6) a11 a17 a65 a118 a122 a125 a127 a130 a133 a138 a143 a285 a293 a294 a295 a296 a306 a307 a311 a320 a327 a768 a801 a870 a980
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a65:=atom65 q triple
   have a125:=ud8 q r.r0
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a143:=ume q cut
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
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a348:=udh q b.n0
   have a438:=give92 q prices
   have a659:=uAxJ q prices
   have a768:=uAf9 q prices
   by_contra! bad
   exact done69 (z:=q) a10 a17 a35 a43 a65 a125 a133 a138 a143 (ugM q bad) a285 a293 a294 a301 a302 a303 a305 a306 a312 a313 a320 a327 a333 a348 a438 a659 a768
theorem uDfV {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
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
 have a189:=um4 q cut
 have a190:=unM q mn
 have a234:=uAR1 q tFee
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a545:=uAfm q (by simpa only [q,mul_zero,add_zero] using prices)
 have a560:=uAfo q (by simpa only [q,mul_zero,add_zero] using prices)
 have a784:=uCLe q (by simpa only [q,mul_zero,add_zero] using prices)
 have a856:=uAgQ q (by simpa only [q,mul_zero,add_zero] using prices)
 have a862:=uAgT q (by simpa only [q,mul_zero,add_zero] using prices)
 have a906:=uAyx q (by simpa only [q,mul_zero,add_zero] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2G (z:=q) a19 a115 a118 a127 a189 a190 a234 (ugS q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a350 a560 a862 a906
  ·exact uB2H (z:=q) a19 a115 a118 a127 a130 a189 a190 a234 (ugS q bad) a294 a300 a302 a320 a331 a341 a350 a560 a862 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2I (z:=q) a20 a30 a115 a118 a127 a189 a190 a234 (uf9 q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a545 a906
  ·exact uB2J (z:=q) a20 a30 a115 a118 a127 a130 a189 a190 a234 (uf9 q bad) a294 a300 a302 a320 a331 a341 a348 a545 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2K (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a189 a190 a234 a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a560 a784
  ·exact uB2L (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a130 a134 a189 a190 a234 a294 a300 a302 a320 a327 a341 a348 a350 a560 a784
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2M (z:=q) a20 a30 a115 a118 a127 a189 a190 a234 (ugA q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a560 a862 a906
  ·exact uB2N (z:=q) a20 a30 a115 a118 a127 a130 a189 a190 a234 (ugA q bad) a294 a300 a302 a320 a331 a341 a560 a862 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2O (z:=q) a11 a13 a30 a115 a118 a127 a189 a190 a234 (ugL q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a545 a906
  ·exact uB2P (z:=q) a11 a13 a30 a115 a118 a127 a130 a189 a190 a234 (ugL q bad) a294 a300 a302 a320 a331 a341 a348 a545 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2Q (z:=q) a13 a30 a115 a118 a127 a189 a190 a234 (ugK q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a560 a784
  ·exact uB2R (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 a234 (ugK q bad) a294 a300 a302 a320 a327 a341 a348 a350 a560 a784
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2S (z:=q) a13 a30 a115 a118 a127 a189 a190 a234 (ugJ q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a560 a784
  ·exact uB2T (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 a234 (ugJ q bad) a294 a300 a302 a320 a327 a341 a348 a350 a560 a784
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2U (z:=q) a20 a30 a115 a118 a127 a189 a190 a234 (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a560 a906
  ·exact uB2V (z:=q) a20 a30 a115 a118 a127 a130 a189 a190 a234 (ugC q bad) a294 a300 a302 a320 a331 a341 a348 a560 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2W (z:=q) a13 a30 a127 a130 a134 a189 a190 a234 (ugE q bad) a294 a300 a302 a320 (ubz q pos) a327 a348 a560 a784 a856 a862
  ·exact uB2X (z:=q) a13 a30 a127 a134 a140 a189 a190 a234 (ugE q bad) a294 a300 a302 a307 a320 a327 a333 a348 a350 a784 a856 a862
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtP (z:=q) a19 a30 a127 a130 a134 a189 a190 a234 (ugB q bad) a294 a302 a320 (ubz q pos) a327 a348 a350 a545 a560 a856
  ·exact uBtQ (z:=q) a19 a30 a127 a130 a134 a140 a189 a190 a234 (ugB q bad) a294 a302 a320 a327 a333 a348 a350 a545 a560 a856
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2Y (z:=q) a20 a115 a118 a127 a189 a190 a234 (uhR q badx6) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a349 a545
  ·exact uB2Z (z:=q) a20 a115 a118 a127 a130 a189 a190 a234 (uhR q badx6) a294 a300 a302 a320 a331 a341 a348 a349 a545
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2a (z:=q) a13 a30 a127 a130 a134 a189 a190 a234 (ugj q badL) a294 a300 a302 a307 a320 (ubz q pos) a327 a348 a545 a784 a906
  ·exact uB2b (z:=q) a13 a30 a127 a134 a140 a189 a190 a234 (ugj q badL) a294 a300 a302 a320 a327 a333 a341 a348 a350 a545 a784 a906
theorem uCYF {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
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
 have a189:=um4 q cut
 have a190:=unM q mn
 have a234:=uAR1 q tFee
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
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a545:=uAfm q prices
 have a560:=uAfo q prices
 have a709:=uAxe q prices
 have a819:=uAgH q prices
 have a856:=uAgQ q prices
 have a862:=uAgT q prices
 have a966:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done70 (z:=q) a10 a19 a30 a115 a117 a126 a189 a190 a234 (ugD q bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a350 a856 a862
  ·exact done71 (z:=q) a10 a19 a30 a115 a117 a125 a126 a133 a189 a190 a234 (ugD q bad) a301 a302 a305 a313 a320 a327 a341 a348 a350 a856 a862
 ·by_contra! bad
  exact done72 (z:=q) a19 a30 a115 a118 a127 a130 a189 a234 (ugb q bad) a294 a298 a302 a307 a320 a331 a341 a350 a856 a862
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done73 (z:=q) a30 a114 a115 a118 a122 a127 a130 a189 a190 a234 a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a341 a346 a348 a349 a350 a545 a560 a709 a819 a856 a862 a966 (uhm q ⟨ht,bad⟩)
  ·exact done74 (z:=q) a30 a115 a118 a127 a130 a189 a190 a234 a294 a297 a298 a302 a320 a331 a341 a346 a348 a349 a350 a545 a560 a709 a819 a856 a862 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a234:=uAR1 q tFee
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a545:=uAfm q prices
   have a709:=uAxe q prices
   have a819:=uAgH q prices
   have a856:=uAgQ q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact done75 (z:=q) (atom3 q bad4) a17 a115 a117 a126 a189 a190 a234 a285 a294 a295 a303 a305 a306 a312 a313 a320 (ubz q pos) a341 a348 a349 a545 a709 a819 a856
   ·exact done76 (z:=q) (atom3 q bad4) a17 a115 a117 a125 a126 a133 a189 a190 a234 a285 a294 a295 a303 a305 a306 a312 a313 a320 a327 a341 a348 a349 a545 a709 a819 a856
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
   have a189:=um4 q cut
   have a190:=unM q mn
   have a234:=uAR1 q tFee
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a560:=uAfo q prices
   have a819:=uAgH q prices
   have a862:=uAgT q prices
   have a906:=uAyx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact done77 (z:=q) a10 a115 a118 a125 a127 a189 a190 a234 (ugM q bad) a294 a301 a302 a306 a320 (ubz q pos) a331 a341 a348 a350 a560 a819 a862 a906
   ·exact done78 (z:=q) a10 a115 a118 a125 a130 a133 a189 a190 a234 (ugM q bad) a294 a301 a302 a306 a320 a327 a331 a341 a348 a350 a560 a819 a862 a906
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem sta512 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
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
theorem uCXt {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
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
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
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
theorem sta64 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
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
theorem mova64 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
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
theorem uDfO {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
theorem uCX8 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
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
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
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
theorem uDfP {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
theorem uCX9 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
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
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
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
theorem uDfQ {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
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
theorem uCYA {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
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
   have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
    rcases geo.degrees.shifted with e|e
    ·left
     unfold terminalSmall.ut8 at e
     linear_combination e
    ·right
     unfold terminalSmall.umR at e
     linear_combination e
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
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
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem uDdx {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a189:=um4 q cut
 have a190:=unM q mn
 have a264:=u1h q b.cor
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a403:=give57 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a511:=uATp q (by simpa only [q,mul_zero,add_zero] using prices)
 have a517:=uCJN q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a541:=uCJd q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a753:=uAxq q (by simpa only [q,mul_zero,add_zero] using prices)
 have a796:=uCLm q (by simpa only [q,mul_zero,add_zero] using prices)
 constructor
 ·by_contra! bad
  exact uBzp (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugS q bad) a294 a300 a302 a317 a320 a331 a341 a350 a403 a511 a753
 ·by_contra! bad
  exact uBzq (z:=q) a9 a115 a118 a127 a130 a189 a190 (uf9 q bad) a294 a300 a302 a317 a320 a331 a341 a346 a348 a349 a403 a517 a541
 ·by_contra! bad
  exact uBzr (z:=q) a12 a13 (atom34 q bad) a115 a118 a127 a130 a189 a293 a294 a300 a302 a317 a320 a331 a348 a350 a403 a511 a796
 ·by_contra! bad
  exact uBzs (z:=q) a9 a20 a115 a118 a127 a130 a189 a190 (ugA q bad) a294 a300 a302 a317 a320 a331 a341 a346 a403 a511 a541 a753
 ·by_contra! bad
  exact uBzt (z:=q) a11 a13 a115 a118 a127 a130 a189 a190 (ugL q bad) a294 a300 a302 a317 a320 a331 a341 a348 a349 a403 a511
 ·by_contra! bad
  exact uBzu (z:=q) a13 a115 a118 a127 a130 a189 (ugK q bad) a293 a294 a300 a302 a317 a320 a331 a341 a348 a349 a511 a753 a796
 ·by_contra! bad
  exact uBzv (z:=q) a12 a115 a118 a127 a130 a189 (ugJ q bad) a294 a300 a302 a317 a320 a331 a341 a348 a350 a403 a511 a753 a796
 ·by_contra! bad
  exact uBzw (z:=q) a19 a20 a115 a118 a127 a130 a189 a190 (ugC q bad) a294 a300 a302 a317 a320 a331 a341 a348 a403 a511
 ·by_contra! bad
  exact uBzx (z:=q) a13 a127 a130 a134 a140 a189 a190 a264 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a348 a349 a403 a511 a796
 ·by_contra! bad
  exact uBtA (z:=q) a12 a13 a127 a130 a134 a140 a189 a190 (ugB q bad) a294 a300 a302 a317 a320 a327 a333 a346 a348 a350 a403 a511 a541
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uBzy (z:=q) a9 a115 a118 a127 a130 a189 a190 (uhR q badx6) a294 a300 a302 a317 a320 a331 a341 a346 a348 a349 a403 a517 a541
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uBzz (z:=q) a13 a127 a130 a134 a140 a189 a190 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a403 a511 a796
theorem uCXp {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have a43:=atom43 q fit.area
 have a46:=atom46 q fit.high
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a189:=um4 q cut
 have a190:=unM q mn
 have a294:=udW q r.dn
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
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a403:=give57 q prices
 have a511:=uATp q prices
 have a542:=uCJe q prices
 have a653:=uAxG q prices
 have a662:=uAf0 q prices
 have a679:=uAxQ q prices
 have a753:=uAxq q prices
 have a805:=uAgC q prices
 constructor
 ·by_contra! bad
  exact done0 (z:=q) a9 a46 a115 a117 a125 a126 a133 a189 a190 (ugD q bad) a301 a302 a305 a313 a317 a320 a327 a341 a348 a349 a542 a679
 ·by_contra! bad
  exact done1 (z:=q) a8 a19 a30 a43 a115 a118 a127 a130 a189 a190 (ugb q bad) a294 a302 a317 a320 a331 a341 a349 a679 a753
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done2 (z:=q) a30 a115 a118 a127 a189 a190 a294 a302 a317 a320 a331 a337 a341 a348 a349 a403 a511 a653 a662 a753 a805 (uhm q ⟨ht,bad⟩)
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
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a285:=uft q boost0
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a330:=uiN q b.p16
   have a331:=ud3 q b.p8
   have a332:=ujf q b.p13
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a511:=uATp q prices
   have a653:=uAxG q prices
   have a662:=uAf0 q prices
   have a805:=uAgC q prices
   have a966:=uml q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done3 (z:=q) (atom3 q bad4) a17 a30 a115 a117 a118 a122 a125 a126 a133 a189 a190 a285 a295 a296 a306 a311 a317 a320 a327 a330 a331 a332 a337 a341 a348 a350 a511 a653 a662 a805 a966
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=atom10 q gate.crossFour68
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a189:=um4 q cut
   have a190:=unM q mn
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a511:=uATp q prices
   have a662:=uAf0 q prices
   have a679:=uAxQ q prices
   have a805:=uAgC q prices
   by_contra! bad
   exact done4 (z:=q) a10 a43 a115 a118 a125 a127 a130 a189 a190 (ugM q bad) a294 a301 a302 a306 a317 a320 a331 a337 a341 a348 a511 a662 a679 a805
theorem sta128 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have a9:=atom9 q gate.crossPlus73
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
 have a317:=um6 q fee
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
 have a357:=give8 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a359:=give10 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a365:=give16 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a395:=give49 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a593:=uCKG q (by simpa only [q,mul_zero,add_zero] using spprices) rfl
 have a793:=uCLj q (by simpa only [q,mul_zero,add_zero] using prices)
 have a994:=uww q geo.tr.2
 have a1013:=u2A q geo.tr.1
 have a1078:=uCFX q band
 have a1079:=uAvb q band
 have a1080:=uAAm q band
 have a1081:=uAet q band
 have a1082:=uAvc q band
 have a1083:=uCFY q band
 have a1084:=uAvd q band
 constructor
 ·by_contra! bad
  exact uBz0 (z:=q) a19 a28 a115 a118 a127 a130 a151 (ugS q bad) a293 a294 a298 a302 a307 a317 a320 a331 a348 a350 a357
 ·by_contra! bad
  exact uBz1 (z:=q) a20 a28 a115 a118 a122 a127 a130 a134 a139 a151 a152 (uf9 q bad) a293 a294 a298 a300 a302 a317 a320 a327 a330 a331 a332 a341 a348 a349 a357 a359 a365 a395 a1078 a1079 a1080 a1081 a1013 a994
 ·by_contra! bad
  exact uBz2 (z:=q) a13 a28 (atom34 q bad) a115 a118 a127 a130 a151 a293 a294 a300 a302 a307 a317 a320 a331 a348 a350 a357 a793
 ·by_contra! bad
  exact uBz3 (z:=q) a18 a20 a28 a115 a118 a127 a130 a151 (ugA q bad) a293 a294 a298 a302 a317 a320 a331 a341 a348 a349 a357 a359 a365 a395 a1082 a1080
 ·by_contra! bad
  exact uBz4 (z:=q) a11 a13 a115 a118 a127 a130 a151 (ugL q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a357 a359 a395
 ·by_contra! bad
  exact uBz5 (z:=q) a13 a28 a115 a118 a127 a130 a151 (ugK q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a349 a357 a793
 ·by_contra! bad
  exact uBz6 (z:=q) a13 a28 a115 a118 a127 a130 a151 (ugJ q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a350 a357 a793
 ·by_contra! bad
  exact uBz7 (z:=q) a18 a20 a28 a115 a118 a127 a130 a151 a152 (ugC q bad) a293 a294 a298 a302 a317 a320 a331 a341 a348 a349 a357 a365 a395 a1083 a1080
 ·by_contra! bad
  exact uBz8 (z:=q) a13 a28 a127 a130 a134 a140 a151 a152 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a357 a793
 ·by_contra! bad
  exact uBtB (z:=q) a19 a28 a115 a118 a127 a130 a134 a151 a152 (ugB q bad) a294 a302 a317 a320 a327 a348 a349 a350 a357 a395
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uBz9 (z:=q) a9 a20 a115 a118 a127 a130 a151 (ulD q badx23) a293 a294 a298 a300 a302 a317 a320 a331 a337 a341 a346 a348 a349 a357 a359 a365 a395 a593 a1084 a1080 a1081
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0A (z:=q) a13 a28 a127 a130 a134 a140 a151 a152 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a357 a793
theorem uCXq {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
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
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a317:=um6 q fee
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
 have a357:=give8 q prices
 have a359:=give10 q prices
 have a365:=give16 q prices
 have a395:=give49 q prices
 have a570:=uAfp q prices
 have a620:=uCKY q prices
 have a735:=uAxk q prices
 have a915:=uAy1 q prices
 have a966:=uml q geo.tr.1
 have a967:=uCGA q band
 have a968:=uAez q band
 have a969:=uAFF q band
 have a970:=u0O q band
 constructor
 ·by_contra! bad
  exact done5 (z:=q) a9 a19 a115 a117 a125 a126 a133 a151 (ugD q bad) a293 a301 a302 a305 a307 a313 a317 a320 a327 a348 a349 a357 a359 a620
 ·by_contra! bad
  exact done6 (z:=q) a19 a28 a115 a118 a127 a130 a151 (ugb q bad) a293 a294 a297 a307 a317 a320 a331 a346 a349 a350 a359
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done7 (z:=q) a19 a28 a115 a118 a122 a127 a130 a151 a152 a293 a294 a297 a298 a302 a307 a317 a320 a330 a331 a332 a337 a341 a346 a348 a349 a350 a357 a359 a365 a395 a570 a735 a915 a967 a968 a969 a970 a966 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have a17:=atom17 q failB
   have a28:=atom28 q fine128
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a121:=uz4 q r.r5
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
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
   have a317:=um6 q fee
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
   have a357:=give8 q prices
   have a359:=give10 q prices
   have a365:=give16 q prices
   have a447:=uCIf q prices
   have a570:=uAfp q prices
   have a608:=uCKR q prices
   have a735:=uAxk q prices
   have a915:=uAy1 q prices
   have a966:=uml q geo.tr.1
   have a970:=u0O q band
   have a971:=uCGB q band
   have a972:=uAvi q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done8 (z:=q) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a28 a115 a117 a118 a121 a122 a125 a126 a133 a151 a285 a293 a294 a295 a296 a303 a305 a306 a312 a313 a317 a320 a327 a330 a331 a332 a337 a341 a348 a349 a350 a357 a359 a365 a447 a570 a608 a735 a915 a971 a972 a970 a966
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a28:=atom28 q fine128
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a284:=unh q r.bn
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
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a348:=udh q b.n0
   have a357:=give8 q prices
   have a570:=uAfp q prices
   by_contra! bad
   exact done9 (z:=q) a17 a19 a28 a115 a117 a125 a126 a133 a151 (ugM q bad) a284 a285 a293 a294 a299 a302 a303 a305 a307 a312 a313 a317 a320 a327 a348 a357 a570
theorem uDdy {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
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
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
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
 have a404:=give58 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a417:=give71 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a492:=uCI6 q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a725:=uCLN q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a755:=uAxr q (by simpa only [q,mul_zero,add_zero] using prices)
 have a797:=uCLn q (by simpa only [q,mul_zero,add_zero] using prices)
 constructor
 ·by_contra! bad
  exact uB0B (z:=q) a8 a19 a31 a115 a118 a127 a130 a204 a205 (ugS q bad) a294 a300 a302 a317 a320 a331 a337 a341 a346 a417 a725 a755
 ·by_contra! bad
  exact uB0C (z:=q) a9 a20 a31 a115 a118 a127 a130 a204 a205 (uf9 q bad) a294 a300 a302 a317 a320 a331 a337 a341 a346 a404 a492 a755
 ·by_contra! bad
  exact uB0D (z:=q) a12 a13 (atom34 q bad) a115 a118 a127 a130 a204 a293 a294 a300 a302 a317 a320 a331 a337 a348 a350 a755 a797
 ·by_contra! bad
  exact uB0E (z:=q) a20 a31 a115 a118 a127 a130 a204 a205 (ugA q bad) a294 a300 a302 a317 a320 a331 a337 a341 a404 a417 a755
 ·by_contra! bad
  exact uB0F (z:=q) a11 a13 a31 a115 a118 a127 a130 a204 a205 (ugL q bad) a294 a300 a302 a317 a320 a331 a337 a341 a348 a404 a755
 ·by_contra! bad
  exact uB0G (z:=q) a13 a115 a118 a127 a130 a204 (ugK q bad) a293 a294 a300 a302 a317 a320 a331 a337 a341 a348 a349 a755 a797
 ·by_contra! bad
  exact uB0H (z:=q) a12 a115 a118 a127 a130 a204 a205 (ugJ q bad) a294 a300 a302 a317 a320 a331 a337 a341 a346 a348 a404 a725 a755 a797
 ·by_contra! bad
  exact uB0I (z:=q) a9 a20 a115 a118 a127 a130 a204 (ugC q bad) a293 a294 a300 a302 a317 a320 a331 a337 a341 a346 a404 a417 a492 a755
 ·by_contra! bad
  exact uB0J (z:=q) a13 a127 a130 a134 a140 a204 a205 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a337 a348 a349 a350 a755 a797
 ·by_contra! bad
  exact uBtC (z:=q) a19 a127 a130 a134 a140 a204 a205 (ugB q bad) a294 a300 a302 a317 a320 a327 a333 a337 a348 a349 a350 a755
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uB0K (z:=q) a20 a31 a115 a118 a127 a130 a204 a205 (uhR q badx6) a294 a300 a302 a317 a320 a331 a341 a348 a349 a404
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0L (z:=q) a13 a127 a130 a134 a140 a204 a205 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a337 a348 a349 a350 a755 a797
theorem uCXr {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a204:=um5 q cut
 have a205:=unN q mn
 have a294:=udW q r.dn
 have a297:=ujr q hoff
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
 have a628:=uCKc q prices
 have a755:=uAxr q prices
 have a773:=uAx2 q prices
 have a830:=uAgJ q prices
 have a864:=uCL0 q prices
 constructor
 ·by_contra! bad
  exact done10 (z:=q) a9 a10 a19 a115 a117 a125 a126 a133 a204 (ugD q bad) a302 a305 a313 a317 a320 a327 a337 a341 a348 a349 a628 a755 a864
 ·by_contra! bad
  exact done11 (z:=q) a19 a115 a118 a127 a130 a204 a205 (ugb q bad) a294 a302 a317 a320 a331 a337 a341 a349 a350 a755 a864
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done12 (z:=q) a8 a19 a31 a115 a118 a127 a130 a204 a205 a294 a297 a302 a317 a320 a331 a337 a341 a346 a349 a350 a755 a773 a830 a864 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have a17:=atom17 q failB
   have a27:=atom27 q fit.size
   have a31:=atom31 q fine2048
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a773:=uAx2 q prices
   have a830:=uAgJ q prices
   have a911:=uAyz q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done13 (z:=q) (atom2 q bad3) a17 a27 a31 a115 a117 a118 a125 a133 a204 a205 a285 a294 a295 a296 a306 a312 a317 a320 a327 a331 a337 a341 a348 a349 a773 a830 a911
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a726:=uCLO q prices
   have a830:=uAgJ q prices
   have a911:=uAyz q prices
   by_contra! bad
   exact done14 (z:=q) a8 a17 a19 a115 a117 a125 a126 a133 a204 (ugM q bad) a285 a293 a294 a299 a302 a303 a305 a312 a313 a317 a320 a327 a337 a341 a348 a350 a726 a830 a911
theorem sta256 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
 have fine256:=band.fine256 (by decide)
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
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a724:=uAxh q (by simpa only [q,mul_zero,add_zero] using prices)
 have a794:=uCLk q (by simpa only [q,mul_zero,add_zero] using prices)
 have a950:=uAzH q (by simpa only [q,mul_zero,add_zero] using prices)
 have a981:=uwv q shift
 have a1013:=u2A q geo.tr.1
 have a1085:=uAeu q geo.tr.1
 have a1086:=uCFZ q band
 have a1087:=uAFE q band
 have a1088:=uAev q geo.tr.2
 constructor
 ·by_contra! bad
  exact uB0M (z:=q) a19 a115 a118 a127 a130 a160 (ugS q bad) a293 a294 a298 a302 a317 a320 a331 a341 a348 a350 a950
 ·by_contra! bad
  exact uB0N (z:=q) a20 a29 a115 a118 a122 a127 a130 a134 a160 a161 (uf9 q bad) a293 a294 a298 a302 a317 a320 a327 a330 a331 a332 a333 a341 a348 a349 a724 a981 a1085 a1086 a1087 a1013 a1088
 ·by_contra! bad
  exact uB0O (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a160 a293 a294 a300 a302 a317 a320 a331 a341 a348 a350 a794 a950
 ·by_contra! bad
  exact uB0P (z:=q) a20 a29 a115 a118 a127 a130 a160 (ugA q bad) a293 a294 a298 a302 a307 a317 a320 a331 a348 a724 a950
 ·by_contra! bad
  exact uB0Q (z:=q) a11 a13 a29 a115 a118 a127 a130 a160 (ugL q bad) a293 a294 a298 a302 a307 a317 a320 a331 a348 a349 a724
 ·by_contra! bad
  exact uB0R (z:=q) a13 a29 a115 a118 a127 a130 a160 (ugK q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a349 a724 a794
 ·by_contra! bad
  exact uB0S (z:=q) a13 a115 a118 a127 a130 a160 (ugJ q bad) a293 a294 a300 a302 a317 a320 a331 a341 a348 a350 a794 a950
 ·by_contra! bad
  exact uB0T (z:=q) a20 a29 a115 a118 a127 a130 a160 (ugC q bad) a293 a294 a298 a302 a307 a317 a320 a331 a348 a724 a950
 ·by_contra! bad
  exact uB0U (z:=q) a13 a29 a127 a130 a134 a140 a160 a161 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a724 a794
 ·by_contra! bad
  exact uBtD (z:=q) a19 a29 a115 a118 a127 a130 a134 a160 a161 (ugB q bad) a294 a298 a302 a317 a320 a327 a348 a349 a350 a724
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uB0V (z:=q) a20 a29 a115 a118 a127 a130 a160 a161 (uhR q badx6) a293 a294 a298 a302 a317 a320 a331 a341 a348 a349 a724 a1086 a1087
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0W (z:=q) a13 a29 a127 a130 a134 a140 a160 a161 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a724 a794
theorem uCXs {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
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
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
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
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a416:=give70 q prices
 have a724:=uAxh q prices
 have a814:=uAgE q prices
 have a959:=uAgu q prices
 have a973:=uAFG q band
 constructor
 ·by_contra! bad
  exact done15 (z:=q) a11 a29 a115 a117 a125 a126 a133 a160 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 a317 a320 a327 a348 a349 a350 a724
 ·by_contra! bad
  exact done16 (z:=q) a19 a29 a115 a118 a127 a130 a160 (ugb q bad) a293 a294 a298 a302 a307 a317 a320 a331 a349 a350 a724
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done17 (z:=q) a29 a115 a118 a127 a130 a160 a293 a294 a297 a298 a302 a307 a317 a320 a331 a337 a341 a346 a348 a349 a350 a416 a724 a814 a959 a973 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a160:=um2 q cut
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
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a416:=give70 q prices
   have a618:=uCKX q prices
   have a702:=uCLD q prices
   have a814:=uAgE q prices
   have a959:=uAgu q prices
   have a973:=uAFG q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done18 (z:=q) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a115 a117 a118 a125 a126 a160 a285 a293 a294 a295 a296 a306 a311 a312 a317 a320 a331 a337 a341 a348 a349 a350 a416 a618 a702 a814 a959 a973
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a161:=upi q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a814:=uAgE q prices
   have a950:=uAzH q prices
   have a959:=uAgu q prices
   by_contra! bad
   exact done19 (z:=q) a17 a19 a115 a117 a125 a126 a133 a160 a161 (ugM q bad) a285 a294 a299 a302 a303 a305 a312 a313 a317 a320 a327 a337 a341 a348 a350 a814 a950 a959
theorem sta32 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a136:=umC q cut
 have a137:=uon q mn
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a149:=upJ q cutX
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a352:=give3 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a382:=give36 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a480:=uCIw q (by simpa only [q,mul_zero,add_zero] using prices) rfl
 have a494:=uCI7 q (by simpa only [q,mul_zero,add_zero] using spprices) rfl
 have a534:=uCJY q (by simpa only [q,mul_zero,add_zero] using prices)
 have a611:=uAw0 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a631:=uAfu q (by simpa only [q,mul_zero,add_zero] using prices)
 have a789:=uAx8 q (by simpa only [q,mul_zero,add_zero] using prices)
 have a941:=uAgs q (by simpa only [q,mul_zero,add_zero] using prices)
 have a966:=uml q geo.tr.1
 have a1001:=uqG q geo.tr.1
 have a1089:=uATa q band
 have a1090:=u7N q band
 constructor
 ·by_contra! bad
  exact uB0X (z:=q) a8 a19 a115 a118 a127 a130 a136 (ugS q bad) a293 a294 a300 a302 a307 a317 a320 a331 a337 a346 a350 a480 a631 a941
 ·by_contra! bad
  exact uB0Y (z:=q) a9 a18 a115 a118 a122 a127 a130 a134 a136 a139 (uf9 q bad) a293 a294 a298 a300 a302 a307 a317 a320 a327 a331 a332 a337 a341 a346 a348 a349 a352 a480 a941 a1089 a966
 ·by_contra! bad
  exact uB0Z (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a136 a293 a294 a300 a302 a307 a317 a320 a331 a346 a348 a350 a480 a631 a789
 ·by_contra! bad
  exact uB0a (z:=q) a9 a19 a20 a115 a118 a127 a130 a136 (ugA q bad) a293 a294 a300 a302 a317 a320 a331 a337 a346 a382 a480 a534 a941
 ·by_contra! bad
  exact uB0b (z:=q) a11 a13 a115 a118 a127 a130 a136 (ugL q bad) a293 a294 a300 a302 a307 a317 a320 a331 a337 a348 a349 a534 a941
 ·by_contra! bad
  exact uB0c (z:=q) a13 a115 a118 a127 a130 a136 (ugK q bad) a293 a294 a300 a302 a307 a317 a320 a331 a346 a348 a480 a534 a631 a789
 ·by_contra! bad
  exact uB0d (z:=q) a13 a115 a118 a127 a130 a136 (ugJ q bad) a293 a294 a300 a302 a307 a317 a320 a331 a346 a348 a350 a480 a631 a789
 ·by_contra! bad
  exact uB0e (z:=q) a9 a11 a19 a20 a115 a118 a127 a130 a136 (ugC q bad) a293 a294 a298 a300 a302 a307 a317 a320 a331 a337 a346 a348 a352 a382 a480 a534 a631 a941 a1090
 ·by_contra! bad
  exact uB0f (z:=q) a13 a127 a130 a134 a136 a137 a140 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a346 a348 a349 a350 a480 a789
 ·by_contra! bad
  exact uBtE (z:=q) a10 a19 a127 a130 a134 a136 a137 a140 (ugB q bad) a294 a300 a302 a317 a320 a327 a333 a346 a348 a349 a350 a480
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) bad
  exact uB0g (z:=q) a9 a20 a115 a118 a122 a127 a130 a134 a136 a139 a149 (ulD q badx23) (uhR q badx6) a293 a294 a298 a300 a302 a307 a317 a320 a327 a331 a332 a337 a341 a346 a348 a349 a352 a480 a494 a941 a1090 a1001
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0h (z:=q) a13 a127 a130 a134 a136 a137 a140 a149 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a346 a348 a480 a534 a611 a789 a941
theorem mova32 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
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
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a136:=umC q cut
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
 have a352:=give3 q prices
 have a413:=give67 q prices
 have a481:=uAfi q prices
 have a611:=uAw0 q prices
 have a631:=uAfu q prices
 have a632:=uAw8 q prices
 have a789:=uAx8 q prices
 have a838:=uCLr q prices
 have a914:=uAgm q prices
 have a940:=uAzF q prices
 have a941:=uAgs q prices
 have a974:=uwt q band
 have a975:=u4R q ex32
 have a976:=u4S q band
 constructor
 ·by_contra! bad
  exact done20 (z:=q) a10 a19 a115 a117 a125 a126 a133 a136 (ugD q bad) a293 a301 a302 a305 a307 a313 a317 a320 a327 a348 a349 a350 a481 a838
 ·by_contra! bad
  exact done21 (z:=q) a8 a19 a115 a118 a127 a130 (ugb q bad) a293 a294 a302 a307 a317 a320 a331 a337 a349 a350 a481 a611 a838 a941
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done22 (z:=q) a8 a9 a10 a11 a19 a115 a118 a127 a130 a136 a284 a293 a294 a297 a298 a302 a307 a317 a320 a331 a337 a341 a346 a348 a349 a350 a352 a413 a481 a611 a631 a632 a789 a914 a940 a941 a974 a975 a976 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a301:=ugu q r.ht
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a413:=give67 q prices
   have a481:=uAfi q prices
   have a632:=uAw8 q prices
   have a914:=uAgm q prices
   have a940:=uAzF q prices
   have a941:=uAgs q prices
   have a974:=uwt q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7⟩:=bad
   exact done23 (z:=q) (atom0 q bad5) (atom2 q bad3) (atom5 q bad0) a9 a17 a115 a117 a118 a125 a126 a133 a136 a285 a293 a294 a295 a296 a301 a303 a306 a307 a312 a317 a320 a327 a331 a337 a341 a348 a350 a413 a481 a632 a914 a940 a941 a974
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a136:=umC q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a352:=give3 q prices
   have a481:=uAfi q prices
   have a631:=uAfu q prices
   have a914:=uAgm q prices
   by_contra! bad
   exact done24 (z:=q) a8 a17 a115 a118 a125 a127 a130 a136 (ugM q bad) a285 a293 a294 a301 a302 a303 a306 a307 a312 a317 a320 a331 a337 a348 a352 a481 a631 a914
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem uDeF {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (geo:Geo74 x) (gate:StableGuard63 x z)
 (pr:uAZH x z 0 0 back 0):Fits60 x z:=by
 have b:=base.uii
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact stf16 geo gate b ri le w
 ·exact stp16 geo gate b ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,P,lev,⟨_,aux⟩,w⟩
 ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi => exact uDfe geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | aux => exact uDfd geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | skip => exact uDff geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
 ·cases m with
  | even => exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfn geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfm geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfo geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDft geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfs geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfu geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfb geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfa geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfc geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfk geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfj geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfl geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfq geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfp geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfr geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfY geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfX geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfZ geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfh geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfg geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfi geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact sta32 geo gate b ri le w
   ·exact sta64 geo gate b ri le w
   ·exact sta128 geo gate b ri le w
   ·exact sta256 geo gate b ri le w
   ·exact sta512 geo gate b ri le w
   ·exact uDdx geo gate b ri le w
   ·exact uDdy geo gate b ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact stp32 geo gate b ri le w
   ·exact stp64 geo gate b ri le w
   ·exact stp128 geo gate b ri le w
   ·exact stp256 geo gate b ri le w
   ·exact stp512 geo gate b ri le w
   ·exact uDgk geo gate b ri le w
   ·exact uDgl geo gate b ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact stf32 geo gate b ri le w
   ·exact stf64 geo gate b ri le w
   ·exact stf128 geo gate b ri le w
   ·exact stf256 geo gate b ri le w
   ·exact stf512 geo gate b ri le w
   ·exact uDfV geo gate b ri le w
   ·exact uDfW geo gate b ri le w
 ·rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact uDfS geo gate b ri le aux w
  ·exact uDfU geo gate b ri le w
  ·exact uDfP geo gate b ri le w
  ·exact uDfR geo gate b ri le w
  ·exact uDfT geo gate b ri le w
  ·exact uDfO geo gate b ri le w
  ·exact uDfQ geo gate b ri le w
theorem uDdD {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (geo:Geo74 x) (gate:StableGuard63 x z) (fit:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281988000000) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
  (boost0:0≤boost) (boostT:boost≤50*dt)
 (pr:uAZH x z db (2*dt+du) back dt boost):
   Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact movf16 geo gate fit mv bound boost0 boostT ri le w
 ·exact movp16 geo gate fit mv bound boost0 boostT ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,P,lev,⟨_,aux⟩,w⟩
 ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi => exact uCYR geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | aux => exact uCYQ geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | skip => exact uCYS geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
 ·cases m with
  | even => exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYa geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYZ geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYb geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYg geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYf geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYh geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYO geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYN geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYP geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYX geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uCYW geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYY geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYd geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uCYc geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYe geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYL geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uCYK geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYM geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYU geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uCYT geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYV geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact mova32 geo gate fit mv bound boost0 boostT ri le w
   ·exact mova64 geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXq geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXs geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXt geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXp geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXr geo gate fit mv bound boost0 boostT ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact movp32 geo gate fit mv bound boost0 boostT ri le w
   ·exact movp64 geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYt geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYv geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYw geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYs geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYu geo gate fit mv bound boost0 boostT ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact movf32 geo gate fit mv bound boost0 boostT ri le w
   ·exact movf64 geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYG geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYI geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYJ geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYF geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYH geo gate fit mv bound boost0 boostT ri le w
 ·rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact uCYC geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYE geo gate fit mv bound boost0 boostT ri le w
  ·exact uCX9 geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYB geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYD geo gate fit mv bound boost0 boostT ri le w
  ·exact uCX8 geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYA geo gate fit mv bound boost0 boostT ri le w
variable {x:ℕ→ℚ} {z back:ℚ}
theorem uBXe {P:ℤ} (hp:128≤P) (level:uwV P) (geo74:Geo74 x) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:ufj x) (le:lossE x)
  (ep73:P=128) (w:uiR .f P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):FitsBare69 x z:=by
 subst P
 exact (stf128 geo74 gate b ri le w).uBPO
end ProximityPrize.SubmissionBinaryLower.ucl
end
end
end
end
