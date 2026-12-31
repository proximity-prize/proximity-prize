import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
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
private theorem useAtom78x5043 (q:Site74) (h:q.x4+q.x5≤20272) : F5043 q:=by
 change ((-20272)+(q.x4+q.x5))≤0
 linarith only[h]
private theorem useAtom78x5156 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))≤2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0≤q.x6) : F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))≤0
 linarith only[h,nn]
private theorem shift76 (d:Line53) (g:ℤ): d.total g 0 0 = d.total g 0 (2*0+0):=by norm_num
theorem stp256 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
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
 have a375:=give26 q (by simpa only [q,shift76] using prices)
 have a430:=give84 q (by simpa only [q,shift76] using prices)
 have a531:=uCJV q (by simpa only [q,shift76] using prices) rfl
 have a744:=uAxn q (by simpa only [q,shift76] using prices)
 have a749:=uAxo q (by simpa only [q,shift76] using prices)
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
  ·exact uBrd (z:=q) a134 a327 a347 (guard77x9640 q gate.nqFour76) (BF9032 q band) a18 a1111 a9 a20 a29 a115 a118 a122 a127 a130 a139 a160 a161 (uf9 q bad) a293 a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a348 a349 a375 a531 a1128 a1087 a1099 a1111
  ·exact uBre (z:=q) a18 a9 a20 a29 a115 a118 a127 a130 a134 a160 (uf9 q bad) a293 a294 a298 a300 a302 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a375 a531 a1135
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrg (z:=q) a13 (atom34 q bad) a115 a118 a127 a160 a161 a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a375 a430 a744
  ·exact uBrh (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a134 a160 a161 a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a375 a430 a744
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBri (z:=q) a122 a134 a332 (uAFG q band) a1099 (guard77x9642 q gate.cross22) a347 (guard77x9640 q gate.nqFour76) (BF9033 q band) (BF9062 q band) a20 a130 a293 a330 a341 (LF6047 q (by simpa only [q,shift76] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFE q band) a1087 a18 a29 a115 a118 a127 a160 a161 (ugA q bad) a294 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a375 a430
  ·exact uBrj (z:=q) (uAFG q band) a9 a160 a161 a347 (LF6047 q (by simpa only [q,shift76] using prices)) (uCFE q band) a18 a29 a115 a118 a127 a130 a134 (ugA q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a375 a430
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrk (z:=q) a9 a122 a300 (ubz q pos) a330 a332 (boost77x241102 q (by simpa only [q,shift76] using spprices)) (u2A q geo.tr.1) a744 (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) a341 a1128 (atom12 q gate.cross3) a29 a293 a349 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a160 a161 (ugL q bad) a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a346 a348 a375 a430 a531
  ·exact uBrl (z:=q) a9 a300 (boost77x241102 q (by simpa only [q,shift76] using spprices)) a744 (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) a160 a1128 (atom12 q gate.cross3) a29 a349 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a134 (ugL q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a346 a348 a375 a430 a531
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrm (z:=q) a29 a130 a330 (uAFG q band) a1099 a1111 a307 (LF6047 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a13 a115 a118 a127 a160 a161 (ugK q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a375 a430 a744
  ·exact uBrn (z:=q) a349 (boost77x241102 q (by simpa only [q,shift76] using spprices)) (boost77x241104 q (by simpa only [q,shift76] using spprices)) a307 (LF6047 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a13 a115 a118 a127 a130 a134 a160 a161 (ugK q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a375 a430 a744
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBro (z:=q) a29 a130 a330 (atom11130 q gate.crossEven73x77) (uAFG q band) a1099 a1111 (atom12 q gate.cross3) a307 (LF6047 q (by simpa only [q,shift76] using prices)) a13 a115 a118 a127 a160 a161 (ugJ q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a375 a430 a744
  ·exact uBrp (z:=q) a29 a293 a349 (atom11130 q gate.crossEven73x77) (boost77x241104 q (by simpa only [q,shift76] using spprices)) (atom12 q gate.cross3) a307 (LF6047 q (by simpa only [q,shift76] using prices)) a13 a115 a118 a127 a130 a134 a160 a161 (ugJ q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a375 a430 a744
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrr (z:=q) a330 a1099 a1111 a298 (LF6047 q (by simpa only [q,shift76] using prices)) a130 a18 a29 a1135 a20 a115 a118 a127 a160 a161 (ugC q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a375 a430
  ·exact uBrs (z:=q) (boost77x241106 q (by simpa only [q,shift76] using spprices)) a298 (LF6047 q (by simpa only [q,shift76] using prices)) a18 a29 a1128 a20 a115 a118 a127 a130 a134 a160 (ugC q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a375 a430
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrt (z:=q) a349 a430 a744 a13 a29 a127 a130 a134 a160 a161 (ugE q bad) a294 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a346 a348 a350 a375 a531 a749
  ·exact uBru (z:=q) a293 a349 a430 a744 a13 a29 a127 a130 a134 a140 a160 a161 (ugE q bad) a294 a302 a307 (ues q fee neg) a320 a327 a333 a337 a346 a348 a350 a375 a531 a749
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuN (z:=q) a10 a19 a29 a127 a130 a134 a160 a161 (ugB q bad) a294 a298 a302 (uer q fee pos) (ubz q pos) a327 a337 a347 a348 a350 a375 a430
  ·exact uBuO (z:=q) a10 a19 a29 a127 a130 a134 a140 a160 (ugB q bad) a293 a294 a298 a302 (ues q fee neg) a327 a333 a337 a347 a348 a350 a375 a430
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrv (z:=q) (atom4822 q badx23) (atom4824 q bad75) (LF6047 q (by simpa only [q,shift76] using prices)) (ulDWide q b.n3 badx23) (LF5229 q (by simpa only [q,shift76] using spprices)) a115 (useAtom78x5156 q bad75 b.n3) a9 a18 a20 a29 a118 a122 a127 a130 a160 a161 (uhRWide q b.n3 badx6) a293 a294 a298 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a348 a349 a375 a531 a1128 a1087 a1099 a1111
  ·exact uBrw (z:=q) a347 (guard77x9640 q gate.nqFour76) (atom4822 q badx23) (atom4824 q bad75) (LF6047 q (by simpa only [q,shift76] using prices)) (ulDWide q b.n3 badx23) (LF5229 q (by simpa only [q,shift76] using spprices)) a18 (useAtom78x5156 q bad75 b.n3) a9 a20 a29 a115 a118 a127 a130 a160 a161 (uhRWide q b.n3 badx6) a293 a294 a298 a300 a302 (ues q fee neg) a320 a331 a337 a341 a346 a348 a349 a375 a531 a1128 a1087
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrx (z:=q) a430 (ui6 q rfl) a13 a29 a127 a130 a134 a160 a161 (ugj q badL) a294 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a346 a348 a350 a375 a531 a744
  ·exact uBry (z:=q) a11 a341 a300 (atom12 q gate.cross3) a349 a13 a29 a127 a130 a134 a140 a160 (ugj q badL) a293 a294 a302 a307 (ues q fee neg) a320 a327 a333 a337 a346 a348 a350 a375 a531 a744
theorem uCYv {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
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
  ·exact uBzB (z:=q) (atom10 q gate.crossFour68) a19 a305 a313 (ugD147 q bad) a125 a133 a327 a973 (atom11 q gate.crossFour73) a29 a115 a117 a118 a126 a160 a161 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a307 (uer q fee pos) a320 (ubz q pos) a337 a348 a349 a350 a375
  ·exact uBzC (z:=q) (atom10 q gate.crossFour68) a19 (ugD147 q bad) (rebate462x79 q (pay78.2 rfl rfl neg)) a160 a973 (atom11 q gate.crossFour73) a29 a115 a117 a125 a126 a133 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 (ues q fee neg) a320 a327 a337 a341 a348 a349 a350 a375
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzD (z:=q) a19 a29 a115 a118 a127 a130 a160 (ugb q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a349 a350 a375
  ·exact uBzE (z:=q) a19 a29 a115 a118 a127 a130 a133 (ugb q bad) a293 a294 a297 a298 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a349 a350 a375
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzF (z:=q) (LF5144 q prices) (LF6050 q prices) (lift78x231204 q prices) (lift78x231207 q prices) a293 a341 (LF6048 q prices) (LF6046 q prices) (LF6206 q prices) (uiN q b.p16) (ug9 q b.p12) (ujf q b.p13) (urv q mv.roof.ldeg) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (LF5141 q prices) (LF5142 q prices) a19 a29 a115 a118 a127 a130 a160 a161 a294 a297 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a346 a348 a349 a350 a375 a532 a658 a744 a760 a1050 (uhm q ⟨ht,bad⟩)
  ·exact uBzG (z:=q) (LF5144 q prices) (lift78x231204 q prices) (boost77x241263 q spprices) (boost77x241264 q spprices) (boost77x241266 q spprices) (atom790115 q bad.1) (uCEi q band) a161 (LF6049 q prices) (LF6050 q prices) (LF6048 q prices) (LF6046 q prices) (LF6206 q prices) (uiy q b.r0) (LF5141 q prices) (LF5142 q prices) a19 a29 a115 a118 a127 a130 a133 a160 a293 a294 a297 a298 a302 a304 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a350 a375 a532 a658 a744 a760 a973 (uhm q ⟨ht,bad⟩)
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
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzH (z:=q) a133 a293 (uiE q gn) a327 (atom180627 q failB) (lift78x231204 q prices) (lift78x231207 q prices) (boost77x241263 q spprices) (boost77x241266 q spprices) (uCEi q band) (BF9003 q geo.tr.2) (BF9062 q band) (BF9066 q band) (gridBand791132 q band) (gridBand791141 q band) (atom2 q bad3) (atom7 q bad7) (uz4 q r.r5) (atom4818 q bad8) (LF6050 q prices) (boost77x173214 q prices) (boost77x173505 q prices) (atom180567 q failB) (atom180591 q failB) (atom180607 q failB) (u2A q geo.tr.1) (LF6046 q prices) (LF6047 q prices) (LF6048 q prices) (LF6049 q prices) (ug9 q b.p12) (ueR q b.p17) (ujf q b.p13) (uiN q b.p16) (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (ufd q r.ha) (ufe q r.sn) (BF9002 q geo.tr.1) (ueh q b.n1) (atom6 q bad6) (uCLZ q prices) (umJ q ln) (LF5143 q prices) (uf5 q r.tn) (LF5141 q prices) a117 (LF5142 q prices) (LF5144 q prices) (uAFG q band) (atom3 q bad4) a17 a29 a115 a118 a125 a126 a160 a161 a285 a294 a295 a296 a306 a307 a312 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a350 a375 a658 a802
   ·exact uBzI (z:=q) (uiE q gn) (atom180627 q failB) (boost77x241263 q spprices) (boost77x241264 q spprices) (boost77x241266 q spprices) (atom180591 q failB) (atom180607 q failB) (lift78x231204 q prices) (lift78x231205 q prices) (lift78x231207 q prices) (LF6046 q prices) (LF6047 q prices) (LF6048 q prices) (LF6049 q prices) (atom4817 q failB) (atom2 q bad3) (atom7 q bad7) (LF6050 q prices) a118 (ueh q b.n1) (atom6 q bad6) (uCLZ q prices) (umJ q ln) (LF5143 q prices) (uf5 q r.tn) (LF5141 q prices) (LF5142 q prices) (LF5144 q prices) a160 (uAFG q band) (atom3 q bad4) a17 a29 a115 a117 a125 a126 a133 a285 a293 a294 a295 a296 a306 a307 a312 (ues q fee neg) a320 a327 a331 a337 a341 a348 a350 a375 a658 a802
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
   ·exact uBzJ (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ueb q band.cap) (udt q b.n3) (useAtom78x5003 q fit.range) (LF5143 q prices) (LF5141 q prices) (uge q lm) (uiE q gn) (atom17 q failB) a9 a43 a115 a118 a125 a130 a133 a160 a161 (ugM q bad) a294 a301 a302 a306 (uer q fee pos) a320 a327 a331 a337 a341 a348 a375 a430 a658 a749
   ·exact uBzK (z:=q) (atom19 q gate.short41b) (ufd q r.ha) (ufe q r.sn) (ulq q jt) (LF6047 q prices) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ueb q band.cap) (udt q b.n3) (useAtom78x5003 q fit.range) (LF5143 q prices) (LF5141 q prices) (uge q lm) (uiE q gn) (atom17 q failB) a9 a43 a115 a118 a125 a130 a133 a160 (ugM q bad) a293 a294 a301 a302 a306 (ues q fee neg) a320 a327 a331 a337 a341 a348 a375 a430 a658 a749
theorem stp32 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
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
 have a445:=give99 q (by simpa only [q,shift76] using prices) rfl
 have a569:=uCJy q (by simpa only [q,shift76] using spprices)
 have a629:=uAft q (by simpa only [q,shift76] using prices)
 have a731:=uAxi q (by simpa only [q,shift76] using prices)
 have a791:=uAyD q (by simpa only [q,shift76] using prices)
 have a845:=uAgM q (by simpa only [q,shift76] using prices)
 have a884:=uAyq q (by simpa only [q,shift76] using prices)
 have a885:=uAgY q (by simpa only [q,shift76] using prices)
 have a966:=uml q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1089:=uATa q band
 have a1090:=u7N q band
 have a1094:=uAew q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrz (z:=q) a137 a149 a341 a8 a19 a115 a118 a127 a130 a136 (ugS q bad) a293 a294 a300 a302 a307 (uer q fee pos) a320 a331 a337 a346 a350 a445 a629 a884
  ·exact uBr0 (z:=q) a19 a115 a118 a127 a130 a134 (ugS q bad) a264 a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a350 a629 a884
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr2 (z:=q) (atom18 q gate.short63) (BF9027 q band) a9 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a139 a149 (uf9 q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a330 a331 a346 a348 a349 a445 a731 a845 a1090 a966 a1011
  ·exact uBr3 (z:=q) (atom11 q gate.crossFour73) (uCIe q (by simpa only [q,shift76] using prices)) (atom18 q gate.short63) (BF8005 q band) a9 a20 a115 a118 a127 a130 a134 a136 (uf9 q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a445 a731 a845 a1090
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr4 (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a134 a136 a149 a294 a300 a302 a307 (uer q fee pos) a320 a327 a337 a348 a350 a629 a791 a845
  ·exact uBr5 (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a134 a264 a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a629 a791
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr6 (z:=q) a8 a293 a337 (LF6026 q (by simpa only [q,shift76] using prices)) (u4S q band) a347 (u2A q geo.tr.1) (uCFf q band) (BF9025 q band) a9 a19 a20 a115 a118 a122 a127 a129 a130 a134 a136 a137 a139 a149 (ugA q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a330 a331 a346 a348 a349 a445 a629 a731 a845 a884 a1089 a966 a1011
  ·exact uBr7 (z:=q) a136 a137 a149 (boost77x241030 q (by simpa only [q,shift76] using prices)) (LF6026 q (by simpa only [q,shift76] using prices)) (u4S q band) a347 (guard77x9642 q gate.cross22) (BF9027 q band) a9 a19 a20 a115 a118 a127 a130 a134 (ugA q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a445 a629 a731 a845 a884 a1089
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr8 (z:=q) a791 (atom140972 q gate.crossRear9) (BF9027 q band) a12 a137 a149 (ui6 q rfl) a293 a731 a1090 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a136 (ugL q bad) a294 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a349 a845 a884
  ·exact uBr9 (z:=q) a791 (atom140972 q gate.crossRear9) (BF9027 q band) a12 a136 a845 (ui6 q rfl) a1090 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a134 (ugL q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a349 a731 a884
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
  ·exact uBsF (z:=q) (BF8001 q band) (BF9002 q geo.tr.1) a293 a337 (BF9051 q band) a347 (guard77x9640 q gate.nqFour76) a8 a19 a115 a118 a122 a127 a130 a134 a136 a137 a139 a149 (ugC q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a330 a331 a346 a348 a350 a445 a629 a731 a845 a884 a1094 a966 a1011
  ·exact uBsG (z:=q) (u4S q band) (guard77x9642 q gate.cross22) (BF9002 q geo.tr.1) (BF9025 q band) (BF9051 q band) a347 (guard77x9640 q gate.nqFour76) a8 a19 a115 a118 a127 a130 a134 (ugC q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a346 a348 a350 a445 a629 a731 a845 a884 a1094
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsH (z:=q) a13 a127 a130 a134 a136 a137 a149 (ugE q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a348 a629 a731 a791 a885
  ·exact uBsI (z:=q) a12 a13 a130 a140 (ugE q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a333 a337 a341 a348 a349 a731 a791 a884
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuQ (z:=q) a10 a19 a127 a130 a134 a136 a137 a149 (ugB q bad) a294 a300 a302 a307 (uer q fee pos) (ubz q pos) a327 a347 a348 a350 a629 a731
  ·exact uBuR (z:=q) a10 a19 a127 a130 a136 a139 a140 (ugB q bad) a293 a294 a300 a302 a307 (ues q fee neg) a327 a333 a337 a347 a348 a350 a629 a731
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsJ (z:=q) (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) a8 a9 a347 (LF6184 q (by simpa only [q,shift76] using prices)) a136 a298 a307 a349 (LF5230 q (by simpa only [q,shift76] using spprices)) (useAtom78x5156 q bad75 b.n3) a19 a350 a1089 a20 a115 a118 a127 a130 a137 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) a293 a294 a300 a302 (uer q fee pos) a320 a331 a337 a341 a348 a569 a731
  ·exact uBsK (z:=q) a347 (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) (LF6184 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (LF6167 q (by simpa only [q,shift76] using prices)) a130 a298 a307 (LF5230 q (by simpa only [q,shift76] using spprices)) (useAtom78x5156 q bad75 b.n3) a19 a350 a1089 a20 a115 a118 a127 a134 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) a293 a294 a300 a302 (ues q fee neg) a320 a327 a331 a337 a341 a348 a349 a569 a731
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsL (z:=q) (lift78x231901 q (by simpa only [q,shift76] using prices)) a122 a140 a293 a337 a341 (LF6183 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (BF9026 q band) (BF9051 q band) (BF9061 q band) (umf q badR) a298 a330 (atom11130 q gate.crossEven73x77) a1011 (u2A q geo.tr.1) (uCFG q band) (BF8004 q geo.tr.2) (BF8008 q band) (stairPrice77x32 q band) a115 a118 (LF6132 q (by simpa only [q,shift76] using prices)) a845 a884 a331 a349 a350 a1090 a12 a13 a127 a130 a134 a136 a137 a149 (ugj q badL) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a348 a731 a791 a885
  ·exact uBsM (z:=q) a115 (LF6167 q (by simpa only [q,shift76] using prices)) (boost77x241107 q (by simpa only [q,shift76] using spprices)) (lift78x231901 q (by simpa only [q,mul_zero,add_zero] using prices)) (twinPrice77 q band) a331 (LF6184 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (BF9026 q band) (BF9051 q band) (BF9061 q band) a118 a122 a298 a330 (LF6183 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (uAAn q geo.tr.2) a1011 (u2A q geo.tr.1) (uCFG q band) (BF8008 q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (stairPrice77x32 q band) (LF6132 q (by simpa only [q,shift76] using prices)) a349 a845 a884 a136 a127 a134 a137 a149 a350 a1090 a12 a13 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a333 a337 a341 a348 a731 a791 a885
theorem movp32 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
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
  ·exact uBzL (z:=q) a349 (LF6132 q prices) (LF6183 q prices) (LF6184 q prices) a10 a293 (LF6026 q prices) a884 a974 (BF9027 q band) (atom11 q gate.crossFour73) a115 a117 a125 a126 a133 a136 a149 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a305 a307 a313 (uer q fee pos) a320 a327 a337 a341 a348 a350 a792 a885
  ·exact uBzM (z:=q) (uADr q r.r1) (uz4 q r.r5) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFf q band) a130 a136 a137 a149 a349 (uhS q b.p13) (LF6183 q prices) a10 (LF6132 q prices) (LF6184 q prices) (LF6026 q prices) a138 a974 a997 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9025 q band) (atom11 q gate.crossFour73) a35 a115 a117 a125 a126 a133 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 (ues q fee neg) a320 a327 a337 a341 a348 a350 a792 a885
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzN (z:=q) (LF6026 q prices) a8 a19 a115 a118 a127 a130 (ugb q bad) a293 a294 a297 a298 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a346 a349 a350 a446 a884
  ·exact uBzO (z:=q) a19 a115 a118 a127 a130 a133 (ugb q bad) a293 a294 a298 a302 a304 a307 (ues q fee neg) a320 a327 a337 a341 a349 a350 a731 a884
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzP (z:=q) (ui6 q ht) (boost77x156116 q prices) (boost77x173112 q prices) a10 a19 a115 a118 a127 a130 a136 a137 a149 a284 a293 a294 a297 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a346 a348 a349 a350 a410 a446 a482 a629 a705 a731 a791 a817 a845 a884 a939 a974 a975 a976 (uhm q ⟨ht,bad⟩)
  ·exact uBzQ (z:=q) (uiy q b.r0) (ui6 q ht) (uqA q b.hz) (LF6183 q prices) (LF6184 q prices) (guard77x9640 q gate.nqFour76) (boost77x156116 q prices) (boost77x159302 q prices) (BF8006 q band) a8 a10 a19 a115 a118 a122 a127 a130 a133 a136 a138 a149 a284 a293 a294 a297 a298 a302 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a350 a410 a446 a482 a629 a705 a731 a791 a817 a845 a884 a939 a974 a975 a976 a997 (uhm q ⟨ht,bad⟩)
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
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzR (z:=q) (umJ q ln) (boost77x156116 q prices) (boost77x159302 q prices) (boost77x173112 q prices) (rectPrice77 q band) (uz4 q r.r5) (uk5 q r.r7) (atom4817 q failB) (atom4819 q bad9) (atom4821 q bad11) (LF6261 q prices) (guard77x9640 q gate.nqFour76) (boost77x20871 q prices) (atom180567 q failB) (u4S q band) (usA q geo.tr.2) (u2A q geo.tr.1) (BF9051 q band) (step77x32 q band) (contour77 q band) a341 a117 (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (ufd q r.ha) (ufe q r.sn) (ueo q b.p11) (atom12 q gate.cross3) (unh q r.bn) (BF9002 q geo.tr.1) (BF9014 q band) (BF9026 q band) (atom11 q gate.crossFour73) (LF5145 q prices) (atom19 q gate.short41b) (ujr q hoff) (ug5 q rfl) (uAgM q prices) (LF5146 q prices) (LF5147 q prices) (BF8001 q band) (BF8002 q band) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) a9 a10 a17 a43 a115 a118 a125 a126 a130 a133 a136 a137 a149 a285 a293 a294 a295 a296 a301 a302 a306 a307 a312 (uer q fee pos) a320 (ubz q pos) a327 a331 a337 a348 a350 a410 a482 a705 a817 a939 a974
   ·exact uBzS (z:=q) (boost77x241147 q spprices) (boost77x241269 q spprices) (uz4 q r.r5) (umJ q ln) (atom4821 q bad11) (guard77x9640 q gate.nqFour76) (boost77x156116 q prices) (boost77x159302 q prices) (boost77x173112 q prices) (u4S q band) (step77x32 q band) (contour77 q band) (refund78 q (pay78.1.1.1 rfl rfl) neg) (atom4817 q failB) a149 (LF6261 q prices) (ug9 q b.p12) (uk5 q r.r7) (uADr q mv.roof.lphi) a137 (uiE q gn) (atom4819 q bad9) (uiN q b.p16) (uhS q b.p13) (ufd q r.ha) (ufe q r.sn) (atom12 q gate.cross3) (uiy q b.r0) (uATc q geo.tr.2) (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9014 q band) (BF9026 q band) (atom11 q gate.crossFour73) (LF5145 q prices) (LF5147 q prices) (atom19 q gate.short41b) (ujr q hoff) (ug5 q rfl) (uAgM q prices) (LF5146 q prices) (BF8001 q band) (BF8002 q band) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) a9 a10 a17 a43 a115 a117 a118 a125 a126 a130 a133 a136 a285 a293 a294 a295 a296 a301 a302 a306 a307 a312 (ues q fee neg) a320 a327 a331 a337 a341 a348 a350 a410 a482 a705 a817 a939 a974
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
   ·exact uBzT (z:=q) (ueR q b.p17) (LF6132 q prices) (LF6184 q prices) (guard77x9640 q gate.nqFour76) (boost77x156116 q prices) (uwt q band) (atom11 q gate.crossFour73) (ue8 q r.r3) a133 (ufd q r.ha) (ufe q r.sn) a327 (useAtom78x5003 q fit.range) (LF5146 q prices) (ug3 q jn) a8 a17 a19 a115 a118 a125 a126 a136 a137 a149 (ugM q bad) a285 a294 a299 a302 a303 a307 a312 (uer q fee pos) a320 (ubz q pos) a331 a348 a482 a629 a845 a885
   ·exact uBzU (z:=q) (ueR q b.p17) a136 (LF6132 q prices) (LF6184 q prices) (guard77x9640 q gate.nqFour76) (boost77x156116 q prices) (uwt q band) (atom11 q gate.crossFour73) (ue8 q r.r3) (ufd q r.ha) (ufe q r.sn) a845 (useAtom78x5003 q fit.range) (LF5146 q prices) (ug3 q jn) a8 a17 a19 a115 a118 a125 a126 a133 (ugM q bad) a285 a293 a294 a299 a302 a303 a307 a312 (ues q fee neg) a320 a327 a331 a337 a341 a348 a410 a482 a629 a885
theorem stp512 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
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
 have a478:=uCIu q (by simpa only [q,shift76] using prices) rfl
 have a528:=uAwk q (by simpa only [q,shift76] using prices)
 have a554:=uCJm q (by simpa only [q,shift76] using prices) rfl
 have a612:=uAw1 q (by simpa only [q,shift76] using prices)
 have a745:=uCLT q (by simpa only [q,shift76] using prices)
 have a874:=uAym q (by simpa only [q,shift76] using prices)
 have a943:=uAUA q (by simpa only [q,shift76] using prices)
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1099:=uvs q geo.tr.1
 have a1111:=u0M q geo.tr.2
 have a1129:=uAey q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsO (z:=q) a307 a341 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) a10 a19 a30 a115 a118 a127 a130 a174 a175 (ugS q bad) a294 a298 a302 (uer q fee pos) a320 a331 a337 a346 a348 a350 a554 a943
  ·exact uBsP (z:=q) a307 a341 a10 a19 a30 a115 a118 a127 a130 a134 a174 a175 (ugS q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a346 a348 a350 a554 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsQ (z:=q) a18 a298 a341 (LF6006 q (by simpa only [q,shift76] using prices)) a9 a20 a30 a118 a130 a174 a175 (uf9 q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a330 a337 a346 a348 a349 a478 a528 a943 a1129 a1099 a1011
  ·exact uBsR (z:=q) a18 a298 a341 (LF6006 q (by simpa only [q,shift76] using prices)) a293 a9 a20 a30 a115 a118 a127 a130 a134 a174 a175 (uf9 q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a346 a348 a349 a478 a528 a612 a943 a1129
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsS (z:=q) a13 (atom34 q bad) a115 a118 a127 a174 a175 a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a745 a943
  ·exact uBsT (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a134 a174 a175 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a745 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsU (z:=q) (boost77x173647 q (by simpa only [q,shift76] using prices)) a347 (guard77x9640 q gate.nqFour76) (BF9046 q band) a20 a30 (LF6006 q (by simpa only [q,shift76] using prices)) (uCFL q band) a330 a130 a1010 a1011 a307 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) a9 a18 a115 a118 a127 a174 a175 (ugA q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a346 a348 a528 a554 a943
  ·exact uBsV (z:=q) (boost77x173647 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9642 q gate.cross22) a347 (guard77x9640 q gate.nqFour76) a20 (LF6006 q (by simpa only [q,shift76] using prices)) a293 a30 a1129 a307 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) a9 a18 a115 a118 a127 a130 a134 a174 a175 (ugA q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a346 a348 a528 a554 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsW (z:=q) a130 a330 a1010 a1011 (split145014 q gate.cross145014) a745 (atom140972 q gate.crossRear9) a298 a349 (LF6006 q (by simpa only [q,shift76] using prices)) a30 a293 a1129 (atom12 q gate.cross3) (atom11 q gate.crossFour73) a13 a115 a118 a127 a174 a175 (ugL q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a528 a943
  ·exact uBsX (z:=q) (boost77x241109 q (by simpa only [q,shift76] using spprices)) a745 (atom140972 q gate.crossRear9) a298 a349 (LF6006 q (by simpa only [q,shift76] using prices)) a30 a293 a1129 (atom12 q gate.cross3) (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a134 a174 a175 (ugL q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a528 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsZ (z:=q) a13 a115 a118 a127 a174 a175 (ugK q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a745 a943
  ·exact uBsa (z:=q) (atom12 q gate.cross3) a13 a115 a118 a127 a130 a134 a174 a175 (ugK q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a745 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsb (z:=q) a30 (atom11130 q gate.crossEven73x77) (boost77x173647 q (by simpa only [q,shift76] using prices)) (uATb q band) a13 a115 a118 a127 a174 a175 (ugJ q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a745 a943
  ·exact uBsc (z:=q) a30 a293 (boost77x173647 q (by simpa only [q,shift76] using prices)) (uATb q band) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a13 a115 a118 a127 a130 a134 a174 a175 (ugJ q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a745 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsd (z:=q) a300 (boost77x173647 q (by simpa only [q,shift76] using prices)) a1011 a19 (ug9 q b.p12) a330 (ujf q b.p13) (guard77x9642 q gate.cross22) (BF9002 q geo.tr.1) a347 (LF6006 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) a341 a130 a293 a1129 a20 a307 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) a9 a18 a30 a115 a118 a127 a174 a175 (ugC q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a346 a348 a528 a554 a943
  ·exact uBse (z:=q) (boost77x241031 q (by simpa only [q,shift76] using prices)) a300 a347 (LF6006 q (by simpa only [q,shift76] using prices)) (guard77x9642 q gate.cross22) (boost77x173647 q (by simpa only [q,mul_zero,add_zero] using prices)) a293 a1129 a20 a307 a341 a9 a18 a30 a115 a118 a127 a130 a134 a174 a175 (ugC q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a346 a348 a528 a554 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsf (z:=q) a13 a127 a130 a134 a174 a175 (ugE q bad) a294 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a348 a350 a528 a745 a874 a943
  ·exact uBsg (z:=q) a13 a127 a130 a134 a140 a174 a175 (ugE q bad) a294 a302 a307 (ues q fee neg) a320 a327 a333 a337 a348 a350 a528 a745 a874 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuS (z:=q) a10 a19 a30 a127 a130 a134 a174 a175 (ugB q bad) a294 a302 (uer q fee pos) (ubz q pos) a327 a337 a347 a348 a349 a350 a528 a943
  ·exact uBuT (z:=q) a10 a19 a30 a127 a130 a134 a140 a174 a175 (ugB q bad) a294 a302 (ues q fee neg) a327 a333 a337 a347 a348 a349 a350 a528 a943
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsh (z:=q) a127 a134 a327 (atom4822 q badx23) (atom4824 q bad75) a298 (LF6006 q (by simpa only [q,shift76] using prices)) (ulDWide q b.n3 badx23) a307 (LF5231 q (by simpa only [q,shift76] using spprices)) (useAtom78x5156 q bad75 b.n3) a9 a18 a20 a30 a118 a130 a174 a175 (uhRWide q b.n3 badx6) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a330 a337 a341 a346 a348 a349 a478 a528 a554 a943 a1129 a1010 a1111
  ·exact uBsi (z:=q) a347 (atom4822 q badx23) (atom4824 q bad75) (LF6006 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) a18 (useAtom78x5156 q bad75 b.n3) (LF5231 q (by simpa only [q,shift76] using spprices)) (ulDWide q b.n3 badx23) a9 a20 a30 a115 a118 a127 a130 a174 a175 (uhRWide q b.n3 badx6) a293 a294 a300 a302 (ues q fee neg) a320 a331 a337 a341 a346 a348 a349 a478 a528 a612 a943 a1129
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsk (z:=q) a300 a331 a13 a30 a127 a130 a134 a174 a175 (ugj q badL) a294 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a348 a528 a745 a874 a943
  ·exact uBsl (z:=q) a11 (atom12 q gate.cross3) a300 a341 a350 a13 a30 a127 a130 a134 a140 a174 a175 (ugj q badL) a294 a302 a307 (ues q fee neg) a320 a327 a333 a337 a348 a528 a745 a874 a943
theorem uCYw {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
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
  ·exact uBzV (z:=q) a125 a331 a350 (boost77x241054 q prices) (LF6006 q prices) (LF6241 q prices) a293 a30 a1062 (atom11 q gate.crossFour73) a115 a117 a118 a126 a174 a175 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a307 (uer q fee pos) a320 (ubz q pos) a337 a341 a348 a349 a874 a943
  ·exact uBzW (z:=q) (ugD78a q mv.dn mv.tn bad) (guard77x9640 q gate.nqFour76) (LF6006 q prices) (LF6241 q prices) a293 a1062 (atom11 q gate.crossFour73) a30 a115 a117 a125 a126 a133 a174 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a305 a307 a313 (ues q fee neg) a320 a327 a337 a341 a348 a349 a874 a943
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzX (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugb q bad) a294 a297 a298 a307 (uer q fee pos) a320 a331 a337 a341 a346 a349 a350 a943
  ·exact uBzY (z:=q) a19 a30 a115 a118 a127 a130 a133 a174 (ugb q bad) a294 a297 a298 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a349 a350 a943
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzZ (z:=q) (LF6006 q prices) (LF6191 q prices) (LF6192 q prices) (LF5148 q prices) a19 a30 a114 a115 a118 a122 a127 a130 a174 a175 a294 a297 a298 a302 (uer q fee pos) a320 (ubz q pos) a330 a331 a332 a337 a346 a348 a349 a350 a380 a467 a528 a612 a656 a803 a874 a943 a1062 a1001 (utf q ⟨ht,bad⟩)
  ·exact uBza (z:=q) (LF6006 q prices) (LF6231 q prices) (LF6191 q prices) (LF6192 q prices) (uiy q b.r0) a297 a346 (LF5148 q prices) (LF5149 q prices) a19 a30 a115 a118 a122 a127 a130 a133 a138 a174 a175 a293 a294 a298 a302 a304 (ues q fee neg) a320 a327 a332 a337 a341 a348 a349 a350 a380 a467 a528 a612 a656 a803 a874 a943 a1062 a1010 a994 (utf q ⟨ht,bad⟩)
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
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzb (z:=q) (atom4818 q bad8) (atom180567 q failB) (atom180591 q failB) (atom180607 q failB) (lift20x245618 q prices) (payJC414350 q prices) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (BF9002 q geo.tr.1) (atom2 q bad3) (uf5 q r.tn) (umJ q ln) (atom4817 q failB) (LF6006 q prices) (LF6191 q prices) (LF6230 q prices) (LF6231 q prices) (ueh q b.n1) (LF5150 q prices) (atom7 q bad7) (LF5148 q prices) (atom3 q bad4) (atom6 q bad6) a17 a30 a115 a117 a118 a125 a126 a174 a175 a285 a294 a295 a296 a303 a306 a312 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a350 a380 a467 a656 a803 a943 a1062
   ·exact uBzc (z:=q) (atom4818 q bad8) (atom180567 q failB) (atom180591 q failB) (atom180607 q failB) (payJC414350 q prices) (lift20x245616 q prices) (lift20x245618 q prices) (atom2 q bad3) (uf5 q r.tn) (umJ q ln) (atom4817 q failB) (BF8051 q band) (LF6006 q prices) (LF6191 q prices) (uej q band.cc) (LF6230 q prices) (LF6231 q prices) (uAwk q prices) (ueC q b.p14) (ueh q b.n1) (LF5150 q prices) (atom7 q bad7) (LF5149 q prices) (LF5148 q prices) (atom3 q bad4) (atom6 q bad6) a17 a30 a115 a117 a118 a125 a126 a133 a174 a175 a285 a294 a295 a296 a303 a306 a312 (ues q fee neg) a320 a327 a331 a337 a348 a350 a380 a467 a656 a803 a943 a1062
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
   ·exact uBzd (z:=q) (ue8 q r.r3) (uf5 q r.tn) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (ueC q b.p14) (useAtom78x5003 q fit.range) a10 a17 a19 a30 a115 a118 a125 a126 a133 a174 a175 (ugM q bad) a285 a294 a299 a302 a303 a312 (uer q fee pos) a320 a327 a331 a337 a348 a350 a555 a656 a943
   ·exact uBze (z:=q) (ue8 q r.r3) (uf5 q r.tn) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (ueC q b.p14) (useAtom78x5003 q fit.range) a10 a17 a19 a30 a115 a118 a125 a126 a133 a174 a175 (ugM q bad) a285 a294 a299 a302 a303 a312 (ues q fee neg) a320 a327 a331 a337 a348 a350 a555 a656 a943
theorem stp64 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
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
 have a385:=give39 q (by simpa only [q,shift76] using prices)
 have a401:=give55 q (by simpa only [q,shift76] using prices)
 have a424:=give78 q (by simpa only [q,shift76] using prices)
 have a476:=uCIs q (by simpa only [q,shift76] using prices) rfl
 have a559:=uCJp q (by simpa only [q,shift76] using prices) rfl
 have a566:=uCJv q (by simpa only [q,shift76] using prices) rfl
 have a707:=uAxc q (by simpa only [q,shift76] using prices)
 have a751:=uCLX q (by simpa only [q,shift76] using prices)
 have a843:=uAgL q (by simpa only [q,shift76] using prices)
 have a872:=uAgU q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsm (z:=q) a65 a337 a348 (lift78x231902 q (by simpa only [q,shift76] using prices)) a130 (uiN q b.p16) a347 (LF6029 q (by simpa only [q,shift76] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) a19 a115 a118 a127 a143 a144 a159 (ugS q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a341 a350 a385 a707
  ·exact uBsn (z:=q) a348 (lift78x231902 q (by simpa only [q,shift76] using prices)) a143 a144 a159 a347 a843 (LF6029 q (by simpa only [q,shift76] using prices)) (uCFM q band) (BF8022 q band) a19 a65 a115 a118 a127 a130 a134 (ugS q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a350 a385 a707
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBso (z:=q) a130 (atom18 q gate.short63) a293 a337 a347 (uf5 q le_rfl) (LF6029 q (by simpa only [q,shift76] using prices)) a401 (BF9015 q band) (BF9016 q band) a9 a65 a115 a118 a127 a143 a144 a159 (uf9 q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a346 a348 a349 a559 a566
  ·exact uBsp (z:=q) (atom18 q gate.short63) a347 (uf5 q le_rfl) (LF6029 q (by simpa only [q,shift76] using prices)) a401 (BF9015 q band) (BF9016 q band) a9 a65 a115 a118 a127 a130 a134 (uf9 q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a559 a566
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsq (z:=q) a13 (atom34 q bad) a115 a118 a127 a143 a144 a159 a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a341 a348 a350 a751 a843
  ·exact uBsr (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a134 a143 a144 a159 a294 a300 a302 a307 (ues q fee neg) a320 a327 a341 a348 a350 a751 a843
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBss (z:=q) (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) (lift78x231902 q (by simpa only [q,shift76] using prices)) (BF9002 q geo.tr.1) (stairPrice77 q band) (guard77x9642 q gate.cross22) a348 (guard77x9640 q gate.nqFour76) (rate78i6x186282 q prices) a130 a19 a337 a347 a350 a843 (LF6029 q (by simpa only [q,shift76] using prices)) a341 (BF9015 q band) (BF9016 q band) a9 a20 a65 a115 a118 a127 a143 a144 a159 (ugA q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a346 a476 a566 a707
  ·exact uBst (z:=q) a401 (lift78x231902 q (by simpa only [q,shift76] using prices)) (BF9005 q band) (guard77x9642 q gate.cross22) a348 (guard77x9640 q gate.nqFour76) (rate78i6x186282 q prices) a19 a347 a350 a843 (LF6029 q (by simpa only [q,shift76] using prices)) a143 a144 a159 (BF9015 q band) (BF9016 q band) a9 a20 a65 a115 a118 a127 a130 a134 (ugA q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a346 a476 a566 a707
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsv (z:=q) a349 a751 (rate78i6x186282 q (by simpa only [q,shift76] using prices)) (BF8022 q band) (octPrice77 q band) a293 a341 (BF9005 q band) (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) a130 a337 (uf5 q le_rfl) (LF6029 q (by simpa only [q,shift76] using prices)) a12 a65 (atom11 q gate.crossFour73) a13 a115 a118 a127 a143 a144 a159 (ugL q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a348 a401 a707 a843
  ·exact uBsw (z:=q) (atom140972 q gate.crossRear9) a349 a751 (uCFM q band) (BF8022 q band) a843 (uf5 q le_rfl) (LF6029 q (by simpa only [q,shift76] using prices)) a12 (atom11 q gate.crossFour73) a13 a65 a115 a118 a127 a130 a134 (ugL q bad) a293 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a401 a707
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsx (z:=q) a349 (boost77x241032 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a13 a115 a118 a127 a143 a144 a159 (ugK q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a341 a348 a350 a751 a843
  ·exact uBsy (z:=q) a349 (boost77x241032 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a13 a115 a118 a127 a130 a134 a143 a144 a159 (ugK q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a341 a348 a350 a751 a843
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsz (z:=q) (lift78x231902 q (by simpa only [q,shift76] using prices)) (boost77x241032 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (rate78i8x148828 q (by simpa only [q,mul_zero,add_zero] using prices)) a12 (uiN q b.p16) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8043 q gate.crossEven75) a13 a115 a118 a130 a143 a144 a159 (ugJ q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a341 a348 a350 a751 a843
  ·exact uBs0 (z:=q) a65 (atom11130 q gate.crossEven73x77) (payJC460252 q (by simpa only [q,shift76] using prices)) a12 a293 a337 (BF8043 q gate.crossEven75) a13 a115 a118 a127 a130 a134 a143 a144 a159 (ugJ q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a341 a348 a350 a751 a843
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs1 (z:=q) (atom18 q gate.short63) a293 a337 (rate78i6x186282 q (by simpa only [q,shift76] using prices)) (lift78x231902 q (by simpa only [q,shift76] using prices)) (quadPrice76 q band) (octPrice77 q band) a134 (guard77x9642 q gate.cross22) (payJ335304 q (by simpa only [q,shift76] using prices)) (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) a385 (guard77x9640 q gate.nqFour76) (BF9002 q geo.tr.1) a130 a20 a347 a843 (LF6029 q (by simpa only [q,shift76] using prices)) a707 a341 (BF9015 q band) (BF9016 q band) a9 a10 a19 a65 a115 a118 a127 a143 a144 a159 (ugC q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a346 a348 a476
  ·exact uBs2 (z:=q) (atom18 q gate.short63) (uiN q b.p16) (boost77x241230 q (by simpa only [q,shift76] using spprices)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9005 q band) (quadPrice76 q band) (octPrice77 q band) (lift78x231902 q (by simpa only [q,mul_zero,add_zero] using prices)) (rate78i6x186282 q prices) a144 a385 (guard77x9640 q gate.nqFour76) (stairPrice77 q band) a143 a20 a347 (LF6029 q (by simpa only [q,shift76] using prices)) a707 a159 (BF9015 q band) (BF9016 q band) a9 a10 a19 a65 a115 a118 a127 a130 a134 (ugC q bad) a293 a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a346 a348 a476 a843
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs3 (z:=q) a9 (atom11 q gate.crossFour73) a65 a127 a130 a134 a143 a144 a159 (ugE q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a327 a348 a349 a751 a843
  ·exact uBs4 (z:=q) a9 (atom11 q gate.crossFour73) a65 a130 a140 a143 (ugE q bad) a293 a294 a300 a302 (ues q fee neg) a320 a327 a333 a337 a348 a349 a751 a843 a872
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuU (z:=q) a10 a19 a65 a127 a130 a134 a143 a144 a159 (ugB q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a327 a350 a424 a751 a843
  ·exact uBuV (z:=q) a10 a19 a65 a127 a130 a139 a140 a143 (ugB q bad) a293 a294 a300 a302 (ues q fee neg) a327 a333 a337 a347 a350 a424 a751 a843
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs6 (z:=q) a347 (atom4822 q badx23) (LF6029 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (ulDWide q b.n3 badx23) a349 (useAtom78x5156 q bad75 b.n3) (LF5232 q (by simpa only [q,shift76] using spprices)) a9 a20 a65 a115 a118 a127 a143 a144 a159 (uhRWide q b.n3 badx6) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a346 a348 a401 a566 a843
  ·exact uBs7 (z:=q) a424 (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) (atom18 q gate.short63) a347 (LF6029 q (by simpa only [q,shift76] using prices)) (BF9005 q band) a349 (LF5232 q (by simpa only [q,shift76] using spprices)) (ulDWide q b.n3 badx23) (useAtom78x5156 q bad75 b.n3) a9 a20 a65 a115 a118 a127 a130 (uhRWide q b.n3 badx6) a293 a294 a300 a302 (ues q fee neg) a320 a331 a337 a341 a346 a348 a401 a566 a843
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
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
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
  ·exact uBzf (z:=q) (uz4 q r.r5) a130 (ujf q b.p13) (uiN q b.p16) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) a118 a293 a331 a337 a341 (LF6029 q prices) (guard77x9640 q gate.nqFour76) (quadPrice76 q band) a305 a313 (LF5151 q prices) a9 (atom11 q gate.crossFour73) a65 a115 a117 a125 a126 a133 a143 a144 a159 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a348 a349 a872
  ·exact uBzg (z:=q) a159 (udt q b.n3) (LF6029 q prices) (uCFM q band) (BF8022 q band) a341 (LF5151 q prices) a9 (atom11 q gate.crossFour73) a65 a115 a117 a125 a126 a133 a143 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 (ues q fee neg) a320 a327 a337 a348 a349 a872
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzh (z:=q) a293 a337 (uqA q b.hz) (LF6029 q prices) (udt q b.n3) (LF5152 q prices) a19 a65 a115 a118 a127 a130 a143 a144 a159 (ugb q bad) a294 a298 a302 a307 (uer q fee pos) a320 a331 a349 a707 a872
  ·exact uBzi (z:=q) a341 (uqA q b.hz) (LF6029 q prices) (uiy q b.r0) (udt q b.n3) (LF5152 q prices) a19 a65 a115 a118 a127 a130 a133 a143 (ugb q bad) a293 a294 a298 a302 a304 a307 (ues q fee neg) a320 a327 a337 a349 a707 a872
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzj (z:=q) (ug9 q b.p12) (uoP q b.r1) (uiN q b.p16) (rate78i6x186282 q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using prices)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (stairPrice77 q band) (udt q b.n3) (uqA q b.hz) (LF6029 q prices) (BF9015 q band) (BF9016 q band) a872 (LF5153 q prices) a144 a298 (LF5151 q prices) (LF5154 q prices) a65 a115 a118 a127 a130 a143 a159 a294 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a349 a633 a646 a707 a843 (utf q ⟨ht,bad⟩)
  ·exact uBzk (z:=q) (udt q b.n3) (uCLw q prices) (uCLX q prices) (uqA q b.hz) (LF6029 q prices) (BF9015 q band) (BF9016 q band) (uiy q b.r0) a872 (LF5153 q prices) a298 (LF5151 q prices) (LF5154 q prices) a65 a115 a118 a127 a130 a133 a293 a294 a302 a304 a307 (ues q fee neg) a320 a327 a337 a341 a348 a349 a633 a646 a707 a843 (utf q ⟨ht,bad⟩)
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
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzl (z:=q) (boost77x173779 q prices) (atom180567 q failB) (atom180591 q failB) (lift78x231902 q prices) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (stairPrice77 q band) (octPrice77 q band) (BF9002 q geo.tr.1) a293 (ugu q r.ht) a337 a341 (atom4818 q bad8) (atom4821 q bad11) (LF6029 q prices) (quadPrice76 q band) (atom4817 q failB) a133 a327 a126 (udW q r.dn) (udh q b.n0) (ueh q b.n1) (uge q lm) (LF5154 q prices) (LF5153 q prices) (LF5151 q prices) (BF8022 q band) (BF8030 q band) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a65 a115 a117 a118 a125 a143 a144 a159 a285 a295 a296 a306 a307 a311 (uer q fee pos) a320 (ubz q pos) a331 a350 a633 a843 a872
   ·exact uBzm (z:=q) (uADq q r.hb) (ueo q b.p11) (uiy q b.r0) (unh q r.bn) (boost77x241230 q spprices) (boost77x241231 q spprices) (boost77x241232 q spprices) (boost77x241326 q spprices) (atom791719 q failB) (atom792422 q failB) (cash796629 q (pay78.1.1.2 rfl rfl neg)) (stairPrice77 q band) (gridBand791102 q band) (gridBand791105 q band) (rect795009 q band) (cash796639 q (pay78.1.1.2 rfl rfl neg)) (cash796649 q (pay78.1.1.2 rfl rfl neg)) (mid796679 q band) (cash796719 q (pay78.1.1.2 rfl rfl neg)) (ugu q r.ht) (uqA q b.hz) (uCLw q prices) (atom4818 q bad8) (atom4821 q bad11) (LF6029 q prices) (boost77x173281 q prices) (boost77x173779 q prices) (atom180567 q failB) (atom180591 q failB) (BF9005 q band) (octPrice77 q band) (fourGrid78 q band) (atom4817 q failB) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (udh q b.n0) (ueh q b.n1) (LF5154 q prices) (LF5153 q prices) (uge q lm) a118 (udW q r.dn) (LF5151 q prices) (BF8022 q band) (BF8030 q band) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a65 a115 a117 a125 a126 a133 a285 a293 a295 a296 a306 a307 a311 (ues q fee neg) a320 a327 a331 a337 a341 a350 a633 a843 a872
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
   ·exact uBzn (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (uAgL q prices) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) (LF5153 q prices) (ulq q jt) (uge q lm) (uiE q gn) (atom17 q failB) a10 a65 a115 a118 a125 a130 a133 a143 a144 a159 (ugM q bad) a294 a301 a302 a306 a307 (uer q fee pos) a320 a327 a331 a348 a350 a477 a633 a851
   ·exact uBzo (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (uAgL q prices) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) (LF5153 q prices) (uge q lm) (uiE q gn) (atom17 q failB) a10 a65 a115 a118 a125 a127 a130 a133 a143 a144 a159 (ugM q bad) a294 a301 a302 a306 a307 (ues q fee neg) a320 a327 a348 a350 a477 a633 a851
end ProximityPrize.SubmissionBinaryLower.ucl
