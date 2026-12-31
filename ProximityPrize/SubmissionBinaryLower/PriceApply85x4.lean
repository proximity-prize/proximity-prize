import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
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
theorem stf512 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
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
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a215:=uARy q tFee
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
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a500:=uAwc q (by simpa only [q,shift76] using prices)
 have a516:=uAwf q (by simpa only [q,shift76] using prices)
 have a783:=uCLd q (by simpa only [q,shift76] using prices)
 have a837:=uAyY q (by simpa only [q,shift76] using prices)
 have a861:=uAgS q (by simpa only [q,shift76] using prices)
 have a905:=uAyw q (by simpa only [q,shift76] using prices)
 have a994:=uww q geo.tr.2
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1013:=u2A q geo.tr.1
 have a1085:=uAeu q geo.tr.1
 have a1099:=uvs q geo.tr.1
 have a1111:=u0M q geo.tr.2
 have a1112:=uCFr q band
 have a1113:=uCFs q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB30 (z:=q) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) a1010 a130 (uf5 q (le_refl 0)) a330 a1011 a1013 (uCFL q band) a30 a337 (atom8 q gate.cross15) (LF6031 q (by simpa only [q,shift76] using prices)) a19 a115 a118 a127 a174 a175 a215 (ugS q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a350 a500 a861 a905
  ·exact uB31 (z:=q) (boost77x241173 q (by simpa only [q,shift76] using spprices)) a293 (uf5 q (le_refl 0)) (guard77x9642 q gate.cross22) (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (uCFL q band) a30 a337 (atom8 q gate.cross15) (LF6031 q (by simpa only [q,shift76] using prices)) a19 a115 a118 a127 a130 a174 a175 a215 (ugS q bad) a294 a300 a302 a320 a331 a341 a350 a500 a861 a905
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB32 (z:=q) (atom9 q gate.crossPlus73) (uf5 q (le_refl 0)) (uqA q b.hz) (LF6024 q (by simpa only [q,shift76] using prices)) a20 a30 a118 a130 a174 a175 a215 (uf9 q bad) a294 a300 a302 a320 (ubz q pos) a330 a337 a348 a349 a516 a905 a1112 a1099 a1011
  ·exact uB33 (z:=q) a18 (uf5 q le_rfl) (LF6024 q (by simpa only [q,shift76] using prices)) a20 a30 a115 a118 a122 a127 a130 a134 a174 a175 a215 (uf9 q bad) a293 a294 a300 a302 a320 a327 a330 a331 a332 a337 a341 a348 a349 a516 a905 a1085 a1112 a1013 a994
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB34 (z:=q) a30 a337 (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (uATb q band) (atom11130 q gate.crossEven73x77) (BF9003 q geo.tr.2) (atom12 q gate.cross3) a122 a130 a330 a332 a1013 a13 (atom34 q bad) a115 a118 a127 a174 a175 a215 a294 a300 a302 a307 a320 (ubz q pos) a331 a341 a348 a350 a500 a783
  ·exact uB35 (z:=q) a337 (atom11130 q gate.crossEven73x77) (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (uATb q band) (atom12 q gate.cross3) a30 a293 (uCFL q band) a13 (atom34 q bad) a115 a118 a127 a130 a134 a174 a175 a215 a294 a300 a302 a307 a320 a327 a341 a348 a350 a500 a783
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB36 (z:=q) a337 (guard77x9640 q gate.nqFour76) (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (BF9046 q band) (uqA q b.hz) (LF6024 q (by simpa only [q,shift76] using prices)) (LF6031 q (by simpa only [q,shift76] using prices)) (guard77x9642 q gate.cross22) a1011 (uCFL q band) a122 a330 a332 a130 a1013 a20 a30 a115 a118 a127 a174 a175 a215 (ugA q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a500 a861 a905
  ·exact uB37 (z:=q) (atom9 q gate.crossPlus73) a18 a348 (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x241173 q (by simpa only [q,shift76] using spprices)) (BF8051 q band) a337 (uqA q b.hz) (LF6031 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) a175 (LF6024 q (by simpa only [q,shift76] using prices)) a293 a1112 a20 a30 a115 a118 a127 a130 a174 a215 (ugA q bad) a294 a300 a302 a307 a320 a331 a341 a500 a861 a905
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB38 (z:=q) a783 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (uf5 q (le_refl 0)) (LF6024 q (by simpa only [q,shift76] using prices)) a293 a1112 (atom12 q gate.cross3) a349 (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a174 a175 a215 (ugL q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a348 a516 a905
  ·exact uB39 (z:=q) a783 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) a175 (uf5 q (le_refl 0)) (LF6024 q (by simpa only [q,shift76] using prices)) a293 a1112 (atom12 q gate.cross3) a349 (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a130 a174 a215 (ugL q bad) a294 a300 a302 a307 a320 a331 a337 a341 a348 a516 a905
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4A (z:=q) a30 a337 (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (uATb q band) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a330 a130 a1010 a1011 a13 a115 a118 a127 a174 a175 a215 (ugK q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a341 a348 a350 a500 a783
  ·exact uB4B (z:=q) a349 (boost77x241171 q (by simpa only [q,shift76] using spprices)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a905 a293 a30 a1112 a13 a115 a118 a127 a130 a134 a174 a175 a215 (ugK q bad) a294 a300 a302 a307 a320 a327 a341 a348 a350 a500 a783
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4C (z:=q) a130 a134 a327 a349 (boost77x241171 q (by simpa only [q,shift76] using spprices)) a30 a337 (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (BF9046 q band) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a13 a115 a118 a127 a174 a175 a215 (ugJ q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a341 a348 a350 a500 a783
  ·exact uB4D (z:=q) a349 (boost77x241171 q (by simpa only [q,shift76] using spprices)) (atom11130 q gate.crossEven73x77) (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) a30 a293 a331 a905 (uCFL q band) (BF8043 q gate.crossEven75) (atom12 q gate.cross3) a13 a115 a118 a127 a130 a134 a174 a175 a215 (ugJ q bad) a294 a300 a302 a307 a320 a327 a341 a348 a350 a500 a783
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4E (z:=q) a19 a122 a130 a330 a332 (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x241173 q (by simpa only [q,shift76] using spprices)) a1010 a1011 (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) a337 (atom9 q gate.crossPlus73) (uf5 q le_rfl) (LF6031 q (by simpa only [q,shift76] using prices)) a30 a1112 a20 a115 a118 a127 a174 a175 a215 (ugC q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a341 a348 a500 a905
  ·exact uB4F (z:=q) a19 (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x241173 q (by simpa only [q,shift76] using spprices)) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) a337 (atom9 q gate.crossPlus73) (uf5 q le_rfl) (LF6031 q (by simpa only [q,shift76] using prices)) a293 a30 a1112 a20 a115 a118 a127 a130 a174 a175 a215 (ugC q bad) a294 a300 a302 a307 a320 a331 a341 a348 a500 a905
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4G (z:=q) a349 a13 a30 a127 a130 a134 a174 a175 (ugE q bad) a294 a300 a302 (ukz q fee pos) a320 (ubz q pos) a327 a337 a348 a516 a783 a861 a905
  ·exact uB4H (z:=q) a349 a905 a13 a30 a127 a134 a140 a174 a175 a215 (ugE q bad) a294 a300 a302 a320 a327 a333 a337 a348 a350 a516 a783 a837 a861
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBta (z:=q) a349 a19 a30 a127 a130 a134 a174 a175 (ugB q bad) a294 a300 a302 (ukz q fee pos) a320 (ubz q pos) a327 a337 a348 a350 a516 a905
  ·exact uBtb (z:=q) a349 a19 a30 a127 a130 a134 a140 a174 a175 a215 (ugB q bad) a294 a300 a302 a320 a327 a333 a337 a348 a350 a516 a905
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4I (z:=q) a115 a127 a134 a327 (atom4822 q badx23) (atom4824 q bad75) (LF5206 q (by simpa only [q,shift76] using spprices)) (useAtom78x5156 q bad75 b.n3) a18 a20 a30 a118 a130 a174 a175 a215 (uhRWide q b.n3 badx6) a294 a300 a302 a307 a320 (ubz q pos) a330 a337 a341 a348 a349 a516 a905 a1112 a1010 a1111
  ·exact uB4J (z:=q) (uqA q b.hz) (atom4822 q badx23) (atom4824 q bad75) (LF6024 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) a18 (useAtom78x5156 q bad75 b.n3) (LF5206 q (by simpa only [q,shift76] using spprices)) (ulDWide q b.n3 badx23) a20 a30 a115 a118 a127 a130 a174 a215 (uhRWide q b.n3 badx6) a293 a294 a300 a302 a320 a331 a337 a341 a348 a349 a516 a905 a1113
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4K (z:=q) a115 a118 a349 a13 a30 a127 a130 a134 a174 a175 a215 (ugj q badL) a294 a300 a302 a307 a320 (ubz q pos) a327 a337 a348 a516 a783 a905
  ·exact uB4L (z:=q) a349 a13 a30 a127 a134 a140 a174 a175 a215 (ugj q badL) a294 a300 a302 a307 a320 a327 a333 a337 a348 a516 a783 a837 a905
theorem uCYJ {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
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
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a116:=uADq q r.hb
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a215:=uARy q tFee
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
 have a516:=uAwf q prices
 have a680:=uAxR q prices
 have a762:=uAf8 q prices
 have a837:=uAyY q prices
 have a861:=uAgS q prices
 have a905:=uAyw q prices
 have a966:=uml q geo.tr.1
 have a998:=uAvn q band
 have a1009:=uCEj q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuX (z:=q) (uz4 q r.r5) a122 a293 a331 (boost77x241112 q spprices) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9046 q band) a307 (uqA q b.hz) a905 (guard77x9640 q gate.nqFour76) (LF6024 q prices) (LF6141 q prices) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFL q band) (atom11 q gate.crossFour73) (ue8 q r.r3) a130 a330 a332 (urv q mv.roof.ldeg) a966 a10 a19 a30 a115 a116 a126 a174 a175 a215 (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 (ubz q pos) a348 a349 a350 a837 a861
  ·exact uBuY (z:=q) (ugD147 q bad) (boost77x241112 q spprices) (boost77x241113 q spprices) (BF8051 q band) a298 a905 (ugD78a q mv.dn mv.tn bad) (BF9046 q band) (uqA q b.hz) (LF6024 q prices) (guard77x9640 q gate.nqFour76) (ue8 q r.r3) (ud8 q r.r0) a341 (LF6141 q prices) a175 (uhS q b.p13) a130 a966 a998 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) a10 a19 a30 a115 a116 a126 a127 a133 a174 a215 (ugDOld77 q mv.dn mv.tn bad) a293 a301 a302 a305 a313 a320 a327 a348 a349 a350 a837 a861
 ·by_contra! bad
  exact uBuZ (z:=q) a19 a30 a115 a118 a127 a130 a174 a215 (ugb q bad) a294 a298 a302 a307 a320 a331 a341 a349 a350 a861
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBua (z:=q) (uCL5 q prices) (LF6126 q prices) a19 a30 a115 a118 a122 a127 a130 a174 a215 a293 a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a348 a349 a350 a516 a680 a762 a861 a905 a1009 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBub (z:=q) (unh q r.bn) (uCL5 q prices) (LF6126 q prices) (BF8051 q band) a19 a30 a115 a118 a127 a130 a174 a215 a293 a294 a297 a298 a302 a320 a331 a337 a341 a346 a348 a349 a350 a516 a680 a762 a861 a905 a998 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have fine512:=band.fine512 (by decide)
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a215:=uARy q tFee
   have a285:=uft q boost0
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
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a443:=give97 q prices
   have a680:=uAxR q prices
   have a762:=uAf8 q prices
   have a910:=uCL5 q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBuc (z:=q) (atom180567 q failB) (lift78x231906 q prices) (BF9002 q geo.tr.1) (LF6125 q prices) (BF9046 q band) (BF9003 q geo.tr.2) (uz4 q r.r5) (uf5 q r.tn) (atom4817 q failB) (atom4818 q bad8) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (LF6024 q prices) (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (udt q b.n3) (atom3 q bad4) (LF6126 q prices) (uml q geo.tr.1) (uen q r.r4) (un3 q (by have v75:=band.mn;norm_num at v75;exact v75)) (udW q r.dn) (ufd q r.ha) (ufe q r.sn) (uAyw q prices) (uge q lm) (uiE q gn) (atom2 q bad3) (uej q band.cc) (atom7 q bad7) (uAvn q band) (atom6 q bad6) a17 a30 a115 a117 a118 a125 a174 a215 a285 a295 a296 a306 a307 a311 a320 (ubz q pos) a331 a337 a341 a348 a349 a443 a680 a762 a910
   ·exact uBud (z:=q) (atom180567 q failB) (atom180591 q failB) (atom791719 q failB) (atom792419 q failB) (atom792422 q failB) (gridBand791144 q band) (gridBand791147 q band) (lift78x231906 q prices) (BF9041 q band) (uf5 q r.tn) (atom4817 q failB) (atom4818 q bad8) (un3 q mn) (udt q b.n3) (LF6125 q prices) (LF6024 q prices) (atom3 q bad4) (LF6126 q prices) (uCEj q band) (uen q r.r4) (udW q r.dn) (ufd q r.ha) (ufe q r.sn) (uAyw q prices) (uge q lm) (uiE q gn) (atom2 q bad3) (uej q band.cc) (atom7 q bad7) (uAvn q band) (atom6 q bad6) a17 a30 a115 a117 a118 a125 a133 a174 a215 a285 a295 a296 a306 a307 a311 a320 a327 a331 a337 a341 a348 a349 a443 a680 a762 a910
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
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a215:=uARy q tFee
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
   have a443:=give97 q prices
   have a500:=uAwc q prices
   have a762:=uAf8 q prices
   have a861:=uAgS q prices
   by_contra! bad
   exact uBue (z:=q) (uen q r.r4) (uft q boost0) (uCL5 q prices) (useAtom78x5003 q fit.range) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (uge q lm) (uiE q gn) (atom17 q failB) a10 a115 a118 a125 a130 a133 a174 a175 a215 (ugM q bad) a294 a301 a302 a306 a320 a327 a331 a337 a341 a348 a350 a443 a500 a762 a861
theorem stf64 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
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
 have a170:=uARq q tFee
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
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a454:=uAwS q (by simpa only [q,shift76] using prices)
 have a575:=uCJ2 q (by simpa only [q,shift76] using prices) rfl
 have a718:=uAxg q (by simpa only [q,shift76] using prices)
 have a787:=uCLh q (by simpa only [q,shift76] using prices)
 have a844:=uCLv q (by simpa only [q,shift76] using prices)
 have a865:=uAyg q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  exact uB4M (z:=q) a19 a65 a115 a118 a127 a130 a143 a170 (ugS q bad) a293 a294 a300 a302 a307 a320 a331 a350 a454 a865
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4N (z:=q) a20 a293 a337 a144 (ueC q b.p14) a844 (BF9015 q band) (BF9016 q band) a9 a65 a115 a118 a127 a130 a143 a159 a170 (uf9 q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a346 a348 a575 a718 a865
  ·exact uB4O (z:=q) a144 a159 (ueC q b.p14) a844 a20 (BF9015 q band) (BF9016 q band) (BF9008 q band) a9 a65 a115 a118 a127 a130 a143 a170 (uf9 q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a348 a575 a718 a865
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4P (z:=q) a134 a327 a454 (lift78x231806 q (by simpa only [q,shift76] using prices)) a293 (uiN q b.p16) (ueC q b.p14) a718 a865 (LF6025 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF8022 q band) (quadPrice76 q band) a12 a144 a13 (atom34 q bad) a65 a115 a118 a127 a130 a143 a170 a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a350 a787 a844
  ·exact uB4Q (z:=q) a454 (atom11130 q gate.crossEven73x77) (lift78x231806 q (by simpa only [q,shift76] using prices)) a144 a331 (ueC q b.p14) a718 a865 (LF6025 q (by simpa only [q,shift76] using prices)) (uCFM q band) (BF8022 q band) (BF8043 q gate.crossEven75) a12 a13 (atom34 q bad) a65 a115 a118 a127 a130 a134 a143 a170 a293 a294 a300 a302 a307 a320 a327 a348 a350 a787 a844
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4R (z:=q) (rate78i8x148832 q (by simpa only [q,shift76] using prices)) (boost77x241066 q (by simpa only [q,shift76] using prices)) (ug9 q b.p12) (ujf q b.p13) (guard77x9640 q gate.nqFour76) (BF9002 q geo.tr.1) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) a19 a134 a144 a293 a327 (uiN q b.p16) a337 (ueC q b.p14) (uqA q b.hz) a348 (guard77x9642 q gate.cross22) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF8022 q band) (quadPrice76 q band) (octPrice77 q band) a9 a20 a65 a115 a118 a127 a130 a143 a159 a170 (ugA q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a346 a575 a844 a865
  ·exact uB4S (z:=q) (boost77x241066 q (by simpa only [q,shift76] using prices)) (atom8 q gate.cross15) a144 a159 (ueC q b.p14) (uqA q b.hz) a348 (uCFM q band) (BF8022 q band) a9 a20 a65 a115 a118 a127 a130 a143 a170 (ugA q bad) a293 a294 a300 a302 a307 a320 a331 a337 a346 a575 a844 a865
 ·by_contra! bad
  exact uB4T (z:=q) (lift78x231806 q (by simpa only [q,shift76] using prices)) (boost77x241175 q (by simpa only [q,shift76] using spprices)) (rate78i8x148832 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF6025 q (by simpa only [q,shift76] using prices)) (atom140972 q gate.crossRear9) a12 a787 (ui6 q rfl) (ueC q b.p14) a349 (BF9015 q band) (BF9016 q band) (atom11 q gate.crossFour73) a13 a65 a115 a118 a127 a130 a143 a170 (ugL q bad) a293 a294 a302 a307 a320 a331 a348 a718 a844 a865
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4U (z:=q) a134 a327 (atom140972 q gate.crossRear9) (payJX539500 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a12 a293 a718 a865 a144 (LF6025 q (by simpa only [q,shift76] using prices)) (ueC q b.p14) (BF9015 q band) (BF9016 q band) (BF9017 q gate.crossEven75) a13 a65 a115 a118 a127 a130 a143 a170 (ugK q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a350 a787 a844
  ·exact uB4V (z:=q) (lift78x231806 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) a12 a331 a718 a865 (LF6025 q (by simpa only [q,shift76] using prices)) (ueC q b.p14) a144 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9015 q band) (BF9016 q band) (BF9017 q gate.crossEven75) a13 a65 a115 a118 a127 a130 a134 a143 a170 (ugK q bad) a293 a294 a300 a302 a307 a320 a327 a348 a350 a787 a844
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4W (z:=q) a134 a327 (payJ304616 q (by simpa only [q,shift76] using prices)) a12 (LF6025 q (by simpa only [q,shift76] using prices)) a293 a718 a865 (BF9015 q band) (BF9016 q band) (BF9017 q gate.crossEven75) a13 a65 a115 a118 a127 a130 a143 a170 (ugJ q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a350 a787 a844
  ·exact uB4X (z:=q) (ueC q b.p14) (lift78x231806 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (rate78i8x148836 q (by simpa only [q,mul_zero,add_zero] using prices)) a12 (LF6025 q (by simpa only [q,shift76] using prices)) a331 a718 a865 (BF9015 q band) (BF9016 q band) (BF9017 q gate.crossEven75) a13 a65 a115 a118 a127 a130 a134 a143 a170 (ugJ q bad) a293 a294 a300 a302 a307 a320 a327 a348 a350 a787 a844
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4Y (z:=q) a9 a159 a337 a346 a575 a718 (boost77x241066 q (by simpa only [q,shift76] using prices)) (quadPrice76 q band) (octPrice77 q band) a130 a293 a348 (ueC q b.p14) (BF9015 q band) (BF9016 q band) a19 a20 a65 a115 a118 a127 a143 a144 a170 (ugC q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a844 a865
  ·exact uB4Z (z:=q) a9 a337 a346 a575 a718 (boost77x241066 q (by simpa only [q,shift76] using prices)) (boost77x241303 q (by simpa only [q,shift76] using spprices)) (quadPrice76 q band) (octPrice77 q band) a348 (ueC q b.p14) (BF9015 q band) (BF9016 q band) a19 a20 a65 a115 a118 a127 a130 a143 a170 (ugC q bad) a293 a294 a300 a302 a307 a320 a331 a844 a865
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4a (z:=q) a12 a13 a65 a127 a130 a134 a143 a144 (ugE q bad) a294 a302 (ukz q fee pos) a320 (ubz q pos) a327 a348 a350 a718 a844 a865
  ·exact uB4b (z:=q) a12 a13 a65 a127 a130 a134 a140 a143 a144 a170 (ugE q bad) a294 a302 a320 a327 a333 a348 a350 a718 a844 a865
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtd (z:=q) (uf5 q (le_refl 0)) a337 (back77x140559 q (by simpa only [q,mul_zero,add_zero] using prices)) a12 a130 a134 a327 (uqA q b.hz) a348 a454 a293 (BF9019 q band) a19 a65 a115 a118 a127 a143 a144 a170 (ugB q bad) a294 a300 a302 a320 (ubz q pos) a331 a350 a718 a844 a865
  ·exact uBte (z:=q) (uf5 q (le_refl 0)) a337 (back77x140559 q (by simpa only [q,shift76] using prices)) (atom10 q gate.crossFour68) a140 a333 (uqA q b.hz) a348 a454 a293 (BF9019 q band) a19 a65 a115 a118 a127 a130 a134 a143 a144 a170 (ugB q bad) a294 a300 a302 a320 a327 a350 a718 a844 a865
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4c (z:=q) (atom4822 q badx23) (atom4824 q bad75) (ulDWide q b.n3 badx23) a130 a293 (useAtom78x5156 q bad75 b.n3) (uf5 q le_rfl) (LF5207 q (by simpa only [q,shift76] using spprices)) a9 a20 a65 a115 a118 a127 a143 a144 a159 a170 (uhRWide q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a346 a348 a349 a575 a718
  ·exact uB4d (z:=q) (atom4822 q badx23) (atom4824 q bad75) (ulDWide q b.n3 badx23) (ueC q b.p14) (useAtom78x5156 q bad75 b.n3) (uf5 q le_rfl) (LF5207 q (by simpa only [q,shift76] using spprices)) a9 a20 a65 a115 a118 a127 a130 a143 a170 (uhRWide q b.n3 badx6) a293 a294 a300 a302 a320 a331 a337 a346 a348 a349 a575 a718
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4e (z:=q) a115 a118 (uf5 q (le_refl 0)) a337 a349 (back77x140559 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom140972 q gate.crossRear9) (umf q badR) a293 a865 (LF6025 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (quadPrice76 q band) a12 a331 a13 a65 a127 a130 a134 a143 a144 a170 (ugj q badL) a294 a300 a302 a320 (ubz q pos) a327 a348 a350 a718 a787 a844
  ·exact uB4f (z:=q) a11 a159 (uf5 q (le_refl 0)) a865 (atom140972 q gate.crossRear9) (quadPrice76 q band) a337 (back77x140559 q (by simpa only [q,mul_zero,add_zero] using prices)) a293 (atom11130 q gate.crossEven73x77) (BF9005 q band) a12 a13 a65 a127 a130 a134 a140 a143 a144 a170 (ugj q badL) a294 a300 a302 a320 a327 a333 a348 a350 a718 a787 a844
theorem movf64 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have triple:=band.triple64x73 rfl
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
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
 have a170:=uARq q tFee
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
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a461:=uAwV q prices
 have a576:=uCJ3 q prices
 have a718:=uAxg q prices
 have a733:=uCLR q prices
 have a865:=uAyg q prices
 have a896:=uAys q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuf (z:=q) (rate78i8x148836 q prices) (boost77x241033 q prices) (octPrice77 q band) (atom11 q gate.crossFour73) (uz4 q r.r5) a125 a130 a133 a294 a327 (uiN q b.p16) (ujf q b.p13) (back77x140559 q prices) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) a293 a307 a337 a341 a346 (uCJ2 q prices rfl) a718 (guard77x9640 q gate.nqFour76) (quadPrice76 q band) (LF6009 q prices) a19 (LF5238 q prices) a10 a65 a115 a117 a126 a143 a144 a159 a170 (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 (ubz q pos) a348 a349 a350 a576 a733 a865
  ·exact uBug (z:=q) (rate78i8x148836 q prices) (boost77x241033 q prices) (BF8022 q band) (stairPrice77 q band) (octPrice77 q band) (ugD78a q mv.dn mv.tn bad) (atom11 q gate.crossFour73) (BF9016 q band) a307 a346 (uCJ2 q prices rfl) a718 (guard77x9640 q gate.nqFour76) (quadPrice76 q band) (LF6009 q prices) a19 a341 (LF5238 q prices) a10 a65 a115 a117 a125 a126 a133 a143 a170 (ugDOld77 q mv.dn mv.tn bad) a293 a301 a302 a305 a313 a320 a327 a337 a348 a349 a350 a576 a733 a865
 ·by_contra! bad
  exact uBuh (z:=q) a307 a341 a8 a19 a65 a115 a118 a127 a130 a143 a170 (ugb q bad) a293 a294 a298 a302 a320 a331 a337 a349 a350 a733 a865
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBui (z:=q) (LF5240 q prices) (rate78i8x148832 q prices) (rate78i8x148836 q prices) (rate78i8x149320 q prices) (quadPrice76 q band) (LF6009 q prices) (LF6010 q prices) (BF9008 q band) (BF9009 q band) (uCL7 q prices) (LF5239 q prices) a65 a115 a118 a127 a130 a143 a170 a293 a294 a297 a298 a302 a307 (ukz q fee pos) a320 (ubz q pos) a331 a337 a346 a349 a350 a461 a718 a865 a896 (uhm q ⟨ht,bad⟩)
  ·exact uBuj (z:=q) (LF5240 q prices) (rate78i8x148832 q prices) (rate78i8x148836 q prices) (rate78i8x149320 q prices) (quadPrice76 q band) (LF6009 q prices) (LF6010 q prices) (BF9008 q band) (BF9009 q band) a143 (uCL7 q prices) (LF5239 q prices) a65 a115 a118 a127 a130 a170 a293 a294 a297 a298 a302 a307 a320 a331 a337 a341 a346 a349 a350 a461 a718 a865 a896 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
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
   have a170:=uARq q tFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a461:=uAwV q prices
   have a896:=uAys q prices
   have a930:=uCL7 q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBuk (z:=q) (atom180567 q failB) (quadPrice76 q band) (BF9005 q band) (atom4817 q failB) (atom4818 q bad8) (atom4821 q bad11) (uph q mn) a305 a313 (uiN q b.p16) (LF6251 q prices) a341 (atom0 q bad5) (atom1 q bad1) (uAxg q prices) (uiE q gn) (ueh q b.n1) a125 a133 (uf5 q r.tn) a327 (atom3 q bad4) (ueR q b.p17) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9008 q band) (BF9019 q band) (atom6 q bad6) (uAyg q prices) (LF5240 q prices) (atom2 q bad3) (atom7 q bad7) a17 a65 a115 a117 a118 a126 a143 a170 a285 a293 a294 a295 a296 a306 a312 a320 (ubz q pos) a337 a348 a350 a461 a896 a930
   ·exact uBul (z:=q) (atom180567 q failB) (boost77x241116 q spprices) (boost77x241233 q spprices) (udr q b.p10) (back77x140559 q prices) (rate78i8x149320 q prices) (atom180591 q failB) (atom0 q bad5) (atom1 q bad1) (ueb q band.cap) (ud3 q b.p8) (atom4821 q bad11) (LF6251 q prices) (quadPrice76 q band) (atom4817 q failB) (atom4818 q bad8) (uf5 q r.tn) (ueh q b.n1) (uAxg q prices) a143 (atom6 q bad6) (uAyg q prices) (LF5240 q prices) (atom2 q bad3) (atom7 q bad7) a17 a65 a115 a117 a125 a126 a133 a170 a285 a293 a294 a295 a296 a305 a306 a312 a313 a320 a327 a337 a341 a348 a350 a461 a896 a930
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have tFee:=tight rfl
   norm_num at tFee
   have triple:=band.triple64x73 rfl
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q failB
   have a43:=atom43 q fit.area
   have a65:=atom65 q triple
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a143:=ume q cut
   have a144:=uph q mn
   have a159:=usm q cutX
   have a170:=uARq q tFee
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
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a454:=uAwS q prices
   have a579:=uCJ6 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBum (z:=q) a293 (uAyg q prices) (uCL7 q prices) (useAtom78x5003 q fit.range) (LF5240 q prices) (ug3 q jn) a8 a17 a43 a65 a115 a117 a126 a143 a144 a159 a170 (ugM q bad) a285 a294 a299 a301 a302 a303 a305 a307 a312 a313 a320 (ubz q pos) a348 a454 a579
   ·exact uBun (z:=q) (udr q b.p10) (ud3 q b.p8) (uAyg q prices) (uCL7 q prices) (useAtom78x5003 q fit.range) (uCLv q prices) (LF5240 q prices) (ug3 q jn) a8 a17 a43 a65 a115 a117 a125 a126 a133 a143 a170 (ugM q bad) a285 a293 a294 a299 a301 a302 a303 a305 a307 a312 a313 a320 a327 a337 a348 a454 a579
theorem uDfX {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d → 0≤d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 1024 d C S74 → 0≤d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C → 0≤d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have a189:=um4 q cut
 have a190:=unM q mn
 have a227:=uARz q mFee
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
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a389:=give43 q (by simpa only [q,shift76] using prices)
 have a399:=give53 q (by simpa only [q,shift76] using prices)
 have a435:=give89 q (by simpa only [q,shift76] using duo)
 have a740:=uAf6 q (by simpa only [q,shift76] using prices)
 have a951:=uwz q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdX (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugS q bad) (ujP q gFee pos) a294 a302 a307 a320 a331 a341 a348 a350 a389 a951
  ·exact uAdY (z:=q) a19 a115 a118 a127 a130 a134 a189 a190 (ugS q bad) (ujQ q gFee neg) a294 a302 a307 a320 a327 a341 a348 a350 a389 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4g (z:=q) a298 (LF5208 q (by simpa only [q,shift76] using duo)) (LF5209 q (by simpa only [q,shift76] using duo)) a20 a30 a115 a118 a127 a189 a190 a227 (uf9 q bad) (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a435 a951
  ·exact uB4h (z:=q) a298 (LF5208 q (by simpa only [q,shift76] using duo)) (LF5209 q (by simpa only [q,shift76] using duo)) a20 a30 a115 a118 a127 a130 a189 a190 a227 (uf9 q bad) (ujQ q gFee neg) a294 a300 a302 a320 a331 a341 a348 a435 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdZ (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a189 a190 (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAda (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4i (z:=q) (LF5208 q (by simpa only [q,shift76] using duo)) (LF5209 q (by simpa only [q,shift76] using duo)) a18 a30 a115 a118 a127 a189 a190 a227 (ugA q bad) (ujP q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a348 a435 a951
  ·exact uB4j (z:=q) (LF5208 q (by simpa only [q,shift76] using duo)) (LF5209 q (by simpa only [q,shift76] using duo)) a18 a30 a115 a118 a127 a130 a189 a190 a227 (ugA q bad) (ujQ q gFee neg) a294 a298 a302 a320 a331 a341 a348 a435 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4k (z:=q) a337 a740 (atom140972 q gate.crossRear9) (atom12 q gate.cross3) a298 (LF5208 q (by simpa only [q,shift76] using duo)) (LF5209 q (by simpa only [q,shift76] using duo)) (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a189 a190 a227 (ujP q gFee pos) (ugL q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a435 a951
  ·exact uB4l (z:=q) a337 a740 (atom140972 q gate.crossRear9) (atom12 q gate.cross3) a298 (LF5208 q (by simpa only [q,shift76] using duo)) (LF5209 q (by simpa only [q,shift76] using duo)) (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a130 a189 a190 a227 (ujQ q gFee neg) (ugL q bad) a294 a300 a302 a320 a331 a341 a348 a435 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdb (z:=q) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (atom12 q gate.cross3) (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (uCFb q band) (uCFt q band) a13 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugK q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAdc (z:=q) a349 (boost77x241177 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugK q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdd (z:=q) (atom11130 q gate.crossEven73x77) (uCGD q band) a13 a30 a115 a118 a127 a189 a190 (ugJ q bad) (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAde (z:=q) a349 (atom11130 q gate.crossEven73x77) (boost77x241177 q (by simpa only [q,shift76] using prices)) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ugJ q bad) (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4m (z:=q) a18 (LF5208 q (by simpa only [q,shift76] using duo)) (LF5209 q (by simpa only [q,shift76] using duo)) a20 a30 a115 a118 a127 a189 a190 a227 (ujP q gFee pos) (ugC q bad) a294 a298 a302 a320 (ubz q pos) a331 a341 a348 a435 a951
  ·exact uB4n (z:=q) a18 (LF5208 q (by simpa only [q,shift76] using duo)) (LF5209 q (by simpa only [q,shift76] using duo)) a20 a30 a115 a118 a127 a130 a134 a189 a190 a227 (ujQ q gFee neg) (ugC q bad) a294 a298 a302 a320 a327 a341 a348 a435 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4o (z:=q) a337 a349 a740 (uAzG q (by simpa only [q,shift76] using prices)) (LF5209 q (by simpa only [q,shift76] using duo)) a13 a30 a127 a130 a134 a189 a190 a227 (ujP q gFee pos) (ugE q bad) a294 a300 a302 a307 a320 (ubz q pos) a327 a348 a350 a435 a951
  ·exact uB4p (z:=q) a337 a740 (uAzG q (by simpa only [q,shift76] using prices)) (LF5208 q (by simpa only [q,shift76] using duo)) (LF5209 q (by simpa only [q,shift76] using duo)) a13 a30 a127 a130 a134 a140 a189 a190 a227 (ujQ q gFee neg) (ugE q bad) a294 a300 a302 a307 a320 a327 a333 a348 a350 a435 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAte (z:=q) a19 a30 a115 a118 a127 a130 a134 a189 a190 (ujP q gFee pos) (ugB q bad) a294 a302 a320 a327 a348 a349 a350 a399 a951
  ·exact uAtf (z:=q) a19 a30 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a348 a349 a350 a399 a951
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4q (z:=q) a130 (uqA q b.hz) a399 (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) a18 a298 a341 (uAzG q (by simpa only [q,shift76] using prices)) (LF5209 q (by simpa only [q,shift76] using duo)) (LF5210 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) a20 a30 a115 a118 a127 a189 a190 a227 (ujP q gFee pos) (uhRWide q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a348 a349 a435 a951
  ·exact uB4r (z:=q) (uqA q b.hz) a399 (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) a18 a298 a341 (uAzG q (by simpa only [q,shift76] using prices)) (LF5209 q (by simpa only [q,shift76] using duo)) (LF5210 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) a20 a30 a115 a118 a127 a130 a189 a190 a227 (ujQ q gFee neg) (uhRWide q b.n3 badx6) a294 a300 a302 a320 a331 a348 a349 a435 a951
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4s (z:=q) a337 a740 (atom11130 q gate.crossEven73x77) a127 a298 a331 a349 (uAzG q (by simpa only [q,shift76] using prices)) (LF5209 q (by simpa only [q,shift76] using duo)) a13 a30 a115 a118 a130 a189 a190 a227 (ujP q gFee pos) (ugj q badL) a294 a300 a302 a320 (ubz q pos) a341 a348 a350 a435 a951
  ·exact uB4t (z:=q) a337 a740 (atom11130 q gate.crossEven73x77) a298 a349 (uAzG q (by simpa only [q,shift76] using prices)) (LF5209 q (by simpa only [q,shift76] using duo)) a13 a30 a127 a130 a134 a140 a189 a190 a227 (ujQ q gFee neg) (ugj q badL) a294 a300 a302 a320 a327 a333 a341 a348 a350 a435 a951
theorem uCYK {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d → 0≤d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 1024 d C S74 → 0≤d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C → 0≤d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have a189:=um4 q cut
 have a190:=unM q mn
 have a227:=uARz q mFee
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
 have a435:=give89 q duo
 have a902:=uAgi q duo
 have a951:=uwz q prices
 have a966:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuo (z:=q) (uz4 q r.r5) a130 a330 a332 a966 a227 (LF5208 q duo) (LF5209 q duo) (guard77x9640 q gate.nqFour76) (atom10 q gate.crossFour68) a19 a305 a313 (uAzG q prices) (atom11 q gate.crossFour73) a30 a115 a117 a118 a126 a189 a190 (ujP q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a320 (ubz q pos) a341 a348 a349 a350 a951
  ·exact uAti (z:=q) a337 (LF6252 q prices) (boost77x241118 q prices) (uCFt q band) (BF8033 q band) (uCFb q band) (atom10 q gate.crossFour68) a19 (uAzG q prices) (atom11 q gate.crossFour73) a30 a115 a117 a125 a126 a133 a189 a190 (ujQ q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtj (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugb q bad) (ujP q gFee pos) a294 a298 a302 a307 a320 a331 a341 a349 a350 a951
  ·exact uAtk (z:=q) a19 a115 a118 a127 a130 a133 a189 a190 (ugb q bad) (ujQ q gFee neg) a294 a298 a302 a304 a307 a320 a327 a341 a349 a350 a951
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBup (z:=q) (uoP q b.r1) a348 (uAzG q prices) (uAAx q prices) (LF5241 q prices) (LF5208 q duo) (LF5209 q duo) a30 a114 a115 a118 a122 a127 a130 a189 a190 a227 (ujP q gFee pos) a294 a297 a298 a302 a307 a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a349 a350 a435 a902 a951 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBuq (z:=q) (uej q band.cc) (BF9010 q band) (uiy q b.r0) a327 a348 (uAzG q prices) (uAAx q prices) a297 a346 (LF5208 q duo) (LF5209 q duo) a30 a115 a118 a127 a130 a189 a190 a227 (ujQ q gFee neg) a294 a298 a302 a307 a320 a331 a337 a341 a349 a350 a435 a902 a951 (uhm q ⟨ht,bad⟩)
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
   have a189:=um4 q cut
   have a190:=unM q mn
   have a227:=uARz q mFee
   have a285:=uft q boost0
   have a295:=uiY q bound
   have a296:=uid q gm
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a311:=umJ q ln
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
   have a435:=give89 q duo
   have a902:=uAgi q duo
   have a951:=uwz q prices
   have a966:=uml q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBur (z:=q) (uf5 q r.tn) (uiE q gn) (atom4817 q failB) (udW q r.dn) (LF5241 q prices) (LF5208 q duo) (LF5209 q duo) (uge q lm) (atom3 q bad4) a17 a30 a114 a117 a121 a122 a130 a189 a190 a227 (ujP q gFee pos) a285 a295 a296 a305 a306 a311 a313 a320 (ubz q pos) a330 a331 a332 a337 a341 a348 a349 a350 a435 a902 a951 a966
   ·exact uBus (z:=q) (atom180607 q failB) (atom180627 q failB) (atom7 q bad7) (uf5 q r.tn) (uiE q gn) (atom4817 q failB) (LF6252 q prices) (uCFb q band) a117 (udW q r.dn) (uAzG q prices) (LF5241 q prices) (LF5208 q duo) (LF5209 q duo) (uge q lm) (atom3 q bad4) a17 a30 a115 a118 a125 a126 a133 a189 a190 a227 (ujQ q gFee neg) a285 a295 a296 a306 a311 a320 a327 a331 a337 a341 a348 a349 a350 a435 a902 a951
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=atom17 q failB
   have a20:=atom20 q gate.wr72
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a227:=uARz q mFee
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a298:=uf5 q r.tn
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
   have a902:=uAgi q duo
   have a951:=uwz q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBut (z:=q) a17 a20 a43 a115 a117 a126 a189 a190 a227 (ujP q gFee pos) (ugM q bad) a284 a285 a294 a298 a299 a302 a303 a307 a312 a320 a337 a341 a348 a902 a951
   ·exact uBuu (z:=q) a17 a20 a43 a115 a117 a125 a126 a133 a189 a190 a227 (ujQ q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a341 a348 a902 a951
theorem uDfY {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d → 0≤d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 1024 d C S74 → 0≤d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have a189:=um4 q cut
 have a190:=unM q mn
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
 have a389:=give43 q (by simpa only [q,shift76] using prices)
 have a399:=give53 q (by simpa only [q,shift76] using prices)
 have a496:=uAwb q (by simpa only [q,shift76] using duo)
 have a518:=uAwg q (by simpa only [q,shift76] using duo)
 have a529:=uCJT q (by simpa only [q,shift76] using duo) rfl
 have a740:=uAf6 q (by simpa only [q,shift76] using prices)
 have a949:=uAzG q (by simpa only [q,shift76] using prices)
 have a951:=uwz q (by simpa only [q,shift76] using prices)
 have a1114:=uCFt q band
 have a1115:=uAvf q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdX (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugS q bad) (ujP q gFee pos) a294 a302 a307 a320 a331 a341 a348 a350 a389 a951
  ·exact uAdY (z:=q) a19 a115 a118 a127 a130 a134 a189 a190 (ugS q bad) (ujQ q gFee neg) a294 a302 a307 a320 a327 a341 a348 a350 a389 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4u (z:=q) a399 (usA q geo.tr.2) (uCFb q band) a18 a298 a349 (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) a130 a1114 (BF9002 q geo.tr.1) a20 a30 a115 a118 a127 a189 a190 (uf9 q bad) (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a518 a949
  ·exact uB4v (z:=q) a951 (LF6218 q (by simpa only [q,shift76] using duo)) a18 a30 a9 a20 a115 a118 a127 a130 a134 a189 a190 (uAR0 q mFee neg) (uf9 q bad) (ujQ q gFee neg) a294 a298 a302 a320 a327 a337 a346 a348 a349 a399 a496 a529 a949 a1114
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdZ (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a189 a190 (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAda (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4w (z:=q) a9 (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (uqA q b.hz) (BF9002 q geo.tr.1) a949 a18 a30 a115 a118 a127 a189 a190 (ugA q bad) (ujP q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a337 a341 a348 a518 a951
  ·exact uB4x (z:=q) (LF6218 q (by simpa only [q,shift76] using duo)) (LF6252 q (by simpa only [q,shift76] using prices)) (uCGD q band) a949 a18 a30 a115 a118 a127 a130 a134 a189 a190 (ugA q bad) (ujQ q gFee neg) a294 a298 a302 a320 a327 a337 a341 a348 a518 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4y (z:=q) (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (LF6218 q (by simpa only [q,shift76] using duo)) (uCGD q band) (BF9002 q geo.tr.1) a740 (atom140972 q gate.crossRear9) a399 (LF6252 q (by simpa only [q,shift76] using prices)) (uCFb q band) (atom12 q gate.cross3) a298 a349 (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugL q bad) a294 a302 a320 (ubz q pos) a331 a337 a341 a348 a518 a949 a951
  ·exact uB4z (z:=q) a9 a300 (LF6218 q (by simpa only [q,shift76] using duo)) (boost77x241177 q (by simpa only [q,shift76] using prices)) a740 (atom140972 q gate.crossRear9) a399 (LF6252 q (by simpa only [q,shift76] using prices)) (uCFb q band) a1114 (BF8033 q band) (atom12 q gate.cross3) a298 a349 (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugL q bad) a294 a302 a320 a327 a337 a341 a348 a518 a949 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdb (z:=q) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (atom12 q gate.cross3) (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (uCFb q band) a1114 a13 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugK q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAdc (z:=q) a349 (boost77x241177 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugK q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdd (z:=q) (atom11130 q gate.crossEven73x77) (uCGD q band) a13 a30 a115 a118 a127 a189 a190 (ugJ q bad) (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAde (z:=q) a349 (atom11130 q gate.crossEven73x77) (boost77x241177 q (by simpa only [q,shift76] using prices)) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ugJ q bad) (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB40 (z:=q) a949 a18 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugC q bad) a294 a298 a302 a320 (ubz q pos) a331 a337 a341 a348 a518 a951
  ·exact uB41 (z:=q) a949 a18 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugC q bad) a294 a298 a302 a320 a327 a337 a341 a348 a518 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB42 (z:=q) a307 a349 a30 a13 a127 a130 a134 a189 a190 (ujP q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a348 a350 a496 a518 a740 a949 a951
  ·exact uB43 (z:=q) a307 a349 a30 a13 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a348 a350 a496 a518 a740 a949 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtf (z:=q) a298 a30 a349 a19 a115 a118 a127 a130 a134 a189 a190 (ujP q gFee pos) (ugB q bad) a294 a302 a320 a327 a337 a348 a350 a399 a496 a949 a951
  ·exact uBtg (z:=q) a298 a30 a349 a19 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a337 a348 a350 a399 a496 a949 a951
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB44 (z:=q) a130 (uqA q b.hz) a399 (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) a341 a18 a30 (LF5210 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) a518 a9 a20 a115 a118 a127 a189 a190 (uAZk q mFee pos) (ujP q gFee pos) (uhRWide q b.n3 badx6) a294 a298 a300 a302 a320 (ubz q pos) a331 a337 a346 a348 a349 a496 a529 a949 a1115
  ·exact uB45 (z:=q) (uqA q b.hz) (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) a341 a18 a30 (LF5210 q (by simpa only [q,shift76] using spduo)) (useAtom78x5156 q bad75 b.n3) a518 a9 a20 a115 a118 a127 a130 a189 a190 (uAR0 q mFee neg) (ujQ q gFee neg) (uhRWide q b.n3 badx6) a294 a298 a300 a302 a320 a331 a337 a346 a348 a349 a399 a496 a529 a949 a1115
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB46 (z:=q) a341 (ui6 q rfl) a298 a30 a13 a127 a130 a189 a190 (ujP q gFee pos) (ugj q badL) a294 a302 a320 (ubz q pos) a331 a337 a348 a350 a496 a518 a740 a949 a951
  ·exact uB47 (z:=q) a341 a349 (ui6 q rfl) a298 a30 a13 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugj q badL) a294 a302 a320 a327 a333 a337 a348 a350 a496 a518 a740 a949 a951
theorem uCYL {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d → 0≤d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 1024 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 1024 d C S74 → 0≤d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C → 0≤d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have a189:=um4 q cut
 have a190:=unM q mn
 have a275:=ury q ri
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
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a399:=give53 q prices
 have a496:=uAwb q duo
 have a518:=uAwg q duo
 have a661:=uAxK q duo
 have a779:=uAx5 q prices
 have a894:=uCL4 q duo
 have a949:=uAzG q prices
 have a951:=uwz q prices
 have a954:=uAAx q prices
 have a994:=uww q geo.tr.2
 have a1010:=uws q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1012:=uCEk q band
 have a1013:=u2A q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuv (z:=q) (LF6252 q prices) (uCGD q band) (uz4 q r.r5) a130 a330 (ujf q b.p13) (BF9002 q geo.tr.1) (uqA q b.hz) (guard77x9640 q gate.nqFour76) a10 a19 a30 a115 a117 a126 a189 a190 (ujP q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a349 a350 a949
  ·exact uBuw (z:=q) a337 (LF6218 q duo) (boost77x241118 q prices) (atom11 q gate.crossFour73) (uCFb q band) a10 a19 a30 a115 a117 a125 a126 a133 a189 a190 (ujQ q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a949
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBux (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugb q bad) (ujP q gFee pos) a294 a298 a302 a307 a320 a331 a341 a349 a350 a949
  ·exact uBuy (z:=q) a19 a115 a118 a127 a130 a133 a189 a190 (ugb q bad) (ujQ q gFee neg) a294 a298 a302 a304 a307 a320 a327 a341 a349 a350 a949
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuz (z:=q) (boost77x39673 q duo) a122 (uiy q b.r0) (uoP q b.r1) a327 a779 (LF5241 q prices) (LF6217 q duo) (BF9010 q band) a348 (LF5242 q duo) a399 a894 a1012 a30 a115 a118 a127 a130 a189 a190 (uAZk q mFee pos) (ujP q gFee pos) a275 a294 a298 a302 a307 a320 (ubz q pos) a330 a331 a337 a341 a349 a350 a496 a518 a661 a949 a951 a954 a1010 a1011 (uhm q ⟨ht,bad⟩)
  ·exact uBu0 (z:=q) (boost77x39673 q duo) (half77 q band) (LF6217 q duo) (LF6218 q duo) a1012 (BF9010 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6219 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6220 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6221 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6222 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6223 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6224 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6225 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF6226 q J75 jf75 jp75)))) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (LF5242 q duo) (uiy q b.r0) a951 (u3s q boostT) (LF5243 q duo) (LF5241 q prices) a331 (uhS q b.p13) a1012 (BF8020 q mv.roof.sh) (BF8033 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl (LF5244j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d => exact (Or.inr (Or.inl (LF5245j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z => exact (Or.inr (Or.inr (LF5246j q J75 jf75 jp75)))) a30 a115 a118 a122 a127 a130 a133 a138 a189 a190 (uAR0 q mFee neg) (ujQ q gFee neg) a294 a298 a302 a304 a307 a320 a327 a330 a337 a341 a348 a349 a350 a399 a496 a518 a661 a779 a894 a949 a954 a1012 a1013 a994 (uhm q ⟨ht,bad⟩)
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
   have a114:=urv q r.r2
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a121:=uz4 q r.r5
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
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
   have a330:=uiN q b.p16
   have a331:=ud3 q b.p8
   have a332:=ujf q b.p13
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a661:=uAxK q duo
   have a779:=uAx5 q prices
   have a951:=uwz q prices
   have a954:=uAAx q prices
   have a966:=uml q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBu1 (z:=q) (LF6252 q prices) (boost77x39673 q duo) (ueC q b.p14) (atom4817 q failB) (uCL4 q duo) (usA q geo.tr.2) (BF9010 q band) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (LF5241 q prices) (LF5242 q duo) (uid q gm) (ueh q b.n1) (atom3 q bad4) a17 a30 a114 a117 a121 a122 a130 a189 a190 (uAZk q mFee pos) (ujP q gFee pos) a285 a294 a295 a303 a305 a306 a312 a313 a320 (ubz q pos) a330 a331 a332 a337 a348 a350 a661 a779 a951 a954 a966
   ·exact uBu2 (z:=q) (atom180607 q failB) (atom180627 q failB) (half77 q band) (umJ q ln) (ueh q b.n1) (LF6218 q duo) (boost77x39673 q duo) (atom4817 q failB) (udr q b.p10) (LF5243 q duo) (LF5241 q prices) (uid q gm) (atom6 q bad6) (LF5242 q duo) (BF8033 q band) (atom3 q bad4) a17 a30 a115 a117 a125 a126 a133 a189 a190 (uAR0 q mFee neg) (ujQ q gFee neg) a285 a294 a295 a303 a305 a306 a312 a313 a320 a327 a337 a348 a350 a661 a779 a951 a954
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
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
   have a350:=udt q b.n3
   have a951:=uwz q prices
   have a954:=uAAx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBu3 (z:=q) a17 a19 a115 a117 a118 a126 a189 a190 (ujP q gFee pos) (ugM q bad) a284 a285 a294 a299 a302 a303 a307 a312 a320 a337 a341 a348 a350 a951 a954
   ·exact uAtl (z:=q) a17 a19 a115 a117 a125 a126 a133 a189 a190 (ujQ q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a341 a348 a350 a951 a954
theorem uDfZ {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d → 0≤d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 1024 d C S74 → 0≤d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C → 0≤d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have a189:=um4 q cut
 have a190:=unM q mn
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
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a389:=give43 q (by simpa only [q,shift76] using prices)
 have a399:=give53 q (by simpa only [q,shift76] using prices)
 have a526:=uAwi q (by simpa only [q,shift76] using duo)
 have a740:=uAf6 q (by simpa only [q,shift76] using prices)
 have a951:=uwz q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdX (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugS q bad) (ujP q gFee pos) a294 a302 a307 a320 a331 a341 a348 a350 a389 a951
  ·exact uAdY (z:=q) a19 a115 a118 a127 a130 a134 a189 a190 (ugS q bad) (ujQ q gFee neg) a294 a302 a307 a320 a327 a341 a348 a350 a389 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB48 (z:=q) a18 (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) a349 (uAzG q (by simpa only [q,shift76] using prices)) (LF6252 q (by simpa only [q,shift76] using prices)) (u2A q geo.tr.1) (uCFb q band) (uCFt q band) a20 a30 a115 a118 a127 a189 a190 (uf9 q bad) (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a526 a951
  ·exact uB49 (z:=q) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (rate78i6x186296 q duo) a18 a298 (LF6252 q (by simpa only [q,shift76] using prices)) a349 (uAzG q (by simpa only [q,shift76] using prices)) (BF9010 q band) a20 a30 a115 a118 a127 a130 a134 a189 a190 (uf9 q bad) (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a526 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdZ (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a189 a190 (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAda (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5A (z:=q) (atom9 q gate.crossPlus73) (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (uqA q b.hz) (BF9002 q geo.tr.1) a18 a30 a115 a118 a127 a189 a190 (ugA q bad) (ujP q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a337 a341 a348 a526 a951
  ·exact uB5B (z:=q) (LF6252 q (by simpa only [q,shift76] using prices)) (uCGD q band) a18 a30 a115 a118 a127 a130 a134 a189 a190 (ugA q bad) (ujQ q gFee neg) a294 a298 a302 a320 a327 a337 a341 a348 a526 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5C (z:=q) (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) a740 (LF6252 q (by simpa only [q,shift76] using prices)) (uCGD q band) (BF9002 q geo.tr.1) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (atom12 q gate.cross3) (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugL q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a526 a951
  ·exact uB5D (z:=q) a740 (rate78i6x186296 q (by simpa only [q,shift76] using duo)) (uCGD q band) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (atom12 q gate.cross3) a298 (uAzG q (by simpa only [q,shift76] using prices)) (LF6252 q (by simpa only [q,shift76] using prices)) (uCFb q band) (uCFt q band) (BF8033 q band) (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugL q bad) a294 a300 a302 a320 a327 a337 a341 a348 a526 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdb (z:=q) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (atom12 q gate.cross3) (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (uCFb q band) (uCFt q band) a13 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugK q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAdc (z:=q) a349 (boost77x241177 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugK q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdd (z:=q) (atom11130 q gate.crossEven73x77) (uCGD q band) a13 a30 a115 a118 a127 a189 a190 (ugJ q bad) (ujP q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a740 a951
  ·exact uAde (z:=q) a349 (atom11130 q gate.crossEven73x77) (boost77x241177 q (by simpa only [q,shift76] using prices)) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ugJ q bad) (ujQ q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a740 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5E (z:=q) a20 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (ugC q bad) a294 a298 a302 a320 (ubz q pos) a331 a337 a341 a348 a526 a951
  ·exact uB5F (z:=q) a18 a20 a30 a115 a118 a127 a130 a134 a189 a190 (ujQ q gFee neg) (ugC q bad) a294 a298 a302 a320 a327 a337 a341 a348 a526 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5G (z:=q) a13 a30 a127 a130 a134 a189 a190 (ujP q gFee pos) (ugE q bad) a294 a300 a302 a307 a320 (ubz q pos) a327 a337 a348 a350 a526 a951
  ·exact uB5H (z:=q) a13 a30 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugE q bad) a294 a300 a302 a307 a320 a327 a333 a337 a348 a350 a526 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAte (z:=q) a19 a30 a115 a118 a127 a130 a134 a189 a190 (ujP q gFee pos) (ugB q bad) a294 a302 a320 a327 a348 a349 a350 a399 a951
  ·exact uAtf (z:=q) a19 a30 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a348 a349 a350 a399 a951
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5I (z:=q) a399 (atom4822 q badx23) (atom4824 q bad75) (LF6252 q (by simpa only [q,shift76] using prices)) (usA q geo.tr.2) (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) a130 (BF9002 q geo.tr.1) (ulDWide q b.n3 badx23) a18 a341 (uAzG q (by simpa only [q,shift76] using prices)) (LF5210 q (by simpa only [q,shift76] using spduo)) a20 a30 a115 a118 a127 a189 a190 (ujP q gFee pos) (uhRWide q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a337 a348 a349 a526 a951
  ·exact uB5J (z:=q) (atom4822 q badx23) (atom4824 q bad75) a399 (ulDWide q b.n3 badx23) a18 a341 (uAzG q (by simpa only [q,shift76] using prices)) (LF5210 q (by simpa only [q,shift76] using spduo)) a20 a30 a115 a118 a127 a130 a189 a190 (ujQ q gFee neg) (uhRWide q b.n3 badx6) a294 a300 a302 a320 a331 a337 a348 a349 a526 a951
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5K (z:=q) a13 a30 a115 a118 a130 a189 a190 (ujP q gFee pos) (ugj q badL) a294 a300 a302 a320 (ubz q pos) a337 a341 a348 a350 a526 a951
  ·exact uB5L (z:=q) a349 a740 (atom11130 q gate.crossEven73x77) a13 a30 a127 a130 a134 a140 a189 a190 (ujQ q gFee neg) (ugj q badL) a294 a300 a302 a320 a327 a333 a337 a341 a348 a350 a526 a951
theorem uCYM {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d → 0≤d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 1024 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 1024 d C S74 → 0≤d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C → 0≤d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have a138:=uk5 q r.r7
 have a189:=um4 q cut
 have a190:=unM q mn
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
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a526:=uAwi q duo
 have a810:=uAyI q duo
 have a951:=uwz q prices
 have a954:=uAAx q prices
 have a994:=uww q geo.tr.2
 have a1014:=uATZ q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBu4 (z:=q) (LF6252 q prices) (uCGD q band) (uz4 q r.r5) a130 a330 (ujf q b.p13) (BF9002 q geo.tr.1) a337 a526 (guard77x9640 q gate.nqFour76) (atom10 q gate.crossFour68) a19 a305 a313 (uAzG q prices) (atom11 q gate.crossFour73) a30 a115 a117 a125 a126 a189 a190 (ujP q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a320 (ubz q pos) a331 a341 a348 a349 a350 a951
  ·exact uAti (z:=q) a337 (LF6252 q prices) (boost77x241118 q prices) (uCFt q band) (BF8033 q band) (uCFb q band) (atom10 q gate.crossFour68) a19 (uAzG q prices) (atom11 q gate.crossFour73) a30 a115 a117 a125 a126 a133 a189 a190 (ujQ q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a951
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtj (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugb q bad) (ujP q gFee pos) a294 a298 a302 a307 a320 a331 a341 a349 a350 a951
  ·exact uAtk (z:=q) a19 a115 a118 a127 a130 a133 a189 a190 (ugb q bad) (ujQ q gFee neg) a294 a298 a302 a304 a307 a320 a327 a341 a349 a350 a951
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBu5 (z:=q) (urv q r.r2) a122 a130 a330 (ujf q b.p13) (BF9002 q geo.tr.1) a348 a350 (u3s q boostT) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF6008 q J75 jf75 jp75))) a30 a115 a118 a127 a189 a190 (ujP q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a337 a341 a349 a526 a810 a951 a954 (uhm q ⟨ht,bad⟩)
  ·exact uBu6 (z:=q) (uAzG q prices) (LF5241 q prices) (uiy q b.r0) a348 a350 a331 (u3s q boostT) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF6008 q J75 jf75 jp75))) a30 a115 a118 a122 a127 a130 a133 a138 a189 a190 (ujQ q gFee neg) a294 a298 a302 a304 a307 a320 a327 a330 a337 a341 a349 a526 a810 a951 a954 a1014 a994 (uhm q ⟨ht,bad⟩)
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
   have a189:=um4 q cut
   have a190:=unM q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a810:=uAyI q duo
   have a951:=uwz q prices
   have a954:=uAAx q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBu7 (z:=q) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (u3s q boostT) (uf5 q r.tn) (uiE q gn) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (atom4818 q bad8) (BF9002 q geo.tr.1) (atom7 q bad7) (umJ q ln) (atom4817 q failB) (ueh q b.n1) (uAzG q prices) (atom2 q bad3) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF6008 q J75 jf75 jp75))) a126 (atom3 q bad4) (LF5241 q prices) (BF8033 q band) (atom6 q bad6) a17 a30 a115 a117 a118 a125 a189 a190 (ujP q gFee pos) a285 a294 a295 a296 a306 a312 a320 (ubz q pos) a331 a337 a341 a348 a350 a810 a951 a954
   ·exact uBu8 (z:=q) (uf5 q r.tn) (atom4817 q failB) (ueh q b.n1) (uAzG q prices) (ufd q r.ha) (ufe q r.sn) (atom7 q bad7) (uej q band.cc) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF6008 q J75 jf75 jp75))) (atom3 q bad4) (LF5241 q prices) (BF8033 q band) (atom6 q bad6) a17 a30 a115 a117 a118 a125 a126 a133 a189 a190 (ujQ q gFee neg) a285 a294 a295 a296 a306 a312 a320 a327 a337 a341 a348 a350 a810 a951 a954
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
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
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a951:=uwz q prices
   have a954:=uAAx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBu9 (z:=q) a17 a19 a115 a117 a125 a126 a189 a190 (ujP q gFee pos) (ugM q bad) a284 a285 a294 a299 a302 a303 a307 a312 a320 a331 a337 a341 a348 a350 a951 a954
   ·exact uAtl (z:=q) a17 a19 a115 a117 a125 a126 a133 a189 a190 (ujQ q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a305 a307 a312 a313 a320 a327 a337 a341 a348 a350 a951 a954
end ProximityPrize.SubmissionBinaryLower.ucl
