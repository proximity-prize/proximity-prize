import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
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
private theorem w1 {x t a i:ℚ} (h:0<=x) (g:1640000<144*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 90000000
private theorem h4 (q:Site74) (h:q.x1+3*(q.x4+q.x5)<=348200):F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem w4 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem stf512 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have h3:=tight rfl
 norm_num at h3
 have fine512:=band.fine512 (by decide)
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have y5:=udf q b.p15
 have y9:=udr q b.p10
 have H0:=ug9 q b.p12
 have y6:=ueo q b.p11
 have y7:=ueR q b.p17
 have w2:=uiy q b.r0
 have H1:=uiz q b.r3
 have p0:=um3 q cut
 have j1:=un3 q mn
 have p6:=uARy q h3
 have w5:=uej q band.cc
 have y2:=udW q (le_refl 0)
 have z9:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w0:=ueb q band.cap
 have y1:=udX q b.p9
 have z7:=udY q b.p16
 have j3:=uiN q b.p16
 have z5:=ud3 q b.p8
 have L4:=ujf q b.p13
 have H3:=uhS q b.p13
 have y8:=ueI q band.xx
 have z0:=ueC q b.p14
 have y3:=udh q b.n0
 have z8:=ueh q b.n1
 have z2:=udt q b.n3
 have L5:=uAwc q (by simpa only [q,y0] using prices)
 have H9:=uAwf q (by simpa only [q,y0] using prices)
 have L8:=uCLd q (by simpa only [q,y0] using prices)
 have D6:=uAyY q (by simpa only [q,y0] using prices)
 have L6:=uAgS q (by simpa only [q,y0] using prices)
 have j5:=uAyw q (by simpa only [q,y0] using prices)
 have D8:=uww q geo.tr.2
 have J5:=uws q geo.tr.1
 have L9:=usA q geo.tr.2
 have J6:=u2A q geo.tr.1
 have G7:=uAeu q geo.tr.1
 have G8:=uvs q geo.tr.1
 have G9:=u0M q geo.tr.2
 have L1:=uCFr q band
 have Q0:=uCFs q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB30 (z:=q) (uiy q b.r0) (payR24011637000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (udh q b.n0) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) J5 y7 (uf5 q (le_refl 0)) j3 L9 J6 (uCFL q band) a30 y8 (atom8 q gate.cross15) (LF6031 q (by simpa only [q,y0] using prices)) a19 y5 y9 y6 p0 j1 p6 (ugS q bad) y2 z9 y4 y1 (ubz q pos) z5 z0 z2 L5 L6 j5
  ·exact uB31 (z:=q) (payR24011637000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (boost77x241173 q (by simpa only [q,y0] using spprices)) w5 (uf5 q (le_refl 0)) (guard77x9642 q gate.cross22) (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (uCFL q band) a30 y8 (atom8 q gate.cross15) (LF6031 q (by simpa only [q,y0] using prices)) a19 y5 y9 y6 y7 p0 j1 p6 (ugS q bad) y2 z9 y4 y1 z5 z0 z2 L5 L6 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB32 (z:=q) (udf q b.p15) (payR12012712000 q (by simpa only [q,y0] using prices)) (ueo q b.p11) (uiy q b.r0) (atom18 q gate.short63) (payR24011637000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (atom9 q gate.crossPlus73) (uf5 q (le_refl 0)) (uqA q b.hz) (LF6024 q (by simpa only [q,y0] using prices)) a20 a30 y9 y7 p0 j1 p6 (uf9 q bad) y2 z9 y4 y1 (ubz q pos) j3 y8 y3 z8 H9 j5 L1 G8 L9
  ·exact uB33 (z:=q) (payR12012712000 q (by simpa only [q,y0] using prices)) (payR24011637000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) a18 (uf5 q le_rfl) (LF6024 q (by simpa only [q,y0] using prices)) a20 a30 y5 y9 H0 y6 y7 w2 p0 j1 p6 (uf9 q bad) w5 y2 z9 y4 y1 z7 j3 z5 L4 y8 z0 y3 z8 H9 j5 G7 L1 J6 D8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB34 (z:=q) (payR12012712000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) a30 y8 (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (uATb q band) (atom11130 q gate.crossEven73x77) (BF9003 q geo.tr.2) (atom12 q gate.cross3) H0 y7 j3 L4 J6 a13 (atom34 q bad) y5 y9 y6 p0 j1 p6 y2 z9 y4 w0 y1 (ubz q pos) z5 z0 y3 z2 L5 L8
  ·exact uB35 (z:=q) (payR12012712000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) y8 (atom11130 q gate.crossEven73x77) (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (uATb q band) (atom12 q gate.cross3) a30 w5 (uCFL q band) a13 (atom34 q bad) y5 y9 y6 y7 w2 p0 j1 p6 y2 z9 y4 w0 y1 z7 z0 y3 z2 L5 L8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB36 (z:=q) (payR12012712000 q (by simpa only [q,y0] using prices)) (payR24011637000 q (by simpa only [q,y0] using prices)) (uej q band.cc) (gridBand791144 q band) y8 (guard77x9640 q gate.nqFour76) (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (BF9046 q band) (uqA q b.hz) (LF6024 q (by simpa only [q,y0] using prices)) (LF6031 q (by simpa only [q,y0] using prices)) (guard77x9642 q gate.cross22) L9 (uCFL q band) H0 j3 L4 y7 J6 a20 a30 y5 y9 y6 p0 j1 p6 (ugA q bad) y2 z9 y4 w0 y1 (ubz q pos) z5 L5 L6 j5
  ·exact uB37 (z:=q) (payR12012712000 q (by simpa only [q,y0] using prices)) (payR24011637000 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) a18 y3 (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x241173 q (by simpa only [q,y0] using spprices)) (BF8051 q band) y8 (uqA q b.hz) (LF6031 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) j1 (LF6024 q (by simpa only [q,y0] using prices)) w5 L1 a20 a30 y5 y9 y6 y7 p0 p6 (ugA q bad) y2 z9 y4 w0 y1 z5 z0 L5 L6 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB38 (z:=q) (payR12012712000 q (by simpa only [q,y0] using prices)) (ug9 q b.p12) (ueR q b.p17) (uiy q b.r0) (payR24011637000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (uiN q b.p16) (ujf q b.p13) (ueC q b.p14) (uAwc q (by simpa only [q,y0] using prices)) (atom6800000 q gate.new6800000) (atom6800001 q gate.new6800001) (uqG q geo.tr.1) L8 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (uf5 q (le_refl 0)) (LF6024 q (by simpa only [q,y0] using prices)) w5 L1 (atom12 q gate.cross3) z8 (atom11 q gate.crossFour73) a13 a30 y5 y9 y6 p0 j1 p6 (ugL q bad) y2 z9 y4 w0 y1 (ubz q pos) z5 y8 y3 H9 j5
  ·exact uB39 (z:=q) (payR12012712000 q (by simpa only [q,y0] using prices)) (uiy q b.r0) (payR24011637000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (uAwc q (by simpa only [q,y0] using prices)) (atom6800000 q gate.new6800000) (atom6800001 q gate.new6800001) (u2A q geo.tr.1) (uCFI q band) (uAev q geo.tr.2) L8 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) j1 (uf5 q (le_refl 0)) (LF6024 q (by simpa only [q,y0] using prices)) w5 L1 (atom12 q gate.cross3) z8 (atom11 q gate.crossFour73) a13 a30 y5 y9 y6 y7 p0 p6 (ugL q bad) y2 z9 y4 w0 y1 z5 y8 z0 y3 H9 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4A (z:=q) (payR12012712000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) a30 y8 (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (uATb q band) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) j3 y7 J5 L9 a13 y5 y9 y6 p0 j1 p6 (ugK q bad) y2 z9 y4 w0 y1 (ubz q pos) z5 z0 y3 z2 L5 L8
  ·exact uB4B (z:=q) z8 (boost77x241171 q (by simpa only [q,y0] using spprices)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) j5 w5 a30 L1 a13 y5 y9 y6 y7 w2 p0 j1 p6 (ugK q bad) y2 z9 y4 w0 y1 z7 z0 y3 z2 L5 L8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4C (z:=q) y7 w2 z7 z8 (boost77x241171 q (by simpa only [q,y0] using spprices)) a30 y8 (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (BF9046 q band) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a13 y5 y9 y6 p0 j1 p6 (ugJ q bad) y2 z9 y4 w0 y1 (ubz q pos) z5 z0 y3 z2 L5 L8
  ·exact uB4D (z:=q) z8 (boost77x241171 q (by simpa only [q,y0] using spprices)) (atom11130 q gate.crossEven73x77) (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) a30 w5 z5 j5 (uCFL q band) (BF8043 q gate.crossEven75) (atom12 q gate.cross3) a13 y5 y9 y6 y7 w2 p0 j1 p6 (ugJ q bad) y2 z9 y4 w0 y1 z7 z0 y3 z2 L5 L8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4E (z:=q) (payR24011637000 q (by simpa only [q,y0] using prices)) (uej q band.cc) (udt q b.n3) a19 H0 y7 j3 L4 (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x241173 q (by simpa only [q,y0] using spprices)) J5 L9 (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) y8 (atom9 q gate.crossPlus73) (uf5 q le_rfl) (LF6031 q (by simpa only [q,y0] using prices)) a30 L1 a20 y5 y9 y6 p0 j1 p6 (ugC q bad) y2 z9 y4 w0 y1 (ubz q pos) z5 z0 y3 L5 j5
  ·exact uB4F (z:=q) (payR24011637000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (uCFI q band) (bandU791444 q band) a19 (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x241173 q (by simpa only [q,y0] using spprices)) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) y8 (atom9 q gate.crossPlus73) (uf5 q le_rfl) (LF6031 q (by simpa only [q,y0] using prices)) w5 a30 L1 a20 y5 y9 y6 y7 p0 j1 p6 (ugC q bad) y2 z9 y4 w0 y1 z5 z0 y3 L5 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4G (z:=q) (atom11130 q gate.crossEven73x77) (payR12012712000 q (by simpa only [q,y0] using prices)) (payR24011637000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (LF6141 q (by simpa only [q,y0] using prices)) z8 a13 a30 y6 y7 w2 p0 j1 (ugE q bad) y2 z9 y4 (ukz q fee pos) y1 (ubz q pos) z7 y8 y3 H9 L8 L6 j5
  ·exact uB4H (z:=q) (atom11130 q gate.crossEven73x77) (payR12012712000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (uAwc q (by simpa only [q,y0] using prices)) (LF6141 q (by simpa only [q,y0] using prices)) z8 j5 a13 a30 y6 w2 H1 p0 j1 p6 (ugE q bad) y2 z9 y4 y1 z7 H3 y8 y3 z2 H9 L8 D6 L6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBta (z:=q) z8 a19 a30 y6 y7 w2 p0 j1 (ugB q bad) y2 z9 y4 (ukz q fee pos) y1 (ubz q pos) z7 y8 y3 z2 H9 j5
  ·exact uBtb (z:=q) z8 a19 a30 y6 y7 w2 H1 p0 j1 p6 (ugB q bad) y2 z9 y4 y1 z7 H3 y8 y3 z2 H9 j5
 ·by_contra! bad
  have w6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4I (z:=q) y5 y6 w2 z7 (atom4822 q w6) (atom4824 q p3) (LF5206 q (by simpa only [q,y0] using spprices)) (w4 q p3 b.n3) a18 a20 a30 y9 y7 p0 j1 p6 (uhRWide q b.n3 h5) y2 z9 y4 w0 y1 (ubz q pos) j3 y8 z0 y3 z8 H9 j5 L1 J5 G9
  ·exact uB4J (z:=q) (payR12012712000 q (by simpa only [q,y0] using prices)) (payR24011637000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (atom4822 q w6) (atom4824 q p3) (LF6024 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) a18 (w4 q p3 b.n3) (LF5206 q (by simpa only [q,y0] using spprices)) (ulDWide q b.n3 w6) a20 a30 y5 y9 y6 y7 p0 p6 (uhRWide q b.n3 h5) w5 y2 z9 y4 y1 z5 y8 z0 y3 z8 H9 j5 Q0
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4K (z:=q) y5 y9 z8 a13 a30 y6 y7 w2 p0 j1 p6 (ugj q badL) y2 z9 y4 w0 y1 (ubz q pos) z7 y8 y3 H9 L8 j5
  ·exact uB4L (z:=q) (atom11130 q gate.crossEven73x77) (payR12012712000 q (by simpa only [q,y0] using prices)) (payR24011637000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (LF6141 q (by simpa only [q,y0] using prices)) z8 a13 a30 y6 w2 H1 p0 j1 p6 (ugj q badL) y2 z9 y4 w0 y1 z7 H3 y8 y3 H9 L8 D6 j5
theorem uCYJ {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have h3:=tight rfl
 norm_num at h3
 have fine512:=band.fine512 (by decide)
 have S5:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have y5:=udf q b.p15
 have Q1:=uADq q r.hb
 have y9:=udr q b.p10
 have H0:=ug9 q b.p12
 have w8:=uen q r.r4
 have y6:=ueo q b.p11
 have y7:=ueR q b.p17
 have w9:=ueE q r.r6
 have p0:=um3 q cut
 have j1:=un3 q mn
 have p6:=uARy q h3
 have w5:=uej q band.cc
 have y2:=udW q r.dn
 have J8:=ujr q S5
 have w3:=uf5 q r.tn
 have H2:=ugu q r.ht
 have y4:=udy q r.un
 have p7:=ufd q r.ha
 have w0:=ueb q band.cap
 have j0:=ufe q r.sn
 have y1:=udX q b.p9
 have z7:=udY q b.p16
 have j3:=uiN q b.p16
 have z5:=ud3 q b.p8
 have L4:=ujf q b.p13
 have y8:=ueI q band.xx
 have z0:=ueC q b.p14
 have j9:=ug5 q rfl
 have y3:=udh q b.n0
 have z8:=ueh q b.n1
 have z2:=udt q b.n3
 have H9:=uAwf q prices
 have D3:=uAxR q prices
 have S4:=uAf8 q prices
 have D6:=uAyY q prices
 have L6:=uAgS q prices
 have j5:=uAyw q prices
 have J3:=uml q geo.tr.1
 have Q7:=uAvn q band
 have G5:=uCEj q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuX (z:=q) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (ugD147 q (w1 mv.dn bad)) (payR24011637000 q prices) (payR28013795000 q prices) (ujr q S5) (uf5 q r.tn) (ug5 q rfl) (atom6800010 q gate.new6800010) (ugD77a q mv.dn mv.tn (w1 mv.dn bad)) (uz4 q r.r5) H0 w5 z5 (boost77x241112 q spprices) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9046 q band) w0 (uqA q b.hz) j5 (guard77x9640 q gate.nqFour76) (LF6024 q prices) (LF6141 q prices) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFL q band) (atom11 q gate.crossFour73) (ue8 q r.r3) y7 j3 L4 (urv q mv.roof.ldeg) J3 a10 a19 a30 y5 Q1 w8 p0 j1 p6 (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) H2 y4 p7 j0 y1 (ubz q pos) y3 z8 z2 D6 L6
  ·exact uBuY (z:=q) (ugD144 q bad) (payR24011637000 q prices) (payR28013795000 q prices) (ujr q S5) (ug5 q rfl) (atom6800006 q gate.new6800006) (atom6800016 q gate.new6800016) (ugD147 q (w1 mv.dn bad)) (boost77x241112 q spprices) (boost77x241113 q spprices) (BF8051 q band) w3 j5 (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (BF9046 q band) (uqA q b.hz) (LF6024 q prices) (guard77x9640 q gate.nqFour76) (ue8 q r.r3) (ud8 q r.r0) z0 (LF6141 q prices) j1 (uhS q b.p13) y7 J3 Q7 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) a10 a19 a30 y5 Q1 w8 y6 w9 p0 p6 (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) w5 H2 y4 p7 j0 y1 z7 y3 z8 z2 D6 L6
 ·by_contra! bad
  exact uBuZ (z:=q) (payR24011637000 q prices) a19 a30 y5 y9 y6 y7 p0 p6 (ugb q bad) y2 w3 y4 w0 y1 z5 z0 z8 z2 L6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBua (z:=q) (payR12013414000 q prices) (payR24011637000 q prices) (uCL5 q prices) (LF6126 q prices) a19 a30 y5 y9 H0 y6 y7 p0 p6 w5 y2 J8 w3 y4 y1 (ubz q pos) j3 z5 L4 y8 z0 j9 y3 z8 z2 H9 D3 S4 L6 j5 G5 J3 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBub (z:=q) (payR12013414000 q prices) (payR24011637000 q prices) (unh q r.bn) (uCL5 q prices) (LF6126 q prices) (BF8051 q band) a19 a30 y5 y9 y6 y7 p0 p6 w5 y2 J8 w3 y4 y1 z5 y8 z0 j9 y3 z8 z2 H9 D3 S4 L6 j5 Q7 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have h3:=tight rfl
   norm_num at h3
   have fine512:=band.fine512 (by decide)
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have y5:=udf q b.p15
   have w7:=ue8 q r.r3
   have y9:=udr q b.p10
   have p4:=ud8 q r.r0
   have w9:=ueE q r.r6
   have p0:=um3 q cut
   have p6:=uARy q h3
   have j2:=uft q boost0
   have L2:=uiY q bound
   have J1:=uid q gm
   have H7:=ug3 q jn
   have w0:=ueb q band.cap
   have D0:=umJ q ln
   have y1:=udX q b.p9
   have z7:=udY q b.p16
   have z5:=ud3 q b.p8
   have y8:=ueI q band.xx
   have z0:=ueC q b.p14
   have y3:=udh q b.n0
   have z8:=ueh q b.n1
   have D9:=give97 q prices
   have D3:=uAxR q prices
   have S4:=uAf8 q prices
   have Q5:=uCL5 q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBuc (z:=q) (payR12013414000 q prices) (payR24011637000 q prices) (LF6141 q prices) (atom792431 q failB) (atom180567 q failB) (lift78x231906 q prices) (BF9002 q geo.tr.1) (LF6125 q prices) (BF9046 q band) (BF9003 q geo.tr.2) (uz4 q r.r5) (uf5 q r.tn) (atom4817 q failB) (atom4818 q bad8) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (LF6024 q prices) (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (udt q b.n3) (atom3 q bad4) (LF6126 q prices) (uml q geo.tr.1) (uen q r.r4) (un3 q (by have v75:=band.mn;norm_num at v75;exact v75)) (udW q r.dn) (ufd q r.ha) (ufe q r.sn) (uAyw q prices) (uge q lm) (uiE q gn) (atom2 q bad3) (uej q band.cc) (atom7 q bad7) (uAvn q band) (atom6 q bad6) a17 a30 y5 w7 y9 p4 p0 p6 j2 L2 J1 H7 w0 D0 y1 (ubz q pos) z5 y8 z0 y3 z8 D9 D3 S4 Q5
   ·exact uBud (z:=q) (uADr q mv.roof.lphi) (payR12013414000 q prices) (uz4 q r.r5) (payR24011637000 q prices) (uiN q b.p16) (ujf q b.p13) (LF6141 q prices) (atom792431 q failB) (uqG q geo.tr.1) (u2A q geo.tr.1) (uCFI q band) (uAev q geo.tr.2) (bandU791444 q band) (atom180567 q failB) (atom180591 q failB) (atom791719 q failB) (atom792419 q failB) (atom792422 q failB) (gridBand791144 q band) (gridBand791147 q band) (lift78x231906 q prices) (BF9041 q band) (uf5 q r.tn) (atom4817 q failB) (atom4818 q bad8) (un3 q mn) (udt q b.n3) (LF6125 q prices) (LF6024 q prices) (atom3 q bad4) (LF6126 q prices) (uCEj q band) (uen q r.r4) (udW q r.dn) (ufd q r.ha) (ufe q r.sn) (uAyw q prices) (uge q lm) (uiE q gn) (atom2 q bad3) (uej q band.cc) (atom7 q bad7) (uAvn q band) (atom6 q bad6) a17 a30 y5 w7 y9 p4 w9 p0 p6 j2 L2 J1 H7 w0 D0 y1 z7 z5 y8 z0 y3 z8 D9 D3 S4 Q5
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have h3:=tight rfl
   norm_num at h3
   have a10:=atom10 q gate.crossFour68
   have y5:=udf q b.p15
   have y9:=udr q b.p10
   have p4:=ud8 q r.r0
   have y7:=ueR q b.p17
   have w9:=ueE q r.r6
   have p0:=um3 q cut
   have j1:=un3 q mn
   have p6:=uARy q h3
   have y2:=udW q r.dn
   have H2:=ugu q r.ht
   have y4:=udy q r.un
   have H7:=ug3 q jn
   have y1:=udX q b.p9
   have z7:=udY q b.p16
   have z5:=ud3 q b.p8
   have y8:=ueI q band.xx
   have z0:=ueC q b.p14
   have y3:=udh q b.n0
   have z2:=udt q b.n3
   have D9:=give97 q prices
   have L5:=uAwc q prices
   have S4:=uAf8 q prices
   have L6:=uAgS q prices
   by_contra! bad
   exact uBue (z:=q) (ue8 q r.r3) (payR12013414000 q prices) (payR24011637000 q prices) (atom30 q fine512) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (uen q r.r4) (uft q boost0) (uCL5 q prices) (h4 q fit.range) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (uge q lm) (uiE q gn) (atom17 q failB) a10 y5 y9 p4 y7 w9 p0 j1 p6 (ugM q bad) y2 H2 y4 H7 y1 z7 z5 y8 z0 y3 z2 D9 L5 S4 L6
theorem stf64 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have J4:=(band.cut64x73 rfl).2
 have h3:=tight rfl
 norm_num at h3
 have L0:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q L0
 have y5:=udf q b.p15
 have y9:=udr q b.p10
 have y6:=ueo q b.p11
 have y7:=ueR q b.p17
 have w2:=uiy q b.r0
 have H1:=uiz q b.r3
 have p2:=ume q cut
 have h7:=uph q mn
 have J0:=usm q J4
 have p5:=uARq q h3
 have w5:=uej q band.cc
 have y2:=udW q (le_refl 0)
 have z9:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w0:=ueb q band.cap
 have y1:=udX q b.p9
 have z7:=udY q b.p16
 have z5:=ud3 q b.p8
 have H3:=uhS q b.p13
 have y8:=ueI q band.xx
 have j9:=ug5 q rfl
 have y3:=udh q b.n0
 have z8:=ueh q b.n1
 have z2:=udt q b.n3
 have S0:=uAwS q (by simpa only [q,y0] using prices)
 have S1:=uCJ2 q (by simpa only [q,y0] using prices) rfl
 have j7:=uAxg q (by simpa only [q,y0] using prices)
 have J7:=uCLh q (by simpa only [q,y0] using prices)
 have H4:=uCLv q (by simpa only [q,y0] using prices)
 have j4:=uAyg q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  exact uB4M (z:=q) (atom10 q gate.crossFour68) (back77x140559 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR23012920000 q (by simpa only [q,y0] using prices)) (boost77x241066 q (by simpa only [q,mul_zero,add_zero] using prices)) (ueI q band.xx) a19 a65 y5 y9 y6 y7 p2 p5 (ugS q bad) w5 y2 z9 y4 w0 y1 z5 z2 S0 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4N (z:=q) (payR3022282000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (ueh q b.n1) a20 w5 y8 h7 (ueC q b.p14) H4 (BF9015 q band) (BF9016 q band) a9 a65 y5 y9 y6 y7 p2 J0 p5 (uf9 q bad) y2 z9 y4 w0 y1 (ubz q pos) z5 j9 y3 S1 j7 j4
  ·exact uB4O (z:=q) (payR3022282000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (ueh q b.n1) h7 J0 (ueC q b.p14) H4 a20 (BF9015 q band) (BF9016 q band) (BF9008 q band) a9 a65 y5 y9 y6 y7 p2 p5 (uf9 q bad) w5 y2 z9 y4 w0 y1 z5 y8 j9 y3 S1 j7 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4P (z:=q) (boost77x241066 q (by simpa only [q,y0] using prices)) w2 z7 S0 (lift78x231806 q (by simpa only [q,y0] using prices)) w5 (uiN q b.p16) (ueC q b.p14) j7 j4 (LF6025 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF8022 q band) (quadPrice76 q band) a12 h7 a13 (atom34 q bad) a65 y5 y9 y6 y7 p2 p5 y2 z9 y4 w0 y1 (ubz q pos) z5 y3 z2 J7 H4
  ·exact uB4Q (z:=q) (boost77x241066 q (by simpa only [q,y0] using prices)) S0 (atom11130 q gate.crossEven73x77) (lift78x231806 q (by simpa only [q,y0] using prices)) h7 z5 (ueC q b.p14) j7 j4 (LF6025 q (by simpa only [q,y0] using prices)) (uCFM q band) (BF8022 q band) (BF8043 q gate.crossEven75) a12 a13 (atom34 q bad) a65 y5 y9 y6 y7 w2 p2 p5 w5 y2 z9 y4 w0 y1 z7 y3 z2 J7 H4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4R (z:=q) (payR23012920000 q (by simpa only [q,y0] using prices)) (payR3022282000 q (by simpa only [q,y0] using prices)) (rate78i8x148832 q (by simpa only [q,y0] using prices)) (boost77x241066 q (by simpa only [q,y0] using prices)) (ug9 q b.p12) (ujf q b.p13) (guard77x9640 q gate.nqFour76) (BF9002 q geo.tr.1) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) a19 w2 h7 w5 z7 (uiN q b.p16) y8 (ueC q b.p14) (uqA q b.hz) y3 (guard77x9642 q gate.cross22) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF8022 q band) (quadPrice76 q band) (octPrice77 q band) a9 a20 a65 y5 y9 y6 y7 p2 J0 p5 (ugA q bad) y2 z9 y4 w0 y1 (ubz q pos) z5 j9 S1 H4 j4
  ·exact uB4S (z:=q) (atom19 q gate.short41b) (payR23012920000 q (by simpa only [q,y0] using prices)) (payR3022282000 q (by simpa only [q,y0] using prices)) (boost77x241066 q (by simpa only [q,y0] using prices)) (atom8 q gate.cross15) h7 J0 (ueC q b.p14) (uqA q b.hz) y3 (uCFM q band) (BF8022 q band) a9 a20 a65 y5 y9 y6 y7 p2 p5 (ugA q bad) w5 y2 z9 y4 w0 y1 z5 y8 j9 S1 H4 j4
 ·by_contra! bad
  exact uB4T (z:=q) (back77x140559 q (by simpa only [q,y0] using prices)) (payR3022282000 q (by simpa only [q,y0] using prices)) (ueI q band.xx) (lift78x231806 q (by simpa only [q,y0] using prices)) (boost77x241175 q (by simpa only [q,y0] using spprices)) (rate78i8x148832 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF6025 q (by simpa only [q,y0] using prices)) (atom140972 q gate.crossRear9) a12 J7 (ui6 q rfl) (ueC q b.p14) z8 (BF9015 q band) (BF9016 q band) (atom11 q gate.crossFour73) a13 a65 y5 y9 y6 y7 p2 p5 (ugL q bad) w5 y2 y4 w0 y1 z5 y3 j7 H4 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4U (z:=q) (lift78x231806 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x241066 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3022282000 q (by simpa only [q,y0] using prices)) w2 z7 (atom140972 q gate.crossRear9) (payJX539500 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a12 w5 j7 j4 h7 (LF6025 q (by simpa only [q,y0] using prices)) (ueC q b.p14) (BF9015 q band) (BF9016 q band) (BF9017 q gate.crossEven75) a13 a65 y5 y9 y6 y7 p2 p5 (ugK q bad) y2 z9 y4 w0 y1 (ubz q pos) z5 y3 z2 J7 H4
  ·exact uB4V (z:=q) (boost77x241066 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3022282000 q (by simpa only [q,y0] using prices)) (lift78x231806 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) a12 z5 j7 j4 (LF6025 q (by simpa only [q,y0] using prices)) (ueC q b.p14) h7 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9015 q band) (BF9016 q band) (BF9017 q gate.crossEven75) a13 a65 y5 y9 y6 y7 w2 p2 p5 (ugK q bad) w5 y2 z9 y4 w0 y1 z7 y3 z2 J7 H4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4W (z:=q) (atom11130 q gate.crossEven73x77) (lift78x231806 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x241066 q (by simpa only [q,mul_zero,add_zero] using prices)) w2 z7 (payJ304616 q (by simpa only [q,y0] using prices)) a12 (LF6025 q (by simpa only [q,y0] using prices)) w5 j7 j4 (BF9015 q band) (BF9016 q band) (BF9017 q gate.crossEven75) a13 a65 y5 y9 y6 y7 p2 p5 (ugJ q bad) y2 z9 y4 w0 y1 (ubz q pos) z5 y3 z2 J7 H4
  ·exact uB4X (z:=q) (ueC q b.p14) (lift78x231806 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (rate78i8x148836 q (by simpa only [q,mul_zero,add_zero] using prices)) a12 (LF6025 q (by simpa only [q,y0] using prices)) z5 j7 j4 (BF9015 q band) (BF9016 q band) (BF9017 q gate.crossEven75) a13 a65 y5 y9 y6 y7 w2 p2 p5 (ugJ q bad) w5 y2 z9 y4 w0 y1 z7 y3 z2 J7 H4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4Y (z:=q) (atom10 q gate.crossFour68) (back77x140559 q (by simpa only [q,y0] using prices)) (payR23012920000 q (by simpa only [q,y0] using prices)) (payR3022282000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (udt q b.n3) a9 J0 y8 j9 S1 j7 (boost77x241066 q (by simpa only [q,y0] using prices)) (quadPrice76 q band) (octPrice77 q band) y7 w5 y3 (ueC q b.p14) (BF9015 q band) (BF9016 q band) a19 a20 a65 y5 y9 y6 p2 h7 p5 (ugC q bad) y2 z9 y4 w0 y1 (ubz q pos) z5 H4 j4
  ·exact uB4Z (z:=q) (atom10 q gate.crossFour68) (uiy q b.r0) (payR23012920000 q (by simpa only [q,y0] using prices)) (payR3022282000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (uqA q b.hz) (udt q b.n3) (u2A q geo.tr.1) (rect795009 q band) (stairPrice77 q band) a9 y8 j9 S1 j7 (boost77x241066 q (by simpa only [q,y0] using prices)) (boost77x241303 q (by simpa only [q,y0] using spprices)) (quadPrice76 q band) (octPrice77 q band) y3 (ueC q b.p14) (BF9015 q band) (BF9016 q band) a19 a20 a65 y5 y9 y6 y7 p2 p5 (ugC q bad) w5 y2 z9 y4 w0 y1 z5 H4 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4a (z:=q) (atom11130 q gate.crossEven73x77) (back77x140559 q (by simpa only [q,mul_zero,add_zero] using prices)) (usm q J4) (lift78x231806 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3022282000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) a12 a13 a65 y6 y7 w2 p2 h7 (ugE q bad) y2 y4 (ukz q fee pos) y1 (ubz q pos) z7 y3 z2 j7 H4 j4
  ·exact uB4b (z:=q) (atom11130 q gate.crossEven73x77) (back77x140559 q (by simpa only [q,mul_zero,add_zero] using prices)) (usm q J4) (lift78x231806 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3022282000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) a12 a13 a65 y6 y7 w2 H1 p2 h7 p5 (ugE q bad) y2 y4 y1 z7 H3 y3 z2 j7 H4 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtd (z:=q) (rate78i8x148836 q (by simpa only [q,mul_zero,add_zero] using prices)) (usm q J4) (boost77x241066 q (by simpa only [q,mul_zero,add_zero] using prices)) (uf5 q (le_refl 0)) y8 (back77x140559 q (by simpa only [q,mul_zero,add_zero] using prices)) a12 y7 w2 z7 (uqA q b.hz) y3 S0 w5 (BF9019 q band) a19 a65 y5 y9 y6 p2 h7 p5 (ugB q bad) y2 z9 y4 y1 (ubz q pos) z5 z2 j7 H4 j4
  ·exact uBte (z:=q) (rate78i8x148836 q (by simpa only [q,y0] using prices)) (usm q J4) (boost77x241066 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) y8 (back77x140559 q (by simpa only [q,y0] using prices)) (atom10 q gate.crossFour68) H1 H3 (uqA q b.hz) y3 S0 w5 (BF9019 q band) a19 a65 y5 y9 y6 y7 w2 p2 h7 p5 (ugB q bad) y2 z9 y4 y1 z7 z2 j7 H4 j4
 ·by_contra! bad
  have w6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4c (z:=q) (back77x140559 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom19 q gate.short41b) (payR3022282000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (atom4822 q w6) (atom4824 q p3) (ulDWide q b.n3 w6) y7 w5 (w4 q p3 b.n3) (uf5 q le_rfl) (LF5207 q (by simpa only [q,y0] using spprices)) a9 a20 a65 y5 y9 y6 p2 h7 J0 p5 (uhRWide q b.n3 h5) y2 z9 y4 y1 (ubz q pos) z5 j9 y3 z8 S1 j7
  ·exact uB4d (z:=q) (back77x140559 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom19 q gate.short41b) (payR3022282000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (atom4822 q w6) (atom4824 q p3) (ulDWide q b.n3 w6) (ueC q b.p14) (w4 q p3 b.n3) (uf5 q le_rfl) (LF5207 q (by simpa only [q,y0] using spprices)) a9 a20 a65 y5 y9 y6 y7 p2 p5 (uhRWide q b.n3 h5) w5 y2 z9 y4 y1 z5 y8 j9 y3 z8 S1 j7
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4e (z:=q) (usm q J4) (lift78x231806 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x241066 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3022282000 q (by simpa only [q,y0] using prices)) y5 y9 (uf5 q (le_refl 0)) y8 z8 (back77x140559 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom140972 q gate.crossRear9) (umf q badR) w5 j4 (LF6025 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (quadPrice76 q band) a12 z5 a13 a65 y6 y7 w2 p2 h7 p5 (ugj q badL) y2 z9 y4 y1 (ubz q pos) z7 y3 z2 j7 J7 H4
  ·exact uB4f (z:=q) (lift78x231806 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3022282000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) a11 J0 (uf5 q (le_refl 0)) j4 (atom140972 q gate.crossRear9) (quadPrice76 q band) y8 (back77x140559 q (by simpa only [q,mul_zero,add_zero] using prices)) w5 (atom11130 q gate.crossEven73x77) (BF9005 q band) a12 a13 a65 y6 y7 w2 H1 p2 h7 p5 (ugj q badL) y2 z9 y4 y1 z7 H3 y3 z2 j7 J7 H4
theorem movf64 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have J4:=(band.cut64x73 rfl).2
 have h3:=tight rfl
 norm_num at h3
 have L0:=band.triple64x73 rfl
 have S5:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a65:=atom65 q L0
 have y5:=udf q b.p15
 have w7:=ue8 q r.r3
 have y9:=udr q b.p10
 have p4:=ud8 q r.r0
 have w8:=uen q r.r4
 have y6:=ueo q b.p11
 have y7:=ueR q b.p17
 have w9:=ueE q r.r6
 have p2:=ume q cut
 have h7:=uph q mn
 have J0:=usm q J4
 have p5:=uARq q h3
 have w5:=uej q band.cc
 have y2:=udW q r.dn
 have J8:=ujr q S5
 have w3:=uf5 q r.tn
 have H2:=ugu q r.ht
 have y4:=udy q r.un
 have p7:=ufd q r.ha
 have w0:=ueb q band.cap
 have j0:=ufe q r.sn
 have y1:=udX q b.p9
 have z7:=udY q b.p16
 have z5:=ud3 q b.p8
 have y8:=ueI q band.xx
 have z0:=ueC q b.p14
 have j9:=ug5 q rfl
 have y3:=udh q b.n0
 have z8:=ueh q b.n1
 have z2:=udt q b.n3
 have D1:=uAwV q prices
 have Q2:=uCJ3 q prices
 have j7:=uAxg q prices
 have G4:=uCLR q prices
 have j4:=uAyg q prices
 have D7:=uAys q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuf (z:=q) (udr q b.p10) (payR23012920000 q prices) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (payR3022282000 q prices) (rate78i8x148836 q prices) (boost77x241033 q prices) (octPrice77 q band) (atom11 q gate.crossFour73) (uz4 q r.r5) p4 y7 w9 y2 z7 (uiN q b.p16) (ujf q b.p13) (back77x140559 q prices) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) w5 w0 y8 z0 j9 (uCJ2 q prices rfl) j7 (guard77x9640 q gate.nqFour76) (quadPrice76 q band) (LF6009 q prices) a19 (LF5238 q prices) a10 a65 y5 w7 w8 p2 h7 J0 p5 (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) H2 y4 p7 j0 y1 (ubz q pos) y3 z8 z2 Q2 G4 j4
  ·exact uBug (z:=q) (back77x140559 q prices) (payR23012920000 q prices) (udW q r.dn) (payR3022282000 q prices) (rate78i8x148836 q prices) (boost77x241033 q prices) (BF8022 q band) (stairPrice77 q band) (octPrice77 q band) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (atom11 q gate.crossFour73) (BF9016 q band) w0 j9 (uCJ2 q prices rfl) j7 (guard77x9640 q gate.nqFour76) (quadPrice76 q band) (LF6009 q prices) a19 z0 (LF5238 q prices) a10 a65 y5 w7 p4 w8 w9 p2 p5 (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) w5 H2 y4 p7 j0 y1 z7 y8 y3 z8 z2 Q2 G4 j4
 ·by_contra! bad
  exact uBuh (z:=q) w0 z0 a8 a19 a65 y5 y9 y6 y7 p2 p5 (ugb q bad) w5 y2 w3 y4 y1 z5 y8 z8 z2 G4 j4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBui (z:=q) (back77x140559 q prices) (atom19 q gate.short41b) (boost77x241066 q prices) (ugu q r.ht) (payR3022282000 q prices) (payR3023410000 q prices) (payR3023414000 q prices) (LF5240 q prices) (rate78i8x148832 q prices) (rate78i8x148836 q prices) (rate78i8x149320 q prices) (quadPrice76 q band) (LF6009 q prices) (LF6010 q prices) (BF9008 q band) (BF9009 q band) (uCL7 q prices) (LF5239 q prices) a65 y5 y9 y6 y7 p2 p5 w5 y2 J8 w3 y4 w0 (ukz q fee pos) y1 (ubz q pos) z5 y8 j9 z8 z2 D1 j7 j4 D7 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBuj (z:=q) (back77x140559 q prices) (atom19 q gate.short41b) (boost77x241066 q prices) (ugu q r.ht) (payR3022282000 q prices) (payR3023410000 q prices) (payR3023414000 q prices) (LF5240 q prices) (rate78i8x148832 q prices) (rate78i8x148836 q prices) (rate78i8x149320 q prices) (quadPrice76 q band) (LF6009 q prices) (LF6010 q prices) (BF9008 q band) (BF9009 q band) p2 (uCL7 q prices) (LF5239 q prices) a65 y5 y9 y6 y7 p5 w5 y2 J8 w3 y4 w0 y1 z5 y8 z0 j9 z8 z2 D1 j7 j4 D7 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have h3:=tight rfl
   norm_num at h3
   have L0:=band.triple64x73 rfl
   have a17:=atom17 q failB
   have a65:=atom65 q L0
   have y5:=udf q b.p15
   have w7:=ue8 q r.r3
   have y9:=udr q b.p10
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have w9:=ueE q r.r6
   have p2:=ume q cut
   have p5:=uARq q h3
   have j2:=uft q boost0
   have w5:=uej q band.cc
   have y2:=udW q r.dn
   have L2:=uiY q bound
   have J1:=uid q gm
   have p7:=ufd q r.ha
   have H7:=ug3 q jn
   have h8:=uge q lm
   have j0:=ufe q r.sn
   have y1:=udX q b.p9
   have z7:=udY q b.p16
   have y8:=ueI q band.xx
   have z0:=ueC q b.p14
   have y3:=udh q b.n0
   have z2:=udt q b.n3
   have D1:=uAwV q prices
   have D7:=uAys q prices
   have Q6:=uCL7 q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBuk (z:=q) (back77x140559 q prices) (atom180591 q failB) (atom180607 q failB) (ugu q r.ht) (payR3022282000 q prices) (payR3023410000 q prices) (payR3023414000 q prices) (atom791719 q failB) (atom792419 q failB) (atom792422 q failB) (atom792426 q failB) (atom180567 q failB) (quadPrice76 q band) (BF9005 q band) (atom4817 q failB) (atom4818 q bad8) (atom4821 q bad11) (uph q mn) p7 j0 (uiN q b.p16) (LF6251 q prices) z0 (atom0 q bad5) (atom1 q bad1) (uAxg q prices) (uiE q gn) (ueh q b.n1) p4 w9 (uf5 q r.tn) z7 (atom3 q bad4) (ueR q b.p17) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9008 q band) (BF9019 q band) (atom6 q bad6) (uAyg q prices) (LF5240 q prices) (atom2 q bad3) (atom7 q bad7) a17 a65 y5 w7 y9 w8 p2 p5 j2 w5 y2 L2 J1 H7 h8 y1 (ubz q pos) y8 y3 z2 D1 D7 Q6
   ·exact uBul (z:=q) (payR23012920000 q prices) (ugu q r.ht) (payR3022282000 q prices) (payR3023410000 q prices) (payR3023414000 q prices) (atom791719 q failB) (atom792419 q failB) (atom792422 q failB) (atom792426 q failB) (atom180567 q failB) (boost77x241116 q spprices) (boost77x241233 q spprices) (udr q b.p10) (back77x140559 q prices) (rate78i8x149320 q prices) (atom180591 q failB) (atom0 q bad5) (atom1 q bad1) (ueb q band.cap) (ud3 q b.p8) (atom4821 q bad11) (LF6251 q prices) (quadPrice76 q band) (atom4817 q failB) (atom4818 q bad8) (uf5 q r.tn) (ueh q b.n1) (uAxg q prices) p2 (atom6 q bad6) (uAyg q prices) (LF5240 q prices) (atom2 q bad3) (atom7 q bad7) a17 a65 y5 w7 p4 w8 w9 p5 j2 w5 y2 L2 J1 p7 H7 h8 j0 y1 z7 y8 z0 y3 z2 D1 D7 Q6
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have J4:=(band.cut64x73 rfl).2
   have h3:=tight rfl
   norm_num at h3
   have L0:=band.triple64x73 rfl
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q failB
   have a43:=atom43 q fit.area
   have a65:=atom65 q L0
   have y5:=udf q b.p15
   have w7:=ue8 q r.r3
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have w9:=ueE q r.r6
   have p2:=ume q cut
   have h7:=uph q mn
   have J0:=usm q J4
   have p5:=uARq q h3
   have j2:=uft q boost0
   have w5:=uej q band.cc
   have y2:=udW q r.dn
   have J2:=ulq q jt
   have H2:=ugu q r.ht
   have y4:=udy q r.un
   have L3:=uiE q gn
   have p7:=ufd q r.ha
   have w0:=ueb q band.cap
   have h8:=uge q lm
   have j0:=ufe q r.sn
   have y1:=udX q b.p9
   have z7:=udY q b.p16
   have y8:=ueI q band.xx
   have y3:=udh q b.n0
   have S0:=uAwS q prices
   have Q3:=uCJ6 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBum (z:=q) (udr q b.p10) (ud8 q r.r0) (ueE q r.r6) (boost77x241066 q prices) (payR3023410000 q prices) (payR3023414000 q prices) (udY q b.p16) (ueI q band.xx) (udt q b.n3) w5 (uAyg q prices) (uCL7 q prices) (h4 q fit.range) (LF5240 q prices) (ug3 q jn) a8 a17 a43 a65 y5 w7 w8 p2 h7 J0 p5 (ugM q bad) j2 y2 J2 H2 y4 L3 p7 w0 h8 j0 y1 (ubz q pos) y3 S0 Q3
   ·exact uBun (z:=q) (boost77x241066 q prices) (payR3023410000 q prices) (payR3023414000 q prices) (udt q b.n3) (udr q b.p10) (ud3 q b.p8) (uAyg q prices) (uCL7 q prices) (h4 q fit.range) (uCLv q prices) (LF5240 q prices) (ug3 q jn) a8 a17 a43 a65 y5 w7 p4 w8 w9 p2 p5 (ugM q bad) j2 w5 y2 J2 H2 y4 L3 p7 w0 h8 j0 y1 z7 y8 y3 S0 Q3
theorem uDfX {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 1024 d C S74->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have z1:=rebate.1.1
 norm_num at z1
 have j8:=rebate.1.2
 norm_num at j8
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have y5:=udf q b.p15
 have y9:=udr q b.p10
 have y6:=ueo q b.p11
 have y7:=ueR q b.p17
 have w2:=uiy q b.r0
 have H1:=uiz q b.r3
 have z3:=um4 q cut
 have z4:=unM q mn
 have j6:=uARz q j8
 have y2:=udW q (le_refl 0)
 have w3:=uf5 q (le_refl 0)
 have z9:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w0:=ueb q band.cap
 have y1:=udX q b.p9
 have z7:=udY q b.p16
 have z5:=ud3 q b.p8
 have H3:=uhS q b.p13
 have y8:=ueI q band.xx
 have z0:=ueC q b.p14
 have y3:=udh q b.n0
 have z8:=ueh q b.n1
 have z2:=udt q b.n3
 have J9:=give43 q (by simpa only [q,y0] using prices)
 have h6:=give53 q (by simpa only [q,y0] using prices)
 have h9:=give89 q (by simpa only [q,y0] using duo)
 have p1:=uAf6 q (by simpa only [q,y0] using prices)
 have z6:=uwz q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdX (z:=q) a19 y5 y9 y6 y7 z3 z4 (ugS q bad) (ujP q z1 pos) y2 y4 w0 y1 z5 z0 y3 z2 J9 z6
  ·exact uAdY (z:=q) a19 y5 y9 y6 y7 w2 z3 z4 (ugS q bad) (ujQ q z1 neg) y2 y4 w0 y1 z7 z0 y3 z2 J9 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4g (z:=q) w3 (LF5208 q (by simpa only [q,y0] using duo)) (LF5209 q (by simpa only [q,y0] using duo)) a20 a30 y5 y9 y6 z3 z4 j6 (uf9 q bad) (ujP q z1 pos) y2 z9 y4 y1 (ubz q pos) z5 z0 y3 h9 z6
  ·exact uB4h (z:=q) w3 (LF5208 q (by simpa only [q,y0] using duo)) (LF5209 q (by simpa only [q,y0] using duo)) a20 a30 y5 y9 y6 y7 z3 z4 j6 (uf9 q bad) (ujQ q z1 neg) y2 z9 y4 y1 z5 z0 y3 h9 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdZ (z:=q) a13 a30 (atom34 q bad) y5 y9 y6 z3 z4 (ujP q z1 pos) y2 z9 y4 y1 (ubz q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact uAda (z:=q) (atom11130 q gate.crossEven73x77) (uCEk q band) (uCFt q band) a13 a30 (atom34 q bad) y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4i (z:=q) (ueR q b.p17) (atom19 q gate.short41b) (payR3015294000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (LF5208 q (by simpa only [q,y0] using duo)) (LF5209 q (by simpa only [q,y0] using duo)) a18 a30 y5 y9 y6 z3 z4 j6 (ugA q bad) (ujP q z1 pos) y2 w3 y4 y1 (ubz q pos) z5 z0 y3 h9 z6
  ·exact uB4j (z:=q) (uiy q b.r0) (atom19 q gate.short41b) (payR3015294000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (uqA q b.hz) (LF5208 q (by simpa only [q,y0] using duo)) (LF5209 q (by simpa only [q,y0] using duo)) a18 a30 y5 y9 y6 y7 z3 z4 j6 (ugA q bad) (ujQ q z1 neg) y2 w3 y4 y1 z5 z0 y3 h9 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4k (z:=q) (ueR q b.p17) (boost77x241177 q (by simpa only [q,y0] using prices)) (payR3015294000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) y8 p1 (atom140972 q gate.crossRear9) (atom12 q gate.cross3) w3 (LF5208 q (by simpa only [q,y0] using duo)) (LF5209 q (by simpa only [q,y0] using duo)) (atom11 q gate.crossFour73) a13 a30 y5 y9 y6 z3 z4 j6 (ujP q z1 pos) (ugL q bad) y2 z9 y4 y1 (ubz q pos) z5 z0 y3 h9 z6
  ·exact uB4l (z:=q) (uiy q b.r0) (boost77x241177 q (by simpa only [q,y0] using prices)) (payR3015294000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (udY q b.p16) y8 p1 (atom140972 q gate.crossRear9) (atom12 q gate.cross3) w3 (LF5208 q (by simpa only [q,y0] using duo)) (LF5209 q (by simpa only [q,y0] using duo)) (atom11 q gate.crossFour73) a13 a30 y5 y9 y6 y7 z3 z4 j6 (ujQ q z1 neg) (ugL q bad) y2 z9 y4 y1 z5 z0 y3 h9 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdb (z:=q) (uf5 q (le_refl 0)) (payR3015294000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (ueh q b.n1) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (atom12 q gate.cross3) (ug9 q b.p12) y7 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (uCFb q band) (uCFt q band) a13 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugK q bad) y2 z9 y4 y1 (ubz q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact uAdc (z:=q) z8 (boost77x241177 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugK q bad) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdd (z:=q) (ug9 q b.p12) (ueR q b.p17) (uiy q b.r0) (uf5 q (le_refl 0)) (payR3015294000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (uiN q b.p16) (ujf q b.p13) (ueh q b.n1) (uqG q geo.tr.1) (uCFt q band) (atom11130 q gate.crossEven73x77) (uCGD q band) a13 a30 y5 y9 y6 z3 z4 (ugJ q bad) (ujP q z1 pos) y2 z9 y4 y1 (ubz q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact uAde (z:=q) z8 (atom11130 q gate.crossEven73x77) (boost77x241177 q (by simpa only [q,y0] using prices)) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ugJ q bad) (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4m (z:=q) (atom19 q gate.short41b) (payR3015294000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) a18 (LF5208 q (by simpa only [q,y0] using duo)) (LF5209 q (by simpa only [q,y0] using duo)) a20 a30 y5 y9 y6 z3 z4 j6 (ujP q z1 pos) (ugC q bad) y2 w3 y4 y1 (ubz q pos) z5 z0 y3 h9 z6
  ·exact uB4n (z:=q) (atom19 q gate.short41b) (payR3015294000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) a18 (LF5208 q (by simpa only [q,y0] using duo)) (LF5209 q (by simpa only [q,y0] using duo)) a20 a30 y5 y9 y6 y7 w2 z3 z4 j6 (ujQ q z1 neg) (ugC q bad) y2 w3 y4 y1 z7 z0 y3 h9 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4o (z:=q) y8 z8 p1 (uAzG q (by simpa only [q,y0] using prices)) (LF5209 q (by simpa only [q,y0] using duo)) a13 a30 y6 y7 w2 z3 z4 j6 (ujP q z1 pos) (ugE q bad) y2 z9 y4 w0 y1 (ubz q pos) z7 y3 z2 h9 z6
  ·exact uB4p (z:=q) y8 p1 (uAzG q (by simpa only [q,y0] using prices)) (LF5208 q (by simpa only [q,y0] using duo)) (LF5209 q (by simpa only [q,y0] using duo)) a13 a30 y6 y7 w2 H1 z3 z4 j6 (ujQ q z1 neg) (ugE q bad) y2 z9 y4 w0 y1 z7 H3 y3 z2 h9 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAte (z:=q) a19 a30 y5 y9 y6 y7 w2 z3 z4 (ujP q z1 pos) (ugB q bad) y2 y4 y1 z7 y3 z8 z2 h6 z6
  ·exact uAtf (z:=q) a19 a30 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugB q bad) y2 y4 y1 z7 H3 y3 z8 z2 h6 z6
 ·by_contra! bad
  have w6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4q (z:=q) y7 (uqA q b.hz) h6 (atom4822 q w6) (atom4824 q p3) (guard77x9640 q gate.nqFour76) a18 w3 z0 (uAzG q (by simpa only [q,y0] using prices)) (LF5209 q (by simpa only [q,y0] using duo)) (LF5210 q (by simpa only [q,y0] using spduo)) (w4 q p3 b.n3) a20 a30 y5 y9 y6 z3 z4 j6 (ujP q z1 pos) (uhRWide q b.n3 h5) y2 z9 y4 y1 (ubz q pos) z5 y3 z8 h9 z6
  ·exact uB4r (z:=q) (uqA q b.hz) h6 (atom4822 q w6) (atom4824 q p3) (guard77x9640 q gate.nqFour76) a18 w3 z0 (uAzG q (by simpa only [q,y0] using prices)) (LF5209 q (by simpa only [q,y0] using duo)) (LF5210 q (by simpa only [q,y0] using spduo)) (w4 q p3 b.n3) a20 a30 y5 y9 y6 y7 z3 z4 j6 (ujQ q z1 neg) (uhRWide q b.n3 h5) y2 z9 y4 y1 z5 y3 z8 h9 z6
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4s (z:=q) y8 p1 (atom11130 q gate.crossEven73x77) y6 w3 z5 z8 (uAzG q (by simpa only [q,y0] using prices)) (LF5209 q (by simpa only [q,y0] using duo)) a13 a30 y5 y9 y7 z3 z4 j6 (ujP q z1 pos) (ugj q badL) y2 z9 y4 y1 (ubz q pos) z0 y3 z2 h9 z6
  ·exact uB4t (z:=q) y8 p1 (atom11130 q gate.crossEven73x77) w3 z8 (uAzG q (by simpa only [q,y0] using prices)) (LF5209 q (by simpa only [q,y0] using duo)) a13 a30 y6 y7 w2 H1 z3 z4 j6 (ujQ q z1 neg) (ugj q badL) y2 z9 y4 y1 z7 H3 z0 y3 z2 h9 z6
theorem uCYK {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 1024 d C S74->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have z1:=rebate.1.1
 norm_num at z1
 have j8:=rebate.1.2
 norm_num at j8
 have S5:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have S8:=urv q r.r2
 have y5:=udf q b.p15
 have w7:=ue8 q r.r3
 have y9:=udr q b.p10
 have H0:=ug9 q b.p12
 have p4:=ud8 q r.r0
 have w8:=uen q r.r4
 have y6:=ueo q b.p11
 have y7:=ueR q b.p17
 have w9:=ueE q r.r6
 have z3:=um4 q cut
 have z4:=unM q mn
 have j6:=uARz q j8
 have y2:=udW q r.dn
 have J8:=ujr q S5
 have w3:=uf5 q r.tn
 have H2:=ugu q r.ht
 have y4:=udy q r.un
 have S3:=ujs q r.ixn
 have p7:=ufd q r.ha
 have w0:=ueb q band.cap
 have j0:=ufe q r.sn
 have y1:=udX q b.p9
 have z7:=udY q b.p16
 have j3:=uiN q b.p16
 have z5:=ud3 q b.p8
 have L4:=ujf q b.p13
 have y8:=ueI q band.xx
 have z0:=ueC q b.p14
 have j9:=ug5 q rfl
 have y3:=udh q b.n0
 have z8:=ueh q b.n1
 have z2:=udt q b.n3
 have h9:=give89 q duo
 have S2:=uAgi q duo
 have z6:=uwz q prices
 have J3:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuo (z:=q) (ug9 q b.p12) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (ud3 q b.p8) (ugD77a q mv.dn mv.tn (w1 mv.dn bad)) (uz4 q r.r5) y7 j3 L4 J3 j6 (LF5208 q duo) (LF5209 q duo) (guard77x9640 q gate.nqFour76) (atom10 q gate.crossFour68) a19 p7 j0 (uAzG q prices) (atom11 q gate.crossFour73) a30 y5 w7 y9 w8 z3 z4 (ujP q z1 pos) (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) y2 H2 y4 y1 (ubz q pos) z0 y3 z8 z2 z6
  ·exact uAti (z:=q) (ueR q b.p17) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (ugD147 q (w1 mv.dn bad)) (payR28015115000 q prices) (uf5 q r.tn) (atom6800015 q gate.new6800015) (atom6800016 q gate.new6800016) (u2A q geo.tr.1) (gridBand791153 q band) y8 (LF6252 q prices) (boost77x241118 q prices) (uCFt q band) (BF8033 q band) (uCFb q band) (atom10 q gate.crossFour68) a19 (uAzG q prices) (atom11 q gate.crossFour73) a30 y5 w7 p4 w8 w9 z3 z4 (ujQ q z1 neg) (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) y2 H2 y4 p7 j0 y1 z7 z0 y3 z8 z2 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtj (z:=q) a19 y5 y9 y6 y7 z3 z4 (ugb q bad) (ujP q z1 pos) y2 w3 y4 w0 y1 z5 z0 z8 z2 z6
  ·exact uAtk (z:=q) a19 y5 y9 y6 y7 w9 z3 z4 (ugb q bad) (ujQ q z1 neg) y2 w3 y4 S3 w0 y1 z7 z0 z8 z2 z6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBup (z:=q) (uoP q b.r1) y3 (uAzG q prices) (uAAx q prices) (LF5241 q prices) (LF5208 q duo) (LF5209 q duo) a30 S8 y5 y9 H0 y6 y7 z3 z4 j6 (ujP q z1 pos) y2 J8 w3 y4 w0 y1 (ubz q pos) j3 z5 L4 y8 z0 j9 z8 z2 h9 S2 z6 J3 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBuq (z:=q) (uej q band.cc) (BF9010 q band) (uiy q b.r0) z7 y3 (uAzG q prices) (uAAx q prices) J8 j9 (LF5208 q duo) (LF5209 q duo) a30 y5 y9 y6 y7 z3 z4 j6 (ujQ q z1 neg) y2 w3 y4 w0 y1 z5 y8 z0 z8 z2 h9 S2 z6 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have z1:=rebate.1.1
   norm_num at z1
   have j8:=rebate.1.2
   norm_num at j8
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have S8:=urv q r.r2
   have y5:=udf q b.p15
   have w7:=ue8 q r.r3
   have y9:=udr q b.p10
   have G1:=uz4 q r.r5
   have H0:=ug9 q b.p12
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have y7:=ueR q b.p17
   have w9:=ueE q r.r6
   have z3:=um4 q cut
   have z4:=unM q mn
   have j6:=uARz q j8
   have j2:=uft q boost0
   have L2:=uiY q bound
   have J1:=uid q gm
   have p7:=ufd q r.ha
   have H7:=ug3 q jn
   have D0:=umJ q ln
   have j0:=ufe q r.sn
   have y1:=udX q b.p9
   have z7:=udY q b.p16
   have j3:=uiN q b.p16
   have z5:=ud3 q b.p8
   have L4:=ujf q b.p13
   have y8:=ueI q band.xx
   have z0:=ueC q b.p14
   have y3:=udh q b.n0
   have z8:=ueh q b.n1
   have z2:=udt q b.n3
   have h9:=give89 q duo
   have S2:=uAgi q duo
   have z6:=uwz q prices
   have J3:=uml q geo.tr.1
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBur (z:=q) (uf5 q r.tn) (uiE q gn) (atom4817 q failB) (udW q r.dn) (LF5241 q prices) (LF5208 q duo) (LF5209 q duo) (uge q lm) (atom3 q bad4) a17 a30 S8 w7 G1 H0 y7 z3 z4 j6 (ujP q z1 pos) j2 L2 J1 p7 H7 D0 j0 y1 (ubz q pos) j3 z5 L4 y8 z0 y3 z8 z2 h9 S2 z6 J3
   ·exact uBus (z:=q) (atom180607 q failB) (atom180627 q failB) (atom7 q bad7) (uf5 q r.tn) (uiE q gn) (atom4817 q failB) (LF6252 q prices) (uCFb q band) w7 (udW q r.dn) (uAzG q prices) (LF5241 q prices) (LF5208 q duo) (LF5209 q duo) (uge q lm) (atom3 q bad4) a17 a30 y5 y9 p4 w8 w9 z3 z4 j6 (ujQ q z1 neg) j2 L2 J1 H7 D0 y1 z7 z5 y8 z0 y3 z8 z2 h9 S2 z6
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have z1:=rebate.1.1
   norm_num at z1
   have j8:=rebate.1.2
   norm_num at j8
   have a17:=atom17 q failB
   have a20:=atom20 q gate.wr72
   have a43:=atom43 q fit.area
   have y5:=udf q b.p15
   have w7:=ue8 q r.r3
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have w9:=ueE q r.r6
   have z3:=um4 q cut
   have z4:=unM q mn
   have j6:=uARz q j8
   have S9:=unh q r.bn
   have j2:=uft q boost0
   have y2:=udW q r.dn
   have w3:=uf5 q r.tn
   have J2:=ulq q jt
   have y4:=udy q r.un
   have L3:=uiE q gn
   have p7:=ufd q r.ha
   have w0:=ueb q band.cap
   have h8:=uge q lm
   have j0:=ufe q r.sn
   have y1:=udX q b.p9
   have z7:=udY q b.p16
   have y8:=ueI q band.xx
   have z0:=ueC q b.p14
   have y3:=udh q b.n0
   have S2:=uAgi q duo
   have z6:=uwz q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBut (z:=q) a17 a20 a43 y5 w7 w8 z3 z4 j6 (ujP q z1 pos) (ugM q bad) S9 j2 y2 w3 J2 y4 L3 w0 h8 y1 y8 z0 y3 S2 z6
   ·exact uBuu (z:=q) a17 a20 a43 y5 w7 p4 w8 w9 z3 z4 j6 (ujQ q z1 neg) (ugM q bad) j2 y2 J2 y4 L3 p7 w0 h8 j0 y1 z7 y8 z0 y3 S2 z6
theorem uDfY {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 1024 d C S74->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have z1:=rebate.1.1
 norm_num at z1
 have j8:=rebate.1.2
 norm_num at j8
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have y5:=udf q b.p15
 have y9:=udr q b.p10
 have y6:=ueo q b.p11
 have y7:=ueR q b.p17
 have w2:=uiy q b.r0
 have H1:=uiz q b.r3
 have z3:=um4 q cut
 have z4:=unM q mn
 have y2:=udW q (le_refl 0)
 have w3:=uf5 q (le_refl 0)
 have z9:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w0:=ueb q band.cap
 have y1:=udX q b.p9
 have z7:=udY q b.p16
 have z5:=ud3 q b.p8
 have H3:=uhS q b.p13
 have y8:=ueI q band.xx
 have z0:=ueC q b.p14
 have j9:=ug5 q rfl
 have y3:=udh q b.n0
 have z8:=ueh q b.n1
 have z2:=udt q b.n3
 have J9:=give43 q (by simpa only [q,y0] using prices)
 have h6:=give53 q (by simpa only [q,y0] using prices)
 have L7:=uAwb q (by simpa only [q,y0] using duo)
 have H8:=uAwg q (by simpa only [q,y0] using duo)
 have G3:=uCJT q (by simpa only [q,y0] using duo) rfl
 have p1:=uAf6 q (by simpa only [q,y0] using prices)
 have h0:=uAzG q (by simpa only [q,y0] using prices)
 have z6:=uwz q (by simpa only [q,y0] using prices)
 have S7:=uCFt q band
 have G0:=uAvf q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdX (z:=q) a19 y5 y9 y6 y7 z3 z4 (ugS q bad) (ujP q z1 pos) y2 y4 w0 y1 z5 z0 y3 z2 J9 z6
  ·exact uAdY (z:=q) a19 y5 y9 y6 y7 w2 z3 z4 (ugS q bad) (ujQ q z1 neg) y2 y4 w0 y1 z7 z0 y3 z2 J9 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4u (z:=q) h6 (usA q geo.tr.2) (uCFb q band) a18 w3 z8 (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) y7 S7 (BF9002 q geo.tr.1) a20 a30 y5 y9 y6 z3 z4 (uf9 q bad) (ujP q z1 pos) y2 z9 y4 y1 (ubz q pos) z5 y8 z0 y3 H8 h0
  ·exact uB4v (z:=q) (payR3015294000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) z6 (LF6218 q (by simpa only [q,y0] using duo)) a18 a30 a9 a20 y5 y9 y6 y7 w2 z3 z4 (uAR0 q j8 neg) (uf9 q bad) (ujQ q z1 neg) y2 w3 y4 y1 z7 y8 j9 y3 z8 h6 L7 G3 h0 S7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdZ (z:=q) a13 a30 (atom34 q bad) y5 y9 y6 z3 z4 (ujP q z1 pos) y2 z9 y4 y1 (ubz q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact uAda (z:=q) (atom11130 q gate.crossEven73x77) (uCEk q band) (uCFt q band) a13 a30 (atom34 q bad) y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4w (z:=q) (atom19 q gate.short41b) (payR3015294000 q (by simpa only [q,y0] using prices)) a9 (ug9 q b.p12) y7 (uiN q b.p16) (ujf q b.p13) (uqA q b.hz) (BF9002 q geo.tr.1) h0 a18 a30 y5 y9 y6 z3 z4 (ugA q bad) (ujP q z1 pos) y2 w3 y4 y1 (ubz q pos) z5 y8 z0 y3 H8 z6
  ·exact uB4x (z:=q) (atom19 q gate.short41b) (payR3015294000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (LF6218 q (by simpa only [q,y0] using duo)) (LF6252 q (by simpa only [q,y0] using prices)) (uCGD q band) h0 a18 a30 y5 y9 y6 y7 w2 z3 z4 (ugA q bad) (ujQ q z1 neg) y2 w3 y4 y1 z7 y8 z0 y3 H8 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB4y (z:=q) (payR3015294000 q (by simpa only [q,y0] using prices)) (ug9 q b.p12) y7 (uiN q b.p16) (ujf q b.p13) (LF6218 q (by simpa only [q,y0] using duo)) (uCGD q band) (BF9002 q geo.tr.1) p1 (atom140972 q gate.crossRear9) h6 (LF6252 q (by simpa only [q,y0] using prices)) (uCFb q band) (atom12 q gate.cross3) w3 z8 (atom11 q gate.crossFour73) a13 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugL q bad) y2 y4 y1 (ubz q pos) z5 y8 z0 y3 H8 h0 z6
  ·exact uB4z (z:=q) (payR3015294000 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) a9 z9 (LF6218 q (by simpa only [q,y0] using duo)) (boost77x241177 q (by simpa only [q,y0] using prices)) p1 (atom140972 q gate.crossRear9) h6 (LF6252 q (by simpa only [q,y0] using prices)) (uCFb q band) S7 (BF8033 q band) (atom12 q gate.cross3) w3 z8 (atom11 q gate.crossFour73) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugL q bad) y2 y4 y1 z7 y8 z0 y3 H8 h0 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdb (z:=q) (uf5 q (le_refl 0)) (payR3015294000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (ueh q b.n1) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (atom12 q gate.cross3) (ug9 q b.p12) y7 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (uCFb q band) S7 a13 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugK q bad) y2 z9 y4 y1 (ubz q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact uAdc (z:=q) z8 (boost77x241177 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugK q bad) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdd (z:=q) (ug9 q b.p12) (ueR q b.p17) (uiy q b.r0) (uf5 q (le_refl 0)) (payR3015294000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (uiN q b.p16) (ujf q b.p13) (ueh q b.n1) (uqG q geo.tr.1) (uCFt q band) (atom11130 q gate.crossEven73x77) (uCGD q band) a13 a30 y5 y9 y6 z3 z4 (ugJ q bad) (ujP q z1 pos) y2 z9 y4 y1 (ubz q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact uAde (z:=q) z8 (atom11130 q gate.crossEven73x77) (boost77x241177 q (by simpa only [q,y0] using prices)) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ugJ q bad) (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB40 (z:=q) (atom19 q gate.short41b) (payR3015294000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) h0 a18 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugC q bad) y2 w3 y4 y1 (ubz q pos) z5 y8 z0 y3 H8 z6
  ·exact uB41 (z:=q) (atom19 q gate.short41b) (payR3015294000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) h0 a18 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugC q bad) y2 w3 y4 y1 z7 y8 z0 y3 H8 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB42 (z:=q) w0 z8 a30 a13 y6 y7 w2 z3 z4 (ujP q z1 pos) (ugE q bad) y2 y4 y1 (ubz q pos) z7 y8 y3 z2 L7 H8 p1 h0 z6
  ·exact uB43 (z:=q) w0 z8 a30 a13 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugE q bad) y2 y4 y1 z7 H3 y8 y3 z2 L7 H8 p1 h0 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtf (z:=q) w3 a30 z8 a19 y5 y9 y6 y7 w2 z3 z4 (ujP q z1 pos) (ugB q bad) y2 y4 y1 z7 y8 y3 z2 h6 L7 h0 z6
  ·exact uBtg (z:=q) w3 a30 z8 a19 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugB q bad) y2 y4 y1 z7 H3 y8 y3 z2 h6 L7 h0 z6
 ·by_contra! bad
  have w6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB44 (z:=q) y7 (uqA q b.hz) h6 (atom4822 q w6) (atom4824 q p3) (guard77x9640 q gate.nqFour76) z0 a18 a30 (LF5210 q (by simpa only [q,y0] using spduo)) (w4 q p3 b.n3) H8 a9 a20 y5 y9 y6 z3 z4 (uAZk q j8 pos) (ujP q z1 pos) (uhRWide q b.n3 h5) y2 w3 z9 y4 y1 (ubz q pos) z5 y8 j9 y3 z8 L7 G3 h0 G0
  ·exact uB45 (z:=q) (uqA q b.hz) (atom4822 q w6) (atom4824 q p3) (guard77x9640 q gate.nqFour76) z0 a18 a30 (LF5210 q (by simpa only [q,y0] using spduo)) (w4 q p3 b.n3) H8 a9 a20 y5 y9 y6 y7 z3 z4 (uAR0 q j8 neg) (ujQ q z1 neg) (uhRWide q b.n3 h5) y2 w3 z9 y4 y1 z5 y8 j9 y3 z8 h6 L7 G3 h0 G0
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB46 (z:=q) z0 (ui6 q rfl) w3 a30 a13 y6 y7 z3 z4 (ujP q z1 pos) (ugj q badL) y2 y4 y1 (ubz q pos) z5 y8 y3 z2 L7 H8 p1 h0 z6
  ·exact uB47 (z:=q) z0 z8 (ui6 q rfl) w3 a30 a13 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugj q badL) y2 y4 y1 z7 H3 y8 y3 z2 L7 H8 p1 h0 z6
theorem uCYL {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 1024 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 1024 d C S74->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have z1:=rebate.1.1
 norm_num at z1
 have j8:=rebate.1.2
 norm_num at j8
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have y5:=udf q b.p15
 have w7:=ue8 q r.r3
 have y9:=udr q b.p10
 have H0:=ug9 q b.p12
 have p4:=ud8 q r.r0
 have w8:=uen q r.r4
 have y6:=ueo q b.p11
 have y7:=ueR q b.p17
 have w9:=ueE q r.r6
 have G2:=uk5 q r.r7
 have z3:=um4 q cut
 have z4:=unM q mn
 have Q8:=ury q ri
 have y2:=udW q r.dn
 have w3:=uf5 q r.tn
 have H2:=ugu q r.ht
 have y4:=udy q r.un
 have S3:=ujs q r.ixn
 have p7:=ufd q r.ha
 have w0:=ueb q band.cap
 have j0:=ufe q r.sn
 have y1:=udX q b.p9
 have z7:=udY q b.p16
 have j3:=uiN q b.p16
 have z5:=ud3 q b.p8
 have y8:=ueI q band.xx
 have z0:=ueC q b.p14
 have y3:=udh q b.n0
 have z8:=ueh q b.n1
 have z2:=udt q b.n3
 have h6:=give53 q prices
 have L7:=uAwb q duo
 have H8:=uAwg q duo
 have D2:=uAxK q duo
 have D4:=uAx5 q prices
 have Q4:=uCL4 q duo
 have h0:=uAzG q prices
 have z6:=uwz q prices
 have H6:=uAAx q prices
 have D8:=uww q geo.tr.2
 have J5:=uws q geo.tr.1
 have L9:=usA q geo.tr.2
 have S6:=uCEk q band
 have J6:=u2A q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuv (z:=q) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (boost77x241118 q prices) (payR28015115000 q prices) (ueI q band.xx) (LF6252 q prices) (uCGD q band) (uz4 q r.r5) y7 j3 (ujf q b.p13) (BF9002 q geo.tr.1) (uqA q b.hz) (guard77x9640 q gate.nqFour76) a10 a19 a30 y5 w7 w8 z3 z4 (ujP q z1 pos) (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) H2 y4 p7 j0 y1 (ubz q pos) z0 y3 z8 z2 h0
  ·exact uBuw (z:=q) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (ugD147 q (w1 mv.dn bad)) (payR28015115000 q prices) (uqA q b.hz) (give53 q prices) (atom6800010 q gate.new6800010) (uwz q prices) (uCFt q band) (half1024Top79 q band) y8 (LF6218 q duo) (boost77x241118 q prices) (atom11 q gate.crossFour73) (uCFb q band) a10 a19 a30 y5 w7 p4 w8 w9 z3 z4 (ujQ q z1 neg) (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) H2 y4 p7 j0 y1 z7 z0 y3 z8 z2 h0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBux (z:=q) a19 y5 y9 y6 y7 z3 z4 (ugb q bad) (ujP q z1 pos) y2 w3 y4 w0 y1 z5 z0 z8 z2 h0
  ·exact uBuy (z:=q) a19 y5 y9 y6 y7 w9 z3 z4 (ugb q bad) (ujQ q z1 neg) y2 w3 y4 S3 w0 y1 z7 z0 z8 z2 h0
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuz (z:=q) (boost77x39673 q duo) H0 (uiy q b.r0) (uoP q b.r1) z7 D4 (LF5241 q prices) (LF6217 q duo) (BF9010 q band) y3 (LF5242 q duo) h6 Q4 S6 a30 y5 y9 y6 y7 z3 z4 (uAZk q j8 pos) (ujP q z1 pos) Q8 y2 w3 y4 w0 y1 (ubz q pos) j3 z5 y8 z0 z8 z2 L7 H8 D2 h0 z6 H6 J5 L9 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBu0 (z:=q) (boost77x241177 q prices) (payR28015115000 q prices) (boost77x39673 q duo) (half77 q band) (LF6217 q duo) (LF6218 q duo) S6 (BF9010 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF6219 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6220 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6221 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6222 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6223 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF6224 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6225 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (LF6226 q J75 jf75 jp75)))) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5242 q duo) (uiy q b.r0) z6 (u3s q boostT) (LF5243 q duo) (LF5241 q prices) z5 (uhS q b.p13) S6 (BF8020 q mv.roof.sh) (BF8033 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl (LF5244j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d=>exact(Or.inr (Or.inl (LF5245j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr (LF5246j q J75 jf75 jp75)))) a30 y5 y9 H0 y6 y7 w9 G2 z3 z4 (uAR0 q j8 neg) (ujQ q z1 neg) y2 w3 y4 S3 w0 y1 z7 j3 y8 z0 y3 z8 z2 h6 L7 H8 D2 D4 Q4 h0 H6 S6 J6 D8 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have z1:=rebate.1.1
   norm_num at z1
   have j8:=rebate.1.2
   norm_num at j8
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have S8:=urv q r.r2
   have y5:=udf q b.p15
   have w7:=ue8 q r.r3
   have G1:=uz4 q r.r5
   have H0:=ug9 q b.p12
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have y7:=ueR q b.p17
   have w9:=ueE q r.r6
   have z3:=um4 q cut
   have z4:=unM q mn
   have j2:=uft q boost0
   have y2:=udW q r.dn
   have L2:=uiY q bound
   have L3:=uiE q gn
   have p7:=ufd q r.ha
   have H7:=ug3 q jn
   have h8:=uge q lm
   have j0:=ufe q r.sn
   have y1:=udX q b.p9
   have z7:=udY q b.p16
   have j3:=uiN q b.p16
   have z5:=ud3 q b.p8
   have L4:=ujf q b.p13
   have y8:=ueI q band.xx
   have y3:=udh q b.n0
   have z2:=udt q b.n3
   have D2:=uAxK q duo
   have D4:=uAx5 q prices
   have z6:=uwz q prices
   have H6:=uAAx q prices
   have J3:=uml q geo.tr.1
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBu1 (z:=q) (atom180627 q failB) (boost77x241118 q prices) (atom792431 q failB) (uAzG q prices) (LF6252 q prices) (boost77x39673 q duo) (ueC q b.p14) (atom4817 q failB) (uCL4 q duo) (usA q geo.tr.2) (BF9010 q band) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5241 q prices) (LF5242 q duo) (uid q gm) (ueh q b.n1) (atom3 q bad4) a17 a30 S8 w7 G1 H0 y7 z3 z4 (uAZk q j8 pos) (ujP q z1 pos) j2 y2 L2 L3 p7 H7 h8 j0 y1 (ubz q pos) j3 z5 L4 y8 y3 z2 D2 D4 z6 H6 J3
   ·exact uBu2 (z:=q) (boost77x241118 q prices) (atom792431 q failB) (uAzG q prices) (atom180607 q failB) (atom180627 q failB) (half77 q band) (umJ q ln) (ueh q b.n1) (LF6218 q duo) (boost77x39673 q duo) (atom4817 q failB) (udr q b.p10) (LF5243 q duo) (LF5241 q prices) (uid q gm) (atom6 q bad6) (LF5242 q duo) (BF8033 q band) (atom3 q bad4) a17 a30 y5 w7 p4 w8 w9 z3 z4 (uAR0 q j8 neg) (ujQ q z1 neg) j2 y2 L2 L3 p7 H7 h8 j0 y1 z7 y8 y3 z2 D2 D4 z6 H6
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have z1:=rebate.1.1
   norm_num at z1
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have y5:=udf q b.p15
   have w7:=ue8 q r.r3
   have y9:=udr q b.p10
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have w9:=ueE q r.r6
   have z3:=um4 q cut
   have z4:=unM q mn
   have S9:=unh q r.bn
   have j2:=uft q boost0
   have y2:=udW q r.dn
   have J2:=ulq q jt
   have y4:=udy q r.un
   have L3:=uiE q gn
   have p7:=ufd q r.ha
   have w0:=ueb q band.cap
   have h8:=uge q lm
   have j0:=ufe q r.sn
   have y1:=udX q b.p9
   have z7:=udY q b.p16
   have y8:=ueI q band.xx
   have z0:=ueC q b.p14
   have y3:=udh q b.n0
   have z2:=udt q b.n3
   have z6:=uwz q prices
   have H6:=uAAx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBu3 (z:=q) a17 a19 y5 w7 y9 w8 z3 z4 (ujP q z1 pos) (ugM q bad) S9 j2 y2 J2 y4 L3 w0 h8 y1 y8 z0 y3 z2 z6 H6
   ·exact uAtl (z:=q) a17 a19 y5 w7 p4 w8 w9 z3 z4 (ujQ q z1 neg) (ugM q bad) j2 y2 J2 y4 L3 p7 w0 h8 j0 y1 z7 y8 z0 y3 z2 z6 H6
theorem uDfZ {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 1024 d C S74->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have z1:=rebate.1.1
 norm_num at z1
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have y5:=udf q b.p15
 have y9:=udr q b.p10
 have y6:=ueo q b.p11
 have y7:=ueR q b.p17
 have w2:=uiy q b.r0
 have H1:=uiz q b.r3
 have z3:=um4 q cut
 have z4:=unM q mn
 have y2:=udW q (le_refl 0)
 have w3:=uf5 q (le_refl 0)
 have z9:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w0:=ueb q band.cap
 have y1:=udX q b.p9
 have z7:=udY q b.p16
 have z5:=ud3 q b.p8
 have H3:=uhS q b.p13
 have y8:=ueI q band.xx
 have z0:=ueC q b.p14
 have y3:=udh q b.n0
 have z8:=ueh q b.n1
 have z2:=udt q b.n3
 have J9:=give43 q (by simpa only [q,y0] using prices)
 have h6:=give53 q (by simpa only [q,y0] using prices)
 have H5:=uAwi q (by simpa only [q,y0] using duo)
 have p1:=uAf6 q (by simpa only [q,y0] using prices)
 have z6:=uwz q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdX (z:=q) a19 y5 y9 y6 y7 z3 z4 (ugS q bad) (ujP q z1 pos) y2 y4 w0 y1 z5 z0 y3 z2 J9 z6
  ·exact uAdY (z:=q) a19 y5 y9 y6 y7 w2 z3 z4 (ugS q bad) (ujQ q z1 neg) y2 y4 w0 y1 z7 z0 y3 z2 J9 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB48 (z:=q) (uiz q b.r3) (uf5 q (le_refl 0)) (payR3015294000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (uqA q b.hz) a18 (ug9 q b.p12) y7 (uiN q b.p16) (ujf q b.p13) z8 (uAzG q (by simpa only [q,y0] using prices)) (LF6252 q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (uCFb q band) (uCFt q band) a20 a30 y5 y9 y6 z3 z4 (uf9 q bad) (ujP q z1 pos) y2 z9 y4 y1 (ubz q pos) z5 y8 z0 y3 H5 z6
  ·exact uB49 (z:=q) (payR3015294000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (rate78i6x186296 q duo) a18 w3 (LF6252 q (by simpa only [q,y0] using prices)) z8 (uAzG q (by simpa only [q,y0] using prices)) (BF9010 q band) a20 a30 y5 y9 y6 y7 w2 z3 z4 (uf9 q bad) (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 H5 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdZ (z:=q) a13 a30 (atom34 q bad) y5 y9 y6 z3 z4 (ujP q z1 pos) y2 z9 y4 y1 (ubz q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact uAda (z:=q) (atom11130 q gate.crossEven73x77) (uCEk q band) (uCFt q band) a13 a30 (atom34 q bad) y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5A (z:=q) (atom19 q gate.short41b) (payR3015294000 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) (ug9 q b.p12) y7 (uiN q b.p16) (ujf q b.p13) (uqA q b.hz) (BF9002 q geo.tr.1) a18 a30 y5 y9 y6 z3 z4 (ugA q bad) (ujP q z1 pos) y2 w3 y4 y1 (ubz q pos) z5 y8 z0 y3 H5 z6
  ·exact uB5B (z:=q) (atom19 q gate.short41b) (payR3015294000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (LF6252 q (by simpa only [q,y0] using prices)) (uCGD q band) a18 a30 y5 y9 y6 y7 w2 z3 z4 (ugA q bad) (ujQ q z1 neg) y2 w3 y4 y1 z7 y8 z0 y3 H5 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5C (z:=q) (payR3015294000 q (by simpa only [q,y0] using prices)) (give43 q (by simpa only [q,y0] using prices)) (ug9 q b.p12) y7 (uiN q b.p16) (ujf q b.p13) p1 (LF6252 q (by simpa only [q,y0] using prices)) (uCGD q band) (BF9002 q geo.tr.1) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (atom12 q gate.cross3) (atom11 q gate.crossFour73) a13 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugL q bad) y2 z9 y4 y1 (ubz q pos) z5 y8 z0 y3 H5 z6
  ·exact uB5D (z:=q) (payR3015294000 q (by simpa only [q,y0] using prices)) p1 (rate78i6x186296 q (by simpa only [q,y0] using duo)) (uCGD q band) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (atom12 q gate.cross3) w3 (uAzG q (by simpa only [q,y0] using prices)) (LF6252 q (by simpa only [q,y0] using prices)) (uCFb q band) (uCFt q band) (BF8033 q band) (atom11 q gate.crossFour73) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugL q bad) y2 z9 y4 y1 z7 y8 z0 y3 H5 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdb (z:=q) (uf5 q (le_refl 0)) (payR3015294000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (ueh q b.n1) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (atom12 q gate.cross3) (ug9 q b.p12) y7 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (uCFb q band) (uCFt q band) a13 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugK q bad) y2 z9 y4 y1 (ubz q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact uAdc (z:=q) z8 (boost77x241177 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugK q bad) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdd (z:=q) (ug9 q b.p12) (ueR q b.p17) (uiy q b.r0) (uf5 q (le_refl 0)) (payR3015294000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (uiN q b.p16) (ujf q b.p13) (ueh q b.n1) (uqG q geo.tr.1) (uCFt q band) (atom11130 q gate.crossEven73x77) (uCGD q band) a13 a30 y5 y9 y6 z3 z4 (ugJ q bad) (ujP q z1 pos) y2 z9 y4 y1 (ubz q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact uAde (z:=q) z8 (atom11130 q gate.crossEven73x77) (boost77x241177 q (by simpa only [q,y0] using prices)) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ugJ q bad) (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5E (z:=q) (atom19 q gate.short41b) (payR3015294000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) a20 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugC q bad) y2 w3 y4 y1 (ubz q pos) z5 y8 z0 y3 H5 z6
  ·exact uB5F (z:=q) (atom19 q gate.short41b) (payR3015294000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) a18 a20 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugC q bad) y2 w3 y4 y1 z7 y8 z0 y3 H5 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5G (z:=q) (atom140972 q gate.crossRear9) (payR3015294000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (uAf6 q (by simpa only [q,y0] using prices)) (uAzG q (by simpa only [q,y0] using prices)) a13 a30 y6 y7 w2 z3 z4 (ujP q z1 pos) (ugE q bad) y2 z9 y4 w0 y1 (ubz q pos) z7 y8 y3 z2 H5 z6
  ·exact uB5H (z:=q) (atom11 q gate.crossFour73) (boost77x241177 q (by simpa only [q,y0] using prices)) (payR3015294000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (give53 q (by simpa only [q,y0] using prices)) (uAzG q (by simpa only [q,y0] using prices)) a13 a30 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugE q bad) y2 z9 y4 w0 y1 z7 H3 y8 y3 z2 H5 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAte (z:=q) a19 a30 y5 y9 y6 y7 w2 z3 z4 (ujP q z1 pos) (ugB q bad) y2 y4 y1 z7 y3 z8 z2 h6 z6
  ·exact uAtf (z:=q) a19 a30 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugB q bad) y2 y4 y1 z7 H3 y3 z8 z2 h6 z6
 ·by_contra! bad
  have w6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5I (z:=q) h6 (atom4822 q w6) (atom4824 q p3) (LF6252 q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) y7 (BF9002 q geo.tr.1) (ulDWide q b.n3 w6) a18 z0 (uAzG q (by simpa only [q,y0] using prices)) (LF5210 q (by simpa only [q,y0] using spduo)) a20 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (uhRWide q b.n3 h5) y2 z9 y4 y1 (ubz q pos) z5 y8 y3 z8 H5 z6
  ·exact uB5J (z:=q) (atom4822 q w6) (atom4824 q p3) h6 (ulDWide q b.n3 w6) a18 z0 (uAzG q (by simpa only [q,y0] using prices)) (LF5210 q (by simpa only [q,y0] using spduo)) a20 a30 y5 y9 y6 y7 z3 z4 (ujQ q z1 neg) (uhRWide q b.n3 h5) y2 z9 y4 y1 z5 y8 y3 z8 H5 z6
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5K (z:=q) (atom140972 q gate.crossRear9) (payR3015294000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (give53 q (by simpa only [q,y0] using prices)) (uAzG q (by simpa only [q,y0] using prices)) a13 a30 y5 y9 y7 z3 z4 (ujP q z1 pos) (ugj q badL) y2 z9 y4 y1 (ubz q pos) y8 z0 y3 z2 H5 z6
  ·exact uB5L (z:=q) z8 p1 (atom11130 q gate.crossEven73x77) a13 a30 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugj q badL) y2 z9 y4 y1 z7 H3 y8 z0 y3 z2 H5 z6
theorem uCYM {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 1024 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 1024 d C S74->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have z1:=rebate.1.1
 norm_num at z1
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have y5:=udf q b.p15
 have w7:=ue8 q r.r3
 have y9:=udr q b.p10
 have H0:=ug9 q b.p12
 have p4:=ud8 q r.r0
 have w8:=uen q r.r4
 have y6:=ueo q b.p11
 have y7:=ueR q b.p17
 have w9:=ueE q r.r6
 have G2:=uk5 q r.r7
 have z3:=um4 q cut
 have z4:=unM q mn
 have y2:=udW q r.dn
 have w3:=uf5 q r.tn
 have H2:=ugu q r.ht
 have y4:=udy q r.un
 have S3:=ujs q r.ixn
 have p7:=ufd q r.ha
 have w0:=ueb q band.cap
 have j0:=ufe q r.sn
 have y1:=udX q b.p9
 have z7:=udY q b.p16
 have j3:=uiN q b.p16
 have z5:=ud3 q b.p8
 have y8:=ueI q band.xx
 have z0:=ueC q b.p14
 have y3:=udh q b.n0
 have z8:=ueh q b.n1
 have z2:=udt q b.n3
 have H5:=uAwi q duo
 have D5:=uAyI q duo
 have z6:=uwz q prices
 have H6:=uAAx q prices
 have D8:=uww q geo.tr.2
 have G6:=uATZ q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBu4 (z:=q) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (boost77x241118 q prices) (payR28015115000 q prices) (LF6252 q prices) (uCGD q band) (uz4 q r.r5) y7 j3 (ujf q b.p13) (BF9002 q geo.tr.1) y8 H5 (guard77x9640 q gate.nqFour76) (atom10 q gate.crossFour68) a19 p7 j0 (uAzG q prices) (atom11 q gate.crossFour73) a30 y5 w7 p4 w8 z3 z4 (ujP q z1 pos) (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) y2 H2 y4 y1 (ubz q pos) z5 z0 y3 z8 z2 z6
  ·exact uAti (z:=q) (ueR q b.p17) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (ugD147 q (w1 mv.dn bad)) (payR28015115000 q prices) (uf5 q r.tn) (atom6800015 q gate.new6800015) (atom6800016 q gate.new6800016) (u2A q geo.tr.1) (gridBand791153 q band) y8 (LF6252 q prices) (boost77x241118 q prices) (uCFt q band) (BF8033 q band) (uCFb q band) (atom10 q gate.crossFour68) a19 (uAzG q prices) (atom11 q gate.crossFour73) a30 y5 w7 p4 w8 w9 z3 z4 (ujQ q z1 neg) (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) y2 H2 y4 p7 j0 y1 z7 z0 y3 z8 z2 z6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtj (z:=q) a19 y5 y9 y6 y7 z3 z4 (ugb q bad) (ujP q z1 pos) y2 w3 y4 w0 y1 z5 z0 z8 z2 z6
  ·exact uAtk (z:=q) a19 y5 y9 y6 y7 w9 z3 z4 (ugb q bad) (ujQ q z1 neg) y2 w3 y4 S3 w0 y1 z7 z0 z8 z2 z6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBu5 (z:=q) (atom19 q gate.short41b) (ugu q r.ht) (payR3015294000 q prices) (LF5241 q prices) (uAzG q prices) (urv q r.r2) H0 y7 j3 (ujf q b.p13) (BF9002 q geo.tr.1) y3 z2 (u3s q boostT) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (LF6008 q J75 jf75 jp75))) a30 y5 y9 y6 z3 z4 (ujP q z1 pos) y2 w3 y4 y1 (ubz q pos) z5 y8 z0 z8 H5 D5 z6 H6 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBu6 (z:=q) (ugu q r.ht) (payR3015294000 q prices) (uAzG q prices) (LF5241 q prices) (uiy q b.r0) y3 z2 z5 (u3s q boostT) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (LF6008 q J75 jf75 jp75))) a30 y5 y9 H0 y6 y7 w9 G2 z3 z4 (ujQ q z1 neg) y2 w3 y4 S3 w0 y1 z7 j3 y8 z0 z8 H5 D5 z6 H6 G6 D8 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have z1:=rebate.1.1
   norm_num at z1
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have y5:=udf q b.p15
   have w7:=ue8 q r.r3
   have y9:=udr q b.p10
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have w9:=ueE q r.r6
   have z3:=um4 q cut
   have z4:=unM q mn
   have j2:=uft q boost0
   have y2:=udW q r.dn
   have L2:=uiY q bound
   have J1:=uid q gm
   have H7:=ug3 q jn
   have h8:=uge q lm
   have y1:=udX q b.p9
   have z7:=udY q b.p16
   have z5:=ud3 q b.p8
   have y8:=ueI q band.xx
   have z0:=ueC q b.p14
   have y3:=udh q b.n0
   have z2:=udt q b.n3
   have D5:=uAyI q duo
   have z6:=uwz q prices
   have H6:=uAAx q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBu7 (z:=q) (atom791729 q failB) (atom792429 q failB) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (u3s q boostT) (uf5 q r.tn) (uiE q gn) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (atom4818 q bad8) (BF9002 q geo.tr.1) (atom7 q bad7) (umJ q ln) (atom4817 q failB) (ueh q b.n1) (uAzG q prices) (atom2 q bad3) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (LF6008 q J75 jf75 jp75))) w8 (atom3 q bad4) (LF5241 q prices) (BF8033 q band) (atom6 q bad6) a17 a30 y5 w7 y9 p4 z3 z4 (ujP q z1 pos) j2 y2 L2 J1 H7 h8 y1 (ubz q pos) z5 y8 z0 y3 z2 D5 z6 H6
   ·exact uBu8 (z:=q) (atom180591 q failB) (atom792422 q failB) (uf5 q r.tn) (atom4817 q failB) (ueh q b.n1) (uAzG q prices) (ufd q r.ha) (ufe q r.sn) (atom7 q bad7) (uej q band.cc) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (LF6008 q J75 jf75 jp75))) (atom3 q bad4) (LF5241 q prices) (BF8033 q band) (atom6 q bad6) a17 a30 y5 w7 y9 p4 w8 w9 z3 z4 (ujQ q z1 neg) j2 y2 L2 J1 H7 h8 y1 z7 y8 z0 y3 z2 D5 z6 H6
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have z1:=rebate.1.1
   norm_num at z1
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have y5:=udf q b.p15
   have w7:=ue8 q r.r3
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have w9:=ueE q r.r6
   have z3:=um4 q cut
   have z4:=unM q mn
   have S9:=unh q r.bn
   have j2:=uft q boost0
   have y2:=udW q r.dn
   have J2:=ulq q jt
   have y4:=udy q r.un
   have L3:=uiE q gn
   have p7:=ufd q r.ha
   have w0:=ueb q band.cap
   have h8:=uge q lm
   have j0:=ufe q r.sn
   have y1:=udX q b.p9
   have z7:=udY q b.p16
   have z5:=ud3 q b.p8
   have y8:=ueI q band.xx
   have z0:=ueC q b.p14
   have y3:=udh q b.n0
   have z2:=udt q b.n3
   have z6:=uwz q prices
   have H6:=uAAx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBu9 (z:=q) a17 a19 y5 w7 p4 w8 z3 z4 (ujP q z1 pos) (ugM q bad) S9 j2 y2 J2 y4 L3 w0 h8 y1 z5 y8 z0 y3 z2 z6 H6
   ·exact uAtl (z:=q) a17 a19 y5 w7 p4 w8 w9 z3 z4 (ujQ q z1 neg) (ugM q bad) j2 y2 J2 y4 L3 p7 w0 h8 j0 y1 z7 y8 z0 y3 z2 z6 H6
end ProximityPrize.SubmissionBinaryLower.ucl
