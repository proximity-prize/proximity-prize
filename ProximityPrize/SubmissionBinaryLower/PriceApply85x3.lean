import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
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
private theorem w3 {x t a i:ℚ} (h:0<=x) (g:1640000<144*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 90000000
private theorem w4 (q:Site74) (h:q.x1+3*(q.x4+q.x5)<=348200):F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem w5 (q:Site74) (h:q.x4+q.x5<=20272):F5043 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem j9 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem L9 (q:Site74) (h:2*q.x1+4*(q.x4+q.x5)<3*q.x27+32500):F5237 q:=by
 change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0
 linarith only[h]
private theorem y0 (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem stf128 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have w2:=tight rfl
 norm_num at w2
 have L3:=band.fine (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q L3
 have y5:=udf q b.p15
 have y7:=udr q b.p10
 have w8:=ug9 q b.p12
 have y6:=ueo q b.p11
 have y8:=ueR q b.p17
 have z9:=uiy q b.r0
 have H6:=uoP q b.r1
 have L1:=uiz q b.r3
 have p3:=umS q cut
 have H2:=uoQ q mn
 have j2:=uARs q w2
 have z2:=uej q band.cc
 have y2:=udW q (le_refl 0)
 have z7:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z5:=ueb q band.cap
 have y1:=udX q b.p9
 have z4:=udY q b.p16
 have j0:=uiN q b.p16
 have y9:=ud3 q b.p8
 have h3:=ujf q b.p13
 have L8:=uhS q b.p13
 have z6:=ueI q band.xx
 have z3:=ueC q b.p14
 have S4:=uuE q rfl
 have w1:=ug5 q rfl
 have y4:=udh q b.n0
 have z8:=ueh q b.n1
 have z1:=udt q b.n3
 have D4:=give48 q (by simpa only [q,y0] using prices)
 have N4:=give50 q (by simpa only [q,y0] using prices)
 have D8:=uCIv q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have Q0:=uCIx q (by simpa only [q,y0] using prices) rfl
 have X7:=uCI9 q (by simpa only [q,y0] using prices) rfl
 have X8:=uCJD q (by simpa only [q,y0] using prices) rfl
 have X0:=uCJL q (by simpa only [q,y0] using prices) rfl
 have F3:=uCKL q (by simpa only [q,y0] using spprices)
 have S9:=uCLc q (by simpa only [q,y0] using prices)
 have X4:=uAyX q (by simpa only [q,y0] using prices)
 have H1:=uAgO q (by simpa only [q,y0] using prices)
 have J0:=uAgR q (by simpa only [q,y0] using prices)
 have D3:=uAyh q (by simpa only [q,y0] using prices)
 have H5:=uAgj q (by simpa only [q,y0] using prices)
 have L6:=uAy6 q (by simpa only [q,y0] using prices)
 have J2:=uml q geo.tr.1
 have C9:=uww q geo.tr.2
 have L4:=uqG q geo.tr.1
 have j8:=usA q geo.tr.2
 have G0:=uAvb q band
 have J5:=uAAm q band
 have Q6:=uAet q band
 have M5:=uCFg q band
 have D7:=uvs q geo.tr.1
 have K0:=uCFh q band
 have M6:=uCFi q band
 have M7:=uCFj q band
 have M8:=uCFk q band
 have C5:=uCFl q band
 have C6:=uAve q band
 have M9:=uCFm q band
 have N0:=uCFn q band
 have N1:=uCFo q band
 have C7:=uCFp q band
 constructor
 ·by_contra! bad
  exact uB2c (z:=q) a28 (LF6022 q (by simpa only [q,y0] using prices)) (atom8 q gate.cross15) (uCJM q (by simpa only [q,y0] using prices)) a10 a19 y5 y7 y6 y8 p3 j2 (ugS q bad) z2 y2 z7 y3 z5 y1 y9 w1 y4 Q0 X0 D3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2d (z:=q) Q6 (atom18 q gate.short63) (LF6022 q (by simpa only [q,y0] using prices)) (BF9020 q band) a20 a28 y7 w8 y6 y8 z9 H6 p3 H2 j2 (uf9 q bad) y2 z7 y3 y1 (ubz q pos) z4 j0 y9 y4 z8 D4 H1 H5 L6 M5 J5 D7 j8
  ·exact uB2e (z:=q) (uqA q b.hz) (guard77x9642 q gate.cross22) (u0O q band) (uCEm q band) (atom18 q gate.short63) (LF6022 q (by simpa only [q,y0] using prices)) Q6 C6 a20 a28 y5 y7 y6 y8 p3 j2 (uf9 q bad) z2 y2 z7 y3 y1 y9 z3 y4 z8 D4 H1 H5 L6 K0 J5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2f (z:=q) (payR3015136000 q (by simpa only [q,y0] using prices)) w8 j0 h3 z3 (LF6022 q (by simpa only [q,y0] using prices)) J2 (BF8048 q band) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) H2 a28 a13 (atom34 q bad) y5 y7 y6 y8 p3 j2 y2 z7 y3 z5 y1 (ubz q pos) y9 z6 S4 y4 z1 D8 S9 D3
  ·exact uB2g (z:=q) (payR3015136000 q (by simpa only [q,y0] using prices)) z3 (LF6022 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (uCEl q band) (uCEm q band) (atom12 q gate.cross3) a28 a13 (atom34 q bad) y5 y7 y6 y8 z9 p3 j2 z2 y2 z7 y3 z5 y1 z4 z6 S4 y4 z1 D8 S9 D3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2h (z:=q) (payR3013437000 q (by simpa only [q,y0] using prices)) h3 J2 (BF8048 q band) z2 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9018 q band) y4 (LF6022 q (by simpa only [q,y0] using prices)) (uwd q b.r2) (atom18 q gate.short63) z5 L6 (uf5 q le_rfl) z3 G0 (uCJM q (by simpa only [q,y0] using prices)) a9 a20 a28 y5 y7 w8 y6 y8 z9 H6 p3 H2 j2 (ugA q bad) y2 z7 y3 y1 (ubz q pos) z4 j0 y9 w1 Q0 X7 X8 X0 H1 J0 H5 M6 J5 D7 j8
  ·exact uB2i (z:=q) (payR23015813000 q (by simpa only [q,y0] using prices)) (payR3013437000 q (by simpa only [q,y0] using prices)) (uAFF q band) (BF8048 q band) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9018 q band) y4 (LF6022 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) z5 L6 (uf5 q le_rfl) (uCJM q (by simpa only [q,y0] using prices)) a9 a20 a28 y5 y7 y6 y8 p3 j2 (ugA q bad) z2 y2 z7 y3 y1 y9 z3 w1 Q0 X7 X8 X0 H1 J0 H5 M7 J5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2j (z:=q) (payR23015813000 q (by simpa only [q,y0] using prices)) (payR3013437000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (LF6240 q (by simpa only [q,y0] using prices)) J2 (u0O q band) (BF8048 q band) (BF9039 q band) z9 S9 (atom140972 q gate.crossRear9) w8 j0 h3 (LF6022 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (u2A q geo.tr.1) z8 H1 G0 (atom12 q gate.cross3) a13 a28 z2 z3 L6 y8 K0 (atom11 q gate.crossFour73) y5 y7 y6 p3 H2 j2 (ugL q bad) y2 z7 y3 z5 y1 (ubz q pos) y9 z6 S4 y4 D4 N4 D8 H5
  ·exact uB2k (z:=q) (payR23015813000 q (by simpa only [q,y0] using prices)) (payR3013437000 q (by simpa only [q,y0] using prices)) (uAez q band) (u0O q band) (BF8048 q band) (BF9039 q band) (LF6240 q (by simpa only [q,y0] using prices)) S9 (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) z8 H1 (LF6022 q (by simpa only [q,y0] using prices)) G0 J5 (atom12 q gate.cross3) a13 a28 y9 z3 L6 K0 (atom11 q gate.crossFour73) y5 y7 y6 y8 z9 p3 j2 (ugL q bad) z2 y2 z7 y3 z5 y1 z4 z6 S4 y4 D4 N4 D8 H5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2l (z:=q) (payR3013437000 q (by simpa only [q,y0] using prices)) (payR3015136000 q (by simpa only [q,y0] using prices)) z9 z4 z8 (atom140972 q gate.crossRear9) (boost77x241159 q (by simpa only [q,y0] using spprices)) (atom11130 q gate.crossEven73x77) (uf5 q le_rfl) (LF6240 q (by simpa only [q,y0] using prices)) (LF6022 q (by simpa only [q,y0] using prices)) L6 z2 (atom12 q gate.cross3) z1 (BF9028 q band) (BF9017 q gate.crossEven75) y6 a28 y9 J0 a13 y5 y7 y8 p3 H2 j2 (ugK q bad) y2 z7 y3 z5 y1 (ubz q pos) z6 z3 S4 y4 D8 S9 D3
  ·exact uB2m (z:=q) (payR3013437000 q (by simpa only [q,y0] using prices)) (payR3015136000 q (by simpa only [q,y0] using prices)) z8 (atom140972 q gate.crossRear9) (boost77x241159 q (by simpa only [q,y0] using spprices)) (BF9028 q band) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) (LF6022 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) (LF6240 q (by simpa only [q,y0] using prices)) H2 y9 L6 z1 C5 (BF9020 q band) (BF9017 q gate.crossEven75) a28 J0 a13 y5 y7 y6 y8 z9 p3 j2 (ugK q bad) z2 y2 z7 y3 z5 y1 z4 z6 z3 S4 y4 D8 S9 D3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2n (z:=q) (payR23015813000 q (by simpa only [q,y0] using prices)) (payR3015136000 q (by simpa only [q,y0] using prices)) w8 (uwd q b.r2) z9 H6 z2 (uf5 q (le_refl 0)) z4 z8 L6 (LF6240 q (by simpa only [q,y0] using prices)) (atom140972 q gate.crossRear9) (boost77x241159 q (by simpa only [q,y0] using spprices)) (uCEm q band) (BF9039 q band) (BF18176 q gate.crossEven75x77) j0 (LF6022 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) j8 (u2A q geo.tr.1) (uCEl q band) (BF9017 q gate.crossEven75) (atom12 q gate.cross3) H2 a28 a13 y5 y7 y6 y8 p3 j2 (ugJ q bad) y2 z7 y3 z5 y1 (ubz q pos) y9 z6 S4 y4 z1 D8 S9 D3
  ·exact uB2o (z:=q) (payR23015813000 q (by simpa only [q,y0] using prices)) (payR3015136000 q (by simpa only [q,y0] using prices)) z8 H1 L6 (LF6240 q (by simpa only [q,y0] using prices)) (atom140972 q gate.crossRear9) (boost77x241159 q (by simpa only [q,y0] using spprices)) (atom11130 q gate.crossEven73x77) H2 (uf5 q (le_refl 0)) y9 z3 (LF6022 q (by simpa only [q,y0] using prices)) (uCEl q band) J5 (BF9017 q gate.crossEven75) (atom12 q gate.cross3) a28 a13 y5 y7 y6 y8 z9 p3 j2 (ugJ q bad) z2 y2 z7 y3 z5 y1 z4 z6 S4 y4 z1 D8 S9 D3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2p (z:=q) (payR23015813000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (uAyh q (by simpa only [q,y0] using prices)) y9 h3 (u0O q band) w8 H6 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9018 q band) a19 a28 (uf5 q le_rfl) (LF6022 q (by simpa only [q,y0] using prices)) z3 z5 y5 y6 z9 z4 J5 (uCJM q (by simpa only [q,y0] using prices)) a9 a20 y7 y8 p3 H2 j2 (ugC q bad) z2 y2 z7 y3 y1 (ubz q pos) j0 w1 y4 Q0 X7 X8 X0 H5 M8 C5 G0 C6 J5 D7 j8
  ·exact uB2q (z:=q) (payR23015813000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (uAyh q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (boost77x241061 q (by simpa only [q,y0] using prices)) (u0O q band) a19 a28 (uf5 q le_rfl) (LF6022 q (by simpa only [q,y0] using prices)) z5 (BF9018 q band) (uCJM q (by simpa only [q,y0] using prices)) a9 a20 y5 y7 y6 y8 p3 j2 (ugC q bad) z2 y2 z7 y3 y1 y9 z3 w1 y4 Q0 X7 X8 X0 H5 M9 N0 G0 N1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2r (z:=q) (atom11130 q gate.crossEven73x77) (payR23015813000 q (by simpa only [q,y0] using prices)) (payR3013437000 q (by simpa only [q,y0] using prices)) (payR3015136000 q (by simpa only [q,y0] using prices)) (uAgj q (by simpa only [q,y0] using prices)) a13 a28 y6 y8 z9 p3 H2 (ugE q bad) y2 z7 y3 (ukz q fee pos) y1 (ubz q pos) z4 y4 z1 S9 H1 J0
  ·exact uB2s (z:=q) (atom11130 q gate.crossEven73x77) (payR23015813000 q (by simpa only [q,y0] using prices)) (payR3015136000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (uAgj q (by simpa only [q,y0] using prices)) a13 a28 y6 z9 L1 p3 H2 j2 (ugE q bad) y2 z7 y3 y1 z4 L8 y4 z1 S9 X4 H1 J0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtS (z:=q) (ui6 q rfl) a10 a19 a28 y6 y8 z9 p3 H2 (ugB q bad) y2 y3 (ukz q fee pos) y1 (ubz q pos) z4 w1 y4 z1 Q0 H1 H5
  ·exact uBtT (z:=q) (ui6 q rfl) a10 a19 a28 y6 y8 z9 L1 p3 H2 j2 (ugB q bad) y2 y3 y1 z4 L8 w1 y4 z1 Q0 H1 H5
 ·by_contra! bad
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2t (z:=q) (atom4822 q w7) (atom4824 q H3) (LF6022 q (by simpa only [q,y0] using prices)) z2 z3 (BF9018 q band) (j9 q H3 b.n3) (atom18 q gate.short63) a28 a20 y5 y7 w8 y6 y8 z9 H6 p3 H2 j2 (ulDWide q b.n3 w7) y2 z7 y3 y1 (ubz q pos) z4 j0 y9 y4 z8 D4 F3 H1 H5 L6 C7 J5 Q6 J2 j8
  ·exact uB2u (z:=q) (LF6022 q (by simpa only [q,y0] using prices)) (atom4822 q w7) (atom4824 q H3) (BF9018 q band) (j9 q H3 b.n3) (atom18 q gate.short63) a28 a20 y5 y7 w8 y6 y8 z9 H6 p3 H2 j2 (ulDWide q b.n3 w7) z2 y2 z7 y3 y1 (u6I q neg) z4 j0 y9 h3 z3 y4 z8 D4 F3 H1 H5 L6 C7 J5 Q6 L4 C9
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2v (z:=q) (udr q b.p10) (uej q band.cc) (payR3013437000 q (by simpa only [q,y0] using prices)) (payR3015136000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (uiN q b.p16) (ueh q b.n1) (LF6022 q (by simpa only [q,y0] using prices)) (uAy6 q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (uCEh q band) (uws q geo.tr.1) (usA q geo.tr.2) (uAer q band) (atom140972 q gate.crossRear9) (lift20x250040 q (by simpa only [q,y0] using spprices)) (split145014 q gate.cross145014) j2 y9 J0 a13 a28 y6 y8 z9 p3 H2 (ugj q badL) y2 z7 y3 (ukz q fee pos) y1 (ubz q pos) z4 z6 S4 y4 D8 S9 H1 H5
  ·exact uB2w (z:=q) (payR23015813000 q (by simpa only [q,y0] using prices)) (payR3013437000 q (by simpa only [q,y0] using prices)) (payR3015136000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (uAyh q (by simpa only [q,y0] using prices)) w8 y8 z2 z5 z8 L6 (LF6022 q (by simpa only [q,y0] using prices)) (LF6240 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (uAAm q band) D7 (BF8048 q band) D4 a13 a28 y6 z9 L1 p3 H2 j2 (ugj q badL) y2 z7 y3 y1 z4 L8 y4 S9 X4 H1 J0 H5
theorem uCYG {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have w2:=tight rfl
 norm_num at w2
 have L3:=band.fine (by decide)
 have H0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a28:=atom28 q L3
 have F8:=urv q r.r2
 have y5:=udf q b.p15
 have j5:=ue8 q r.r3
 have y7:=udr q b.p10
 have w8:=ug9 q b.p12
 have w6:=ud8 q r.r0
 have h0:=uen q r.r4
 have y6:=ueo q b.p11
 have y8:=ueR q b.p17
 have w9:=ueE q r.r6
 have p3:=umS q cut
 have H2:=uoQ q mn
 have j2:=uARs q w2
 have z2:=uej q band.cc
 have y2:=udW q r.dn
 have L5:=ujr q H0
 have w0:=uf5 q r.tn
 have h9:=ugu q r.ht
 have y3:=udy q r.un
 have H8:=ufd q r.ha
 have z5:=ueb q band.cap
 have H9:=ufe q r.sn
 have y1:=udX q b.p9
 have z4:=udY q b.p16
 have j0:=uiN q b.p16
 have y9:=ud3 q b.p8
 have h3:=ujf q b.p13
 have z6:=ueI q band.xx
 have z3:=ueC q b.p14
 have w1:=ug5 q rfl
 have y4:=udh q b.n0
 have z8:=ueh q b.n1
 have z1:=udt q b.n3
 have D4:=give48 q prices
 have K9:=uAwa q prices
 have G5:=uAfq q prices
 have X1:=uAwy q prices
 have X4:=uAyX q prices
 have H1:=uAgO q prices
 have J0:=uAgR q prices
 have D3:=uAyh q prices
 have H5:=uAgj q prices
 have X5:=uAy5 q prices
 have L6:=uAy6 q prices
 have C4:=uAez q band
 have U1:=uAFF q band
 have Q3:=u0O q band
 have F7:=uCGJ q band
 have M0:=uAep q band
 have L4:=uqG q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done79 (z:=q) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (payR23011534000 q prices) (payR23015813000 q prices) (ugD78a q mv.dn mv.tn (w3 mv.dn bad)) (ugD147 q (w3 mv.dn bad)) (ujr q H0) (uf5 q r.tn) (ud3 q b.p8) (ujf q b.p13) (ug5 q rfl) (give48 q prices) (atom6800006 q gate.new6800006) (atom6800010 q gate.new6800010) (atom6800015 q gate.new6800015) (ugD77a q mv.dn mv.tn (w3 mv.dn bad)) y8 j0 (lift78x231606 q prices) (lift20x250040 q spprices) L4 (BF9003 q geo.tr.2) (BF9039 q band) (row68950 q band) (BF9018 q band) (BF9028 q band) (uqA q b.hz) D3 H5 L6 (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) (LF6022 q prices) (LF6023 q prices) J0 z2 z3 z5 w6 w9 z4 C4 Q3 a10 a19 a28 y5 j5 h0 p3 H2 j2 (ugDOld77 q mv.dn mv.tn (w3 mv.dn bad)) h9 y3 H8 H9 y1 (ubz q pos) y4 z8 z1 X4 H1
  ·exact done80 (z:=q) (payR23011534000 q prices) (payR23015813000 q prices) (ugD147 q (w3 mv.dn bad)) (ujr q H0) (uf5 q r.tn) (ug5 q rfl) (give48 q prices) (atom6800006 q gate.new6800006) (lift20x250040 q spprices) (row68950 q band) (ugD78a q mv.dn mv.tn (w3 mv.dn bad)) (lift78x231606 q prices) (BF9028 q band) (uqA q b.hz) D3 H5 L6 (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) (LF6022 q prices) (LF6023 q prices) J0 z3 z5 C4 Q3 a10 a19 a28 y5 j5 w6 h0 w9 p3 j2 (ugDOld77 q mv.dn mv.tn (w3 mv.dn bad)) z2 h9 y3 H8 H9 y1 z4 y4 z8 z1 X4 H1
 ·by_contra! bad
  exact done81 (z:=q) a19 a28 y5 y7 y6 y8 p3 j2 (ugb q bad) z2 y2 y3 z5 y1 y9 z8 z1 H1 D3
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done82 (z:=q) (payR23015813000 q prices) (payR3020842000 q prices) (payR3020845000 q prices) (uoP q b.r1) (lift20x232720 q prices) (lift20x250040 q spprices) (lift20x250041 q prices) (uCGA q band) (LF6174 q prices) (LF6146 q prices) (LF6022 q prices) (LF6023 q prices) H2 (uiy q b.r0) L4 a28 F8 y5 y7 w8 y6 y8 p3 j2 z2 y2 L5 w0 y3 z5 (ukz q fee pos) y1 (ubz q pos) j0 y9 h3 z6 z3 w1 y4 z8 z1 D4 K9 G5 X1 H1 J0 H5 X5 L6 F7 C4 M0 Q3 L4 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact done83 (z:=q) (payR23015813000 q prices) (lift78x231910 q prices) (payR3020842000 q prices) (payR3020845000 q prices) w8 (uiy q b.r0) (uoP q b.r1) H2 z4 h3 (lift20x232720 q prices) (lift20x250040 q spprices) (lift20x250041 q prices) (uCGA q band) L4 (LF6147 q prices) (LF6148 q prices) (LF6174 q prices) (LF6146 q prices) L6 (LF6022 q prices) (LF6023 q prices) (BF9038 q band) (BF9044 q band) (BF9049 q band) (BF9055 q band) (BF9050 q band) (LF5277 q prices) a28 y5 y7 y6 y8 p3 j2 z2 y2 L5 w0 y3 z5 y1 y9 z6 z3 w1 y4 z8 z1 D4 K9 G5 X1 H1 J0 H5 X5 F7 C4 U1 Q3 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have w2:=tight rfl
   norm_num at w2
   have L3:=band.fine (by decide)
   have a17:=atom17 q failB
   have a28:=atom28 q L3
   have y5:=udf q b.p15
   have j5:=ue8 q r.r3
   have y7:=udr q b.p10
   have w6:=ud8 q r.r0
   have h0:=uen q r.r4
   have w9:=ueE q r.r6
   have p3:=umS q cut
   have j2:=uARs q w2
   have H7:=uft q boost0
   have z2:=uej q band.cc
   have y2:=udW q r.dn
   have S2:=uiY q bound
   have S3:=uid q gm
   have G2:=uiE q gn
   have H8:=ufd q r.ha
   have h7:=ug3 q jn
   have z5:=ueb q band.cap
   have D2:=uge q lm
   have H9:=ufe q r.sn
   have y1:=udX q b.p9
   have z4:=udY q b.p16
   have y9:=ud3 q b.p8
   have z6:=ueI q band.xx
   have z3:=ueC q b.p14
   have y4:=udh q b.n0
   have z8:=ueh q b.n1
   have z1:=udt q b.n3
   have K9:=uAwa q prices
   have G5:=uAfq q prices
   have X1:=uAwy q prices
   have H1:=uAgO q prices
   have H5:=uAgj q prices
   have X5:=uAy5 q prices
   have Q3:=u0O q band
   have M1:=uCEf q band
   have M2:=uCEg q band
   have M3:=uCEh q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact done84 (z:=q) (atom180627 q failB) (payR23015813000 q prices) (payR3020842000 q prices) (payR3020845000 q prices) (atom791729 q failB) (atom792426 q failB) (atom792429 q failB) (atom792431 q failB) (uf5 q r.tn) (atom180591 q failB) (atom180607 q failB) (lift20x250040 q spprices) (lift20x250041 q prices) (lift78x231910 q prices) (BF9039 q band) (BF9048 q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF18176 q gate.crossEven75x77) (uz4 q r.r5) (BF9002 q geo.tr.1) (atom2 q bad3) (atom7 q bad7) (atom4817 q failB) (urv q r.r2) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (LF6022 q prices) (LF6146 q prices) (LF6147 q prices) (uADr q mv.roof.lphi) (LF6148 q prices) (uoQ q mn) (uqG q geo.tr.1) (BF9049 q band) (BF9050 q band) (BF9020 q band) (atom6 q bad6) (LF5277 q prices) (uAFF q band) (atom3 q bad4) a17 a28 y5 j5 y7 w6 h0 w9 p3 j2 H7 z2 y2 S2 S3 G2 H8 h7 D2 H9 y1 (ubz q pos) z4 y9 z6 z3 y4 z8 z1 K9 G5 X1 H1 X5 M1 M2 Q3
   ·exact done85 (z:=q) (uADr q mv.roof.lphi) (uz4 q r.r5) (atom180627 q failB) (payR23015813000 q prices) (payR3020842000 q prices) (payR3020845000 q prices) (ujf q b.p13) (LF6174 q prices) (atom792431 q failB) (uf5 q r.tn) (atom180567 q failB) (atom180591 q failB) (atom180607 q failB) (lift78x231910 q prices) (boost77x241068 q prices) (atom791729 q failB) (atom792422 q failB) (atom792426 q failB) (atom792429 q failB) (uAvb q band) (span128x77 q band) (lift20x232720 q prices) (lift20x250040 q spprices) (lift20x250041 q prices) (uiN q b.p16) (uhS q b.p13) (row68950 q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9039 q band) (BF9057 q band) (atom2 q bad3) (atom4817 q failB) (LF6022 q prices) (LF6146 q prices) (LF6147 q prices) (ueR q b.p17) (uoQ q mn) (atom7 q bad7) (LF6148 q prices) (uCGJ q band) (BF9003 q geo.tr.2) (BF9038 q band) (BF9050 q band) (BF9020 q band) (atom6 q bad6) (LF5277 q prices) Q3 (atom3 q bad4) a17 a28 y5 j5 y7 w6 h0 w9 p3 j2 H7 z2 y2 S2 S3 G2 H8 h7 z5 D2 H9 y1 z4 y9 z6 z3 y4 z8 z1 K9 G5 X1 H1 H5 X5 M3
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have w2:=tight rfl
   norm_num at w2
   have a10:=atom10 q gate.crossFour68
   have y5:=udf q b.p15
   have y7:=udr q b.p10
   have w6:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y8:=ueR q b.p17
   have w9:=ueE q r.r6
   have p3:=umS q cut
   have H2:=uoQ q mn
   have j2:=uARs q w2
   have z2:=uej q band.cc
   have y2:=udW q r.dn
   have h9:=ugu q r.ht
   have y3:=udy q r.un
   have h7:=ug3 q jn
   have y1:=udX q b.p9
   have z4:=udY q b.p16
   have y9:=ud3 q b.p8
   have y4:=udh q b.n0
   have z1:=udt q b.n3
   have N5:=uCIy q prices
   have N7:=uCJA q prices
   have N9:=uCJM q prices
   have G5:=uAfq q prices
   have J0:=uAgR q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact done86 (z:=q) (payR23015813000 q prices) (payR3020845000 q prices) (ue8 q r.r3) (atom28 q L3) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (uge q lm) (uiE q gn) (atom17 q failB) (LF6022 q prices) (atom12 q gate.cross3) (uen q r.r4) z2 (ueb q band.cap) (uAwa q prices) (uAyh q prices) (w5 q fit.low) (w4 q fit.range) a10 y5 y7 w6 y6 p3 H2 j2 (ugM q bad) y2 h9 y3 h7 y1 (ubz q pos) y9 y4 z1 N5 N7 N9 G5 J0
   ·exact done87 (z:=q) (payR23015813000 q prices) (payR3020845000 q prices) (ue8 q r.r3) (atom28 q L3) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (uge q lm) (uiE q gn) (atom17 q failB) (LF6022 q prices) (atom12 q gate.cross3) (uen q r.r4) (ueb q band.cap) (uAwa q prices) (uAyh q prices) (w5 q fit.low) (w4 q fit.range) a10 y5 y7 w6 y8 w9 p3 j2 (ugM q bad) z2 y2 h9 y3 h7 y1 z4 y9 y4 z1 N5 N7 N9 G5 J0
theorem stf16 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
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
 have y5:=udf q b.p15
 have y7:=udr q b.p10
 have w8:=ug9 q b.p12
 have y6:=ueo q b.p11
 have y8:=ueR q b.p17
 have j1:=up9 q cut
 have G1:=uuD q mn
 have z9:=uiy q b.r0
 have H6:=uoP q b.r1
 have L1:=uiz q b.r3
 have N3:=give0 q (by simpa only [q,y0] using spprices)
 have J6:=give1 q (by simpa only [q,y0] using prices)
 have z2:=uej q band.cc
 have y2:=udW q (le_refl 0)
 have w0:=uf5 q (le_refl 0)
 have z7:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z5:=ueb q band.cap
 have y1:=udX q b.p9
 have z4:=udY q b.p16
 have y9:=ud3 q b.p8
 have h3:=ujf q b.p13
 have L8:=uhS q b.p13
 have z6:=ueI q band.xx
 have z3:=ueC q b.p14
 have y4:=udh q b.n0
 have z8:=ueh q b.n1
 have z1:=udt q b.n3
 have C1:=uCJj q (by simpa only [q,y0] using prices)
 have j4:=uATv q (by simpa only [q,y0] using prices)
 have p6:=uATw q (by simpa only [q,y0] using prices)
 have L0:=uAxs q (by simpa only [q,y0] using prices)
 have L4:=uqG q geo.tr.1
 have J3:=uyi q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done88 (z:=q) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) a8 a19 y5 y7 w8 y6 y8 j1 z9 H6 (ugS q bad) J6 z2 y2 w0 y3 z5 (ukz q fee pos) y1 (ubz q pos) z4 y9 h3 z6 y4 z1 j4 p6 L0 J3 L4
  ·exact done89 (z:=q) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) y9 (uqA q b.hz) (BF9053 q band) a8 a19 y5 y7 w8 y6 y8 j1 z9 H6 (ugS q bad) J6 z2 y2 w0 y3 z5 (urz q fee neg) y1 z4 h3 z6 z3 y4 z1 j4 p6 L0 J3 L4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done90 (z:=q) (atom18 q gate.short63) j1 G1 z9 w0 z4 (uiN q b.p16) p6 (usA q geo.tr.2) (u2A q geo.tr.1) (uAvV q band) a20 y5 y7 y6 y8 (uf9 q bad) z2 y2 z7 y3 z5 (ukz q fee pos) y1 (ubz q pos) y9 z6 y4 z8 C1 j4
  ·exact done91 (z:=q) (BF9053 q band) w0 y9 p6 (by have w2:=tight rfl;norm_num at w2;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [w2]) j1 (atom18 q gate.short63) J3 a20 y5 y7 y6 y8 z9 (uf9 q bad) z2 y2 z7 y3 z5 (urz q fee neg) y1 z4 z6 z3 y4 z8 C1 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done92 (z:=q) a12 (atom34 q bad) y5 y7 y6 y8 j1 z2 y2 w0 y3 z5 (ukz q fee pos) y1 y9 y4 z1 j4 p6 L0
  ·exact done93 (z:=q) a12 (atom34 q bad) y5 y7 y6 y8 z2 y2 w0 y3 z5 (urz q fee neg) y1 y9 z3 y4 z1 j4 p6 L0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done94 (z:=q) w8 z9 H6 z4 h3 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) (BF9002 q geo.tr.1) a8 a19 y5 y7 y6 y8 j1 (ugA q bad) J6 z2 y2 w0 y3 z5 (ukz q fee pos) y1 (ubz q pos) y9 z6 y4 z1 j4 p6 L0 J3
  ·exact done95 (z:=q) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) y9 (uqA q b.hz) (BF9053 q band) a8 a19 y5 y7 w8 y6 y8 j1 z9 H6 (ugA q bad) J6 z2 y2 w0 y3 z5 (urz q fee neg) y1 z4 h3 z6 z3 y4 z1 j4 p6 L0 J3 L4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done96 (z:=q) a8 a19 J6 (atom140972 q gate.crossRear9) (BF9053 q band) (uqA q b.hz) (guard77x9642 q gate.cross22) a12 a20 z3 z8 (uAvV q band) a9 (atom11 q gate.crossFour73) y5 y7 y6 y8 j1 (ugL q bad) z2 y2 w0 y3 z5 (ukz q fee pos) y1 y9 z6 y4 C1 j4 p6
  ·exact done97 (z:=q) a8 a12 a20 j1 z8 (uAvV q band) (BF9053 q band) a9 (atom11 q gate.crossFour73) y5 y7 y6 y8 (ugL q bad) z2 y2 w0 y3 z5 (urz q fee neg) y1 y9 z6 z3 y4 C1 j4 p6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done98 (z:=q) a12 y5 y7 y6 y8 j1 (ugK q bad) z2 y2 w0 y3 z5 (ukz q fee pos) y1 y9 y4 z1 j4 p6 L0
  ·exact done99 (z:=q) a12 y5 y7 y6 y8 (ugK q bad) z2 y2 w0 y3 z5 (urz q fee neg) y1 y9 z3 y4 z1 j4 p6 L0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBl4 (z:=q) a12 y5 y7 y6 y8 j1 (ugJ q bad) z2 y2 w0 y3 z5 (ukz q fee pos) y1 y9 y4 z1 j4 p6 L0
  ·exact uBl9 (z:=q) a12 y5 y7 y6 y8 (ugJ q bad) z2 y2 w0 y3 z5 (urz q fee neg) y1 y9 z3 y4 z1 j4 p6 L0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmK (z:=q) (payR23018270000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) a8 a19 y5 y7 w8 y6 y8 j1 z9 H6 (ugC q bad) J6 z2 y2 w0 y3 z5 (ukz q fee pos) y1 (ubz q pos) z4 y9 h3 z6 y4 z1 j4 p6 J3 L4
  ·exact uBmV (z:=q) (payR23018270000 q (by simpa only [q,y0] using prices)) (uCFW q band) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) y9 (uqA q b.hz) (BF9053 q band) a8 a19 y5 y7 w8 y6 y8 j1 z9 H6 (ugC q bad) J6 z2 y2 w0 y3 z5 (urz q fee neg) y1 z4 h3 z6 z3 y4 z1 j4 p6 J3 L4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmg (z:=q) a9 (atom11 q gate.crossFour73) y5 y7 y6 y8 j1 G1 z9 (ugE q bad) J6 y2 w0 y3 z5 (ukz q fee pos) y1 z4 z6 y4 j4 p6
  ·exact uBmr (z:=q) a9 (atom11 q gate.crossFour73) y5 y7 y6 y8 j1 G1 z9 (ugE q bad) J6 y2 w0 y3 z5 (urz q fee neg) y1 z4 z6 y4 j4 p6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm2 (z:=q) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) w8 (uwd q b.r2) H6 L1 y1 (uiN q b.p16) (uqA q b.hz) z1 (usA q geo.tr.2) (u2A q geo.tr.1) (uAvV q band) a8 a19 y5 y7 y6 y8 j1 G1 z9 (ugB q bad) J6 y2 w0 y3 z5 (ukz q fee pos) (ubz q pos) z4 z6 y4 j4 p6
  ·exact uBnD (z:=q) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) y5 y7 z2 y1 z1 L0 (uAvV q band) a8 a19 y6 y8 j1 G1 z9 H6 L1 (ugB q bad) J6 y2 w0 y3 z5 (urz q fee neg) z4 L8 z6 y4 j4 p6
 ·by_contra! bad
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnO (z:=q) (atom10 q gate.crossFour68) (ug9 q b.p12) (uwd q b.r2) (uiy q b.r0) (uoP q b.r1) (payR23018270000 q (by simpa only [q,y0] using prices)) (payR23020129000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (ujf q b.p13) (udt q b.n3) (uqG q geo.tr.1) (uAvQ q geo.tr.2) (uws q geo.tr.1) (usA q geo.tr.2) (boost77x241021 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (BF9053 q band) (uqA q b.hz) (atom4823 q h4) (guard77x9642 q gate.cross22) (LF6237 q (by simpa only [q,y0] using prices)) (uhRWide q b.n3 h4) y8 J6 z2 w0 a8 z8 (by have w2:=tight rfl;norm_num at w2;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [w2]) (BF8038 q band) a9 a19 a20 y5 y7 y6 j1 G1 (ulDWide q b.n3 w7) N3 y2 z7 y3 z5 (ukz q fee pos) y1 (ubz q pos) y9 z6 y4 j4 p6
  ·exact uBnZ (z:=q) (payR23020129000 q (by simpa only [q,y0] using prices)) (boost77x241021 q (by simpa only [q,y0] using prices)) (atom10 q gate.crossFour68) a11 z1 (BF186323 q band) (guard77x9640 q gate.nqFour76) (uqA q b.hz) (atom4823 q h4) (BF9053 q band) (BF9634 q band) (LF6237 q (by simpa only [q,y0] using prices)) (uhRWide q b.n3 h4) y8 J6 w0 z3 a8 (by have w2:=tight rfl;norm_num at w2;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [w2]) z8 (BF8038 q band) a9 a19 a20 y5 y7 y6 j1 z9 (ulDWide q b.n3 w7) N3 z2 y2 z7 y3 z5 (urz q fee neg) y1 z4 y9 z6 y4 j4 p6
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnk (z:=q) a8 a9 a19 J6 z2 y9 z6 z8 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (BF9053 q band) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) y5 y7 y6 y8 j1 G1 z9 (umf q badR) y2 w0 y3 z5 (ukz q fee pos) y1 z4 y4 z1 j4 p6 L0
  ·exact uBnt (z:=q) a9 a19 G1 J6 y9 z6 z3 z8 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (BF9053 q band) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) y5 y7 y6 y8 j1 z9 (umf q badR) z2 y2 w0 y3 z5 (urz q fee neg) y1 z4 y4 z1 j4 p6 L0
theorem movf16 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have H0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have a43:=atom43 q fit.area
 have y5:=udf q b.p15
 have j5:=ue8 q r.r3
 have y7:=udr q b.p10
 have w6:=ud8 q r.r0
 have h0:=uen q r.r4
 have y6:=ueo q b.p11
 have y8:=ueR q b.p17
 have j1:=up9 q cut
 have w9:=ueE q r.r6
 have F9:=u1h q b.cor
 have z2:=uej q band.cc
 have y2:=udW q r.dn
 have L5:=ujr q H0
 have w0:=uf5 q r.tn
 have h9:=ugu q r.ht
 have y3:=udy q r.un
 have U0:=ujs q r.ixn
 have H8:=ufd q r.ha
 have z5:=ueb q band.cap
 have H9:=ufe q r.sn
 have y1:=udX q b.p9
 have z4:=udY q b.p16
 have y9:=ud3 q b.p8
 have z3:=ueC q b.p14
 have w1:=ug5 q rfl
 have y4:=udh q b.n0
 have z1:=udt q b.n3
 have j4:=uATv q prices
 have p6:=uATw q prices
 have L0:=uAxs q prices
 have G8:=uAgN q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn4 (z:=q) a10 a43 y5 j5 w6 h0 j1 w9 (ugDOld77 q mv.dn mv.tn (w3 mv.dn bad)) z2 y2 h9 y3 H8 z5 H9 (ukz q fee pos) y1 z4 y4 z1 p6 L0
  ·exact uBoF (z:=q) a10 a43 y5 j5 w6 h0 j1 w9 (ugDOld77 q mv.dn mv.tn (w3 mv.dn bad)) z2 y2 h9 y3 H8 z5 H9 (urz q fee neg) y1 z4 y4 z1 p6 L0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoQ (z:=q) a19 a35 a43 y5 y7 y6 y8 j1 (ugb q bad) z2 y2 L5 w0 z5 (ukz q fee pos) y1 y9 w1 z1 L0
  ·exact uBoX (z:=q) a19 a35 a43 y5 y7 y6 y8 (ugb q bad) F9 z2 y2 L5 w0 z5 (urz q fee neg) y1 y9 w1 z1 L0
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoe (z:=q) (payR23020129000 q prices) (ujr q H0) (ug5 q rfl) (BF186313 q band) z3 (ueh q b.n1) p6 (LF6160 q prices) (BF9053 q band) (BF9634 q band) a19 a43 y5 y7 y6 y8 j1 z2 y2 w0 y3 z5 (ukz q fee pos) y1 y9 z1 j4 L0 G8 (u18 q ⟨ht,bad⟩)
  ·exact uBop (z:=q) (payR23020129000 q prices) (ujr q H0) (ug5 q rfl) (BF186313 q band) j1 (uiy q b.r0) y9 (ueh q b.n1) j4 (LF6160 q prices) (BF9053 q band) (BF9634 q band) a19 a43 y5 y7 y6 y8 w9 z2 y2 w0 y3 U0 z5 (urz q fee neg) y1 z4 z3 z1 p6 L0 G8 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a46:=atom46 q fit.high
   have y5:=udf q b.p15
   have j5:=ue8 q r.r3
   have y7:=udr q b.p10
   have w6:=ud8 q r.r0
   have h0:=uen q r.r4
   have j1:=up9 q cut
   have w9:=ueE q r.r6
   have H7:=uft q boost0
   have z2:=uej q band.cc
   have y2:=udW q r.dn
   have S2:=uiY q bound
   have S3:=uid q gm
   have h9:=ugu q r.ht
   have h7:=ug3 q jn
   have z5:=ueb q band.cap
   have y1:=udX q b.p9
   have z4:=udY q b.p16
   have y9:=ud3 q b.p8
   have z3:=ueC q b.p14
   have y4:=udh q b.n0
   have z1:=udt q b.n3
   have j4:=uATv q prices
   have p6:=uATw q prices
   have G8:=uAgN q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBo0 (z:=q) (payR23018270000 q prices) (payR23020129000 q prices) (ueh q b.n1) (atom35 q fit.volume) (atom2 q bad3) (BF186313 q band) (BF9634 q band) (ueo q b.p11) (atom8 q gate.cross15) (give1 q prices) (ueI q band.xx) (LF6160 q prices) (BF9053 q band) j5 (ujr q H0) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) z3 (ug5 q rfl) p6 (w5 q fit.low) (by have w2:=tight rfl;norm_num at w2;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [w2]) (atom10 q gate.crossFour68) (ueR q b.p17) (uf5 q r.tn) a9 (uAxs q prices) (LF5279 q prices) (BF8035 q band) (atom0 q bad5) (atom4 q bad2) (atom5 q bad0) a17 a19 y5 y7 w6 h0 j1 w9 H7 z2 y2 S2 S3 h7 z5 (ukz q fee pos) y1 z4 y9 y4 z1 j4 G8
   ·exact uBpB (z:=q) (payR23018270000 q prices) (payR23020129000 q prices) (ueh q b.n1) (atom35 q fit.volume) (atom2 q bad3) (BF186313 q band) (BF9634 q band) (uqA q b.hz) (BF9053 q band) j1 (uAxs q prices) (LF6160 q prices) (ueo q b.p11) (ueR q b.p17) a19 (ujr q H0) (udy q r.un) (ug5 q rfl) z1 (atom8 q gate.cross15) (give1 q prices) (w5 q fit.low) (ueI q band.xx) (by have w2:=tight rfl;norm_num at w2;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [w2]) h0 j4 (atom10 q gate.crossFour68) (uf5 q r.tn) (LF5279 q prices) (BF8035 q band) (BF8038 q band) (atom0 q bad5) (atom4 q bad2) (atom5 q bad0) a9 a17 a46 y5 j5 y7 w6 w9 H7 z2 y2 S2 S3 h9 h7 z5 (urz q fee neg) y1 z4 y9 z3 y4 p6 G8
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have H0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have y5:=udf q b.p15
   have y7:=udr q b.p10
   have w6:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y8:=ueR q b.p17
   have j1:=up9 q cut
   have w9:=ueE q r.r6
   have K2:=unh q r.bn
   have H7:=uft q boost0
   have z2:=uej q band.cc
   have y2:=udW q r.dn
   have L5:=ujr q H0
   have w0:=uf5 q r.tn
   have K3:=ulq q jt
   have y3:=udy q r.un
   have G2:=uiE q gn
   have h7:=ug3 q jn
   have z5:=ueb q band.cap
   have D2:=uge q lm
   have y1:=udX q b.p9
   have z4:=udY q b.p16
   have y9:=ud3 q b.p8
   have z3:=ueC q b.p14
   have w1:=ug5 q rfl
   have z1:=udt q b.n3
   have j4:=uATv q prices
   have p6:=uATw q prices
   have G8:=uAgN q prices
   have J3:=uyi q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBpM (z:=q) (payR23018270000 q prices) (udh q b.n0) a43 (give1 q prices) (ueI q band.xx) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9053 q band) a17 a19 a35 y5 y7 w6 y6 y8 j1 w9 (ugM q bad) K2 H7 z2 y2 L5 w0 K3 y3 G2 h7 z5 D2 (ukz q fee pos) y1 (ubz q pos) z4 y9 w1 z1 j4 p6 G8 J3
   ·exact uBpX (z:=q) (payR23018270000 q prices) (udh q b.n0) (atom35 q fit.volume) (atom8 q gate.cross15) (give1 q prices) (ueI q band.xx) (uqA q b.hz) (BF9053 q band) a17 a19 a43 y5 y7 w6 y6 y8 j1 w9 (ugM q bad) K2 H7 z2 y2 L5 w0 K3 y3 G2 h7 z5 D2 (urz q fee neg) y1 z4 y9 z3 w1 z1 j4 p6 G8 J3
theorem uDfW {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have w2:=tight rfl
 norm_num at w2
 have fine2048:=band.fine2048 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
 have y5:=udf q b.p15
 have y7:=udr q b.p10
 have y6:=ueo q b.p11
 have y8:=ueR q b.p17
 have z9:=uiy q b.r0
 have L1:=uiz q b.r3
 have p0:=um5 q cut
 have p1:=unN q mn
 have p2:=uAR3 q w2
 have y2:=udW q (le_refl 0)
 have z7:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have y1:=udX q b.p9
 have z4:=udY q b.p16
 have y9:=ud3 q b.p8
 have L8:=uhS q b.p13
 have z6:=ueI q band.xx
 have z3:=ueC q b.p14
 have w1:=ug5 q rfl
 have y4:=udh q b.n0
 have z8:=ueh q b.n1
 have z1:=udt q b.n3
 have Q7:=uCJ4 q (by simpa only [q,y0] using prices) rfl
 have D5:=uCLf q (by simpa only [q,y0] using prices)
 have L2:=uAT3 q (by simpa only [q,y0] using prices)
 have p7:=uAT5 q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2x (z:=q) (lift78x231600 q (by simpa only [q,y0] using prices)) (payR24016420000 q (by simpa only [q,y0] using prices)) (uCLf q (by simpa only [q,y0] using prices)) (ug9 q b.p12) y8 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) a8 a19 y5 y7 y6 p0 p1 (ugS q bad) p2 y2 z7 y3 y1 (ubz q pos) y9 z6 z3 w1 z1 Q7 L2 p7
  ·exact uB2y (z:=q) (lift78x231600 q (by simpa only [q,y0] using prices)) (payR24016420000 q (by simpa only [q,y0] using prices)) (atom31 q fine2048) (uej q band.cc) (uf5 q (le_refl 0)) (LF6186 q (by simpa only [q,y0] using prices)) (BF8012 q band) (BF8013 q band) a8 a19 y5 y7 y6 y8 p0 p1 (ugS q bad) p2 y2 z7 y3 y1 y9 z6 z3 w1 z1 Q7 L2 p7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2z (z:=q) a20 a31 y5 y7 y6 p0 p1 (uf9 q bad) p2 y2 z7 y3 y1 (ubz q pos) y9 z3 y4 z8 p7
  ·exact uB20 (z:=q) a20 a31 y5 y7 y6 y8 p0 p1 (uf9 q bad) p2 y2 z7 y3 y1 y9 z3 y4 z8 p7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB21 (z:=q) a13 a31 (atom34 q bad) y5 y7 y6 p0 p1 p2 y2 z7 y3 y1 (ubz q pos) y9 z3 y4 z1 D5 p7
  ·exact uB22 (z:=q) a13 a31 (atom34 q bad) y5 y7 y6 y8 z9 p0 p1 p2 y2 z7 y3 y1 z4 z3 y4 z1 D5 p7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB23 (z:=q) (payR24016420000 q (by simpa only [q,y0] using prices)) (atom8 q gate.cross15) a9 a19 a31 y5 y7 y6 p0 p1 (ugA q bad) p2 y2 z7 y3 y1 (ubz q pos) y9 z6 z3 w1 Q7 L2 p7
  ·exact uB24 (z:=q) (payR24016420000 q (by simpa only [q,y0] using prices)) (atom8 q gate.cross15) a9 a19 a31 y5 y7 y6 y8 p0 p1 (ugA q bad) p2 y2 z7 y3 y1 y9 z6 z3 w1 Q7 L2 p7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB25 (z:=q) (atom11 q gate.crossFour73) a13 a31 y5 y7 y6 p0 p1 p2 (ugL q bad) y2 z7 y3 y1 (ubz q pos) y9 z3 y4 z8 p7
  ·exact uB26 (z:=q) (atom11 q gate.crossFour73) a13 a31 y5 y7 y6 y8 p0 p1 p2 (ugL q bad) y2 z7 y3 y1 y9 z3 y4 z8 p7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB27 (z:=q) a13 a31 y5 y7 y6 p0 p1 p2 (ugK q bad) y2 z7 y3 y1 (ubz q pos) y9 z3 y4 z1 D5 p7
  ·exact uB28 (z:=q) a13 a31 y5 y7 y6 y8 z9 p0 p1 p2 (ugK q bad) y2 z7 y3 y1 z4 z3 y4 z1 D5 p7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB29 (z:=q) a13 a31 y5 y7 y6 p0 p1 p2 (ugJ q bad) y2 z7 y3 y1 (ubz q pos) y9 z3 y4 z1 D5 p7
  ·exact uB3A (z:=q) (payR24016420000 q (by simpa only [q,y0] using prices)) (atom6800003 q gate.new6800003) a13 a31 y5 y7 y6 y8 z9 p0 p1 p2 (ugJ q bad) y2 z7 y3 y1 z4 z3 y4 z1 D5 p7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3B (z:=q) (ug9 q b.p12) (ueR q b.p17) (payR24016420000 q (by simpa only [q,y0] using prices)) (uiN q b.p16) (ujf q b.p13) (udt q b.n3) (uAT3 q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) a8 (uf5 q le_rfl) (LF6186 q (by simpa only [q,y0] using prices)) (BF9022 q band) a9 a19 a31 y5 y7 y6 p0 p1 p2 (ugC q bad) y2 z7 y3 y1 (ubz q pos) y9 z6 z3 w1 y4 Q7 p7
  ·exact uB3C (z:=q) (uiy q b.r0) (payR24016420000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (uiN q b.p16) (udt q b.n3) (uAT3 q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (uAev q geo.tr.2) (uf5 q le_rfl) (LF6186 q (by simpa only [q,y0] using prices)) (uej q band.cc) (BF9022 q band) a9 a19 a31 y5 y7 y6 y8 p0 p1 p2 (ugC q bad) y2 z7 y3 y1 y9 z6 z3 w1 y4 Q7 p7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3D (z:=q) a13 a31 y6 y8 z9 p0 p1 p2 (ugE q bad) y2 z7 y3 y1 (ubz q pos) z4 y4 z8 D5 L2 p7
  ·exact uB3E (z:=q) a13 a31 y6 z9 L1 p0 p1 p2 (ugE q bad) y2 z7 y3 y1 z4 L8 y4 z8 z1 D5 L2 p7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtU (z:=q) a19 a31 y6 y8 z9 p0 p1 p2 (ugB q bad) y2 z7 y3 y1 (ubz q pos) z4 y4 z8 z1 p7
  ·exact uBtV (z:=q) a19 a31 y6 y8 z9 L1 p0 p1 p2 (ugB q bad) y2 z7 y3 y1 z4 L8 y4 z8 z1 p7
 ·by_contra! bad
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3F (z:=q) (atom18 q gate.short63) (atom4823 q h4) (usA q geo.tr.2) (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) y8 (BF9002 q geo.tr.1) a20 a31 y5 y7 y6 p0 p1 p2 (uhRWide q b.n3 h4) y2 z7 y3 y1 (ubz q pos) y9 z3 y4 z8 p7
  ·exact uB3G (z:=q) (payR24016420000 q (by simpa only [q,y0] using prices)) (atom4823 q h4) (LF6257 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (uej q band.cc) (BF8013 q band) a20 a31 y5 y7 y6 y8 p0 p1 p2 (uhRWide q b.n3 h4) y2 z7 y3 y1 y9 z3 y4 z8 p7
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3H (z:=q) a13 a31 y6 y8 p0 p1 p2 (ugj q badL) y2 z7 y3 y1 (ubz q pos) y9 z3 y4 z8 D5 p7
  ·exact uB3I (z:=q) a13 a31 y6 z9 L1 p0 p1 p2 (ugj q badL) y2 z7 y3 y1 z4 L8 z3 y4 z8 z1 D5 p7
theorem uCYH {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have w2:=tight rfl
 norm_num at w2
 have fine2048:=band.fine2048 (by decide)
 have H0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
 have y5:=udf q b.p15
 have j5:=ue8 q r.r3
 have y7:=udr q b.p10
 have w8:=ug9 q b.p12
 have w6:=ud8 q r.r0
 have h0:=uen q r.r4
 have y6:=ueo q b.p11
 have y8:=ueR q b.p17
 have w9:=ueE q r.r6
 have p0:=um5 q cut
 have p1:=unN q mn
 have p2:=uAR3 q w2
 have y2:=udW q r.dn
 have L5:=ujr q H0
 have w0:=uf5 q r.tn
 have h9:=ugu q r.ht
 have y3:=udy q r.un
 have H8:=ufd q r.ha
 have H9:=ufe q r.sn
 have y1:=udX q b.p9
 have z4:=udY q b.p16
 have j0:=uiN q b.p16
 have y9:=ud3 q b.p8
 have h3:=ujf q b.p13
 have z3:=ueC q b.p14
 have w1:=ug5 q rfl
 have y4:=udh q b.n0
 have z8:=ueh q b.n1
 have z1:=udt q b.n3
 have L2:=uAT3 q prices
 have p7:=uAT5 q prices
 have G9:=uAgo q prices
 have J2:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpi (z:=q) (ugD78a q mv.dn mv.tn (w3 mv.dn bad)) (lift78x231600 q prices) (payR24016420000 q prices) (BF9003 q geo.tr.2) (BF9022 q band) (uz4 q r.r5) w8 y9 (ueI q band.xx) (LF5233 q prices) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) y8 a19 j0 h3 (urv q mv.roof.ldeg) J2 a10 a31 y5 j5 h0 p0 p1 p2 (ugDOld77 q mv.dn mv.tn (w3 mv.dn bad)) h9 y3 H8 H9 y1 (ubz q pos) z3 y4 z8 z1 L2 p7
  ·exact uBpt (z:=q) (ugD78a q mv.dn mv.tn (w3 mv.dn bad)) (lift78x231600 q prices) (guard77x9640 q gate.nqFour76) a19 (ueI q band.xx) (LF5233 q prices) (atom11 q gate.crossFour73) (uej q band.cc) (BF8013 q band) a10 a31 y5 j5 w6 h0 w9 p0 p1 p2 (ugDOld77 q mv.dn mv.tn (w3 mv.dn bad)) h9 y3 H8 H9 y1 z4 z3 y4 z8 z1 L2 p7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp4 (z:=q) a19 a31 y5 y7 y6 p0 p1 (ugb q bad) p2 y2 L5 w0 y1 (ubz q pos) y9 z3 w1 z8 z1 L2
  ·exact uBqF (z:=q) a19 a31 y5 y7 y6 y8 p0 p1 (ugb q bad) p2 y2 w0 y3 y1 y9 z3 z8 z1 L2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqQ (z:=q) a19 a31 y5 y7 w8 y6 y8 p0 p1 p2 y2 L5 w0 y3 y1 (ubz q pos) j0 y9 h3 z3 w1 z8 z1 L2 p7 G9 J2 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBqb (z:=q) a19 a31 y5 y7 y6 y8 p0 p1 p2 y2 L5 w0 y3 y1 y9 z3 w1 z8 z1 L2 p7 G9 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have w2:=tight rfl
   norm_num at w2
   have fine2048:=band.fine2048 (by decide)
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
   have y5:=udf q b.p15
   have j5:=ue8 q r.r3
   have y7:=udr q b.p10
   have w6:=ud8 q r.r0
   have h0:=uen q r.r4
   have w9:=ueE q r.r6
   have p0:=um5 q cut
   have p1:=unN q mn
   have p2:=uAR3 q w2
   have H7:=uft q boost0
   have S2:=uiY q bound
   have S3:=uid q gm
   have h7:=ug3 q jn
   have K4:=umJ q ln
   have y1:=udX q b.p9
   have z4:=udY q b.p16
   have y9:=ud3 q b.p8
   have z3:=ueC q b.p14
   have y4:=udh q b.n0
   have z1:=udt q b.n3
   have L2:=uAT3 q prices
   have p7:=uAT5 q prices
   have G9:=uAgo q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBqm (z:=q) (urv q mv.roof.ldeg) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (atom180567 q failB) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ud3 q b.p8) (ujf q b.p13) (ueI q band.xx) (ug5 q rfl) (uCJ4 q prices rfl) (atom791719 q failB) (atom792416 q failB) (guard77x9640 q gate.nqFour76) (uqG q geo.tr.1) (atom0 q bad5) (uge q lm) (atom4817 q failB) (atom2 q bad3) (atom6 q bad6) a17 a31 y5 j5 y7 h0 p0 p1 p2 H7 S2 S3 h7 K4 y1 (ubz q pos) z3 y4 z1 L2 p7 G9
   ·exact uBqx (z:=q) (atom180567 q failB) (lift78x231600 q prices) (ueI q band.xx) (ug5 q rfl) (uCJ4 q prices rfl) (atom792416 q failB) (guard77x9640 q gate.nqFour76) (atom0 q bad5) (uge q lm) (atom4817 q failB) (atom2 q bad3) (atom6 q bad6) a17 a31 y5 j5 y7 w6 w9 p0 p1 p2 H7 S2 S3 h7 K4 y1 z4 y9 z3 y4 z1 L2 p7 G9
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have w2:=tight rfl
   norm_num at w2
   have a10:=atom10 q gate.crossFour68
   have y5:=udf q b.p15
   have y7:=udr q b.p10
   have w6:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y8:=ueR q b.p17
   have w9:=ueE q r.r6
   have p0:=um5 q cut
   have p1:=unN q mn
   have p2:=uAR3 q w2
   have y2:=udW q r.dn
   have h9:=ugu q r.ht
   have y3:=udy q r.un
   have h7:=ug3 q jn
   have y1:=udX q b.p9
   have z4:=udY q b.p16
   have y9:=ud3 q b.p8
   have z6:=ueI q band.xx
   have z3:=ueC q b.p14
   have y4:=udh q b.n0
   have z1:=udt q b.n3
   have F1:=uCJ5 q prices
   have L2:=uAT3 q prices
   have p7:=uAT5 q prices
   have G9:=uAgo q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBq8 (z:=q) (uen q r.r4) (uft q boost0) (ug5 q rfl) (w4 q fit.range) (uCJ4 q prices rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (uge q lm) (uiE q gn) (atom17 q failB) a10 y5 y7 w6 y6 p0 p1 p2 (ugM q bad) y2 h9 y3 h7 y1 (ubz q pos) y9 z6 z3 y4 z1 F1 L2 p7 G9
   ·exact uBrJ (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ug5 q rfl) (w4 q fit.range) (uCJ4 q prices rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (uge q lm) (uiE q gn) (atom17 q failB) a10 y5 y7 w6 y8 w9 p0 p1 p2 (ugM q bad) y2 h9 y3 h7 y1 z4 y9 z6 z3 y4 z1 F1 L2 p7 G9
theorem stf256 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have w2:=tight rfl
 norm_num at w2
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have y5:=udf q b.p15
 have y7:=udr q b.p10
 have w8:=ug9 q b.p12
 have y6:=ueo q b.p11
 have y8:=ueR q b.p17
 have z9:=uiy q b.r0
 have L1:=uiz q b.r3
 have p5:=um2 q cut
 have h6:=upi q mn
 have j3:=uARw q w2
 have z2:=uej q band.cc
 have y2:=udW q (le_refl 0)
 have z7:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z5:=ueb q band.cap
 have y1:=udX q b.p9
 have z4:=udY q b.p16
 have j0:=uiN q b.p16
 have y9:=ud3 q b.p8
 have h3:=ujf q b.p13
 have L8:=uhS q b.p13
 have z6:=ueI q band.xx
 have z3:=ueC q b.p14
 have w1:=ug5 q rfl
 have y4:=udh q b.n0
 have z8:=ueh q b.n1
 have z1:=udt q b.n3
 have D9:=uCJE q (by simpa only [q,y0] using prices) rfl
 have S5:=uCJI q (by simpa only [q,y0] using prices) rfl
 have Q1:=uCJf q (by simpa only [q,y0] using prices) rfl
 have C0:=uCJh q (by simpa only [q,y0] using prices) rfl
 have Q8:=uCLY q (by simpa only [q,y0] using prices)
 have S6:=uAx6 q (by simpa only [q,y0] using prices)
 have G7:=uAgK q (by simpa only [q,y0] using prices)
 have J9:=uAgP q (by simpa only [q,y0] using prices)
 have S0:=uAyf q (by simpa only [q,y0] using prices)
 have J1:=uAyi q (by simpa only [q,y0] using prices)
 have C9:=uww q geo.tr.2
 have J4:=uws q geo.tr.1
 have j8:=usA q geo.tr.2
 have Q5:=u2A q geo.tr.1
 have D0:=uAFE q band
 have D7:=uvs q geo.tr.1
 have S7:=uCFq q band
 have N2:=u0M q geo.tr.2
 constructor
 ·by_contra! bad
  exact uB3J (z:=q) (upi q mn) (payR3017567000 q (by simpa only [q,y0] using prices)) (ueC q b.p14) (uqA q b.hz) (uAx6 q (by simpa only [q,y0] using prices)) y4 (atom8 q gate.cross15) (LF6030 q (by simpa only [q,y0] using prices)) a10 a19 a29 y5 y7 y6 y8 p5 j3 (ugS q bad) z2 y2 z7 y3 z5 y1 y9 w1 z1 D9 J1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3K (z:=q) (udf q b.p15) (ug9 q b.p12) (uoP q b.r1) (payR3011630000 q (by simpa only [q,y0] using prices)) (payR3017567000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (uqA q b.hz) (payR4023836000 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (uf5 q le_rfl) (LF6030 q (by simpa only [q,y0] using prices)) (LF6042 q (by simpa only [q,y0] using prices)) z3 (LF6127 q (by simpa only [q,y0] using prices)) a29 (uCJJ q (by simpa only [q,y0] using prices)) Q8 a9 a20 y7 y6 y8 z9 p5 h6 j3 (uf9 q bad) z2 y2 z7 y3 y1 (ubz q pos) z4 j0 z6 w1 y4 z8 D9 S5 Q1 C0 J9 S7 D0 J4 j8
  ·exact uB3L (z:=q) (payR3011630000 q (by simpa only [q,y0] using prices)) (payR3017567000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (payR4023836000 q (by simpa only [q,y0] using prices)) (boost77x241162 q (by simpa only [q,y0] using spprices)) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (uf5 q le_rfl) (LF6030 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (LF6042 q (by simpa only [q,y0] using prices)) (LF6127 q (by simpa only [q,y0] using prices)) a29 (uCJJ q (by simpa only [q,y0] using prices)) Q8 a9 a20 y5 y7 w8 y6 y8 z9 p5 h6 j3 (uf9 q bad) z2 y2 z7 y3 y1 (u6I q neg) z4 j0 y9 h3 z6 z3 w1 y4 z8 D9 S5 Q1 C0 J9 S7 D0 Q5 C9
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3M (z:=q) (uAFG q band) z3 (atom11130 q gate.crossEven73x77) (BF9062 q band) (atom12 q gate.cross3) y8 j0 z6 (LF6045 q (by simpa only [q,y0] using prices)) j8 Q5 a13 a29 (atom34 q bad) y5 y7 y6 p5 h6 j3 y2 z7 y3 z5 y1 (ubz q pos) y9 y4 z1 S6 J1
  ·exact uB3N (z:=q) (ueh q b.n1) (payR4023836000 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (uAFG q band) (atom12 q gate.cross3) h6 z6 z3 (LF6045 q (by simpa only [q,y0] using prices)) (uCFE q band) a13 a29 (atom34 q bad) y5 y7 y6 y8 z9 p5 j3 z2 y2 z7 y3 z5 y1 z4 y4 z1 S6 J1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3O (z:=q) (uiy q b.r0) (uoP q b.r1) (atom20 q gate.wr72) (payR3011630000 q (by simpa only [q,y0] using prices)) (payR3017567000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (uqA q b.hz) (payR4023836000 q (by simpa only [q,y0] using prices)) a11 (gridBand791132 q band) (gridBand791141 q band) j8 (uCFE q band) w8 y8 (atom18 q gate.short63) a29 z2 j0 h3 (uf5 q le_rfl) (LF6127 q (by simpa only [q,y0] using prices)) (LF6030 q (by simpa only [q,y0] using prices)) (LF6045 q (by simpa only [q,y0] using prices)) (LF6042 q (by simpa only [q,y0] using prices)) J4 D0 Q8 (uCJF q (by simpa only [q,y0] using prices)) (uCJJ q (by simpa only [q,y0] using prices)) (uCJg q (by simpa only [q,y0] using prices)) a9 y5 y7 y6 p5 h6 j3 (ugA q bad) y2 z7 y3 z5 y1 (ubz q pos) y9 z6 w1 y4 D9 S5 J9 S0
  ·exact uB3P (z:=q) (payR3011630000 q (by simpa only [q,y0] using prices)) (payR3017567000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (payR4023836000 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (boost77x241163 q (by simpa only [q,y0] using spprices)) (gridBand791129 q band) (bandU791414 q band) (LF6045 q (by simpa only [q,y0] using prices)) (LF6030 q (by simpa only [q,y0] using prices)) (LF6042 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) (LF6127 q (by simpa only [q,y0] using prices)) h6 y4 S0 (uCJF q (by simpa only [q,y0] using prices)) z3 (uCJg q (by simpa only [q,y0] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a20 a29 (uCJJ q (by simpa only [q,y0] using prices)) S7 a9 y5 y7 y6 y8 p5 j3 (ugA q bad) z2 y2 z7 y3 z5 y1 y9 z6 w1 D9 S5 Q1 Q8 J9
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3Q (z:=q) (uiy q b.r0) (uoP q b.r1) (payR3011630000 q (by simpa only [q,y0] using prices)) (payR3017567000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (payR4023836000 q (by simpa only [q,y0] using prices)) w8 z2 z7 j0 h3 (boost77x241163 q (by simpa only [q,y0] using spprices)) J4 j8 (BF9062 q band) (BF9066 q band) (gridBand791126 q band) (gridBand791135 q band) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) S6 (LF6042 q (by simpa only [q,y0] using prices)) (LF6045 q (by simpa only [q,y0] using prices)) (LF6127 q (by simpa only [q,y0] using prices)) (atom12 q gate.cross3) (uCJg q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) z3 y8 a29 (uCJJ q (by simpa only [q,y0] using prices)) S7 (atom11 q gate.crossFour73) a13 y5 y7 y6 p5 h6 j3 (ugL q bad) y2 y3 z5 y1 (ubz q pos) y9 z6 w1 y4 S5 Q1 Q8 S0
  ·exact uB3R (z:=q) (uiy q b.r0) (payR3011630000 q (by simpa only [q,y0] using prices)) (payR3017567000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (payR4023836000 q (by simpa only [q,y0] using prices)) (gridBand791126 q band) z7 (boost77x241163 q (by simpa only [q,y0] using spprices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (LF6045 q (by simpa only [q,y0] using prices)) (LF6042 q (by simpa only [q,y0] using prices)) (LF6127 q (by simpa only [q,y0] using prices)) (atom12 q gate.cross3) (uCJg q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) z3 h6 a29 (uCJJ q (by simpa only [q,y0] using prices)) S7 (atom11 q gate.crossFour73) a13 y5 y7 y6 y8 p5 j3 (ugL q bad) z2 y2 y3 z5 y1 y9 z6 w1 y4 S5 Q1 Q8 S0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3S (z:=q) z8 (boost77x241165 q (by simpa only [q,y0] using spprices)) (uAFG q band) y8 j0 z3 (atom11130 q gate.crossEven73x77) j8 Q5 D0 (atom12 q gate.cross3) z6 (uf5 q le_rfl) (LF6045 q (by simpa only [q,y0] using prices)) z1 (BF9017 q gate.crossEven75) a13 a29 y5 y7 y6 p5 h6 j3 (ugK q bad) y2 z7 y3 z5 y1 (ubz q pos) y9 y4 S6 S0 J1
  ·exact uB3T (z:=q) z8 (boost77x241165 q (by simpa only [q,y0] using spprices)) h6 (atom11130 q gate.crossEven73x77) (uCFE q band) (BF18176 q gate.crossEven75x77) (atom12 q gate.cross3) z6 z3 (uf5 q le_rfl) (LF6045 q (by simpa only [q,y0] using prices)) z1 (BF9017 q gate.crossEven75) a13 a29 y5 y7 y6 y8 z9 p5 j3 (ugK q bad) z2 y2 z7 y3 z5 y1 z4 y4 S6 S0 J1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3U (z:=q) (payR3011630000 q (by simpa only [q,y0] using prices)) (payR3017567000 q (by simpa only [q,y0] using prices)) (payR4023836000 q (by simpa only [q,y0] using prices)) z2 (atom11130 q gate.crossEven73x77) (uAFG q band) y8 j0 z3 j8 Q5 D0 (atom12 q gate.cross3) z6 (LF6045 q (by simpa only [q,y0] using prices)) a13 a29 y5 y7 y6 p5 h6 j3 (ugJ q bad) y2 z7 y3 z5 y1 (ubz q pos) y9 y4 z1 S6 J1
  ·exact uB3V (z:=q) (uf5 q (le_refl 0)) z8 (atom11130 q gate.crossEven73x77) (boost77x241165 q (by simpa only [q,y0] using spprices)) h6 (uCFE q band) (atom12 q gate.cross3) z6 z3 (LF6045 q (by simpa only [q,y0] using prices)) a13 a29 y5 y7 y6 y8 z9 p5 j3 (ugJ q bad) z2 y2 z7 y3 z5 y1 z4 y4 z1 S6 J1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3W (z:=q) (uiy q b.r0) (uoP q b.r1) (payR3017567000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (udt q b.n3) w8 j0 h3 J4 y8 a20 (uf5 q le_rfl) (LF6030 q (by simpa only [q,y0] using prices)) (BF9032 q band) a9 a19 a29 y5 y7 y6 p5 h6 j3 (ugC q bad) y2 z7 y3 y1 (ubz q pos) y9 w1 y4 D9 S0 J1
  ·exact uB3X (z:=q) (payR3011630000 q (by simpa only [q,y0] using prices)) (payR3017567000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (gridBand791129 q band) (bandU791414 q band) a20 (uf5 q le_rfl) (LF6030 q (by simpa only [q,y0] using prices)) z3 h6 S7 a9 a19 a29 y5 y7 y6 y8 p5 j3 (ugC q bad) z2 y2 z7 y3 y1 y9 w1 y4 D9 S0 J1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3Y (z:=q) (atom11130 q gate.crossEven73x77) (payR23013809000 q (by simpa only [q,y0] using prices)) (payR3017567000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (payR4023836000 q (by simpa only [q,y0] using prices)) a13 a29 y6 y8 z9 p5 h6 (ugE q bad) y2 z7 y3 (ukz q fee pos) y1 (ubz q pos) z4 z6 w1 y4 z1 S5 S6 S0
  ·exact uB3Z (z:=q) (atom11130 q gate.crossEven73x77) (payR23013809000 q (by simpa only [q,y0] using prices)) (payR3017567000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (ueh q b.n1) (LF6045 q (by simpa only [q,y0] using prices)) a13 a29 y6 z9 L1 p5 h6 j3 (ugE q bad) y2 z7 y3 y1 z4 L8 z6 w1 y4 z1 S5 S6 G7 S0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtW (z:=q) (payR3017567000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (ueh q b.n1) (uAx6 q (by simpa only [q,y0] using prices)) a10 a19 a29 y6 y8 z9 p5 h6 (ugB q bad) y2 z7 y3 (ukz q fee pos) y1 (ubz q pos) z4 z6 w1 y4 z1 S5 J1
  ·exact uBtX (z:=q) (payR3017567000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (ueh q b.n1) (uAx6 q (by simpa only [q,y0] using prices)) a10 a19 a29 y6 y8 z9 L1 p5 h6 j3 (ugB q bad) y2 z7 y3 y1 z4 L8 z6 w1 y4 z1 S5 J1
 ·by_contra! bad
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3a (z:=q) (payR3017567000 q (by simpa only [q,y0] using prices)) (atom4822 q w7) (atom4824 q H3) (guard77x9642 q gate.cross22) (uf5 q le_rfl) (LF6042 q (by simpa only [q,y0] using prices)) (LF6127 q (by simpa only [q,y0] using prices)) (ulDWide q b.n3 w7) (atom18 q gate.short63) (uCJF q (by simpa only [q,y0] using prices)) (uCJg q (by simpa only [q,y0] using prices)) (LF5189 q (by simpa only [q,y0] using spprices)) y5 (uoP q b.r1) a29 (uCJJ q (by simpa only [q,y0] using prices)) (j9 q H3 b.n3) z9 z4 a9 a20 y7 w8 y6 y8 p5 h6 j3 (uhRWide q b.n3 h4) z2 y2 z7 y3 z5 y1 (ubz q pos) j0 y9 h3 z6 w1 y4 z8 D9 S5 Q1 C0 J9 S7 D0 D7 N2
  ·exact uB3b (z:=q) (payR3017567000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (atom4822 q w7) (atom4824 q H3) (guard77x9640 q gate.nqFour76) (uf5 q le_rfl) (LF6042 q (by simpa only [q,y0] using prices)) (LF6127 q (by simpa only [q,y0] using prices)) (ulDWide q b.n3 w7) (uCJF q (by simpa only [q,y0] using prices)) (uCJg q (by simpa only [q,y0] using prices)) (LF5189 q (by simpa only [q,y0] using spprices)) h6 (atom18 q gate.short63) a29 (uCJJ q (by simpa only [q,y0] using prices)) (j9 q H3 b.n3) a9 a20 y5 y7 y6 y8 p5 j3 (uhRWide q b.n3 h4) z2 y2 z7 y3 y1 y9 z6 z3 w1 y4 z8 D9 S5 Q1 C0 J9 S7 D0
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3c (z:=q) (atom11130 q gate.crossEven73x77) (payR3017567000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (payR4023836000 q (by simpa only [q,y0] using prices)) a13 a29 y6 y8 z9 p5 h6 j3 (ugj q badL) y2 z7 y3 y1 (ubz q pos) z4 z6 w1 y4 S5 S6 S0 J1
  ·exact uB3d (z:=q) (atom11130 q gate.crossEven73x77) (payR3017567000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (LF6042 q (by simpa only [q,y0] using prices)) (LF6045 q (by simpa only [q,y0] using prices)) a13 a29 y6 z9 L1 p5 h6 j3 (ugj q badL) y2 z7 y3 y1 z4 L8 z6 w1 y4 z1 S5 S6 G7 S0
theorem uCYI {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have w2:=tight rfl
 norm_num at w2
 have fine256:=band.fine256 (by decide)
 have H0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a29:=atom29 q fine256
 have y5:=udf q b.p15
 have j5:=ue8 q r.r3
 have y7:=udr q b.p10
 have w6:=ud8 q r.r0
 have h0:=uen q r.r4
 have y6:=ueo q b.p11
 have y8:=ueR q b.p17
 have w9:=ueE q r.r6
 have p5:=um2 q cut
 have h6:=upi q mn
 have j3:=uARw q w2
 have z2:=uej q band.cc
 have y2:=udW q r.dn
 have L5:=ujr q H0
 have w0:=uf5 q r.tn
 have h9:=ugu q r.ht
 have y3:=udy q r.un
 have H8:=ufd q r.ha
 have z5:=ueb q band.cap
 have H9:=ufe q r.sn
 have y1:=udX q b.p9
 have z4:=udY q b.p16
 have j0:=uiN q b.p16
 have y9:=ud3 q b.p8
 have z6:=ueI q band.xx
 have z3:=ueC q b.p14
 have w1:=ug5 q rfl
 have y4:=udh q b.n0
 have z8:=ueh q b.n1
 have z1:=udt q b.n3
 have G4:=uAfe q prices
 have X9:=uCJJ q prices
 have F0:=uCJg q prices
 have X2:=uAxS q prices
 have S6:=uAx6 q prices
 have G7:=uAgK q prices
 have J9:=uAgP q prices
 have J1:=uAyi q prices
 have J2:=uml q geo.tr.1
 have F6:=uAe0 q band
 have Q9:=uCEi q band
 have M4:=uAvQ q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrU (z:=q) (payR23013808000 q prices) (payR23013809000 q prices) (ugD144 q bad) (ujr q H0) (uf5 q r.tn) (payR3011630000 q prices) (ug5 q rfl) (uqA q b.hz) (atom6800006 q gate.new6800006) (urv q r.r2) z6 X9 (boost77x241105 q spprices) (boost77x241229 q spprices) J2 (ugD147 q (w3 mv.dn bad)) (uz4 q r.r5) (ug9 q b.p12) y8 j0 y9 (ujf q b.p13) (BF9002 q geo.tr.1) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) (LF6030 q prices) (LF6042 q prices) (LF6127 q prices) Q9 a10 a19 a29 y5 j5 h0 p5 h6 j3 (ugDOld77 q mv.dn mv.tn (w3 mv.dn bad)) h9 y3 H8 H9 y1 (ubz q pos) y4 z8 z1 G7 J9
  ·exact uBrf (z:=q) (upi q mn) (payR23013808000 q prices) (payR23013809000 q prices) (ugD144 q bad) (ujr q H0) (uf5 q r.tn) (payR3011630000 q prices) (ug5 q rfl) (atom6800006 q gate.new6800006) (atom6800010 q gate.new6800010) (uAes q band) (uAFE q band) (gridBand791126 q band) (gridBand791129 q band) (gridBand791135 q band) (shapeU791835 q band) z6 X9 (boost77x241105 q spprices) (boost77x241229 q spprices) (ugD147 q (w3 mv.dn bad)) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) (LF6030 q prices) (LF6042 q prices) (LF6127 q prices) z3 F6 a10 a19 a29 y5 j5 w6 h0 w9 p5 j3 (ugDOld77 q mv.dn mv.tn (w3 mv.dn bad)) z2 h9 y3 H8 H9 y1 z4 y4 z8 z1 G7 J9
 ·by_contra! bad
  exact uBrq (z:=q) (payR23013809000 q prices) (uf5 q r.tn) (payR3017567000 q prices) a19 a29 y5 y7 y6 y8 p5 j3 (ugb q bad) z2 y2 y3 z5 y1 y9 z8 z1 J9 J1
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr1 (z:=q) (boost77x241229 q spprices) (payR3011630000 q prices) (payR3012062000 q prices) (payR3017567000 q prices) (payR4023836000 q prices) (uqA q b.hz) (LF6039 q prices) (LF6040 q prices) (LF6041 q prices) (LF6042 q prices) y4 (LF6043 q prices) z1 (LF5234 q prices) (LF5235 q prices) a19 a29 y5 y7 y6 y8 p5 h6 j3 z2 y2 L5 w0 y3 y1 (ubz q pos) j0 y9 z6 z3 w1 z8 G4 X9 F0 X2 S6 J9 J1 Q9 J2 M4 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBsC (z:=q) (payR23013809000 q prices) (boost77x241229 q spprices) (payR3011630000 q prices) (payR3012062000 q prices) (payR3017567000 q prices) (payR4023836000 q prices) (uqA q b.hz) (uAyf q prices) (LF6039 q prices) (LF6040 q prices) (LF6041 q prices) (LF6042 q prices) y4 (LF6127 q prices) h6 (LF6043 q prices) Q9 z1 (LF5234 q prices) (LF5235 q prices) a19 a29 y5 y7 y6 y8 p5 j3 z2 y2 L5 w0 y3 y1 y9 z6 z3 w1 z8 G4 X9 F0 X2 S6 J9 J1 F6 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have w2:=tight rfl
   norm_num at w2
   have a17:=atom17 q failB
   have y5:=udf q b.p15
   have j5:=ue8 q r.r3
   have y7:=udr q b.p10
   have w6:=ud8 q r.r0
   have w9:=ueE q r.r6
   have p5:=um2 q cut
   have j3:=uARw q w2
   have H7:=uft q boost0
   have z2:=uej q band.cc
   have S2:=uiY q bound
   have S3:=uid q gm
   have h7:=ug3 q jn
   have K4:=umJ q ln
   have y1:=udX q b.p9
   have z4:=udY q b.p16
   have y9:=ud3 q b.p8
   have z3:=ueC q b.p14
   have y4:=udh q b.n0
   have z8:=ueh q b.n1
   have z1:=udt q b.n3
   have G4:=uAfe q prices
   have X2:=uAxS q prices
   have G7:=uAgK q prices
   have J9:=uAgP q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBsN (z:=q) (atom180607 q failB) (payR3011630000 q prices) (payR3012062000 q prices) (ufd q r.ha) (ufe q r.sn) (LF6039 q prices) (atom792422 q failB) (atom792426 q failB) (LF6042 q prices) (atom180567 q failB) (atom180591 q failB) (lift78x181138 q prices) (payJC396854 q prices) (atom2 q bad3) (uqA q b.hz) (atom4817 q failB) (atom4818 q bad8) (LF6040 q prices) (LF6127 q prices) (uf5 q r.tn) (ueI q band.xx) (uCJJ q prices) (LF6041 q prices) (LF6045 q prices) (uen q r.r4) (udW q r.dn) (atom6 q bad6) (atom7 q bad7) (uAyf q prices) (uAyi q prices) (uge q lm) (uiE q gn) (LF5234 q prices) (atom29 q fine256) (LF5235 q prices) (uAe0 q band) (atom3 q bad4) a17 y5 j5 y7 w6 p5 j3 H7 z2 S2 S3 h7 K4 y1 (ubz q pos) y9 z3 y4 z8 z1 G4 X2 G7 J9
   ·exact uBsY (z:=q) (atom180607 q failB) (payR3011630000 q prices) (payR3012062000 q prices) (ufd q r.ha) (ufe q r.sn) (LF6039 q prices) (LF6042 q prices) (atom792422 q failB) (atom792426 q failB) (atom180567 q failB) (atom180591 q failB) (lift78x181138 q prices) (atom2 q bad3) (uqA q b.hz) (atom4817 q failB) (atom4818 q bad8) (LF6040 q prices) (LF6127 q prices) (uf5 q r.tn) (ueI q band.xx) (uCJJ q prices) (LF6041 q prices) (LF6045 q prices) (uen q r.r4) (udW q r.dn) (atom6 q bad6) (atom7 q bad7) (uAyf q prices) (uAyi q prices) (uge q lm) (uiE q gn) (LF5234 q prices) (atom29 q fine256) (LF5235 q prices) (uAe0 q band) (atom3 q bad4) a17 y5 j5 y7 w6 w9 p5 j3 H7 z2 S2 S3 h7 K4 y1 z4 y9 z3 y4 z8 z1 G4 X2 G7 J9
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have w2:=tight rfl
   norm_num at w2
   have a10:=atom10 q gate.crossFour68
   have y5:=udf q b.p15
   have y7:=udr q b.p10
   have w6:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y8:=ueR q b.p17
   have w9:=ueE q r.r6
   have p5:=um2 q cut
   have j3:=uARw q w2
   have z2:=uej q band.cc
   have y2:=udW q r.dn
   have h9:=ugu q r.ht
   have y3:=udy q r.un
   have h7:=ug3 q jn
   have z5:=ueb q band.cap
   have y1:=udX q b.p9
   have z4:=udY q b.p16
   have y9:=ud3 q b.p8
   have z3:=ueC q b.p14
   have y4:=udh q b.n0
   have z1:=udt q b.n3
   have G4:=uAfe q prices
   have N8:=uCJF q prices
   have S0:=uAyf q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBsj (z:=q) (ueE q r.r6) (ujr q H0) (payR3011630000 q prices) (payR3012062000 q prices) (payR3017567000 q prices) (udY q b.p16) (ug5 q rfl) (uen q r.r4) (atom29 q fine256) (ueI q band.xx) (uAyi q prices) (w5 q fit.low) (w4 q fit.range) (LF6041 q prices) (LF6045 q prices) (LF6030 q prices) a10 y5 y7 w6 y6 p5 j3 (ugM q bad) z2 y2 h9 y3 h7 z5 y1 (ubz q pos) y9 z3 y4 z1 G4 N8 S0
   ·exact uBsu (z:=q) (ujr q H0) (payR3011630000 q prices) (payR3012062000 q prices) (payR3017567000 q prices) (ug5 q rfl) (uen q r.r4) (atom29 q fine256) (ueI q band.xx) (uAyi q prices) (w5 q fit.low) (w4 q fit.range) (LF6041 q prices) (LF6045 q prices) (LF6030 q prices) a10 y5 y7 w6 y8 w9 p5 j3 (ugM q bad) z2 y2 h9 y3 h7 z5 y1 z4 y9 z3 y4 z1 G4 N8 S0
theorem stf32 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have X6:=(band.cut32x73 rfl).2
 have w2:=tight rfl
 norm_num at w2
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have y5:=udf q b.p15
 have y7:=udr q b.p10
 have w8:=ug9 q b.p12
 have y6:=ueo q b.p11
 have K1:=uwd q b.r2
 have y8:=ueR q b.p17
 have z9:=uiy q b.r0
 have h8:=umC q cut
 have S1:=uon q mn
 have H6:=uoP q b.r1
 have L1:=uiz q b.r3
 have L7:=upJ q X6
 have p4:=uARo q w2
 have z2:=uej q band.cc
 have y2:=udW q (le_refl 0)
 have w0:=uf5 q (le_refl 0)
 have z7:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z5:=ueb q band.cap
 have y1:=udX q b.p9
 have z4:=udY q b.p16
 have j0:=uiN q b.p16
 have y9:=ud3 q b.p8
 have h3:=ujf q b.p13
 have L8:=uhS q b.p13
 have z6:=ueI q band.xx
 have z3:=ueC q b.p14
 have S4:=uuE q rfl
 have w1:=ug5 q rfl
 have G3:=uqA q b.hz
 have y4:=udh q b.n0
 have z8:=ueh q b.n1
 have z1:=udt q b.n3
 have j7:=give7 q (by simpa only [q,y0] using prices)
 have H4:=give35 q (by simpa only [q,y0] using prices)
 have S8:=give44 q (by simpa only [q,y0] using prices)
 have J7:=give63 q (by simpa only [q,y0] using prices)
 have N6:=uCI3 q (by simpa only [q,y0] using spprices) rfl
 have C2:=uCKF q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have G6:=uCLI q (by simpa only [q,y0] using prices) rfl
 have J8:=uAxz q (by simpa only [q,y0] using prices)
 have C3:=uAyS q (by simpa only [q,y0] using prices)
 have h5:=uAT1 q (by simpa only [q,y0] using prices)
 have j6:=uAgW q (by simpa only [q,y0] using prices)
 have J2:=uml q geo.tr.1
 have J4:=uws q geo.tr.1
 have j8:=usA q geo.tr.2
 have D1:=uATa q band
 have D6:=u7N q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3e (z:=q) z1 j6 y8 z2 w0 z6 y4 j7 h5 (BF9014 q band) a8 a10 a19 y5 y7 y6 h8 S1 L7 p4 (ugS q bad) y2 z7 y3 z5 y1 (ubz q pos) y9 w1 H4 S8 G6
  ·exact uB3f (z:=q) z1 j6 w0 y4 j7 h5 (BF9014 q band) a8 a10 a19 y5 y7 y6 y8 p4 (ugS q bad) z2 y2 z7 y3 z5 y1 y9 z6 z3 w1 H4 S8 G6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3g (z:=q) a9 a18 a20 y5 y7 w8 y6 K1 y8 z9 h8 S1 H6 L7 p4 (uf9 q bad) z2 y2 w0 z7 y3 z5 (ukz q fee pos) y1 (ubz q pos) z4 j0 z6 y4 z8 j7 J7 h5 j6 D6 J2 j8
  ·exact uB3h (z:=q) a9 a18 a20 y5 y7 w8 y6 y8 z9 h8 S1 L7 p4 (uf9 q bad) z2 y2 w0 z7 y3 z5 y1 z4 h3 z6 z3 y4 z8 j7 J7 h5 j6 D6 J2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3i (z:=q) a12 (atom34 q bad) y5 y7 y6 y8 z9 p4 z2 y2 z7 y3 z5 (ukz q fee pos) y1 z4 y4 z1 J8 h5 j6
  ·exact uB3j (z:=q) a12 j7 j6 a13 (atom34 q bad) y5 y7 y6 y8 z9 p4 z2 y2 z7 y3 z5 y1 z4 z6 z3 w1 y4 z1 H4 G6 J8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3k (z:=q) (uf5 q (le_refl 0)) (payR4017248000 q (by simpa only [q,y0] using prices)) S8 (lift78x231805 q (by simpa only [q,y0] using prices)) (stairPrice77x32 q band) a8 a9 a19 a20 y5 y7 w8 y6 K1 y8 z9 h8 S1 H6 L7 p4 (ugA q bad) z2 y2 z7 y3 z5 (ukz q fee pos) y1 (ubz q pos) z4 j0 z6 w1 y4 z8 z1 j7 H4 J7 G6 h5 j6 D1 J4 j8
  ·exact uB3l (z:=q) (uf5 q (le_refl 0)) (payR4017248000 q (by simpa only [q,y0] using prices)) S8 (stairPrice77x32 q band) a8 a9 a19 a20 y5 y7 y6 y8 p4 (ugA q bad) z2 y2 z7 y3 z5 y1 y9 z6 z3 w1 y4 z8 z1 j7 H4 J7 G6 h5 j6 D1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3m (z:=q) (payR4017248000 q (by simpa only [q,y0] using prices)) H4 (atom140972 q gate.crossRear9) (BF9027 q band) S1 L7 (ui6 q rfl) (LF5190 q (by simpa only [q,y0] using prices)) J8 a12 z2 w0 z6 j7 D1 (atom11 q gate.crossFour73) a13 y5 y7 y6 y8 h8 p4 (ugL q bad) y2 y3 z5 y1 (ubz q pos) y9 y4 z8 J7 h5 j6
  ·exact uB3n (z:=q) (uAvY q band) (step77x32 q band) H4 (atom140972 q gate.crossRear9) z9 z4 h5 (LF5190 q (by simpa only [q,y0] using prices)) J7 J8 (ui6 q rfl) a12 D1 (BF8005 q band) (atom11 q gate.crossFour73) a13 y5 y7 y6 y8 p4 (ugL q bad) z2 y2 w0 y3 z5 y1 y9 z6 z3 y4 z8 j7 j6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3o (z:=q) (LF5190 q (by simpa only [q,y0] using prices)) a12 a13 y5 y7 y6 y8 z9 p4 (ugK q bad) z2 y2 z7 y3 z5 (ukz q fee pos) y1 z4 z6 S4 y4 C2 J8 j6
  ·exact uB3p (z:=q) a12 a13 y5 y7 y6 y8 z9 p4 (ugK q bad) z2 y2 z7 y3 z5 y1 z4 z6 z3 y4 j7 H4 J8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3q (z:=q) (atom11130 q gate.crossEven73x77) (give44 q (by simpa only [q,y0] using prices)) H4 a12 y5 y7 y6 y8 z9 p4 (ugJ q bad) z2 y2 z7 y3 z5 (ukz q fee pos) y1 z4 y4 z1 J8 h5 j6
  ·exact uB3r (z:=q) (atom11130 q gate.crossEven73x77) y8 j7 j6 a12 y5 y7 y6 z9 p4 (ugJ q bad) z2 y2 z7 y3 z5 y1 z4 y9 z6 z3 w1 y4 z1 H4 G6 J8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3s (z:=q) (payR4017248000 q (by simpa only [q,y0] using prices)) a20 (boost77x241009 q (by simpa only [q,y0] using prices)) (payJB499614 q (by simpa only [q,y0] using prices)) (guard77x9642 q gate.cross22) (BF9014 q band) G3 (guard77x9640 q gate.nqFour76) a8 a9 a10 a19 y5 y7 w8 y6 K1 y8 z9 h8 S1 H6 L7 p4 (ugC q bad) z2 y2 w0 z7 y3 z5 (ukz q fee pos) y1 (ubz q pos) z4 j0 z6 w1 y4 z1 j7 H4 S8 J7 G6 h5 j6 D1 J4 j8
  ·exact uB3t (z:=q) (payR4017248000 q (by simpa only [q,y0] using prices)) (boost77x241009 q (by simpa only [q,y0] using prices)) (lift78x231805 q (by simpa only [q,mul_zero,add_zero] using prices)) G3 (guard77x9640 q gate.nqFour76) (stairPrice77x32 q band) a8 a9 a10 a19 y5 y7 y6 y8 p4 (ugC q bad) z2 y2 w0 z7 y3 z5 y1 y9 z6 z3 w1 y4 z1 j7 H4 S8 J7 G6 h5 j6 D1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3u (z:=q) (ui6 q rfl) (LF5190 q (by simpa only [q,y0] using prices)) a13 y6 y8 z9 h8 S1 L7 (ugE q bad) y2 y3 z5 (ukz q fee pos) y1 (ubz q pos) z4 S4 y4 z8 j7 C2 J8 j6
  ·exact uB3v (z:=q) (atom11130 q gate.crossEven73x77) (ui6 q ht) (payR3021014000 q (by simpa only [q,y0] using prices)) (payR3022111000 q (by simpa only [q,y0] using prices)) y6 z9 z8 z1 (LF5190 q (by simpa only [q,y0] using prices)) a12 a13 h8 L1 p4 (ugE q bad) z2 y2 y3 z5 y1 z4 L8 z6 S4 y4 j7 H4 C2 J8 C3 j6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtY (z:=q) a19 y6 y8 z9 h8 S1 L7 (ugB q bad) y2 w0 y3 (ukz q fee pos) y1 (ubz q pos) z4 y4 z8 z1 j7
  ·exact uBtZ (z:=q) a10 a19 y6 y8 z9 h8 L1 L7 p4 (ugB q bad) y2 w0 y3 z4 L8 z6 G3 y4 z8 z1 j7
 ·by_contra! bad
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3w (z:=q) a18 G3 (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (stairPrice77x32 q band) z2 y9 (atom4822 q w7) (atom4824 q H3) H6 (LF6238 q (by simpa only [q,y0] using prices)) j7 (LF5205 q (by simpa only [q,y0] using spprices)) w0 a9 a19 a20 y5 y7 w8 y6 K1 y8 z9 h8 S1 L7 p4 (ulDWide q b.n3 w7) (uhRWide q b.n3 h4) y2 z7 y3 z5 y1 (ubz q pos) z4 j0 z6 w1 y4 z8 J7 N6 h5 j6 D6 J4 j8
  ·exact uB3x (z:=q) (step77x32 q band) G3 (atom4823 q h4) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) a18 (atom4822 q w7) (atom4824 q H3) H4 (LF6238 q (by simpa only [q,y0] using prices)) (BF9061 q band) j7 (LF5205 q (by simpa only [q,y0] using spprices)) w0 a9 a19 a20 y5 y7 w8 y6 y8 z9 h8 S1 L7 p4 (ulDWide q b.n3 w7) (uhRWide q b.n3 h4) z2 y2 z7 y3 z5 y1 z4 y9 h3 z6 z3 w1 y4 z8 J7 N6 h5 j6 D6 J2
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB3y (z:=q) (payR3021004000 q (by simpa only [q,y0] using prices)) (payR3021014000 q (by simpa only [q,y0] using prices)) y5 (rectPrice77 q band) (rate78i6x184758 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (split145002 q gate.cross145002) (boost77x157097 q (by simpa only [q,mul_zero,add_zero] using prices)) (umf q badR) S8 h5 (atom11130 q gate.crossEven73x77) (u2A q geo.tr.1) (uCFG q band) (uAeu q geo.tr.1) H4 y7 z2 j0 z6 z3 w8 L1 h3 J7 J2 J4 j8 D6 (BF9003 q geo.tr.2) (BF9014 q band) (BF9064 q band) (BF9061 q band) (BF9026 q band) (BF9051 q band) w0 z1 (LF5190 q (by simpa only [q,y0] using prices)) y9 a12 D1 a13 y6 y8 z9 h8 S1 L7 p4 (ugj q badL) y2 z7 y3 z5 y1 (ubz q pos) z4 y4 z8 j7 J8 j6
  ·exact uB3z (z:=q) (payR3021004000 q (by simpa only [q,y0] using prices)) (payR3021014000 q (by simpa only [q,y0] using prices)) (payR3022111000 q (by simpa only [q,y0] using prices)) (payR4017248000 q (by simpa only [q,y0] using prices)) (atom6800001 q gate.new6800001) (panel80 q band) y5 (rate78i6x184758 q (by simpa only [q,y0] using prices)) (lift78x231805 q (by simpa only [q,y0] using prices)) (boost77x241168 q (by simpa only [q,y0] using spprices)) (step77x32 q band) (rectPrice77 q band) (contour77 q band) (stairPrice77x32 q band) (panelPrice78 q band) (guard77x9640 q gate.nqFour76) (split145002 q gate.cross145002) z7 y9 J8 h5 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (boost77x157097 q (by simpa only [q,mul_zero,add_zero] using prices)) (u2A q geo.tr.1) (uCFG q band) (uAeu q geo.tr.1) y7 j0 z3 H4 (LF6238 q (by simpa only [q,y0] using prices)) w8 K1 S8 J7 J2 J4 j8 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9014 q band) (BF9064 q band) (BF9061 q band) (BF9026 q band) (BF9051 q band) z1 (LF5190 q (by simpa only [q,y0] using prices)) y8 a12 S1 L7 D6 a13 y6 z9 h8 L1 p4 (umf q badR) (ugj q badL) z2 y2 w0 y3 z5 y1 z4 L8 z6 S4 y4 z8 j7 C2 j6
theorem movf32 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have U2:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have X6:=(band.cut32x73 rfl).2
 have w2:=tight rfl
 norm_num at w2
 have H0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a27:=atom27 q fit.size
 have y5:=udf q b.p15
 have j5:=ue8 q r.r3
 have y7:=udr q b.p10
 have w6:=ud8 q r.r0
 have h0:=uen q r.r4
 have y6:=ueo q b.p11
 have y8:=ueR q b.p17
 have w9:=ueE q r.r6
 have h8:=umC q cut
 have L7:=upJ q X6
 have p4:=uARo q w2
 have K2:=unh q r.bn
 have z2:=uej q band.cc
 have y2:=udW q r.dn
 have L5:=ujr q H0
 have w0:=uf5 q r.tn
 have h9:=ugu q r.ht
 have y3:=udy q r.un
 have H8:=ufd q r.ha
 have z5:=ueb q band.cap
 have H9:=ufe q r.sn
 have y1:=udX q b.p9
 have z4:=udY q b.p16
 have y9:=ud3 q b.p8
 have z6:=ueI q band.xx
 have z3:=ueC q b.p14
 have w1:=ug5 q rfl
 have G3:=uqA q b.hz
 have y4:=udh q b.n0
 have z8:=ueh q b.n1
 have z1:=udt q b.n3
 have j7:=give7 q prices
 have H4:=give35 q prices
 have S8:=give44 q prices
 have J7:=give63 q prices
 have K5:=give65 q prices
 have K6:=give72 q prices
 have K7:=give88 q prices
 have K8:=uAwZ q prices
 have Q2:=uAfr q prices
 have F2:=uCKE q prices
 have X3:=uAxV q prices
 have F4:=uCLJ q prices
 have J8:=uAxz q prices
 have C3:=uAyS q prices
 have h5:=uAT1 q prices
 have j6:=uAgW q prices
 have Q4:=uwt q band
 have F5:=u4R q U2
 have C8:=u4S q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs5 (z:=q) (rate78i6x184758 q prices) (ugD78a q mv.dn mv.tn (w3 mv.dn bad)) (payR3021004000 q prices) (payR3021014000 q prices) (step77x32 q band) (ug9 q b.p12) (uk5 q r.r7) (BF9003 q geo.tr.2) (BF9025 q band) (BF9047 q band) (BF9051 q band) (uz4 q r.r5) y8 (uiN q b.p16) (ujf q b.p13) (guard77x9640 q gate.nqFour76) (u2A q geo.tr.1) (uon q (by have hv:=band.mn;norm_num at hv;exact hv)) p4 (atom8 q gate.cross15) h5 j6 a11 z2 y2 z6 (LF6243 q prices) Q4 a10 a19 y5 j5 w6 h0 w9 h8 L7 (ugDOld77 q mv.dn mv.tn (w3 mv.dn bad)) h9 y3 H8 z5 H9 (ukz q fee pos) y1 (ubz q pos) z4 y4 z8 z1 j7 C3
  ·exact uBtG (z:=q) (rate78i6x184758 q prices) (ugD78a q mv.dn mv.tn (w3 mv.dn bad)) (payR3021004000 q prices) (payR3021014000 q prices) (step77x32 q band) C8 (uCFf q band) z3 (atom8 q gate.cross15) h5 j6 a11 y2 (LF6243 q prices) Q4 a10 a19 y5 j5 w6 h0 w9 h8 p4 (ugDOld77 q mv.dn mv.tn (w3 mv.dn bad)) z2 h9 y3 H8 z5 H9 y1 z4 z6 y4 z8 z1 j7 C3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtR (z:=q) a19 y5 y7 y6 y8 p4 (ugb q bad) z2 y2 y3 z5 (ukz q fee pos) y1 y9 z3 z8 z1 S8 j6
  ·exact uBtc (z:=q) a19 y5 y7 y6 y8 p4 (ugb q bad) z2 y2 w0 y3 z5 y1 y9 z6 z3 z8 z1 j7 j6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtl (z:=q) (payR3013165000 q prices) (payR3013167000 q prices) (payR3021004000 q prices) (payR4017248000 q prices) (ui6 q ht) (LF5190 q prices) (boost77x157097 q prices) (rate78i6x184758 q prices) (lift78x231904 q prices) (boost77x39652 q prices) (LF6116 q prices) (LF6117 q prices) (LF6118 q prices) a10 (atom11 q gate.crossFour73) a19 a27 y5 y7 y6 y8 h8 p4 K2 z2 y2 L5 w0 y3 z5 (ukz q fee pos) y1 (ubz q pos) y9 z6 z3 w1 G3 y4 z8 z1 j7 H4 S8 J7 K5 K6 K7 K8 Q2 F2 X3 F4 J8 h5 j6 Q4 F5 C8 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBtu (z:=q) (payR3013165000 q prices) (payR3013167000 q prices) (payR3021004000 q prices) (payR4017248000 q prices) (LF5190 q prices) (rate78i6x184758 q prices) (lift78x231904 q prices) (boost77x39652 q prices) (LF6116 q prices) (LF6117 q prices) (LF6118 q prices) a10 (atom11 q gate.crossFour73) a19 a27 y5 y7 y6 y8 h8 p4 K2 z2 y2 L5 w0 y3 z5 y1 y9 z6 z3 w1 G3 y4 z8 z1 j7 H4 S8 J7 K5 K6 K7 K8 Q2 F2 X3 F4 J8 h5 j6 Q4 F5 C8 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have w2:=tight rfl
   norm_num at w2
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have y5:=udf q b.p15
   have j5:=ue8 q r.r3
   have y7:=udr q b.p10
   have w6:=ud8 q r.r0
   have h0:=uen q r.r4
   have w9:=ueE q r.r6
   have h8:=umC q cut
   have p4:=uARo q w2
   have H7:=uft q boost0
   have z2:=uej q band.cc
   have y2:=udW q r.dn
   have S2:=uiY q bound
   have S3:=uid q gm
   have h7:=ug3 q jn
   have z5:=ueb q band.cap
   have D2:=uge q lm
   have y1:=udX q b.p9
   have z4:=udY q b.p16
   have y9:=ud3 q b.p8
   have z6:=ueI q band.xx
   have z3:=ueC q b.p14
   have y4:=udh q b.n0
   have z8:=ueh q b.n1
   have z1:=udt q b.n3
   have j7:=give7 q prices
   have K5:=give65 q prices
   have K6:=give72 q prices
   have K8:=uAwZ q prices
   have Q2:=uAfr q prices
   have X3:=uAxV q prices
   have h5:=uAT1 q prices
   have j6:=uAgW q prices
   have Q4:=uwt q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBt5 (z:=q) (ujr q H0) (uf5 q r.tn) (payR3013165000 q prices) (payR3013167000 q prices) (udy q r.un) (ug5 q rfl) (payR4017248000 q prices) (atom791719 q failB) (atom792411 q failB) (atom792416 q failB) (atom792419 q failB) (atom10 q gate.crossFour68) (atom180567 q failB) (lift78x231903 q prices) (lift78x231904 q prices) (u4S q band) (BF9002 q geo.tr.1) (boost77x39652 q prices) (atom1 q bad1) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (uiy q b.r0) (uk5 q r.r7) (ugu q r.ht) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (atom4817 q failB) (atom4819 q bad9) (atom4821 q bad11) (LF6238 q prices) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF9051 q band) (atom12 q gate.cross3) (LF6116 q prices) (LF6117 q prices) (LF6118 q prices) (atom11 q gate.crossFour73) (LF5236 q prices) (LF5190 q prices) z3 (umJ q ln) (BF8001 q band) (BF8006 q band) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom7 q bad7) a17 a19 y5 j5 y7 w6 h0 w9 h8 p4 H7 z2 y2 S2 S3 h7 z5 D2 y1 (ubz q pos) z4 y9 z6 y4 z8 z1 j7 K5 K6 K8 Q2 X3 h5 j6 Q4
   ·exact uBuG (z:=q) (ujr q H0) (uf5 q r.tn) (payR3013165000 q prices) (payR3013167000 q prices) (udy q r.un) (ug5 q rfl) (payR4017248000 q prices) (atom791719 q failB) (atom792411 q failB) (atom792416 q failB) (atom792419 q failB) (atom10 q gate.crossFour68) (ugu q r.ht) (atom180567 q failB) (boost77x241111 q spprices) (u4S q band) (step77x32 q band) (rectPrice77 q band) (lift78x231903 q prices) (lift78x231904 q prices) (atom1 q bad1) (atom4817 q failB) (atom4821 q bad11) (boost77x39652 q prices) (BF8007 q band) (BF9051 q band) (atom12 q gate.cross3) (LF6116 q prices) (LF6117 q prices) (LF6118 q prices) (atom11 q gate.crossFour73) (LF5236 q prices) (LF5190 q prices) (umJ q ln) (BF8001 q band) (BF8006 q band) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom7 q bad7) a17 a19 y5 j5 y7 w6 h0 w9 h8 p4 H7 z2 y2 S2 S3 h7 z5 D2 y1 z4 y9 z6 z3 y4 z8 z1 j7 K5 K6 K8 Q2 X3 h5 j6 Q4
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have X6:=(band.cut32x73 rfl).2
   have w2:=tight rfl
   norm_num at w2
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
   have y5:=udf q b.p15
   have j5:=ue8 q r.r3
   have w6:=ud8 q r.r0
   have h0:=uen q r.r4
   have w9:=ueE q r.r6
   have h8:=umC q cut
   have S1:=uon q mn
   have L7:=upJ q X6
   have p4:=uARo q w2
   have H7:=uft q boost0
   have z2:=uej q band.cc
   have y2:=udW q r.dn
   have K3:=ulq q jt
   have y3:=udy q r.un
   have G2:=uiE q gn
   have H8:=ufd q r.ha
   have z5:=ueb q band.cap
   have D2:=uge q lm
   have H9:=ufe q r.sn
   have y1:=udX q b.p9
   have z4:=udY q b.p16
   have z6:=ueI q band.xx
   have z3:=ueC q b.p14
   have H4:=give35 q prices
   have K7:=give88 q prices
   have Q2:=uAfr q prices
   have h5:=uAT1 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBuP (z:=q) (payR3013165000 q prices) (give44 q prices) (payR4017248000 q prices) (LF6117 q prices) (uf5 q r.tn) (udr q b.p10) (atom12 q gate.cross3) w6 (ueR q b.p17) w9 z2 (ujr q H0) z4 (ud3 q b.p8) (ug5 q rfl) (udh q b.n0) (udt q b.n3) (L9 q fit.width) (LF5236 q prices) (unh q r.bn) z6 (give7 q prices) (uAgW q prices) (w5 q fit.low) (w4 q fit.range) (uwt q band) a8 a9 a17 a19 a43 y5 j5 h0 h8 S1 L7 p4 (ugM q bad) H7 y2 K3 y3 G2 H8 z5 D2 H9 y1 (ubz q pos) H4 K7 h5
   ·exact uBuW (z:=q) (payR3013167000 q prices) (give44 q prices) (payR4017248000 q prices) (LF6117 q prices) (uf5 q r.tn) (udr q b.p10) (atom12 q gate.cross3) (ueR q b.p17) (ujr q H0) z5 (ud3 q b.p8) (ug5 q rfl) (udh q b.n0) (udt q b.n3) (L9 q fit.width) (LF5236 q prices) (unh q r.bn) (give7 q prices) (w4 q fit.range) h8 (uAgW q prices) (w5 q fit.low) (uwt q band) a8 a9 a17 a19 a43 y5 j5 w6 h0 w9 p4 (ugM q bad) H7 z2 y2 K3 y3 G2 H8 D2 H9 y1 z4 z6 z3 H4 K7 Q2 h5
end ProximityPrize.SubmissionBinaryLower.ucl
