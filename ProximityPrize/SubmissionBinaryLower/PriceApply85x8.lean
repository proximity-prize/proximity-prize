import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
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
private theorem w9 {x t a i:ℚ} (h:0<=x) (g:1640000<144*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 90000000
private theorem j4 (q:Site74) (h:q.x1+3*(q.x4+q.x5)<=348200):F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem p0 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem uDfp {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 512 d C S74->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 512 d C->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have w6:=rebate.1.2
 norm_num at w6
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have y6:=udf q b.p15
 have y9:=udr q b.p10
 have y8:=ueo q b.p11
 have y7:=ueR q b.p17
 have w4:=uiy q b.r0
 have H3:=uiz q b.r3
 have z5:=um3 q cut
 have z6:=un3 q mn
 have h0:=uARx q w6
 have y3:=udW q (le_refl 0)
 have z9:=uf5 q (le_refl 0)
 have w1:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have z7:=ud3 q b.p8
 have H0:=uhS q b.p13
 have z4:=ueI q band.xx
 have w8:=ueC q b.p14
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z2:=udt q b.n3
 have J9:=give42 q (by simpa only [q,y0] using prices)
 have S0:=uCJa q (by simpa only [q,y0] using duo) rfl
 have L3:=uCJc q (by simpa only [q,y0] using duo)
 have p4:=uAAq q (by simpa only [q,y0] using prices)
 have S2:=uAyW q (by simpa only [q,y0] using prices)
 have z8:=uyu q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdI (z:=q) a19 y6 y9 y8 y7 z5 z6 (ugS q bad) (ujN q y1 pos) y3 y5 z1 y2 z7 w8 y4 z2 J9 z8
  ·exact uAdJ (z:=q) a19 y6 y9 y8 y7 w4 z5 z6 (ugS q bad) (ujO q y1 neg) y3 y5 z1 y2 z3 w8 y4 z2 J9 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoV (z:=q) (uiz q b.r3) (uej q band.cc) (payR3021337000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (ug9 q b.p12) y7 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (atom18 q gate.short63) z9 (uAFg q (by simpa only [q,y0] using prices)) (LF6171 q (by simpa only [q,y0] using duo)) w0 a30 (BF9046 q band) a20 y6 y9 y8 z5 z6 h0 (uf9 q bad) (ujN q y1 pos) y3 w1 y5 z1 y2 (ubz q pos) z7 z4 w8 y4 L3 z8
  ·exact uBoW (z:=q) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (rate78i6x186293 q duo) (atom18 q gate.short63) z9 (LF6171 q (by simpa only [q,y0] using duo)) (uAFg q (by simpa only [q,y0] using prices)) w0 w4 a30 z3 (BF9046 q band) a20 y6 y9 y8 y7 z5 z6 h0 (uf9 q bad) (ujO q y1 neg) y3 w1 y5 z1 y2 z7 z4 w8 y4 L3 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdK (z:=q) a30 (rate78i8x149360 q (by simpa only [q,y0] using prices)) (boost77x173531 q (by simpa only [q,y0] using prices)) y7 (uiN q b.p16) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (atom11130 q gate.crossEven73x77) a13 (atom34 q bad) y6 y9 y8 z5 z6 (ujN q y1 pos) y3 w1 y5 z1 y2 (ubz q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact uAdL (z:=q) a30 (uej q band.cc) (rate78i8x149360 q (by simpa only [q,y0] using prices)) (boost77x173531 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a13 (atom34 q bad) y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoY (z:=q) (ueR q b.p17) (atom19 q gate.short41b) (boost77x241023 q (by simpa only [q,y0] using prices)) (payR3021337000 q (by simpa only [q,y0] using prices)) (rate78i6x186293 q (by simpa only [q,y0] using duo)) (guard77x9642 q gate.cross22) (atom18 q gate.short63) a30 (uqA q b.hz) (uAFg q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (BF9046 q band) a20 y6 y9 y8 z5 z6 h0 (ujN q y1 pos) (ugA q bad) y3 z9 y5 z1 y2 (ubz q pos) z7 z4 w8 y4 L3 z8
  ·exact uBoZ (z:=q) (atom19 q gate.short41b) (boost77x241023 q (by simpa only [q,y0] using prices)) (payR3021337000 q (by simpa only [q,y0] using prices)) (rate78i6x186293 q (by simpa only [q,y0] using duo)) (guard77x9642 q gate.cross22) (atom18 q gate.short63) a30 w4 z3 (uqA q b.hz) (uAFg q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (BF9046 q band) a20 y6 y9 y8 y7 z5 z6 h0 (ujO q y1 neg) (ugA q bad) y3 z9 y5 z1 y2 z7 z4 w8 y4 L3 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoa (z:=q) (payR3021337000 q (by simpa only [q,y0] using prices)) (rate78i6x186293 q (by simpa only [q,y0] using duo)) p4 (atom140972 q gate.crossRear9) a30 z9 w0 (uAFg q (by simpa only [q,y0] using prices)) (LF6171 q (by simpa only [q,y0] using duo)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (uCFL q band) (atom12 q gate.cross3) (atom11 q gate.crossFour73) a13 y6 y9 y8 y7 z5 z6 h0 (ujN q y1 pos) (ugL q bad) y3 w1 y5 z1 y2 z7 z4 w8 y4 L3 z8
  ·exact uBob (z:=q) (payR3021337000 q (by simpa only [q,y0] using prices)) (rate78i6x186293 q (by simpa only [q,y0] using duo)) p4 (atom140972 q gate.crossRear9) a30 w4 z9 z3 w0 (uAFg q (by simpa only [q,y0] using prices)) (LF6171 q (by simpa only [q,y0] using duo)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (uCFL q band) (atom12 q gate.cross3) (atom11 q gate.crossFour73) a13 y6 y9 y8 y7 z5 z6 h0 (ujO q y1 neg) (ugL q bad) y3 w1 y5 z1 y2 z7 z4 w8 y4 L3 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdM (z:=q) (ug9 q b.p12) (atom140972 q gate.crossRear9) (uej q band.cc) (ujf q b.p13) (ueh q b.n1) (uAFg q (by simpa only [q,y0] using prices)) (uCEj q band) (bandU791444 q band) a30 (boost77x173531 q (by simpa only [q,y0] using prices)) y7 (uiN q b.p16) (atom11130 q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (BF18176 q gate.crossEven75x77) (BF9017 q gate.crossEven75) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugK q bad) y3 w1 y5 z1 y2 (ubz q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact uAdN (z:=q) (boost77x241091 q (by simpa only [q,mul_zero,add_zero] using prices)) (uf5 q (le_refl 0)) (payR3021337000 q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (uej q band.cc) (atom140972 q gate.crossRear9) (uATb q band) w0 (uAFg q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (boost77x173531 q (by simpa only [q,mul_zero,add_zero] using prices)) a30 (BF9046 q band) (BF9017 q gate.crossEven75) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugK q bad) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdO (z:=q) z9 (rate78i8x149360 q (by simpa only [q,y0] using prices)) (boost77x173531 q (by simpa only [q,y0] using prices)) (atom30 q fine512) (ueR q b.p17) (uiN q b.p16) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (uAvn q band) (Or.inl ⟨h0,lift78x231110 q (by simpa only [q,mul_zero,add_zero] using duo)⟩) (atom11130 q gate.crossEven73x77) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugJ q bad) y3 w1 y5 z1 y2 (ubz q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact uAdP (z:=q) (uf5 q (le_refl 0)) (atom30 q fine512) (payR3021337000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (rate78i8x149360 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugJ q bad) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoc (z:=q) (atom19 q gate.short41b) (boost77x241023 q (by simpa only [q,y0] using prices)) (ui6 q ht) (payR3021337000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (atom18 q gate.short63) a30 y7 (uiN q b.p16) (uAFg q (by simpa only [q,y0] using prices)) (rate78i6x186293 q (by simpa only [q,y0] using duo)) (uATb q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) a20 y6 y9 y8 z5 z6 h0 (ujN q y1 pos) (ugC q bad) y3 z9 y5 z1 y2 (ubz q pos) z7 z4 w8 y4 L3 z8
  ·exact uBod (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (atom18 q gate.short63) a30 (uej q band.cc) w1 (rate78i6x186293 q (by simpa only [q,y0] using duo)) (boost77x241023 q (by simpa only [q,y0] using prices)) (uATb q band) a20 y6 y9 y8 y7 w4 z5 z6 h0 (ujO q y1 neg) (ugC q bad) y3 z9 y5 z1 y2 z3 z4 w8 y4 L3 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBof (z:=q) a30 p4 (uAFg q (by simpa only [q,y0] using prices)) a13 y8 y7 w4 z5 z6 h0 (ujN q y1 pos) (ugE q bad) y3 y5 z1 y2 (ubz q pos) z3 z4 w2 y4 z2 S0 L3 S2 z8
  ·exact uBog (z:=q) a30 p4 (uAFg q (by simpa only [q,y0] using prices)) a13 y8 y7 w4 H3 z5 z6 h0 (ujO q y1 neg) (ugE q bad) y3 y5 z1 y2 z3 H0 z4 w2 y4 z2 S0 L3 S2 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBt8 (z:=q) z9 a10 a19 a30 y6 y9 y8 y7 w4 z5 z6 h0 (ujN q y1 pos) (ugB q bad) y3 y5 y2 z3 z4 w2 y4 z2 S0 S2 z8
  ·exact uBt9 (z:=q) z9 a10 a19 a30 y8 y7 w4 H3 z5 z6 h0 (ujO q y1 neg) (ugB q bad) y3 y5 y2 z3 H0 z4 w2 y4 z2 S0 S2 z8
 ·by_contra! bad
  have j2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoh (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) y7 (give52 q (by simpa only [q,y0] using prices)) z8 (atom4823 q h5) (atom4824 q j5) z9 a30 (uAFg q (by simpa only [q,y0] using prices)) (LF5220 q (by simpa only [q,y0] using spduo)) (ulDWide q b.n3 j2) (p0 q j5 b.n3) a9 a20 y6 y9 y8 z5 z6 h0 (ujN q y1 pos) (uhRWide q b.n3 h5) y3 w1 y5 y2 (ubz q pos) z7 z4 w2 y4 w0 S0 L3
  ·exact uBoi (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (give52 q (by simpa only [q,y0] using prices)) z8 (atom4823 q h5) (atom4824 q j5) z9 a30 (uAFg q (by simpa only [q,y0] using prices)) (LF5220 q (by simpa only [q,y0] using spduo)) (ulDWide q b.n3 j2) (p0 q j5 b.n3) a9 a20 y6 y9 y8 y7 z5 z6 h0 (ujO q y1 neg) (uhRWide q b.n3 h5) y3 w1 y5 y2 z7 z4 w2 y4 w0 S0 L3
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoj (z:=q) z1 z7 p4 (uAFg q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 z5 z6 h0 (ujN q y1 pos) (ugj q badL) y3 w1 y5 y2 (ubz q pos) z3 z4 w2 y4 z2 S0 L3 z8
  ·exact uBok (z:=q) z1 p4 S2 (uAFg q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 H3 z5 z6 h0 (ujO q y1 neg) (ugj q badL) y3 w1 y5 y2 z3 H0 z4 w2 y4 z2 S0 L3 z8
theorem uCYc {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 512 d C S74->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 512 d C->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have w6:=rebate.1.2
 norm_num at w6
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have y6:=udf q b.p15
 have p6:=ue8 q r.r3
 have y9:=udr q b.p10
 have H2:=ug9 q b.p12
 have j0:=ud8 q r.r0
 have p7:=uen q r.r4
 have y8:=ueo q b.p11
 have y7:=ueR q b.p17
 have p5:=ueE q r.r6
 have z5:=um3 q cut
 have z6:=un3 q mn
 have h0:=uARx q w6
 have p1:=uej q band.cc
 have y3:=udW q r.dn
 have H4:=ujr q H9
 have z9:=uf5 q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have L6:=ujs q r.ixn
 have j6:=ufd q r.ha
 have z1:=ueb q band.cap
 have j7:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j8:=uiN q b.p16
 have z7:=ud3 q b.p8
 have L1:=ujf q b.p13
 have z4:=ueI q band.xx
 have w8:=ueC q b.p14
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z2:=udt q b.n3
 have X0:=uCJb q duo
 have Q1:=uAxI q duo
 have S2:=uAyW q prices
 have S9:=uAgd q duo
 have Q3:=uAyt q duo
 have D8:=uAyy q duo
 have S3:=uAgr q duo
 have z8:=uyu q prices
 have L0:=uml q geo.tr.1
 have D0:=uCFI q band
 have J2:=uAFD q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxL (z:=q) (uARx q w6) (payR23021332001 q duo) (ugD78a q mv.dn mv.tn (w9 mv.dn bad)) (uf5 q r.tn) (ueI q band.xx) (payR4016423000 q prices) (payR5016423001 q duo) (ugD77a q mv.dn mv.tn (w9 mv.dn bad)) (boost77x241321 q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,gsp75 h⟩)) a11 (uAFg q prices) D0 a10 a19 a30 y6 p6 p7 z5 z6 (ujN q y1 pos) (ugDOld77 q mv.dn mv.tn (w9 mv.dn bad)) h8 y5 j6 z1 j7 y2 (ubz q pos) y4 w0 z2 S2
  ·exact uBxM (z:=q) (uARx q w6) (payR23021332001 q duo) (ugD78a q mv.dn mv.tn (w9 mv.dn bad)) (ujr q H9) (uf5 q r.tn) (ueC q b.p14) (ug5 q rfl) (payR4016423000 q prices) (payR5016423001 q duo) (ugD77a q mv.dn mv.tn (w9 mv.dn bad)) z4 (boost77x241321 q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,gsp75 h⟩)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) a11 (uAFg q prices) p1 D0 a10 a19 a30 y6 p6 j0 p7 p5 z5 z6 (ujO q y1 neg) (ugDOld77 q mv.dn mv.tn (w9 mv.dn bad)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 S2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxN (z:=q) a19 y6 y9 y8 y7 z5 z6 (ugb q bad) (ujN q y1 pos) y3 H4 z1 y2 z7 w8 w2 w0 z2 z8
  ·exact uBxO (z:=q) a19 y6 y9 y8 y7 p5 z5 z6 (ugb q bad) (ujO q y1 neg) y3 z9 y5 L6 z1 y2 z3 w8 w0 z2 z8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxP (z:=q) (boost77x173531 q prices) (payR3021337000 q prices) (uqA q b.hz) (payR35001000002 q prices) (uAgv q prices) (rate78i6x186293 q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using duo)) (uAFg q prices) (urv q mv.roof.ldeg) L0 (atom11 q gate.crossFour73) a19 a30 y6 y9 H2 y8 y7 z5 z6 h0 (ujN q y1 pos) p1 y3 H4 z9 y5 y2 (ubz q pos) j8 z7 L1 z4 w2 y4 w0 z2 X0 Q1 S9 Q3 D8 S3 z8 D0 L0 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBxQ (z:=q) (payR3021337000 q prices) (uqA q b.hz) (payR35001000002 q prices) (payR5016423001 q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using duo)) (uAgv q prices) H2 (uiy q b.r0) z1 z3 L1 y4 (rate78i6x186293 q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using duo)) (lift78x231110 q duo) (lift78x231908 q prices) L0 (uATb q band) H4 w8 w2 (uAFg q prices) (LF6162 q duo) (atom11 q gate.crossFour73) a30 y6 y9 y8 y7 z5 z6 h0 (ujO q y1 neg) y3 z9 y5 y2 z7 z4 w0 z2 X0 S9 D8 S3 z8 J2 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z0
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have w6:=rebate.1.2
   norm_num at w6
   have a17:=atom17 q z0
   have a30:=atom30 q fine512
   have y6:=udf q b.p15
   have p6:=ue8 q r.r3
   have y9:=udr q b.p10
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have z5:=um3 q cut
   have z6:=un3 q mn
   have h0:=uARx q w6
   have S8:=ury q ri
   have h4:=uft q boost0
   have p1:=uej q band.cc
   have y3:=udW q r.dn
   have h7:=uiY q bound
   have z9:=uf5 q r.tn
   have h9:=uiE q gn
   have h3:=ug3 q jn
   have z1:=ueb q band.cap
   have j9:=uge q lm
   have y2:=udX q b.p9
   have z7:=ud3 q b.p8
   have z4:=ueI q band.xx
   have w8:=ueC q b.p14
   have w0:=ueh q b.n1
   have z2:=udt q b.n3
   have Q1:=uAxI q duo
   have S9:=uAgd q duo
   have Q3:=uAyt q duo
   have D8:=uAyy q duo
   have S3:=uAgr q duo
   have Q6:=uCFJ q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxR (z:=q) (urv q mv.roof.ldeg) (atom180627 q z0) (ugu q r.ht) (payR35001000002 q prices) (atom792431 q z0) z1 (atom180591 q z0) (uk5 q r.r7) (uid q gm) (atom4817 q z0) (LF6162 q duo) (uml q geo.tr.1) (ug9 q b.p12) z9 (uiN q b.p16) (ujf q b.p13) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (ueE q r.r6) (ufd q r.ha) (ufe q r.sn) (udY q b.p16) (udh q b.n0) (uml q geo.tr.1) (BF8003 q geo.tr.1) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a30 y6 p6 y9 j0 p7 z5 z6 h0 (ujN q y1 pos) S8 h4 p1 y3 h7 h9 h3 j9 y2 z7 z4 w8 w0 z2 Q1 S9 Q3 D8 S3 Q6
   ·exact uBxS (z:=q) (atom180627 q z0) (udh q b.n0) (atom792431 q z0) (uAgv q prices) (atom6 q bad6) (atom7 q bad7) (atom180591 q z0) (uid q gm) (atom4817 q z0) (atom3 q bad4) a17 y6 p6 y9 p7 z5 z6 h0 (ujO q y1 neg) h4 y3 h7 z9 h9 h3 z1 j9 y2 (u6I q neg) z4 w8 w0 z2 D8 S3
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have w6:=rebate.1.2
   norm_num at w6
   have a17:=atom17 q z0
   have a20:=atom20 q gate.wr72
   have a30:=atom30 q fine512
   have a43:=atom43 q fit.area
   have y6:=udf q b.p15
   have p6:=ue8 q r.r3
   have y9:=udr q b.p10
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have p5:=ueE q r.r6
   have z5:=um3 q cut
   have z6:=un3 q mn
   have h0:=uARx q w6
   have G2:=unh q r.bn
   have h4:=uft q boost0
   have y3:=udW q r.dn
   have J8:=ulq q jt
   have y5:=udy q r.un
   have h9:=uiE q gn
   have j6:=ufd q r.ha
   have z1:=ueb q band.cap
   have j9:=uge q lm
   have j7:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z4:=ueI q band.xx
   have w8:=ueC q b.p14
   have y4:=udh q b.n0
   have S9:=uAgd q duo
   have S3:=uAgr q duo
   have z8:=uyu q prices
   have Q7:=uCFK q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxT (z:=q) (rate78i8x149360 q prices) (atom19 q gate.short41b) (uqA q b.hz) (udt q b.n3) (uAgv q prices) a17 a20 a30 a43 y6 p6 y9 p7 z5 z6 h0 (ujN q y1 pos) (ugM q bad) G2 h4 y3 J8 y5 h9 j9 y2 z4 y4 S9 S3 z8 Q7
   ·exact uBxU (z:=q) a17 a20 a43 y6 p6 j0 p7 p5 z5 z6 h0 (ujO q y1 neg) (ugM q bad) h4 y3 J8 y5 h9 j6 z1 j9 j7 y2 z3 z4 w8 y4 S3 z8
theorem uDfq {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 512 d C S74->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 512 d C->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have w6:=rebate.1.2
 norm_num at w6
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have y6:=udf q b.p15
 have y9:=udr q b.p10
 have y8:=ueo q b.p11
 have y7:=ueR q b.p17
 have w4:=uiy q b.r0
 have H3:=uiz q b.r3
 have z5:=um3 q cut
 have z6:=un3 q mn
 have p1:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have z9:=uf5 q (le_refl 0)
 have w1:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j8:=uiN q b.p16
 have z7:=ud3 q b.p8
 have H0:=uhS q b.p13
 have z4:=ueI q band.xx
 have w8:=ueC q b.p14
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z2:=udt q b.n3
 have J9:=give42 q (by simpa only [q,y0] using prices)
 have K8:=uCIr q (by simpa only [q,y0] using duo) rfl
 have H6:=uCJK q (by simpa only [q,y0] using duo) rfl
 have X2:=uCKK q (by simpa only [q,y0] using spduo) rfl
 have p4:=uAAq q (by simpa only [q,y0] using prices)
 have p3:=uAFg q (by simpa only [q,y0] using prices)
 have z8:=uyu q (by simpa only [q,y0] using prices)
 have J5:=uws q geo.tr.1
 have L5:=usA q geo.tr.2
 have L9:=uAey q band
 have J6:=uAvh q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdI (z:=q) a19 y6 y9 y8 y7 z5 z6 (ugS q bad) (ujN q y1 pos) y3 y5 z1 y2 z7 w8 y4 z2 J9 z8
  ·exact uAdJ (z:=q) a19 y6 y9 y8 y7 w4 z5 z6 (ugS q bad) (ujO q y1 neg) y3 y5 z1 y2 z3 w8 y4 z2 J9 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBol (z:=q) (udf q b.p15) (ug9 q b.p12) (uiy q b.r0) (uiz q b.r3) (payR3021337000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (ud3 q b.p8) (LF6199 q (by simpa only [q,y0] using duo)) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (back77x140770 q (by simpa only [q,mul_zero,add_zero] using duo)) a18 (LF6051 q (by simpa only [q,y0] using duo)) a9 a20 a30 y9 y7 z5 z6 (uf9 q bad) (ujN q y1 pos) y3 z9 w1 y5 y2 (ubz q pos) j8 z4 w2 y4 w0 K8 H6 p3 L9 J5 L5
  ·exact uBom (z:=q) (payR3021337000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (back77x140770 q (by simpa only [q,mul_zero,add_zero] using duo)) a18 (LF6051 q (by simpa only [q,y0] using duo)) (LF6199 q (by simpa only [q,y0] using duo)) a9 a20 a30 y6 y9 y8 y7 w4 z5 z6 (uf9 q bad) (ujO q y1 neg) p1 y3 z9 w1 y5 y2 z3 z4 w2 y4 w0 K8 H6 p3 J6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdK (z:=q) a30 (rate78i8x149360 q (by simpa only [q,y0] using prices)) (boost77x173531 q (by simpa only [q,y0] using prices)) y7 j8 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (atom11130 q gate.crossEven73x77) a13 (atom34 q bad) y6 y9 y8 z5 z6 (ujN q y1 pos) y3 w1 y5 z1 y2 (ubz q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact uAdL (z:=q) a30 p1 (rate78i8x149360 q (by simpa only [q,y0] using prices)) (boost77x173531 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a13 (atom34 q bad) y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBon (z:=q) (uiy q b.r0) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) (udY q b.p16) w1 (LF6199 q (by simpa only [q,y0] using duo)) (boost77x241023 q (by simpa only [q,y0] using prices)) (uATb q band) (uqA q b.hz) (give52 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (BF9046 q band) y7 j8 L5 (u2A q geo.tr.1) a30 p3 a9 a18 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugA q bad) y3 z9 y5 z1 y2 (ubz q pos) z7 z4 w8 w2 y4 H6 z8
  ·exact uBoo (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) w1 (back77x140770 q (by simpa only [q,mul_zero,add_zero] using duo)) (boost77x241023 q (by simpa only [q,y0] using prices)) p1 (uqA q b.hz) (give52 q (by simpa only [q,y0] using prices)) (uCFL q band) a30 p3 a9 a18 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugA q bad) y3 z9 y5 z1 y2 z3 z4 w8 w2 y4 H6 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoq (z:=q) (uiy q b.r0) (uiz q b.r3) (payR3021337000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (guard77x9640 q gate.nqFour76) w1 (boost77x173531 q (by simpa only [q,y0] using prices)) (boost77x241023 q (by simpa only [q,y0] using prices)) J5 L5 (split145014 q gate.cross145014) p4 (atom11130 q gate.crossEven73x77) (back77x140770 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom140972 q gate.crossRear9) (ug9 q b.p12) y7 j8 (ujf q b.p13) (LF6051 q (by simpa only [q,y0] using duo)) (LF6199 q (by simpa only [q,y0] using duo)) (u2A q geo.tr.1) p1 L9 (atom12 q gate.cross3) z9 a30 w0 (atom11 q gate.crossFour73) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugL q bad) y3 y5 z1 y2 (ubz q pos) z7 z4 w8 w2 y4 H6 p3 z8
  ·exact uBor (z:=q) (boost77x241023 q (by simpa only [q,y0] using prices)) (payR3021337000 q (by simpa only [q,y0] using prices)) a9 w1 (boost77x241091 q (by simpa only [q,y0] using prices)) (split145014 q gate.cross145014) p4 (back77x140770 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom140972 q gate.crossRear9) (LF6051 q (by simpa only [q,y0] using duo)) (LF6199 q (by simpa only [q,y0] using duo)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) p1 L9 (atom12 q gate.cross3) z9 a30 w0 (atom11 q gate.crossFour73) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugL q bad) y3 y5 z1 y2 z3 z4 w8 w2 y4 H6 p3 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdM (z:=q) (ug9 q b.p12) (atom140972 q gate.crossRear9) (uej q band.cc) (ujf q b.p13) (ueh q b.n1) (uAFg q (by simpa only [q,y0] using prices)) (uCEj q band) (bandU791444 q band) a30 (boost77x173531 q (by simpa only [q,y0] using prices)) y7 j8 (atom11130 q gate.crossEven73x77) L5 (u2A q geo.tr.1) (BF18176 q gate.crossEven75x77) (BF9017 q gate.crossEven75) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugK q bad) y3 w1 y5 z1 y2 (ubz q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact uAdN (z:=q) (boost77x241091 q (by simpa only [q,mul_zero,add_zero] using prices)) (uf5 q (le_refl 0)) (payR3021337000 q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) p1 (atom140972 q gate.crossRear9) (uATb q band) w0 p3 (atom11130 q gate.crossEven73x77) (boost77x173531 q (by simpa only [q,mul_zero,add_zero] using prices)) a30 (BF9046 q band) (BF9017 q gate.crossEven75) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugK q bad) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdO (z:=q) z9 (rate78i8x149360 q (by simpa only [q,y0] using prices)) (boost77x173531 q (by simpa only [q,y0] using prices)) (atom30 q fine512) (ueR q b.p17) (uiN q b.p16) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (uAvn q band) (Or.inr (Or.inl (boost77x153744 q (by simpa only [q,mul_zero,add_zero] using duo)))) (atom11130 q gate.crossEven73x77) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugJ q bad) y3 w1 y5 z1 y2 (ubz q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact uAdP (z:=q) (uf5 q (le_refl 0)) (atom30 q fine512) (payR3021337000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (rate78i8x149360 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugJ q bad) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBos (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) a30 w1 (give52 q (by simpa only [q,y0] using prices)) (LF6199 q (by simpa only [q,y0] using duo)) (boost77x241023 q (by simpa only [q,y0] using prices)) (uATb q band) p3 a9 a18 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugC q bad) y3 z9 y5 z1 y2 (ubz q pos) z7 z4 w8 w2 y4 H6 z8
  ·exact uBot (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) a30 p1 w1 (give52 q (by simpa only [q,y0] using prices)) (LF6199 q (by simpa only [q,y0] using duo)) (boost77x241023 q (by simpa only [q,y0] using prices)) (uATb q band) p3 a9 a18 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugC q bad) y3 z9 y5 z1 y2 z3 z4 w8 w2 y4 H6 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBou (z:=q) p4 (uAyW q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 z5 z6 (ujN q y1 pos) (ugE q bad) y3 y5 z1 y2 (ubz q pos) z3 z4 w2 y4 z2 H6 p3 z8
  ·exact uBov (z:=q) p4 (uAyW q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 H3 z5 z6 (ujO q y1 neg) (ugE q bad) y3 y5 z1 y2 z3 H0 z4 w2 y4 z2 H6 p3 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuA (z:=q) z9 (uAyW q (by simpa only [q,y0] using prices)) a10 a19 a30 y6 y9 y8 y7 w4 z5 z6 (ujN q y1 pos) (ugB q bad) y3 y5 y2 z3 z4 w2 y4 w0 z2 H6 z8
  ·exact uBuB (z:=q) z9 (uAyW q (by simpa only [q,y0] using prices)) a10 a19 a30 y8 y7 w4 H3 z5 z6 (ujO q y1 neg) (ugB q bad) y3 y5 y2 z3 H0 z4 w2 y4 w0 z2 H6 z8
 ·by_contra! bad
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBow (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) y7 (give52 q (by simpa only [q,y0] using prices)) z8 (atom4823 q h5) (atom4824 q j5) a20 z9 a30 (LF5220 q (by simpa only [q,y0] using spduo)) (p0 q j5 b.n3) a9 a18 y6 y9 y8 z5 z6 (uAZi q w6 pos) (ujN q y1 pos) (ulDWide q b.n3 j2) y3 w1 y5 y2 (ubz q pos) z7 z4 w8 w2 y4 w0 H6 X2 p3
  ·exact uBox (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (give52 q (by simpa only [q,y0] using prices)) z8 (atom4823 q h5) (atom4824 q j5) a20 z9 a30 (LF5220 q (by simpa only [q,y0] using spduo)) (p0 q j5 b.n3) a9 a18 y6 y9 y8 y7 z5 z6 (uAZj q w6 neg) (ujO q y1 neg) (ulDWide q b.n3 j2) y3 w1 y5 y2 z7 z4 w8 w2 y4 w0 H6 X2 p3
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoy (z:=q) z7 p4 (ui6 q rfl) a13 a30 y8 y7 w4 z5 z6 (ujN q y1 pos) (ugj q badL) y3 y5 z1 y2 (ubz q pos) z3 z4 w2 y4 z2 H6 p3 z8
  ·exact uBoz (z:=q) p4 (ui6 q rfl) (uAyW q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 H3 z5 z6 (ujO q y1 neg) (ugj q badL) y3 y5 z1 y2 z3 H0 z4 w2 y4 z2 H6 p3 z8
theorem uCYd {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 512 d C S74->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 512 d C->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have w6:=rebate.1.2
 norm_num at w6
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a27:=atom27 q fit.size
 have a30:=atom30 q fine512
 have J7:=urv q r.r2
 have y6:=udf q b.p15
 have p6:=ue8 q r.r3
 have y9:=udr q b.p10
 have H2:=ug9 q b.p12
 have j0:=ud8 q r.r0
 have p7:=uen q r.r4
 have y8:=ueo q b.p11
 have y7:=ueR q b.p17
 have p5:=ueE q r.r6
 have Q0:=uk5 q r.r7
 have z5:=um3 q cut
 have z6:=un3 q mn
 have S8:=ury q ri
 have p1:=uej q band.cc
 have y3:=udW q r.dn
 have H4:=ujr q H9
 have z9:=uf5 q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have L6:=ujs q r.ixn
 have j6:=ufd q r.ha
 have z1:=ueb q band.cap
 have j7:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j8:=uiN q b.p16
 have z7:=ud3 q b.p8
 have L1:=ujf q b.p13
 have z4:=ueI q band.xx
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z2:=udt q b.n3
 have D4:=give52 q prices
 have D5:=uAwe q duo
 have p4:=uAAq q prices
 have p3:=uAFg q prices
 have C6:=uCLa q duo
 have C7:=uCLq q duo
 have D7:=uAyP q duo
 have D9:=uAy0 q duo
 have z8:=uyu q prices
 have S4:=uAgv q prices
 have L0:=uml q geo.tr.1
 have G1:=uATb q band
 have Q4:=uAAn q geo.tr.2
 have Q8:=uCFL q band
 have Q9:=uAva q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAts (z:=q) (urv q r.r2) (ueR q b.p17) (ugD78a q mv.dn mv.tn (w9 mv.dn bad)) (ugD147 q (w9 mv.dn bad)) (ujr q H9) (uf5 q r.tn) (uiN q b.p16) (ujf q b.p13) (ueI q band.xx) (ug5 q rfl) (payR4016423000 q prices) (atom6800006 q gate.new6800006) (uqG q geo.tr.1) (boost77x241321 q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,gsp75 h⟩)) a11 (uAyW q prices) G1 a10 a19 a30 y6 p6 p7 z5 z6 (ujN q y1 pos) (ugDOld77 q mv.dn mv.tn (w9 mv.dn bad)) h8 y5 j6 z1 j7 y2 (ubz q pos) y4 w0 z2 p3
  ·exact uAtt (z:=q) (payR23023700000 q prices) (ugD78a q mv.dn mv.tn (w9 mv.dn bad)) (ugD147 q (w9 mv.dn bad)) (ugD144 q bad) (ujr q H9) (uf5 q r.tn) (ug5 q rfl) (payR4016423000 q prices) (atom6800006 q gate.new6800006) (uyu q prices) (bandU791444 q band) z4 (boost77x241321 q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,gsp75 h⟩)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) a11 p1 (uAyW q prices) G1 a10 a19 a30 y6 p6 j0 p7 p5 z5 z6 (ujO q y1 neg) (ugDOld77 q mv.dn mv.tn (w9 mv.dn bad)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 p3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtu (z:=q) a19 y6 y9 y8 y7 z5 z6 (ugb q bad) (ujN q y1 pos) y3 z9 y5 z1 y2 z7 w0 z2 p3 z8
  ·exact uAtv (z:=q) a19 y6 y9 y8 y7 p5 z5 z6 (ugb q bad) (ujO q y1 neg) y3 H4 z9 L6 z1 y2 z3 w2 w0 z2 p3 z8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxV (z:=q) (payJ282880 q prices) (uiy q b.r0) z3 (boost77x153744 q duo) (lift78x231908 q prices) (u3s q boostT) (uAyW q prices) (BF9003 q geo.tr.2) (BF9041 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF6109 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6110 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6111 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6112 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF6113 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6114 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (LF6115 q J75 jf75 jp75)))) L0 (atom11 q gate.crossFour73) a30 J7 y6 y9 H2 y8 y7 z5 z6 (uAZi q w6 pos) (ujN q y1 pos) S8 p1 y3 H4 z9 y5 y2 (ubz q pos) j8 z7 L1 z4 w2 y4 w0 z2 D4 D5 p4 p3 C6 C7 D7 D9 z8 S4 Q8 L0 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBxW (z:=q) (payJ282880 q prices) (payR3021337000 q prices) (ueb q band.cap) (uqA q b.hz) (payR35001000002 q prices) (ui6 q ht) (lift78x231908 q prices) (boost77x241045 q prices) (uCFI q band) (uiz q b.r3) (uhS q b.p13) (uwd q b.r2) (BF9041 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF6109 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6110 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6111 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6112 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF6113 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6114 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (LF6115 q J75 jf75 jp75)))) (uiy q b.r0) (u3s q boostT) z7 (ueC q b.p14) (uAyW q prices) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(LF5063j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5064j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩) | d=>exact(Or.inr (Or.inl ⟨(LF5065j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5066j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (LF5067j q J75 jf75 jp75)))) a13 a27 a30 y6 y9 H2 y8 y7 p5 Q0 z5 z6 (uAZj q w6 neg) (ujO q y1 neg) p1 y3 H4 z9 y5 L6 y2 z3 j8 z4 w2 y4 w0 z2 D4 D5 p4 p3 D7 D9 z8 S4 G1 Q9 Q4 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z0
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have w6:=rebate.1.2
   norm_num at w6
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q z0
   have a30:=atom30 q fine512
   have J7:=urv q r.r2
   have y6:=udf q b.p15
   have p6:=ue8 q r.r3
   have S6:=uz4 q r.r5
   have H2:=ug9 q b.p12
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have y7:=ueR q b.p17
   have p5:=ueE q r.r6
   have z5:=um3 q cut
   have z6:=un3 q mn
   have h4:=uft q boost0
   have p1:=uej q band.cc
   have y3:=udW q r.dn
   have h7:=uiY q bound
   have L4:=uid q gm
   have h9:=uiE q gn
   have j6:=ufd q r.ha
   have h3:=ug3 q jn
   have j9:=uge q lm
   have j7:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have j8:=uiN q b.p16
   have z7:=ud3 q b.p8
   have L1:=ujf q b.p13
   have z4:=ueI q band.xx
   have y4:=udh q b.n0
   have w0:=ueh q b.n1
   have z2:=udt q b.n3
   have D5:=uAwe q duo
   have p4:=uAAq q prices
   have p3:=uAFg q prices
   have D7:=uAyP q duo
   have D9:=uAy0 q duo
   have z8:=uyu q prices
   have S4:=uAgv q prices
   have G1:=uATb q band
   have J4:=uqG q geo.tr.1
   have J2:=uAFD q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxX (z:=q) (payJ282880 q prices) (ugu q r.ht) (payR35001000002 q prices) (payR4016423000 q prices) (atom791729 q z0) (atom792429 q z0) (atom792431 q z0) (atom6 q bad6) (u3s q boostT) (umJ q ln) (atom180607 q z0) (atom180627 q z0) (lift78x231908 q prices) (uf5 q r.tn) (atom4817 q z0) (atom7 q bad7) (uAyW q prices) (BF9003 q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF6109 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6110 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6111 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6112 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF6113 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6114 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (LF6115 q J75 jf75 jp75)))) (LF5068 q duo) (atom3 q bad4) a13 a17 a30 J7 p6 S6 H2 p7 y7 z5 z6 (uAZi q w6 pos) (ujN q y1 pos) h4 y3 h7 L4 h9 j6 h3 j9 j7 y2 (ubz q pos) j8 z7 L1 z4 y4 w0 z2 D5 p4 p3 D7 D9 z8 S4 J2 J4
   ·exact uBxY (z:=q) (atom180627 q z0) (lift78x231908 q prices) (ugu q r.ht) (payR35001000002 q prices) (payR4016423000 q prices) (atom792431 q z0) (atom180591 q z0) (atom180607 q z0) (LF6199 q duo) (payJ282870 q prices) (payJ282880 q prices) (boost77x153744 q duo) (BF8051 q band) (u3s q boostT) (umJ q ln) (atom4817 q z0) (atom7 q bad7) (uf5 q r.tn) (uAyW q prices) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF6109 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6110 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6111 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6112 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF6113 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6114 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (LF6115 q J75 jf75 jp75)))) (udr q b.p10) (uid q gm) (atom6 q bad6) (ueC q b.p14) (LF5068 q duo) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(LF5063j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5064j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩) | d=>exact(Or.inr (Or.inl ⟨(LF5065j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5066j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (LF5067j q J75 jf75 jp75)))) (atom3 q bad4) a17 a30 y6 p6 j0 p7 p5 z5 z6 (uAZj q w6 neg) (ujO q y1 neg) h4 p1 y3 h7 h9 j6 h3 j9 j7 y2 z3 z7 z4 y4 w0 z2 D5 p4 p3 D7 D9 z8 S4 G1
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have a17:=atom17 q z0
   have a19:=atom19 q gate.short41b
   have a30:=atom30 q fine512
   have y6:=udf q b.p15
   have p6:=ue8 q r.r3
   have y9:=udr q b.p10
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have p5:=ueE q r.r6
   have z5:=um3 q cut
   have z6:=un3 q mn
   have C0:=uApR q le
   have h4:=uft q boost0
   have y3:=udW q r.dn
   have J8:=ulq q jt
   have y5:=udy q r.un
   have h9:=uiE q gn
   have j6:=ufd q r.ha
   have z1:=ueb q band.cap
   have j9:=uge q lm
   have j7:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z4:=ueI q band.xx
   have y4:=udh q b.n0
   have z2:=udt q b.n3
   have z8:=uyu q prices
   have S4:=uAgv q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxZ (z:=q) a17 a19 a30 y6 p6 y9 p7 z5 z6 (ujN q y1 pos) C0 (ugM q bad) h4 y3 J8 y5 h9 z1 j9 y2 z4 y4 z2 z8 S4
   ·exact uBxa (z:=q) a17 a19 a30 y6 p6 j0 p7 p5 z5 z6 (ujO q y1 neg) (ugM q bad) h4 y3 J8 y5 h9 j6 z1 j9 j7 y2 z3 z4 y4 z2 z8 S4
theorem uDfr {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 512 d C S74->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 512 d C->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have y6:=udf q b.p15
 have y9:=udr q b.p10
 have y8:=ueo q b.p11
 have y7:=ueR q b.p17
 have w4:=uiy q b.r0
 have H3:=uiz q b.r3
 have z5:=um3 q cut
 have z6:=un3 q mn
 have S8:=ury q ri
 have p1:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have z9:=uf5 q (le_refl 0)
 have w1:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j8:=uiN q b.p16
 have z7:=ud3 q b.p8
 have H0:=uhS q b.p13
 have z4:=ueI q band.xx
 have w8:=ueC q b.p14
 have w2:=ug5 q rfl
 have D3:=uqA q b.hz
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z2:=udt q b.n3
 have J9:=give42 q (by simpa only [q,y0] using prices)
 have G3:=uCIn q (by simpa only [q,y0] using duo) rfl
 have H7:=uCJO q (by simpa only [q,y0] using duo) rfl
 have p4:=uAAq q (by simpa only [q,y0] using prices)
 have p3:=uAFg q (by simpa only [q,y0] using prices)
 have z8:=uyu q (by simpa only [q,y0] using prices)
 have J5:=uws q geo.tr.1
 have L5:=usA q geo.tr.2
 have K1:=uvs q geo.tr.1
 have K2:=u0M q geo.tr.2
 have L9:=uAey q band
 have J6:=uAvh q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdI (z:=q) a19 y6 y9 y8 y7 z5 z6 (ugS q bad) (ujN q y1 pos) y3 y5 z1 y2 z7 w8 y4 z2 J9 z8
  ·exact uAdJ (z:=q) a19 y6 y9 y8 y7 w4 z5 z6 (ugS q bad) (ujO q y1 neg) y3 y5 z1 y2 z3 w8 y4 z2 J9 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBo1 (z:=q) (udf q b.p15) (payR3021337000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (uqA q b.hz) y8 w4 z3 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | z=>exact(Or.inr ⟨(LF6123 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6124 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a18 w8 (uCIo q (by simpa only [q,y0] using duo)) a9 a20 a30 y9 y7 z5 z6 (uf9 q bad) (ujN q y1 pos) y3 z9 w1 y5 y2 (ubz q pos) j8 z4 w2 y4 w0 G3 H7 p3 z8 L9 K1 L5
  ·exact uBo2 (z:=q) (payR3021337000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) a18 (BF8051 q band) w8 z7 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | z=>exact(Or.inr ⟨(LF6123 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6124 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (uCIo q (by simpa only [q,y0] using duo)) a9 a20 a30 y6 y9 y8 y7 w4 z5 z6 (uf9 q bad) (ujO q y1 neg) p1 y3 z9 w1 y5 y2 z3 z4 w2 y4 w0 G3 H7 p3 z8 J6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdK (z:=q) a30 (rate78i8x149360 q (by simpa only [q,y0] using prices)) (boost77x173531 q (by simpa only [q,y0] using prices)) y7 j8 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (atom11130 q gate.crossEven73x77) a13 (atom34 q bad) y6 y9 y8 z5 z6 (ujN q y1 pos) y3 w1 y5 z1 y2 (ubz q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact uAdL (z:=q) a30 p1 (rate78i8x149360 q (by simpa only [q,y0] using prices)) (boost77x173531 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a13 (atom34 q bad) y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBo3 (z:=q) (uiy q b.r0) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) (udY q b.p16) w1 (boost77x241023 q (by simpa only [q,y0] using prices)) (uATb q band) (guard77x9642 q gate.cross22) D3 (give52 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (back77x140784 q (by simpa only [q,mul_zero,add_zero] using duo)) (BF9046 q band) y7 j8 L5 (u2A q geo.tr.1) a30 p3 a9 a18 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugA q bad) y3 z9 y5 z1 y2 (ubz q pos) z7 z4 w8 w2 y4 H7 z8
  ·exact uBo4 (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) w1 (back77x140784 q (by simpa only [q,mul_zero,add_zero] using duo)) (boost77x241023 q (by simpa only [q,y0] using prices)) p1 D3 (give52 q (by simpa only [q,y0] using prices)) (uCFL q band) a30 p3 a9 a18 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugA q bad) y3 z9 y5 z1 y2 z3 z4 w8 w2 y4 H7 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBo5 (z:=q) (uiz q b.r3) (payR3021337000 q (by simpa only [q,y0] using prices)) (ug9 q b.p12) y7 w1 j8 (ujf q b.p13) (boost77x173531 q (by simpa only [q,y0] using prices)) (boost77x241023 q (by simpa only [q,y0] using prices)) J5 (back77x140784 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) z9 w8 w0 p1 J6 (atom11 q gate.crossFour73) a13 a30 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugL q bad) y3 y5 z1 y2 (ubz q pos) z7 z4 w2 y4 H7 p3 z8
  ·exact uBo6 (z:=q) (boost77x241023 q (by simpa only [q,y0] using prices)) (payR3021337000 q (by simpa only [q,y0] using prices)) a9 w1 (boost77x241091 q (by simpa only [q,y0] using prices)) p4 (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (back77x140784 q (by simpa only [q,y0] using duo)) (atom12 q gate.cross3) z9 w8 w0 p1 L9 (atom11 q gate.crossFour73) a13 a30 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugL q bad) y3 y5 z1 y2 z3 z4 w2 y4 H7 p3 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdM (z:=q) (ug9 q b.p12) (atom140972 q gate.crossRear9) (uej q band.cc) (ujf q b.p13) (ueh q b.n1) (uAFg q (by simpa only [q,y0] using prices)) (uCEj q band) (bandU791444 q band) a30 (boost77x173531 q (by simpa only [q,y0] using prices)) y7 j8 (atom11130 q gate.crossEven73x77) L5 (u2A q geo.tr.1) (BF18176 q gate.crossEven75x77) (BF9017 q gate.crossEven75) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugK q bad) y3 w1 y5 z1 y2 (ubz q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact uAdN (z:=q) (boost77x241091 q (by simpa only [q,mul_zero,add_zero] using prices)) (uf5 q (le_refl 0)) (payR3021337000 q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) p1 (atom140972 q gate.crossRear9) (uATb q band) w0 p3 (atom11130 q gate.crossEven73x77) (boost77x173531 q (by simpa only [q,mul_zero,add_zero] using prices)) a30 (BF9046 q band) (BF9017 q gate.crossEven75) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugK q bad) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdO (z:=q) z9 (rate78i8x149360 q (by simpa only [q,y0] using prices)) (boost77x173531 q (by simpa only [q,y0] using prices)) (atom30 q fine512) (ueR q b.p17) (uiN q b.p16) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (uAvn q band) (Or.inr (Or.inr (lift78x231112 q (by simpa only [q,mul_zero,add_zero] using duo)))) (atom11130 q gate.crossEven73x77) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugJ q bad) y3 w1 y5 z1 y2 (ubz q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact uAdP (z:=q) (uf5 q (le_refl 0)) (atom30 q fine512) (payR3021337000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (rate78i8x149360 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugJ q bad) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBo7 (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) a30 w1 (give52 q (by simpa only [q,y0] using prices)) (back77x140784 q (by simpa only [q,mul_zero,add_zero] using duo)) (boost77x241023 q (by simpa only [q,y0] using prices)) (uATb q band) p3 a9 a18 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugC q bad) y3 z9 y5 z1 y2 (ubz q pos) z7 z4 w8 w2 y4 H7 z8
  ·exact uBo8 (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) a30 p1 w1 (give52 q (by simpa only [q,y0] using prices)) (back77x140784 q (by simpa only [q,mul_zero,add_zero] using duo)) (boost77x241023 q (by simpa only [q,y0] using prices)) (uATb q band) p3 a9 a18 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugC q bad) y3 z9 y5 z1 y2 z3 z4 w8 w2 y4 H7 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBo9 (z:=q) p4 p3 (uAyW q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 z5 z6 (ujN q y1 pos) (ugE q bad) S8 y3 y5 z1 y2 (ubz q pos) z3 z4 w2 y4 z2 H7 z8
  ·exact uBpA (z:=q) p4 p3 (uAyW q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 H3 z5 z6 (ujO q y1 neg) (ugE q bad) S8 y3 y5 z1 y2 z3 H0 z4 w2 y4 z2 H7 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuC (z:=q) y6 y9 z9 (uAyW q (by simpa only [q,y0] using prices)) a10 a19 a30 y8 y7 w4 z5 z6 (ujN q y1 pos) (ugB q bad) y3 w1 y5 y2 (ubz q pos) z3 z4 w2 y4 z2 H7 z8
  ·exact uBuD (z:=q) z9 y2 (uAyW q (by simpa only [q,y0] using prices)) a10 a19 a30 y8 y7 w4 H3 z5 z6 (ujO q y1 neg) (ugB q bad) y3 w1 y5 z3 H0 z4 w2 D3 y4 z2 H7 z8
 ·by_contra! bad
  have j2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpC (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) D3 (guard77x9640 q gate.nqFour76) (atom4823 q h5) (atom4824 q j5) (ulDWide q b.n3 j2) (uCJP q (by simpa only [q,y0] using duo)) (LF5220 q (by simpa only [q,y0] using spduo)) (p0 q j5 b.n3) (give52 q (by simpa only [q,y0] using prices)) a9 a18 a20 a30 y9 y7 z5 z6 (ujN q y1 pos) (uhRWide q b.n3 h5) y3 z9 w1 y5 z1 y2 (ubz q pos) j8 z4 w2 y4 w0 G3 H7 p3 z8 L9 J5 K2
  ·exact uBpD (z:=q) (atom19 q gate.short41b) (payR3021337000 q (by simpa only [q,y0] using prices)) D3 (guard77x9640 q gate.nqFour76) (atom4823 q h5) (atom4824 q j5) a18 (uCJP q (by simpa only [q,y0] using duo)) (p0 q j5 b.n3) (LF5220 q (by simpa only [q,y0] using spduo)) (ulDWide q b.n3 j2) (uCIo q (by simpa only [q,y0] using duo)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (give52 q (by simpa only [q,y0] using prices)) a9 a20 a30 y6 y9 y8 y7 z5 z6 (ujO q y1 neg) (uhRWide q b.n3 h5) p1 y3 z9 w1 y5 y2 z7 z4 w2 y4 w0 G3 H7 p3 z8 J6
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpE (z:=q) z7 p4 (ui6 q rfl) a13 a30 y8 y7 w4 z5 z6 (ujN q y1 pos) (ugj q badL) y3 y5 z1 y2 (ubz q pos) z3 z4 w2 y4 z2 H7 p3 z8
  ·exact uBpF (z:=q) p4 (ui6 q rfl) (uAyW q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 H3 z5 z6 (ujO q y1 neg) (ugj q badL) y3 y5 z1 y2 z3 H0 z4 w2 y4 z2 H7 p3 z8
theorem uCYe {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 512 d C S74->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 512 d C->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have y6:=udf q b.p15
 have p6:=ue8 q r.r3
 have y9:=udr q b.p10
 have H2:=ug9 q b.p12
 have j0:=ud8 q r.r0
 have p7:=uen q r.r4
 have y8:=ueo q b.p11
 have y7:=ueR q b.p17
 have p5:=ueE q r.r6
 have Q0:=uk5 q r.r7
 have z5:=um3 q cut
 have z6:=un3 q mn
 have p1:=uej q band.cc
 have y3:=udW q r.dn
 have H4:=ujr q H9
 have z9:=uf5 q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have L6:=ujs q r.ixn
 have j6:=ufd q r.ha
 have z1:=ueb q band.cap
 have j7:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j8:=uiN q b.p16
 have z7:=ud3 q b.p8
 have L1:=ujf q b.p13
 have z4:=ueI q band.xx
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z2:=udt q b.n3
 have D4:=give52 q prices
 have K9:=uCJP q duo
 have S1:=uAfx q duo
 have p4:=uAAq q prices
 have p3:=uAFg q prices
 have D6:=uAyJ q duo
 have z8:=uyu q prices
 have L0:=uml q geo.tr.1
 have Q4:=uAAn q geo.tr.2
 have Q5:=uATZ q geo.tr.1
 have J2:=uAFD q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAts (z:=q) (urv q mv.roof.ldeg) (ueR q b.p17) (ugD78a q mv.dn mv.tn (w9 mv.dn bad)) (ugD147 q (w9 mv.dn bad)) (ujr q H9) (uf5 q r.tn) (uiN q b.p16) (ujf q b.p13) (ueI q band.xx) (ug5 q rfl) (payR4016423000 q prices) (atom6800006 q gate.new6800006) (uqG q geo.tr.1) (boost77x241321 q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,gsp75 h⟩)) (atom11 q gate.crossFour73) (uAyW q prices) (uATb q band) a10 a19 a30 y6 p6 p7 z5 z6 (ujN q y1 pos) (ugDOld77 q mv.dn mv.tn (w9 mv.dn bad)) h8 y5 j6 z1 j7 y2 (ubz q pos) y4 w0 z2 p3
  ·exact uAtt (z:=q) (payR23023700000 q prices) (ugD78a q mv.dn mv.tn (w9 mv.dn bad)) (ugD147 q (w9 mv.dn bad)) (ugD144 q bad) (ujr q H9) (uf5 q r.tn) (ug5 q rfl) (payR4016423000 q prices) (atom6800006 q gate.new6800006) (uyu q prices) (bandU791444 q band) z4 (boost77x241321 q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,gsp75 h⟩)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) p1 (uAyW q prices) (uATb q band) a10 a19 a30 y6 p6 j0 p7 p5 z5 z6 (ujO q y1 neg) (ugDOld77 q mv.dn mv.tn (w9 mv.dn bad)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 p3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtu (z:=q) a19 y6 y9 y8 y7 z5 z6 (ugb q bad) (ujN q y1 pos) y3 z9 y5 z1 y2 z7 w0 z2 p3 z8
  ·exact uAtv (z:=q) a19 y6 y9 y8 y7 p5 z5 z6 (ugb q bad) (ujO q y1 neg) y3 H4 z9 L6 z1 y2 z3 w2 w0 z2 p3 z8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxb (z:=q) (payR3021337000 q prices) (ueb q band.cap) (uqA q b.hz) (payR35001000002 q prices) (urv q r.r2) (uoP q b.r1) (lift78x231908 q prices) (uCEj q band) (uiy q b.r0) (u3s q boostT) z3 z2 (uAgv q prices) (BF9003 q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z=>exact(Or.inr ⟨(LF6123 q J75 jf75 jp75),(LF6124 q J75 jf75 jp75)⟩)) a9 a19 a30 y6 y9 H2 y8 y7 z5 z6 (ujN q y1 pos) p1 y3 H4 z9 y5 y2 (ubz q pos) j8 z7 L1 z4 w2 y4 w0 D4 K9 S1 p4 p3 D6 z8 J2 L0 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBxc (z:=q) (payR3021337000 q prices) (uqA q b.hz) (payR35001000002 q prices) (back77x140784 q duo) (lift78x231908 q prices) (BF8051 q band) (bandU791444 q band) (uiy q b.r0) (unh q r.bn) z2 z7 (uAgv q prices) (u3s q boostT) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z=>exact(Or.inr ⟨(LF6123 q J75 jf75 jp75),(LF6124 q J75 jf75 jp75)⟩)) a19 a30 y6 y9 H2 y8 y7 p5 Q0 z5 z6 (ujO q y1 neg) p1 y3 H4 z9 y5 L6 y2 z3 j8 z4 w2 y4 w0 D4 K9 S1 p4 p3 D6 z8 J2 Q5 Q4 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z0
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have a17:=atom17 q z0
   have a30:=atom30 q fine512
   have y6:=udf q b.p15
   have p6:=ue8 q r.r3
   have y9:=udr q b.p10
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have p5:=ueE q r.r6
   have z5:=um3 q cut
   have z6:=un3 q mn
   have h4:=uft q boost0
   have y3:=udW q r.dn
   have h7:=uiY q bound
   have L4:=uid q gm
   have h3:=ug3 q jn
   have z1:=ueb q band.cap
   have j9:=uge q lm
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z7:=ud3 q b.p8
   have z4:=ueI q band.xx
   have y4:=udh q b.n0
   have z2:=udt q b.n3
   have S1:=uAfx q duo
   have D6:=uAyJ q duo
   have z8:=uyu q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxd (z:=q) (uk5 q r.r7) (atom180627 q z0) (ugu q r.ht) (payR3021337000 q prices) (payR35001000002 q prices) (atom792431 q z0) (atom4818 q bad8) (atom180567 q z0) (atom180591 q z0) (lift78x231908 q prices) (payJX518174 q prices) (BF9003 q geo.tr.2) (gridBand791150 q band) (uz4 q r.r5) (uiE q gn) (uAFg q prices) (atom4817 q z0) (ueh q b.n1) (atom2 q bad3) (uAgv q prices) (uf5 q r.tn) (umJ q ln) (atom7 q bad7) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (ufd q r.ha) (ufe q r.sn) (uml q geo.tr.1) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z=>exact(Or.inr ⟨(LF6123 q J75 jf75 jp75),(LF6124 q J75 jf75 jp75)⟩)) p6 (atom6 q bad6) (uAFD q band) (atom3 q bad4) a17 a30 y6 y9 j0 p7 z5 z6 (ujN q y1 pos) h4 y3 h7 L4 h3 z1 j9 y2 (ubz q pos) z7 z4 y4 z2 S1 D6 z8
   ·exact uBxe (z:=q) (atom180627 q z0) (lift78x231908 q prices) (ugu q r.ht) (ufd q r.ha) (ufe q r.sn) (payR35001000002 q prices) (atom792431 q z0) (atom180591 q z0) (atom180607 q z0) (uiE q gn) (payJX518174 q prices) (atom4817 q z0) (ueh q b.n1) (uAFg q prices) (uAgv q prices) (uej q band.cc) (uf5 q r.tn) (atom2 q bad3) (atom7 q bad7) (BF9041 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z=>exact(Or.inr ⟨(LF6123 q J75 jf75 jp75),(LF6124 q J75 jf75 jp75)⟩)) z7 (atom6 q bad6) (uAFD q band) (atom3 q bad4) a17 a30 y6 p6 y9 j0 p7 p5 z5 z6 (ujO q y1 neg) h4 y3 h7 L4 h3 z1 j9 y2 z3 z4 y4 z2 S1 D6 z8
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q z0
   have a20:=atom20 q gate.wr72
   have a43:=atom43 q fit.area
   have y6:=udf q b.p15
   have p6:=ue8 q r.r3
   have y9:=udr q b.p10
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have p5:=ueE q r.r6
   have z5:=um3 q cut
   have z6:=un3 q mn
   have h4:=uft q boost0
   have y3:=udW q r.dn
   have J8:=ulq q jt
   have y5:=udy q r.un
   have h9:=uiE q gn
   have j6:=ufd q r.ha
   have z1:=ueb q band.cap
   have j9:=uge q lm
   have j7:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z4:=ueI q band.xx
   have w8:=ueC q b.p14
   have y4:=udh q b.n0
   have C2:=uCIo q duo
   have S1:=uAfx q duo
   have z8:=uyu q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxf (z:=q) (rate78i8x149360 q prices) (atom30 q fine512) (uqA q b.hz) (give42 q prices) (uf5 q r.tn) j6 j7 (udt q b.n3) (j4 q fit.range) (by change (23068672+((-12)*q.x10+((-44)*q.x14+((-27)*q.x15+((-60)*q.x17+(16*q.x18+((-22)*q.x19+((-120)*q.x4+((-112)*q.x5+52*q.x6)))))))))<=0;dsimp only [q];unfold lossE at le;linarith only [le]) (uAgv q prices) a9 a17 a20 a43 y6 p6 y9 p7 z5 z6 (ujN q y1 pos) (ugM q bad) h4 y3 J8 y5 h9 z1 j9 y2 z4 w8 y4 C2 S1 z8
   ·exact uBxg (z:=q) (atom19 q gate.short41b) (atom30 q fine512) (ugu q r.ht) (udt q b.n3) (payR35001000002 q prices) a17 a20 a43 y6 p6 j0 p7 p5 z5 z6 (ujO q y1 neg) (ugM q bad) h4 y3 J8 y5 h9 j6 z1 j9 j7 y2 z3 z4 w8 y4 S1 z8
theorem uDfs {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 64 d C S74->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 64 d C->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have J1:=(band.cut64x73 rfl).2
 have j1:=band.triple64x73 rfl
 have y1:=rebate.1.1
 norm_num at y1
 have w6:=rebate.1.2
 norm_num at w6
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q j1
 have y6:=udf q b.p15
 have y9:=udr q b.p10
 have y8:=ueo q b.p11
 have y7:=ueR q b.p17
 have w4:=uiy q b.r0
 have H3:=uiz q b.r3
 have w3:=ume q cut
 have w5:=uph q mn
 have p2:=usm q J1
 have j3:=uARp q w6
 have p1:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have z9:=uf5 q (le_refl 0)
 have w1:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have z7:=ud3 q b.p8
 have H0:=uhS q b.p13
 have z4:=ueI q band.xx
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z2:=udt q b.n3
 have H1:=give11 q (by simpa only [q,y0] using duo)
 have S7:=give38 q (by simpa only [q,y0] using prices)
 have L2:=give93 q (by simpa only [q,y0] using duo)
 have L8:=uCJw q (by simpa only [q,y0] using duo) rfl
 have w7:=uwx q (by simpa only [q,y0] using prices)
 have h6:=uAgA q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpG (z:=q) p2 z9 y4 H1 (LF6018 q (by simpa only [q,y0] using duo)) a8 a19 a65 y6 y9 y8 y7 w3 w5 j3 (ui2 q y1 pos) (ugS q bad) y3 w1 y5 z1 y2 z7 w2 z2 L8 w7
  ·exact uBpH (z:=q) p1 z9 z4 y4 H1 (LF6018 q (by simpa only [q,y0] using duo)) a8 a19 a65 y6 y9 y8 y7 w3 w5 j3 (ui3 q y1 neg) (ugS q bad) y3 w1 y5 z1 y2 z7 w2 z2 L8 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpI (z:=q) (payR3016306000 q (by simpa only [q,y0] using prices)) w0 (uAxf q (by simpa only [q,y0] using prices)) (LF6018 q (by simpa only [q,y0] using duo)) (BF9015 q band) (BF9016 q band) w5 (atom18 q gate.short63) (give59 q (by simpa only [q,y0] using prices)) a20 a65 y6 y9 y8 y7 w3 p2 j3 (ui2 q y1 pos) (uf9 q bad) y3 w1 y5 z1 y2 (ubz q pos) z7 y4 L2 w7
  ·exact uBpJ (z:=q) (payR3016306000 q (by simpa only [q,y0] using prices)) p2 w0 (uAxf q (by simpa only [q,y0] using prices)) (LF6018 q (by simpa only [q,y0] using duo)) (BF9015 q band) (BF9016 q band) w4 w5 (atom18 q gate.short63) z3 (give59 q (by simpa only [q,y0] using prices)) a20 a65 y6 y9 y8 y7 w3 j3 (ui3 q y1 neg) (uf9 q bad) p1 y3 w1 y5 z1 y2 z7 z4 y4 L2 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpK (z:=q) H1 (LF6018 q (by simpa only [q,y0] using duo)) a12 (atom34 q bad) a65 y6 y9 y8 y7 w3 w5 p2 j3 (ui2 q y1 pos) y3 w1 y5 y2 z7 w2 y4 z2 L8 w7 h6
  ·exact uBpL (z:=q) H1 (LF6018 q (by simpa only [q,y0] using duo)) a12 (atom34 q bad) a65 y6 y9 y8 y7 w4 w3 w5 p2 j3 (ui3 q y1 neg) y3 w1 y5 y2 z3 w2 y4 z2 L8 w7 h6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpN (z:=q) (payR3016306000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) w1 (give59 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (LF6018 q (by simpa only [q,y0] using duo)) a9 a20 a65 y6 y9 y8 y7 w3 w5 j3 (ui2 q y1 pos) (ugA q bad) y3 z9 y5 z1 y2 z7 w2 y4 L8 w7
  ·exact uBpO (z:=q) (payR3016306000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) w1 z7 (give59 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (LF6018 q (by simpa only [q,y0] using duo)) a9 a20 a65 y6 y9 y8 y7 w4 w3 w5 j3 (ui3 q y1 neg) (ugA q bad) y3 z9 y5 z1 y2 z3 w2 y4 L8 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpP (z:=q) (payR4011577000 q (by simpa only [q,y0] using prices)) h6 (atom140972 q gate.crossRear9) (give59 q (by simpa only [q,y0] using prices)) (uAxf q (by simpa only [q,y0] using prices)) (LF6018 q (by simpa only [q,y0] using duo)) (uCFM q band) (BF8022 q band) a12 (uoP q b.r1) z3 H0 w0 (atom11 q gate.crossFour73) a13 a65 y6 y9 y8 y7 w3 w5 p2 j3 (ui2 q y1 pos) (ugL q bad) y3 z9 y5 z1 y2 z7 y4 L2 w7
  ·exact uBpQ (z:=q) (payR4011577000 q (by simpa only [q,y0] using prices)) h6 (atom140972 q gate.crossRear9) w4 (give59 q (by simpa only [q,y0] using prices)) (uAxf q (by simpa only [q,y0] using prices)) (LF6018 q (by simpa only [q,y0] using duo)) (uCFM q band) (BF8022 q band) a12 (uoP q b.r1) z3 H0 w0 (atom11 q gate.crossFour73) a13 a65 y6 y9 y8 y7 w3 w5 p2 j3 (ui3 q y1 neg) (ugL q bad) y3 z9 y5 z1 y2 z7 y4 L2 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpR (z:=q) a13 (LF6018 q (by simpa only [q,y0] using duo)) a12 a65 y6 y9 y8 y7 w3 w5 p2 j3 (ui2 q y1 pos) (ugK q bad) y3 w1 y5 z1 y2 z7 w2 y4 L8 w7 h6
  ·exact uBpS (z:=q) a13 (LF6018 q (by simpa only [q,y0] using duo)) a12 a65 y6 y9 y8 y7 w4 w3 w5 p2 j3 (ui3 q y1 neg) (ugK q bad) y3 w1 y5 z1 y2 z3 w2 y4 L8 w7 h6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpT (z:=q) H1 (LF6018 q (by simpa only [q,y0] using duo)) a12 a65 y6 y9 y8 y7 w3 w5 p2 j3 (ui2 q y1 pos) (ugJ q bad) y3 w1 y5 y2 z7 w2 y4 z2 L8 w7 h6
  ·exact uBpU (z:=q) H1 (LF6018 q (by simpa only [q,y0] using duo)) a12 a65 y6 y9 y8 y7 w4 w3 w5 p2 j3 (ui3 q y1 neg) (ugJ q bad) y3 w1 y5 y2 z3 w2 y4 z2 L8 w7 h6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpV (z:=q) (uej q band.cc) (payR3016306000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (ueI q band.xx) (ueC q b.p14) (udt q b.n3) (give11 q (by simpa only [q,y0] using duo)) (fourGrid78 q band) (octPrice77 q band) y7 p2 z9 w7 (uAxf q (by simpa only [q,y0] using prices)) (LF6018 q (by simpa only [q,y0] using duo)) a9 a19 a20 a65 y6 y9 y8 w3 w5 j3 (ui2 q y1 pos) (ugC q bad) y3 w1 y5 y2 (ubz q pos) z7 w2 y4 S7 L8
  ·exact uBpW (z:=q) (uiy q b.r0) (uph q mn) (payR3016306000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (udY q b.p16) (ueC q b.p14) (udt q b.n3) (fourGrid78 q band) (octPrice77 q band) z9 z4 w7 (uAxf q (by simpa only [q,y0] using prices)) (LF6018 q (by simpa only [q,y0] using duo)) a9 a19 a20 a65 y6 y9 y8 y7 w3 j3 (ui3 q y1 neg) (ugC q bad) p1 y3 w1 y5 y2 z7 w2 y4 S7 L8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpY (z:=q) w0 (uAxf q (by simpa only [q,y0] using prices)) a12 a13 a65 y8 y7 w4 w3 w5 p2 j3 (ui2 q y1 pos) (ugE q bad) y3 y5 y2 (ubz q pos) z3 y4 H1 S7 L2 w7
  ·exact uBpZ (z:=q) w0 (uAxf q (by simpa only [q,y0] using prices)) a12 a13 a65 y8 y7 w4 H3 w3 w5 p2 j3 (ui3 q y1 neg) (ugE q bad) y3 y5 y2 z3 H0 y4 H1 S7 L2 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuE (z:=q) (ui6 q ht) (udt q b.n3) (uAxf q (by simpa only [q,y0] using prices)) a19 a65 y6 y9 y8 y7 w4 w3 w5 p2 j3 (ui2 q y1 pos) (ugB q bad) y3 z9 y5 y2 z3 y4 w0 H1 L2
  ·exact uBuF (z:=q) (uiz q b.r3) (ui6 q ht) (uhS q b.p13) (udt q b.n3) (uAxf q (by simpa only [q,y0] using prices)) a19 a65 y6 y9 y8 y7 w4 w3 w5 p2 j3 (ui3 q y1 neg) (ugB q bad) y3 z9 y5 y2 z3 y4 w0 H1 L2
 ·by_contra! bad
  have j2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpa (z:=q) (payR4011577000 q (by simpa only [q,y0] using prices)) (atom4822 q j2) (LF6181 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF6182 q (by simpa only [q,mul_zero,add_zero] using duo)) (guard77x9642 q gate.cross22) (atom18 q gate.short63) z9 p1 (BF9019 q band) y7 w7 a9 (uAxf q (by simpa only [q,y0] using prices)) (LF5221 q (by simpa only [q,y0] using spduo)) (ulDWide q b.n3 j2) (p0 q j5 b.n3) a19 a20 a65 y6 y9 y8 w3 w5 p2 j3 (ui2 q y1 pos) (uhRWide q b.n3 h5) y3 w1 y5 y2 (ubz q pos) z7 y4 w0 L2
  ·exact uBpb (z:=q) (payR4011577000 q (by simpa only [q,y0] using prices)) (atom4822 q j2) (guard77x9642 q gate.cross22) (uiN q b.p16) (LF6181 q (by simpa only [q,y0] using prices)) z9 (LF6182 q (by simpa only [q,y0] using duo)) (give59 q (by simpa only [q,y0] using prices)) (ueC q b.p14) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9056 q band) (BF9005 q band) w5 p2 w7 a9 (uAxf q (by simpa only [q,y0] using prices)) (LF5221 q (by simpa only [q,y0] using spduo)) (ulDWide q b.n3 j2) (p0 q j5 b.n3) a19 a20 a65 y6 y9 y8 y7 w3 j3 (ui3 q y1 neg) (uhRWide q b.n3 h5) p1 y3 w1 y5 y2 z7 z4 y4 w0 L2
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpc (z:=q) p1 z4 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (quadPrice76 q band) w1 (uAxf q (by simpa only [q,y0] using prices)) h6 z7 w0 a12 a13 a65 y8 y7 w4 w3 w5 p2 j3 (ui2 q y1 pos) (ugj q badL) y3 z9 y5 y2 (ubz q pos) z3 y4 H1 L2 w7
  ·exact uBpd (z:=q) (atom11 q gate.crossFour73) (udt q b.n3) (payR4011577000 q (by simpa only [q,y0] using prices)) p1 z4 (atom140972 q gate.crossRear9) (quadPrice76 q band) w1 (uAxf q (by simpa only [q,y0] using prices)) h6 (uwd q b.r2) (uoP q b.r1) w0 a12 a13 a65 y8 y7 w4 H3 w3 w5 p2 j3 (ui3 q y1 neg) (ugj q badL) y3 z9 y5 y2 z3 H0 y4 H1 L2 w7
theorem uCYf {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 64 d C S74->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 64 d C->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have J1:=(band.cut64x73 rfl).2
 have j1:=band.triple64x73 rfl
 have y1:=rebate.1.1
 norm_num at y1
 have w6:=rebate.1.2
 norm_num at w6
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a65:=atom65 q j1
 have y6:=udf q b.p15
 have p6:=ue8 q r.r3
 have y9:=udr q b.p10
 have j0:=ud8 q r.r0
 have p7:=uen q r.r4
 have y8:=ueo q b.p11
 have y7:=ueR q b.p17
 have p5:=ueE q r.r6
 have w3:=ume q cut
 have w5:=uph q mn
 have p2:=usm q J1
 have j3:=uARp q w6
 have p1:=uej q band.cc
 have y3:=udW q r.dn
 have H4:=ujr q H9
 have z9:=uf5 q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have L6:=ujs q r.ixn
 have j6:=ufd q r.ha
 have z1:=ueb q band.cap
 have j7:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have z7:=ud3 q b.p8
 have z4:=ueI q band.xx
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z2:=udt q b.n3
 have H1:=give11 q duo
 have S7:=give38 q prices
 have L2:=give93 q duo
 have Q2:=uAxW q duo
 have w7:=uwx q prices
 have G0:=uAy7 q duo
 have S5:=uAgw q duo
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxh (z:=q) (ugD78a q mv.dn mv.tn (w9 mv.dn bad)) (BF8022 q band) (stairPrice77 q band) p1 z4 (ueC q b.p14) (BF9005 q band) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a65 y6 p6 j0 p7 p5 w3 w5 p2 j3 (ui2 q y1 pos) (ugDOld77 q mv.dn mv.tn (w9 mv.dn bad)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 H1 w7
  ·exact uBxi (z:=q) (ugD78a q mv.dn mv.tn (w9 mv.dn bad)) (BF8022 q band) (stairPrice77 q band) p1 z4 (ueC q b.p14) (BF9005 q band) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) a65 y6 p6 j0 p7 p5 w3 w5 p2 j3 (ui3 q y1 neg) (ugDOld77 q mv.dn mv.tn (w9 mv.dn bad)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 H1 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxj (z:=q) a19 a65 y6 y9 y8 y7 w3 w5 (ui2 q y1 pos) (ugb q bad) y3 H4 z9 z1 y2 z7 w2 w0 z2 w7
  ·exact uAtw (z:=q) a19 a65 y6 y9 y8 y7 p5 w3 w5 (ui3 q y1 neg) (ugb q bad) y3 H4 z9 L6 z1 y2 z3 w2 w0 z2 w7
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxk (z:=q) (atom19 q gate.short41b) (ujr q H9) (ugu q r.ht) (payR3012171001 q duo) (payR3016306000 q prices) (ug5 q rfl) (udh q b.n0) (payR35000200000 q prices) (payR4011577000 q prices) (give59 q prices) (ug9 q b.p12) y7 (uoP q b.r1) w5 z3 (uiN q b.p16) (ujf q b.p13) (BF9002 q geo.tr.1) (LF6018 q duo) a65 y6 y9 y8 w3 p2 j3 (ui2 q y1 pos) p1 y3 z9 y5 z1 y2 z7 z4 w0 z2 H1 S7 Q2 w7 G0 S5 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBxl (z:=q) (uoP q b.r1) (uph q mn) (atom19 q gate.short41b) (payR3012171001 q duo) (payR3016306000 q prices) (udY q b.p16) (uhS q b.p13) (payR35000200000 q prices) (give59 q prices) y4 a65 y6 y9 y8 y7 w3 j3 (ui3 q y1 neg) p1 y3 H4 z9 y5 y2 z7 z4 w2 w0 z2 H1 S7 L2 w7 G0 S5 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z0
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have j1:=band.triple64x73 rfl
   have y1:=rebate.1.1
   norm_num at y1
   have w6:=rebate.1.2
   norm_num at w6
   have a17:=atom17 q z0
   have a65:=atom65 q j1
   have y6:=udf q b.p15
   have p6:=ue8 q r.r3
   have y9:=udr q b.p10
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have p5:=ueE q r.r6
   have w3:=ume q cut
   have j3:=uARp q w6
   have h4:=uft q boost0
   have p1:=uej q band.cc
   have y3:=udW q r.dn
   have h7:=uiY q bound
   have L4:=uid q gm
   have z9:=uf5 q r.tn
   have h3:=ug3 q jn
   have j9:=uge q lm
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z7:=ud3 q b.p8
   have z4:=ueI q band.xx
   have y4:=udh q b.n0
   have z2:=udt q b.n3
   have H1:=give11 q duo
   have Q2:=uAxW q duo
   have G0:=uAy7 q duo
   have S5:=uAgw q duo
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxm (z:=q) (atom180591 q z0) (atom180607 q z0) (payR3012171001 q duo) (ueh q b.n1) (payR35000200004 q prices) (atom791729 q z0) (atom792416 q z0) (atom792422 q z0) (atom792426 q z0) (atom792429 q z0) (ueC q b.p14) (atom180567 q z0) (quadPrice76 q band) (fourGrid78 q band) (lift78x177372 q duo) (boost77x152233 q duo) (uz4 q r.r5) (uk5 q r.r7) (umJ q ln) (atom4817 q z0) (atom4818 q bad8) (atom4821 q bad11) (uph q mn) (usm q J1) (atom6 q bad6) (atom7 q bad7) (LF6018 q duo) (uADr q mv.roof.lphi) (uwx q prices) (uiE q gn) j0 p5 z3 (ueR q b.p17) (uoP q b.r1) (BF9019 q band) (ug9 q b.p12) z9 z7 (ujf q b.p13) (uiN q b.p16) (ujr q H9) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (ug5 q rfl) (BF8003 q geo.tr.1) (atom0 q bad5) (atom2 q bad3) a17 a65 y6 p6 y9 p7 w3 j3 (ui2 q y1 pos) h4 p1 y3 h7 L4 h3 j9 y2 z4 y4 z2 H1 Q2 G0 S5
   ·exact uBxn (z:=q) (atom180607 q z0) (payR3012171001 q duo) (payR3020519000 q prices) (ueh q b.n1) (payR35000200000 q prices) (payR35000200004 q prices) (atom791719 q z0) (atom791729 q z0) (atom792419 q z0) (atom792426 q z0) (atom792429 q z0) (umJ q ln) (uAxf q prices) (atom4818 q bad8) (atom4821 q bad11) (atom180567 q z0) (boost77x241209 q duo) (uiE q gn) (give38 q prices) (uwx q prices) (atom4817 q z0) (boost77x152233 q duo) (fourGrid78 q band) y9 y4 (atom6 q bad6) (atom7 q bad7) (LF6018 q duo) (BF9019 q band) (atom0 q bad5) (atom2 q bad3) a17 a65 y6 p6 j0 p7 p5 w3 j3 (ui3 q y1 neg) h4 p1 y3 h7 L4 z9 h3 j9 y2 z3 z7 z4 z2 H1 G0 S5
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have j1:=band.triple64x73 rfl
   have y1:=rebate.1.1
   norm_num at y1
   have w6:=rebate.1.2
   norm_num at w6
   have a10:=atom10 q gate.crossFour68
   have a65:=atom65 q j1
   have y6:=udf q b.p15
   have y9:=udr q b.p10
   have j0:=ud8 q r.r0
   have y8:=ueo q b.p11
   have y7:=ueR q b.p17
   have p5:=ueE q r.r6
   have w3:=ume q cut
   have w5:=uph q mn
   have j3:=uARp q w6
   have p1:=uej q band.cc
   have y3:=udW q r.dn
   have h8:=ugu q r.ht
   have y5:=udy q r.un
   have h3:=ug3 q jn
   have z1:=ueb q band.cap
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z7:=ud3 q b.p8
   have y4:=udh q b.n0
   have z2:=udt q b.n3
   have X1:=uCJx q duo
   have w7:=uwx q prices
   have S5:=uAgw q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxo (z:=q) (payR3012171001 q duo) (payR3016306000 q prices) (ue8 q r.r3) (usm q J1) (ufd q r.ha) (ufe q r.sn) (give38 q prices) (uAy7 q duo) (by change (-1)*q.back<=0;dsimp only [q];linarith only [mv.bn]) (ulq q jt) (LF6018 q duo) (uen q r.r4) p5 (uft q boost0) p1 z3 (ueI q band.xx) (ug5 q rfl) (give11 q duo) (j4 q fit.range) (uCJw q duo rfl) (uge q lm) (uiE q gn) (atom17 q z0) a10 a65 y6 y9 j0 y8 y7 w3 w5 j3 (ui2 q y1 pos) (ugM q bad) y3 h8 y5 h3 z1 y2 z7 y4 z2 X1 w7 S5
   ·exact uBxp (z:=q) (uph q mn) (usm q J1) (payR3012171001 q duo) (payR3016306000 q prices) (ufd q r.ha) (ufe q r.sn) (give38 q prices) (uAy7 q duo) (by change (-1)*q.back<=0;dsimp only [q];linarith only [mv.bn]) (ulq q jt) (LF6018 q duo) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ueI q band.xx) (ug5 q rfl) (give11 q duo) (j4 q fit.range) (uCJw q duo rfl) (uge q lm) (uiE q gn) (atom17 q z0) a10 a65 y6 y9 j0 y7 p5 w3 j3 (ui3 q y1 neg) (ugM q bad) p1 y3 h8 y5 h3 z1 y2 z3 z7 y4 z2 X1 w7 S5
theorem uDft {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 64 d C S74->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 64 d C->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have J1:=(band.cut64x73 rfl).2
 have j1:=band.triple64x73 rfl
 have y1:=rebate.1.1
 norm_num at y1
 have w6:=rebate.1.2
 norm_num at w6
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q j1
 have y6:=udf q b.p15
 have y9:=udr q b.p10
 have y8:=ueo q b.p11
 have y7:=ueR q b.p17
 have w4:=uiy q b.r0
 have H3:=uiz q b.r3
 have w3:=ume q cut
 have w5:=uph q mn
 have p2:=usm q J1
 have K3:=u1h q b.cor
 have y3:=udW q (le_refl 0)
 have z9:=uf5 q (le_refl 0)
 have w1:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have z7:=ud3 q b.p8
 have H0:=uhS q b.p13
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z2:=udt q b.n3
 have H5:=give59 q (by simpa only [q,y0] using prices)
 have L7:=give94 q (by simpa only [q,y0] using duo) rfl
 have X3:=uCKO q (by simpa only [q,y0] using spduo)
 have H8:=uAxf q (by simpa only [q,y0] using prices)
 have w7:=uwx q (by simpa only [q,y0] using prices)
 have h6:=uAgA q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpe (z:=q) (payR3016306000 q (by simpa only [q,y0] using prices)) (udh q b.n0) (give38 q (by simpa only [q,y0] using prices)) (give95 q (by simpa only [q,y0] using duo)) a8 a19 a65 y6 y9 y8 y7 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) (ugS q bad) y3 w1 y5 z1 y2 z7 w2 z2 L7 w7
  ·exact uBpf (z:=q) (payR3016306000 q (by simpa only [q,y0] using prices)) (udh q b.n0) (give38 q (by simpa only [q,y0] using prices)) (give95 q (by simpa only [q,y0] using duo)) a8 a19 a65 y6 y9 y8 y7 w4 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) (ugS q bad) y3 w1 y5 z1 y2 z3 w2 z2 L7 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpg (z:=q) (uqA q b.hz) (payR4011577000 q (by simpa only [q,y0] using prices)) y7 p2 (atom18 q gate.short63) H8 w7 z9 (ueC q b.p14) (BF9015 q band) (BF9016 q band) a20 a65 y6 y9 y8 w3 w5 (ui2 q y1 pos) (uf9 q bad) y3 w1 y5 z1 y2 (ubz q pos) z7 y4 w0 H5
  ·exact uBph (z:=q) (uqA q b.hz) (payR4011577000 q (by simpa only [q,y0] using prices)) p2 (atom18 q gate.short63) H8 w7 z9 (ueC q b.p14) (BF9015 q band) (BF9016 q band) a20 a65 y6 y9 y8 y7 w4 w3 w5 (ui3 q y1 neg) (uf9 q bad) y3 w1 y5 z1 y2 z3 y4 w0 H5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpj (z:=q) (atom11130 q gate.crossEven73x77) (ueh q b.n1) (payR4011577000 q (by simpa only [q,y0] using prices)) (give95 q (by simpa only [q,y0] using duo)) a12 (atom34 q bad) a65 y6 y9 y8 y7 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) y3 w1 y5 z1 y2 z7 w2 y4 z2 L7 h6
  ·exact uBpk (z:=q) (atom11130 q gate.crossEven73x77) (ueh q b.n1) (payR4011577000 q (by simpa only [q,y0] using prices)) (give95 q (by simpa only [q,y0] using duo)) a12 (atom34 q bad) a65 y6 y9 y8 y7 w4 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) y3 w1 y5 z1 y2 z3 w2 y4 z2 L7 h6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpl (z:=q) (ui6 q ht) (payR3016306000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (payR4011577000 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) H5 (stairPrice77 q band) a8 a19 (give38 q (by simpa only [q,y0] using prices)) H8 (uCFM q band) (BF8022 q band) (give95 q (by simpa only [q,y0] using duo)) a9 a20 a65 y6 y9 y8 y7 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) (ugA q bad) y3 z9 y5 z1 y2 z7 w2 y4 L7 w7
  ·exact uBpm (z:=q) (ui6 q ht) (payR3016306000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (payR4011577000 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) H5 (stairPrice77 q band) a8 a19 (give38 q (by simpa only [q,y0] using prices)) H8 (uCFM q band) (BF8022 q band) (give95 q (by simpa only [q,y0] using duo)) a9 a20 a65 y6 y9 y8 y7 w4 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) (ugA q bad) y3 z9 y5 z1 y2 z3 w2 y4 L7 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpn (z:=q) (payR4011577000 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) w1 (ueC q b.p14) H8 (uCFM q band) (BF8022 q band) a12 p2 z9 h6 (atom11 q gate.crossFour73) a13 a65 y6 y9 y8 y7 w3 w5 (ui2 q y1 pos) (ugL q bad) y3 y5 z1 y2 z7 y4 w0 H5 w7
  ·exact uBpo (z:=q) (payR4011577000 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) w1 (ueC q b.p14) H8 (uCFM q band) (BF8022 q band) a12 p2 z9 h6 (atom11 q gate.crossFour73) a13 a65 y6 y9 y8 y7 w4 w3 w5 (ui3 q y1 neg) (ugL q bad) y3 y5 z1 y2 z3 y4 w0 H5 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpp (z:=q) (atom11130 q gate.crossEven73x77) (ueh q b.n1) (udt q b.n3) (payR4011577000 q (by simpa only [q,y0] using prices)) (give95 q (by simpa only [q,y0] using duo)) a12 a65 y6 y9 y8 y7 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) (ugK q bad) y3 w1 y5 z1 y2 z7 w2 y4 L7 w7 h6
  ·exact uBpq (z:=q) (atom11130 q gate.crossEven73x77) (ueh q b.n1) (udt q b.n3) (payR4011577000 q (by simpa only [q,y0] using prices)) (give95 q (by simpa only [q,y0] using duo)) a12 a65 y6 y9 y8 y7 w4 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) (ugK q bad) y3 w1 y5 z1 y2 z3 w2 y4 L7 w7 h6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpr (z:=q) (atom11130 q gate.crossEven73x77) (ueh q b.n1) (payR4011577000 q (by simpa only [q,y0] using prices)) (give95 q (by simpa only [q,y0] using duo)) a12 a65 y6 y9 y8 y7 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) (ugJ q bad) y3 w1 y5 z1 y2 z7 w2 y4 z2 L7 h6
  ·exact uBps (z:=q) (atom11130 q gate.crossEven73x77) (ueh q b.n1) (payR4011577000 q (by simpa only [q,y0] using prices)) (give95 q (by simpa only [q,y0] using duo)) a12 a65 y6 y9 y8 y7 w4 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) (ugJ q bad) y3 w1 y5 z1 y2 z3 w2 y4 z2 L7 h6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpu (z:=q) (payR3016306000 q (by simpa only [q,y0] using prices)) (atom10 q gate.crossFour68) (ujf q b.p13) (quadPrice76 q band) (stairPrice77 q band) (ug9 q b.p12) (uwd q b.r2) w4 z3 (octPrice77 q band) (uiN q b.p16) (guard77x9642 q gate.cross22) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (ueC q b.p14) (uqA q b.hz) (give38 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (BF9005 q band) a19 z9 z2 H8 (uej q band.cc) (ueI q band.xx) (BF9015 q band) (BF9016 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl (LF6071 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75))) | d=>exact(Or.inr (Or.inl (LF6072 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75)))) | z=>exact(Or.inr (Or.inr (LF6073 q J75 jf75 (by simpa only [q,y0] using jp75))))) y7 (give95 q (by simpa only [q,y0] using duo)) a9 a20 a65 y6 y9 y8 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) (ugC q bad) y3 w1 y5 z1 y2 (ubz q pos) z7 w2 y4 L7 w7
  ·exact uBpv (z:=q) (payR3016306000 q (by simpa only [q,y0] using prices)) (fourGrid78 q band) (atom18 q gate.short63) (boost77x241025 q (by simpa only [q,y0] using prices)) (quadPrice76 q band) (stairPrice77 q band) (guard77x9642 q gate.cross22) (ueC q b.p14) (uqA q b.hz) (give38 q (by simpa only [q,y0] using prices)) H5 (guard77x9640 q gate.nqFour76) (BF9005 q band) (octPrice77 q band) a19 z9 (uej q band.cc) z7 z2 H8 (ueI q band.xx) (BF9015 q band) (BF9016 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl (LF6071 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75))) | d=>exact(Or.inr (Or.inl (LF6072 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75)))) | z=>exact(Or.inr (Or.inr (LF6073 q J75 jf75 (by simpa only [q,y0] using jp75))))) (give95 q (by simpa only [q,y0] using duo)) a9 a20 a65 y6 y9 y8 y7 w4 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) (ugC q bad) y3 w1 y5 z1 y2 z3 w2 y4 L7 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpw (z:=q) a13 a65 y8 y7 w4 w3 w5 p2 (ui2 q y1 pos) K3 (ugE q bad) y3 y5 y2 (ubz q pos) z3 y4 w0 z2 H8 w7
  ·exact uBpx (z:=q) a13 a65 y8 y7 w4 H3 w3 w5 p2 (ui3 q y1 neg) K3 (ugE q bad) y3 y5 y2 z3 H0 y4 w0 z2 H8 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtg (z:=q) a19 a65 y6 y9 y8 y7 w4 w3 w5 p2 (ui2 q y1 pos) (ugB q bad) y3 w1 y5 y2 z3 y4 z2 H8 w7
  ·exact uAth (z:=q) a19 a65 y8 y7 w4 H3 w3 w5 p2 (ui3 q y1 neg) (ugB q bad) y3 w1 y5 y2 z3 H0 y4 z2 H8 w7
 ·by_contra! bad
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBpy (z:=q) (uqA q b.hz) (payR4011577000 q (by simpa only [q,y0] using prices)) p2 H8 (atom4822 q j2) (atom4824 q j5) (LF6181 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9642 q gate.cross22) (atom18 q gate.short63) (uej q band.cc) (BF9019 q band) y7 z9 w0 a9 (p0 q j5 b.n3) (LF5221 q (by simpa only [q,y0] using spduo)) a20 a65 y6 y9 y8 w3 w5 (ui2 q y1 pos) (ulDWide q b.n3 j2) y3 w1 y5 z1 y2 (ubz q pos) z7 y4 H5 X3 w7
  ·exact uBpz (z:=q) (uqA q b.hz) (payR4011577000 q (by simpa only [q,y0] using prices)) p2 (atom4822 q j2) (atom4824 q j5) (guard77x9642 q gate.cross22) H8 (uiN q b.p16) (uej q band.cc) (ueI q band.xx) (LF6181 q (by simpa only [q,y0] using prices)) (ueC q b.p14) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9056 q band) (BF9005 q band) z9 w0 a9 (p0 q j5 b.n3) (LF5221 q (by simpa only [q,y0] using spduo)) a20 a65 y6 y9 y8 y7 w3 w5 (ui3 q y1 neg) (ulDWide q b.n3 j2) y3 w1 y5 z1 y2 z7 y4 H5 X3 w7
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp0 (z:=q) (payR4011577000 q (by simpa only [q,y0] using prices)) (uej q band.cc) z7 (ueI q band.xx) H5 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (quadPrice76 q band) y6 y9 a12 h6 a13 a65 y8 y7 w4 w3 w5 p2 (ui2 q y1 pos) (ugj q badL) y3 w1 y5 y2 (ubz q pos) z3 y4 w0 z2 H8 w7
  ·exact uBp1 (z:=q) (payR4011577000 q (by simpa only [q,y0] using prices)) (uej q band.cc) (ueI q band.xx) H5 (quadPrice76 q band) (fourGrid78 q band) (atom140972 q gate.crossRear9) (ug9 q b.p12) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) a12 h6 a13 a65 y8 y7 w4 H3 w3 w5 p2 (ui3 q y1 neg) (ugj q badL) y3 w1 y5 y2 z3 H0 y4 w0 z2 H8 w7
theorem uCYg {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 {heavy:ℚ} (hHeavy:0<=heavy) (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rich80:(∀ (d:Line53) (c79:ℤ),ub79 .g 64 d c79->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+c79*heavy))
 (rebate:ujI 64 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 64 d C S74->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 64 d C->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price80 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost heavy:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have j1:=band.triple64x73 rfl
 have y1:=rebate.1.1
 norm_num at y1
 have w6:=rebate.1.2
 norm_num at w6
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q j1
 have y6:=udf q b.p15
 have p6:=ue8 q r.r3
 have y9:=udr q b.p10
 have H2:=ug9 q b.p12
 have j0:=ud8 q r.r0
 have p7:=uen q r.r4
 have y8:=ueo q b.p11
 have y7:=ueR q b.p17
 have p5:=ueE q r.r6
 have w3:=ume q cut
 have w5:=uph q mn
 have G2:=unh q r.bn
 have p1:=uej q band.cc
 have y3:=udW q r.dn
 have H4:=ujr q H9
 have z9:=uf5 q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have L6:=ujs q r.ixn
 have j6:=ufd q r.ha
 have z1:=ueb q band.cap
 have j7:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j8:=uiN q b.p16
 have z7:=ud3 q b.p8
 have L1:=ujf q b.p13
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z2:=udt q b.n3
 have H5:=give59 q prices
 have G4:=uAw3 q duo
 have w7:=uwx q prices
 have J3:=uAUC q duo
 have L0:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtx (z:=q) (ugD78a q mv.dn mv.tn (w9 mv.dn bad)) (payR4018585000 q prices) (give59 q prices) (atom11 q gate.crossFour73) (ueC q b.p14) (uCFM q band) (BF8022 q band) a10 a19 a65 y6 p6 j0 p7 p5 w3 w5 (ui2 q y1 pos) (ugDOld77 q mv.dn mv.tn (w9 mv.dn bad)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 w7
  ·exact uAty (z:=q) (ugD78a q mv.dn mv.tn (w9 mv.dn bad)) (payR4018585000 q prices) (give59 q prices) (atom11 q gate.crossFour73) (ueC q b.p14) (uCFM q band) (BF8022 q band) a10 a19 a65 y6 p6 j0 p7 p5 w3 w5 (ui3 q y1 neg) (ugDOld77 q mv.dn mv.tn (w9 mv.dn bad)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxq (z:=q) a19 a65 y6 y9 y8 y7 w3 w5 (ui2 q y1 pos) (ugb q bad) y3 y5 z1 y2 z7 w0 z2 H5 w7
  ·exact uBxr (z:=q) a19 a65 y6 y9 y8 y7 p5 w3 w5 (ui3 q y1 neg) (ugb q bad) y3 y5 L6 z1 y2 z3 w0 z2 H5 w7
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxs (z:=q) (boost77x241211 q duo) (payR3016306000 q prices) (payR3020519000 q prices) (uqA q b.hz) (payR35000200000 q prices) (payR35000200004 q prices) (payR35000200027 q prices) (payR37000200039 q duo) (payR4011577000 q prices) (stairPrice77 q band) a19 (urv q r.r2) (ui6 q ht) (LF6181 q prices) (rate78i6x184381 q duo) (octPrice77 q band) (fourGrid78 q band) (uoP q b.r1) (ueC q b.p14) (uAxf q prices) L0 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) (BF9008 q band) (BF9021 q band) (BF9009 q band) (BF9004 q band) (BF9019 q band) (BF9005 q band) (u3s q boostT) y4 H5 w7 p1 (ueI q band.xx) z2 (uAy9 q duo) (usm q (band.cut64x73 rfl).2) (uwd q b.r2) (uiy q b.r0) z3 (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(LF5069j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5070j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5071j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF5072j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5073j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (LF5074j q J75 jf75 jp75)))) (BF8017 q band) (BF8018 q band) (BF8019 q band) a20 a65 y6 y9 H2 y8 y7 w3 w5 (uxe q w6 pos) (ui2 q y1 pos) G2 y3 H4 z9 y5 z1 y2 (ubz q pos) j8 z7 L1 w2 w0 G4 J3 L0 (utf q b.n0 ⟨ht,bad⟩)
  ·exact uBxt (z:=q) (payR3020519000 q prices) (payR35000200004 q prices) (payR35000200027 q prices) (boost77x241211 q duo) (rate78i6x184381 q duo) (atom8 q gate.cross15) (atom9 q gate.crossPlus73) (uqA q b.hz) (give38 q prices) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (uAxf q prices) H2 (uiz q b.r3) j8 (uwd q b.r2) L0 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) (BF9008 q band) (BF9004 q band) (BF9019 q band) (BF9005 q band) (uiy q b.r0) (u3s q boostT) H4 w2 y4 w7 a10 z7 (ueI q band.xx) (ueC q b.p14) z2 (give95 q duo) (uhS q b.p13) H5 (uAy9 q duo) (BF8020 q mv.roof.sh) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(LF5069j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5070j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5071j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF5072j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5073j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (LF5074j q J75 jf75 jp75)))) (BF8017 q band) (BF8021 q band) (BF8018 q band) (BF8019 q band) a20 a65 y6 y9 y8 y7 p5 w3 w5 (uxf q w6 neg) (ui3 q y1 neg) G2 p1 y3 z9 y5 L6 z1 y2 z3 w0 G4 J3 (utf q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have z0:-345994028000+1100000*x 1+20000*(back+boost)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,workRich80 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·obtain⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have J0:=c64 rfl
    have C9:JB+2*cash<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
    have G9:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have X9:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have j1:=band.triple64x73 rfl
    have y1:=rebate.1.1
    norm_num at y1
    have w6:=rebate.1.2
    norm_num at w6
    have a17:=atom17 q z0
    have a65:=atom65 q j1
    have J7:=urv q r.r2
    have y6:=udf q b.p15
    have p6:=ue8 q r.r3
    have S6:=uz4 q r.r5
    have H2:=ug9 q b.p12
    have j0:=ud8 q r.r0
    have p7:=uen q r.r4
    have y7:=ueR q b.p17
    have p5:=ueE q r.r6
    have D1:=uApP q cashmin
    have w3:=ume q cut
    have w5:=uph q mn
    have K5:=uApT q C9
    have h4:=uft q boost0
    have D2:=u3s q boostT
    have p1:=uej q band.cc
    have y3:=udW q r.dn
    have h7:=uiY q bound
    have L4:=uid q gm
    have z9:=uf5 q r.tn
    have h9:=uiE q gn
    have j6:=ufd q r.ha
    have h3:=ug3 q jn
    have j9:=uge q lm
    have j7:=ufe q r.sn
    have y2:=udX q b.p9
    have z3:=udY q b.p16
    have j8:=uiN q b.p16
    have z7:=ud3 q b.p8
    have L1:=ujf q b.p13
    have w8:=ueC q b.p14
    have y4:=udh q b.n0
    have w0:=ueh q b.n1
    have z2:=udt q b.n3
    have K7:=uCIl q jetPay
    have X4:=uCKU q jetPay
    have C4:=uCKV q jetPay
    have G4:=uAw3 q duo
    have X6:=uCKf q jetPay
    have C5:=uCKj q jetPay
    have X7:=uCKk q jetPay
    have w7:=uwx q prices
    have G5:=uAy9 q duo
    have J3:=uAUC q duo
    have J4:=uqG q geo.tr.1
    have K0:=uCFM q band
    have G6:=uCFN q band
    have G7:=uCFO q J0
    have G8:=uCFP q J0
    by_contra! bad
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBxy (z:=q) (payR3020519000 q prices) (ueI q band.xx) (payR35000200000 q prices) (payR35000200001 q jetPay) (payR37000200029 q rich80) (payR41000200040 q jetPay) (atom5900003 q bad4) (atom5900229 q fail80) (atom5900231 q fail80) (atom180567 q z0) (boost77x241211 q duo) (atom791719 q z0) (atom792419 q z0) (atom792422 q z0) (layer795059 q J0) (atom180591 q z0) (lift78x183386 q jetPay) (atom4821 q bad11) (uADr q r.r1) p5 (uk5 q r.r7) z3 (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (atom4817 q z0) (atom4818 q bad8) (atom4819 q bad9) (udr q b.p10) (uml q geo.tr.1) J4 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9008 q band) (BF9019 q band) (BF9005 q band) (ujs q r.ixn) (unh q r.bn) (udy q r.un) (umJ q ln) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (LF5098 q jetPay) (uml q geo.tr.1) J4 G7 G8 (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8022 q band) (BF8025 q band) (BF8026 q band) (BF8023 q band) (BF8027 q gate.crossCubic) (BF8017 q band) (BF8019 q band) (BF8028 q band) (BF8029 q (c64 rfl)) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom3 q (by dsimp only[q];linarith only[bad4,hHeavy])) (atom6 q bad6) (atom7 q bad7) a17 a65 J7 y6 p6 S6 H2 j0 p7 y7 D1 w3 w5 (uxe q w6 pos) (ui2 q y1 pos) K5 h4 D2 (uAZp q X9 pos) (uAZq q G9 pos) p1 y3 h7 L4 z9 h9 j6 h3 j9 j7 y2 (ubz q pos) j8 z7 L1 w8 y4 w0 z2 K7 X4 C4 G4 X6 C5 X7 w7 G5 K0 G6 J4 G7
    ·exact uBxz (z:=q) (uiz q b.r3) (payR3020519000 q prices) (payR35000200000 q prices) (payR35000200001 q jetPay) (payR35000200004 q prices) (payR35000200007 q duo) (payR35000200008 q jetPay) (payR35000200017 q jetPay) (payR35000200027 q prices) (payR37000200029 q rich80) (payR37000200035 q rich80) (payR37000200038 q rich80) (payR37000200039 q duo) (payR37000200040 q jetPay) (payR41000200040 q jetPay) (atom5900003 q bad4) (atom5900229 q fail80) (atom5900231 q fail80) J7 (uADq q r.hb) H2 (uiy q b.r0) (u1h q b.cor) (LF6181 q prices) (lift78x183386 q jetPay) (boost77x241211 q duo) (atom791719 q z0) (atom792411 q z0) (atom792416 q z0) (atom792419 q z0) (atom792422 q z0) (atom792426 q z0) (fourGrid78 q band) (gridBand791102 q band) (gridBand791105 q band) (rect795009 q band) (cube795019 q J0) (tri795029 q J0) (wide795039 q band) (sq795049 q J0) (layer795059 q J0) (gain795069 q J0) (mid795079 q J0) (sixteen795089 q J0) (atom180567 q z0) (atom180591 q z0) (lift78x231850 q jetPay) (lift78x231851 q jetPay) (triJoint78 q J0) (atom4820 q bad10) (atom4821 q bad11) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (atom4817 q z0) (atom4818 q bad8) (atom4819 q bad9) y7 (uhS q b.p13) j8 (uADr q mv.roof.lphi) S6 (uml q geo.tr.1) (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9004 q band) (BF9005 q band) (udy q r.un) z7 (ujs q r.ixn) (umJ q ln) (unh q r.bn) w8 (atom46 q fit.high) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (ueI q band.xx) G5 (uAxf q prices) (udr q b.p10) h4 (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (LF5098 q jetPay) (LF5124 q jetPay) (BF8022 q band) (BF8030 q band) (BF8025 q band) (BF8026 q band) (BF8017 q band) (BF8021 q band) (BF8018 q band) (BF8031 q band) (BF8029 q (c64 rfl)) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom3 q (by dsimp only[q];linarith only[bad4,hHeavy])) (atom6 q bad6) (atom7 q bad7) a17 a65 y6 p6 j0 p7 p5 D1 w3 w5 (uxf q w6 neg) (ui3 q y1 neg) K5 D2 (uApU q G9 neg) p1 y3 h7 L4 z9 h9 j6 h3 j9 j7 y2 z3 y4 w0 z2 K7 X4 X6 X7 w7 J3 G6 G8
   | d =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have C8:JB+cash<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have j1:=band.triple64x73 rfl
    have y1:=rebate.1.1
    norm_num at y1
    have w6:=rebate.1.2
    norm_num at w6
    have a17:=atom17 q z0
    have a65:=atom65 q j1
    have J7:=urv q r.r2
    have y6:=udf q b.p15
    have p6:=ue8 q r.r3
    have S6:=uz4 q r.r5
    have H2:=ug9 q b.p12
    have j0:=ud8 q r.r0
    have p7:=uen q r.r4
    have y7:=ueR q b.p17
    have p5:=ueE q r.r6
    have D1:=uApP q cashmin
    have w3:=ume q cut
    have w5:=uph q mn
    have K4:=uApS q C8
    have D2:=u3s q boostT
    have y3:=udW q r.dn
    have h7:=uiY q bound
    have h9:=uiE q gn
    have j6:=ufd q r.ha
    have h3:=ug3 q jn
    have z1:=ueb q band.cap
    have j9:=uge q lm
    have j7:=ufe q r.sn
    have y2:=udX q b.p9
    have z3:=udY q b.p16
    have j8:=uiN q b.p16
    have z7:=ud3 q b.p8
    have L1:=ujf q b.p13
    have y4:=udh q b.n0
    have z2:=udt q b.n3
    have X5:=uCKW q jetPay
    have L0:=uml q geo.tr.1
    by_contra! bad
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBxw (z:=q) (atom180607 q z0) (boost77x241317 q jetPay) (payR3020516001 q jetPay) (payR3020519001 q jetPay) (payR35000200004 q prices) (payR35000500027 q jetPay) (payR37000200039 q duo) (atom791719 q z0) (atom792419 q z0) (atom792422 q z0) (atom4821 q bad11) (atom180567 q z0) (atom180591 q z0) (lift20x242346 q jetPay) (atom10 q gate.crossFour68) (uADr q r.r1) (uk5 q r.r7) (unh q r.bn) (ugu q r.ht) (udy q r.un) (uAxf q prices) (uAUC q duo) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (LF6189i q jetPay) (atom4817 q z0) (atom4818 q bad8) (umJ q ln) (ueC q b.p14) (BF9015 q band) (BF9019 q band) y6 j0 p5 (uoP q b.r1) (uft q boost0) y2 z3 (uwx q prices) (uAy9 q duo) (atom2 q bad3) (udr q b.p10) (atom6 q bad6) (LF5073 q jetPay) (uf5 q r.tn) (ueh q b.n1) (uid q gm) (LF5088 q jetPay) (uej q band.cc) (ueI q band.xx) (LF5072 q jetPay) (usm q (band.cut64x73 rfl).2) (uCFM q band) (uCFO q (c64 rfl)) (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8022 q band) (BF8023 q band) (atom0 q bad5) (atom1 q bad1) (atom7 q bad7) a17 a65 J7 p6 S6 H2 p7 y7 D1 w3 w5 (uxe q w6 pos) (ui2 q y1 pos) K4 D2 y3 h7 h9 j6 h3 z1 j9 j7 (ubz q pos) j8 z7 L1 y4 z2 X5 L0
    ·exact uBxx (z:=q) (uiz q b.r3) (payR3020516001 q jetPay) (payR3020519000 q prices) (payR3020519001 q jetPay) (payR35000200000 q prices) (payR35000200004 q prices) (payR35000200007 q duo) (payR35000200027 q prices) (payR35000500027 q jetPay) (layer795059 q (c64 rfl)) (mid795079 q (c64 rfl)) (sixteen795089 q (c64 rfl)) (atom35 q fit.volume) (uADq q r.hb) (uiy q b.r0) (ury q ri) (uBUD q (by dsimp only [q];linear_combination m0 rfl) neg) (uApU q (by dsimp only [q];linear_combination g0) neg) (udy q r.un) (ujs q r.ixn) (give59 q prices) (atom4820 q bad10) (atom4821 q bad11) (LF6189i q jetPay) (atom180567 q z0) (atom180591 q z0) (atom180607 q z0) (boost77x241025 q prices) (boost77x241048 q prices) (boost77x241211 q duo) (boost77x241317 q jetPay) (atom791719 q z0) (atom791729 q z0) (atom792416 q z0) (atom792419 q z0) (atom792422 q z0) (atom792426 q z0) (fourGrid78 q band) (split145002 q gate.cross145002) (split145014 q gate.cross145014) (gridBand791102 q band) (hasse794264 q (rebate.2.2 rfl) neg) (cube795019 q (c64 rfl)) (tri795029 q (c64 rfl)) (sq795049 q (c64 rfl)) (lift20x242346 q jetPay) (lift20x242347 q jetPay) (atom8 q gate.cross15) (uk5 q r.r7) (ugu q r.ht) (uAxf q prices) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (atom4817 q z0) (atom4818 q bad8) (umJ q ln) (usm q (band.cut64x73 rfl).2) y7 (uft q boost0) (uAy9 q duo) (uCFM q band) (uCFO q (c64 rfl)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9004 q band) (BF9019 q band) (udr q b.p10) (uej q band.cc) (atom6 q bad6) (uwx q prices) (LF5073 q jetPay) (ueC q b.p14) (uf5 q r.tn) z7 (ueh q b.n1) (uid q gm) (atom2 q bad3) (LF5088 q jetPay) (ueI q band.xx) (LF5072 q jetPay) S6 H2 (uADr q mv.roof.lphi) (uhS q b.p13) L0 (uCFM q band) (uCFN q band) (uCFO q (c64 rfl)) (BF8020 q mv.roof.sh) (BF8022 q band) (BF8017 q band) (BF8021 q band) (BF8018 q band) (BF8019 q band) (BF8024 q band) (atom0 q bad5) (atom1 q bad1) (atom7 q bad7) a17 a65 y6 p6 j0 p7 p5 D1 w3 w5 (uxf q w6 neg) (ui3 q y1 neg) K4 D2 y3 h7 h9 j6 h3 z1 j9 j7 y2 z3 y4 z2 X5
   | z =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have j1:=band.triple64x73 rfl
    have y1:=rebate.1.1
    norm_num at y1
    have w6:=rebate.1.2
    norm_num at w6
    have a17:=atom17 q z0
    have a65:=atom65 q j1
    have y6:=udf q b.p15
    have p6:=ue8 q r.r3
    have y9:=udr q b.p10
    have j0:=ud8 q r.r0
    have p7:=uen q r.r4
    have p5:=ueE q r.r6
    have h4:=uft q boost0
    have p1:=uej q band.cc
    have y3:=udW q r.dn
    have h7:=uiY q bound
    have L4:=uid q gm
    have j6:=ufd q r.ha
    have h3:=ug3 q jn
    have C1:=umJ q ln
    have j9:=uge q lm
    have j7:=ufe q r.sn
    have y2:=udX q b.p9
    have z3:=udY q b.p16
    have z4:=ueI q band.xx
    have w8:=ueC q b.p14
    have y4:=udh q b.n0
    have w0:=ueh q b.n1
    have z2:=udt q b.n3
    have C3:=uCKQ q jetPay
    have X8:=uCLM q jetPay
    have w7:=uwx q prices
    have G5:=uAy9 q duo
    have J3:=uAUC q duo
    by_contra! bad
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBx0 (z:=q) (ug9 q b.p12) (udW q r.dn) (payR3016306000 q prices) (payR3017252000 q jetPay) (ud3 q b.p8) (udt q b.n3) (uz4 q r.r5) (ume q cut) (u3s q boostT) (ueb q band.cap) (uiN q b.p16) (ujf q b.p13) (atom0 q bad5) (atom1 q bad1) (LF5074 q jetPay) (uqG q geo.tr.1) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a65 y6 p6 p7 (uxe q w6 pos) (ui2 q y1 pos) h4 p1 h7 L4 j6 h3 j9 j7 y2 z4 w8 y4 w0 X8 w7 G5 J3
    ·exact uBx1 (z:=q) (atom180591 q z0) (rate78i6x184381 q duo) (boost77x241211 q duo) (uft q boost0) (payR3017252000 q jetPay) (payR3020519000 q prices) (payR35000200027 q prices) (atom792422 q z0) (atom2 q bad3) (u3s q boostT) (atom4817 q z0) (atom4818 q bad8) (uf5 q r.tn) j6 (ueb q band.cap) j7 (uge q lm) (uiE q gn) (atom7 q bad7) (LF5074 q jetPay) (atom6 q bad6) a17 a65 y6 p6 y9 j0 p7 p5 (uxf q w6 neg) (ui3 q y1 neg) p1 y3 h7 L4 h3 C1 y2 z3 z4 w8 y4 w0 z2 C3 X8 w7
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have J1:=(band.cut64x73 rfl).2
   have j1:=band.triple64x73 rfl
   have y1:=rebate.1.1
   norm_num at y1
   have w6:=rebate.1.2
   norm_num at w6
   have a10:=atom10 q gate.crossFour68
   have a65:=atom65 q j1
   have y6:=udf q b.p15
   have y9:=udr q b.p10
   have j0:=ud8 q r.r0
   have y8:=ueo q b.p11
   have y7:=ueR q b.p17
   have p5:=ueE q r.r6
   have w3:=ume q cut
   have w5:=uph q mn
   have p2:=usm q J1
   have y3:=udW q r.dn
   have h8:=ugu q r.ht
   have y5:=udy q r.un
   have h3:=ug3 q jn
   have z1:=ueb q band.cap
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z7:=ud3 q b.p8
   have y4:=udh q b.n0
   have z2:=udt q b.n3
   have K6:=give95 q duo
   have w7:=uwx q prices
   have J3:=uAUC q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxu (z:=q) (ueE q r.r6) (boost77x241211 q duo) (payR3016306000 q prices) (udY q b.p16) (give38 q prices) (uAy9 q duo) (unh q r.bn) (j4 q fit.range) a10 a65 y6 y9 j0 y8 y7 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) (ugM q bad) y3 h8 y5 h3 z1 y2 z7 y4 z2 K6 w7 J3
   ·exact uBxv (z:=q) (boost77x241211 q duo) (payR3016306000 q prices) (give38 q prices) (uAy9 q duo) (unh q r.bn) z7 (j4 q fit.range) a10 a65 y6 y9 j0 y8 y7 p5 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) (ugM q bad) y3 h8 y5 h3 z1 y2 z3 y4 z2 K6 w7 J3
end ProximityPrize.SubmissionBinaryLower.ucl
