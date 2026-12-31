import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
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
private theorem p1 {x t a i:ℚ} (h:0<=x) (g:1640000<144*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 90000000
private theorem p4 (q:Site74) (h:q.x1+3*(q.x4+q.x5)<=348200):F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem j1 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem uDfa {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 128 d C S74->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 128 d C->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have w3:=band.fine (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have w1:=rebate.1.2
 norm_num at w1
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q w3
 have y5:=udf q b.p15
 have z0:=udr q b.p10
 have p7:=ug9 q b.p12
 have y9:=ueo q b.p11
 have S1:=uwd q b.r2
 have y8:=ueR q b.p17
 have w4:=uiy q b.r0
 have L6:=uoP q b.r1
 have L3:=uiz q b.r3
 have z7:=umS q cut
 have z9:=uoQ q mn
 have j3:=uARr q w1
 have z4:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have z8:=uf5 q (le_refl 0)
 have w6:=ui6 q ht
 have y6:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have p5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have H8:=ujf q b.p13
 have L8:=uhS q b.p13
 have y7:=ueI q band.xx
 have w2:=ueC q b.p14
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z6:=udt q b.n3
 have h9:=give22 q (by simpa only [q,y0] using duo)
 have H4:=give23 q (by simpa only [q,y0] using duo)
 have D7:=give40 q (by simpa only [q,y0] using prices)
 have V0:=uCKB q (by simpa only [q,y0] using spduo)
 have j5:=uAf5 q (by simpa only [q,y0] using prices)
 have J1:=uAAu q (by simpa only [q,y0] using prices)
 have L2:=uAge q (by simpa only [q,y0] using duo)
 have M4:=uATc q geo.tr.2
 have w9:=uqG q geo.tr.1
 have H2:=usA q geo.tr.2
 have S2:=uAvg q band
 have C8:=uCFu q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5M (z:=q) (uf5 q (le_refl 0)) (payR3012894000 q (by simpa only [q,y0] using duo)) a19 a28 y5 z0 y9 y8 z7 z9 j3 (ui4 q y1 pos) (ugS q bad) y3 y6 z1 y2 z5 y7 y4 z6 D7 L2
  ·exact uB5N (z:=q) (uoQ q mn) (uf5 q (le_refl 0)) (payR3012894000 q (by simpa only [q,y0] using duo)) a19 a28 y5 z0 y9 y8 z7 j3 (ui5 q y1 neg) (ugS q bad) z4 y3 y6 z1 y2 z5 y7 y4 z6 D7 L2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5O (z:=q) a18 (uAvb q band) a20 y5 z0 p7 y9 S1 y8 w4 L6 z7 z9 j3 (ui4 q y1 pos) (uf9 q bad) y3 z8 y6 y2 (ubz q pos) z3 p5 y7 y4 w0 h9 H4 S2 w9 H2
  ·exact uB5P (z:=q) (uAvb q band) a18 z5 (BF9050 q band) a20 y5 z0 p7 y9 S1 y8 w4 L6 z7 z9 j3 (ui5 q y1 neg) (uf9 q bad) z4 y3 z8 y6 y2 z3 H8 y7 w2 y4 w0 h9 H4 S2 C8 M4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5Q (z:=q) (payR3012894000 q (by simpa only [q,y0] using duo)) w0 (boost77x173492 q (by simpa only [q,y0] using prices)) z4 (BF9039 q band) (BF9002 q geo.tr.1) w4 z3 (LF5211 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) y8 z8 L2 p5 a28 w9 H2 (BF9028 q band) (BF9017 q gate.crossEven75) a13 (atom34 q bad) y5 z0 y9 z7 z9 j3 (ui4 q y1 pos) y3 w6 y6 z1 y2 (ubz q pos) z5 y7 w2 y4 z6 h9 j5
  ·exact uB5R (z:=q) (payR3012894000 q (by simpa only [q,y0] using duo)) (boost77x173492 q (by simpa only [q,y0] using prices)) (BF9039 q band) (BF9048 q band) w0 (LF5211 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) p7 S1 a28 D7 L2 L8 (LF6259 q (by simpa only [q,y0] using duo)) p5 z4 L3 L6 M4 w9 H2 S2 C8 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9028 q band) (BF9039 q band) (BF9017 q gate.crossEven75) a13 (atom34 q bad) y5 z0 y9 y8 w4 z7 z9 j3 (ui5 q y1 neg) y3 w6 y6 z1 y2 z3 y7 w2 y4 z6 h9 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5S (z:=q) (payR23011326000 q (by simpa only [q,y0] using prices)) (payR3012894000 q (by simpa only [q,y0] using duo)) (ueh q b.n1) (payR4013335000 q (by simpa only [q,y0] using prices)) w2 w4 L6 z3 (uqA q b.hz) (LF6086 q (by simpa only [q,y0] using duo)) (guard77x9640 q gate.nqFour76) (BF9028 q band) (BF9003 q geo.tr.2) p7 p5 H8 (u2A q geo.tr.1) z4 y8 a20 a28 (BF9020 q band) a18 y5 z0 y9 z7 z9 j3 (ui4 q y1 pos) (ugA q bad) y3 z8 y6 z1 y2 (ubz q pos) z5 y7 y4 h9 H4 L2
  ·exact uB5T (z:=q) (uiy q b.r0) (uoQ q mn) (payR23011326000 q (by simpa only [q,y0] using prices)) (payR3012894000 q (by simpa only [q,y0] using duo)) (udY q b.p16) (ueh q b.n1) (payR4013335000 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) (uqA q b.hz) (LF6086 q (by simpa only [q,y0] using duo)) (uCEl q band) a20 a28 w2 (BF9020 q band) a18 y5 z0 y9 y8 z7 j3 (ui5 q y1 neg) (ugA q bad) z4 y3 z8 y6 z1 y2 z5 y7 y4 h9 H4 L2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5U (z:=q) (atom28 q w3) (payR3012894000 q (by simpa only [q,y0] using duo)) (payR4013335000 q (by simpa only [q,y0] using prices)) (uAye q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (uCEg q band) (uCEh q band) (uAeq q band) (uAAm q band) (bandU791349 q band) (split145014 q gate.cross145014) j5 (atom140972 q gate.crossRear9) (atom12 q gate.cross3) z4 w2 S2 (atom11 q gate.crossFour73) a13 y5 z0 y9 y8 z7 z9 j3 (ui4 q y1 pos) (ugL q bad) y3 z8 y6 z1 y2 z5 y7 y4 w0 h9 H4
  ·exact uB5V (z:=q) (atom11130 q gate.crossEven73x77) (uoQ q mn) (uCEh q band) (uAeq q band) (bandU791349 q band) (cut128x792839 q band) (rect79x794504 q band) (uAAm q band) j5 (atom140972 q gate.crossRear9) (atom12 q gate.cross3) w2 S2 (atom11 q gate.crossFour73) a13 y5 z0 y9 y8 z7 j3 (ui5 q y1 neg) (ugL q bad) z4 y3 z8 y6 z1 y2 z5 y7 y4 w0 h9 H4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5W (z:=q) (payR3012894000 q (by simpa only [q,y0] using duo)) (payR4013335000 q (by simpa only [q,y0] using prices)) p7 L6 (boost77x173492 q (by simpa only [q,y0] using prices)) (boost77x241069 q (by simpa only [q,y0] using prices)) w9 (BF18176 q gate.crossEven75x77) z4 p5 w0 (atom11130 q gate.crossEven73x77) H2 (u2A q geo.tr.1) (uCEm q band) (uAve q band) L2 y8 w4 z8 z3 a28 (BF9028 q band) (BF9017 q gate.crossEven75) (atom12 q gate.cross3) (LF5211 q (by simpa only [q,y0] using duo)) a13 y5 z0 y9 z7 z9 j3 (ui4 q y1 pos) (ugK q bad) y3 w6 y6 z1 y2 (ubz q pos) z5 y7 w2 y4 z6 h9 j5
  ·exact uB5X (z:=q) (payR3012894000 q (by simpa only [q,y0] using duo)) (payR4013335000 q (by simpa only [q,y0] using prices)) L6 p5 z5 H4 (boost77x173492 q (by simpa only [q,y0] using prices)) (boost77x241069 q (by simpa only [q,y0] using prices)) (uCGA q band) (uAez q band) M4 (BF18176 q gate.crossEven75x77) p7 S1 L3 H8 L8 (uCEh q band) (uCE8 q band) (uCFj q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (atom11130 q gate.crossEven73x77) L2 z8 w0 z4 a28 (BF9028 q band) (BF9017 q gate.crossEven75) (atom12 q gate.cross3) (LF5211 q (by simpa only [q,y0] using duo)) a13 y5 z0 y9 y8 w4 z7 z9 j3 (ui5 q y1 neg) (ugK q bad) y3 w6 y6 z1 y2 z3 y7 w2 y4 z6 h9 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5Y (z:=q) (boost77x241069 q (by simpa only [q,y0] using prices)) (payR3012894000 q (by simpa only [q,y0] using duo)) (payR4013335000 q (by simpa only [q,y0] using prices)) w4 z4 z3 (boost77x173492 q (by simpa only [q,y0] using prices)) (uCGA q band) p5 (LF5211 q (by simpa only [q,mul_zero,add_zero] using duo)) (LF6259 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom11130 q gate.crossEven73x77) H2 (u2A q geo.tr.1) (uCEm q band) (atom12 q gate.cross3) y8 z8 a28 w2 S2 (BF9017 q gate.crossEven75) a13 y5 z0 y9 z7 z9 j3 (ui4 q y1 pos) (ugJ q bad) y3 w6 y6 z1 y2 (ubz q pos) z5 y7 y4 z6 h9 j5 L2
  ·exact uB5Z (z:=q) (boost77x241069 q (by simpa only [q,y0] using prices)) (payR3012894000 q (by simpa only [q,y0] using duo)) (payR4013335000 q (by simpa only [q,y0] using prices)) (bandU791329 q band) (boost77x173492 q (by simpa only [q,y0] using prices)) w0 (BF9028 q band) (row68950 q band) (BF9039 q band) (BF9048 q band) (LF5211 q (by simpa only [q,mul_zero,add_zero] using duo)) (atom11130 q gate.crossEven73x77) (uCEl q band) (atom12 q gate.cross3) z4 z8 z5 a28 w2 S2 (BF9017 q gate.crossEven75) a13 y5 z0 y9 y8 w4 z7 z9 j3 (ui5 q y1 neg) (ugJ q bad) y3 w6 y6 z1 y2 z3 y7 y4 z6 h9 j5 L2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5a (z:=q) (atom19 q gate.short41b) (payR23011326000 q (by simpa only [q,y0] using prices)) (payR3012894000 q (by simpa only [q,y0] using duo)) (payR4013335000 q (by simpa only [q,y0] using prices)) p7 p5 H8 (uqA q b.hz) w9 (uAAm q band) (BF8048 q band) y8 (atom9 q gate.crossPlus73) h9 (LF6086 q (by simpa only [q,y0] using duo)) z4 a28 (BF9028 q band) a20 y5 z0 y9 z7 z9 j3 (ui4 q y1 pos) (ugC q bad) y3 z8 y6 z1 y2 (ubz q pos) z5 y7 y4 L2
  ·exact uB5b (z:=q) (uoQ q mn) (atom19 q gate.short41b) (payR23011326000 q (by simpa only [q,y0] using prices)) (payR3012894000 q (by simpa only [q,y0] using duo)) (uqA q b.hz) (payR4013335000 q (by simpa only [q,y0] using prices)) (uAFF q band) (uAAm q band) (BF8010 q band) (BF8048 q band) (atom9 q gate.crossPlus73) h9 (LF6086 q (by simpa only [q,y0] using duo)) w2 a28 (BF9028 q band) a20 y5 z0 y9 y8 z7 j3 (ui5 q y1 neg) (ugC q bad) z4 y3 z8 y6 z1 y2 z5 y7 y4 L2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5c (z:=q) (atom11130 q gate.crossEven73x77) (boost77x241069 q (by simpa only [q,y0] using prices)) (atom28 q w3) (ueh q b.n1) (payR4013335000 q (by simpa only [q,y0] using prices)) (uAye q (by simpa only [q,y0] using prices)) a13 y9 y8 w4 z7 z9 j3 (ui4 q y1 pos) (ugE q bad) y3 y6 z1 y2 (ubz q pos) z3 y7 y4 z6 H4 j5 J1 L2
  ·exact uB5d (z:=q) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (boost77x241069 q (by simpa only [q,y0] using prices)) (atom28 q w3) (ueh q b.n1) (payR4013335000 q (by simpa only [q,y0] using prices)) a13 y9 y8 w4 L3 z7 z9 j3 (ui5 q y1 neg) (ugE q bad) y3 y6 z1 y2 z3 L8 y7 y4 z6 H4 j5 J1 L2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBth (z:=q) a19 y5 z0 y9 y8 w4 z7 z9 j3 (ui4 q y1 pos) (ugB q bad) y3 z8 y6 y2 z3 y7 y4 w0 z6 H4
  ·exact uBti (z:=q) a19 y9 y8 w4 L3 z7 z9 j3 (ui5 q y1 neg) (ugB q bad) y3 z8 y6 y2 z3 L8 y7 y4 w0 z6 H4
 ·by_contra! bad
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5e (z:=q) (atom4822 q j0) (atom4823 q j8) (atom4824 q H1) p7 p5 H8 w9 y8 a28 z8 H4 (LF5212 q (by simpa only [q,y0] using spduo)) (j1 q H1 b.n3) a18 a20 y5 z0 y9 z7 z9 j3 (ui4 q y1 pos) (ulDWide q b.n3 j0) y3 w6 y6 z1 y2 (ubz q pos) z5 y7 y4 w0 h9 V0
  ·exact uB5f (z:=q) (uqA q b.hz) L2 (guard77x9640 q gate.nqFour76) (atom4822 q j0) (atom4823 q j8) (atom4824 q H1) z4 (BF9020 q band) a28 z8 H4 (LF5212 q (by simpa only [q,y0] using spduo)) (j1 q H1 b.n3) a18 a20 y5 z0 y9 y8 z7 z9 j3 (ui5 q y1 neg) (ulDWide q b.n3 j0) y3 w6 y6 z1 y2 z5 y7 y4 w0 h9 V0
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5g (z:=q) w0 (ui6 q rfl) a13 y9 y8 w4 z7 z9 j3 (ui4 q y1 pos) (ugj q badL) y3 y6 z1 y2 (ubz q pos) z3 y7 y4 z6 h9 H4 j5 J1
  ·exact uB5h (z:=q) w0 (ui6 q rfl) a13 y9 y8 w4 L3 z7 z9 j3 (ui5 q y1 neg) (ugj q badL) y3 y6 z1 y2 z3 L8 y7 y4 z6 h9 H4 j5 J1
theorem uCYN {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 128 d C S74->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 128 d C->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have w3:=band.fine (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have w1:=rebate.1.2
 norm_num at w1
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a28:=atom28 q w3
 have y5:=udf q b.p15
 have p6:=ue8 q r.r3
 have z0:=udr q b.p10
 have p7:=ug9 q b.p12
 have p0:=ud8 q r.r0
 have p2:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w8:=ueE q r.r6
 have z7:=umS q cut
 have z9:=uoQ q mn
 have j3:=uARr q w1
 have z4:=uej q band.cc
 have y3:=udW q r.dn
 have J0:=ujr q S0
 have z8:=uf5 q r.tn
 have J4:=ugu q r.ht
 have y6:=udy q r.un
 have h0:=ufd q r.ha
 have z1:=ueb q band.cap
 have h3:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have p5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have H8:=ujf q b.p13
 have y7:=ueI q band.xx
 have w2:=ueC q b.p14
 have w7:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z6:=udt q b.n3
 have h9:=give22 q duo
 have H4:=give23 q duo
 have G5:=uAfd q duo
 have M2:=uAwx q duo
 have K9:=uAwz q duo
 have D8:=uAf2 q duo
 have X9:=uAxu q duo
 have X3:=uAxy q duo
 have J1:=uAAu q prices
 have M3:=uAyr q duo
 have L2:=uAge q duo
 have G1:=uAgl q duo
 have X7:=uAFF q band
 have G2:=u0O q band
 have E0:=uAvk q band
 have E1:=uAvl q band
 have w9:=uqG q geo.tr.1
 have G8:=uCEl q band
 have M5:=uCEm q band
 have M6:=uCEn q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvA (z:=q) (ugD78a q mv.dn mv.tn (p1 mv.dn bad)) w9 (BF8048 q band) z0 (uz4 q r.r5) p7 y8 y3 p5 z5 H8 (BF9002 q geo.tr.1) (BF9018 q band) p0 w8 z3 (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) w0 z6 (give13 q prices) a28 z4 w2 (uATx q prices) G8 a10 a19 y5 p6 p2 z7 z9 j3 (ui4 q y1 pos) (ugDOld77 q mv.dn mv.tn (p1 mv.dn bad)) J4 y6 h0 z1 h3 y2 (ubz q pos) y7 y4 h9 H4 J1 L2
  ·exact uBvB (z:=q) (ugD78a q mv.dn mv.tn (p1 mv.dn bad)) (uATx q prices) (uAFF q band) (u0O q band) (BF8010 q band) (BF8048 q band) y3 (uAvb q band) (uAAm q band) (atom11 q gate.crossFour73) w0 z6 (give13 q prices) a28 z4 w2 G8 a10 a19 y5 p6 p0 p2 w8 z7 z9 j3 (ui5 q y1 neg) (ugDOld77 q mv.dn mv.tn (p1 mv.dn bad)) J4 y6 h0 z1 h3 y2 z3 y7 y4 h9 H4 J1 L2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvC (z:=q) a19 y5 z0 y9 y8 z7 z9 j3 (ui4 q y1 pos) (ugb q bad) y3 J0 z1 y2 z5 y7 w7 w0 z6 h9 H4
  ·exact uBvD (z:=q) a19 y5 z0 y9 y8 z7 j3 (ui5 q y1 neg) (ugb q bad) z4 y3 z8 y6 z1 y2 z5 y7 w0 z6 h9 H4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvE (z:=q) (ugu q r.ht) (payR3020586001 q duo) (udY q b.p16) (payR4011833000 q prices) (urv q mv.roof.ldeg) (LF6227 q duo) (LF6228 q duo) (uoP q b.r1) w9 (uiy q b.r0) w9 a19 a28 y5 z0 p7 y9 y8 z7 z9 j3 (ui4 q y1 pos) z4 y3 J0 z8 y6 z1 y2 (ubz q pos) p5 z5 H8 y7 w2 w7 y4 w0 z6 h9 H4 G5 M2 K9 D8 X9 X3 M3 L2 G1 G8 M5 X7 G2 w9 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBvF (z:=q) (ugu q r.ht) (payR3020586001 q duo) (payR4011833000 q prices) (payR4015742000 q prices) p7 (uiy q b.r0) z9 z3 p5 H8 w9 (uAAm q band) L2 (uAFh q prices) z6 (LF6227 q duo) (LF6246 q duo) (LF6228 q duo) (BF9039 q band) (BF9020 q band) J0 w7 G8 a19 a28 y5 z0 y9 y8 z7 j3 (ui5 q y1 neg) z4 y3 z8 y6 z1 y2 z5 y7 w2 y4 w0 h9 H4 G5 K9 D8 X3 G1 E0 E1 M6 G2 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have w3:=band.fine (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have w1:=rebate.1.2
   norm_num at w1
   have a17:=atom17 q z2
   have a28:=atom28 q w3
   have y5:=udf q b.p15
   have p6:=ue8 q r.r3
   have z0:=udr q b.p10
   have p7:=ug9 q b.p12
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have y9:=ueo q b.p11
   have y8:=ueR q b.p17
   have w8:=ueE q r.r6
   have D2:=uk5 q r.r7
   have z7:=umS q cut
   have z9:=uoQ q mn
   have j3:=uARr q w1
   have h6:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have J3:=uiY q bound
   have L7:=uid q gm
   have H7:=uiE q gn
   have L1:=ug3 q jn
   have S9:=umJ q ln
   have h5:=uge q lm
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have p5:=uiN q b.p16
   have z5:=ud3 q b.p8
   have H8:=ujf q b.p13
   have y7:=ueI q band.xx
   have w2:=ueC q b.p14
   have y4:=udh q b.n0
   have w0:=ueh q b.n1
   have z6:=udt q b.n3
   have h9:=give22 q duo
   have H4:=give23 q duo
   have G5:=uAfd q duo
   have M2:=uAwx q duo
   have K9:=uAwz q duo
   have I0:=uCK6 q duo
   have D8:=uAf2 q duo
   have X9:=uAxu q duo
   have X3:=uAxy q duo
   have M3:=uAyr q duo
   have G1:=uAgl q duo
   have w9:=uqG q geo.tr.1
   have M7:=uCEo q band
   have C3:=uCEp q band
   have M8:=uCEq q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvG (z:=q) (atom180627 q z2) (ugu q r.ht) (payR3012894000 q duo) (payR3020586001 q duo) (atom791729 q z2) (atom792422 q z2) (atom792426 q z2) (atom792429 q z2) (atom792431 q z2) (atom180567 q z2) (atom180591 q z2) (atom180607 q z2) (boost77x241077 q duo) (BF9002 q geo.tr.1) (payJC401262 q prices) (BF9018 q band) (BF9020 q band) (BF9039 q band) (BF9055 q band) (BF9057 q band) (BF9003 q geo.tr.2) (BF9039 q band) (uf5 q r.tn) (atom2 q bad3) (uADr q r.r1) (atom4817 q z2) (LF6227 q duo) (LF6228 q duo) (urv q mv.roof.ldeg) (u0O q band) (BF9003 q geo.tr.2) (BF9038 q band) (BF9049 q band) (BF9060 q band) (BF9020 q band) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))<=0;dsimp only [q];linarith only [mv.roof.lq]) (ufd q r.ha) (ufe q r.sn) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) w9 (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a28 y5 p6 z0 p7 p0 p2 y9 y8 w8 D2 z7 z9 j3 (ui4 q y1 pos) h6 z4 y3 J3 L7 H7 L1 S9 h5 y2 (ubz q pos) z3 p5 z5 H8 y7 w2 y4 w0 z6 h9 H4 M2 K9 I0 D8 X9 X3 M3 G1 M7 C3 w9
   ·exact uBvH (z:=q) (atom180627 q z2) (ugu q r.ht) (payR3012894000 q duo) (payR3020586001 q duo) (payR4011833000 q prices) (atom791729 q z2) (atom792429 q z2) (atom792431 q z2) (uADr q r.r1) p7 D2 z9 (ufd q r.ha) (ufe q r.sn) p5 H8 (uAFh q prices) (atom180567 q z2) (boost77x241077 q duo) (payJC401262 q prices) (atom791719 q z2) (atom792422 q z2) (atom792426 q z2) (uCGA q band) (uAez q band) w9 (row68950 q band) (split145014 q gate.cross145014) (atom4818 q bad8) (atom180591 q z2) (atom180607 q z2) (atom2 q bad3) (uAge q duo) (atom6 q bad6) (LF6227 q duo) (LF6228 q duo) (LF6246 q duo) (atom4817 q z2) (uf5 q r.tn) (atom7 q bad7) (uiE q gn) (u0O q band) (BF9039 q band) (BF9057 q band) (BF9055 q band) (BF9020 q band) z6 w8 z3 a28 (uAvk q band) (uCEm q band) C3 (BF8036 q band) (atom3 q bad4) a17 y5 p6 z0 p0 p2 z7 j3 (ui5 q y1 neg) h6 z4 y3 J3 L7 L1 S9 h5 y2 (u6I q neg) z5 y7 w2 y4 w0 h9 H4 G5 K9 I0 D8 X9 X3 G1 M8
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have w1:=rebate.1.2
   norm_num at w1
   have a17:=atom17 q z2
   have a19:=atom19 q gate.short41b
   have y5:=udf q b.p15
   have p6:=ue8 q r.r3
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have w8:=ueE q r.r6
   have z7:=umS q cut
   have j3:=uARr q w1
   have h6:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have S4:=ulq q jt
   have y6:=udy q r.un
   have H7:=uiE q gn
   have h0:=ufd q r.ha
   have z1:=ueb q band.cap
   have h5:=uge q lm
   have h3:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have y7:=ueI q band.xx
   have y4:=udh q b.n0
   have G5:=uAfd q duo
   have D8:=uAf2 q duo
   have L2:=uAge q duo
   have G1:=uAgl q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvI (z:=q) (uoQ q mn) (ugu q r.ht) (payR3012894000 q duo) (payR4011833000 q prices) (payJC435474 q prices) (atom28 q w3) z4 (ujr q S0) (ug5 q rfl) (udt q b.n3) (uAxy q duo) (p4 q fit.range) a17 a19 y5 p6 p0 p2 w8 z7 j3 (ui4 q y1 pos) (ugM q bad) h6 y3 S4 y6 H7 h0 z1 h5 h3 y2 (ubz q pos) z3 y7 y4 G5 D8 L2 G1
   ·exact uBvJ (z:=q) (atom10 q gate.crossFour68) (uoQ q mn) (ugu q r.ht) (payR3012894000 q duo) (payR4011833000 q prices) (atom28 q w3) (uf5 q r.tn) (udt q b.n3) (p4 q fit.range) a17 a19 y5 p6 p0 p2 w8 z7 j3 (ui5 q y1 neg) (ugM q bad) h6 z4 y3 S4 y6 H7 h0 z1 h5 h3 y2 z3 y7 y4 G5 D8 L2 G1
theorem uDfb {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 128 d C S74->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 128 d C->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have w3:=band.fine (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have w1:=rebate.1.2
 norm_num at w1
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q w3
 have y5:=udf q b.p15
 have z0:=udr q b.p10
 have p7:=ug9 q b.p12
 have y9:=ueo q b.p11
 have S1:=uwd q b.r2
 have y8:=ueR q b.p17
 have w4:=uiy q b.r0
 have L6:=uoP q b.r1
 have L3:=uiz q b.r3
 have z7:=umS q cut
 have z9:=uoQ q mn
 have z4:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have z8:=uf5 q (le_refl 0)
 have w6:=ui6 q ht
 have y6:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have p5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have L8:=uhS q b.p13
 have y7:=ueI q band.xx
 have w2:=ueC q b.p14
 have j4:=uuE q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z6:=udt q b.n3
 have h7:=give12 q (by simpa only [q,y0] using duo)
 have H3:=give13 q (by simpa only [q,y0] using prices)
 have D7:=give40 q (by simpa only [q,y0] using prices)
 have S5:=give47 q (by simpa only [q,y0] using prices)
 have D0:=give81 q (by simpa only [q,y0] using duo) rfl (by norm_num [q])
 have U8:=uCJr q (by simpa only [q,y0] using spduo)
 have j5:=uAf5 q (by simpa only [q,y0] using prices)
 have J6:=uATx q (by simpa only [q,y0] using prices)
 have J7:=uAye q (by simpa only [q,y0] using prices)
 have Q6:=uCLx q (by simpa only [q,y0] using prices)
 have G0:=uCL3 q (by simpa only [q,y0] using prices)
 have L9:=uAgZ q (by simpa only [q,y0] using prices)
 have D3:=uml q geo.tr.1
 have H2:=usA q geo.tr.2
 have D5:=uAer q band
 have H0:=uAAm q band
 have Q1:=uAet q band
 have C5:=uAvc q band
 have C7:=uvs q geo.tr.1
 have F6:=uAve q band
 have F7:=uCFv q band
 have F8:=uCFw q band
 have K3:=uCFx q band
 have F9:=uCFy q band
 have C9:=uCFz q band
 have U0:=uCF0 q band
 have U1:=uCF1 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5i (z:=q) (payR23011326000 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (ueI q band.xx) a19 a28 y5 z0 y9 y8 z7 z9 (ui4 q y1 pos) (ugS q bad) y3 y6 z1 y2 z5 y4 z6 h7 D7
  ·exact uB5j (z:=q) (payR23011326000 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (ueI q band.xx) a19 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugS q bad) y3 y6 z1 y2 z3 y4 z6 h7 D7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5k (z:=q) (uwd q b.r2) (uiy q b.r0) (payR23011326000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (udY q b.p16) (payR4013335000 q (by simpa only [q,y0] using prices)) y5 p7 y9 z5 (ujf q b.p13) w2 (uqA q b.hz) (guard77x9642 q gate.cross22) (uCEl q band) (BF8004 q geo.tr.2) (row68950 q band) a18 K3 C9 (BF9020 q band) a20 a28 z0 y8 z7 z9 (ui4 q y1 pos) (uf9 q bad) z4 y3 z8 w6 y6 y2 (ubz q pos) p5 y7 y4 w0 h7 H3 S5 J7 Q6 G0 L9 F7 F8 H0 Q1 K3 C7 H2
  ·exact uB5l (z:=q) (payR23011326000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (payR4013335000 q (by simpa only [q,y0] using prices)) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9057 q band) (row68950 q band) a18 S5 (BF9048 q band) (BF9055 q band) (BF9050 q band) (BF9020 q band) a20 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (uf9 q bad) z4 y3 z8 w6 y6 y2 z3 y7 w2 y4 w0 H3 J7 Q6 G0 L9 F9 C9 F6 Q1 D5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5m (z:=q) (atom11130 q gate.crossEven73x77) (boost77x241069 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (payR4013335000 q (by simpa only [q,y0] using prices)) (LF6242 q (by simpa only [q,y0] using duo)) (atom12 q gate.cross3) y8 a28 z8 (BF9017 q gate.crossEven75) a13 (atom34 q bad) y5 z0 y9 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) y3 w6 y6 y2 (ubz q pos) z5 y7 w2 j4 y4 z6 h7 D0 j5
  ·exact uB5n (z:=q) (atom11130 q gate.crossEven73x77) (boost77x241069 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (payR4013335000 q (by simpa only [q,y0] using prices)) z4 (LF6242 q (by simpa only [q,y0] using duo)) (atom12 q gate.cross3) a28 z8 (BF9017 q gate.crossEven75) a13 (atom34 q bad) y5 z0 y9 y8 w4 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) y3 w6 y6 y2 z3 y7 w2 j4 y4 z6 h7 D0 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5o (z:=q) (payR23011326000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (payR4013335000 q (by simpa only [q,y0] using prices)) w2 (BF8048 q band) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9018 q band) z4 (u0O q band) (u2A q geo.tr.1) a18 a20 a28 y5 z0 p7 y9 S1 y8 w4 L6 z7 z9 (ui4 q y1 pos) (ugA q bad) y3 z8 y6 y2 (ubz q pos) z3 p5 z5 y7 y4 h7 H3 S5 J7 Q6 G0 L9 C5 H0 D3 H2
  ·exact uB5p (z:=q) (payR23011326000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (ueh q b.n1) (payR4013335000 q (by simpa only [q,y0] using prices)) w6 (boost77x241070 q (by simpa only [q,y0] using prices)) (uAez q band) (uAFF q band) (uAvb q band) (BF8010 q band) (BF8011 q band) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9018 q band) (BF9020 q band) (BF9048 q band) (u0O q band) a18 a20 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugA q bad) z4 y3 z8 y6 y2 z3 y7 w2 y4 h7 H3 S5 J7 Q6 G0 L9 C5 H0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5q (z:=q) (uwd q b.r2) (uoP q b.r1) (give12 q (by simpa only [q,y0] using duo)) (payR4013335000 q (by simpa only [q,y0] using prices)) p7 (ujf q b.p13) w2 D3 (uCGA q band) (BF8010 q band) (atom140972 q gate.crossRear9) w4 z3 p5 S5 (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (u0O q band) H2 (u2A q geo.tr.1) (uAvb q band) Q1 j5 H0 (atom12 q gate.cross3) y8 y4 w0 G0 a13 z8 z4 a28 (BF8039 q band) (atom11 q gate.crossFour73) y5 z0 y9 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) (ugL q bad) y3 w6 y6 z1 y2 (ubz q pos) z5 y7 j4 H3 D0 J7 Q6 L9
  ·exact uB5r (z:=q) (give12 q (by simpa only [q,y0] using duo)) (payR4013335000 q (by simpa only [q,y0] using prices)) (uATx q (by simpa only [q,y0] using prices)) (uCGA q band) (BF8010 q band) (BF8011 q band) (BF8048 q band) (BF9039 q band) (span128x77 q band) (row68950 q band) (split145014 q gate.cross145014) (atom140972 q gate.crossRear9) w2 S5 (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (u0O q band) (uAvb q band) Q1 j5 H0 (atom12 q gate.cross3) y4 w0 G0 a13 z8 z4 a28 (BF8039 q band) (atom11 q gate.crossFour73) y5 z0 y9 y8 w4 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) (ugL q bad) y3 w6 y6 z1 y2 z3 y7 j4 H3 D0 J7 Q6 L9
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5s (z:=q) (ueh q b.n1) (payR4013335000 q (by simpa only [q,y0] using prices)) a28 z4 (BF8048 q band) (atom11130 q gate.crossEven73x77) z1 (LF6242 q (by simpa only [q,y0] using duo)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a13 y5 z0 y9 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) (ugK q bad) y3 w6 y6 y2 (ubz q pos) z5 y7 w2 j4 y4 z6 h7 D0 j5
  ·exact uB5t (z:=q) (boost77x173492 q (by simpa only [q,y0] using prices)) (boost77x241069 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (payR4013335000 q (by simpa only [q,y0] using prices)) a28 w0 H3 (uCEl q band) (atom11130 q gate.crossEven73x77) z4 z1 (LF6242 q (by simpa only [q,y0] using duo)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a13 y5 z0 y9 y8 w4 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) (ugK q bad) y3 w6 y6 y2 z3 y7 w2 j4 y4 z6 h7 D0 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5u (z:=q) (ueR q b.p17) (uiy q b.r0) (boost77x241069 q (by simpa only [q,y0] using prices)) (atom28 q w3) (uf5 q (le_refl 0)) (ueb q band.cap) (udY q b.p16) (payR4013335000 q (by simpa only [q,y0] using prices)) (uCEh q band) (boost77x173492 q (by simpa only [q,y0] using prices)) (LF6242 q (by simpa only [q,y0] using duo)) (atom11130 q gate.crossEven73x77) a13 y5 z0 y9 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) (ugJ q bad) y3 w6 y6 y2 (ubz q pos) z5 y7 w2 j4 y4 z6 h7 D0 j5
  ·exact uB5v (z:=q) (boost77x241069 q (by simpa only [q,y0] using prices)) (atom28 q w3) (uf5 q (le_refl 0)) (ueb q band.cap) (payR4013335000 q (by simpa only [q,y0] using prices)) (uCEh q band) z4 (boost77x173492 q (by simpa only [q,y0] using prices)) (LF6242 q (by simpa only [q,y0] using duo)) (atom11130 q gate.crossEven73x77) a13 y5 z0 y9 y8 w4 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) (ugJ q bad) y3 w6 y6 y2 z3 y7 w2 j4 y4 z6 h7 D0 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5w (z:=q) (atom19 q gate.short41b) (payR23011326000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (payR4013335000 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) (ujf q b.p13) (uqA q b.hz) (u0O q band) (BF8048 q band) z4 w2 K3 a18 a20 a28 y5 z0 p7 y9 S1 y8 w4 L6 z7 z9 (ui4 q y1 pos) (ugC q bad) y3 z8 y6 y2 (ubz q pos) z3 p5 z5 y7 y4 h7 H3 J7 G0 L9 U0 H0 D3 H2
  ·exact uB5x (z:=q) (atom19 q gate.short41b) (payR23011326000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (udt q b.n3) (payR4013335000 q (by simpa only [q,y0] using prices)) (bandU791354 q band) (boost77x241070 q (by simpa only [q,y0] using prices)) (uAFF q band) (u0O q band) (BF8048 q band) (BF208008 q band) z4 w2 D5 a18 a20 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugC q bad) y3 z8 y6 y2 z3 y7 y4 h7 H3 J7 G0 L9 U1 H0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB5y (z:=q) (atom11130 q gate.crossEven73x77) (payR23011326000 q (by simpa only [q,y0] using prices)) (payR4013335000 q (by simpa only [q,y0] using prices)) a13 a28 y9 y8 w4 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) (ugE q bad) y3 y6 y2 (ubz q pos) z3 y7 j4 y4 w0 D0 J6 J7 L9
  ·exact uB5z (z:=q) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (boost77x241069 q (by simpa only [q,y0] using prices)) (payR4013335000 q (by simpa only [q,y0] using prices)) a13 a28 y9 y8 w4 L3 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) (ugE q bad) y3 y6 y2 z3 L8 y7 j4 y4 w0 D0 J6 J7 L9
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtj (z:=q) a19 a28 y5 z0 y9 y8 w4 z7 z9 (ui4 q y1 pos) (ugB q bad) y3 z8 y6 y2 z3 y7 z6 h7 H3 J6
  ·exact uBtk (z:=q) a19 a28 y9 y8 w4 L3 z7 z9 (ui5 q y1 neg) (ugB q bad) y3 z8 y6 y2 z3 L8 y7 z6 h7 H3 J6
 ·by_contra! bad
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB50 (z:=q) z8 (atom4822 q j0) (atom4823 q j8) (atom4824 q H1) y8 p5 D3 H2 H0 z1 L9 (LF5212 q (by simpa only [q,y0] using spduo)) (j1 q H1 b.n3) a18 a20 a28 y5 z0 y9 z7 z9 (ui4 q y1 pos) (ulDWide q b.n3 j0) y3 w6 y6 y2 (ubz q pos) z5 y7 y4 w0 U8 J7
  ·exact uB51 (z:=q) (atom4822 q j0) (atom4823 q j8) (atom4824 q H1) z8 H3 z4 (BF9048 q band) z1 L9 (LF5212 q (by simpa only [q,y0] using spduo)) (j1 q H1 b.n3) a18 a20 a28 y5 z0 y9 y8 z7 z9 (ui5 q y1 neg) (ulDWide q b.n3 j0) y3 w6 y6 y2 z5 y7 y4 w0 U8 J7
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB52 (z:=q) (atom140972 q gate.crossRear9) (payR23011326000 q (by simpa only [q,y0] using prices)) (ud3 q b.p8) (payR4013335000 q (by simpa only [q,y0] using prices)) y5 z0 J7 (ui6 q rfl) a13 a28 y9 y8 w4 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) (ugj q badL) y3 y6 y2 (ubz q pos) z3 y7 j4 y4 w0 D0 j5 J6 L9
  ·exact uB53 (z:=q) (payR23011326000 q (by simpa only [q,y0] using prices)) (payR4013335000 q (by simpa only [q,y0] using prices)) p7 (atom140972 q gate.crossRear9) C7 (atom12 q gate.cross3) J7 (ui6 q rfl) a13 a28 y9 y8 w4 L3 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) (ugj q badL) y3 y6 y2 z3 L8 y7 j4 y4 w0 D0 j5 J6 L9
theorem uCYO {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 {heavy:ℚ} (hHeavy:0<=heavy) (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rich80:(∀ (d:Line53) (c79:ℤ),ub79 .g 128 d c79->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+c79*heavy))
 (rebate:ujI 128 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 128 d C S74->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 128 d C->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price80 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost heavy:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have env:(x 15-2*x 19)<512\/512<(x 15-2*x 19)\/joint<=64:=by
  rcases lt_trichotomy (x 15-2*x 19) 512 with h|h|h
  ·exact .inl h
  ·exact .inr (.inr ((band.envelope128 rfl).1 h))
  ·exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have w3:=band.fine (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have w1:=rebate.1.2
 norm_num at w1
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q w3
 have K4:=urv q r.r2
 have y5:=udf q b.p15
 have p6:=ue8 q r.r3
 have z0:=udr q b.p10
 have p7:=ug9 q b.p12
 have p0:=ud8 q r.r0
 have p2:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w8:=ueE q r.r6
 have D2:=uk5 q r.r7
 have z7:=umS q cut
 have z9:=uoQ q mn
 have M1:=ury q ri
 have z4:=uej q band.cc
 have y3:=udW q r.dn
 have J0:=ujr q S0
 have z8:=uf5 q r.tn
 have J4:=ugu q r.ht
 have y6:=udy q r.un
 have S8:=ujs q r.ixn
 have h0:=ufd q r.ha
 have z1:=ueb q band.cap
 have h3:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have p5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have H8:=ujf q b.p13
 have y7:=ueI q band.xx
 have w2:=ueC q b.p14
 have w7:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z6:=udt q b.n3
 have h7:=give12 q duo
 have H3:=give13 q prices
 have S5:=give47 q prices
 have V2:=uCKl q duo
 have J6:=uATx q prices
 have X4:=uAx1 q duo
 have G7:=uAgF q duo
 have J7:=uAye q prices
 have J1:=uAAu q prices
 have S7:=uAFh q prices
 have D3:=uml q geo.tr.1
 have X7:=uAFF q band
 have G2:=u0O q band
 have C0:=uww q geo.tr.2
 have Q7:=uAep q band
 have C2:=uATZ q geo.tr.1
 have Q9:=uAvR q band
 have K0:=uCEr q band
 have M9:=uCEs q band
 have N0:=uCEt q band
 have C4:=uCEu q env
 have K1:=uAeq q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvK (z:=q) (uz4 q r.r5) (ueR q b.p17) (ugD78a q mv.dn mv.tn (p1 mv.dn bad)) (ugD144 q bad) (udW q r.dn) (uf5 q r.tn) (uiN q b.p16) (ujf q b.p13) (uqA q b.hz) (payR35000400001 q duo) (atom6800006 q gate.new6800006) (atom6800010 q gate.new6800010) (atom6800015 q gate.new6800015) (atom6800016 q gate.new6800016) (uqG q geo.tr.1) (uws q geo.tr.1) (usA q geo.tr.2) (uCFB q geo.tr.2) (uml q geo.tr.1) (u4T q geo.tr.1) (uCGA q band) (BF8010 q band) (BF9018 q band) p0 w8 z3 (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) w0 z6 H3 a28 (uAgZ q prices) z4 w2 K0 a9 a10 a19 y5 p6 p2 z7 z9 (ui4 q y1 pos) (ugDOld77 q mv.dn mv.tn (p1 mv.dn bad)) J4 y6 h0 z1 h3 y2 (ubz q pos) y7 y4 h7 J6 J1
  ·exact uBvL (z:=q) (ugD78a q mv.dn mv.tn (p1 mv.dn bad)) (ugD144 q bad) (udW q r.dn) (ujr q S0) (uf5 q r.tn) (ug5 q rfl) (uqA q b.hz) (payR35000400001 q duo) (atom6800004 q gate.new6800004) (atom6800006 q gate.new6800006) (atom6800011 q gate.new6800011) (atom6800012 q gate.new6800012) (atom6800015 q gate.new6800015) (atom6800016 q gate.new6800016) (boost77x241122 q prices) (uCGA q band) (uAvb q band) (BF8010 q band) (BF8011 q band) (BF8048 q band) (span128x77 q band) (BF9018 q band) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) w0 z6 H3 a28 (uAgZ q prices) z4 w2 K0 a9 a10 a19 y5 p6 p0 p2 w8 z7 z9 (ui5 q y1 neg) (ugDOld77 q mv.dn mv.tn (p1 mv.dn bad)) J4 y6 h0 z1 h3 y2 z3 y7 y4 h7 J6 J1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvM (z:=q) a19 a28 y5 z0 y9 y8 z7 z9 (ui4 q y1 pos) (ugb q bad) y3 J0 z8 z1 y2 z5 w7 w0 z6 H3
  ·exact uBvN (z:=q) a19 a28 y5 z0 y9 y8 w8 z7 z9 (ui5 q y1 neg) (ugb q bad) y3 J0 z8 S8 z1 y2 z3 w7 w0 z6 H3
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvO (z:=q) (payR23011326000 q prices) (boost77x241121 q prices) (payR3015650000 q prices) (payR35000000011 q prices) (payR35000000012 q duo) (payR35000400012 q prices) (payR35000400032 q duo) (payR4011833000 q prices) (payR4015742000 q prices) (bandU791349 q band) (rect79x794504 q band) (uwd q b.r2) (boost77x20603 q duo) (boost77x151234 q duo) (boost77x153823 q duo) (boost77x161408 q duo) (boost77x161494 q duo) (boost77x241197 q duo) (atom790115 q bad.1) (BF8010 q band) (boost77x28542 q duo) (boost77x29010 q duo) (LF6037 q duo) C0 C2 (BF9003 q geo.tr.2) (BF9039 q band) (BF9057 q band) (BF9020 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl (LF6172 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d=>exact(Or.inr (Or.inl (LF6036 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr (LF6173 q J75 jf75 jp75)))) (u3s q boostT) (uoP q b.r1) (uCL3 q prices) (uiy q b.r0) z3 w2 C4 (BF8004 q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF5179j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5180j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5181j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5182j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF5183j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5184j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5185j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(LF5186j q J75 jf75 jp75),(LF5187j q J75 jf75 jp75)⟩))) a19 a20 a28 K4 y5 z0 p7 y9 y8 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) M1 z4 y3 J0 z8 y6 z1 y2 (ubz q pos) p5 z5 H8 y7 w7 y4 w0 z6 h7 H3 S5 V2 J6 X4 G7 J7 S7 Q9 K0 Q7 G2 D3 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBvP (z:=q) (uiz q b.r3) (payR23011326000 q prices) (boost77x241121 q prices) (payR3015650000 q prices) (payR3018687000 q duo) (uhS q b.p13) (payR35000000012 q duo) (payR35000400012 q prices) (payR35000400032 q duo) (payR4011833000 q prices) (payR4015742000 q prices) (bandU791339 q band) (uwd q b.r2) (boost77x151234 q duo) (boost77x161494 q duo) (boost77x241070 q prices) (boost77x241197 q duo) (atom790117 q mv.bn geo.degrees.n0 geo.degrees.n1 geo.degrees.n3 bad) (BF208008 q band) (bandU791354 q band) (BF9020 q band) (BF9050 q band) (boost77x161408 q duo) (boost77x20603 q duo) (boost77x28542 q duo) (boost77x29010 q duo) (u2A q geo.tr.1) (uAvb q band) (LF6037 q duo) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl (LF6172 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d=>exact(Or.inr (Or.inl (LF6036 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr (LF6173 q J75 jf75 jp75)))) (u3s q boostT) z5 (uiy q b.r0) (uCL3 q prices) (uCLx q prices) D3 G2 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF5179j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5180j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5181j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5182j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF5183j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5184j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5185j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(LF5186j q J75 jf75 jp75),(LF5187j q J75 jf75 jp75)⟩))) a19 a28 y5 z0 p7 y9 y8 w8 D2 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) z4 y3 J0 z8 y6 S8 z1 y2 z3 p5 y7 w2 w7 y4 w0 z6 h7 H3 S5 V2 J6 X4 G7 J7 S7 M9 N0 C4 X7 K1 C2 C0 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have z2:-345994028000+1100000*x 1+20000*(back+boost)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,workRich80 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·obtain⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have Q2:=c128 rfl
    have E3:JB+2*cash<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
    have G3:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have G4:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have w3:=band.fine (by decide)
    have y1:=rebate.1.1
    norm_num at y1
    have w1:=rebate.1.2
    norm_num at w1
    have a17:=atom17 q z2
    have a28:=atom28 q w3
    have K4:=urv q r.r2
    have y5:=udf q b.p15
    have p6:=ue8 q r.r3
    have M0:=uz4 q r.r5
    have p7:=ug9 q b.p12
    have p0:=ud8 q r.r0
    have p2:=uen q r.r4
    have y8:=ueR q b.p17
    have w8:=ueE q r.r6
    have K5:=uApQ q cashmin
    have z7:=umS q cut
    have z9:=uoQ q mn
    have M1:=ury q ri
    have U6:=uApT q E3
    have h6:=uft q boost0
    have K6:=u3s q boostT
    have U7:=uBUC q cashlo
    have z4:=uej q band.cc
    have y3:=udW q r.dn
    have J3:=uiY q bound
    have L7:=uid q gm
    have H7:=uiE q gn
    have h0:=ufd q r.ha
    have L1:=ug3 q jn
    have S9:=umJ q ln
    have h5:=uge q lm
    have h3:=ufe q r.sn
    have y2:=udX q b.p9
    have z3:=udY q b.p16
    have p5:=uiN q b.p16
    have z5:=ud3 q b.p8
    have H8:=ujf q b.p13
    have y7:=ueI q band.xx
    have w2:=ueC q b.p14
    have y4:=udh q b.n0
    have w0:=ueh q b.n1
    have z6:=udt q b.n3
    have h7:=give12 q duo
    have H3:=give13 q prices
    have V4:=uCKp q jetPay
    have V6:=uCKw q jetPay
    have V7:=uCKx q jetPay
    have V8:=uCK0 q jetPay
    have X4:=uAx1 q duo
    have G7:=uAgF q duo
    have L9:=uAgZ q prices
    have S7:=uAFh q prices
    have w9:=uqG q geo.tr.1
    have G9:=uAvS q band
    have D5:=uAer q band
    have Q0:=uAvT q Q2
    have N5:=uCEz q band
    have N6:=uCE0 q band
    have N7:=uCE1 q
    have N8:=uCE2 q Q2
    have N9:=uCE3 q band
    have F0:=uCE4 q band
    by_contra! bad
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBvU (z:=q) (payR23011326000 q prices) (payR3015650000 q prices) (payR3015702001 q jetPay) (payR3018615001 q jetPay) (payR3018645001 q jetPay) (payR3018687000 q duo) (payR3018687001 q jetPay) (payR35000000011 q prices) (payR35000000012 q duo) (payR35000000013 q jetPay) (payR37000000070 q rich80) (payR37000000083 q rich80) (payR4011833000 q prices) (payR4015742000 q prices) (payR41000000077 q jetPay) (payR41000000079 q jetPay) (atom5900003 q bad4) (atom5900231 q fail80) (atom792426 q z2) (rect79x794504 q band) w8 z3 (boost77x153243 q duo) (boost77x155479 q jetPay) (boost77x160714 q jetPay) (lift78x231962 q jetPay) (boost77x241070 q prices) (boost77x241121 q prices) (boost77x241197 q duo) (boost77x241215 q jetPay) (atom792429 q z2) (atom792431 q z2) (uCEf q band) (row68950 q band) (gridBand791120 q band) (bandU791334 q band) (bandU791339 q band) (bandU791349 q band) (bandU791354 q band) (cut128x792839 q band) (rect79x793404 q band) (lift78x191214 q jetPay) (lift78x192214 q jetPay) (boost77x152936 q duo) (boost77x153823 q duo) (boost77x157390 q duo) (atom180591 q z2) (atom180607 q z2) (atom180627 q z2) (uk5 q r.r7) U7 (BF9002 q geo.tr.1) a28 (uf5 q r.tn) (boost77x20603 q duo) (boost77x20608 q duo) (boost77x20613 q jetPay) (boost77x20615 q jetPay) (boost77x28542 q duo) (boost77x29018 q jetPay) (boost77x29112 q jetPay) (boost77x161408 q duo) (boost77x161494 q duo) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8010 q band) (BF8037 q band) (LF6175i q jetPay) (LF6037 q duo) (atom4817 q z2) (atom4818 q bad8) w9 (uATZ q geo.tr.1) (uCEu q env) (BF9003 q geo.tr.2) (BF9058 q band) (BF9039 q band) (LF5222 q jetPay) (LF5223 q jetPay) (udr q b.p10) w9 (uATZ q geo.tr.1) (BF8004 q geo.tr.2) (BF8048 q band) (atom2 q bad3) (atom3 q (by dsimp only[q];linarith only[bad4,hHeavy])) (atom6 q bad6) (atom7 q bad7) a17 K4 y5 p6 M0 p7 p0 p2 y8 K5 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) M1 U6 h6 K6 (uAZp q G4 pos) (uAZq q G3 pos) z4 y3 J3 L7 H7 h0 L1 S9 h5 h3 y2 (ubz q pos) p5 z5 H8 y7 w2 y4 w0 z6 h7 H3 V4 V6 V7 V8 X4 G7 L9 S7 N5 N6 G9 D5 N7 w9 N8
    ·exact uBvV (z:=q) (payR23011326000 q prices) (payR3015650000 q prices) (payR3015702001 q jetPay) (payR3018615001 q jetPay) (payR3018645001 q jetPay) (payR3018687000 q duo) (payR3018687001 q jetPay) (ueC q b.p14) (payR35000000011 q prices) (payR35000000012 q duo) (payR35000000013 q jetPay) (payR37000000070 q rich80) (payR37000000083 q rich80) (payR4011833000 q prices) (payR4015742000 q prices) (payR41000000077 q jetPay) (payR41000000079 q jetPay) (atom5900003 q bad4) (atom5900231 q fail80) (gridY80 q band) (shapeU791744 q band) (cut128x792829 q band) (atom1 q bad1) (atom13 q gate.crossEven73) (uADq q r.hb) (ueo q b.p11) (uwd q b.r2) (uiy q b.r0) (uoP q b.r1) (uiz q b.r3) (udy q r.un) (ujs q r.ixn) (uqA q b.hz) V4 (boost77x153823 q duo) (boost77x157390 q duo) (lift78x191214 q jetPay) (lift78x192214 q jetPay) (boost77x241069 q prices) (boost77x241070 q prices) (boost77x241120 q prices) (boost77x241121 q prices) (boost77x241125 q prices) (boost77x241128 q prices) (boost77x241197 q duo) (boost77x241215 q jetPay) (boost77x241237 q prices) (boost77x241239 q prices) (atom791729 q z2) (atom792419 q z2) (atom792422 q z2) (atom792426 q z2) (atom792429 q z2) (atom792431 q z2) (BF9057 q band) (span128x77 q band) (bandU791329 q band) (bandU791334 q band) (bandU791339 q band) (bandU791349 q band) (bandU791354 q band) (zero792159 q band) (cut128x792629 q band) (cut128x792839 q band) (rect79x793404 q band) (hasse794304 q (rebate.2.2 rfl) neg) (rect79x794504 q band) (deep794564 q (rebate.2.1.2 rfl rfl neg)) (lift78x231961 q jetPay) (lift78x231962 q jetPay) (uADr q r.r1) H8 (boost77x161408 q duo) (boost77x161494 q duo) (atom180591 q z2) (atom180607 q z2) (atom180627 q z2) y8 p5 (uhS q b.p13) (boost77x20603 q duo) (boost77x20608 q duo) (boost77x20613 q jetPay) (boost77x20615 q jetPay) (boost77x28542 q duo) (boost77x29018 q jetPay) (boost77x29112 q jetPay) (boost77x155479 q jetPay) (boost77x160714 q jetPay) (uAAn q geo.tr.2) (u2A q geo.tr.1) (uAeu q geo.tr.1) (uAve q band) (BF8010 q band) (BF8020 q mv.roof.sh) (BF9039 q band) (atom4817 q z2) (atom4818 q bad8) (udr q b.p10) (umJ q ln) (LF6037 q duo) (LF6175i q jetPay) (uf5 q r.tn) w0 z5 (LF5223 q jetPay) (LF5222 q jetPay) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) z6 (uATx q prices) (uCEu q env) G9 (BF8048 q band) (atom2 q bad3) (atom3 q (by dsimp only[q];linarith only[bad4,hHeavy])) (atom6 q bad6) (atom7 q bad7) a17 a28 y5 p6 p0 p2 w8 K5 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) U6 h6 K6 U7 (uBUD q G4 neg) (uApU q G3 neg) z4 y3 J3 L7 H7 h0 L1 h5 h3 y2 z3 y7 y4 h7 H3 V6 V7 V8 X4 G7 L9 S7 N9 F0 Q0
   | d =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have Q2:=c128 rfl
    have E2:JB+cash<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    have G3:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have G4:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have w3:=band.fine (by decide)
    have y1:=rebate.1.1
    norm_num at y1
    have w1:=rebate.1.2
    norm_num at w1
    have a17:=atom17 q z2
    have a28:=atom28 q w3
    have K4:=urv q r.r2
    have y5:=udf q b.p15
    have p6:=ue8 q r.r3
    have z0:=udr q b.p10
    have M0:=uz4 q r.r5
    have p7:=ug9 q b.p12
    have p0:=ud8 q r.r0
    have p2:=uen q r.r4
    have y8:=ueR q b.p17
    have w8:=ueE q r.r6
    have D2:=uk5 q r.r7
    have K5:=uApQ q cashmin
    have z7:=umS q cut
    have z9:=uoQ q mn
    have U5:=uApS q E2
    have K6:=u3s q boostT
    have z4:=uej q band.cc
    have y3:=udW q r.dn
    have J3:=uiY q bound
    have L7:=uid q gm
    have H7:=uiE q gn
    have h0:=ufd q r.ha
    have L1:=ug3 q jn
    have S9:=umJ q ln
    have h5:=uge q lm
    have h3:=ufe q r.sn
    have y2:=udX q b.p9
    have z3:=udY q b.p16
    have p5:=uiN q b.p16
    have z5:=ud3 q b.p8
    have H8:=ujf q b.p13
    have y7:=ueI q band.xx
    have w2:=ueC q b.p14
    have z6:=udt q b.n3
    have h7:=give12 q duo
    have V3:=uCKm q jetPay
    have I6:=uCKo q jetPay
    have V9:=uCK4 q jetPay
    have J6:=uATx q prices
    have S7:=uAFh q prices
    have w9:=uqG q geo.tr.1
    have N1:=uCEv q band
    have N2:=uCEw q band
    have G9:=uAvS q band
    have D5:=uAer q band
    have Q0:=uAvT q Q2
    have N3:=uCEx q band
    have N4:=uCEy q band
    by_contra! bad
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBvS (z:=q) (payR23011326000 q prices) (payR3011866001 q jetPay) (payR3015650000 q prices) (payR3018687000 q duo) (payR37000000070 q rich80) (payR4011833000 q prices) (payR4011833006 q jetPay) (payR4015703001 q jetPay) (payR4015742000 q prices) (atom5900003 q bad4) (atom5900231 q fail80) (atom792422 q z2) (boost77x20598 q jetPay) (boost77x20599 q jetPay) (boost77x241121 q prices) (boost77x241197 q duo) (atom791729 q z2) (atom792426 q z2) (atom792429 q z2) (atom792431 q z2) (bandU791349 q band) (bandU791354 q band) (boost77x151234 q duo) (boost77x153823 q duo) (boost77x161494 q duo) (atom180627 q z2) (lift78x181213 q jetPay) (lift78x187213 q jetPay) (atom180591 q z2) (atom180607 q z2) (boost77x161408 q duo) (BF9002 q geo.tr.1) (boost77x20608 q duo) (boost77x28542 q duo) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8037 q band) (uft q boost0) (LF6036i q jetPay) (LF6037 q duo) (atom4817 q z2) (atom4818 q bad8) (LF6038i q jetPay) (uml q geo.tr.1) w9 (uATZ q geo.tr.1) (uCEu q env) (BF9003 q geo.tr.2) (BF9039 q band) (BF9020 q band) (udh q b.n0) (ueh q b.n1) (LF5183 q jetPay) (LF5185 q jetPay) (LF5188 q jetPay) (give13 q prices) (uf5 q r.tn) J6 (LF5184 q jetPay) w8 w9 (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom3 q (by dsimp only[q];linarith only[bad4,hHeavy])) (atom6 q bad6) (atom7 q bad7) a17 a28 K4 y5 p6 z0 M0 p7 p0 p2 y8 D2 K5 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) U5 K6 (uAZp q G4 pos) (uAZq q G3 pos) z4 y3 J3 L7 H7 h0 L1 S9 h5 h3 y2 (ubz q pos) z3 p5 z5 H8 y7 w2 z6 h7 V3 I6 V9 S7 N1 N2 G9 D5 w9 Q0
    ·exact uBvT (z:=q) (payR23011326000 q prices) (payR3011866001 q jetPay) (payR3015650000 q prices) (payR3018687000 q duo) (payR37000000070 q rich80) (payR4011833000 q prices) (payR4011833006 q jetPay) (payR4015703001 q jetPay) (payR4015742000 q prices) (atom5900003 q bad4) (atom5900231 q fail80) (ueo q b.p11) D2 (uBUD q G4 neg) (uApU q G3 neg) (ujs q r.ixn) (atom4820 q bad10) (atom180567 q z2) (boost77x241121 q prices) (boost77x241197 q duo) (atom791719 q z2) (atom791729 q z2) (atom792419 q z2) (atom792422 q z2) (atom792426 q z2) (atom792429 q z2) (atom792431 q z2) (span128x77 q band) (bandU791339 q band) (bandU791349 q band) (bandU791354 q band) (zero792159 q band) (cut128x792629 q band) (cut128x792829 q band) (cut128x792839 q band) (uiy q b.r0) z5 (atom180591 q z2) (atom180607 q z2) (atom180627 q z2) (lift78x181213 q jetPay) (lift78x187213 q jetPay) y8 (uiz q b.r3) z9 (uft q boost0) (uhS q b.p13) (boost77x20598 q jetPay) (boost77x20599 q jetPay) (boost77x20608 q duo) (boost77x28542 q duo) (boost77x151234 q duo) (boost77x152936 q duo) (boost77x153243 q duo) (boost77x153823 q duo) (boost77x157390 q duo) (boost77x161408 q duo) (boost77x161494 q duo) (u0O q band) (uAAn q geo.tr.2) Q0 (uAvb q band) (uAAm q band) (uAeu q geo.tr.1) (BF8010 q band) (BF8011 q band) (BF8048 q band) (BF9039 q band) (BF9057 q band) (atom4817 q z2) (atom4818 q bad8) (LF6036i q jetPay) (LF6037 q duo) (umJ q ln) (uf5 q r.tn) (LF6038i q jetPay) (atom4819 q bad9) z0 (udh q b.n0) (ueh q b.n1) (LF5183 q jetPay) (LF5185 q jetPay) (uCEu q env) (BF8036 q band) (atom0 q bad5) (atom2 q bad3) (atom3 q (by dsimp only[q];linarith only[bad4,hHeavy])) (atom6 q bad6) (atom7 q bad7) a17 a28 y5 p6 p0 p2 w8 K5 z7 (uz5 q w1 neg) (ui5 q y1 neg) U5 K6 z4 y3 J3 L7 H7 h0 L1 h5 h3 y2 z3 y7 w2 z6 h7 V3 V9 J6 S7 N3 N4
   | z =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have y1:=rebate.1.1
    norm_num at y1
    have w1:=rebate.1.2
    norm_num at w1
    have a17:=atom17 q z2
    have y5:=udf q b.p15
    have p6:=ue8 q r.r3
    have z0:=udr q b.p10
    have p0:=ud8 q r.r0
    have w8:=ueE q r.r6
    have z7:=umS q cut
    have z4:=uej q band.cc
    have y3:=udW q r.dn
    have J3:=uiY q bound
    have L7:=uid q gm
    have L1:=ug3 q jn
    have z1:=ueb q band.cap
    have S9:=umJ q ln
    have y2:=udX q b.p9
    have z3:=udY q b.p16
    have z5:=ud3 q b.p8
    have y7:=ueI q band.xx
    have y4:=udh q b.n0
    have w0:=ueh q b.n1
    have H3:=give13 q prices
    have V5:=uCKr q jetPay
    have I7:=uCLL q jetPay
    have I8:=uCLP q jetPay
    have J6:=uATx q prices
    have G7:=uAgF q duo
    have J1:=uAAu q prices
    have L9:=uAgZ q prices
    by_contra! bad
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBvW (z:=q) (payR23011326000 q prices) (uft q boost0) (udt q b.n3) (payR4011833000 q prices) (payR4015742000 q prices) (uCEh q band) (uz4 q r.r5) (ug9 q b.p12) (uen q r.r4) (atom28 q w3) y3 (uiN q b.p16) (ujf q b.p13) (give12 q duo) (uge q lm) (uiE q gn) (atom7 q bad7) jf75 (LF5225 q jetPay) w8 (ufd q r.ha) (ufe q r.sn) z3 (uqG q geo.tr.1) (atom6 q bad6) a17 y5 p6 z0 p0 z7 (ui4 q y1 pos) z4 J3 L7 L1 z1 S9 y2 z5 y7 y4 w0 H3 V5 I8 J6 J1 L9
    ·exact uBvX (z:=q) (payR23011326000 q prices) (uft q boost0) (payR4011833000 q prices) (payR4015742000 q prices) (uCEh q band) (ufd q r.ha) (ufe q r.sn) (uz4 q r.r5) (ug9 q b.p12) z7 (uiN q b.p16) (ujf q b.p13) (give12 q duo) (uiE q gn) (uml q geo.tr.1) (uen q r.r4) (atom28 q w3) z1 (ueC q b.p14) (udt q b.n3) (uAx1 q duo) (uAFh q prices) (uge q lm) (atom2 q bad3) (atom7 q bad7) jf75 (LF5225 q jetPay) (atom3 q (by dsimp only[q];linarith only[bad4,hHeavy])) (atom6 q bad6) a17 y5 p6 z0 p0 w8 (uz5 q w1 neg) (ui5 q y1 neg) z4 y3 J3 L7 L1 S9 y2 z3 z5 y7 y4 w0 H3 V5 I7 J6 G7 L9
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have w3:=band.fine (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have a17:=atom17 q z2
   have a19:=atom19 q gate.short41b
   have a28:=atom28 q w3
   have y5:=udf q b.p15
   have p6:=ue8 q r.r3
   have z0:=udr q b.p10
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have w8:=ueE q r.r6
   have z7:=umS q cut
   have z9:=uoQ q mn
   have S3:=unh q r.bn
   have h6:=uft q boost0
   have y3:=udW q r.dn
   have S4:=ulq q jt
   have y6:=udy q r.un
   have H7:=uiE q gn
   have h0:=ufd q r.ha
   have z1:=ueb q band.cap
   have h5:=uge q lm
   have h3:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have y4:=udh q b.n0
   have z6:=udt q b.n3
   have h7:=give12 q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvQ (z:=q) (boost77x173492 q prices) (payR23011326000 q prices) (ugu q r.ht) (ueI q band.xx) (payR4011833000 q prices) a17 a19 a28 y5 p6 z0 p0 p2 w8 z7 z9 (ui4 q y1 pos) (ugM q bad) S3 h6 y3 S4 y6 H7 z1 h5 y2 z3 y4 z6 h7
   ·exact uBvR (z:=q) (atom10 q gate.crossFour68) (payR23011326000 q prices) (ugu q r.ht) (ueI q band.xx) (payR4011833000 q prices) a17 a19 a28 y5 p6 p0 p2 w8 z7 z9 (ui5 q y1 neg) (ugM q bad) S3 h6 y3 S4 y6 H7 h0 z1 h5 h3 y2 z3 y4 z6 h7
theorem uDfc {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 128 d C S74->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 128 d C->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have w3:=band.fine (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q w3
 have y5:=udf q b.p15
 have z0:=udr q b.p10
 have p7:=ug9 q b.p12
 have y9:=ueo q b.p11
 have S1:=uwd q b.r2
 have y8:=ueR q b.p17
 have w4:=uiy q b.r0
 have L6:=uoP q b.r1
 have L3:=uiz q b.r3
 have z7:=umS q cut
 have z9:=uoQ q mn
 have z4:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have z8:=uf5 q (le_refl 0)
 have w6:=ui6 q ht
 have y6:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have p5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have L8:=uhS q b.p13
 have y7:=ueI q band.xx
 have w2:=ueC q b.p14
 have j4:=uuE q rfl
 have w7:=ug5 q rfl
 have K7:=uqA q b.hz
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z6:=udt q b.n3
 have h8:=give18 q (by simpa only [q,y0] using duo)
 have D7:=give40 q (by simpa only [q,y0] using prices)
 have S5:=give47 q (by simpa only [q,y0] using prices)
 have Q3:=uCI0 q (by simpa only [q,y0] using duo) rfl (by norm_num [q])
 have D1:=uCJZ q (by simpa only [q,y0] using duo) rfl
 have S6:=uCJo q (by simpa only [q,y0] using duo) rfl
 have U9:=uCJt q (by simpa only [q,y0] using spduo) rfl
 have j9:=uATt q (by simpa only [q,y0] using duo)
 have j5:=uAf5 q (by simpa only [q,y0] using prices)
 have J1:=uAAu q (by simpa only [q,y0] using prices)
 have w9:=uqG q geo.tr.1
 have Q8:=uws q geo.tr.1
 have H2:=usA q geo.tr.2
 have H0:=uAAm q band
 have S2:=uAvg q band
 have U2:=uCF2 q band
 have D6:=uCF3 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB54 (z:=q) (payR23011326000 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (ueI q band.xx) a19 a28 y5 z0 y9 y8 z7 z9 (ui4 q y1 pos) (ugS q bad) y3 y6 z1 y2 z5 y4 z6 h8 D7
  ·exact uB55 (z:=q) (payR23011326000 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (ueI q band.xx) a19 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugS q bad) y3 y6 z1 y2 z3 y4 z6 h8 D7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB56 (z:=q) (u0O q band) a18 z8 z5 (BF9018 q band) (BF9020 q band) a9 a20 a28 z0 p7 y9 y8 w4 L6 z7 z9 (ui4 q y1 pos) (uf9 q bad) z4 y3 w6 y6 y2 (ubz q pos) z3 p5 y7 w7 y4 w0 h8 S5 D1 S6 j9 S2 H0 Q8 H2
  ·exact uB57 (z:=q) (u0O q band) (uAAn q geo.tr.2) H2 (u2A q geo.tr.1) (uCEm q band) a18 z8 w2 (uAye q (by simpa only [q,y0] using prices)) p5 p7 L6 L8 L3 w9 Q8 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9048 q band) (BF9038 q band) (BF9049 q band) (BF9018 q band) (BF9020 q band) a9 a20 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (uf9 q bad) z4 y3 w6 y6 y2 z3 y7 w7 y4 w0 h8 S5 D1 S6 j9 U2 H0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB58 (z:=q) (atom11130 q gate.crossEven73x77) (boost77x241069 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom28 q w3) (payJC435474 q (by simpa only [q,y0] using prices)) (atom12 q gate.cross3) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | z=>exact(Or.inr ⟨(LF6104 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6105 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a13 (atom34 q bad) y5 z0 y9 z7 z9 (ui4 q y1 pos) y3 w6 y6 z1 y2 (ubz q pos) z5 y7 w2 y4 z6 h8 j5
  ·exact uB59 (z:=q) (atom11130 q gate.crossEven73x77) (boost77x241069 q (by simpa only [q,mul_zero,add_zero] using prices)) (uej q band.cc) (ueh q b.n1) (payJC435474 q (by simpa only [q,y0] using prices)) (atom12 q gate.cross3) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | z=>exact(Or.inr ⟨(LF6104 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6105 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a13 (atom34 q bad) y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) y3 w6 y6 z1 y2 z3 y7 w2 y4 z6 h8 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6A (z:=q) z4 w6 w0 (u0O q band) (BF8048 q band) a9 a18 a28 y5 z0 p7 y9 S1 y8 w4 L6 z7 z9 (ui4 q y1 pos) (ugA q bad) y3 z8 y6 y2 (ubz q pos) z3 p5 z5 y7 w7 y4 h8 S5 D1 S6 j9 D6 H0 w9 H2
  ·exact uB6B (z:=q) (atom20 q gate.wr72) (uqA q b.hz) (give13 q (by simpa only [q,y0] using prices)) (payR4013335000 q (by simpa only [q,y0] using prices)) w6 w0 (uAez q band) (uAFF q band) (u0O q band) (BF8048 q band) a9 a18 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugA q bad) z4 y3 z8 y6 y2 z3 y7 w2 w7 y4 h8 S5 D1 S6 j9 D6 H0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6C (z:=q) (payR23011326000 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (payR4013335000 q (by simpa only [q,y0] using prices)) L6 w9 (BF8048 q band) (BF9039 q band) j5 (atom140972 q gate.crossRear9) p7 w4 z3 p5 (ujf q b.p13) (give13 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (u0O q band) H2 (u2A q geo.tr.1) (uAvb q band) (uAet q band) (uAve q band) H0 (atom12 q gate.cross3) a28 w0 (uAye q (by simpa only [q,y0] using prices)) z4 w2 w7 S6 y8 D6 (atom11 q gate.crossFour73) a13 y5 z0 y9 z7 z9 (ui4 q y1 pos) (ugL q bad) y3 w6 y6 y2 (ubz q pos) z5 y7 j4 y4 h8 Q3 D1 j9
  ·exact uB6D (z:=q) (uf5 q (le_refl 0)) (payR4013335000 q (by simpa only [q,y0] using prices)) (uAez q band) (u0O q band) (uAvb q band) (BF8048 q band) j5 (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (uCEl q band) (uAve q band) H0 (atom12 q gate.cross3) a28 w0 (uAye q (by simpa only [q,y0] using prices)) z4 w2 w7 S6 D6 (atom11 q gate.crossFour73) a13 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugL q bad) y3 w6 y6 y2 z3 y7 j4 y4 h8 Q3 D1 j9
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6E (z:=q) (boost77x241069 q (by simpa only [q,y0] using prices)) (payR4013335000 q (by simpa only [q,y0] using prices)) (uCEl q band) w4 z4 z3 w7 w0 S6 (uCL3 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) y8 z8 (BF9017 q gate.crossEven75) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | z=>exact(Or.inr ⟨(LF6104 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6105 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (LF5213 q (by simpa only [q,y0] using prices)) a28 j9 (BF8034 q band) a13 y5 z0 y9 z7 z9 (ui4 q y1 pos) (ugK q bad) y3 w6 y6 z1 y2 (ubz q pos) z5 y7 w2 y4 z6 h8 j5
  ·exact uB6F (z:=q) (boost77x241069 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (payR4013335000 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (uCEl q band) (atom12 q gate.cross3) z8 z5 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | z=>exact(Or.inr ⟨(LF6104 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6105 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (LF5213 q (by simpa only [q,y0] using prices)) a28 j9 (BF8034 q band) a13 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugK q bad) y3 w6 y6 z1 y2 z3 y7 w2 y4 z6 h8 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6G (z:=q) (ug9 q b.p12) (uwd q b.r2) (ueR q b.p17) (uiy q b.r0) (boost77x241069 q (by simpa only [q,mul_zero,add_zero] using prices)) (uej q band.cc) (udY q b.p16) (uiN q b.p16) (ujf q b.p13) (payR4013335000 q (by simpa only [q,y0] using prices)) (payJC435474 q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (uAvQ q geo.tr.2) (usA q geo.tr.2) (uCEm q band) (bandU791349 q band) a28 (uCEl q band) (atom11130 q gate.crossEven73x77) (boost77x173492 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom12 q gate.cross3) z8 j9 (BF9017 q gate.crossEven75) a13 y5 z0 y9 z7 z9 (ui4 q y1 pos) (ugJ q bad) y3 w6 y6 z1 y2 (ubz q pos) z5 y7 w2 y4 z6 h8 j5
  ·exact uB6H (z:=q) w7 S6 (payJC435474 q (by simpa only [q,y0] using prices)) a28 z4 (atom11130 q gate.crossEven73x77) (uCEl q band) (BF18176 q gate.crossEven75x77) (atom12 q gate.cross3) z8 j9 (BF9017 q gate.crossEven75) a13 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugJ q bad) y3 w6 y6 z1 y2 z3 y7 w2 y4 z6 h8 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6I (z:=q) (atom19 q gate.short41b) (uqA q b.hz) (payR4013335000 q (by simpa only [q,y0] using prices)) (bandU791349 q band) z4 (u0O q band) a9 a18 a20 a28 y5 z0 p7 y9 S1 y8 w4 L6 z7 z9 (ui4 q y1 pos) (ugC q bad) y3 z8 y6 y2 (ubz q pos) z3 p5 z5 y7 w7 y4 h8 D1 S6 j9 D6 H0 w9 H2
  ·exact uB6J (z:=q) (atom19 q gate.short41b) (uqA q b.hz) (payR4013335000 q (by simpa only [q,y0] using prices)) (uCEh q band) (uCGA q band) (u0O q band) (BF8048 q band) a9 a18 a20 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugC q bad) z4 y3 z8 y6 y2 z3 y7 w2 w7 y4 h8 D1 S6 j9 D6 H0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6K (z:=q) z1 w7 S6 j5 (uATx q (by simpa only [q,y0] using prices)) a13 a28 y9 y8 w4 z7 z9 (ui4 q y1 pos) (ugE q bad) y3 y6 y2 (ubz q pos) z3 y7 j4 y4 z6 Q3 D1 j9 J1
  ·exact uB6L (z:=q) y9 w4 z1 w7 S6 (uATx q (by simpa only [q,y0] using prices)) a13 a28 y8 L3 z7 z9 (ui5 q y1 neg) (ugE q bad) y3 y6 y2 z3 L8 y7 j4 y4 z6 Q3 D1 j9 j5 J1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtm (z:=q) y5 z0 z8 y2 (uATx q (by simpa only [q,y0] using prices)) a10 a19 a28 y9 y8 w4 z7 z9 (ui4 q y1 pos) (ugB q bad) y3 y6 (ubz q pos) z3 y7 w7 K7 y4 w0 z6 D1 j9
  ·exact uBtn (z:=q) z8 y2 (uATx q (by simpa only [q,y0] using prices)) a10 a19 a28 y9 y8 w4 L3 z7 z9 (ui5 q y1 neg) (ugB q bad) y3 y6 z3 L8 y7 w7 K7 y4 w0 z6 D1 j9
 ·by_contra! bad
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6M (z:=q) z8 (atom4822 q j0) (atom4823 q j8) (atom4824 q H1) p7 p5 (ujf q b.p13) y8 w9 H0 a18 a28 j9 (uAye q (by simpa only [q,y0] using prices)) (LF5212 q (by simpa only [q,y0] using spduo)) (j1 q H1 b.n3) a9 a20 y5 z0 y9 z7 z9 (ui4 q y1 pos) (ulDWide q b.n3 j0) (uhRWide q b.n3 j8) y3 w6 y6 z1 y2 (ubz q pos) z5 y7 w7 y4 w0 S6 U9
  ·exact uB6N (z:=q) (atom4822 q j0) (atom4823 q j8) (atom4824 q H1) z8 h8 z4 (BF9048 q band) a18 a28 j9 (uAye q (by simpa only [q,y0] using prices)) (LF5212 q (by simpa only [q,y0] using spduo)) (j1 q H1 b.n3) a9 a20 y5 z0 y9 y8 z7 z9 (ui5 q y1 neg) (ulDWide q b.n3 j0) (uhRWide q b.n3 j8) y3 w6 y6 z1 y2 z5 y7 w7 y4 w0 S6 U9
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6O (z:=q) (atom140972 q gate.crossRear9) (ud3 q b.p8) (uAye q (by simpa only [q,y0] using prices)) z1 a13 a28 y9 y8 w4 z7 z9 (ui4 q y1 pos) (ugj q badL) y3 w6 y6 y2 (ubz q pos) z3 y7 j4 y4 w0 Q3 j9 j5
  ·exact uB6P (z:=q) p7 y9 w4 (atom140972 q gate.crossRear9) Q8 (atom12 q gate.cross3) z1 (uATx q (by simpa only [q,y0] using prices)) (uAye q (by simpa only [q,y0] using prices)) (uAgZ q (by simpa only [q,y0] using prices)) a13 a28 y8 L3 z7 z9 (ui5 q y1 neg) (ugj q badL) y3 w6 y6 y2 z3 L8 y7 j4 y4 w0 Q3 j9 j5 J1
theorem uCYP {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 128 d C S74->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 128 d C->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have w3:=band.fine (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a28:=atom28 q w3
 have y5:=udf q b.p15
 have p6:=ue8 q r.r3
 have z0:=udr q b.p10
 have p7:=ug9 q b.p12
 have p0:=ud8 q r.r0
 have p2:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w8:=ueE q r.r6
 have D2:=uk5 q r.r7
 have z7:=umS q cut
 have z9:=uoQ q mn
 have z4:=uej q band.cc
 have y3:=udW q r.dn
 have J0:=ujr q S0
 have z8:=uf5 q r.tn
 have J4:=ugu q r.ht
 have y6:=udy q r.un
 have S8:=ujs q r.ixn
 have h0:=ufd q r.ha
 have z1:=ueb q band.cap
 have h3:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have p5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have H8:=ujf q b.p13
 have y7:=ueI q band.xx
 have w2:=ueC q b.p14
 have w7:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z6:=udt q b.n3
 have h8:=give18 q duo
 have K8:=give33 q duo
 have X1:=uAxN q duo
 have X2:=uAxU q duo
 have j9:=uATt q duo
 have X5:=uAyK q duo
 have J1:=uAAu q prices
 have S7:=uAFh q prices
 have D3:=uml q geo.tr.1
 have X7:=uAFF q band
 have G2:=u0O q band
 have I9:=u4T q geo.tr.1
 have C0:=uww q geo.tr.2
 have Q7:=uAep q band
 have Q9:=uAvR q band
 have K1:=uAeq q band
 have F1:=uAvU q band
 have K2:=uCE5 q band
 have F2:=uCE6 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvY (z:=q) (udr q b.p10) (ugD78a q mv.dn mv.tn (p1 mv.dn bad)) (payR3017542001 q duo) h8 (uCGA q band) (BF8010 q band) (uAgZ q prices) (BF9018 q band) p0 w8 z3 w7 (uCJo q duo rfl) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) w0 z6 (give13 q prices) (uATx q prices) z4 w2 K2 a9 a10 a19 a28 y5 p6 p2 z7 z9 (ui4 q y1 pos) (ugDOld77 q mv.dn mv.tn (p1 mv.dn bad)) J4 y6 h0 z1 h3 y2 (ubz q pos) y7 y4 j9 J1
  ·exact uBvZ (z:=q) (ugD78a q mv.dn mv.tn (p1 mv.dn bad)) (payR3017542001 q duo) h8 (uCGA q band) (uAvb q band) (BF8011 q band) (BF8048 q band) (span128x77 q band) (BF208008 q band) (uAgZ q prices) (BF9018 q band) w7 (uCJo q duo rfl) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) w0 z6 (give13 q prices) (uATx q prices) z4 w2 K2 a9 a10 a19 a28 y5 p6 p0 p2 w8 z7 z9 (ui5 q y1 neg) (ugDOld77 q mv.dn mv.tn (p1 mv.dn bad)) J4 y6 h0 z1 h3 y2 z3 y7 y4 j9 J1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBva (z:=q) a19 y5 z0 y9 y8 z7 z9 (ui4 q y1 pos) (ugb q bad) y3 z8 y6 z1 y2 z5 y7 w0 z6 j9
  ·exact uBvb (z:=q) a19 y5 z0 y9 y8 w8 z7 z9 (ui5 q y1 neg) (ugb q bad) y3 z8 y6 S8 z1 y2 z3 y7 w0 z6 j9
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvc (z:=q) (rate78i8x148840 q duo) (payR4011833000 q prices) (payR4015742000 q prices) y4 (uqA q b.hz) (u3s q boostT) (uCJo q duo rfl) (uiy q b.r0) z3 (uCL3 q prices) (give13 q prices) (urv q mv.roof.ldeg) D3 (BF9003 q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z=>exact(Or.inr ⟨(LF6104 q J75 jf75 jp75),(LF6105 q J75 jf75 jp75)⟩)) a19 a28 y5 z0 p7 y9 y8 z7 z9 (ui4 q y1 pos) z4 y3 J0 z8 y6 z1 y2 (ubz q pos) p5 z5 H8 y7 w7 w0 z6 h8 K8 X1 X2 j9 X5 S7 F1 K2 Q7 G2 D3 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBvd (z:=q) (payR23011326000 q prices) (payR35000400012 q prices) (payR35000900001 q duo) (payR4011833000 q prices) (rate78i8x148840 q duo) z5 (uqA q b.hz) y4 (u3s q boostT) (uCJo q duo rfl) (give47 q prices) (uATx q prices) (uAye q prices) (uCL3 q prices) p5 D3 G2 (BF9038 q band) (BF9039 q band) (BF9020 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z=>exact(Or.inr ⟨(LF6104 q J75 jf75 jp75),(LF6105 q J75 jf75 jp75)⟩)) (uiy q b.r0) (give13 q prices) (BF8036 q band) a19 a28 y5 z0 p7 y9 y8 w8 D2 z7 z9 (ui5 q y1 neg) z4 y3 J0 z8 y6 S8 z1 y2 z3 y7 w2 w7 w0 z6 h8 K8 X1 X2 j9 X5 S7 Q9 F2 X7 K1 I9 C0 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have a17:=atom17 q z2
   have y5:=udf q b.p15
   have p6:=ue8 q r.r3
   have z0:=udr q b.p10
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have w8:=ueE q r.r6
   have z7:=umS q cut
   have z9:=uoQ q mn
   have h6:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have J3:=uiY q bound
   have L7:=uid q gm
   have L1:=ug3 q jn
   have z1:=ueb q band.cap
   have h5:=uge q lm
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z5:=ud3 q b.p8
   have y7:=ueI q band.xx
   have y4:=udh q b.n0
   have w0:=ueh q b.n1
   have h8:=give18 q duo
   have K8:=give33 q duo
   have X1:=uAxN q duo
   have X2:=uAxU q duo
   have j9:=uATt q duo
   have X5:=uAyK q duo
   have X6:=uAyp q duo
   have S7:=uAFh q prices
   have F3:=uCE7 q band
   have F4:=uCE8 q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBve (z:=q) (atom28 q w3) (payR3017542001 q duo) (payR35000900001 q duo) (payR4011833000 q prices) (atom791729 q z2) (atom792422 q z2) (atom792426 q z2) (atom792429 q z2) (atom792431 q z2) (uk5 q r.r7) (uf5 q r.tn) (atom180591 q z2) (atom180607 q z2) (atom180627 q z2) (ugu q r.ht) (rate78i8x148840 q duo) (uz4 q r.r5) (u3s q boostT) (uiE q gn) (umJ q ln) (ug5 q rfl) (uCJo q duo rfl) (uATx q prices) (atom4817 q z2) (usA q geo.tr.2) (u2A q geo.tr.1) (uCEm q band) (uCEs q band) (uAve q band) (BF8048 q band) (udt q b.n3) (atom2 q bad3) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) h8 (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (ufd q r.ha) (ufe q r.sn) (uqA q b.hz) (atom7 q bad7) w8 z3 (give13 q prices) (ueC q b.p14) (uml q geo.tr.1) (u0O q band) (BF9002 q geo.tr.1) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z=>exact(Or.inr ⟨(LF6104 q J75 jf75 jp75),(LF6105 q J75 jf75 jp75)⟩)) (uAFF q band) (u0O q band) (uAvR q band) (uCE6 q band) (BF8036 q band) (atom3 q bad4) (atom6 q bad6) a17 y5 p6 z0 p0 p2 z7 z9 (ui4 q y1 pos) h6 z4 y3 J3 L7 L1 h5 y2 (ubz q pos) z5 y7 y4 w0 K8 X1 X2 j9 X5 X6 S7 F3
   ·exact uBvf (z:=q) (atom180607 q z2) (atom180627 q z2) (atom28 q w3) (payR3015650000 q prices) (payR3017542001 q duo) (payR35000900001 q duo) (payR4011833000 q prices) (payR4013335000 q prices) (atom791729 q z2) (atom792426 q z2) (atom792429 q z2) (atom792431 q z2) (rate78i8x148840 q duo) (atom180567 q z2) (atom180591 q z2) (uf5 q r.tn) (payJC401262 q prices) (atom4817 q z2) (udt q b.n3) (atom2 q bad3) (ugu q r.ht) (ufd q r.ha) (ufe q r.sn) w0 (uiE q gn) (atom7 q bad7) (uqA q b.hz) (ug5 q rfl) (uCJo q duo rfl) (ueC q b.p14) (u0O q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z=>exact(Or.inr ⟨(LF6104 q J75 jf75 jp75),(LF6105 q J75 jf75 jp75)⟩)) (give13 q prices) (u0O q band) (uAvR q band) (BF8037 q band) (atom3 q bad4) (atom6 q bad6) a17 y5 p6 z0 p0 p2 w8 z7 z9 (ui5 q y1 neg) h6 z4 y3 J3 L7 L1 z1 h5 y2 z3 z5 y7 y4 h8 K8 X1 X2 j9 X5 X6 S7 F4
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have a17:=atom17 q z2
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
   have y5:=udf q b.p15
   have p6:=ue8 q r.r3
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have w8:=ueE q r.r6
   have z7:=umS q cut
   have z9:=uoQ q mn
   have h6:=uft q boost0
   have y3:=udW q r.dn
   have S4:=ulq q jt
   have y6:=udy q r.un
   have H7:=uiE q gn
   have h0:=ufd q r.ha
   have z1:=ueb q band.cap
   have h5:=uge q lm
   have h3:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have y7:=ueI q band.xx
   have y4:=udh q b.n0
   have h8:=give18 q duo
   have j9:=uATt q duo
   have X6:=uAyp q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvg (z:=q) a17 a19 a43 y5 p6 p0 p2 w8 z7 z9 (ui4 q y1 pos) (ugM q bad) h6 y3 S4 y6 H7 h0 z1 h5 h3 y2 z3 y7 y4 h8 j9 X6
   ·exact uBvh (z:=q) a17 a19 a43 y5 p6 p0 p2 w8 z7 z9 (ui5 q y1 neg) (ugM q bad) h6 y3 S4 y6 H7 h0 z1 h5 h3 y2 z3 y7 y4 h8 j9 X6
theorem uDfd {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 16 d C S74->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 16 d C->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have y1:=rebate.1.1
 norm_num at y1
 have w1:=rebate.1.2
 norm_num at w1
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have y5:=udf q b.p15
 have z0:=udr q b.p10
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w5:=up9 q cut
 have p3:=uuD q mn
 have w4:=uiy q b.r0
 have L3:=uiz q b.r3
 have j2:=uARm q w1
 have z4:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have z8:=uf5 q (le_refl 0)
 have w6:=ui6 q ht
 have y6:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have z5:=ud3 q b.p8
 have L8:=uhS q b.p13
 have y7:=ueI q band.xx
 have w2:=ueC q b.p14
 have w7:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z6:=udt q b.n3
 have J5:=uCIk q (by simpa only [q,y0] using duo)
 have J9:=uCKa q (by simpa only [q,y0] using duo) rfl
 have H5:=uAT0 q (by simpa only [q,y0] using duo)
 have j7:=uAT2 q (by simpa only [q,y0] using duo)
 have h4:=uAgq q (by simpa only [q,y0] using duo)
 have J2:=uAvV q band
 have U3:=uCF4 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6Q (z:=q) (uqA q b.hz) (atom8 q gate.cross15) a19 y5 z0 y9 y8 w5 p3 j2 (ujJ q y1 pos) (ugS q bad) z4 y3 z8 w6 y6 z1 y2 z5 y7 y4 z6 J5 H5 j7 h4 J2
  ·exact uB6R (z:=q) (uqA q b.hz) (atom8 q gate.cross15) a19 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugS q bad) z4 y3 z8 w6 y6 z1 y2 z5 y7 w2 y4 z6 J5 H5 j7 h4 J2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6S (z:=q) (atom19 q gate.short41b) (atom8 q gate.cross15) (atom18 q gate.short63) p3 z8 J5 h4 (BF9053 q band) (uqA q b.hz) (LF6011 q (by simpa only [q,y0] using duo)) (guard77x9642 q gate.cross22) a9 a20 y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) (uf9 q bad) z4 y3 w6 y6 z1 y2 z5 y7 w7 y4 w0 J9 j7
  ·exact uB6T (z:=q) (atom19 q gate.short41b) (atom8 q gate.cross15) (atom18 q gate.short63) z8 w2 J5 h4 (BF9053 q band) (uqA q b.hz) (LF6011 q (by simpa only [q,y0] using duo)) (guard77x9642 q gate.cross22) a9 a20 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (uf9 q bad) z4 y3 w6 y6 z1 y2 z5 y7 w7 y4 w0 J9 j7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6U (z:=q) (payR34022221000 q (by simpa only [q,y0] using duo)) (uAT0 q (by simpa only [q,y0] using duo)) a12 (atom34 q bad) y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) z4 y3 z8 y6 z1 y2 z5 y7 w7 y4 z6 J9 j7 h4
  ·exact uB6V (z:=q) (uf5 q (le_refl 0)) (payR34022221000 q (by simpa only [q,y0] using duo)) (uAT0 q (by simpa only [q,y0] using duo)) a12 (atom34 q bad) y5 z0 y9 y8 w5 j2 (ujK q y1 neg) z4 y3 y6 z1 y2 z5 y7 w7 y4 z6 J5 J9 j7 h4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6W (z:=q) (payR34022221000 q (by simpa only [q,y0] using duo)) (uqA q b.hz) (atom8 q gate.cross15) (uyi q band) a19 a20 y5 z0 y9 y8 w5 p3 j2 (ujJ q y1 pos) (ugA q bad) z4 y3 z8 w6 y6 z1 y2 z5 y7 y4 z6 J5 H5 j7 h4 U3
  ·exact uB6X (z:=q) (uqA q b.hz) (atom8 q gate.cross15) a19 a20 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugA q bad) z4 y3 z8 w6 y6 z1 y2 z5 y7 w2 y4 z6 J5 H5 j7 h4 J2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6Y (z:=q) (udt q b.n3) (atom8 q gate.cross15) a11 a19 p3 z8 w0 J5 (LF6011 q (by simpa only [q,y0] using duo)) (atom140972 q gate.crossRear9) (BF9053 q band) (uqA q b.hz) (guard77x9642 q gate.cross22) a9 a20 y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) (ugL q bad) z4 y3 w6 y6 z1 y2 z5 y7 w7 y4 J9 j7 h4
  ·exact uB6Z (z:=q) (udt q b.n3) (atom8 q gate.cross15) a11 a19 z8 w2 w0 J5 (LF6011 q (by simpa only [q,y0] using duo)) (atom140972 q gate.crossRear9) (BF9053 q band) (uqA q b.hz) (guard77x9642 q gate.cross22) a9 a20 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugL q bad) z4 y3 w6 y6 z1 y2 z5 y7 w7 y4 J9 j7 h4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6a (z:=q) (uf5 q (le_refl 0)) (payR34022221000 q (by simpa only [q,y0] using duo)) (uAT0 q (by simpa only [q,y0] using duo)) a12 y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) (ugK q bad) z4 y3 y6 z1 y2 z5 y7 w7 y4 z6 J5 J9 j7 h4
  ·exact uB6b (z:=q) (uf5 q (le_refl 0)) (payR34022221000 q (by simpa only [q,y0] using duo)) (uAT0 q (by simpa only [q,y0] using duo)) a12 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugK q bad) z4 y3 y6 z1 y2 z5 y7 w7 y4 z6 J5 J9 j7 h4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6c (z:=q) (atom12 q gate.cross3) (payR34022221000 q (by simpa only [q,y0] using duo)) (uAT0 q (by simpa only [q,y0] using duo)) a10 y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) (ugJ q bad) z4 y3 z8 y6 z1 y2 z5 y7 w7 y4 z6 J9 j7 h4
  ·exact uB6d (z:=q) (atom12 q gate.cross3) (payR34022221000 q (by simpa only [q,y0] using duo)) (uAT0 q (by simpa only [q,y0] using duo)) a10 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugJ q bad) z4 y3 z8 y6 z1 y2 z5 y7 w7 y4 z6 J9 j7 h4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6e (z:=q) (uqA q b.hz) (atom8 q gate.cross15) (uCFW q band) (joint80 q band) a19 y5 z0 y9 y8 w5 p3 j2 (ujJ q y1 pos) (ugC q bad) z4 y3 z8 w6 y6 z1 y2 z5 y7 y4 z6 J5 H5 j7 h4 J2
  ·exact uB6f (z:=q) (uqA q b.hz) (atom8 q gate.cross15) (uCFW q band) (joint80 q band) a19 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugC q bad) z4 y3 z8 w6 y6 z1 y2 z5 y7 w2 y4 z6 J5 H5 j7 h4 J2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6g (z:=q) (atom140972 q gate.crossRear9) (payR34022221000 q (by simpa only [q,y0] using duo)) (LF6011 q (by simpa only [q,y0] using duo)) a9 (atom11 q gate.crossFour73) y5 z0 y9 y8 w5 p3 w4 j2 (ujJ q y1 pos) (ugE q bad) y3 z8 y6 z1 y2 z3 y7 w7 y4 J9 j7 h4
  ·exact uB6h (z:=q) (atom140972 q gate.crossRear9) (payR34022221000 q (by simpa only [q,y0] using duo)) (LF6011 q (by simpa only [q,y0] using duo)) a9 (atom11 q gate.crossFour73) y5 z0 y9 y8 w5 p3 w4 j2 (ujK q y1 neg) (ugE q bad) y3 z8 y6 z1 y2 z3 y7 w7 y4 J9 j7 h4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBto (z:=q) (uej q band.cc) (atom8 q gate.cross15) (ug9 q b.p12) (uwd q b.r2) w4 (uoP q b.r1) L3 z8 y2 z3 (uiN q b.p16) (uqA q b.hz) z6 H5 (usA q geo.tr.2) (u2A q geo.tr.1) J2 a19 y5 z0 y9 y8 w5 p3 j2 (ujJ q y1 pos) (ugB q bad) y3 w6 y6 z1 (ubz q pos) z5 y7 y4 J5 j7 h4
  ·exact uBtp (z:=q) (ueC q b.p14) (atom8 q gate.cross15) y5 z0 z4 z8 z5 (uqA q b.hz) z6 H5 J2 a19 y9 y8 w5 p3 w4 L3 j2 (ujK q y1 neg) (ugB q bad) y3 w6 y6 z1 y2 z3 L8 y7 y4 J5 j7 h4
 ·by_contra! bad
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6i (z:=q) (payR34022221000 q (by simpa only [q,y0] using duo)) (atom4823 q j8) (guard77x9640 q gate.nqFour76) (uqA q b.hz) (uCFW q band) (BF9634 q band) (LF6011 q (by simpa only [q,y0] using duo)) y8 a19 z4 J5 h4 z8 H5 J2 a9 a20 y5 z0 y9 w5 p3 j2 (ujJ q y1 pos) (uhRWide q b.n3 j8) y3 w6 y6 z1 y2 (ubz q pos) z5 y7 w7 y4 w0 J9 j7
  ·exact uB6j (z:=q) (atom4823 q j8) (guard77x9640 q gate.nqFour76) (uqA q b.hz) (uCFW q band) (BF9634 q band) (LF6011 q (by simpa only [q,y0] using duo)) a19 J5 h4 w5 z8 H5 J2 a9 a20 y5 z0 y9 y8 j2 (ujK q y1 neg) (uhRWide q b.n3 j8) z4 y3 w6 y6 z1 y2 z5 y7 w2 w7 y4 w0 J9 j7
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6k (z:=q) (uf5 q (le_refl 0)) (guard77x9640 q gate.nqFour76) a10 y5 z0 y9 y8 w5 p3 j2 (ujJ q y1 pos) (umf q badR) y3 y6 z1 y2 z5 y7 w7 y4 z6 J9 H5 j7 h4
  ·exact uB6l (z:=q) (uf5 q (le_refl 0)) (guard77x9640 q gate.nqFour76) a10 y5 z0 y9 y8 w5 p3 w4 j2 (ujK q y1 neg) (umf q badR) y3 y6 z1 y2 z3 y7 w7 y4 z6 J9 H5 j7 h4
theorem uCYQ {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 16 d C S74->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 16 d C->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have y1:=rebate.1.1
 norm_num at y1
 have w1:=rebate.1.2
 norm_num at w1
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have a43:=atom43 q fit.area
 have y5:=udf q b.p15
 have p6:=ue8 q r.r3
 have z0:=udr q b.p10
 have p0:=ud8 q r.r0
 have p2:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w5:=up9 q cut
 have w8:=ueE q r.r6
 have j2:=uARm q w1
 have S3:=unh q r.bn
 have z4:=uej q band.cc
 have y3:=udW q r.dn
 have J0:=ujr q S0
 have z8:=uf5 q r.tn
 have J4:=ugu q r.ht
 have y6:=udy q r.un
 have h0:=ufd q r.ha
 have z1:=ueb q band.cap
 have h3:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have z5:=ud3 q b.p8
 have y7:=ueI q band.xx
 have w7:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z6:=udt q b.n3
 have G6:=uAw4 q duo
 have X0:=uAw6 q duo
 have H5:=uAT0 q duo
 have j7:=uAT2 q duo
 have h4:=uAgq q duo
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvi (z:=q) a9 a10 (atom11 q gate.crossFour73) a35 y5 p6 p0 p2 w5 w8 j2 (ujJ q y1 pos) (ugDOld77 q mv.dn mv.tn (p1 mv.dn bad)) z4 y3 J4 y6 z1 y2 z3 y7 y4 H5 h4
  ·exact uBvj (z:=q) a9 a10 a35 y5 p6 p0 p2 w5 w8 j2 (ujK q y1 neg) (ugDOld77 q mv.dn mv.tn (p1 mv.dn bad)) z4 y3 J4 y6 h0 z1 h3 y2 z3 y7 y4 H5 h4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvk (z:=q) (ujr q S0) (uAgq q duo) w7 (uCKa q duo rfl) a8 a19 y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) (ugb q bad) z4 y3 y6 z1 y2 z5 y7 w0 z6 G6 H5 j7
  ·exact uBvl (z:=q) (ujr q S0) (uAgq q duo) w7 (uCKa q duo rfl) a8 a19 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugb q bad) z4 y3 y6 z1 y2 z5 y7 w0 z6 G6 H5 j7
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvm (z:=q) (atom11 q gate.crossFour73) (payR3011678000 q prices) (LF6177 q prices) (uCFW q band) (atom46 q fit.high) (uiz q b.r3) (ui6 q ht) z3 (uhS q b.p13) h4 (LF6256 q prices) (guard77x9640 q gate.nqFour76) (BF9053 q band) (atom12 q gate.cross3) (LF6198 q duo) a19 y6 z1 a8 (p4 q fit.range) (uCKa q duo rfl) (LF5138 q duo) a10 a43 y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) S3 z4 y3 J0 z8 y2 z5 y7 w7 y4 G6 X0 H5 j7 (u18 q ⟨ht,bad⟩)
  ·exact uBvn (z:=q) (payR3011678000 q prices) (LF6177 q prices) (atom46 q fit.high) (uiy q b.r0) (uiz q b.r3) (ui6 q ht) z3 (uhS q b.p13) (ueC q b.p14) w0 h4 (LF6256 q prices) (guard77x9640 q gate.nqFour76) (BF9053 q band) (atom12 q gate.cross3) (LF6198 q duo) a19 y6 z1 a8 (p4 q fit.range) (uCKa q duo rfl) (LF5138 q duo) a10 a43 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) S3 z4 y3 J0 z8 y2 z5 y7 w7 y4 G6 X0 H5 j7 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have w1:=rebate.1.2
   norm_num at w1
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q z2
   have y5:=udf q b.p15
   have U4:=uADq q r.hb
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have w5:=up9 q cut
   have p3:=uuD q mn
   have w8:=ueE q r.r6
   have j2:=uARm q w1
   have h6:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have L7:=uid q gm
   have y6:=udy q r.un
   have S8:=ujs q r.ixn
   have h0:=ufd q r.ha
   have L1:=ug3 q jn
   have z1:=ueb q band.cap
   have h5:=uge q lm
   have h3:=ufe q r.sn
   have z3:=udY q b.p16
   have y7:=ueI q band.xx
   have y4:=udh q b.n0
   have G6:=uAw4 q duo
   have X0:=uAw6 q duo
   have H5:=uAT0 q duo
   have j7:=uAT2 q duo
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvo (z:=q) (unh q r.bn) (payR3011678000 q prices) (payR3022037000 q prices) (payR34022221000 q duo) (atom792411 q z2) (ueh q b.n1) (LF6166 q prices) (BF186313 q band) (BF9634 q band) (atom4 q bad2) (ue8 q r.r3) (umJ q ln) (atom4817 q z2) (atom4819 q bad9) (LF6177 q prices) (LF6256 q prices) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (uCFW q band) (atom11 q gate.crossFour73) (atom0 q bad5) (LF6198 q duo) (uiE q gn) (udr q b.p10) (ueo q b.p11) (ueR q b.p17) (atom19 q gate.short41b) z4 (ugu q r.ht) (udX q b.p9) (ud3 q b.p8) (udt q b.n3) (atom8 q gate.cross15) (uAgq q duo) p0 w8 (ujr q S0) (uf5 q r.tn) z3 (ug5 q rfl) (LF5138 q duo) (BF8038 q band) (atom5 q bad0) a9 a10 a17 y5 U4 p2 w5 p3 j2 (ujJ q y1 pos) h6 y3 L7 y6 S8 h0 L1 z1 h5 h3 (ubz q pos) y7 y4 G6 X0 H5 j7
   ·exact uBvp (z:=q) (unh q r.bn) (payR3011678000 q prices) (payR3022037000 q prices) (payR34022221000 q duo) (atom792411 q z2) (ueh q b.n1) (LF6166 q prices) (guard77x9642 q gate.cross22) (BF186313 q band) (atom4817 q z2) (atom4819 q bad9) (LF6177 q prices) (LF6256 q prices) (uCFW q band) (BF9634 q band) (atom11 q gate.crossFour73) (atom0 q bad5) (LF6198 q duo) (ue8 q r.r3) (uiE q gn) (udr q b.p10) (ueo q b.p11) (ueR q b.p17) (atom19 q gate.short41b) (ugu q r.ht) (udX q b.p9) (ud3 q b.p8) (ueC q b.p14) (udt q b.n3) (atom8 q gate.cross15) (atom4 q bad2) (uAgq q duo) (umJ q ln) (LF5138 q duo) (ujr q S0) (uf5 q r.tn) (ug5 q rfl) p3 (BF8038 q band) (atom5 q bad0) a9 a10 a17 y5 U4 p0 p2 w5 w8 j2 (ujK q y1 neg) h6 z4 y3 L7 y6 S8 h0 L1 z1 h5 h3 z3 y7 y4 G6 X0 H5 j7
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have w1:=rebate.1.2
   norm_num at w1
   have a8:=atom8 q gate.cross15
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q z2
   have a19:=atom19 q gate.short41b
   have y5:=udf q b.p15
   have p6:=ue8 q r.r3
   have z0:=udr q b.p10
   have I4:=uADr q r.r1
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have y9:=ueo q b.p11
   have y8:=ueR q b.p17
   have w5:=up9 q cut
   have p3:=uuD q mn
   have w8:=ueE q r.r6
   have D2:=uk5 q r.r7
   have j2:=uARm q w1
   have S3:=unh q r.bn
   have h6:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have S4:=ulq q jt
   have J4:=ugu q r.ht
   have y6:=udy q r.un
   have H7:=uiE q gn
   have z1:=ueb q band.cap
   have h5:=uge q lm
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z5:=ud3 q b.p8
   have y7:=ueI q band.xx
   have w2:=ueC q b.p14
   have y4:=udh q b.n0
   have z6:=udt q b.n3
   have H5:=uAT0 q duo
   have j7:=uAT2 q duo
   have h4:=uAgq q duo
   have J2:=uAvV q band
   have F5:=uAvW q
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvq (z:=q) a8 a10 a17 a19 y5 p6 z0 I4 p0 p2 y9 y8 w5 p3 w8 D2 j2 (ujJ q y1 pos) (ugM q bad) S3 h6 z4 y3 S4 J4 y6 H7 z1 h5 y2 z3 z5 y7 y4 z6 H5 j7 h4 J2 F5
   ·exact uBvr (z:=q) a8 a10 a17 a19 y5 p6 z0 p0 p2 y9 y8 w5 w8 j2 (ujK q y1 neg) (ugM q bad) S3 h6 z4 y3 S4 J4 y6 H7 z1 h5 y2 z3 z5 y7 w2 y4 z6 H5 j7 h4 J2
theorem uDfe {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 16 d C S74->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 16 d C->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have I3:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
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
 have y1:=rebate.1.1
 norm_num at y1
 have w1:=rebate.1.2
 norm_num at w1
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have y5:=udf q b.p15
 have z0:=udr q b.p10
 have p7:=ug9 q b.p12
 have y9:=ueo q b.p11
 have S1:=uwd q b.r2
 have y8:=ueR q b.p17
 have w5:=up9 q cut
 have p3:=uuD q mn
 have w4:=uiy q b.r0
 have L6:=uoP q b.r1
 have L3:=uiz q b.r3
 have I5:=uAZn q b.s
 have z4:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have z8:=uf5 q (le_refl 0)
 have w6:=ui6 q ht
 have y6:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have p5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have H8:=ujf q b.p13
 have L8:=uhS q b.p13
 have y7:=ueI q band.xx
 have w2:=ueC q b.p14
 have j4:=uuE q rfl
 have w7:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z6:=udt q b.n3
 have J8:=give15 q (by simpa only [q,y0] using duo)
 have H9:=give19 q (by simpa only [q,y0] using duo)
 have j6:=give20 q (by simpa only [q,y0] using duo)
 have L0:=uATo q (by simpa only [q,y0] using duo)
 have Q4:=uCJC q (by simpa only [q,y0] using duo) rfl (by norm_num [q])
 have L4:=uCKC q (by simpa only [q,y0] using duo)
 have D4:=uCKP q (by simpa only [q,y0] using duo) rfl (by norm_num [q])
 have Q5:=uCKS q (by simpa only [q,y0] using duo) rfl
 have V1:=uCKd q (by simpa only [q,y0] using spduo) rfl (by norm_num [q])
 have L5:=uAT8 q (by simpa only [q,y0] using duo)
 have I2:=uwv q I3
 have w9:=uqG q geo.tr.1
 have H6:=uyi q band
 have C1:=u2A q geo.tr.1
 have C6:=uAev q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6m (z:=q) (payR3011509000 q (by simpa only [q,y0] using duo)) (ueI q band.xx) (give15 q (by simpa only [q,y0] using duo)) (BF9634 q band) (BF9053 q band) (uqA q b.hz) L4 (guard77x9640 q gate.nqFour76) p5 (uCFW q band) z1 a8 a10 a19 y5 z0 p7 y9 S1 y8 w5 p3 w4 L6 (urw q w1 pos) (ujJ q y1 pos) (ugS q bad) z4 y3 z8 w6 y6 y2 (ubz q pos) z3 z5 H8 w7 y4 z6 j6 Q5 L5 H6 w9
  ·exact uB6n (z:=q) (payR3011509000 q (by simpa only [q,y0] using duo)) (ueI q band.xx) (ueC q b.p14) (give15 q (by simpa only [q,y0] using duo)) (atom6800014 q gate.new6800014) (joint80 q band) (BF186313 q band) (uCFW q band) a8 (BF9053 q band) z1 a10 a19 y5 z0 y9 y8 w5 p3 w4 (urx q w1 neg) (ujK q y1 neg) (ugS q bad) z4 y3 z8 w6 y6 y2 z3 w7 y4 z6 j6 L0 Q5 H6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6o (z:=q) (payR23011397000 q (by simpa only [q,y0] using duo)) (payR3011509000 q (by simpa only [q,y0] using duo)) (ueh q b.n1) (give15 q (by simpa only [q,y0] using duo)) z4 z8 L5 (LF5139 q (by simpa only [q,y0] using duo)) j6 H6 a9 a20 y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (uf9 q bad) y3 w6 y6 z1 y2 z5 y7 j4 y4 H9 Q4 L4
  ·exact uB6p (z:=q) (payR3011509000 q (by simpa only [q,y0] using duo)) L5 (guard77x9642 q gate.cross22) (guard77x9640 q gate.nqFour76) (atom18 q gate.short63) J8 (BF9053 q band) (uqA q b.hz) L4 (LF5139 q (by simpa only [q,y0] using duo)) w5 z8 j6 H6 a9 a20 y5 z0 y9 y8 w4 (urx q w1 neg) (ujK q y1 neg) (uf9 q bad) z4 y3 w6 y6 z1 y2 z3 y7 w2 j4 y4 w0 H9 Q4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6q (z:=q) (payR23011397000 q (by simpa only [q,y0] using duo)) (payR3011509000 q (by simpa only [q,y0] using duo)) (payR3013747000 q (by simpa only [q,y0] using duo)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) z8 z1 H9 (LF5139 q (by simpa only [q,y0] using duo)) a12 a13 (atom34 q bad) y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) y3 y6 y2 z5 y7 j4 y4 z6 J8 j6 L0 D4
  ·exact uB6r (z:=q) (uuD q mn) (payR23011397000 q (by simpa only [q,y0] using duo)) (payR3011509000 q (by simpa only [q,y0] using duo)) (payR3013747000 q (by simpa only [q,y0] using duo)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) z8 z1 H9 (LF5139 q (by simpa only [q,y0] using duo)) a12 a13 (atom34 q bad) y5 z0 y9 y8 w5 w4 (urx q w1 neg) (ujK q y1 neg) z4 y3 y6 y2 z3 y7 j4 y4 z6 J8 j6 L0 D4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6s (z:=q) (ug9 q b.p12) (uwd q b.r2) (uiy q b.r0) (uoP q b.r1) (payR23011397000 q (by simpa only [q,y0] using duo)) (payR3011509000 q (by simpa only [q,y0] using duo)) (udY q b.p16) (give15 q (by simpa only [q,y0] using duo)) (uqG q geo.tr.1) (uAvQ q geo.tr.2) (uws q geo.tr.1) (usA q geo.tr.2) (BF186313 q band) (guard77x9642 q gate.cross22) (BF9053 q band) (uqA q b.hz) (uCFW q band) z6 L4 (guard77x9640 q gate.nqFour76) a8 a9 a19 a20 y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ugA q bad) z4 y3 z8 w6 y6 z1 y2 (ubz q pos) z5 y7 w7 y4 H9 j6 Q5 L5 H6
  ·exact uB6t (z:=q) (payR23011397000 q (by simpa only [q,y0] using duo)) (payR3011509000 q (by simpa only [q,y0] using duo)) (ueC q b.p14) (udt q b.n3) (give15 q (by simpa only [q,y0] using duo)) (BF186313 q band) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (uCFW q band) z8 (BF9053 q band) a8 a9 a19 a20 y5 z0 y9 y8 w5 p3 w4 (urx q w1 neg) (ujK q y1 neg) (ugA q bad) z4 y3 w6 y6 z1 y2 z3 y7 w7 y4 H9 j6 L4 Q5 L5 H6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6u (z:=q) (atom20 q gate.wr72) (payR3011509000 q (by simpa only [q,y0] using duo)) (atom8 q gate.cross15) j4 a9 Q4 a12 z8 H6 (LF5139 q (by simpa only [q,y0] using duo)) (atom11 q gate.crossFour73) y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ugL q bad) y3 w6 y6 z1 y2 z5 y7 y4 H9 j6 L0 L4
  ·exact uB6v (z:=q) (atom20 q gate.wr72) (payR3011509000 q (by simpa only [q,y0] using duo)) (atom8 q gate.cross15) w2 j4 a9 Q4 a12 z8 H6 (LF5139 q (by simpa only [q,y0] using duo)) (atom11 q gate.crossFour73) y5 z0 y9 y8 w5 w4 (urx q w1 neg) (ujK q y1 neg) (ugL q bad) z4 y3 w6 y6 z1 y2 z3 y7 y4 H9 j6 L0 L4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6w (z:=q) (payR3011509000 q (by simpa only [q,y0] using duo)) (payR3013747000 q (by simpa only [q,y0] using duo)) (atom11130 q gate.crossEven73x77) (uyi q band) w0 L4 (uAvV q band) z8 z1 H9 (LF5139 q (by simpa only [q,y0] using duo)) a12 a13 y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ugK q bad) y3 y6 y2 z5 y7 j4 y4 z6 J8 j6 L0 D4
  ·exact uB6x (z:=q) (payR3011509000 q (by simpa only [q,y0] using duo)) (payR3013747000 q (by simpa only [q,y0] using duo)) (atom11130 q gate.crossEven73x77) (uyi q band) w2 w0 L4 (uAvV q band) z8 z1 H9 (LF5139 q (by simpa only [q,y0] using duo)) a12 a13 y5 z0 y9 y8 w5 w4 (urx q w1 neg) (ujK q y1 neg) (ugK q bad) z4 y3 y6 y2 z3 y7 j4 y4 z6 J8 j6 L0 D4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB6y (z:=q) (payR23011397000 q (by simpa only [q,y0] using duo)) (payR3011509000 q (by simpa only [q,y0] using duo)) (payR3013747000 q (by simpa only [q,y0] using duo)) (atom8 q gate.cross15) w0 L4 (atom11130 q gate.crossEven73x77) (uyi q band) a13 z8 a12 y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ugJ q bad) y3 y6 z1 y2 z5 y7 j4 y4 z6 J8 j6 L0 D4
  ·exact uB6z (z:=q) (payR23011397000 q (by simpa only [q,y0] using duo)) (payR3011509000 q (by simpa only [q,y0] using duo)) (payR3013747000 q (by simpa only [q,y0] using duo)) (atom8 q gate.cross15) w0 L4 (atom11130 q gate.crossEven73x77) (uyi q band) a13 z8 w2 a12 y5 z0 y9 y8 w5 w4 (urx q w1 neg) (ujK q y1 neg) (ugJ q bad) z4 y3 y6 z1 y2 z3 y7 j4 y4 z6 J8 j6 L0 D4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB60 (z:=q) (payR3011509000 q (by simpa only [q,y0] using duo)) (ueI q band.xx) (give15 q (by simpa only [q,y0] using duo)) (BF186313 q band) (BF9053 q band) L4 (guard77x9640 q gate.nqFour76) (uqA q b.hz) (BF9634 q band) z1 (BF8035 q band) a8 a10 a19 y5 z0 p7 y9 S1 y8 w5 p3 w4 L6 (urw q w1 pos) (ujJ q y1 pos) (ugC q bad) z4 y3 z8 w6 y6 y2 (ubz q pos) z3 p5 z5 H8 w7 y4 z6 j6 Q5 L5 H6 w9
  ·exact uB61 (z:=q) (payR3011509000 q (by simpa only [q,y0] using duo)) (ueI q band.xx) (ueC q b.p14) (give15 q (by simpa only [q,y0] using duo)) (BF186313 q band) L4 (guard77x9640 q gate.nqFour76) (uqA q b.hz) (BF9634 q band) C6 (BF9053 q band) z1 (BF8035 q band) a8 a10 a19 y5 z0 p7 y9 S1 y8 w5 p3 w4 L6 (urx q w1 neg) (ujK q y1 neg) (ugC q bad) z4 y3 z8 w6 y6 y2 z3 p5 z5 L8 w7 y4 z6 j6 L0 Q5 L5 I2 H6 C1 C6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB62 (z:=q) (atom11 q gate.crossFour73) (payR23011397000 q (by simpa only [q,y0] using duo)) (uf5 q (le_refl 0)) (payR3011509000 q (by simpa only [q,y0] using duo)) (payR3013747000 q (by simpa only [q,y0] using duo)) a12 z1 j6 (LF5139 q (by simpa only [q,y0] using duo)) a13 y9 y8 w5 p3 w4 (urw q w1 pos) (ujJ q y1 pos) (ugE q bad) y3 w6 y6 y2 (ubz q pos) z3 y7 j4 y4 H9 L0 Q4 L4 D4
  ·exact uB63 (z:=q) (payR23011397000 q (by simpa only [q,y0] using duo)) (payR3011509000 q (by simpa only [q,y0] using duo)) (payR3013747000 q (by simpa only [q,y0] using duo)) a12 y9 w4 z8 z1 j6 (LF5139 q (by simpa only [q,y0] using duo)) (atom11 q gate.crossFour73) a13 y8 w5 p3 L3 (urx q w1 neg) (ujK q y1 neg) (ugE q bad) y3 w6 y6 y2 z3 L8 y7 j4 y4 H9 L0 Q4 L4 D4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtq (z:=q) (payR23011397000 q (by simpa only [q,y0] using duo)) (payR23020149000 q (by simpa only [q,y0] using duo)) (payR3011509000 q (by simpa only [q,y0] using duo)) (ueb q band.cap) (ud3 q b.p8) (ueI q band.xx) (give15 q (by simpa only [q,y0] using duo)) a10 (BF9053 q band) (guard77x9640 q gate.nqFour76) y5 z0 p7 S1 L6 L3 z8 p5 (uqA q b.hz) j6 I2 (usA q geo.tr.2) C1 (uAvV q band) a8 a19 y9 y8 w5 p3 w4 (urw q w1 pos) (ujJ q y1 pos) (ugB q bad) y3 w6 y6 y2 (ubz q pos) z3 y4 z6 L4 L5
  ·exact uBtr (z:=q) (atom10 q gate.crossFour68) (payR23011397000 q (by simpa only [q,y0] using duo)) (payR23020149000 q (by simpa only [q,y0] using duo)) (payR3011509000 q (by simpa only [q,y0] using duo)) (ueb q band.cap) (ueI q band.xx) (ueC q b.p14) (give15 q (by simpa only [q,y0] using duo)) (BF9053 q band) (guard77x9640 q gate.nqFour76) y5 z0 z4 z8 (uqA q b.hz) j6 (uAvV q band) a8 a19 y9 y8 w5 p3 w4 L3 (urx q w1 neg) (ujK q y1 neg) (ugB q bad) y3 w6 y6 y2 z3 L8 y4 z6 L4 L5
 ·by_contra! bad
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB64 (z:=q) (payR23011397000 q (by simpa only [q,y0] using duo)) (payR23020149000 q (by simpa only [q,y0] using duo)) (payR3011509000 q (by simpa only [q,y0] using duo)) a10 z6 J8 (BF186323 q band) a11 (guard77x9642 q gate.cross22) (BF9053 q band) (uqA q b.hz) L4 (atom4823 q j8) (guard77x9640 q gate.nqFour76) y8 a19 z4 z8 a8 L5 (LF5139 q (by simpa only [q,y0] using duo)) (BF8038 q band) a9 a20 y5 z0 y9 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ulDWide q b.n3 j0) (uhRWide q b.n3 j8) y3 w6 y6 z1 y2 (ubz q pos) z5 y7 j4 y4 w0 H9 V1
  ·exact uB65 (z:=q) (payR23011397000 q (by simpa only [q,y0] using duo)) (payR23020149000 q (by simpa only [q,y0] using duo)) (payR3011509000 q (by simpa only [q,y0] using duo)) a10 a11 z6 J8 (BF186323 q band) (guard77x9642 q gate.cross22) (uqA q b.hz) (atom4823 q j8) (guard77x9640 q gate.nqFour76) (BF9053 q band) z1 L4 a8 L5 (LF6239 q (by simpa only [q,y0] using duo)) y8 z8 L0 (uhRWide q b.n3 j8) w5 (LF5139 q (by simpa only [q,y0] using duo)) (BF8038 q band) a9 a19 a20 y5 z0 y9 w4 (urx q w1 neg) (ujK q y1 neg) I5 (ulDWide q b.n3 j0) z4 y3 w6 y6 y2 z3 z5 y7 w2 j4 y4 w0 H9 V1
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB66 (z:=q) (payR3011509000 q (by simpa only [q,y0] using duo)) (payR3013747000 q (by simpa only [q,y0] using duo)) (guard77x9640 q gate.nqFour76) a10 y8 z1 z6 L0 L4 a13 w4 z8 z3 (BF8047 q band) (atom11 q gate.crossFour73) a12 y5 z0 y9 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (umf q badR) y3 w6 y6 y2 (ubz q pos) z5 y7 j4 y4 J8 H9 j6 D4
  ·exact uB67 (z:=q) (payR3011509000 q (by simpa only [q,y0] using duo)) (payR3013747000 q (by simpa only [q,y0] using duo)) (guard77x9640 q gate.nqFour76) a10 z1 z6 L0 L4 a13 z8 (BF8047 q band) (atom11 q gate.crossFour73) a12 y5 z0 y9 y8 w5 p3 w4 (urx q w1 neg) (ujK q y1 neg) (umf q badR) y3 w6 y6 y2 z3 y7 j4 y4 J8 H9 j6 D4
theorem uCYR {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 16 d C S74->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 16 d C->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have y1:=rebate.1.1
 norm_num at y1
 have w1:=rebate.1.2
 norm_num at w1
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a43:=atom43 q fit.area
 have y5:=udf q b.p15
 have p6:=ue8 q r.r3
 have z0:=udr q b.p10
 have p0:=ud8 q r.r0
 have p2:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w5:=up9 q cut
 have p3:=uuD q mn
 have w8:=ueE q r.r6
 have z4:=uej q band.cc
 have y3:=udW q r.dn
 have J0:=ujr q S0
 have z8:=uf5 q r.tn
 have y6:=udy q r.un
 have S8:=ujs q r.ixn
 have h0:=ufd q r.ha
 have z1:=ueb q band.cap
 have h3:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have z5:=ud3 q b.p8
 have y7:=ueI q band.xx
 have w2:=ueC q b.p14
 have w7:=ug5 q rfl
 have K7:=uqA q b.hz
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z6:=udt q b.n3
 have J8:=give15 q duo
 have H9:=give19 q duo
 have j6:=give20 q duo
 have L0:=uATo q duo
 have X8:=uAxD q duo
 have I1:=uCLH q duo
 have D9:=uAgI q duo
 have L5:=uAT8 q duo
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvs (z:=q) (payR23011397000 q duo) (payR23020149000 q duo) (ugu q r.ht) (payR3013747000 q duo) (udt q b.n3) (ugD78a q mv.dn mv.tn (p1 mv.dn bad)) w8 z3 (guard77x9640 q gate.nqFour76) p6 z4 (uiY q bound) S8 h0 h3 (LF5139 q duo) (atom11 q gate.crossFour73) y5 z0 p0 p2 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ugDOld77 q mv.dn mv.tn (p1 mv.dn bad)) y3 y6 z1 y2 (ubz q pos) z5 y7 y4 w0 H9 j6 L0 I1
  ·exact uBvt (z:=q) (payR23011397000 q duo) (payR23020149000 q duo) (ugD78a q mv.dn mv.tn (p1 mv.dn bad)) (payR3013747000 q duo) z4 (ugu q r.ht) z6 L5 (ugD77a q mv.dn mv.tn (p1 mv.dn bad)) (lift78x231400 q prices) (guard77x9640 q gate.nqFour76) (LF5139 q duo) (atom11 q gate.crossFour73) y5 p6 p0 p2 w5 p3 w8 (urx q w1 neg) (ujK q y1 neg) (ugDOld77 q mv.dn mv.tn (p1 mv.dn bad)) y3 y6 h0 z1 h3 y2 z3 y7 y4 w0 H9 j6 L0 I1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvu (z:=q) a8 a19 y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ugb q bad) y3 J0 y6 z1 y2 z5 y7 w7 w0 z6 J8 j6
  ·exact uBvv (z:=q) a8 a19 y5 z0 y9 y8 w8 (urx q w1 neg) (ujK q y1 neg) (ugb q bad) z4 y3 J0 y6 S8 z1 y2 z3 y7 w2 w7 w0 z6 J8 j6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBvw (z:=q) (payR23011397000 q duo) (payR23020149000 q duo) (uej q band.cc) (payR3011678000 q prices) (payR3022037000 q prices) (payR32012271001 q duo) (LF6177 q prices) (guard77x9640 q gate.nqFour76) a8 a11 (atom27 q fit.size) (uuE q rfl) y4 w0 z6 L0 (uCJC q duo rfl (by norm_num [q,ht,hu])) (uCKC q duo) (LF5139 q duo) (LF6256 q prices) (uAvV q band) (unh q r.bn) y6 z1 J8 (atom9 q gate.crossPlus73) (p4 q fit.range) a19 a43 y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) y3 J0 z8 y2 z5 y7 w7 K7 H9 j6 X8 D9 L5 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBvx (z:=q) (payR23011397000 q duo) (payR23020149000 q duo) (payR3011678000 q prices) (payR32012271001 q duo) (LF6177 q prices) w2 w0 z6 (uCKC q duo) (LF6239 q duo) (LF6256 q prices) (guard77x9640 q gate.nqFour76) (uAvV q band) w5 p3 (uiy q b.r0) (unh q r.bn) z8 (atom9 q gate.crossPlus73) L5 (p4 q fit.range) a19 a43 y5 z0 y9 y8 w8 (urx q w1 neg) (ujK q y1 neg) z4 y3 J0 y6 S8 z1 y2 z3 y7 w7 K7 J8 H9 j6 X8 D9 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have w1:=rebate.1.2
   norm_num at w1
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q z2
   have a19:=atom19 q gate.short41b
   have a20:=atom20 q gate.wr72
   have a46:=atom46 q fit.high
   have y5:=udf q b.p15
   have p6:=ue8 q r.r3
   have z0:=udr q b.p10
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have y9:=ueo q b.p11
   have w5:=up9 q cut
   have p3:=uuD q mn
   have w8:=ueE q r.r6
   have S3:=unh q r.bn
   have h6:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have J3:=uiY q bound
   have L7:=uid q gm
   have J4:=ugu q r.ht
   have y6:=udy q r.un
   have H7:=uiE q gn
   have h0:=ufd q r.ha
   have L1:=ug3 q jn
   have z1:=ueb q band.cap
   have S9:=umJ q ln
   have h5:=uge q lm
   have h3:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z5:=ud3 q b.p8
   have y7:=ueI q band.xx
   have w2:=ueC q b.p14
   have y4:=udh q b.n0
   have w0:=ueh q b.n1
   have H9:=give19 q duo
   have j6:=give20 q duo
   have L0:=uATo q duo
   have X8:=uAxD q duo
   have D9:=uAgI q duo
   have L5:=uAT8 q duo
   have H6:=uyi q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBvy (z:=q) (payR23011397000 q duo) (uf5 q r.tn) (payR3011678000 q prices) (payR3022037000 q prices) (payR32012271001 q duo) (udt q b.n3) (atom792411 q z2) (atom35 q fit.volume) (ug9 q b.p12) (uiy q b.r0) (uk5 q r.r7) (ujf q b.p13) (atom4819 q bad9) (atom180567 q z2) (boost77x241038 q prices) (BF9002 q geo.tr.1) (BF9053 q band) (atom0 q bad5) (ueR q b.p17) J4 (guard77x9642 q gate.cross22) (BF9634 q band) (BF186313 q band) (atom11 q gate.crossFour73) (LF6166 q prices) (LF6177 q prices) (LF6256 q prices) a10 p0 p2 S3 z4 y6 z1 a9 (give15 q duo) L0 (uge q lm) (uiE q gn) a19 j6 (atom4 q bad2) p6 a20 H9 (p4 q fit.range) H6 (atom5 q bad0) a8 a17 a46 y5 z0 y9 w5 p3 w8 (urw q w1 pos) (ujJ q y1 pos) h6 y3 J3 L7 h0 L1 S9 h3 y2 z3 z5 y7 w2 y4 w0 X8 D9 L5
   ·exact uBvz (z:=q) (payR23011397000 q duo) (payR23020149000 q duo) (uf5 q r.tn) (payR3011509000 q duo) (payR3011678000 q prices) (payR3013747000 q duo) (payR3022037000 q prices) (payR32012271001 q duo) (ueh q b.n1) (udt q b.n3) (atom11 q gate.crossFour73) S9 (boost77x241038 q prices) (LF6256 q prices) (guard77x9642 q gate.cross22) (BF9634 q band) (BF186313 q band) a8 (ueR q b.p17) w2 (give15 q duo) (LF6166 q prices) (LF6177 q prices) (BF9053 q band) (atom0 q bad5) (atom4 q bad2) (atom5 q bad0) a9 a10 a17 a19 a20 y5 p6 z0 p0 p2 w5 p3 w8 (urx q w1 neg) (ujK q y1 neg) S3 h6 z4 y3 J3 L7 J4 y6 H7 L1 z1 h5 y2 z3 z5 y7 y4 H9 j6 L0 D9 L5 H6
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have w1:=rebate.1.2
   norm_num at w1
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q z2
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
   have y5:=udf q b.p15
   have z0:=udr q b.p10
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have y9:=ueo q b.p11
   have y8:=ueR q b.p17
   have w5:=up9 q cut
   have p3:=uuD q mn
   have w8:=ueE q r.r6
   have S3:=unh q r.bn
   have h6:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have S4:=ulq q jt
   have y6:=udy q r.un
   have H7:=uiE q gn
   have L1:=ug3 q jn
   have z1:=ueb q band.cap
   have h5:=uge q lm
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z5:=ud3 q b.p8
   have y4:=udh q b.n0
   have z6:=udt q b.n3
   have j6:=give20 q duo
   have L0:=uATo q duo
   have D9:=uAgI q duo
   have L5:=uAT8 q duo
   have H6:=uyi q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBv0 (z:=q) (payR23011397000 q duo) (payR32012271001 q duo) (atom35 q fit.volume) (atom6800005 q gate.new6800005) (atom6800014 q gate.new6800014) (BF186313 q band) (ugu q r.ht) (uqA q b.hz) (LF6177 q prices) (BF9634 q band) (LF5140 q prices) (LF6166 q prices) (guard77x9640 q gate.nqFour76) (uCFW q band) a8 a9 a10 a17 a19 a43 y5 z0 p0 p2 y9 y8 w5 p3 w8 (urw q w1 pos) (ujJ q y1 pos) (ugM q bad) S3 h6 z4 y3 S4 y6 H7 L1 z1 h5 y2 (ubz q pos) z3 z5 y4 z6 j6 D9 L5 H6
   ·exact uBv1 (z:=q) (payR23011397000 q duo) (ujr q S0) (payR3011509000 q duo) (ueC q b.p14) (ug5 q rfl) (atom35 q fit.volume) (uiy q b.r0) (BF186313 q band) (ugu q r.ht) (uqA q b.hz) (BF9634 q band) (ueI q band.xx) L5 (LF5140 q prices) (LF6166 q prices) (LF6177 q prices) (LF6239 q duo) (guard77x9640 q gate.nqFour76) (uCFW q band) (BF9053 q band) a10 a17 a19 a43 y5 z0 p0 p2 y9 y8 w5 w8 (urx q w1 neg) (ujK q y1 neg) (ugM q bad) S3 h6 z4 y3 S4 y6 H7 L1 z1 h5 y2 z3 z5 y4 z6 j6 L0 D9 H6
end ProximityPrize.SubmissionBinaryLower.ucl
