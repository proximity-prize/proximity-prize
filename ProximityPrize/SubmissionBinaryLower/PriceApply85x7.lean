import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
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
private theorem j2 {x t a i:ℚ} (h:0<=x) (g:1640000<144*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 90000000
private theorem j1 (q:Site74) (h:q.x1+3*(q.x4+q.x5)<=348200):F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem H6 (q:Site74) (h:q.x4+q.x5<=20272):F5043 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem p1 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem uDfk {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 256 d C S74->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 256 d C->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have p6:=rebate.1.2
 norm_num at p6
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have y6:=udf q b.p15
 have y8:=udr q b.p10
 have j7:=ug9 q b.p12
 have z2:=ueo q b.p11
 have y9:=ueR q b.p17
 have w2:=uiy q b.r0
 have L2:=uiz q b.r3
 have w4:=um2 q cut
 have w5:=upi q mn
 have S5:=ury q ri
 have w8:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have w3:=uf5 q (le_refl 0)
 have w1:=ui6 q ht
 have y7:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have L5:=ujf q b.p13
 have L1:=uhS q b.p13
 have z7:=ueI q band.xx
 have w6:=ueC q b.p14
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z4:=udt q b.n3
 have h0:=give25 q (by simpa only [q,y0] using prices)
 have h3:=give27 q (by simpa only [q,y0] using prices)
 have C6:=give41 q (by simpa only [q,y0] using prices)
 have C9:=give96 q (by simpa only [q,y0] using spduo)
 have H9:=uATu q (by simpa only [q,y0] using prices)
 have J5:=uAAs q (by simpa only [q,y0] using prices)
 have J8:=uAT4 q (by simpa only [q,y0] using prices)
 have p4:=uAAw q (by simpa only [q,y0] using prices)
 have J4:=uqG q geo.tr.1
 have H3:=uAFE q band
 have H7:=uvs q geo.tr.1
 have h9:=u0M q geo.tr.2
 have H0:=uAex q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBme (z:=q) (boost77x197810 q (by simpa only [q,y0] using prices)) (ui6 q ht) a19 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (ugS q bad) y3 y7 z1 y2 z5 z7 y4 z4 C6 J5
  ·exact uBmf (z:=q) (boost77x197810 q (by simpa only [q,y0] using prices)) (ui6 q ht) a19 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugS q bad) y3 y7 z1 y2 z3 z7 y4 z4 C6 J5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmh (z:=q) (uoP q b.r1) (uiz q b.r3) (boost77x197810 q (by simpa only [q,y0] using prices)) (boost77x241084 q (by simpa only [q,y0] using prices)) (payR3016182000 q (by simpa only [q,y0] using prices)) (udY q b.p16) j7 w2 L5 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9032 q band) a18 h9 H0 (BF9003 q geo.tr.2) a20 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (uf9 q bad) w8 y3 w3 y7 y2 (ubz q pos) j5 z5 z7 w6 y4 w0 h0 h3 J8 p4 H0 H3 H7 h9
  ·exact uBmi (z:=q) (boost77x197810 q (by simpa only [q,y0] using prices)) (boost77x241084 q (by simpa only [q,y0] using prices)) (payR3016182000 q (by simpa only [q,y0] using prices)) (bandU791414 q band) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) a18 L1 L2 J4 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9003 q geo.tr.2) (BF9032 q band) (BF9065 q band) (BF9066 q band) a20 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (uf9 q bad) w8 y3 w3 y7 y2 z3 z7 y4 w0 h0 h3 J8 p4 H0 H3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmj (z:=q) w0 (lift78x231900 q (by simpa only [q,y0] using prices)) a29 w8 (BF9066 q band) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (LF6076 q (by simpa only [q,y0] using duo)) (LF6079 q (by simpa only [q,y0] using duo)) (atom12 q gate.cross3) y9 w3 j5 J4 h9 (BF9017 q gate.crossEven75) a13 (atom34 q bad) y6 y8 z2 w4 w5 (ujL q y1 pos) y3 w1 y7 z1 y2 (ubz q pos) z5 z7 w6 y4 z4 H9 J5
  ·exact uBmk (z:=q) a29 (atom11130 q gate.crossEven73x77) (lift78x231900 q (by simpa only [q,y0] using prices)) w8 w0 (uCFE q band) (atom12 q gate.cross3) (LF6076 q (by simpa only [q,y0] using duo)) a13 (atom34 q bad) y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) y3 w1 y7 z1 y2 z3 z7 w6 y4 z4 H9 J5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBml (z:=q) (uoP q b.r1) (boost77x241084 q (by simpa only [q,y0] using prices)) (ui6 q ht) (payR3016182000 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) j7 L5 (boost77x197810 q (by simpa only [q,y0] using prices)) h9 (guard77x9642 q gate.cross22) w2 z3 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9032 q band) y9 w8 j5 h0 h3 J8 (LF6075 q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFE q band) H3 a18 a20 a29 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugA q bad) y3 w3 y7 z1 y2 (ubz q pos) z5 z7 y4 J5 p4
  ·exact uBmm (z:=q) (ui6 q ht) (payR3016182000 q (by simpa only [q,y0] using prices)) (boost77x197810 q (by simpa only [q,y0] using prices)) (boost77x241084 q (by simpa only [q,y0] using prices)) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9032 q band) (LF6075 q (by simpa only [q,y0] using prices)) (uCFE q band) a18 w8 h3 w6 h0 H3 a20 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugA q bad) y3 w3 y7 z1 y2 z3 z7 y4 J5 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmn (z:=q) (boost77x197810 q (by simpa only [q,y0] using prices)) (payR23023340001 q (by simpa only [q,y0] using duo)) (payR3016182000 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) w8 w1 (ubz q pos) j5 (boost77x241086 q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) (BF9066 q band) (split145014 q gate.cross145014) H9 (LF6074 q (by simpa only [q,y0] using duo)) (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) w3 h3 h0 H0 (atom11 q gate.crossFour73) a13 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (ugL q bad) y3 y7 z1 y2 z5 z7 y4 w0 J8 p4
  ·exact uBmo (z:=q) (boost77x197810 q (by simpa only [q,y0] using prices)) (payR23023340001 q (by simpa only [q,y0] using duo)) (payR3016182000 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) w1 (boost77x241086 q (by simpa only [q,y0] using prices)) H9 (LF6074 q (by simpa only [q,y0] using duo)) (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) w3 h3 h0 H0 (atom11 q gate.crossFour73) a13 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugL q bad) y3 y7 z1 y2 z3 z7 y4 w0 J8 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmp (z:=q) (ug9 q b.p12) (uiy q b.r0) (uoP q b.r1) (boost77x241086 q (by simpa only [q,y0] using prices)) (payR3016182000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (ujf q b.p13) h0 (lift78x231900 q (by simpa only [q,y0] using prices)) (uAFG q band) a29 w3 h3 p4 (atom11130 q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (uAes q band) (uCFE q band) j5 w0 (LF6076 q (by simpa only [q,y0] using duo)) (LF6074 q (by simpa only [q,y0] using duo)) (atom12 q gate.cross3) y9 w8 (LF6075 q (by simpa only [q,y0] using prices)) J4 H3 H7 h9 (BF9017 q gate.crossEven75) a13 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugK q bad) y3 w1 y7 z1 y2 (ubz q pos) z5 z7 w6 y4 z4 H9 J5
  ·exact uBmq (z:=q) (boost77x241086 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (payR3016182000 q (by simpa only [q,y0] using prices)) (lift78x231900 q (by simpa only [q,y0] using prices)) (BF18176 q gate.crossEven75x77) j7 L5 (atom11130 q gate.crossEven73x77) w8 (LF6074 q (by simpa only [q,y0] using duo)) h0 (LF6075 q (by simpa only [q,y0] using prices)) h3 a29 L1 (LF6076 q (by simpa only [q,y0] using duo)) w0 (LF6077 q (by simpa only [q,y0] using duo)) j5 (atom12 q gate.cross3) (LF6078 q (by simpa only [q,y0] using duo)) J4 H3 H7 H0 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (2560+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (2560+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (BF9017 q gate.crossEven75) a13 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugK q bad) y3 w1 y7 z1 y2 z3 z7 w6 y4 z4 H9 J5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBms (z:=q) w0 (lift78x231900 q (by simpa only [q,y0] using prices)) (BF9032 q band) (BF9066 q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) w3 (LF6074 q (by simpa only [q,y0] using duo)) (BF9003 q geo.tr.2) j7 y9 j5 L5 (atom11130 q gate.crossEven73x77) (u2A q geo.tr.1) (atom12 q gate.cross3) w8 (LF6079 q (by simpa only [q,y0] using duo)) (LF6075 q (by simpa only [q,y0] using prices)) a29 (LF6076 q (by simpa only [q,y0] using duo)) H3 a13 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugJ q bad) y3 w1 y7 z1 y2 (ubz q pos) z5 z7 w6 y4 z4 H9 J5
  ·exact uBmt (z:=q) w0 h3 (LF6077 q (by simpa only [q,y0] using duo)) (lift78x231900 q (by simpa only [q,y0] using prices)) (lift78x182051 q (by simpa only [q,mul_zero,add_zero] using duo)) j7 j5 h0 (LF6074 q (by simpa only [q,y0] using duo)) (atom11130 q gate.crossEven73x77) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFE q band) (uAeu q geo.tr.1) (atom12 q gate.cross3) w3 w8 (LF6079 q (by simpa only [q,y0] using duo)) (LF6075 q (by simpa only [q,y0] using prices)) L1 (LF6076 q (by simpa only [q,y0] using duo)) a29 J4 H3 H7 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9017 q gate.crossEven75) a13 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugJ q bad) y3 w1 y7 z1 y2 z3 z7 w6 y4 z4 H9 J5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmu (z:=q) (boost77x241084 q (by simpa only [q,y0] using prices)) (uej q band.cc) (payR3016182000 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) (bandU791414 q band) a18 y6 w1 (boost77x197810 q (by simpa only [q,y0] using prices)) a19 w2 (uoP q b.r1) (guard77x9642 q gate.cross22) (BF9032 q band) (uqA q b.hz) h0 h3 p4 (LF6075 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (BF9062 q band) (BF9002 q geo.tr.1) y8 a29 w6 H3 H7 h9 H0 a20 j7 z2 y9 w4 w5 (ujL q y1 pos) (ugC q bad) y3 w3 y7 z1 y2 (ubz q pos) j5 z5 L5 z7 y4 J5 J4
  ·exact uBmv (z:=q) (atom19 q gate.short41b) (payR23023340001 q (by simpa only [q,y0] using duo)) (payR3016182000 q (by simpa only [q,y0] using prices)) (udt q b.n3) a18 w1 (boost77x197810 q (by simpa only [q,y0] using prices)) (boost77x241084 q (by simpa only [q,y0] using prices)) (guard77x9642 q gate.cross22) (uqA q b.hz) h3 (guard77x9640 q gate.nqFour76) (BF9032 q band) h0 (LF6075 q (by simpa only [q,y0] using prices)) (LF6078 q (by simpa only [q,y0] using duo)) z5 (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (2560+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (2560+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) a20 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugC q bad) w8 y3 w3 y7 y2 z3 z7 w6 y4 J5 H0 H3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmw (z:=q) a13 a29 z2 y9 w2 w4 w5 (ujL q y1 pos) (ugE q bad) S5 y3 y7 z1 y2 (ubz q pos) z3 z7 y4 z4 H9 p4
  ·exact uBmx (z:=q) a13 a29 z2 y9 w2 L2 w4 w5 (ujM q y1 neg) (ugE q bad) S5 y3 y7 z1 y2 z3 L1 z7 y4 z4 H9 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtx (z:=q) (uf5 q (le_refl 0)) a19 a29 y6 y8 z2 y9 w2 w4 w5 (ujL q y1 pos) (ugB q bad) y3 y7 y2 z3 z7 y4 w0 z4 J8 p4
  ·exact uBty (z:=q) (uf5 q (le_refl 0)) a19 a29 z2 y9 w2 L2 w4 w5 (ujM q y1 neg) (ugB q bad) y3 y7 y2 z3 L1 z7 y4 w0 z4 J8 p4
 ·by_contra! bad
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmy (z:=q) (atom19 q gate.short41b) (payR3016182000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) a20 y9 J8 (atom4822 q j0) (atom4824 q h6) (guard77x9642 q gate.cross22) a29 (atom9 q gate.crossPlus73) p4 (LF5216 q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) a18 y6 y8 z2 w4 w5 (uARt q p6 pos) (ujL q y1 pos) (ulDWide q b.n3 j0) y3 w3 y7 z1 y2 (ubz q pos) z5 z7 w6 y4 w0 h3 C9
  ·exact uBmz (z:=q) (atom19 q gate.short41b) (payR3016182000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) J8 (atom4822 q j0) (atom4824 q h6) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) w8 h0 (uCFE q band) H3 a29 (atom9 q gate.crossPlus73) p4 (LF5216 q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) a18 y6 y8 z2 y9 w4 w5 (uARv q p6 neg) (ujM q y1 neg) (ulDWide q b.n3 j0) y3 w3 y7 z1 y2 z5 z7 w6 y4 w0 h3 C9
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm0 (z:=q) (atom140972 q gate.crossRear9) (uf5 q (le_refl 0)) (payR3016182000 q (by simpa only [q,y0] using prices)) (uAyV q (by simpa only [q,y0] using prices)) (LF6076 q (by simpa only [q,y0] using duo)) a13 a29 z2 y9 w2 w4 w5 (ujL q y1 pos) (ugj q badL) y3 y7 z1 y2 (ubz q pos) z3 z7 y4 w0 z4 H9 p4
  ·exact uBm1 (z:=q) (atom11 q gate.crossFour73) (ury q ri) (uf5 q (le_refl 0)) (payR3016182000 q (by simpa only [q,y0] using prices)) w1 (uAyV q (by simpa only [q,y0] using prices)) a13 a29 z2 y9 w2 L2 w4 w5 (ujM q y1 neg) (ugj q badL) y3 y7 z1 y2 z3 L1 z7 y4 w0 z4 H9 p4
theorem uCYX {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 {heavy:ℚ} (hHeavy:0<=heavy) (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rich80:(∀ (d:Line53) (c79:ℤ),ub79 .g 256 d c79->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+c79*heavy))
 (rebate:ujI 256 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 256 d C S74->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 256 d C->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price80 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost heavy:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have p6:=rebate.1.2
 norm_num at p6
 have L7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a29:=atom29 q fine256
 have Q1:=urv q r.r2
 have y6:=udf q b.p15
 have j3:=ue8 q r.r3
 have y8:=udr q b.p10
 have j7:=ug9 q b.p12
 have p5:=ud8 q r.r0
 have p7:=uen q r.r4
 have z2:=ueo q b.p11
 have y9:=ueR q b.p17
 have p2:=ueE q r.r6
 have Q3:=uk5 q r.r7
 have w4:=um2 q cut
 have w5:=upi q mn
 have S5:=ury q ri
 have w8:=uej q band.cc
 have y3:=udW q r.dn
 have L9:=ujr q L7
 have w3:=uf5 q r.tn
 have H4:=ugu q r.ht
 have y7:=udy q r.un
 have S3:=ujs q r.ixn
 have j8:=ufd q r.ha
 have z1:=ueb q band.cap
 have j9:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have L5:=ujf q b.p13
 have L1:=uhS q b.p13
 have z7:=ueI q band.xx
 have w6:=ueC q b.p14
 have w9:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z4:=udt q b.n3
 have h0:=give25 q prices
 have h3:=give27 q prices
 have Q8:=uAwW q duo
 have M7:=uCJ7 q duo
 have J5:=uAAs q prices
 have N6:=uCL1 q duo
 have J8:=uAT4 q prices
 have G5:=uAgf q duo
 have K3:=uAy2 q duo
 have F4:=uCL6 q duo
 have p4:=uAAw q prices
 have K4:=uAzJ q prices
 have X1:=uAAn q geo.tr.2
 have J4:=uqG q geo.tr.1
 have D5:=u2A q geo.tr.1
 have S7:=uAes q band
 have X5:=uCFB q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtn (z:=q) (ug9 q b.p12) (ueR q b.p17) (payR23018574000 q prices) (ugD144 q bad) (ujr q L7) (uiN q b.p16) (ud3 q b.p8) (ujf q b.p13) (ug5 q rfl) (atom6800006 q gate.new6800006) (uqG q geo.tr.1) w3 (ugD147 q (j2 mv.dn bad)) (atom11 q gate.crossFour73) h3 (uAyV q prices) h0 S7 a10 a19 a29 y6 j3 p7 w4 w5 (ujL q y1 pos) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) H4 y7 j8 z1 j9 y2 (ubz q pos) z7 y4 w0 z4 p4
  ·exact uAto (z:=q) (payR23018574000 q prices) (ugD144 q bad) (ujr q L7) (ug5 q rfl) (atom6800006 q gate.new6800006) (atom6800015 q gate.new6800015) (shapeU791835 q band) w3 (ugD147 q (j2 mv.dn bad)) (atom11 q gate.crossFour73) h3 (uAyV q prices) h0 S7 a10 a19 a29 y6 j3 p5 p7 p2 w4 w5 (ujM q y1 neg) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) H4 y7 j8 z1 j9 y2 z3 z7 y4 w0 z4 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtp (z:=q) a19 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (ugb q bad) y3 w3 y7 z1 y2 z5 z7 w0 z4 p4
  ·exact uAtq (z:=q) a19 a29 y6 y8 z2 y9 p2 w4 w5 (ujM q y1 neg) (ugb q bad) y3 L9 w3 S3 z1 y2 z3 z7 w9 w0 z4 p4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwf (z:=q) (boost77x197810 q prices) (boost77x241084 q prices) (payR3016766000 q prices) (ueb q band.cap) (payR35000800000 q duo) (payR35000800001 q prices) (payR35000800007 q duo) (payR35000800011 q duo) (lift78x182051 q duo) (boost77x241131 q prices) (boost77x241250 q prices) (uAFG q band) (uCEi q band) (bandU791414 q band) (boost77x157615 q duo) (boost77x159494 q duo) (uwd q b.r2) (LF6078 q duo) (LF6087 q duo) (LF5204 q duo) D5 (BF9003 q geo.tr.2) (BF9033 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF6088 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6089 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6090 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(LF6091 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6092 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6093 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl (LF6094 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr ⟨⟨(LF6095 q J75 jf75 jp75),(LF6096 q J75 jf75 jp75)⟩,⟨(LF6097 q J75 jf75 jp75),(LF6098 q J75 jf75 jp75)⟩⟩))) w8 (LF5194 q duo) (u3s q boostT) (uAyV q prices) (uiy q b.r0) z3 (uoP q b.r1) w6 D5 (BF8004 q geo.tr.2) (BF8045 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF5195j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5196j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5197j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5198j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5199j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF5200j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5201j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5202j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr (LF5203j q J75 jf75 jp75)))) a19 a29 Q1 y6 y8 j7 z2 y9 w4 w5 (uARt q p6 pos) (ujL q y1 pos) S5 y3 L9 w3 y7 y2 (ubz q pos) j5 z5 L5 z7 w9 y4 w0 z4 h0 h3 Q8 M7 J5 N6 J8 G5 K3 F4 p4 K4 S7 J4 X5 (utf q b.n0 ⟨ht,bad⟩)
  ·exact uBwg (z:=q) (boost77x197810 q prices) (boost77x241084 q prices) (payR3016766000 q prices) (ueb q band.cap) (payR35000800000 q duo) (payR35000800001 q prices) (payR35000800007 q duo) (payR35000800011 q duo) N6 (boost77x159494 q duo) (boost77x241131 q prices) (boost77x241250 q prices) (atom790115 q bad.1) (uCFC q band) (BF8020 q mv.roof.sh) (BF9062 q band) (BF9065 q band) (BF9066 q band) (LF6087 q duo) (BF9033 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF6088 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6089 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6090 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(LF6091 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6092 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6093 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl (LF6094 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr ⟨⟨(LF6095 q J75 jf75 jp75),(LF6096 q J75 jf75 jp75)⟩,⟨(LF6097 q J75 jf75 jp75),(LF6098 q J75 jf75 jp75)⟩⟩))) (uwd q b.r2) (uiy q b.r0) (u3s q boostT) z5 (uiz q b.r3) (uAyV q prices) (uoP q b.r1) L5 (LF5204 q duo) (BF8045 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF5195j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5196j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5197j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5198j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5199j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF5200j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5201j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5202j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr (LF5203j q J75 jf75 jp75)))) a19 a29 y6 y8 j7 z2 y9 p2 Q3 w4 w5 (uARv q p6 neg) (ujM q y1 neg) w8 y3 L9 w3 y7 S3 y2 z3 j5 L1 z7 w6 w9 y4 w0 z4 h0 h3 Q8 M7 J5 J8 G5 K3 p4 K4 S7 D5 X1 (utf q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have y5:-345994028000+1100000*x 1+20000*(back+boost)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,workRich80 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have p6:=rebate.1.2
   norm_num at p6
   have a17:=atom17 q y5
   have a29:=atom29 q fine256
   have Q1:=urv q r.r2
   have y6:=udf q b.p15
   have j3:=ue8 q r.r3
   have y8:=udr q b.p10
   have K8:=uz4 q r.r5
   have j7:=ug9 q b.p12
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have y9:=ueR q b.p17
   have p2:=ueE q r.r6
   have w4:=um2 q cut
   have w5:=upi q mn
   have h4:=uft q boost0
   have y3:=udW q r.dn
   have H8:=uiY q bound
   have J0:=uiE q gn
   have j8:=ufd q r.ha
   have H5:=ug3 q jn
   have h5:=uge q lm
   have j9:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have j5:=uiN q b.p16
   have z5:=ud3 q b.p8
   have L5:=ujf q b.p13
   have z7:=ueI q band.xx
   have y4:=udh q b.n0
   have z4:=udt q b.n3
   have h3:=give27 q prices
   have Q8:=uAwW q duo
   have M4:=uCJl q duo
   have G5:=uAgf q duo
   have K3:=uAy2 q duo
   have p4:=uAAw q prices
   have K4:=uAzJ q prices
   have J4:=uqG q geo.tr.1
   have S7:=uAes q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwh (z:=q) (payR3016766000 q prices) (payR35000800001 q prices) (payR35000800007 q duo) (payR35000800011 q duo) (atom792431 q y5) (bandU791414 q band) (atom180607 q y5) (lift78x191298 q duo) (boost77x241131 q prices) (boost77x241250 q prices) (atom180591 q y5) (atom180627 q y5) (uej q band.cc) (LF6087 q duo) (BF9062 q band) (BF9066 q band) (boost77x157615 q duo) (BF9002 q geo.tr.1) (ueh q b.n1) (boost77x159494 q duo) (atom2 q bad3) (uADr q r.r1) p5 p2 (uk5 q r.r7) (uf5 q r.tn) z3 (atom4818 q bad8) (atom4821 q bad11) (LF6075 q prices) (LF6078 q duo) (u3s q boostT) (umJ q ln) (atom4817 q y5) (BF9003 q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF6088 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6089 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6090 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(LF6091 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6092 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6093 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl (LF6094 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr ⟨⟨(LF6095 q J75 jf75 jp75),(LF6096 q J75 jf75 jp75)⟩,⟨(LF6097 q J75 jf75 jp75),(LF6098 q J75 jf75 jp75)⟩⟩))) (uid q gm) (atom6 q bad6) (uAAs q prices) (atom7 q bad7) (LF5194 q duo) (LF5204 q duo) (give25 q prices) (BF8004 q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF5195j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5196j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5197j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5198j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5199j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF5200j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5201j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5202j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr (LF5203j q J75 jf75 jp75)))) (atom3 q (by dsimp only[q];linarith only[bad4,hHeavy])) a17 a29 Q1 y6 j3 y8 K8 j7 p7 y9 w4 w5 (uARt q p6 pos) (ujL q y1 pos) h4 y3 H8 J0 j8 H5 h5 j9 y2 (ubz q pos) j5 z5 L5 z7 y4 z4 h3 Q8 M4 G5 K3 p4 K4 S7 J4
   ·exact uBwi (z:=q) (payR3016766000 q prices) (payR35000800001 q prices) (payR35000800007 q duo) (payR35000800011 q duo) (payR38000800014 q rich80) (atom5900003 q bad4) (atom5900231 q fail80) (atom792431 q y5) (boost77x241131 q prices) (boost77x241250 q prices) (BF9062 q band) (BF9066 q band) (bandU791414 q band) (lift78x191298 q duo) (lift78x192298 q duo) (atom180607 q y5) (atom180627 q y5) (umJ q ln) (boost77x157615 q duo) (boost77x159494 q duo) (u3s q boostT) (atom4817 q y5) (uf5 q r.tn) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF6088 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6089 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6090 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(LF6091 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6092 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6093 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl (LF6094 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr ⟨⟨(LF6095 q J75 jf75 jp75),(LF6096 q J75 jf75 jp75)⟩,⟨(LF6097 q J75 jf75 jp75),(LF6098 q J75 jf75 jp75)⟩⟩))) y8 (uej q band.cc) z5 (uAAs q prices) (uid q gm) (atom6 q bad6) (atom7 q bad7) (ueC q b.p14) (ueh q b.n1) (LF5204 q duo) (give25 q prices) (BF8045 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(LF5195j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5196j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5197j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5198j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5199j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF5200j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5201j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5202j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr (LF5203j q J75 jf75 jp75)))) (atom3 q (by dsimp only[q];linarith only[bad4,hHeavy])) a17 a29 y6 j3 p5 p7 p2 w4 w5 (uARv q p6 neg) (ujM q y1 neg) h4 y3 H8 J0 j8 H5 h5 j9 y2 z3 z7 y4 z4 h3 Q8 M4 G5 K3 p4 K4 S7
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have p6:=rebate.1.2
   norm_num at p6
   have a17:=atom17 q y5
   have a19:=atom19 q gate.short41b
   have a29:=atom29 q fine256
   have y6:=udf q b.p15
   have j3:=ue8 q r.r3
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have p2:=ueE q r.r6
   have w4:=um2 q cut
   have w5:=upi q mn
   have S0:=unh q r.bn
   have h4:=uft q boost0
   have y3:=udW q r.dn
   have S9:=ulq q jt
   have y7:=udy q r.un
   have J0:=uiE q gn
   have j8:=ufd q r.ha
   have z1:=ueb q band.cap
   have h5:=uge q lm
   have j9:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z5:=ud3 q b.p8
   have z7:=ueI q band.xx
   have y4:=udh q b.n0
   have z4:=udt q b.n3
   have J5:=uAAs q prices
   have G5:=uAgf q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwj (z:=q) (udr q b.p10) (boost77x197810 q prices) (payR23023340001 q duo) (lift78x231900 q prices) (ugu q r.ht) (payR3016766000 q prices) (payR35000800011 q duo) a17 a19 a29 y6 j3 p5 p7 w4 w5 (uARt q p6 pos) (ujL q y1 pos) (ugM q bad) S0 h4 y3 S9 y7 J0 z1 h5 y2 z5 z7 y4 z4 J5 G5
   ·exact uBwk (z:=q) (atom10 q gate.crossFour68) (payR23023340001 q duo) (boost77x241084 q prices) (ugu q r.ht) (payR3016766000 q prices) (payR35000800011 q duo) a17 a19 a29 y6 j3 p5 p7 p2 w4 w5 (uARv q p6 neg) (ujM q y1 neg) (ugM q bad) h4 y3 S9 y7 J0 j8 z1 h5 j9 y2 z3 z7 y4 z4 J5 G5
theorem uDfl {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 256 d C S74->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 256 d C->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have y6:=udf q b.p15
 have y8:=udr q b.p10
 have j7:=ug9 q b.p12
 have z2:=ueo q b.p11
 have y9:=ueR q b.p17
 have w2:=uiy q b.r0
 have L2:=uiz q b.r3
 have w4:=um2 q cut
 have w5:=upi q mn
 have w8:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have w3:=uf5 q (le_refl 0)
 have w1:=ui6 q ht
 have y7:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have L5:=ujf q b.p13
 have L1:=uhS q b.p13
 have z7:=ueI q band.xx
 have w6:=ueC q b.p14
 have w9:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z4:=udt q b.n3
 have h0:=give25 q (by simpa only [q,y0] using prices)
 have h3:=give27 q (by simpa only [q,y0] using prices)
 have S4:=give82 q (by simpa only [q,y0] using duo) rfl
 have J1:=uAwd q (by simpa only [q,y0] using duo)
 have H9:=uATu q (by simpa only [q,y0] using prices)
 have J8:=uAT4 q (by simpa only [q,y0] using prices)
 have p4:=uAAw q (by simpa only [q,y0] using prices)
 have H3:=uAFE q band
 have H7:=uvs q geo.tr.1
 have h9:=u0M q geo.tr.2
 have H0:=uAex q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm3 (z:=q) w3 y4 (uAAs q (by simpa only [q,y0] using prices)) a19 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (ugS q bad) y3 w1 y7 z1 y2 z5 z7 z4 J1 p4
  ·exact uBm4 (z:=q) w3 y4 (uAAs q (by simpa only [q,y0] using prices)) a19 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugS q bad) y3 w1 y7 z1 y2 z3 z7 z4 J1 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm5 (z:=q) j7 L5 (guard77x9642 q gate.cross22) (back77x140697 q (by simpa only [q,y0] using duo)) (back77x140698 q (by simpa only [q,y0] using duo)) (u2A q geo.tr.1) w2 z3 (uAAs q (by simpa only [q,y0] using prices)) a18 z1 h9 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a9 a20 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (uf9 q bad) w8 y3 w3 w1 y7 y2 (ubz q pos) j5 z5 z7 w6 w9 y4 w0 h0 h3 S4 J8 p4 H0 H3 H7 h9
  ·exact uBm6 (z:=q) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (back77x140696 q (by simpa only [q,mul_zero,add_zero] using duo)) (back77x140697 q (by simpa only [q,mul_zero,add_zero] using duo)) (uAAs q (by simpa only [q,y0] using prices)) z5 w6 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a9 a20 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (uf9 q bad) w8 y3 w3 w1 y7 y2 z3 z7 w9 y4 w0 h0 h3 S4 p4 H0 H3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm7 (z:=q) w2 z3 w0 (lift78x231900 q (by simpa only [q,y0] using prices)) a29 (LF6075 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) j5 y9 w3 H7 h9 H0 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) z1 (uAAs q (by simpa only [q,y0] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 (atom34 q bad) y6 y8 z2 w4 w5 (ujL q y1 pos) y3 w1 y7 y2 (ubz q pos) z5 z7 w6 y4 z4 h0 J1 H9
  ·exact uBm8 (z:=q) w0 (lift78x231900 q (by simpa only [q,y0] using prices)) (BF9032 q band) (BF9065 q band) (BF9066 q band) z5 (LF6075 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) w3 w8 a29 H0 (BF9017 q gate.crossEven75) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) z1 (uAAs q (by simpa only [q,y0] using prices)) a13 (atom34 q bad) y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) y3 w1 y7 y2 z3 z7 w6 y4 z4 h0 J1 H9
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBm9 (z:=q) (uoP q b.r1) (boost77x241084 q (by simpa only [q,y0] using prices)) (ui6 q ht) (payR3016182000 q (by simpa only [q,y0] using prices)) j7 L5 (boost77x197810 q (by simpa only [q,y0] using prices)) h9 (guard77x9642 q gate.cross22) w2 z3 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9032 q band) a20 y9 w8 j5 h0 h3 J8 (LF6075 q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFE q band) H3 a29 (uAAs q (by simpa only [q,y0] using prices)) a9 a18 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugA q bad) y3 w3 y7 z1 y2 (ubz q pos) z5 z7 w9 y4 S4 J1 p4
  ·exact uBnA (z:=q) w1 (boost77x197810 q (by simpa only [q,y0] using prices)) (uAFG q band) a20 w8 z5 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a29 (uAAs q (by simpa only [q,y0] using prices)) a9 a18 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugA q bad) y3 w3 y7 z1 y2 z3 z7 w9 y4 S4 J1 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnB (z:=q) (payR3016182000 q (by simpa only [q,y0] using prices)) (ueC q b.p14) (ueh q b.n1) a29 (uAAs q (by simpa only [q,y0] using prices)) w8 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (atom12 q gate.cross3) p4 (give83 q (by simpa only [q,y0] using duo)) (atom11 q gate.crossFour73) a13 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (ugL q bad) y3 w3 y7 z1 y2 z5 z7 w9 y4 h3 S4 J1
  ·exact uBnC (z:=q) (payR3016182000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) a29 w8 (uAAs q (by simpa only [q,y0] using prices)) z5 w6 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (atom12 q gate.cross3) p4 (give83 q (by simpa only [q,y0] using duo)) (atom11 q gate.crossFour73) a13 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugL q bad) y3 w3 y7 z1 y2 z3 z7 w9 y4 h3 S4 J1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnE (z:=q) w2 z3 w0 (lift78x231900 q (by simpa only [q,y0] using prices)) h9 j7 j5 L5 (BF9002 q geo.tr.1) (LF6075 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) z1 (uAAs q (by simpa only [q,y0] using prices)) w3 y9 a29 w8 H3 H0 (BF9017 q gate.crossEven75) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (atom12 q gate.cross3) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugK q bad) y3 w1 y7 y2 (ubz q pos) z5 z7 w6 y4 z4 h0 J1 H9
  ·exact uBnF (z:=q) (boost77x241086 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3016182000 q (by simpa only [q,y0] using prices)) w0 (BF18176 q gate.crossEven75x77) (lift78x231900 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF6075 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) z1 (uAAs q (by simpa only [q,y0] using prices)) w8 w3 a29 z5 H3 H0 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9017 q gate.crossEven75) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (atom12 q gate.cross3) a13 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugK q bad) y3 w1 y7 y2 z3 z7 w6 y4 z4 h0 J1 H9
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnG (z:=q) (lift78x231900 q (by simpa only [q,y0] using prices)) (payJC443610 q (by simpa only [q,y0] using prices)) j7 L5 (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) y9 j5 (LF6075 q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) w3 a29 H0 (BF9017 q gate.crossEven75) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (atom12 q gate.cross3) z1 (uAAs q (by simpa only [q,y0] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugJ q bad) y3 w1 y7 y2 (ubz q pos) z5 z7 w6 y4 z4 h0 J1 H9
  ·exact uBnH (z:=q) w8 w0 (back77x140697 q (by simpa only [q,mul_zero,add_zero] using duo)) (lift78x231900 q (by simpa only [q,y0] using prices)) (rate78i8x149350 q (by simpa only [q,mul_zero,add_zero] using duo)) (LF6075 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) w3 z5 a29 H0 (BF9017 q gate.crossEven75) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (atom12 q gate.cross3) z1 (uAAs q (by simpa only [q,y0] using prices)) a13 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugJ q bad) y3 w1 y7 y2 z3 z7 w6 y4 z4 h0 J1 H9
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnI (z:=q) (uoP q b.r1) (boost77x241084 q (by simpa only [q,y0] using prices)) (uej q band.cc) (payR3016182000 q (by simpa only [q,y0] using prices)) (bandU791414 q band) a9 a18 (boost77x197810 q (by simpa only [q,y0] using prices)) j7 L5 (u2A q geo.tr.1) a19 (guard77x9642 q gate.cross22) (uqA q b.hz) h0 (LF6075 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) j5 y9 a29 H7 h9 H0 w3 (uAAs q (by simpa only [q,y0] using prices)) a20 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugC q bad) y3 w1 y7 z1 y2 (ubz q pos) z5 z7 y4 h3 J1 p4
  ·exact uBnJ (z:=q) (boost77x241084 q (by simpa only [q,y0] using prices)) (payR3016182000 q (by simpa only [q,y0] using prices)) (payR35001400003 q (by simpa only [q,y0] using duo)) (gridBand791129 q band) (bandU791414 q band) a18 (boost77x197810 q (by simpa only [q,y0] using prices)) (guard77x9642 q gate.cross22) (BF9065 q band) (uwd q b.r2) L5 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9032 q band) w8 (LF6075 q (by simpa only [q,y0] using prices)) a29 a19 z5 z4 h0 L1 j5 j7 (uoP q b.r1) H3 H7 h9 H0 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (BF9066 q band) w3 (uAAs q (by simpa only [q,y0] using prices)) a20 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugC q bad) y3 w1 y7 z1 y2 z3 z7 y4 h3 J1 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnK (z:=q) (atom11130 q gate.crossEven73x77) (payR3016182000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (payR35001400003 q (by simpa only [q,y0] using duo)) H9 (uAyV q (by simpa only [q,y0] using prices)) (uAAs q (by simpa only [q,y0] using prices)) (give83 q (by simpa only [q,y0] using duo)) a13 a29 z2 y9 w2 w4 w5 (ujL q y1 pos) (ugE q bad) y3 y7 z1 y2 (ubz q pos) z3 z7 w9 y4 z4 S4 J1 p4
  ·exact uBnL (z:=q) (atom11 q gate.crossFour73) (uf5 q (le_refl 0)) (payR3016182000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) H9 (uAyV q (by simpa only [q,y0] using prices)) (uAAs q (by simpa only [q,y0] using prices)) (give83 q (by simpa only [q,y0] using duo)) a13 a29 z2 y9 w2 L2 w4 w5 (ujM q y1 neg) (ugE q bad) y3 y7 z1 y2 z3 L1 z7 w9 y4 z4 S4 J1 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtz (z:=q) (uqA q b.hz) (ueh q b.n1) (payR35001400003 q (by simpa only [q,y0] using duo)) y6 y8 J8 (uAAs q (by simpa only [q,y0] using prices)) (uAyV q (by simpa only [q,y0] using prices)) (give83 q (by simpa only [q,y0] using duo)) a10 a19 a29 z2 y9 w2 w4 w5 (ujL q y1 pos) (ugB q bad) y3 w3 y7 y2 (ubz q pos) z3 z7 w9 y4 z4 S4 p4
  ·exact uBt0 (z:=q) (ueh q b.n1) (payR35001400003 q (by simpa only [q,y0] using duo)) (uqA q b.hz) (uAAs q (by simpa only [q,y0] using prices)) (uAyV q (by simpa only [q,y0] using prices)) (give83 q (by simpa only [q,y0] using duo)) a10 a19 a29 z2 y9 w2 L2 w4 w5 (ujM q y1 neg) (ugB q bad) y3 w3 y7 y2 z3 L1 z7 w9 y4 z4 S4 p4
 ·by_contra! bad
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnM (z:=q) (atom19 q gate.short41b) (payR3016182000 q (by simpa only [q,y0] using prices)) (payR35001400003 q (by simpa only [q,y0] using duo)) y6 (uoP q b.r1) z3 (uqA q b.hz) (atom4822 q j0) (atom4824 q h6) (guard77x9640 q gate.nqFour76) (back77x140696 q (by simpa only [q,mul_zero,add_zero] using duo)) w2 (ulDWide q b.n3 j0) (LF5216 q (by simpa only [q,y0] using spduo)) a29 p4 (give83 q (by simpa only [q,y0] using duo)) (p1 q h6 b.n3) a9 a18 a20 y8 j7 z2 y9 w4 w5 (ujL q y1 pos) (uhRWide q b.n3 L6) w8 y3 w3 w1 y7 z1 y2 (ubz q pos) j5 z5 L5 z7 w6 w9 y4 w0 h0 h3 S4 J8 H0 H3 H7 h9
  ·exact uBnN (z:=q) (atom4822 q j0) (atom4824 q h6) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (ulDWide q b.n3 j0) (LF5216 q (by simpa only [q,y0] using spduo)) a18 a29 p4 (give83 q (by simpa only [q,y0] using duo)) a9 a20 y6 y8 z2 y9 w4 w5 (ujM q y1 neg) (uhRWide q b.n3 L6) w8 y3 w3 w1 y7 y2 z5 z7 w6 w9 y4 w0 h0 h3 S4 H0 H3
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnP (z:=q) H9 (ui6 q rfl) (uAAs q (by simpa only [q,y0] using prices)) a13 a29 z2 y9 w2 w4 w5 (ujL q y1 pos) (ugj q badL) y3 y7 z1 y2 (ubz q pos) z3 z7 w9 y4 z4 S4 J1 p4
  ·exact uBnQ (z:=q) (atom11 q gate.crossFour73) (uf5 q (le_refl 0)) (payR3016182000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (uAyV q (by simpa only [q,y0] using prices)) (ui6 q rfl) (give83 q (by simpa only [q,y0] using duo)) a13 a29 z2 y9 w2 L2 w4 w5 (ujM q y1 neg) (ugj q badL) y3 y7 z1 y2 z3 L1 z7 w9 y4 z4 S4 H9 p4
theorem uCYY {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 256 d C S74->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 256 d C->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have L7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a29:=atom29 q fine256
 have y6:=udf q b.p15
 have j3:=ue8 q r.r3
 have y8:=udr q b.p10
 have j7:=ug9 q b.p12
 have p5:=ud8 q r.r0
 have p7:=uen q r.r4
 have z2:=ueo q b.p11
 have y9:=ueR q b.p17
 have p2:=ueE q r.r6
 have Q3:=uk5 q r.r7
 have w4:=um2 q cut
 have w5:=upi q mn
 have y3:=udW q r.dn
 have L9:=ujr q L7
 have w3:=uf5 q r.tn
 have H4:=ugu q r.ht
 have y7:=udy q r.un
 have S3:=ujs q r.ixn
 have j8:=ufd q r.ha
 have z1:=ueb q band.cap
 have j9:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have z7:=ueI q band.xx
 have w9:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z4:=udt q b.n3
 have h0:=give25 q prices
 have h3:=give27 q prices
 have C7:=give83 q duo
 have Q7:=uAwT q duo
 have G2:=uAf1 q duo
 have H9:=uATu q prices
 have G3:=uAgD q duo
 have p4:=uAAw q prices
 have X1:=uAAn q geo.tr.2
 have X3:=uATZ q geo.tr.1
 have X6:=uCFC q band
 have X7:=uCFD q
 have X8:=uCFE q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtn (z:=q) (ug9 q b.p12) (ueR q b.p17) (payR23018574000 q prices) (ugD144 q bad) (ujr q L7) (uiN q b.p16) (ud3 q b.p8) (ujf q b.p13) (ug5 q rfl) (atom6800006 q gate.new6800006) (uqG q geo.tr.1) w3 (ugD147 q (j2 mv.dn bad)) (atom11 q gate.crossFour73) h3 (uAyV q prices) h0 (uAes q band) a10 a19 a29 y6 j3 p7 w4 w5 (ujL q y1 pos) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) H4 y7 j8 z1 j9 y2 (ubz q pos) z7 y4 w0 z4 p4
  ·exact uAto (z:=q) (payR23018574000 q prices) (ugD144 q bad) (ujr q L7) (ug5 q rfl) (atom6800006 q gate.new6800006) (atom6800015 q gate.new6800015) (shapeU791835 q band) w3 (ugD147 q (j2 mv.dn bad)) (atom11 q gate.crossFour73) h3 (uAyV q prices) h0 (uAes q band) a10 a19 a29 y6 j3 p5 p7 p2 w4 w5 (ujM q y1 neg) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) H4 y7 j8 z1 j9 y2 z3 z7 y4 w0 z4 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtp (z:=q) a19 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (ugb q bad) y3 w3 y7 z1 y2 z5 z7 w0 z4 p4
  ·exact uAtq (z:=q) a19 a29 y6 y8 z2 y9 p2 w4 w5 (ujM q y1 neg) (ugb q bad) y3 L9 w3 S3 z1 y2 z3 z7 w9 w0 z4 p4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwl (z:=q) (payR3016182000 q prices) (payR3016766000 q prices) (payR35001400001 q duo) (payR35001400003 q duo) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 jp75),(LF6021 q J75 jf75 jp75)⟩)) (by change (193329+(-1)*q.x27)<=0;dsimp only [q];linarith only [fit.den]) (uej q band.cc) (u3s q boostT) (uiy q b.r0) z1 z3 (ueC q b.p14) (by change (232783872+((-208)*q.x10+((-228)*q.x14+((-253)*q.x15+((-380)*q.x17+(132*q.x18+((-6)*q.x19+((-1040)*q.x4+((-1040)*q.x5+1040*q.x6)))))))))<=0;dsimp only [q];have r75:=ri;unfold ufj qDegree uDegree yDegree at r75;linarith only [r75]) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (LF5002j q J75 jf75 jp75))) a19 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) y3 L9 w3 y7 y2 (ubz q pos) z5 z7 w9 y4 w0 z4 h0 h3 C7 Q7 G2 H9 G3 p4 X6 X7 (utf q b.n0 ⟨ht,bad⟩)
  ·exact uBwm (z:=q) (payR3016766000 q prices) (atom20 q gate.wr72) (uAzJ q prices) (uwd q b.r2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr ⟨(LF6020 q J75 jf75 jp75),(LF6021 q J75 jf75 jp75)⟩)) z5 (ueC q b.p14) (by change (193329+(-1)*q.x27)<=0;dsimp only [q];linarith only [fit.den]) (u3s q boostT) (uej q band.cc) (uiy q b.r0) z1 (atom27 q fit.size) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (LF5002j q J75 jf75 jp75))) a19 a29 y6 y8 j7 z2 y9 p2 Q3 w4 w5 (ujM q y1 neg) y3 L9 w3 y7 S3 y2 z3 j5 z7 w9 y4 w0 z4 h0 h3 C7 Q7 G2 H9 G3 p4 X8 X3 X1 (utf q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm y5
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have a17:=atom17 q y5
   have y6:=udf q b.p15
   have y8:=udr q b.p10
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have y9:=ueR q b.p17
   have p2:=ueE q r.r6
   have w4:=um2 q cut
   have w5:=upi q mn
   have h4:=uft q boost0
   have y3:=udW q r.dn
   have H8:=uiY q bound
   have L3:=uid q gm
   have H5:=ug3 q jn
   have S1:=umJ q ln
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z5:=ud3 q b.p8
   have z7:=ueI q band.xx
   have y4:=udh q b.n0
   have w0:=ueh q b.n1
   have z4:=udt q b.n3
   have h0:=give25 q prices
   have Q7:=uAwT q duo
   have G2:=uAf1 q duo
   have G3:=uAgD q duo
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwn (z:=q) (atom11 q gate.crossFour73) (atom180591 q y5) (atom180607 q y5) (payR3016766000 q prices) (udy q r.un) (ufd q r.ha) (ufe q r.sn) (payR35000800001 q prices) (payR35001400003 q duo) (atom791719 q y5) (atom792426 q y5) (atom0 q bad5) (atom4821 q bad11) (rate78i8x149350 q duo) (atom180567 q y5) (uAFG q band) (uAFE q band) (atom4817 q y5) (atom4818 q bad8) (atom10 q gate.crossFour68) (ug9 q b.p12) p2 (uiy q b.r0) (uk5 q r.r7) (u3s q boostT) (uej q band.cc) (ugu q r.ht) z3 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (atom29 q fine256) (ueb q band.cap) (uAAs q prices) (uge q lm) (atom2 q bad3) (ue8 q r.r3) (ueC q b.p14) (atom1 q bad1) (atom7 q bad7) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (LF5002j q J75 jf75 jp75))) (atom3 q bad4) a17 y6 y8 p5 p7 w4 w5 (ujL q y1 pos) h4 y3 H8 L3 H5 S1 y2 (ubz q pos) z5 z7 y4 w0 z4 h0 Q7 G2 G3
   ·exact uBwo (z:=q) (atom180591 q y5) (atom180607 q y5) (payR3016182000 q prices) (payR3016766000 q prices) (ueC q b.p14) (payR35001400001 q duo) (atom791719 q y5) (atom791729 q y5) (atom792422 q y5) (atom792426 q y5) (atom792429 q y5) (atom0 q bad5) (atom4821 q bad11) (atom180567 q y5) (uAFG q band) (uAFE q band) (atom4817 q y5) (atom4818 q bad8) (uf5 q r.tn) (uiE q gn) (ue8 q r.r3) p7 (atom29 q fine256) (ueb q band.cap) (uej q band.cc) (uAAs q prices) (uge q lm) (atom2 q bad3) (atom6 q bad6) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (LF5002j q J75 jf75 jp75))) (atom3 q bad4) a17 y6 y8 p5 y9 p2 w4 w5 (ujM q y1 neg) h4 y3 H8 L3 H5 S1 y2 z3 z5 z7 y4 w0 z4 h0 Q7 G2 G3
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have a10:=atom10 q gate.crossFour68
   have y6:=udf q b.p15
   have y8:=udr q b.p10
   have p5:=ud8 q r.r0
   have z2:=ueo q b.p11
   have y9:=ueR q b.p17
   have p2:=ueE q r.r6
   have w4:=um2 q cut
   have w5:=upi q mn
   have y3:=udW q r.dn
   have H4:=ugu q r.ht
   have y7:=udy q r.un
   have S3:=ujs q r.ixn
   have H5:=ug3 q jn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z5:=ud3 q b.p8
   have z7:=ueI q band.xx
   have y4:=udh q b.n0
   have z4:=udt q b.n3
   have h3:=give27 q prices
   have J1:=uAwd q duo
   have G2:=uAf1 q duo
   have G3:=uAgD q duo
   have p4:=uAAw q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwp (z:=q) (payR3016766000 q prices) (ueC q b.p14) (payR35001400001 q duo) (payR35001400003 q duo) (give25 q prices) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (atom29 q fine256) (ujr q L7) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (ug5 q rfl) (j1 q fit.range) (uAAs q prices) (ulq q jt) (uge q lm) (uiE q gn) (atom17 q y5) a10 y6 y8 p5 z2 y9 w4 w5 (ujL q y1 pos) (ugM q bad) y3 H4 y7 H5 y2 z5 z7 y4 z4 h3 J1 G2 G3 p4
   ·exact uBwq (z:=q) (payR3016766000 q prices) (ueC q b.p14) (give25 q prices) (ue8 q r.r3) p5 (uen q r.r4) (uft q boost0) (atom29 q fine256) (ujr q L7) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (ug5 q rfl) (j1 q fit.range) (uAAs q prices) (ulq q jt) (uge q lm) (uiE q gn) (atom17 q y5) a10 y6 y8 z2 y9 p2 w4 w5 (ujM q y1 neg) (ugM q bad) y3 H4 y7 S3 H5 y2 z3 z7 y4 z4 h3 J1 G2 G3 p4
theorem uDfm {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 32 d C S74->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 32 d C->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have H2:=(band.cut32x73 rfl).2
 have y1:=rebate.1.1
 norm_num at y1
 have p6:=rebate.1.2
 norm_num at p6
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have y6:=udf q b.p15
 have y8:=udr q b.p10
 have j7:=ug9 q b.p12
 have z2:=ueo q b.p11
 have D6:=uwd q b.r2
 have y9:=ueR q b.p17
 have w2:=uiy q b.r0
 have z6:=umC q cut
 have z8:=uon q mn
 have L2:=uiz q b.r3
 have z9:=upJ q H2
 have h7:=uARn q p6
 have D7:=u1h q b.cor
 have w8:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have w1:=ui6 q ht
 have y7:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have L1:=uhS q b.p13
 have z7:=ueI q band.xx
 have w6:=ueC q b.p14
 have w9:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z4:=udt q b.n3
 have j4:=give45 q (by simpa only [q,y0] using prices)
 have H1:=give74 q (by simpa only [q,y0] using prices)
 have D4:=uCJG q (by simpa only [q,y0] using duo) rfl
 have M6:=uCJu q (by simpa only [q,y0] using spduo)
 have J2:=uAf3 q (by simpa only [q,y0] using duo)
 have w7:=uAAr q (by simpa only [q,y0] using prices)
 have p0:=uyt q (by simpa only [q,y0] using prices)
 have h8:=uATz q (by simpa only [q,y0] using duo)
 have S2:=uws q geo.tr.1
 have J6:=usA q geo.tr.2
 have j6:=u7N q band
 have Q0:=uAew q band
 have H7:=uvs q geo.tr.1
 have h9:=u0M q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnR (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) y9 z9 z4 h8 (LF5006 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) (BF9014 q band) a8 a19 y6 y8 z2 z6 z8 h7 (uim q y1 pos) (ugS q bad) y3 w1 y7 z1 y2 (ubz q pos) z5 y4 j4 H1 J2
  ·exact uBnS (z:=q) (uon q mn) (payR3015238000 q (by simpa only [q,y0] using prices)) y9 z7 z4 h8 (LF5006 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) (BF9014 q band) a8 a19 y6 y8 z2 w2 z6 h7 (uin q y1 neg) (ugS q bad) w8 y3 w1 y7 z1 y2 z3 z5 y4 j4 H1 J2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnT (z:=q) a9 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 z9 h7 (uim q y1 pos) (uf9 q bad) y3 w1 y7 z1 y2 (ubz q pos) z3 j5 z5 w6 y4 w0 j4 w7 h8 Q0 S2 h9
  ·exact uBnU (z:=q) a9 a20 y6 y8 z2 y9 w2 z6 z8 z9 h7 (uin q y1 neg) (uf9 q bad) y3 w1 y7 z1 y2 z3 z5 z7 w6 y4 w0 j4 w7 h8 Q0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnV (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) J2 h8 (LF5006 q (by simpa only [q,y0] using prices)) a12 (atom34 q bad) y6 y8 z2 y9 z6 z8 z9 h7 (uim q y1 pos) D7 y3 w1 y7 y2 z5 w9 y4 z4 D4 p0
  ·exact uBnW (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) J2 h8 (LF5006 q (by simpa only [q,y0] using prices)) a12 (atom34 q bad) y6 y8 z2 y9 w2 z6 z8 z9 h7 (uin q y1 neg) D7 y3 w1 y7 y2 z3 w9 y4 z4 D4 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnX (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) (stairPrice77x32 q band) (uqA q b.hz) H1 (guard77x9642 q gate.cross22) z1 j4 h8 y9 z4 (LF5006 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) a8 J2 (BF9014 q band) a9 a19 a20 y6 y8 z2 z6 z8 z9 h7 (uim q y1 pos) (ugA q bad) y3 w1 y7 y2 (ubz q pos) z5 w9 y4 D4 w7
  ·exact uBnY (z:=q) (uiy q b.r0) (uon q mn) (payR3015238000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (uwt q band) z1 j4 h8 z4 (LF5006 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) a8 J2 (BF9014 q band) a9 a19 a20 y6 y8 z2 y9 z6 h7 (uin q y1 neg) (ugA q bad) w8 y3 w1 y7 y2 z5 z7 w9 y4 D4 w7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBna (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) p0 (atom140972 q gate.crossRear9) j4 (LF5060 q (by simpa only [q,y0] using prices)) (uCFf q band) a12 (uf5 q le_rfl) w6 Q0 (atom11 q gate.crossFour73) a13 y6 y8 z2 y9 z6 z8 z9 h7 (uim q y1 pos) (ugL q bad) y3 w1 y7 z1 y2 z5 y4 w0 w7 h8
  ·exact uBnb (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) p0 (atom140972 q gate.crossRear9) j4 (LF5060 q (by simpa only [q,y0] using prices)) (uCFf q band) a12 (uf5 q le_rfl) z8 z9 w6 w2 z3 Q0 (atom11 q gate.crossFour73) a13 y6 y8 z2 y9 z6 h7 (uin q y1 neg) (ugL q bad) w8 y3 w1 y7 z1 y2 z5 z7 y4 w0 w7 h8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnc (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) z1 J2 h8 (LF5006 q (by simpa only [q,y0] using prices)) a12 y6 y8 z2 y9 z6 z8 z9 h7 (uim q y1 pos) (ugK q bad) D7 y3 w1 y7 y2 z5 w9 y4 z4 D4 p0
  ·exact uBnd (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) z1 J2 h8 (LF5006 q (by simpa only [q,y0] using prices)) a12 y6 y8 z2 y9 w2 z6 z8 z9 h7 (uin q y1 neg) (ugK q bad) D7 y3 w1 y7 y2 z3 w9 y4 z4 D4 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBne (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) J2 h8 (LF5006 q (by simpa only [q,y0] using prices)) a12 y6 y8 z2 y9 z6 z8 z9 h7 (uim q y1 pos) (ugJ q bad) y3 w1 y7 y2 z5 w9 y4 z4 D4 w7 p0
  ·exact uBnf (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) z8 J2 h8 (LF5006 q (by simpa only [q,y0] using prices)) a12 y6 y8 z2 y9 w2 z6 z9 h7 (uin q y1 neg) (ugJ q bad) y3 w1 y7 y2 z3 z7 w9 y4 z4 D4 w7 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBng (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) y6 z2 z5 J2 (LF5006 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) a8 a9 a10 a19 y8 y9 z6 z8 z9 h7 (uim q y1 pos) (ugC q bad) y3 w1 y7 z1 y2 (ubz q pos) j5 y4 z4 j4 H1 w7 h8 j6 H7 J6
  ·exact uBnh (z:=q) w8 z5 z7 (uqA q b.hz) (LF5006 q (by simpa only [q,y0] using prices)) a8 a9 a10 a19 y6 y8 z2 y9 w2 z6 z8 z9 h7 (uin q y1 neg) (ugC q bad) y3 w1 y7 z1 y2 z3 y4 z4 j4 H1 w7 h8 j6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBni (z:=q) (atom140972 q gate.crossRear9) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) z1 J2 h8 (LF5006 q (by simpa only [q,y0] using prices)) a12 a13 z2 y9 w2 z6 z8 z9 h7 (uim q y1 pos) (ugE q bad) y3 w1 y7 y2 (ubz q pos) z3 w9 y4 D4 w7 p0
  ·exact uBnj (z:=q) y9 z1 w0 h8 (LF5006 q (by simpa only [q,y0] using prices)) a12 a13 z2 w2 z6 z8 L2 z9 h7 (uin q y1 neg) (ugE q bad) y3 w1 y7 y2 z3 L1 w9 y4 z4 D4 w7 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBt1 (z:=q) (atom10 q gate.crossFour68) (uiz q b.r3) (lift78x231800 q (by simpa only [q,y0] using prices)) (uhS q b.p13) (uqA q b.hz) (LF5006 q (by simpa only [q,y0] using prices)) a19 y6 y8 z2 y9 w2 z6 z8 z9 h7 (uim q y1 pos) (ugB q bad) y3 w1 y7 y2 z3 y4 z4 J2 w7 h8
  ·exact uBt2 (z:=q) (atom10 q gate.crossFour68) (lift78x231800 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (LF5006 q (by simpa only [q,y0] using prices)) a19 z2 y9 w2 z6 z8 L2 z9 h7 (uin q y1 neg) (ugB q bad) y3 w1 y7 y2 z3 L1 y4 z4 J2 w7 h8
 ·by_contra! bad
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnl (z:=q) (uqA q b.hz) w7 (guard77x9640 q gate.nqFour76) (stairPrice77x32 q band) (atom18 q gate.short63) w8 (atom4822 q j0) (atom4824 q h6) (guard77x9642 q gate.cross22) y9 z9 (uf5 q le_rfl) (LF5217 q (by simpa only [q,y0] using spduo)) (LF5218 q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) z7 h8 (LF5006 q (by simpa only [q,y0] using prices)) j6 a9 a20 y6 y8 z2 z6 z8 h7 (uim q y1 pos) (ulDWide q b.n3 j0) (uhRWide q b.n3 L6) y3 w1 y7 z1 y2 (ubz q pos) z5 y4 w0 j4 M6
  ·exact uBnm (z:=q) (atom19 q gate.short41b) (payR3015238000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (stairPrice77x32 q band) (atom18 q gate.short63) w7 (atom4822 q j0) (atom4824 q h6) (guard77x9642 q gate.cross22) w8 z7 (uf5 q le_rfl) (LF5217 q (by simpa only [q,y0] using spduo)) (LF5218 q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) w6 h8 (LF5006 q (by simpa only [q,y0] using prices)) j6 a9 a20 y6 y8 z2 y9 z6 z8 h7 (uin q y1 neg) (ulDWide q b.n3 j0) (uhRWide q b.n3 L6) y3 w1 y7 z1 y2 z5 y4 w0 j4 M6
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdG (z:=q) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (lift78x231801 q (by simpa only [q,y0] using prices)) (boost77x241219 q (by simpa only [q,y0] using prices)) (boost77x241223 q (by simpa only [q,y0] using prices)) (step77x32 q band) (rectPrice77 q band) (stairPrice77x32 q band) (atom11130 q gate.crossEven73x77) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) j7 L2 w8 (uf5 q (le_refl 0)) j5 z7 (u4b q (by simpa only [q,y0] using prices)) (LF5005 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) (LF5060 q (by simpa only [q,y0] using prices)) J6 (u2A q geo.tr.1) (uCFG q band) (BF8004 q geo.tr.2) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF9051 q band) (LF6273 q (by simpa only [q,y0] using prices)) z2 w2 z1 z3 w0 (u2E q (by simpa only [q,y0] using prices)) z4 z5 H1 (give51 q (by simpa only [q,y0] using prices)) (BF8007 q band) a12 a13 y6 y8 y9 z6 z8 z9 (uim q y1 pos) (umf q badR) (ugj q badL) y3 w1 y7 y2 (ubz q pos) y4 w7 p0
  ·exact uAdH (z:=q) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) y6 (boost77x241219 q (by simpa only [q,y0] using prices)) (boost77x241223 q (by simpa only [q,y0] using prices)) S2 (rectPrice77 q band) (split145030 q gate.cross145030) (lift78x231800 q (by simpa only [q,mul_zero,add_zero] using prices)) (lift78x231801 q (by simpa only [q,mul_zero,add_zero] using prices)) y8 j5 (LF5060 q (by simpa only [q,y0] using prices)) (BF9003 q geo.tr.2) j7 (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (BF9002 q geo.tr.1) w8 (uf5 q (le_refl 0)) z7 w6 H1 (u4b q (by simpa only [q,y0] using prices)) (LF5005 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) (uCFG q band) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF9051 q band) (LF6273 q (by simpa only [q,y0] using prices)) y9 z1 w0 (u2E q (by simpa only [q,y0] using prices)) (give51 q (by simpa only [q,y0] using prices)) (LF5007 q (by simpa only [q,y0] using prices)) (BF8007 q band) a12 a13 z2 w2 z6 z8 L2 z9 (uin q y1 neg) (umf q badR) (ugj q badL) y3 w1 y7 y2 z3 L1 y4 z4 w7 p0
theorem uCYZ {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 32 d C S74->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 32 d C->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have K5:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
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
 have H2:=(band.cut32x73 rfl).2
 have y1:=rebate.1.1
 norm_num at y1
 have p6:=rebate.1.2
 norm_num at p6
 have L7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a27:=atom27 q fit.size
 have a35:=atom35 q fit.volume
 have y6:=udf q b.p15
 have j3:=ue8 q r.r3
 have y8:=udr q b.p10
 have p5:=ud8 q r.r0
 have p7:=uen q r.r4
 have z2:=ueo q b.p11
 have y9:=ueR q b.p17
 have p2:=ueE q r.r6
 have z6:=umC q cut
 have z8:=uon q mn
 have z9:=upJ q H2
 have h7:=uARn q p6
 have D7:=u1h q b.cor
 have S0:=unh q r.bn
 have w8:=uej q band.cc
 have y3:=udW q r.dn
 have L9:=ujr q L7
 have w3:=uf5 q r.tn
 have H4:=ugu q r.ht
 have y7:=udy q r.un
 have j8:=ufd q r.ha
 have z1:=ueb q band.cap
 have j9:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have z5:=ud3 q b.p8
 have z7:=ueI q band.xx
 have w6:=ueC q b.p14
 have w9:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z4:=udt q b.n3
 have j4:=give45 q prices
 have Q4:=give69 q duo
 have Q5:=give73 q duo
 have H1:=give74 q prices
 have M2:=uCJH q duo
 have K0:=uAwu q duo
 have J2:=uAf3 q duo
 have w7:=uAAr q prices
 have p0:=uyt q prices
 have K1:=uAyO q duo
 have h8:=uATz q duo
 have L0:=u4b q prices
 have J7:=uAAv q prices
 have G6:=uAgp q duo
 have J9:=uwt q band
 have G7:=u4R q K5
 have G8:=u4S q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdV (z:=q) (boost77x241133 q prices) (ugD77a q mv.dn mv.tn (j2 mv.dn bad)) (lift78x231402 q prices) (LF6273 q prices) (guard77x9640 q gate.nqFour76) (atom8 q gate.cross15) (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (atom11 q gate.crossFour73) z9 (u2E q prices) (LF5004 q prices) (LF5005 q prices) (LF5006 q prices) y8 y3 (LF5007 q prices) J9 a10 a19 a35 y6 j3 p5 p7 p2 z6 z8 (uim q y1 pos) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) H4 y7 j8 z1 j9 y2 z3 y4 w0 z4 L0
  ·exact uAdW (z:=q) (boost77x241133 q prices) (ugD77a q mv.dn mv.tn (j2 mv.dn bad)) (lift78x231402 q prices) (LF6273 q prices) (guard77x9640 q gate.nqFour76) (atom8 q gate.cross15) (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (atom11 q gate.crossFour73) z9 (u2E q prices) (LF5004 q prices) (LF5005 q prices) (LF5006 q prices) y3 (LF5007 q prices) J9 a10 a19 a35 y6 j3 p5 p7 p2 z6 z8 (uin q y1 neg) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) H4 y7 j8 z1 j9 y2 z3 y4 w0 z4 L0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwr (z:=q) a19 y6 y8 z2 y9 z6 z8 z9 h7 (uim q y1 pos) (ugb q bad) D7 y3 y7 z1 y2 z5 w0 z4 w7 h8
  ·exact uBws (z:=q) a19 y6 y8 z2 y9 z6 h7 (uin q y1 neg) (ugb q bad) D7 w8 y3 y7 z1 y2 z5 z7 w0 z4 w7 h8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwt (z:=q) (u1h q b.cor) (payR3012074000 q prices) (payR3012081000 q prices) (payR3015238000 q prices) (payR3016742000 q prices) (payR3020768000 q duo) (payR3020776000 q duo) (payR4013300000 q prices) (payR4014021000 q prices) (LF5006 q prices) (LF5060 q prices) (LF6249 q duo) (boost77x20707 q duo) (boost77x20713 q duo) a10 (atom11 q gate.crossFour73) a19 a27 y6 y8 z2 y9 z6 z8 z9 h7 (uim q y1 pos) S0 w8 y3 L9 w3 y7 z1 y2 (ubz q pos) z5 z7 w6 w9 y4 w0 z4 j4 Q4 Q5 H1 M2 K0 J2 w7 p0 K1 h8 J7 G6 J9 G7 G8 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBwu (z:=q) (uon q mn) (uoP q b.r1) (upJ q H2) (lift78x231907 q prices) (ujr q L7) (payR3012074000 q prices) (payR3015238000 q prices) (payR3016742000 q prices) (payR3020768000 q duo) (payR3020776000 q duo) (udY q b.p16) (uhS q b.p13) (ug5 q rfl) (payR4013300000 q prices) (payR4014021000 q prices) (LF5006 q prices) (LF6249 q duo) (boost77x20713 q duo) a10 (atom11 q gate.crossFour73) a19 a27 y6 y8 z2 y9 z6 h7 (uin q y1 neg) S0 w8 y3 w3 y7 z1 y2 z5 z7 w6 y4 w0 z4 j4 Q4 Q5 H1 M2 K0 J2 w7 p0 K1 h8 J7 G6 J9 G7 G8 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm y5
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have H2:=(band.cut32x73 rfl).2
   have y1:=rebate.1.1
   norm_num at y1
   have p6:=rebate.1.2
   norm_num at p6
   have L7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a9:=atom9 q gate.crossPlus73
   have a11:=atom11 q gate.crossFour73
   have a17:=atom17 q y5
   have a46:=atom46 q fit.high
   have y6:=udf q b.p15
   have j3:=ue8 q r.r3
   have y8:=udr q b.p10
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have p2:=ueE q r.r6
   have z6:=umC q cut
   have z9:=upJ q H2
   have h7:=uARn q p6
   have h4:=uft q boost0
   have w8:=uej q band.cc
   have y3:=udW q r.dn
   have H8:=uiY q bound
   have L3:=uid q gm
   have L9:=ujr q L7
   have w3:=uf5 q r.tn
   have H4:=ugu q r.ht
   have y7:=udy q r.un
   have H5:=ug3 q jn
   have z1:=ueb q band.cap
   have h5:=uge q lm
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z5:=ud3 q b.p8
   have z7:=ueI q band.xx
   have w9:=ug5 q rfl
   have y4:=udh q b.n0
   have w0:=ueh q b.n1
   have z4:=udt q b.n3
   have Q4:=give69 q duo
   have Q5:=give73 q duo
   have K0:=uAwu q duo
   have F0:=uCKz q duo
   have K1:=uAyO q duo
   have h8:=uATz q duo
   have J7:=uAAv q prices
   have G6:=uAgp q duo
   have J9:=uwt q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwv (z:=q) (atom180567 q y5) (atom180607 q y5) (payR3012081000 q prices) (payR3020768000 q duo) (payR3020776000 q duo) (LF5006 q prices) (payR7013300002 q prices) (atom791719 q y5) (atom792416 q y5) (atom792419 q y5) (atom792422 q y5) (atom792426 q y5) (atom3 q bad4) (atom180591 q y5) (BF9003 q geo.tr.2) (step77x32 q band) (rectPrice77 q band) (atom6 q bad6) (uz4 q r.r5) (atom4819 q bad9) (atom4821 q bad11) (boost77x20707 q duo) (boost77x20713 q duo) (uk5 q r.r7) (atom4817 q y5) (usA q geo.tr.2) (u2A q geo.tr.1) (BF9051 q band) (by change (23068672+((-12)*q.x10+((-44)*q.x14+((-27)*q.x15+((-60)*q.x17+(16*q.x18+((-22)*q.x19+((-120)*q.x4+((-112)*q.x5+52*q.x6)))))))))<=0;dsimp only [q];unfold lossE at le;linarith only [le]) (LF6249 q duo) (ueC q b.p14) (ug9 q b.p12) (uoP q b.r1) (ujf q b.p13) (uiN q b.p16) (umJ q ln) (atom4 q bad2) (ueR q b.p17) p2 z3 (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (ufd q r.ha) (ufe q r.sn) (atom10 q gate.crossFour68) (BF9002 q geo.tr.1) (BF9027 q band) (BF9023 q band) (BF9014 q band) (BF9026 q band) (uon q (by have v75:=band.mn;norm_num at v75;exact v75)) (LF5008 q duo) (atom19 q gate.short41b) (BF8001 q band) (BF8002 q band) (atom0 q bad5) (atom2 q bad3) (atom5 q bad0) a9 (atom11 q gate.crossFour73) a17 a46 y6 j3 y8 p5 p7 z6 z9 h7 (uim q y1 pos) h4 w8 y3 H8 L3 w3 H4 y7 H5 z1 h5 y2 (ubz q pos) z5 z7 y4 w0 z4 Q4 Q5 K0 F0 K1 h8 J7 G6 J9
   ·exact uBww (z:=q) (payR3012081000 q prices) (payR3020768000 q duo) (payR3020776000 q duo) (LF5006 q prices) (payR7013300002 q prices) (atom791719 q y5) (atom792416 q y5) (atom792419 q y5) (atom792422 q y5) (atom180567 q y5) (atom180591 q y5) (boost77x241203 q duo) (contour77 q band) (step77x32 q band) z9 (atom4817 q y5) (atom4821 q bad11) (boost77x20707 q duo) (boost77x20713 q duo) (boost77x39653 q duo) (twinPrice77 q band) (umJ q ln) (LF6249 q duo) (atom4 q bad2) (ueC q b.p14) (BF9025 q band) (BF9014 q band) (BF9026 q band) z4 (atom2 q bad3) (LF5008 q duo) (BF8002 q band) (atom0 q bad5) (atom5 q bad0) (atom6 q bad6) a9 (atom11 q gate.crossFour73) a17 a46 y6 j3 y8 p5 p7 p2 z6 h7 (uin q y1 neg) h4 w8 y3 H8 L3 L9 w3 H4 y7 H5 z1 h5 y2 z3 z5 z7 w9 y4 w0 Q4 Q5 K0 K1 h8 J7 G6 J9
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have H2:=(band.cut32x73 rfl).2
   have y1:=rebate.1.1
   norm_num at y1
   have p6:=rebate.1.2
   norm_num at p6
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q y5
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
   have y6:=udf q b.p15
   have j3:=ue8 q r.r3
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have p2:=ueE q r.r6
   have z6:=umC q cut
   have z8:=uon q mn
   have z9:=upJ q H2
   have h7:=uARn q p6
   have h4:=uft q boost0
   have w8:=uej q band.cc
   have y3:=udW q r.dn
   have S9:=ulq q jt
   have H4:=ugu q r.ht
   have y7:=udy q r.un
   have J0:=uiE q gn
   have j8:=ufd q r.ha
   have h5:=uge q lm
   have j9:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z5:=ud3 q b.p8
   have z7:=ueI q band.xx
   have M3:=uCJS q duo
   have J2:=uAf3 q duo
   have h8:=uATz q duo
   have G6:=uAgp q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwx (z:=q) (payR3015238000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (payR7013300002 q prices) (atom12 q gate.cross3) w8 j8 (ueb q band.cap) j9 z7 (udt q b.n3) (H6 q fit.low) (LF5008 q duo) (uwt q band) (atom11 q gate.crossFour73) (udr q b.p10) p2 z3 (ug5 q rfl) (udh q b.n0) (uAwu q duo) (j1 q fit.range) (uCJG q duo rfl) (LF5006 q prices) (ug3 q jn) a8 a17 a19 a43 y6 j3 p5 p7 z6 z8 z9 h7 (uim q y1 pos) (ugM q bad) h4 y3 S9 H4 y7 J0 h5 y2 (ubz q pos) z5 M3 J2 h8 G6
   ·exact uBwy (z:=q) (uon q mn) (upJ q H2) (ujr q L7) (payR3015238000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (payR3020768000 q duo) (give45 q prices) (payR7013300002 q prices) (atom12 q gate.cross3) (ueb q band.cap) (udt q b.n3) (H6 q fit.low) (LF5008 q duo) (atom10 q gate.crossFour68) (uwt q band) (atom11 q gate.crossFour73) (udr q b.p10) z5 (ug5 q rfl) (udh q b.n0) (uAwu q duo) (j1 q fit.range) (uCJG q duo rfl) (LF5006 q prices) (ug3 q jn) a8 a17 a19 a43 y6 j3 p5 p7 p2 z6 h7 (uin q y1 neg) (ugM q bad) h4 w8 y3 S9 H4 y7 J0 j8 h5 j9 y2 z3 z7 M3 J2 h8 G6
theorem uDfn {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 32 d C S74->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 32 d C->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have H2:=(band.cut32x73 rfl).2
 have y1:=rebate.1.1
 norm_num at y1
 have p6:=rebate.1.2
 norm_num at p6
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have y6:=udf q b.p15
 have y8:=udr q b.p10
 have j7:=ug9 q b.p12
 have z2:=ueo q b.p11
 have D6:=uwd q b.r2
 have y9:=ueR q b.p17
 have w2:=uiy q b.r0
 have z6:=umC q cut
 have z8:=uon q mn
 have K6:=uoP q b.r1
 have L2:=uiz q b.r3
 have z9:=upJ q H2
 have C4:=uAZn q b.s
 have y3:=udW q (le_refl 0)
 have w1:=ui6 q ht
 have y7:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have L1:=uhS q b.p13
 have w6:=ueC q b.p14
 have D8:=uuE q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z4:=udt q b.n3
 have j4:=give45 q (by simpa only [q,y0] using prices)
 have J3:=give51 q (by simpa only [q,y0] using prices)
 have H1:=give74 q (by simpa only [q,y0] using prices)
 have Q6:=give80 q (by simpa only [q,y0] using duo) rfl (by norm_num [q])
 have C8:=give90 q (by simpa only [q,y0] using spduo)
 have L4:=uATq q (by simpa only [q,y0] using duo)
 have w7:=uAAr q (by simpa only [q,y0] using prices)
 have p0:=uyt q (by simpa only [q,y0] using prices)
 have p3:=u2E q (by simpa only [q,y0] using prices)
 have S2:=uws q geo.tr.1
 have J6:=usA q geo.tr.2
 have X4:=uAvW q
 have j6:=u7N q band
 have H7:=uvs q geo.tr.1
 have h9:=u0M q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnn (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) (boost77x173302 q (by simpa only [q,mul_zero,add_zero] using duo)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) j5 p3 (LF5005 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) (LF6273 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9642 q gate.cross22) J6 (u2A q geo.tr.1) (uCFf q band) z4 y9 z9 w7 j6 a8 a19 y6 y8 z2 z6 z8 (uim q y1 pos) (ugS q bad) y3 w1 y7 z1 y2 (ubz q pos) z5 y4 j4 H1 L4
  ·exact uBno (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) (boost77x173302 q (by simpa only [q,mul_zero,add_zero] using duo)) (stairPrice77x32 q band) (uej q band.cc) (ueI q band.xx) (uqA q b.hz) p3 (LF5005 q (by simpa only [q,y0] using prices)) (uCFF q band) (uCFf q band) (BF8007 q band) z4 z9 w7 j6 a8 a19 y6 y8 z2 y9 w2 z6 z8 (uin q y1 neg) (ugS q bad) y3 w1 y7 z1 y2 z3 y4 j4 H1 L4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnp (z:=q) (uoP q b.r1) (atom18 q gate.short63) (payR3015238000 q (by simpa only [q,y0] using prices)) (LF5060 q (by simpa only [q,y0] using prices)) (BF9025 q band) a9 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 z9 (uim q y1 pos) (uf9 q bad) y3 w1 y7 z1 y2 (ubz q pos) z3 j5 z5 y4 w0 j4 J3 w7 j6 S2 h9
  ·exact uBnq (z:=q) (atom18 q gate.short63) (payR3015238000 q (by simpa only [q,y0] using prices)) (LF5060 q (by simpa only [q,y0] using prices)) (BF9025 q band) a9 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 K6 z9 (uin q y1 neg) (uf9 q bad) y3 w1 y7 z1 y2 z3 y4 w0 j4 J3 w7 j6 X4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnr (z:=q) (atom11130 q gate.crossEven73x77) (ueR q b.p17) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) a12 (atom34 q bad) y6 y8 z2 z6 z8 z9 (uim q y1 pos) y3 w1 y7 y2 (ubz q pos) z5 y4 z4 L4 w7 p0
  ·exact uBns (z:=q) (atom11130 q gate.crossEven73x77) (ueR q b.p17) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) a12 (atom34 q bad) y6 y8 z2 w2 z6 z8 z9 (uin q y1 neg) y3 w1 y7 y2 z3 z5 y4 z4 L4 w7 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnu (z:=q) (uoP q b.r1) (payR3015238000 q (by simpa only [q,y0] using prices)) (ud3 q b.p8) (udt q b.n3) (give74 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) a8 a9 a18 a19 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 z9 (uim q y1 pos) (ugA q bad) y3 w1 y7 z1 y2 (ubz q pos) z3 j5 y4 w0 j4 L4 w7 p3 j6 S2 J6
  ·exact uBnv (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (give74 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) a8 a9 a18 a19 a20 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugA q bad) y3 w1 y7 z1 y2 z3 y4 w0 j4 L4 w7 p3 j6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBnw (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (payR4014021000 q (by simpa only [q,y0] using prices)) (stairPrice77x32 q band) (LF6273 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (boost77x173302 q (by simpa only [q,mul_zero,add_zero] using duo)) L4 (uej q band.cc) (ueI q band.xx) (BF9047 q band) a12 (uf5 q le_rfl) (LF5060 q (by simpa only [q,y0] using prices)) H1 p0 y9 w0 w7 (LF5219 q (by simpa only [q,y0] using duo)) j6 (BF8005 q band) (atom11 q gate.crossFour73) y6 y8 z2 z6 z8 z9 (u3q q p6 pos) (uim q y1 pos) (ugL q bad) y3 w1 y7 z1 y2 (ubz q pos) z5 D8 y4 j4 J3 Q6 p3
  ·exact uBnx (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (payR4014021000 q (by simpa only [q,y0] using prices)) (stairPrice77x32 q band) (boost77x173302 q (by simpa only [q,mul_zero,add_zero] using duo)) (LF6273 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom140972 q gate.crossRear9) L4 (BF9047 q band) a12 (uf5 q le_rfl) (uej q band.cc) (ueI q band.xx) (LF5060 q (by simpa only [q,y0] using prices)) H1 (LF5219 q (by simpa only [q,y0] using duo)) a13 p0 w0 w7 j6 (BF8005 q band) (atom11 q gate.crossFour73) y6 y8 z2 y9 w2 z6 z8 z9 (u6H q p6 neg) (uin q y1 neg) (ugL q bad) y3 w1 y7 z1 y2 z3 D8 y4 j4 J3 Q6 p3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBny (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (udt q b.n3) z1 (LF5219 q (by simpa only [q,y0] using duo)) a12 y6 y8 z2 y9 z6 z8 z9 (u3q q p6 pos) (uim q y1 pos) (ugK q bad) y3 w1 y7 y2 z5 w6 D8 y4 Q6 L4 p0 p3
  ·exact uBnz (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (udt q b.n3) z1 (LF5219 q (by simpa only [q,y0] using duo)) a12 y6 y8 z2 y9 w2 z6 z8 z9 (u6H q p6 neg) (uin q y1 neg) (ugK q bad) y3 w1 y7 y2 z3 w6 D8 y4 Q6 L4 p0 p3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn0 (z:=q) (atom11130 q gate.crossEven73x77) (ueR q b.p17) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) a12 y6 y8 z2 z6 z8 z9 (uim q y1 pos) (ugJ q bad) y3 w1 y7 y2 (ubz q pos) z5 y4 z4 L4 w7 p0
  ·exact uBn1 (z:=q) (atom11130 q gate.crossEven73x77) (ueR q b.p17) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) a12 y6 y8 z2 w2 z6 z8 z9 (uin q y1 neg) (ugJ q bad) y3 w1 y7 y2 z3 z5 y4 z4 L4 w7 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn2 (z:=q) (udf q b.p15) (ug9 q b.p12) (ueo q b.p11) (uwd q b.r2) (uiy q b.r0) (uoP q b.r1) (payR3015238000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (ud3 q b.p8) (uqA q b.hz) (LF5005 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) a8 a9 a19 y8 y9 z6 z8 z9 (uim q y1 pos) (ugC q bad) y3 w1 y7 z1 y2 (ubz q pos) j5 y4 z4 j4 H1 L4 w7 p3 j6 H7 J6
  ·exact uBn3 (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (LF5005 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) a8 a9 a19 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugC q bad) y3 w1 y7 z1 y2 z3 y4 z4 j4 H1 L4 w7 p3 j6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn5 (z:=q) w0 (LF5016 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) a12 a13 z2 y9 w2 z6 z8 z9 (u3q q p6 pos) (uim q y1 pos) (ugE q bad) y3 w1 y7 y2 (ubz q pos) z3 D8 y4 Q6 w7 p0 p3
  ·exact uBn6 (z:=q) a12 a13 z2 w2 z6 z8 L2 z9 (uin q y1 neg) (ugE q bad) y3 w1 y7 z1 y2 z3 L1 y4 z4 w7 p0 p3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBt3 (z:=q) (uiz q b.r3) (lift78x231800 q (by simpa only [q,y0] using prices)) (lift78x231907 q (by simpa only [q,y0] using prices)) (uhS q b.p13) (uqA q b.hz) (LF5006 q (by simpa only [q,y0] using prices)) a19 y6 y8 z2 y9 w2 z6 z8 z9 (uim q y1 pos) (ugB q bad) y3 w1 y7 y2 z3 y4 z4 L4 w7
  ·exact uBt4 (z:=q) (lift78x231800 q (by simpa only [q,y0] using prices)) (lift78x231907 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (LF5006 q (by simpa only [q,y0] using prices)) a19 z2 y9 w2 z6 z8 L2 z9 (uin q y1 neg) (ugB q bad) y3 w1 y7 y2 z3 L1 y4 z4 L4 w7
 ·by_contra! bad
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn7 (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) (atom4822 q j0) a8 p3 (LF5006 q (by simpa only [q,y0] using prices)) w6 (uej q band.cc) (ueI q band.xx) (BF9026 q band) z9 z1 a9 (uf5 q le_rfl) (LF5217 q (by simpa only [q,y0] using spduo)) (LF5218 q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) J3 H1 (uhRWide q b.n3 L6) j4 w7 j6 a19 a20 y6 y8 z2 y9 z6 z8 (uim q y1 pos) C4 (ulDWide q b.n3 j0) y3 w1 y7 y2 z5 y4 w0 C8
  ·exact uBn8 (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (atom4822 q j0) a8 p3 (LF5006 q (by simpa only [q,y0] using prices)) w6 (BF9026 q band) y9 z1 a9 (uf5 q le_rfl) (uej q band.cc) (ueI q band.xx) (LF5217 q (by simpa only [q,y0] using spduo)) (LF5218 q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) z9 J3 H1 (uhRWide q b.n3 L6) j4 w7 j6 a19 a20 y6 y8 z2 w2 z6 z8 (uin q y1 neg) C4 (ulDWide q b.n3 j0) y3 w1 y7 y2 z3 z5 y4 w0 C8
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdG (z:=q) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (lift78x231801 q (by simpa only [q,y0] using prices)) (boost77x241219 q (by simpa only [q,y0] using prices)) (boost77x241223 q (by simpa only [q,y0] using prices)) (step77x32 q band) (rectPrice77 q band) (stairPrice77x32 q band) (atom11130 q gate.crossEven73x77) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) j7 L2 (uej q band.cc) (uf5 q (le_refl 0)) j5 (ueI q band.xx) (u4b q (by simpa only [q,y0] using prices)) (LF5005 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) (LF5060 q (by simpa only [q,y0] using prices)) J6 (u2A q geo.tr.1) (uCFG q band) (BF8004 q geo.tr.2) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF9051 q band) (LF6273 q (by simpa only [q,y0] using prices)) z2 w2 z1 z3 w0 (u2E q (by simpa only [q,y0] using prices)) z4 z5 H1 (give51 q (by simpa only [q,y0] using prices)) (BF8007 q band) a12 a13 y6 y8 y9 z6 z8 z9 (uim q y1 pos) (umf q badR) (ugj q badL) y3 w1 y7 y2 (ubz q pos) y4 w7 p0
  ·exact uAdH (z:=q) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) y6 (boost77x241219 q (by simpa only [q,y0] using prices)) (boost77x241223 q (by simpa only [q,y0] using prices)) S2 (rectPrice77 q band) (split145030 q gate.cross145030) (lift78x231800 q (by simpa only [q,mul_zero,add_zero] using prices)) (lift78x231801 q (by simpa only [q,mul_zero,add_zero] using prices)) y8 j5 (LF5060 q (by simpa only [q,y0] using prices)) (BF9003 q geo.tr.2) j7 (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (BF9002 q geo.tr.1) (uej q band.cc) (uf5 q (le_refl 0)) (ueI q band.xx) w6 H1 (u4b q (by simpa only [q,y0] using prices)) (LF5005 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) (uCFG q band) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF9051 q band) (LF6273 q (by simpa only [q,y0] using prices)) y9 z1 w0 (u2E q (by simpa only [q,y0] using prices)) (give51 q (by simpa only [q,y0] using prices)) (LF5007 q (by simpa only [q,y0] using prices)) (BF8007 q band) a12 a13 z2 w2 z6 z8 L2 z9 (uin q y1 neg) (umf q badR) (ugj q badL) y3 w1 y7 y2 z3 L1 y4 z4 w7 p0
theorem uCYa {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr) (cut326:Grid326 ((x 18-x 19)/2) (x 15-2*x 19) joint cr)
 {heavy:ℚ} (hHeavy:0<=heavy) (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rich80:(∀ (d:Line53) (c79:ℤ),ub79 .g 32 d c79->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+c79*heavy))
 (rebate:ujI 32 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 32 d C S74->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 32 d C->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price80 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost heavy:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have K5:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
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
 have H2:=(band.cut32x73 rfl).2
 have y1:=rebate.1.1
 norm_num at y1
 have p6:=rebate.1.2
 norm_num at p6
 have L7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have y6:=udf q b.p15
 have j3:=ue8 q r.r3
 have y8:=udr q b.p10
 have j7:=ug9 q b.p12
 have p5:=ud8 q r.r0
 have p7:=uen q r.r4
 have z2:=ueo q b.p11
 have y9:=ueR q b.p17
 have p2:=ueE q r.r6
 have z6:=umC q cut
 have z8:=uon q mn
 have z9:=upJ q H2
 have S5:=ury q ri
 have S0:=unh q r.bn
 have w8:=uej q band.cc
 have y3:=udW q r.dn
 have L9:=ujr q L7
 have w3:=uf5 q r.tn
 have H4:=ugu q r.ht
 have y7:=udy q r.un
 have S3:=ujs q r.ixn
 have j8:=ufd q r.ha
 have z1:=ueb q band.cap
 have j9:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have L5:=ujf q b.p13
 have z7:=ueI q band.xx
 have w6:=ueC q b.p14
 have w9:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z4:=udt q b.n3
 have j4:=give45 q prices
 have J3:=give51 q prices
 have G0:=give66 q duo
 have w7:=uAAr q prices
 have p0:=uyt q prices
 have D0:=uATy q duo
 have L0:=u4b q prices
 have J7:=uAAv q prices
 have p3:=u2E q prices
 have D1:=uAT6 q duo
 have D2:=uAT7 q duo
 have F5:=uml q geo.tr.1
 have J9:=uwt q band
 have G7:=u4R q K5
 have G8:=u4S q band
 have X9:=uCFF q band
 have C0:=uCFG q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdV (z:=q) (boost77x241133 q prices) (ugD77a q mv.dn mv.tn (j2 mv.dn bad)) (lift78x231402 q prices) (LF6273 q prices) (guard77x9640 q gate.nqFour76) (atom8 q gate.cross15) (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (atom11 q gate.crossFour73) z9 (u2E q prices) (LF5004 q prices) (LF5005 q prices) (LF5006 q prices) y8 y3 (LF5007 q prices) J9 a10 a19 a35 y6 j3 p5 p7 p2 z6 z8 (uim q y1 pos) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) H4 y7 j8 z1 j9 y2 z3 y4 w0 z4 L0
  ·exact uAdW (z:=q) (boost77x241133 q prices) (ugD77a q mv.dn mv.tn (j2 mv.dn bad)) (lift78x231402 q prices) (LF6273 q prices) (guard77x9640 q gate.nqFour76) (atom8 q gate.cross15) (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (atom11 q gate.crossFour73) z9 (u2E q prices) (LF5004 q prices) (LF5005 q prices) (LF5006 q prices) y3 (LF5007 q prices) J9 a10 a19 a35 y6 j3 p5 p7 p2 z6 z8 (uin q y1 neg) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) H4 y7 j8 z1 j9 y2 z3 y4 w0 z4 L0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwz (z:=q) a8 a19 y6 y8 z2 y9 z6 z8 z9 (uim q y1 pos) (ugb q bad) y3 L9 w3 z1 y2 z5 w6 w9 w0 z4 p3
  ·exact uAtr (z:=q) a8 a19 y6 y8 z2 y9 p2 z6 z8 z9 (uin q y1 neg) (ugb q bad) y3 L9 w3 S3 z1 y2 z3 w6 w9 w0 z4 p3
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBw0 (z:=q) (payR3012081000 q prices) (payR3015238000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (payR4013300000 q prices) (payR4014021000 q prices) (payR41000300055 q duo) (LF5006 q prices) (LF5015 q duo) (lift78x231402 q prices) (lift78x231907 q prices) (step77x32 q band) (rectPrice77 q band) (boost77x173302 q duo) (urv q r.r2) (guard77x9640 q gate.nqFour76) (uwd q b.r2) (uiy q b.r0) (uoP q b.r1) z3 (uqA q b.hz) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8007 q band) a8 (atom11 q gate.crossFour73) a19 y6 y8 j7 z2 y9 z6 z8 z9 (u3q q p6 pos) (uim q y1 pos) S5 S0 w8 y3 L9 w3 y7 z1 y2 (ubz q pos) j5 z5 L5 z7 w6 w9 y4 w0 z4 j4 J3 G0 w7 p0 D0 L0 J7 p3 D1 D2 J9 X9 G7 G8 C0 F5 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBw1 (z:=q) (payR3012081000 q prices) (payR3015238000 q prices) (payR3015853000 q prices) (payR4013300000 q prices) (payR4014021000 q prices) (boost77x173302 q duo) (lift78x231402 q prices) (step77x32 q band) (contour77 q band) (lift78x231907 q prices) (BF9014 q band) (ui6 q ht) H4 (uqA q b.hz) (LF5006 q prices) (LF5015 q duo) (LF6273 q prices) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (uiy q b.r0) (LF5014 q duo) (BF9026 q band) a8 a9 (atom11 q gate.crossFour73) a19 y6 y8 z2 y9 p2 z6 z8 z9 (u6H q p6 neg) (uin q y1 neg) S0 w8 y3 L9 w3 y7 S3 z1 y2 z3 z7 w6 w9 y4 w0 z4 j4 J3 G0 w7 p0 D0 L0 J7 p3 D1 D2 J9 G7 G8 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have y5:-345994028000+1100000*x 1+20000*(back+boost)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,workRich80 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·obtain⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have F7:JB+2*64<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl + 2*cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have H2:=(band.cut32x73 rfl).2
    have y1:=rebate.1.1
    norm_num at y1
    have p6:=rebate.1.2
    norm_num at p6
    have a17:=atom17 q y5
    have a27:=atom27 q fit.size
    have a46:=atom46 q fit.high
    have y6:=udf q b.p15
    have j3:=ue8 q r.r3
    have y8:=udr q b.p10
    have p5:=ud8 q r.r0
    have p7:=uen q r.r4
    have p2:=ueE q r.r6
    have z6:=umC q cut
    have z8:=uon q mn
    have C3:=uBUB q F7
    have z9:=upJ q H2
    have h4:=uft q boost0
    have S8:=u3s q boostT
    have w8:=uej q band.cc
    have y3:=udW q r.dn
    have H8:=uiY q bound
    have L3:=uid q gm
    have w3:=uf5 q r.tn
    have J0:=uiE q gn
    have j8:=ufd q r.ha
    have H5:=ug3 q jn
    have z1:=ueb q band.cap
    have S1:=umJ q ln
    have h5:=uge q lm
    have j9:=ufe q r.sn
    have y2:=udX q b.p9
    have z3:=udY q b.p16
    have z5:=ud3 q b.p8
    have z7:=ueI q band.xx
    have w6:=ueC q b.p14
    have y4:=udh q b.n0
    have w0:=ueh q b.n1
    have z4:=udt q b.n3
    have M8:=uCKZ q jetPay
    have N0:=uCKe q jetPay
    have D0:=uATy q duo
    have J7:=uAAv q prices
    have p3:=u2E q prices
    have D1:=uAT6 q duo
    have D2:=uAT7 q duo
    have L8:=uAFC q band
    have D9:=uAvY q band
    have G9:=uAvZ q band
    by_contra! bad
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBw6 (z:=q) (atom13 q gate.crossEven73) (payR3012074000 q prices) (payR3012081000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (payR3016746001 q duo) (payR35000300017 q jetPay) (payR35000300062 q jetPay) (payR38000300036 q rich80) (payR4013300000 q prices) (payR4014021000 q prices) (payR41000300050 q jetPay) (payR41000300055 q duo) (atom5900003 q bad4) (atom5900229 q fail80) (atom6800000 q gate.new6800000) (payR7013300002 q prices) (atom791719 q y5) (atom792411 q y5) (atom792416 q y5) (atom792419 q y5) (guard77x9640 q gate.nqFour76) (rect79x793414 q band) (atom4820 q bad10) (atom4821 q bad11) (boost77x173717 q jetPay) (atom180567 q y5) (atom180591 q y5) (step77x32 q band) (rectPrice77 q band) (urv q r.r2) (uADr q r.r1) (uz4 q r.r5) (uk5 q r.r7) J0 (ujf q b.p13) (boost77x20729 q jetPay) (boost77x20739 q jetPay) (boost77x154296 q jetPay) (boost77x156089 q jetPay) (boost77x157689 q jetPay) (boost77x158121 q jetPay) (u2A q geo.tr.1) (BF9051 q band) (contour77 q band) (atom4817 q y5) (atom4818 q bad8) (ug9 q b.p12) (uoP q b.r1) w6 (atom4819 q bad9) (LF5014 q duo) (uAAr q prices) (uml q geo.tr.1) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9023 q band) (BF9061 q band) (BF9026 q band) (umJ q ln) (atom6 q bad6) (LF5029 q jetPay) (LF5030 q jetPay) (LF5015 q duo) (uiN q b.p16) (ueR q b.p17) j8 j9 (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8007 q band) (BF8008 q band) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom7 q bad7) a17 a27 a46 y6 j3 y8 p5 p7 p2 z6 z8 C3 z9 (u3q q p6 pos) (uim q y1 pos) h4 S8 w8 y3 H8 L3 w3 H5 z1 h5 y2 (ubz q pos) z3 z5 z7 y4 w0 z4 M8 N0 D0 J7 p3 D1 D2 L8 D9
    ·exact uBw7 (z:=q) (uwd q b.r2) (boost77x158121 q jetPay) (payR3012081000 q prices) (payR3016742000 q prices) (payR3016746001 q duo) (uhS q b.p13) (payR35000300017 q jetPay) (payR35000300062 q jetPay) (payR38000300036 q rich80) (payR38000300044 q rich80) (payR4013300000 q prices) (payR4014021000 q prices) (payR41000300050 q jetPay) (payR41000300055 q duo) (payR44000300048 q rich80) (atom5900003 q bad4) (atom5900229 q fail80) (payR7013300002 q prices) (cash81 q band cash (c32 rfl) (je rfl) g0 (m0 rfl) neg) (atom5 q bad0) (uADq q r.hb) (ueo q b.p11) (uiy q b.r0) (ujs q r.ixn) (atom180567 q y5) (boost77x241133 q prices) (boost77x241134 q prices) (atom792411 q y5) (atom792416 q y5) (atom792419 q y5) (rectPrice77 q band) (split145002 q gate.cross145002) (grid790399 q cut326) (rect79x793414 q band) (cash79x793639 q cash (c32 rfl) (je rfl) g0 (m0 rfl) neg) (cash79x793669 q cash (c32 rfl) (je rfl) g0 (m0 rfl) neg) (uADr q r.r1) (uz4 q r.r5) (ueR q b.p17) z8 (uk5 q r.r7) z9 (ugu q r.ht) (uiN q b.p16) (uqA q b.hz) (give51 q prices) (uAAr q prices) (atom4819 q bad9) (LF6273 q prices) (boost77x20729 q jetPay) (boost77x20739 q jetPay) (boost77x154296 q jetPay) (boost77x156089 q jetPay) (boost77x157689 q jetPay) (boost77x162679 q jetPay) (boost77x173717 q jetPay) (uAAn q geo.tr.2) (BF9051 q band) (step77x32 q band) (contour77 q band) (cash77 q cash (c32 rfl) (je rfl) g0 (m0 rfl) neg) (split145030 q gate.cross145030) (atom4817 q y5) (atom4818 q bad8) (atom4820 q bad10) (atom4821 q bad11) (LF5014 q duo) (BF9002 q geo.tr.1) (BF9023 q band) (BF9026 q band) (atom6 q bad6) (LF5029 q jetPay) (LF5030 q jetPay) (LF5015 q duo) D2 (LF5055 q jetPay) (BF8007 q band) (BF8014 q band) (BF8006 q band) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom7 q bad7) a17 a27 a46 y6 j3 y8 p5 p7 p2 z6 C3 (u6H q p6 neg) (uin q y1 neg) h4 S8 w8 y3 H8 L3 w3 J0 j8 H5 z1 S1 h5 j9 y2 z3 z5 z7 w6 y4 w0 z4 M8 N0 D0 J7 p3 D1 L8 D9 G9
   | d =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have X2:JB+64<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl + cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have H2:=(band.cut32x73 rfl).2
    have y1:=rebate.1.1
    norm_num at y1
    have p6:=rebate.1.2
    norm_num at p6
    have a9:=atom9 q gate.crossPlus73
    have a17:=atom17 q y5
    have a19:=atom19 q gate.short41b
    have a20:=atom20 q gate.wr72
    have a46:=atom46 q fit.high
    have y6:=udf q b.p15
    have j3:=ue8 q r.r3
    have y8:=udr q b.p10
    have p5:=ud8 q r.r0
    have p7:=uen q r.r4
    have p2:=ueE q r.r6
    have Q2:=uApO q X2
    have z6:=umC q cut
    have z8:=uon q mn
    have z9:=upJ q H2
    have h4:=uft q boost0
    have S8:=u3s q boostT
    have w8:=uej q band.cc
    have y3:=udW q r.dn
    have H8:=uiY q bound
    have L3:=uid q gm
    have w3:=uf5 q r.tn
    have H4:=ugu q r.ht
    have y7:=udy q r.un
    have J0:=uiE q gn
    have j8:=ufd q r.ha
    have H5:=ug3 q jn
    have z1:=ueb q band.cap
    have S1:=umJ q ln
    have h5:=uge q lm
    have j9:=ufe q r.sn
    have y2:=udX q b.p9
    have z3:=udY q b.p16
    have z5:=ud3 q b.p8
    have z7:=ueI q band.xx
    have y4:=udh q b.n0
    have z4:=udt q b.n3
    have G0:=give66 q duo
    have L4:=uATq q duo
    have N4:=uCKt q jetPay
    have F1:=uCK1 q jetPay
    have N5:=uCK2 q jetPay
    have p0:=uyt q prices
    have J7:=uAAv q prices
    have p3:=u2E q prices
    have D1:=uAT6 q duo
    have D2:=uAT7 q duo
    have L8:=uAFC q band
    by_contra! bad
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBw4 (z:=q) (boost77x241316 q jetPay) (payR3012081000 q prices) (payR3016746001 q duo) (payR4013300000 q prices) (payR4014021000 q prices) (payR7013300002 q prices) (atom791719 q y5) (atom792419 q y5) (uATy q duo) (ueh q b.n1) (atom4819 q bad9) (boost77x173302 q duo) (atom180567 q y5) (step77x32 q band) (rectPrice77 q band) (atom4817 q y5) (atom4818 q bad8) (atom4821 q bad11) a9 (uADr q r.r1) (uk5 q r.r7) w3 z7 (uAAr q prices) (LF5005 q prices) (LF6193i q jetPay) (usA q geo.tr.2) (u2A q geo.tr.1) S8 (LF6194i q jetPay) (ueC q b.p14) w8 (BF9003 q geo.tr.2) (BF9014 q band) (BF9061 q band) (BF9026 q band) (LF5010 q jetPay) (LF5011 q jetPay) (atom11 q gate.crossFour73) (uiN q b.p16) (ueR q b.p17) (umJ q ln) (LF5012 q jetPay) (LF5013 q jetPay) (LF5014 q duo) (LF5015 q duo) (LF5016 q prices) (ug9 q b.p12) (ujf q b.p13) (urv q mv.roof.ldeg) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))<=0;dsimp only [q];linarith only [mv.roof.lq]) (uml q geo.tr.1) (uCFG q band) (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8005 q band) (atom0 q bad5) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a19 a20 y6 j3 y8 p5 p7 p2 Q2 z6 z8 z9 (u3q q p6 pos) (uim q y1 pos) h4 y3 H8 L3 y7 J0 j8 H5 z1 h5 j9 y2 (ubz q pos) z3 z5 y4 z4 G0 L4 N4 F1 N5 p0 J7 p3 D1 D2 L8
    ·exact uBw5 (z:=q) (atom11 q gate.crossFour73) (payR3012074000 q prices) (payR3012081000 q prices) (payR3016742000 q prices) (payR3016746001 q duo) (payR3016747000 q jetPay) (payR38000300036 q rich80) (payR38000300044 q rich80) (payR4013300000 q prices) (atom5900003 q bad4) (atom5900229 q fail80) (payR7013300002 q prices) (atom791719 q y5) (atom792416 q y5) (boost77x241316 q jetPay) (cash79x793639 q cash (c32 rfl) (by dsimp only [q];linarith only [jd rfl,band.zn,cashlo]) g0 (m0 rfl) neg) (atom4 q bad2) (ueh q b.n1) p3 (atom4817 q y5) (atom4818 q bad8) (atom4819 q bad9) (atom4821 q bad11) (LF6273 q prices) (atom180567 q y5) (atom180591 q y5) (step77x32 q band) (contour77 q band) (LF6193i q jetPay) (LF6194i q jetPay) (atom6 q bad6) (LF5010 q jetPay) (LF5011 q jetPay) (ueR q b.p17) (ueC q b.p14) (LF5014 q duo) (LF5016 q prices) (LF5006 q prices) (LF5012 q jetPay) (LF5013 q jetPay) (BF8005 q band) (BF8006 q band) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom5 q bad0) (atom7 q bad7) a9 a17 a46 y6 j3 y8 p5 p7 p2 Q2 z6 (u6H q p6 neg) (uin q y1 neg) h4 S8 w8 y3 H8 L3 w3 H4 J0 j8 H5 z1 S1 h5 j9 y2 z3 z5 z7 y4 z4 G0 N4 N5 J7 D1 D2 L8
   | z =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have H2:=(band.cut32x73 rfl).2
    have y1:=rebate.1.1
    norm_num at y1
    have p6:=rebate.1.2
    norm_num at p6
    have a17:=atom17 q y5
    have a19:=atom19 q gate.short41b
    have a20:=atom20 q gate.wr72
    have a27:=atom27 q fit.size
    have a46:=atom46 q fit.high
    have y6:=udf q b.p15
    have j3:=ue8 q r.r3
    have y8:=udr q b.p10
    have p5:=ud8 q r.r0
    have p7:=uen q r.r4
    have p2:=ueE q r.r6
    have z6:=umC q cut
    have z8:=uon q mn
    have z9:=upJ q H2
    have h4:=uft q boost0
    have w8:=uej q band.cc
    have y3:=udW q r.dn
    have H8:=uiY q bound
    have L3:=uid q gm
    have w3:=uf5 q r.tn
    have y7:=udy q r.un
    have H5:=ug3 q jn
    have z1:=ueb q band.cap
    have S1:=umJ q ln
    have h5:=uge q lm
    have y2:=udX q b.p9
    have z3:=udY q b.p16
    have z5:=ud3 q b.p8
    have z7:=ueI q band.xx
    have w6:=ueC q b.p14
    have y4:=udh q b.n0
    have w0:=ueh q b.n1
    have z4:=udt q b.n3
    have G0:=give66 q duo
    have L4:=uATq q duo
    have N2:=uCKq q jetPay
    have p0:=uyt q prices
    have D0:=uATy q duo
    have L0:=u4b q prices
    have J7:=uAAv q prices
    have p3:=u2E q prices
    have D1:=uAT6 q duo
    have D2:=uAT7 q duo
    have L8:=uAFC q band
    have D9:=uAvY q band
    by_contra! bad
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBw8 (z:=q) (atom10 q gate.crossFour68) (atom11 q gate.crossFour73) (atom180591 q y5) (atom180607 q y5) (atom180627 q y5) (boost77x241133 q prices) (payR3012074000 q prices) (payR3015238000 q prices) (payR3016742000 q prices) (payR4014021000 q prices) (payR4014021001 q jetPay) (payR41000300055 q duo) (LF6273 q prices) (payR7013300002 q prices) (atom791729 q y5) (atom792411 q y5) (atom792426 q y5) (atom792429 q y5) (atom792431 q y5) (uADr q r.r1) (uk5 q r.r7) (ugu q r.ht) (LF5219 q duo) (boost77x173302 q duo) (atom180567 q y5) (BF9003 q geo.tr.2) (stairPrice77x32 q band) w6 (uAAr q prices) (LF5006 q prices) (LF5014 q duo) (atom18 q gate.short63) (atom4819 q bad9) (BF9051 q band) (BF9002 q geo.tr.1) (atom4817 q y5) (atom4818 q bad8) (atom4821 q bad11) (guard77x9640 q gate.nqFour76) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (u3s q boostT) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (BF9023 q band) (uiE q gn) jf75 (LF5057 q jetPay) (LF5058 q jetPay) (LF5016 q prices) (atom0 q bad5) (atom2 q bad3) (atom7 q bad7) a17 a19 a20 a27 a46 y6 j3 y8 p5 p7 p2 z6 z8 z9 (u3q q p6 pos) (uim q y1 pos) h4 w8 y3 H8 L3 y7 H5 z1 S1 h5 y2 (ubz q pos) z3 z5 z7 y4 w0 z4 G0 L4 N2 p0 D0 L0 J7 p3 D1 D2 L8 D9
    ·exact uBw9 (z:=q) (atom180591 q y5) (atom180607 q y5) (payR3015853000 q prices) (payR3016742000 q prices) (payR4014021001 q jetPay) (LF5015 q duo) (payR7013300002 q prices) (atom792416 q y5) (atom792426 q y5) (u4b q prices) (step77x32 q band) (rectPrice77 q band) (atom180567 q y5) (boost77x241134 q prices) (stairPrice77x32 q band) (uAAr q prices) (LF5006 q prices) (LF5014 q duo) (atom4817 q y5) (atom4818 q bad8) (atom4819 q bad9) (atom4821 q bad11) (guard77x9640 q gate.nqFour76) (atom13 q gate.crossEven73) jf75 (LF5058 q jetPay) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom6 q bad6) (atom7 q bad7) a17 a27 a46 y6 j3 y8 p5 p7 p2 z6 (u6H q p6 neg) (uin q y1 neg) h4 w8 y3 H8 L3 w3 H5 z1 S1 h5 y2 z3 z5 z7 w6 y4 w0 z4 G0 N2 D0 J7 p3 D1 D2 L8 D9
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have p6:=rebate.1.2
   norm_num at p6
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q y5
   have a19:=atom19 q gate.short41b
   have y6:=udf q b.p15
   have N7:=uADq q r.hb
   have j3:=ue8 q r.r3
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have p2:=ueE q r.r6
   have z6:=umC q cut
   have z8:=uon q mn
   have S0:=unh q r.bn
   have h4:=uft q boost0
   have y3:=udW q r.dn
   have S9:=ulq q jt
   have y7:=udy q r.un
   have J0:=uiE q gn
   have S3:=ujs q r.ixn
   have j8:=ufd q r.ha
   have z1:=ueb q band.cap
   have h5:=uge q lm
   have j9:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have j4:=give45 q prices
   have M1:=uCIz q duo
   have L4:=uATq q duo
   have D0:=uATy q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBw2 (z:=q) (payR3015238000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (payR7013300002 q prices) p5 p2 z3 (uej q band.cc) y2 (uAT7 q duo) (LF5006 q prices) (LF5014 q duo) (uAT6 q duo) (uwt q band) j3 (uf5 q r.tn) (udh q b.n0) (j1 q fit.range) (ug3 q jn) a8 a17 a19 y6 N7 p7 z6 z8 (u3q q p6 pos) (uim q y1 pos) (ugM q bad) S0 h4 y3 S9 y7 J0 S3 j8 z1 h5 j9 (ubz q pos) j4 M1 L4 D0
   ·exact uBw3 (z:=q) (ujr q L7) (payR3015238000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (ug5 q rfl) (payR7013300002 q prices) (atom11 q gate.crossFour73) (uej q band.cc) (ueC q b.p14) (uAT7 q duo) (LF5006 q prices) (LF5014 q duo) (uAT6 q duo) (give74 q prices) (atom10 q gate.crossFour68) (uAAv q prices) (uwt q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (uf5 q r.tn) (udh q b.n0) (j1 q fit.range) (ug3 q jn) a8 a17 a19 y6 j3 p5 p7 p2 z6 z8 (u6H q p6 neg) (uin q y1 neg) (ugM q bad) S0 h4 y3 S9 y7 J0 j8 z1 h5 j9 y2 z3 j4 M1 L4 D0
theorem uDfo {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 32 d C S74->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 32 d C->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have H2:=(band.cut32x73 rfl).2
 have y1:=rebate.1.1
 norm_num at y1
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have y6:=udf q b.p15
 have y8:=udr q b.p10
 have j7:=ug9 q b.p12
 have z2:=ueo q b.p11
 have D6:=uwd q b.r2
 have y9:=ueR q b.p17
 have w2:=uiy q b.r0
 have z6:=umC q cut
 have z8:=uon q mn
 have K6:=uoP q b.r1
 have L2:=uiz q b.r3
 have z9:=upJ q H2
 have y3:=udW q (le_refl 0)
 have w1:=ui6 q ht
 have y7:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have j5:=uiN q b.p16
 have z5:=ud3 q b.p8
 have L1:=uhS q b.p13
 have w6:=ueC q b.p14
 have D8:=uuE q rfl
 have w9:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z4:=udt q b.n3
 have j4:=give45 q (by simpa only [q,y0] using prices)
 have J3:=give51 q (by simpa only [q,y0] using prices)
 have H1:=give74 q (by simpa only [q,y0] using prices)
 have M5:=uCJs q (by simpa only [q,y0] using spduo) rfl
 have K9:=uCJ9 q (by simpa only [q,y0] using duo) rfl (by norm_num [q])
 have S6:=uCKD q (by simpa only [q,y0] using duo) rfl
 have w7:=uAAr q (by simpa only [q,y0] using prices)
 have p0:=uyt q (by simpa only [q,y0] using prices)
 have L0:=u4b q (by simpa only [q,y0] using prices)
 have p3:=u2E q (by simpa only [q,y0] using prices)
 have F6:=uww q geo.tr.2
 have S2:=uws q geo.tr.1
 have J6:=usA q geo.tr.2
 have D5:=u2A q geo.tr.1
 have C2:=uAeu q geo.tr.1
 have j6:=u7N q band
 have H7:=uvs q geo.tr.1
 have h9:=u0M q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBn9 (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) (lift78x231907 q (by simpa only [q,y0] using prices)) (stairPrice77x32 q band) (uqA q b.hz) (LF5005 q (by simpa only [q,y0] using prices)) (uAws q (by simpa only [q,y0] using duo)) y9 z4 w7 (BF9014 q band) a8 a19 y6 y8 z2 z6 z8 z9 (uim q y1 pos) (ugS q bad) y3 w1 y7 z1 y2 (ubz q pos) z5 w9 y4 j4 H1 S6
  ·exact uBoA (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) (lift78x231907 q (by simpa only [q,y0] using prices)) (stairPrice77x32 q band) (uej q band.cc) (ueI q band.xx) (uqA q b.hz) (LF5005 q (by simpa only [q,y0] using prices)) (uAws q (by simpa only [q,y0] using duo)) z4 w7 (BF9014 q band) a8 a19 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugS q bad) y3 w1 y7 z1 y2 z3 w9 y4 j4 H1 S6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoB (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) K6 a18 (uqA q b.hz) (uf5 q le_rfl) (ueI q band.xx) (uej q band.cc) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | z=>exact(Or.inr ⟨(LF6004 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6005 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a9 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 z9 (uim q y1 pos) (uf9 q bad) y3 w1 y7 z1 y2 (ubz q pos) z3 j5 z5 y4 w0 j4 J3 w7 j6 S2 h9
  ·exact uBoC (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) a18 z5 w6 (uqA q b.hz) (uf5 q le_rfl) (uej q band.cc) (ueI q band.xx) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | z=>exact(Or.inr ⟨(LF6004 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6005 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a9 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 K6 z9 (uin q y1 neg) (uf9 q bad) y3 w1 y7 z1 y2 z3 j5 y4 w0 j4 J3 w7 C2 j6 D5 F6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoD (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) a12 (atom34 q bad) y6 y8 z2 y9 z6 z8 z9 (uim q y1 pos) y3 w1 y7 y2 z5 w6 w9 y4 z4 S6 p0 p3
  ·exact uBoE (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) a12 (atom34 q bad) y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) y3 w1 y7 y2 z3 w6 w9 y4 z4 S6 p0 p3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoG (z:=q) (uoP q b.r1) (payR3015238000 q (by simpa only [q,y0] using prices)) (ud3 q b.p8) a8 a9 a18 a19 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 z9 (uim q y1 pos) (ugA q bad) y3 w1 y7 z1 y2 (ubz q pos) z3 j5 y4 w0 z4 j4 w7 p3 j6 S2 J6
  ·exact uBoH (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) a8 a9 a18 a19 a20 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugA q bad) y3 w1 y7 z1 y2 z3 y4 w0 z4 j4 w7 p3 j6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoI (z:=q) (LF6273 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom140972 q gate.crossRear9) w2 z3 (uAws q (by simpa only [q,y0] using duo)) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | z=>exact(Or.inr ⟨(LF6004 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6005 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a12 y9 (uf5 q le_rfl) (LF5060 q (by simpa only [q,y0] using prices)) (uej q band.cc) (ueI q band.xx) j4 H1 a13 w0 p0 j6 (BF8041 q band) (atom11 q gate.crossFour73) y6 y8 z2 z6 z8 z9 (uim q y1 pos) (ugL q bad) y3 w1 y7 z1 y2 (ubz q pos) z5 D8 y4 J3 K9 w7 p3
  ·exact uBoJ (z:=q) (LF6273 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom140972 q gate.crossRear9) z5 w6 (uAws q (by simpa only [q,y0] using duo)) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | z=>exact(Or.inr ⟨(LF6004 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6005 q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a12 (uf5 q le_rfl) (uej q band.cc) (ueI q band.xx) (LF5060 q (by simpa only [q,y0] using prices)) j4 H1 a13 w0 p0 j6 (BF8041 q band) (atom11 q gate.crossFour73) y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugL q bad) y3 w1 y7 z1 y2 z3 D8 y4 J3 K9 w7 p3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoK (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (udt q b.n3) a12 y6 y8 z2 y9 z6 z8 z9 (uim q y1 pos) (ugK q bad) y3 w1 y7 z1 y2 z5 w6 w9 y4 S6 p0 p3
  ·exact uBoL (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (udt q b.n3) a12 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugK q bad) y3 w1 y7 z1 y2 z3 w6 w9 y4 S6 p0 p3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoM (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) a12 y6 y8 z2 y9 z6 z8 z9 (uim q y1 pos) (ugJ q bad) y3 w1 y7 y2 z5 w6 w9 y4 z4 S6 p0 p3
  ·exact uBoN (z:=q) (atom11130 q gate.crossEven73x77) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) a12 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugJ q bad) y3 w1 y7 y2 z3 w6 w9 y4 z4 S6 p0 p3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoO (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) y6 z2 z5 (uAws q (by simpa only [q,y0] using duo)) (LF5006 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) a8 a9 a19 y8 y9 z6 z8 z9 (uim q y1 pos) (ugC q bad) y3 w1 y7 z1 y2 (ubz q pos) j5 w9 y4 z4 j4 H1 S6 w7 p3 j6 H7 J6
  ·exact uBoP (z:=q) (payR3015238000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (LF5005 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) a8 a9 a19 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugC q bad) y3 w1 y7 z1 y2 z3 w9 y4 z4 j4 H1 S6 w7 p3 j6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoR (z:=q) a12 a13 z2 y9 w2 z6 z8 z9 (uim q y1 pos) (ugE q bad) y3 w1 y7 z1 y2 (ubz q pos) z3 y4 w7 p0 p3
  ·exact uBoS (z:=q) y9 w0 (LF5016 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) a12 a13 z2 w2 z6 z8 L2 z9 (uin q y1 neg) (ugE q bad) y3 w1 y7 y2 z3 L1 D8 y4 z4 K9 w7 p0 p3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBt6 (z:=q) (uiz q b.r3) (lift78x231800 q (by simpa only [q,y0] using prices)) (lift78x231907 q (by simpa only [q,y0] using prices)) (uhS q b.p13) (uqA q b.hz) (LF5006 q (by simpa only [q,y0] using prices)) a8 a19 y6 y8 z2 y9 w2 z6 z8 z9 (uim q y1 pos) (ugB q bad) y3 w1 y7 y2 z3 w9 y4 z4 S6 w7 L0
  ·exact uBt7 (z:=q) (lift78x231800 q (by simpa only [q,y0] using prices)) (lift78x231907 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (LF5006 q (by simpa only [q,y0] using prices)) a8 a19 z2 y9 w2 z6 z8 L2 z9 (uin q y1 neg) (ugB q bad) y3 w1 y7 y2 z3 L1 w9 y4 z4 S6 w7 L0
 ·by_contra! bad
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBoT (z:=q) (atom19 q gate.short41b) (payR3015238000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (step77x32 q band) a18 (atom4822 q j0) (atom4824 q h6) (guard77x9642 q gate.cross22) a8 p3 (LF5006 q (by simpa only [q,y0] using prices)) w6 (uej q band.cc) (ueI q band.xx) (BF9026 q band) y9 (uf5 q le_rfl) (LF5217 q (by simpa only [q,y0] using spduo)) (LF5218 q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) J3 H1 w7 j6 a9 a20 y6 y8 z2 z6 z8 z9 (uim q y1 pos) (ulDWide q b.n3 j0) (uhRWide q b.n3 L6) y3 w1 y7 z1 y2 (ubz q pos) z5 w9 y4 w0 j4 M5
  ·exact uBoU (z:=q) (atom19 q gate.short41b) (payR3015238000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (atom4822 q j0) a8 p3 (LF5006 q (by simpa only [q,y0] using prices)) w6 (BF9026 q band) (uf5 q le_rfl) (uej q band.cc) (ueI q band.xx) (LF5217 q (by simpa only [q,y0] using spduo)) (LF5218 q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) J3 H1 w7 j6 a9 a20 y6 y8 z2 y9 z6 z8 z9 (uin q y1 neg) (ulDWide q b.n3 j0) (uhRWide q b.n3 L6) y3 w1 y7 z1 y2 z5 w9 y4 w0 j4 M5
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdG (z:=q) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) (lift78x231801 q (by simpa only [q,y0] using prices)) (boost77x241219 q (by simpa only [q,y0] using prices)) (boost77x241223 q (by simpa only [q,y0] using prices)) (step77x32 q band) (rectPrice77 q band) (stairPrice77x32 q band) (atom11130 q gate.crossEven73x77) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) j7 L2 (uej q band.cc) (uf5 q (le_refl 0)) j5 (ueI q band.xx) L0 (LF5005 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) (LF5060 q (by simpa only [q,y0] using prices)) J6 D5 (uCFG q band) (BF8004 q geo.tr.2) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF9051 q band) (LF6273 q (by simpa only [q,y0] using prices)) z2 w2 z1 z3 w0 (u2E q (by simpa only [q,y0] using prices)) z4 z5 H1 (give51 q (by simpa only [q,y0] using prices)) (BF8007 q band) a12 a13 y6 y8 y9 z6 z8 z9 (uim q y1 pos) (umf q badR) (ugj q badL) y3 w1 y7 y2 (ubz q pos) y4 w7 p0
  ·exact uAdH (z:=q) (payR3013583000 q (by simpa only [q,y0] using prices)) (payR3015238000 q (by simpa only [q,y0] using prices)) y6 (boost77x241219 q (by simpa only [q,y0] using prices)) (boost77x241223 q (by simpa only [q,y0] using prices)) S2 (rectPrice77 q band) (split145030 q gate.cross145030) (lift78x231800 q (by simpa only [q,mul_zero,add_zero] using prices)) (lift78x231801 q (by simpa only [q,mul_zero,add_zero] using prices)) y8 j5 (LF5060 q (by simpa only [q,y0] using prices)) (BF9003 q geo.tr.2) j7 (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (BF9002 q geo.tr.1) (uej q band.cc) (uf5 q (le_refl 0)) (ueI q band.xx) w6 H1 L0 (LF5005 q (by simpa only [q,y0] using prices)) (LF5006 q (by simpa only [q,y0] using prices)) (uCFG q band) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF9051 q band) (LF6273 q (by simpa only [q,y0] using prices)) y9 z1 w0 (u2E q (by simpa only [q,y0] using prices)) (give51 q (by simpa only [q,y0] using prices)) (LF5007 q (by simpa only [q,y0] using prices)) (BF8007 q band) a12 a13 z2 w2 z6 z8 L2 z9 (uin q y1 neg) (umf q badR) (ugj q badL) y3 w1 y7 y2 z3 L1 y4 z4 w7 p0
theorem uCYb {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 32 d C S74->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 32 d C->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have K5:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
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
 have H2:=(band.cut32x73 rfl).2
 have y1:=rebate.1.1
 norm_num at y1
 have L7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a12:=atom12 q gate.cross3
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have y6:=udf q b.p15
 have j3:=ue8 q r.r3
 have y8:=udr q b.p10
 have p5:=ud8 q r.r0
 have p7:=uen q r.r4
 have z2:=ueo q b.p11
 have y9:=ueR q b.p17
 have p2:=ueE q r.r6
 have z6:=umC q cut
 have z8:=uon q mn
 have z9:=upJ q H2
 have S5:=ury q ri
 have S0:=unh q r.bn
 have w8:=uej q band.cc
 have y3:=udW q r.dn
 have L9:=ujr q L7
 have w3:=uf5 q r.tn
 have H4:=ugu q r.ht
 have y7:=udy q r.un
 have S3:=ujs q r.ixn
 have j8:=ufd q r.ha
 have z1:=ueb q band.cap
 have j9:=ufe q r.sn
 have y2:=udX q b.p9
 have z3:=udY q b.p16
 have z5:=ud3 q b.p8
 have z7:=ueI q band.xx
 have w6:=ueC q b.p14
 have w9:=ug5 q rfl
 have y4:=udh q b.n0
 have w0:=ueh q b.n1
 have z4:=udt q b.n3
 have j4:=give45 q prices
 have J3:=give51 q prices
 have G1:=give68 q duo
 have Q9:=uAwj q duo
 have N9:=uCJ8 q duo
 have K7:=uAws q duo
 have w7:=uAAr q prices
 have p0:=uyt q prices
 have G4:=uAgG q duo
 have L0:=u4b q prices
 have K2:=uAyT q duo
 have p3:=u2E q prices
 have X0:=uAy8 q duo
 have D3:=uAUE q duo
 have J9:=uwt q band
 have G7:=u4R q K5
 have G8:=u4S q band
 have C1:=uCFH q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdV (z:=q) (boost77x241133 q prices) (ugD77a q mv.dn mv.tn (j2 mv.dn bad)) (lift78x231402 q prices) (LF6273 q prices) (guard77x9640 q gate.nqFour76) (atom8 q gate.cross15) (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (atom11 q gate.crossFour73) z9 (u2E q prices) (LF5004 q prices) (LF5005 q prices) (LF5006 q prices) y8 y3 (LF5007 q prices) J9 a10 a19 a35 y6 j3 p5 p7 p2 z6 z8 (uim q y1 pos) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) H4 y7 j8 z1 j9 y2 z3 y4 w0 z4 L0
  ·exact uAdW (z:=q) (boost77x241133 q prices) (ugD77a q mv.dn mv.tn (j2 mv.dn bad)) (lift78x231402 q prices) (LF6273 q prices) (guard77x9640 q gate.nqFour76) (atom8 q gate.cross15) (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (atom11 q gate.crossFour73) z9 (u2E q prices) (LF5004 q prices) (LF5005 q prices) (LF5006 q prices) y3 (LF5007 q prices) J9 a10 a19 a35 y6 j3 p5 p7 p2 z6 z8 (uin q y1 neg) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) H4 y7 j8 z1 j9 y2 z3 y4 w0 z4 L0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxA (z:=q) a8 a19 y6 y8 z2 y9 z6 z8 z9 (uim q y1 pos) (ugb q bad) y3 w3 y7 z1 y2 z5 w6 w0 z4 p3
  ·exact uAtr (z:=q) a8 a19 y6 y8 z2 y9 p2 z6 z8 z9 (uin q y1 neg) (ugb q bad) y3 L9 w3 S3 z1 y2 z3 w6 w9 w0 z4 p3
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBxB (z:=q) (boost77x241219 q prices) (payR3015238000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (payR4013300000 q prices) (payR4014021000 q prices) (uAAv q prices) (lift78x231402 q prices) (lift78x231801 q prices) (lift78x231907 q prices) (BF8001 q band) (BF9003 q geo.tr.2) (rectPrice77 q band) (atom140972 q gate.crossRear9) (BF9026 q band) (ug9 q b.p12) (uwd q b.r2) (uiy q b.r0) (uoP q b.r1) z3 (uiN q b.p16) (ujf q b.p13) (BF9002 q geo.tr.1) (LF5006 q prices) (LF6273 q prices) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9051 q band) (stairPrice77x32 q band) L9 w9 (uqA q b.hz) (BF9014 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z=>exact(Or.inr ⟨(LF6004 q J75 jf75 jp75),(LF6005 q J75 jf75 jp75)⟩)) a8 a10 a12 a19 y6 y8 z2 y9 z6 z8 z9 (uim q y1 pos) S5 S0 w8 y3 w3 y7 z1 y2 z5 z7 w6 y4 w0 z4 j4 J3 G1 Q9 N9 K7 w7 p0 G4 L0 K2 p3 X0 D3 J9 G7 G8 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBxC (z:=q) (boost77x241219 q prices) (payR3015238000 q prices) (payR3016742000 q prices) (payR4013300000 q prices) (give74 q prices) (lift78x231402 q prices) (lift78x231907 q prices) (rectPrice77 q band) (uqA q b.hz) (LF5006 q prices) (LF6273 q prices) (guard77x9642 q gate.cross22) (uiy q b.r0) (uAAv q prices) (BF9026 q band) a8 a10 a12 a19 y6 y8 z2 y9 p2 z6 z8 z9 (uin q y1 neg) S0 w8 y3 L9 w3 y7 S3 z1 y2 z3 z7 w6 w9 y4 w0 z4 j4 J3 G1 Q9 K7 w7 p0 G4 L0 K2 p3 D3 J9 C1 G7 G8 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm y5
  constructor
  ·obtain⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    obtain⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,trial,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have H2:=(band.cut32x73 rfl).2
    have y1:=rebate.1.1
    norm_num at y1
    have a11:=atom11 q gate.crossFour73
    have a12:=atom12 q gate.cross3
    have a13:=atom13 q gate.crossEven73
    have a17:=atom17 q y5
    have y6:=udf q b.p15
    have j3:=ue8 q r.r3
    have y8:=udr q b.p10
    have p5:=ud8 q r.r0
    have p7:=uen q r.r4
    have z2:=ueo q b.p11
    have y9:=ueR q b.p17
    have p2:=ueE q r.r6
    have z6:=umC q cut
    have z8:=uon q mn
    have z9:=upJ q H2
    have h4:=uft q boost0
    have y3:=udW q r.dn
    have H8:=uiY q bound
    have L3:=uid q gm
    have y7:=udy q r.un
    have H5:=ug3 q jn
    have z1:=ueb q band.cap
    have S1:=umJ q ln
    have h5:=uge q lm
    have C5:=uBUE q trialCap
    have y2:=udX q b.p9
    have z3:=udY q b.p16
    have z5:=ud3 q b.p8
    have y4:=udh q b.n0
    have z4:=udt q b.n3
    have G1:=give68 q duo
    have M0:=uCIh q trialPay
    have p0:=uyt q prices
    have G4:=uAgG q duo
    have L0:=u4b q prices
    have p3:=u2E q prices
    have D3:=uAUE q duo
    have L8:=uAFC q band
    by_contra! bad
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBxH (z:=q) (payR3015853000 q prices) (atom5 q bad0) (atom10 q gate.crossFour68) (urv q r.r2) (uADr q r.r1) (uz4 q r.r5) (ug9 q b.p12) (uiy q b.r0) (uk5 q r.r7) (uej q band.cc) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (ueI q band.xx) (atom4818 q bad8) (atom180567 q y5) (BF9002 q geo.tr.1) (BF9051 q band) (rectPrice77 q band) (BF9014 q band) (atom4817 q y5) (atom4819 q bad9) (atom4821 q bad11) (atom6 q bad6) (ugu q r.ht) (by obtain⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF6002 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (BF9025 q band) j3 H8 y4 G4 D3 (umJ q ln) (by obtain⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF5059 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) y9 p2 z3 (LF5016 q prices) (LF5006 q prices) (atom0 q bad5) (atom4 q bad2) (uAAv q prices) (uwt q band) (atom2 q bad3) (atom7 q bad7) a12 a13 a17 y6 y8 p5 p7 z6 z8 z9 (uim q y1 pos) h4 y3 L3 y7 H5 z1 h5 C5 y2 (ubz q pos) z5 z4 G1 M0 p0
    ·exact uBxI (z:=q) (payR3012074000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (payR7013300002 q prices) (atom791719 q y5) (atom10 q gate.crossFour68) (atom4819 q bad9) (atom180567 q y5) (atom180591 q y5) (step77x32 q band) (rectPrice77 q band) (ueh q b.n1) (atom4818 q bad8) (atom4821 q bad11) (BF9014 q band) (BF9025 q band) (BF9051 q band) (atom4817 q y5) (ugu q r.ht) (LF5006 q prices) (by obtain⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF6002 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (uej q band.cc) (ueI q band.xx) (uAAv q prices) (by obtain⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF5059 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom6 q bad6) (atom7 q bad7) (atom11 q gate.crossFour73) a12 a13 a17 y6 j3 y8 p5 p7 z2 y9 p2 z6 z8 z9 (uin q y1 neg) h4 y3 H8 L3 y7 H5 z1 S1 h5 C5 y2 z3 z5 y4 z4 G1 M0 p0 G4 L0 p3 D3 L8
   | d =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have X2:JB+64<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl + cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have H2:=(band.cut32x73 rfl).2
    have y1:=rebate.1.1
    norm_num at y1
    have a9:=atom9 q gate.crossPlus73
    have a12:=atom12 q gate.cross3
    have a17:=atom17 q y5
    have Q1:=urv q r.r2
    have y6:=udf q b.p15
    have j3:=ue8 q r.r3
    have y8:=udr q b.p10
    have K8:=uz4 q r.r5
    have j7:=ug9 q b.p12
    have p5:=ud8 q r.r0
    have p7:=uen q r.r4
    have y9:=ueR q b.p17
    have p2:=ueE q r.r6
    have Q2:=uApO q X2
    have z6:=umC q cut
    have z8:=uon q mn
    have Q3:=uk5 q r.r7
    have z9:=upJ q H2
    have N8:=uApR q le
    have S5:=ury q ri
    have h4:=uft q boost0
    have S8:=u3s q boostT
    have y3:=udW q r.dn
    have H8:=uiY q bound
    have L3:=uid q gm
    have H4:=ugu q r.ht
    have j8:=ufd q r.ha
    have H5:=ug3 q jn
    have z1:=ueb q band.cap
    have S1:=umJ q ln
    have h5:=uge q lm
    have j9:=ufe q r.sn
    have y2:=udX q b.p9
    have z3:=udY q b.p16
    have j5:=uiN q b.p16
    have z5:=ud3 q b.p8
    have L5:=ujf q b.p13
    have y4:=udh q b.n0
    have w0:=ueh q b.n1
    have z4:=udt q b.n3
    have M9:=uCKb q jetPay
    have N1:=uCKg q jetPay
    have p0:=uyt q prices
    have G4:=uAgG q duo
    have L0:=u4b q prices
    have K2:=uAyT q duo
    have X0:=uAy8 q duo
    have D3:=uAUE q duo
    have J4:=uqG q geo.tr.1
    have L8:=uAFC q band
    have G9:=uAvZ q band
    by_contra! bad
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBxF (z:=q) (payR3015853000 q prices) (atom791719 q y5) (atom792419 q y5) (atom5 q bad0) (atom10 q gate.crossFour68) (uADr q r.r1) (uiy q b.r0) (uf5 q r.tn) (udy q r.un) (atom4818 q bad8) (atom4819 q bad9) (atom180567 q y5) (atom180591 q y5) (BF9051 q band) (rectPrice77 q band) (atom4817 q y5) (atom4821 q bad11) (BF9014 q band) H4 (by obtain⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF6002 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (BF9025 q band) (by obtain⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF5059 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (LF5016 q prices) (LF5006 q prices) (atom4 q bad2) (uAAv q prices) (uej q band.cc) (ueI q band.xx) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a9 a12 a17 Q1 y6 j3 y8 K8 j7 p5 p7 y9 p2 Q2 z6 z8 Q3 z9 (uim q y1 pos) N8 S5 h4 S8 y3 H8 L3 j8 H5 z1 S1 h5 j9 y2 (ubz q pos) z3 j5 z5 L5 y4 w0 z4 M9 N1 p0 G4 L0 K2 X0 D3 L8 G9 J4
    ·exact uBxG (z:=q) (atom11 q gate.crossFour73) (payR3012074000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (udy q r.un) (payR4013300000 q prices) (atom5 q bad0) (atom10 q gate.crossFour68) (atom4819 q bad9) (atom180567 q y5) (atom180591 q y5) (lift78x191333 q duo) (boost77x241133 q prices) (atom791719 q y5) (atom792419 q y5) (step77x32 q band) (rectPrice77 q band) (rect79x793414 q band) (atom4818 q bad8) (atom4821 q bad11) (BF9014 q band) (BF9025 q band) (BF9051 q band) (atom4817 q y5) (LF5005 q prices) y9 (uej q band.cc) z5 (ueI q band.xx) (LF5016 q prices) (LF5006 q prices) (atom4 q bad2) (by obtain⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF5059 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (uAAv q prices) (atom0 q bad5) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a12 a17 y6 j3 y8 p5 p7 p2 Q2 z6 z8 z9 (uin q y1 neg) h4 S8 y3 H8 L3 H4 j8 H5 z1 S1 h5 j9 y2 z3 y4 w0 z4 M9 N1 G4 L0 K2 D3 L8 G9
   | z =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have y1:=rebate.1.1
    norm_num at y1
    have a17:=atom17 q y5
    have y6:=udf q b.p15
    have j3:=ue8 q r.r3
    have y8:=udr q b.p10
    have p5:=ud8 q r.r0
    have p7:=uen q r.r4
    have z6:=umC q cut
    have D7:=u1h q b.cor
    have S5:=ury q ri
    have h4:=uft q boost0
    have S8:=u3s q boostT
    have w8:=uej q band.cc
    have y3:=udW q r.dn
    have H8:=uiY q bound
    have L3:=uid q gm
    have j8:=ufd q r.ha
    have H5:=ug3 q jn
    have S1:=umJ q ln
    have h5:=uge q lm
    have j9:=ufe q r.sn
    have y2:=udX q b.p9
    have z5:=ud3 q b.p8
    have z7:=ueI q band.xx
    have y4:=udh q b.n0
    have G1:=give68 q duo
    have K7:=uAws q duo
    have N3:=uCKs q jetPay
    have F2:=uCLA q jetPay
    have F3:=uCLW q jetPay
    have p0:=uyt q prices
    have L0:=u4b q prices
    have p3:=u2E q prices
    by_contra! bad
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact uBxJ (z:=q) (payR3012074000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (LF6004 q JB jf75 jetPay) (payR7013300002 q prices) (atom792411 q y5) (rectPrice77 q band) (atom10 q gate.crossFour68) (atom4817 q y5) (atom4818 q bad8) (atom4819 q bad9) (atom4821 q bad11) (atom180567 q y5) (atom180591 q y5) (BF9051 q band) (step77x32 q band) (u2A q geo.tr.1) (ugu q r.ht) (LF6005 q JB jf75 jetPay) (ueR q b.p17) (uiy q b.r0) (uqG q geo.tr.1) y8 (atom12 q gate.cross3) p5 (uon q (by have v75:=band.mn;norm_num at v75;exact v75)) (upJ q H2) h4 y3 (udy q r.un) (ueb q band.cap) z5 (ueh q b.n1) (udt q b.n3) (atom2 q bad3) (uAgG q duo) (uAy8 q duo) (uAUE q duo) (ueo q b.p11) (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (umJ q ln) (atom19 q gate.short41b) (LF5016 q prices) (LF5006 q prices) (uiE q gn) (LF5061 q JB jf75 jetPay) (atom11 q gate.crossFour73) (uAyT q duo) (atom1 q bad1) (ug9 q b.p12) (uk5 q r.r7) (uiN q b.p16) (ujf q b.p13) (uADr q mv.roof.lphi) (uAAv q prices) (ueE q r.r6) (udY q b.p16) (uwt q band) (uqG q geo.tr.1) (BF8005 q band) (atom0 q bad5) (atom6 q bad6) (atom7 q bad7) a17 y6 j3 p7 z6 (uim q y1 pos) D7 S5 S8 w8 H8 L3 j8 H5 h5 j9 y2 z7 y4 G1 K7 N3 p0 p3
    ·exact uBxK (z:=q) (atom140972 q gate.crossRear9) (payR3012074000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (udy q r.un) (ueC q b.p14) (LF6004 q JB jf75 jetPay) (LF6005 q JB jf75 jetPay) (payR7013300002 q prices) (rectPrice77 q band) (contour77 q band) (atom10 q gate.crossFour68) (atom11 q gate.crossFour73) (atom180567 q y5) (atom180591 q y5) (step77x32 q band) (ueh q b.n1) (atom4818 q bad8) (BF9025 q band) (BF9051 q band) (ugu q r.ht) (atom4817 q y5) (atom4819 q bad9) (atom4821 q bad11) (LF5005 q prices) (guard77x9642 q gate.cross22) j3 (ueE q r.r6) (uon q (by have v75:=band.mn;norm_num at v75;exact v75)) (upJ q H2) (ueb q band.cap) (udY q b.p16) (udt q b.n3) (uAgG q duo) (uAUE q duo) (uge q lm) (atom7 q bad7) S8 (LF5016 q prices) (LF5006 q prices) (atom0 q bad5) (LF5061 q JB jf75 jetPay) (uAAv q prices) (atom2 q bad3) (uwt q band) (atom6 q bad6) a17 y6 y8 p5 p7 z6 (uin q y1 neg) h4 w8 y3 H8 L3 H5 S1 y2 (u6I q neg) z5 z7 y4 G1 N3 F2 F3 p0 L0 p3
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have H2:=(band.cut32x73 rfl).2
   have y1:=rebate.1.1
   norm_num at y1
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q y5
   have a19:=atom19 q gate.short41b
   have y6:=udf q b.p15
   have j3:=ue8 q r.r3
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have p2:=ueE q r.r6
   have z6:=umC q cut
   have z8:=uon q mn
   have z9:=upJ q H2
   have S0:=unh q r.bn
   have h4:=uft q boost0
   have y3:=udW q r.dn
   have w3:=uf5 q r.tn
   have S9:=ulq q jt
   have y7:=udy q r.un
   have J0:=uiE q gn
   have j8:=ufd q r.ha
   have z1:=ueb q band.cap
   have h5:=uge q lm
   have j9:=ufe q r.sn
   have y2:=udX q b.p9
   have z3:=udY q b.p16
   have z5:=ud3 q b.p8
   have Q9:=uAwj q duo
   have D3:=uAUE q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBxD (z:=q) (payR3015238000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (payR7013300002 q prices) (ug9 q b.p12) (lift78x191333 q duo) (urv q r.r2) (uz4 q r.r5) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (LF5060 q prices) (atom180591 q y5) (BF9002 q geo.tr.1) (BF9051 q band) (uej q band.cc) (ueI q band.xx) (ueC q b.p14) (guard77x9640 q gate.nqFour76) (BF8006 q band) (udt q b.n3) (LF5006 q prices) (LF5005 q prices) (atom12 q gate.cross3) p2 j8 j9 z3 (udh q b.n0) (uAws q duo) (uAgG q duo) (u2E q prices) (j1 q fit.range) (atom11 q gate.crossFour73) (give68 q duo) (H6 q fit.low) (uAyT q duo) (LF5016 q prices) (uwt q band) a8 a9 a17 a19 y6 j3 p5 p7 z6 z8 z9 (uim q y1 pos) (ugM q bad) S0 h4 y3 w3 S9 y7 J0 z1 h5 y2 (ubz q pos) z5 Q9 D3
   ·exact uBxE (z:=q) (ujr q L7) (payR3015238000 q prices) (payR3015853000 q prices) (payR3016742000 q prices) (ug5 q rfl) (payR7013300002 q prices) (lift78x191333 q duo) (uk5 q r.r7) (ug3 q jn) (ueC q b.p14) (give45 q prices) (atom4817 q y5) (LF5060 q prices) (LF6273 q prices) (guard77x9640 q gate.nqFour76) (uAAn q geo.tr.2) (uAeu q geo.tr.1) (BF8006 q band) (BF9051 q band) (step77x32 q band) (uAAr q prices) (LF5005 q prices) (uiN q b.p16) (ueR q b.p17) (uhS q b.p13) (uej q band.cc) (ujf q b.p13) (ueI q band.xx) (uADr q mv.roof.lphi) (uz4 q r.r5) (give74 q prices) (uAvZ q band) (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (atom12 q gate.cross3) (udh q b.n0) (uAws q duo) (uAgG q duo) (u2E q prices) (j1 q fit.range) (atom10 q gate.crossFour68) (udt q b.n3) (uAyT q duo) (LF5016 q prices) (LF5006 q prices) (atom11 q gate.crossFour73) (give68 q duo) (H6 q fit.low) (uwt q band) a8 a9 a17 a19 y6 j3 p5 p7 p2 z6 z8 z9 (uin q y1 neg) (ugM q bad) S0 h4 y3 w3 S9 y7 J0 j8 z1 h5 j9 y2 z3 Q9 D3
end ProximityPrize.SubmissionBinaryLower.ucl
