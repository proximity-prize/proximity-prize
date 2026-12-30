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
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x17
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x18
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x19
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x20
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x5
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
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
private theorem shift76 (d:Line53) (g:ℤ): d.total g 0 0 = d.total g 0 (2*0+0):=by norm_num
theorem uDfk {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d -> 0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 256 d C S74 -> 0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using duo
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom12 q gate.cross3
 have _g0:=atom11130 q gate.crossEven73x77
 have _g1:=BF9017 q gate.crossEven75
 have _g2:=guard77x9640 q gate.nqFour76
 have _g3:=atom11 q gate.crossFour73
 have _g4:=atom9 q gate.crossPlus73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have f5:=atom11 q gate.crossFour73
 have d8:=atom13 q gate.crossEven73
 have e7:=atom18 q gate.short63
 have f0:=atom19 q gate.short41b
 have e6:=atom20 q gate.wr72
 have c2:=atom29 q fine256
 have c1:=udf q b.p15
 have b9:=udr q b.p10
 have e9:=ug9 q b.p12
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have c4:=uiy q b.r0
 have e8:=uiz q b.r3
 have b2:=um2 q cut
 have b3:=upi q mn
 have f1:=ury q ri
 have d2:=uej q band.cc
 have b4:=udW q (le_refl 0)
 have c8:=uf5 q (le_refl 0)
 have e2:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have c0:=ueb q band.cap
 have b6:=udX q b.p9
 have c5:=udY q b.p16
 have d9:=uiN q b.p16
 have d3:=ud3 q b.p8
 have f2:=ujf q b.p13
 have e5:=uhS q b.p13
 have b7:=ueI q band.xx
 have d0:=ueC q b.p14
 have b8:=udh q b.n0
 have c9:=ueh q b.n1
 have c6:=udt q b.n3
 have d5:=give25 q _s
 have d6:=give27 q _s
 have f3:=give41 q _s
 have f4:=give96 q _s1
 have d7:=uATu q _s
 have d1:=uAAs q _s
 have e0:=uAT4 q _s
 have c3:=uAAw q _s
 have e1:=uqG q geo.tr.1
 have c7:=uAFE q band
 have e3:=uvs q geo.tr.1
 have e4:=u0M q geo.tr.2
 have d4:=uAex q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBme (z:=q) f0 c2 c1 b9 b0 b1 b2 b3 (ujL q gFee pos) (ugS q bad) b4 b5 c0 b6 d3 b7 b8 c6 f3 d1
  .exact uBmf (z:=q) f0 c2 c1 b9 b0 b1 c4 b2 b3 (ujM q gFee neg) (ugS q bad) b4 b5 c0 b6 c5 b7 b8 c6 f3 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmh (z:=q) (payR1651460 q _s) (payR1849590 q _s) (ueb q band.cap) (uAAs q _s) (payR950017 q gate.ex78x17) e7 e4 d4 (BF9003 q geo.tr.2) e6 c2 c1 b9 b0 b1 b2 b3 (ujL q gFee pos) (uf9 q bad) d2 b4 c8 b5 b6 (ubz q pos) d9 d3 b7 d0 b8 c9 d5 d6 e0 c3 d4 c7 e3 e4
  .exact uBmi (z:=q) (ug9 q b.p12) (payR1651460 q _s) (payR1849590 q _s) (ueb q band.cap) (ud3 q b.p8) (uAAs q _s) (payR950017 q gate.ex78x17) e7 e5 e8 e1 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9003 q geo.tr.2) (BF9032 q band) (BF9065 q band) (BF9066 q band) e6 c2 c1 b9 b0 b1 c4 b2 b3 (ujM q gFee neg) (uf9 q bad) d2 b4 c8 b5 b6 c5 b7 b8 c9 d5 d6 e0 c3 d4 c7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmj (z:=q) (payR700068 q _s) (payR950001 q gate.ex78x1) (LF6076 q _s0) (LF6079 q _s0) _g b1 c8 d9 e1 e4 _g1 d8 (atom34 q bad) c1 b9 b0 b2 b3 (ujL q gFee pos) b4 e2 b5 c0 b6 (ubz q pos) d3 b7 d0 b8 c6 d7 d1
  .exact uBmk (z:=q) d2 c9 (uCFE q band) _g (LF6076 q _s0) d8 (atom34 q bad) c1 b9 b0 b1 c4 b2 b3 (ujM q gFee neg) b4 e2 b5 c0 b6 c5 b7 d0 b8 c6 d7 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBml (z:=q) (payR1647911 q _s0) b1 d2 d9 d5 d6 e0 (LF6075 q _s) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFE q band) c7 e7 e6 c2 c1 b9 b0 b2 b3 (ujL q gFee pos) (ugA q bad) b4 c8 b5 c0 b6 (ubz q pos) d3 b7 b8 d1 c3
  .exact uBmm (z:=q) (payR1647911 q _s0) (LF6075 q _s) (uCFE q band) e7 d2 d6 d0 d5 c7 e6 c2 c1 b9 b0 b1 c4 b2 b3 (ujM q gFee neg) (ugA q bad) b4 c8 b5 c0 b6 c5 b7 b8 d1 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmn (z:=q) (payR700068 q _s) _g2 _g0 _g c8 d6 d5 d4 _g3 d8 c2 c1 b9 b0 b1 b2 b3 (ujL q gFee pos) (ugL q bad) b4 b5 c0 b6 d3 b7 b8 c9 e0 c3
  .exact uBmo (z:=q) (payR700068 q _s) _g2 _g0 _g c8 d6 d5 d4 _g3 d8 c2 c1 b9 b0 b1 c4 b2 b3 (ujM q gFee neg) (ugL q bad) b4 b5 c0 b6 c5 b7 b8 c9 e0 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmp (z:=q) c2 c8 d6 c3 _g0 (usA q geo.tr.2) (u2A q geo.tr.1) (uAes q band) (uCFE q band) d9 c9 (LF6076 q _s0) (LF6074 q _s0) _g b1 d2 (LF6075 q _s) e1 c7 e3 e4 _g1 d8 c1 b9 b0 b2 b3 (ujL q gFee pos) (ugK q bad) b4 e2 b5 c0 b6 (ubz q pos) d3 b7 d0 b8 c6 d7 d1
  .exact uBmq (z:=q) (payR1651460 q _s) (payR700068 q _s) (payR950000 q gate.ex78x0) d2 (LF6074 q _s0) d5 (LF6075 q _s) d6 c2 e5 (LF6076 q _s0) c9 (LF6077 q _s0) d9 _g (LF6078 q _s0) e1 c7 e3 d4 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h <;> rw[h] at h76;left;change (2560+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (2560+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) _g1 d8 c1 b9 b0 b1 c4 b2 b3 (ujM q gFee neg) (ugK q bad) b4 e2 b5 c0 b6 c5 b7 d0 b8 c6 d7 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBms (z:=q) (payR1647911 q _s0) (payR1651460 q _s) (payR700068 q _s) (payR950004 q gate.ex78x4) e9 b1 d9 f2 _g0 (u2A q geo.tr.1) _g d2 (LF6079 q _s0) (LF6075 q _s) c2 (LF6076 q _s0) c7 d8 c1 b9 b0 b2 b3 (ujL q gFee pos) (ugJ q bad) b4 e2 b5 c0 b6 (ubz q pos) d3 b7 d0 b8 c6 d7 d1
  .exact uBmt (z:=q) (payR1647911 q _s0) (payR1651460 q _s) (payR700068 q _s) (payR950004 q gate.ex78x4) e9 d9 d5 (LF6074 q _s0) _g0 (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFE q band) (uAeu q geo.tr.1) _g c8 d2 (LF6079 q _s0) (LF6075 q _s) e5 (LF6076 q _s0) c2 e1 c7 e3 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) _g1 d8 c1 b9 b0 b1 c4 b2 b3 (ujM q gFee neg) (ugJ q bad) b4 e2 b5 c0 b6 c5 b7 d0 b8 c6 d7 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmu (z:=q) (uiy q b.r0) (payR1400002 q gate.highPeak72) (payR1400003 q gate.short63) (payR1647911 q _s0) (give25 q _s) (give27 q _s) (LF6075 q _s) b9 c2 d0 c7 e3 e4 d4 e6 e9 b0 b1 b2 b3 (ujL q gFee pos) (ugC q bad) b4 c8 b5 c0 b6 (ubz q pos) d9 d3 f2 b7 b8 d1 e1
  .exact uBmv (z:=q) (payR1400003 q gate.short63) d5 (LF6075 q _s) (LF6078 q _s0) d3 (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h <;> rw[h] at h76;left;change (2560+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (2560+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) e6 c2 c1 b9 b0 b1 c4 b2 b3 (ujM q gFee neg) (ugC q bad) d2 b4 c8 b5 b6 c5 b7 d0 b8 d1 d4 c7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmw (z:=q) d8 c2 b0 b1 c4 b2 b3 (ujL q gFee pos) (ugE q bad) f1 b4 b5 c0 b6 (ubz q pos) c5 b7 b8 c6 d7 c3
  .exact uBmx (z:=q) d8 c2 b0 b1 c4 e8 b2 b3 (ujM q gFee neg) (ugE q bad) f1 b4 b5 c0 b6 c5 e5 b7 b8 c6 d7 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtx (z:=q) f0 c2 c1 b9 b0 b1 c4 b2 b3 (ujL q gFee pos) (ugB q bad) b4 b5 b6 c5 b7 b8 c9 c6 e0 c3
  .exact uBty (z:=q) f0 c2 b0 b1 c4 e8 b2 b3 (ujM q gFee neg) (ugB q bad) b4 b5 b6 c5 e5 b7 b8 c9 c6 e0 c3
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBmy (z:=q) e6 b1 e0 (atom4822 q badx23) (atom4824 q bad75) (guard77x9642 q gate.cross22) c2 _g4 c3 (LF5216 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e7 c1 b9 b0 b2 b3 (uARt q mFee pos) (ujL q gFee pos) (ulDWide q b.n3 badx23) b4 c8 b5 c0 b6 (ubz q pos) d3 b7 d0 b8 c9 d6 f4
  .exact uBmz (z:=q) (payR1400022 q gate.shortK9) (payR1649471 q _s0) (payR1651460 q _s) (payR1849590 q _s) (payR950017 q gate.ex78x17) (BF9032 q band) d2 d5 (uCFE q band) c7 c2 _g4 c3 (LF5216 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e7 c1 b9 b0 b1 b2 b3 (uARv q mFee neg) (ujM q gFee neg) (ulDWide q b.n3 badx23) b4 c8 b5 c0 b6 d3 b7 d0 b8 c9 d6 f4
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBm0 (z:=q) (uAyV q _s) (LF6076 q _s0) d8 c2 b0 b1 c4 b2 b3 (ujL q gFee pos) (ugj q badL) b4 b5 c0 b6 (ubz q pos) c5 b7 b8 c9 c6 d7 c3
  .exact uBm1 (z:=q) e2 (uAyV q _s) d8 c2 b0 b1 c4 e8 b2 b3 (ujM q gFee neg) (ugj q badL) b4 b5 c0 b6 c5 e5 b7 b8 c9 c6 d7 c3
theorem uCYX {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d -> 0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 256 d C S74 -> 0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 256 d C -> 0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have g7:=atom10 q gate.crossFour68
 have d4:=atom19 q gate.short41b
 have c1:=atom29 q fine256
 have f3:=urv q r.r2
 have b0:=udf q b.p15
 have c2:=ue8 q r.r3
 have c8:=udr q b.p10
 have e4:=ug9 q b.p12
 have c9:=ud8 q r.r0
 have c3:=uen q r.r4
 have e5:=ueo q b.p11
 have d5:=ueR q b.p17
 have c4:=ueE q r.r6
 have g9:=uk5 q r.r7
 have b1:=um2 q cut
 have b2:=upi q mn
 have h0:=ury q ri
 have f6:=uej q band.cc
 have b6:=udW q r.dn
 have f4:=ujr q hoff
 have e6:=uf5 q r.tn
 have f9:=ugu q r.ht
 have c5:=udy q r.un
 have g0:=ujs q r.ixn
 have d0:=ufd q r.ha
 have d1:=ueb q band.cap
 have d2:=ufe q r.sn
 have b3:=udX q b.p9
 have b8:=udY q b.p16
 have e7:=uiN q b.p16
 have c6:=ud3 q b.p8
 have e8:=ujf q b.p13
 have h4:=uhS q b.p13
 have b4:=ueI q band.xx
 have g2:=ueC q b.p14
 have f5:=ug5 q rfl
 have b7:=udh q b.n0
 have d6:=ueh q b.n1
 have b5:=udt q b.n3
 have e9:=give25 q prices
 have d3:=give27 q prices
 have e0:=uAwW q duo
 have g4:=uCJ7 q duo
 have e1:=uAAs q prices
 have h5:=uCL1 q duo
 have g5:=uAT4 q prices
 have c7:=uAgf q duo
 have e2:=uAy2 q duo
 have h6:=uCL6 q duo
 have b9:=uAAw q prices
 have e3:=uAzJ q prices
 have h7:=uAAn q geo.tr.2
 have f0:=uqG q geo.tr.1
 have f1:=u2A q geo.tr.1
 have c0:=uAes q band
 have g6:=uCFB q geo.tr.2
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtn (z:=q) _g d3 (uAyV q prices) e9 c0 g7 d4 c1 b0 c2 c3 b1 b2 (ujL q gFee pos) (ugDOld77 q mv.tn bad) f9 c5 d0 d1 d2 b3 (ubz q pos) b4 b7 d6 b5 b9
  .exact uAto (z:=q) (payR1400022 q gate.shortK9) (payR950016 q gate.ex78x16) _g d3 (uAyV q prices) e9 c0 g7 d4 c1 b0 c2 c9 c3 c4 b1 b2 (ujM q gFee neg) (ugDOld77 q mv.tn bad) f9 c5 d0 d1 d2 b3 b8 b4 b7 d6 b5 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtp (z:=q) d4 c1 b0 c8 e5 d5 b1 b2 (ujL q gFee pos) (ugb q bad) b6 e6 c5 d1 b3 c6 b4 d6 b5 b9
  .exact uAtq (z:=q) d4 c1 b0 c8 e5 d5 c4 b1 b2 (ujM q gFee neg) (ugb q bad) b6 f4 e6 g0 d1 b3 b8 b4 f5 d6 b5 b9
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBwf (z:=q) (payR1651460 q prices) (payR701630 q prices) (payR703454 q prices) (uwd q b.r2) (LF6078 q duo) (LF6087 q duo) (LF5204 q duo) f1 (BF9003 q geo.tr.2) (BF9033 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6088 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6089 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6090 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(LF6091 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6092 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6093 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d => exact (Or.inr (Or.inl (LF6094 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z => exact (Or.inr (Or.inr ⟨⟨(LF6095 q J75 jf75 jp75),(LF6096 q J75 jf75 jp75)⟩,⟨(LF6097 q J75 jf75 jp75),(LF6098 q J75 jf75 jp75)⟩⟩))) f6 (LF5194 q duo) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (uAyV q prices) (uiy q b.r0) b8 (uoP q b.r1) g2 f1 (BF8004 q geo.tr.2) (BF8045 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF5195j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5196j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5197j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5198j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5199j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF5200j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5201j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5202j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr (LF5203j q J75 jf75 jp75)))) d4 c1 f3 b0 c8 e4 e5 d5 b1 b2 (uARt q mFee pos) (ujL q gFee pos) h0 b6 f4 e6 c5 b3 (ubz q pos) e7 c6 e8 b4 f5 b7 d6 b5 e9 d3 e0 g4 e1 h5 g5 c7 e2 h6 b9 e3 c0 f0 g6 (utf q ⟨ht,bad⟩)
  .exact uBwg (z:=q) (payR703454 q prices) (LF6087 q duo) (BF9033 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6088 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6089 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6090 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(LF6091 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6092 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6093 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d => exact (Or.inr (Or.inl (LF6094 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z => exact (Or.inr (Or.inr ⟨⟨(LF6095 q J75 jf75 jp75),(LF6096 q J75 jf75 jp75)⟩,⟨(LF6097 q J75 jf75 jp75),(LF6098 q J75 jf75 jp75)⟩⟩))) (uwd q b.r2) (uiy q b.r0) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) c6 (uiz q b.r3) (uAyV q prices) (uoP q b.r1) e8 (LF5204 q duo) (BF8045 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF5195j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5196j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5197j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5198j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5199j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF5200j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5201j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5202j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr (LF5203j q J75 jf75 jp75)))) d4 c1 b0 c8 e4 e5 d5 c4 g9 b1 b2 (uARv q mFee neg) (ujM q gFee neg) f6 b6 f4 e6 c5 g0 b3 b8 e7 h4 b4 g2 f5 b7 d6 b5 e9 d3 e0 g4 e1 g5 c7 e2 b9 e3 c0 f1 h7 (utf q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have f2:=atom17 q failB
   have c1:=atom29 q fine256
   have f3:=urv q r.r2
   have b0:=udf q b.p15
   have c2:=ue8 q r.r3
   have c8:=udr q b.p10
   have g8:=uz4 q r.r5
   have e4:=ug9 q b.p12
   have c9:=ud8 q r.r0
   have c3:=uen q r.r4
   have d5:=ueR q b.p17
   have c4:=ueE q r.r6
   have b1:=um2 q cut
   have b2:=upi q mn
   have d7:=uft q boost0
   have b6:=udW q r.dn
   have f7:=uiY q bound
   have d8:=uiE q gn
   have d0:=ufd q r.ha
   have g1:=ug3 q jn
   have d9:=uge q lm
   have d2:=ufe q r.sn
   have b3:=udX q b.p9
   have b8:=udY q b.p16
   have e7:=uiN q b.p16
   have c6:=ud3 q b.p8
   have e8:=ujf q b.p13
   have b4:=ueI q band.xx
   have b7:=udh q b.n0
   have b5:=udt q b.n3
   have d3:=give27 q prices
   have e0:=uAwW q duo
   have g3:=uCJl q duo
   have c7:=uAgf q duo
   have e2:=uAy2 q duo
   have b9:=uAAw q prices
   have e3:=uAzJ q prices
   have f0:=uqG q geo.tr.1
   have c0:=uAes q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwh (z:=q) (payR1500019 q failB) (payR701630 q prices) (payR703454 q prices) (atom2 q bad3) (uADr q r.r1) c9 c4 (uk5 q r.r7) (uf5 q r.tn) b8 (atom4818 q bad8) (atom4821 q bad11) (LF6075 q prices) (LF6078 q duo) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (atom4817 q failB) (BF9003 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6088 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6089 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6090 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(LF6091 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6092 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6093 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d => exact (Or.inr (Or.inl (LF6094 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z => exact (Or.inr (Or.inr ⟨⟨(LF6095 q J75 jf75 jp75),(LF6096 q J75 jf75 jp75)⟩,⟨(LF6097 q J75 jf75 jp75),(LF6098 q J75 jf75 jp75)⟩⟩))) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (atom6 q bad6) (uAAs q prices) (atom7 q bad7) (LF5194 q duo) (LF5204 q duo) (give25 q prices) (BF8004 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF5195j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5196j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5197j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5198j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5199j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF5200j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5201j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5202j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr (LF5203j q J75 jf75 jp75)))) (atom3 q bad4) f2 c1 f3 b0 c2 c8 g8 e4 c3 d5 b1 b2 (uARt q mFee pos) (ujL q gFee pos) d7 b6 f7 d8 d0 g1 d9 d2 b3 (ubz q pos) e7 c6 e8 b4 b7 b5 d3 e0 g3 c7 e2 b9 e3 c0 f0
   .exact uBwi (z:=q) (payR1500019 q failB) (payR1647911 q duo) (payR700305 q prices) (payR701630 q prices) (payR703454 q prices) (umJ q ln) (boost77x157615 q duo) (boost77x159494 q duo) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (atom4817 q failB) (uf5 q r.tn) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6088 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6089 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6090 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(LF6091 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6092 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6093 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d => exact (Or.inr (Or.inl (LF6094 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z => exact (Or.inr (Or.inr ⟨⟨(LF6095 q J75 jf75 jp75),(LF6096 q J75 jf75 jp75)⟩,⟨(LF6097 q J75 jf75 jp75),(LF6098 q J75 jf75 jp75)⟩⟩))) c8 (uej q band.cc) c6 (uAAs q prices) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (atom6 q bad6) (atom7 q bad7) (ueC q b.p14) (ueh q b.n1) (LF5204 q duo) (give25 q prices) (BF8045 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF5195j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5196j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5197j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5198j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5199j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF5200j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5201j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5202j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr (LF5203j q J75 jf75 jp75)))) (atom3 q bad4) f2 c1 b0 c2 c9 c3 c4 b1 b2 (uARv q mFee neg) (ujM q gFee neg) d7 b6 f7 d8 d0 g1 d9 d2 b3 b8 b4 b7 b5 d3 e0 g3 c7 e2 b9 e3 c0
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have f2:=atom17 q failB
   have d4:=atom19 q gate.short41b
   have c1:=atom29 q fine256
   have b0:=udf q b.p15
   have c2:=ue8 q r.r3
   have c9:=ud8 q r.r0
   have c3:=uen q r.r4
   have c4:=ueE q r.r6
   have b1:=um2 q cut
   have b2:=upi q mn
   have h3:=unh q r.bn
   have d7:=uft q boost0
   have b6:=udW q r.dn
   have f8:=ulq q jt
   have c5:=udy q r.un
   have d8:=uiE q gn
   have d0:=ufd q r.ha
   have d1:=ueb q band.cap
   have d9:=uge q lm
   have d2:=ufe q r.sn
   have b3:=udX q b.p9
   have b8:=udY q b.p16
   have c6:=ud3 q b.p8
   have b4:=ueI q band.xx
   have b7:=udh q b.n0
   have b5:=udt q b.n3
   have e1:=uAAs q prices
   have c7:=uAgf q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwj (z:=q) f2 d4 c1 b0 c2 c9 c3 b1 b2 (uARt q mFee pos) (ujL q gFee pos) (ugM q bad) h3 d7 b6 f8 c5 d8 d1 d9 b3 c6 b4 b7 b5 e1 c7
   .exact uBwk (z:=q) f2 d4 c1 b0 c2 c9 c3 c4 b1 b2 (uARv q mFee neg) (ujM q gFee neg) (ugM q bad) d7 b6 f8 c5 d8 d0 d1 d9 d2 b3 b8 b4 b7 b5 e1 c7
theorem uDfl {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d -> 0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 256 d C S74 -> 0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using duo
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom12 q gate.cross3
 have _g0:=atom11130 q gate.crossEven73x77
 have _g1:=BF9017 q gate.crossEven75
 have _g2:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a9:=atom9 q gate.crossPlus73
 have f3:=atom10 q gate.crossFour68
 have f4:=atom11 q gate.crossFour73
 have e0:=atom13 q gate.crossEven73
 have e8:=atom18 q gate.short63
 have e9:=atom19 q gate.short41b
 have e4:=atom20 q gate.wr72
 have c4:=atom29 q fine256
 have c2:=udf q b.p15
 have c1:=udr q b.p10
 have f0:=ug9 q b.p12
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have c7:=uiy q b.r0
 have f1:=uiz q b.r3
 have b2:=um2 q cut
 have b3:=upi q mn
 have d4:=uej q band.cc
 have b4:=udW q (le_refl 0)
 have b9:=uf5 q (le_refl 0)
 have d1:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have c0:=ueb q band.cap
 have b6:=udX q b.p9
 have c9:=udY q b.p16
 have e2:=uiN q b.p16
 have c5:=ud3 q b.p8
 have f2:=ujf q b.p13
 have e5:=uhS q b.p13
 have b7:=ueI q band.xx
 have d6:=ueC q b.p14
 have d2:=ug5 q rfl
 have b8:=udh q b.n0
 have e6:=ueh q b.n1
 have d0:=udt q b.n3
 have d5:=give25 q _s
 have d9:=give27 q _s
 have d3:=give82 q _s0 rfl
 have c6:=uAwd q _s0
 have d8:=uATu q _s
 have e7:=uAT4 q _s
 have c3:=uAAw q _s
 have d7:=uAFE q band
 have e3:=uvs q geo.tr.1
 have e1:=u0M q geo.tr.2
 have c8:=uAex q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBm3 (z:=q) b9 b8 (uAAs q _s) e9 c4 c2 c1 b0 b1 b2 b3 (ujL q gFee pos) (ugS q bad) b4 d1 b5 c0 b6 c5 b7 d0 c6 c3
  .exact uBm4 (z:=q) b9 b8 (uAAs q _s) e9 c4 c2 c1 b0 b1 c7 b2 b3 (ujM q gFee neg) (ugS q bad) b4 d1 b5 c0 b6 c9 b7 d0 c6 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBm5 (z:=q) f0 f2 (guard77x9642 q gate.cross22) (back77x140697 q _s0) (back77x140698 q _s0) (u2A q geo.tr.1) c7 c9 (uAAs q _s) e8 c0 e1 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) a9 e4 c4 c2 c1 b0 b1 b2 b3 (ujL q gFee pos) (uf9 q bad) d4 b4 b9 d1 b5 b6 (ubz q pos) e2 c5 b7 d6 d2 b8 e6 d5 d9 d3 e7 c3 c8 d7 e3 e1
  .exact uBm6 (z:=q) (payR1400003 q gate.short63) (uAAs q _s) c5 d6 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) a9 e4 c4 c2 c1 b0 b1 c7 b2 b3 (ujM q gFee neg) (uf9 q bad) d4 b4 b9 d1 b5 b6 c9 b7 d2 b8 e6 d5 d9 d3 c3 c8 d7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBm7 (z:=q) (payR700068 q _s) (uAyV q _s) (uAT4 q _s) (payR950000 q gate.ex78x0) c4 (LF6075 q _s) _g0 _g e2 b1 b9 e3 e1 c8 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) c0 (uAAs q _s) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) e0 (atom34 q bad) c2 c1 b0 b2 b3 (ujL q gFee pos) b4 d1 b5 b6 (ubz q pos) c5 b7 d6 b8 d0 d5 c6 d8
  .exact uBm8 (z:=q) (payR1651460 q _s) (payR700068 q _s) (uAyV q _s) (uAT4 q _s) (payR950000 q gate.ex78x0) c5 (LF6075 q _s) _g0 _g b9 d4 c4 c8 _g1 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) c0 (uAAs q _s) e0 (atom34 q bad) c2 c1 b0 b1 c7 b2 b3 (ujM q gFee neg) b4 d1 b5 b6 c9 b7 d6 b8 d0 d5 c6 d8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBm9 (z:=q) (payR1651001 q _s0) (payR950017 q gate.ex78x17) e4 b1 d4 e2 d5 d9 e7 (LF6075 q _s) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFE q band) d7 c4 (uAAs q _s) a9 e8 c2 c1 b0 b2 b3 (ujL q gFee pos) (ugA q bad) b4 b9 b5 c0 b6 (ubz q pos) c5 b7 d2 b8 d3 c6 c3
  .exact uBnA (z:=q) e4 d4 c5 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) c4 (uAAs q _s) a9 e8 c2 c1 b0 b1 c7 b2 b3 (ujM q gFee neg) (ugA q bad) b4 b9 b5 c0 b6 c9 b7 d2 b8 d3 c6 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnB (z:=q) c4 (uAAs q _s) d4 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) _g c3 (give83 q _s0) _g2 e0 c2 c1 b0 b1 b2 b3 (ujL q gFee pos) (ugL q bad) b4 b9 b5 c0 b6 c5 b7 d2 b8 d9 d3 c6
  .exact uBnC (z:=q) c4 d4 (uAAs q _s) c5 d6 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) _g c3 (give83 q _s0) _g2 e0 c2 c1 b0 b1 c7 b2 b3 (ujM q gFee neg) (ugL q bad) b4 b9 b5 c0 b6 c9 b7 d2 b8 d9 d3 c6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnE (z:=q) (payR1651460 q _s) (payR700068 q _s) (payR950000 q gate.ex78x0) (LF6075 q _s) _g0 c0 (uAAs q _s) b9 b1 c4 d4 d7 c8 _g1 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) _g (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) e0 c2 c1 b0 b2 b3 (ujL q gFee pos) (ugK q bad) b4 d1 b5 b6 (ubz q pos) c5 b7 d6 b8 d0 d5 c6 d8
  .exact uBnF (z:=q) (payR1651460 q _s) (payR700068 q _s) (payR950000 q gate.ex78x0) (LF6075 q _s) _g0 c0 (uAAs q _s) d4 b9 c4 c5 d7 c8 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) _g1 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) _g e0 c2 c1 b0 b1 c7 b2 b3 (ujM q gFee neg) (ugK q bad) b4 d1 b5 b6 c9 b7 d6 b8 d0 d5 c6 d8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnG (z:=q) (payR1651460 q _s) (payR700068 q _s) (payR950008 q gate.ex78x8) b1 e2 (LF6075 q _s) (usA q geo.tr.2) (u2A q geo.tr.1) b9 c4 c8 _g1 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) _g c0 (uAAs q _s) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) e0 c2 c1 b0 b2 b3 (ujL q gFee pos) (ugJ q bad) b4 d1 b5 b6 (ubz q pos) c5 b7 d6 b8 d0 d5 c6 d8
  .exact uBnH (z:=q) (payR1651460 q _s) (payR700068 q _s) (payR950008 q gate.ex78x8) (LF6075 q _s) _g0 b9 c5 c4 c8 _g1 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) _g c0 (uAAs q _s) e0 c2 c1 b0 b1 c7 b2 b3 (ujM q gFee neg) (ugJ q bad) b4 d1 b5 b6 c9 b7 d6 b8 d0 d5 c6 d8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnI (z:=q) (payR1651001 q _s0) (payR950016 q gate.ex78x16) (payR950017 q gate.ex78x17) e2 b1 c4 e3 e1 c8 b9 (uAAs q _s) e4 c2 c1 b0 b2 b3 (ujL q gFee pos) (ugC q bad) b4 d1 b5 c0 b6 (ubz q pos) c5 b7 b8 d9 c6 c3
  .exact uBnJ (z:=q) (payR1651001 q _s0) (payR950016 q gate.ex78x16) (payR950017 q gate.ex78x17) d4 (LF6075 q _s) c4 e9 c5 d0 d5 e5 e2 f0 (uoP q b.r1) d7 e3 e1 c8 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) (BF9066 q band) b9 (uAAs q _s) e4 c2 c1 b0 b1 c7 b2 b3 (ujM q gFee neg) (ugC q bad) b4 d1 b5 c0 b6 c9 b7 b8 d9 c6 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnK (z:=q) d8 (uAyV q _s) (uAAs q _s) (give83 q _s0) e0 c4 b0 b1 c7 b2 b3 (ujL q gFee pos) (ugE q bad) b4 b5 c0 b6 (ubz q pos) c9 b7 d2 b8 d0 d3 c6 c3
  .exact uBnL (z:=q) d8 (uAyV q _s) (uAAs q _s) (give83 q _s0) e0 c4 b0 b1 c7 f1 b2 b3 (ujM q gFee neg) (ugE q bad) b4 b5 c0 b6 c9 e5 b7 d2 b8 d0 d3 c6 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtz (z:=q) c2 c1 e7 (uAAs q _s) (uAyV q _s) (give83 q _s0) f3 e9 c4 b0 b1 c7 b2 b3 (ujL q gFee pos) (ugB q bad) b4 b9 b5 b6 (ubz q pos) c9 b7 d2 b8 d0 d3 c3
  .exact uBt0 (z:=q) (uqA q b.hz) (uAAs q _s) (uAyV q _s) (give83 q _s0) f3 e9 c4 b0 b1 c7 f1 b2 b3 (ujM q gFee neg) (ugB q bad) b4 b9 b5 b6 c9 e5 b7 d2 b8 d0 d3 c3
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBnM (z:=q) (payR1400022 q gate.shortK9) (payR1651460 q _s) (payR1849590 q _s) (payR950017 q gate.ex78x17) c7 (ulDWide q b.n3 badx23) (LF5216 q _s1) c4 c3 (give83 q _s0) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 e8 e4 c1 f0 b0 b1 b2 b3 (ujL q gFee pos) (uhRWide q b.n3 badx6) d4 b4 b9 d1 b5 c0 b6 (ubz q pos) e2 c5 f2 b7 d6 d2 b8 e6 d5 d9 d3 e7 c8 d7 e3 e1
  .exact uBnN (z:=q) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6021 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) (ulDWide q b.n3 badx23) (LF5216 q _s1) e8 c4 c3 (give83 q _s0) a9 e4 c2 c1 b0 b1 b2 b3 (ujM q gFee neg) (uhRWide q b.n3 badx6) d4 b4 b9 d1 b5 b6 c5 b7 d6 d2 b8 e6 d5 d9 d3 c8 d7
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBnP (z:=q) d8 (by change q.dt<=0;norm_num[q]) (uAAs q _s) e0 c4 b0 b1 c7 b2 b3 (ujL q gFee pos) (ugj q badL) b4 b5 c0 b6 (ubz q pos) c9 b7 d2 b8 d0 d3 c6 c3
  .exact uBnQ (z:=q) (uAyV q _s) (by change q.dt<=0;norm_num[q]) (give83 q _s0) e0 c4 b0 b1 c7 f1 b2 b3 (ujM q gFee neg) (ugj q badL) b4 b5 c0 b6 c9 e5 b7 d2 b8 d0 d3 d8 c3
theorem uCYY {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d -> 0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 256 d C S74 -> 0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 256 d C -> 0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g1:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have e1:=atom10 q gate.crossFour68
 have d7:=atom19 q gate.short41b
 have d8:=atom29 q fine256
 have b0:=udf q b.p15
 have e4:=ue8 q r.r3
 have b6:=udr q b.p10
 have f9:=ug9 q b.p12
 have c8:=ud8 q r.r0
 have d3:=uen q r.r4
 have c9:=ueo q b.p11
 have b9:=ueR q b.p17
 have c3:=ueE q r.r6
 have g0:=uk5 q r.r7
 have b1:=um2 q cut
 have b2:=upi q mn
 have b7:=udW q r.dn
 have e2:=ujr q hoff
 have d9:=uf5 q r.tn
 have d4:=ugu q r.ht
 have c4:=udy q r.un
 have e0:=ujs q r.ixn
 have e8:=ufd q r.ha
 have d2:=ueb q band.cap
 have f0:=ufe q r.sn
 have b3:=udX q b.p9
 have c0:=udY q b.p16
 have g1:=uiN q b.p16
 have c5:=ud3 q b.p8
 have b4:=ueI q band.xx
 have e3:=ug5 q rfl
 have b8:=udh q b.n0
 have c1:=ueh q b.n1
 have b5:=udt q b.n3
 have d0:=give25 q prices
 have d1:=give27 q prices
 have f1:=give83 q duo
 have d6:=uAwT q duo
 have c6:=uAf1 q duo
 have f3:=uATu q prices
 have c7:=uAgD q duo
 have c2:=uAAw q prices
 have g2:=uAAn q geo.tr.2
 have f4:=uATZ q geo.tr.1
 have f5:=uCFC q band
 have f6:=uCFD q
 have f7:=uCFE q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtn (z:=q) _g1 d1 (uAyV q prices) d0 (uAes q band) e1 d7 d8 b0 e4 d3 b1 b2 (ujL q gFee pos) (ugDOld77 q mv.tn bad) d4 c4 e8 d2 f0 b3 (ubz q pos) b4 b8 c1 b5 c2
  .exact uAto (z:=q) (payR1400022 q gate.shortK9) (payR950016 q gate.ex78x16) _g1 d1 (uAyV q prices) d0 (uAes q band) e1 d7 d8 b0 e4 c8 d3 c3 b1 b2 (ujM q gFee neg) (ugDOld77 q mv.tn bad) d4 c4 e8 d2 f0 b3 c0 b4 b8 c1 b5 c2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtp (z:=q) d7 d8 b0 b6 c9 b9 b1 b2 (ujL q gFee pos) (ugb q bad) b7 d9 c4 d2 b3 c5 b4 c1 b5 c2
  .exact uAtq (z:=q) d7 d8 b0 b6 c9 b9 c3 b1 b2 (ujM q gFee neg) (ugb q bad) b7 e2 d9 e0 d2 b3 c0 b4 e3 c1 b5 c2
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBwl (z:=q) (payR700305 q prices) (payR701630 q prices) (payR703454 q prices) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 jp75),(LF6021 q J75 jf75 jp75)⟩)) (by change (195350+(-1)*q.x27)<=0;dsimp only [q];linarith only [fit.den]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (uiy q b.r0) d2 c0 (ueC q b.p14) (by change (232783872+((-208)*q.x10+((-228)*q.x14+((-253)*q.x15+((-380)*q.x17+(132*q.x18+((-6)*q.x19+((-1040)*q.x4+((-1040)*q.x5+1040*q.x6)))))))))<=0;dsimp only [q];have r75:=ri;unfold ufj qDegree uDegree yDegree at r75;linarith only [r75]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF5002j q J75 jf75 jp75))) d7 d8 b0 b6 c9 b9 b1 b2 (ujL q gFee pos) b7 e2 d9 c4 b3 (ubz q pos) c5 b4 e3 b8 c1 b5 d0 d1 f1 d6 c6 f3 c7 c2 f5 f6 (utf q ⟨ht,bad⟩)
  .exact uBwm (z:=q) (payR1651460 q prices) (payR701630 q prices) (payR703454 q prices) (atom20 q gate.wr72) (uAzJ q prices) (uwd q b.r2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6019 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr ⟨(LF6020 q J75 jf75 jp75),(LF6021 q J75 jf75 jp75)⟩)) c5 (ueC q b.p14) (by change (195350+(-1)*q.x27)<=0;dsimp only [q];linarith only [fit.den]) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (uiy q b.r0) d2 (atom27 q fit.size) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF5002j q J75 jf75 jp75))) d7 d8 b0 b6 f9 c9 b9 c3 g0 b1 b2 (ujM q gFee neg) b7 e2 d9 c4 e0 b3 c0 g1 b4 e3 b8 c1 b5 d0 d1 f1 d6 c6 f3 c7 c2 f7 f4 g2 (utf q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have f8:=atom17 q failB
   have b0:=udf q b.p15
   have b6:=udr q b.p10
   have c8:=ud8 q r.r0
   have d3:=uen q r.r4
   have b9:=ueR q b.p17
   have c3:=ueE q r.r6
   have b1:=um2 q cut
   have b2:=upi q mn
   have e5:=uft q boost0
   have b7:=udW q r.dn
   have e6:=uiY q bound
   have e7:=uid q gm
   have d5:=ug3 q jn
   have e9:=umJ q ln
   have b3:=udX q b.p9
   have c0:=udY q b.p16
   have c5:=ud3 q b.p8
   have b4:=ueI q band.xx
   have b8:=udh q b.n0
   have c1:=ueh q b.n1
   have b5:=udt q b.n3
   have d0:=give25 q prices
   have d6:=uAwT q duo
   have c6:=uAf1 q duo
   have c7:=uAgD q duo
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwn (z:=q) (payR700305 q prices) (atom10 q gate.crossFour68) (ug9 q b.p12) c3 (uiy q b.r0) (uk5 q r.r7) (u3s q boostT) (uej q band.cc) (ugu q r.ht) c0 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (atom29 q fine256) (ueb q band.cap) (uAAs q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (atom2 q bad3) (ue8 q r.r3) (ueC q b.p14) (atom1 q bad1) (atom7 q bad7) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF5002j q J75 jf75 jp75))) (atom3 q bad4) f8 b0 b6 c8 d3 b1 b2 (ujL q gFee pos) e5 b7 e6 e7 d5 e9 b3 (ubz q pos) c5 b4 b8 c1 b5 d0 d6 c6 c7
   .exact uBwo (z:=q) (payR700305 q prices) (payR701630 q prices) (uf5 q r.tn) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (ue8 q r.r3) d3 (atom29 q fine256) (ueb q band.cap) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (uAAs q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (atom2 q bad3) (atom6 q bad6) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5001j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF5002j q J75 jf75 jp75))) (atom3 q bad4) f8 b0 b6 c8 b9 c3 b1 b2 (ujM q gFee neg) e5 b7 e6 e7 d5 e9 b3 c0 c5 b4 b8 c1 b5 d0 d6 c6 c7
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have e1:=atom10 q gate.crossFour68
   have b0:=udf q b.p15
   have b6:=udr q b.p10
   have c8:=ud8 q r.r0
   have c9:=ueo q b.p11
   have b9:=ueR q b.p17
   have c3:=ueE q r.r6
   have b1:=um2 q cut
   have b2:=upi q mn
   have b7:=udW q r.dn
   have d4:=ugu q r.ht
   have c4:=udy q r.un
   have e0:=ujs q r.ixn
   have d5:=ug3 q jn
   have b3:=udX q b.p9
   have c0:=udY q b.p16
   have c5:=ud3 q b.p8
   have b4:=ueI q band.xx
   have b8:=udh q b.n0
   have b5:=udt q b.n3
   have d1:=give27 q prices
   have f2:=uAwd q duo
   have c6:=uAf1 q duo
   have c7:=uAgD q duo
   have c2:=uAAw q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwp (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (atom29 q fine256) (ujr q hoff) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (ug5 q rfl) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uAAs q prices) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) e1 b0 b6 c8 c9 b9 b1 b2 (ujL q gFee pos) (ugM q bad) b7 d4 c4 d5 b3 c5 b4 b8 b5 d1 f2 c6 c7 c2
   .exact uBwq (z:=q) (ue8 q r.r3) c8 (uen q r.r4) (uft q boost0) (atom29 q fine256) (ujr q hoff) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (ug5 q rfl) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uAAs q prices) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) e1 b0 b6 c9 b9 c3 b1 b2 (ujM q gFee neg) (ugM q bad) b7 d4 c4 e0 d5 b3 c0 b4 b8 b5 d1 f2 c6 c7 c2
theorem uDfm {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d -> 0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 32 d C S74 -> 0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spduo
 have _s1:=by simpa only [q,shift76] using duo
 have _g:=guard77x9642 q gate.cross22
 have _g0:=atom11 q gate.crossFour73
 have _g1:=atom18 q gate.short63
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have f6:=atom10 q gate.crossFour68
 have f8:=atom11 q gate.crossFour73
 have d7:=atom12 q gate.cross3
 have e4:=atom13 q gate.crossEven73
 have e1:=atom19 q gate.short41b
 have e5:=atom20 q gate.wr72
 have c2:=udf q b.p15
 have c3:=udr q b.p10
 have f1:=ug9 q b.p12
 have b0:=ueo q b.p11
 have f7:=uwd q b.r2
 have b1:=ueR q b.p17
 have c8:=uiy q b.r0
 have b2:=umC q cut
 have b8:=uon q mn
 have e6:=uiz q b.r3
 have c1:=upJ q cutX
 have b9:=uARn q mFee
 have e7:=u1h q b.cor
 have d8:=uej q band.cc
 have b3:=udW q (le_refl 0)
 have b4:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have c4:=ueb q band.cap
 have b6:=udX q b.p9
 have c9:=udY q b.p16
 have e8:=uiN q b.p16
 have c7:=ud3 q b.p8
 have e9:=uhS q b.p13
 have d2:=ueI q band.xx
 have e0:=ueC q b.p14
 have d3:=ug5 q rfl
 have b7:=udh q b.n0
 have d6:=ueh q b.n1
 have c5:=udt q b.n3
 have d1:=give45 q _s
 have d9:=give74 q _s
 have d4:=uCJG q _s1 rfl
 have f2:=uCJu q _s0
 have d0:=uAf3 q _s1
 have c6:=uAAr q _s
 have d5:=uyt q _s
 have c0:=uATz q _s1
 have f3:=uws q geo.tr.1
 have f0:=usA q geo.tr.2
 have e2:=u7N q band
 have e3:=uAew q band
 have f4:=uvs q geo.tr.1
 have f5:=u0M q geo.tr.2
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnR (z:=q) b1 c1 c5 c0 (LF5006 q _s) (by change (-1)*q.dt<=0;norm_num[q]) (BF9014 q band) a8 e1 c2 c3 b0 b2 b8 b9 (uim q gFee pos) (ugS q bad) b3 b4 b5 c4 b6 (ubz q pos) c7 b7 d1 d9 d0
  .exact uBnS (z:=q) b1 d2 c5 c0 (LF5006 q _s) (by change (-1)*q.dt<=0;norm_num[q]) (BF9014 q band) a8 e1 c2 c3 b0 c8 b2 b9 (uin q gFee neg) (ugS q bad) d8 b3 b4 b5 c4 b6 c9 c7 b7 d1 d9 d0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnT (z:=q) a9 e5 c2 c3 f1 b0 f7 b1 c8 b2 b8 c1 b9 (uim q gFee pos) (uf9 q bad) b3 b4 b5 c4 b6 (ubz q pos) c9 e8 c7 e0 b7 d6 d1 c6 c0 e3 f3 f5
  .exact uBnU (z:=q) a9 e5 c2 c3 b0 b1 c8 b2 b8 c1 b9 (uin q gFee neg) (uf9 q bad) b3 b4 b5 c4 b6 c9 c7 d2 e0 b7 d6 d1 c6 c0 e3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnV (z:=q) d0 c0 (LF5006 q _s) d7 (atom34 q bad) c2 c3 b0 b1 b2 b8 c1 b9 (uim q gFee pos) e7 b3 b4 b5 b6 c7 d3 b7 c5 d4 d5
  .exact uBnW (z:=q) d0 c0 (LF5006 q _s) d7 (atom34 q bad) c2 c3 b0 b1 c8 b2 b8 c1 b9 (uin q gFee neg) e7 b3 b4 b5 b6 c9 d3 b7 c5 d4 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnX (z:=q) (stairPrice77x32 q band) (uqA q b.hz) d9 _g c4 d1 c0 b1 c5 (LF5006 q _s) (by change (-1)*q.dt<=0;norm_num[q]) a8 d0 (BF9014 q band) a9 e1 e5 c2 c3 b0 b2 b8 c1 b9 (uim q gFee pos) (ugA q bad) b3 b4 b5 b6 (ubz q pos) c7 d3 b7 d4 c6
  .exact uBnY (z:=q) (uwt q band) c4 d1 c0 c5 (LF5006 q _s) (by change (-1)*q.dt<=0;norm_num[q]) a8 d0 (BF9014 q band) a9 e1 e5 c2 c3 b0 b1 b2 b9 (uin q gFee neg) (ugA q bad) d8 b3 b4 b5 b6 c7 d2 d3 b7 d4 c6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBna (z:=q) d1 (LF5060 q _s) (uCFf q band) d7 (by change (-1)*q.dt<=0;norm_num[q]) e0 e3 _g0 e4 c2 c3 b0 b1 b2 b8 c1 b9 (uim q gFee pos) (ugL q bad) b3 b4 b5 c4 b6 c7 b7 d6 c6 c0
  .exact uBnb (z:=q) d1 (LF5060 q _s) (uCFf q band) d7 (by change (-1)*q.dt<=0;norm_num[q]) b8 c1 e0 c8 c9 e3 _g0 e4 c2 c3 b0 b1 b2 b9 (uin q gFee neg) (ugL q bad) d8 b3 b4 b5 c4 b6 c7 d2 b7 d6 c6 c0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnc (z:=q) c4 d0 c0 (LF5006 q _s) d7 c2 c3 b0 b1 b2 b8 c1 b9 (uim q gFee pos) (ugK q bad) e7 b3 b4 b5 b6 c7 d3 b7 c5 d4 d5
  .exact uBnd (z:=q) c4 d0 c0 (LF5006 q _s) d7 c2 c3 b0 b1 c8 b2 b8 c1 b9 (uin q gFee neg) (ugK q bad) e7 b3 b4 b5 b6 c9 d3 b7 c5 d4 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBne (z:=q) d0 c0 (LF5006 q _s) d7 c2 c3 b0 b1 b2 b8 c1 b9 (uim q gFee pos) (ugJ q bad) b3 b4 b5 b6 c7 d3 b7 c5 d4 c6 d5
  .exact uBnf (z:=q) b8 d0 c0 (LF5006 q _s) d7 c2 c3 b0 b1 c8 b2 c1 b9 (uin q gFee neg) (ugJ q bad) b3 b4 b5 b6 c9 d2 d3 b7 c5 d4 c6 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBng (z:=q) c2 b0 c7 d0 (LF5006 q _s) (guard77x9640 q gate.nqFour76) _g a8 a9 f6 e1 c3 b1 b2 b8 c1 b9 (uim q gFee pos) (ugC q bad) b3 b4 b5 c4 b6 (ubz q pos) e8 b7 c5 d1 d9 c6 c0 e2 f4 f0
  .exact uBnh (z:=q) d8 c7 d2 (uqA q b.hz) (LF5006 q _s) a8 a9 f6 e1 c2 c3 b0 b1 c8 b2 b8 c1 b9 (uin q gFee neg) (ugC q bad) b3 b4 b5 c4 b6 c9 b7 c5 d1 d9 c6 c0 e2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBni (z:=q) c4 d0 c0 (LF5006 q _s) d7 e4 b0 b1 c8 b2 b8 c1 b9 (uim q gFee pos) (ugE q bad) b3 b4 b5 b6 (ubz q pos) c9 d3 b7 d4 c6 d5
  .exact uBnj (z:=q) b1 c4 d6 c0 (LF5006 q _s) d7 e4 b0 c8 b2 b8 e6 c1 b9 (uin q gFee neg) (ugE q bad) b3 b4 b5 b6 c9 e9 d3 b7 c5 d4 c6 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBt1 (z:=q) e1 c2 c3 b0 b1 c8 b2 b8 c1 b9 (uim q gFee pos) (ugB q bad) b3 b4 b5 b6 c9 b7 c5 d0 c6 c0
  .exact uBt2 (z:=q) e1 b0 b1 c8 b2 b8 e6 c1 b9 (uin q gFee neg) (ugB q bad) b3 b4 b5 b6 c9 e9 b7 c5 d0 c6 c0
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBnl (z:=q) (payR1400022 q gate.shortK9) (payR950017 q gate.ex78x17) _g1 d8 (atom4822 q badx23) (atom4824 q bad75) _g b1 c1 (by change (-1)*q.dt<=0;norm_num[q]) (LF5217 q _s0) (LF5218 q _s0) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d2 c0 (LF5006 q _s) e2 a9 e5 c2 c3 b0 b2 b8 b9 (uim q gFee pos) (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) b3 b4 b5 c4 b6 (ubz q pos) c7 b7 d6 d1 f2
  .exact uBnm (z:=q) (payR1400022 q gate.shortK9) (payR950017 q gate.ex78x17) _g1 c6 (atom4822 q badx23) (atom4824 q bad75) _g d8 d2 (by change (-1)*q.dt<=0;norm_num[q]) (LF5217 q _s0) (LF5218 q _s0) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e0 c0 (LF5006 q _s) e2 a9 e5 c2 c3 b0 b1 b2 b8 b9 (uin q gFee neg) (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) b3 b4 b5 c4 b6 c7 b7 d6 d1 f2
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uAdG (z:=q) (payR700688 q _s) (payR950002 q gate.ex78x2) (payR950007 q gate.ex78x7) (payR950008 q gate.ex78x8) (payR950012 q gate.ex78x12) f1 e6 d8 (uf5 q (le_refl 0)) e8 d2 (u4b q _s) (LF5005 q _s) (LF5006 q _s) (LF5060 q _s) f0 (u2A q geo.tr.1) (uCFG q band) (BF8004 q geo.tr.2) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF9051 q band) (LF6273 q _s) b0 c8 c4 c9 d6 (u2E q _s) c5 c7 d9 (give51 q _s) (BF8007 q band) d7 e4 c2 c3 b1 b2 b8 c1 (uim q gFee pos) (umf q badR) (ugj q badL) b3 b4 b5 b6 (ubz q pos) b7 c6 d5
  .exact uAdH (z:=q) (payR700688 q _s) (payR950002 q gate.ex78x2) (payR950007 q gate.ex78x7) (payR950008 q gate.ex78x8) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) d8 (uf5 q (le_refl 0)) d2 e0 d9 (u4b q _s) (LF5005 q _s) (LF5006 q _s) (uCFG q band) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF9051 q band) (LF6273 q _s) b1 c4 d6 (u2E q _s) (give51 q _s) (LF5007 q _s) (BF8007 q band) d7 e4 b0 c8 b2 b8 e6 c1 (uin q gFee neg) (umf q badR) (ugj q badL) b3 b4 b5 b6 c9 e9 b7 c5 c6 d5
theorem uCYZ {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d -> 0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 32 d C S74 -> 0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 32 d C -> 0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g3:=atom11 q gate.crossFour73
 have _g4:=guard77x9640 q gate.nqFour76
 have _g5:=atom8 q gate.cross15
 have ex32:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  .exact .inl h
  .rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   .exact .inr (.inr (.inl z0))
   .exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   .exact .inr (.inr (.inr (.inl z0)))
  .exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f3:=atom10 q gate.crossFour68
 have h7:=atom11 q gate.crossFour73
 have d4:=atom19 q gate.short41b
 have h0:=atom27 q fit.size
 have h3:=atom35 q fit.volume
 have b0:=udf q b.p15
 have c4:=ue8 q r.r3
 have c5:=udr q b.p10
 have c6:=ud8 q r.r0
 have c7:=uen q r.r4
 have e7:=ueo q b.p11
 have e8:=ueR q b.p17
 have c8:=ueE q r.r6
 have b1:=umC q cut
 have d5:=uon q mn
 have b8:=upJ q cutX
 have b5:=uARn q mFee
 have f4:=u1h q b.cor
 have f5:=unh q r.bn
 have b9:=uej q band.cc
 have b2:=udW q r.dn
 have f1:=ujr q hoff
 have d7:=uf5 q r.tn
 have c9:=ugu q r.ht
 have b3:=udy q r.un
 have d8:=ufd q r.ha
 have c0:=ueb q band.cap
 have e0:=ufe q r.sn
 have b4:=udX q b.p9
 have d0:=udY q b.p16
 have b6:=ud3 q b.p8
 have c1:=ueI q band.xx
 have g1:=ueC q b.p14
 have f2:=ug5 q rfl
 have d2:=udh q b.n0
 have c2:=ueh q b.n1
 have c3:=udt q b.n3
 have g2:=give45 q prices
 have e1:=give69 q duo
 have e2:=give73 q duo
 have g3:=give74 q prices
 have g4:=uCJH q duo
 have e3:=uAwu q duo
 have e4:=uAf3 q duo
 have e9:=uAAr q prices
 have g6:=uyt q prices
 have e5:=uAyO q duo
 have b7:=uATz q duo
 have g7:=u4b q prices
 have e6:=uAAv q prices
 have d1:=uAgp q duo
 have d3:=uwt q band
 have g8:=u4R q ex32
 have g9:=u4S q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdV (z:=q) (payR700087 q prices) (LF6273 q prices) _g4 _g5 (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) _g3 b8 (u2E q prices) (LF5004 q prices) (LF5005 q prices) (LF5006 q prices) c5 b2 (LF5007 q prices) d3 f3 d4 h3 b0 c4 c6 c7 c8 b1 d5 (uim q gFee pos) (ugDOld77 q mv.tn bad) c9 b3 d8 c0 e0 b4 d0 d2 c2 c3 g7
  .exact uAdW (z:=q) (payR700087 q prices) (LF6273 q prices) _g4 _g5 (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) _g3 b8 (u2E q prices) (LF5004 q prices) (LF5005 q prices) (LF5006 q prices) b2 (LF5007 q prices) d3 f3 d4 h3 b0 c4 c6 c7 c8 b1 d5 (uin q gFee neg) (ugDOld77 q mv.tn bad) c9 b3 d8 c0 e0 b4 d0 d2 c2 c3 g7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBwr (z:=q) d4 b0 c5 e7 e8 b1 d5 b8 b5 (uim q gFee pos) (ugb q bad) f4 b2 b3 c0 b4 b6 c2 c3 e9 b7
  .exact uBws (z:=q) d4 b0 c5 e7 e8 b1 b5 (uin q gFee neg) (ugb q bad) f4 b9 b2 b3 c0 b4 b6 c1 c2 c3 e9 b7
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBwt (z:=q) f3 _g3 d4 h0 b0 c5 e7 e8 b1 d5 b8 b5 (uim q gFee pos) f5 b9 b2 f1 d7 b3 c0 b4 (ubz q pos) b6 c1 g1 f2 d2 c2 c3 g2 e1 e2 g3 g4 e3 e4 e9 g6 e5 b7 e6 d1 d3 g8 g9 (uhm q ⟨ht,bad⟩)
  .exact uBwu (z:=q) f3 _g3 d4 h0 b0 c5 e7 e8 b1 b5 (uin q gFee neg) f5 b9 b2 d7 b3 c0 b4 b6 c1 g1 d2 c2 c3 g2 e1 e2 g3 g4 e3 e4 e9 g6 e5 b7 e6 d1 d3 g8 g9 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g2:=atom11 q gate.crossFour73
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a9:=atom9 q gate.crossPlus73
   have h7:=atom11 q gate.crossFour73
   have f0:=atom17 q failB
   have h5:=atom46 q fit.high
   have b0:=udf q b.p15
   have c4:=ue8 q r.r3
   have c5:=udr q b.p10
   have c6:=ud8 q r.r0
   have c7:=uen q r.r4
   have c8:=ueE q r.r6
   have b1:=umC q cut
   have b8:=upJ q cutX
   have b5:=uARn q mFee
   have d6:=uft q boost0
   have b9:=uej q band.cc
   have b2:=udW q r.dn
   have f6:=uiY q bound
   have f7:=uid q gm
   have f1:=ujr q hoff
   have d7:=uf5 q r.tn
   have c9:=ugu q r.ht
   have b3:=udy q r.un
   have g0:=ug3 q jn
   have c0:=ueb q band.cap
   have d9:=uge q lm
   have b4:=udX q b.p9
   have d0:=udY q b.p16
   have b6:=ud3 q b.p8
   have c1:=ueI q band.xx
   have f2:=ug5 q rfl
   have d2:=udh q b.n0
   have c2:=ueh q b.n1
   have c3:=udt q b.n3
   have e1:=give69 q duo
   have e2:=give73 q duo
   have e3:=uAwu q duo
   have h6:=uCKz q duo
   have e5:=uAyO q duo
   have b7:=uATz q duo
   have e6:=uAAv q prices
   have d1:=uAgp q duo
   have d3:=uwt q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwv (z:=q) (payR700282 q prices) (payR853086 q duo) (payR853090 q duo) (uk5 q r.r7) (atom4817 q failB) (usA q geo.tr.2) (u2A q geo.tr.1) (BF9051 q band) (by change (23068672+((-12)*q.x10+((-44)*q.x14+((-27)*q.x15+((-60)*q.x17+(16*q.x18+((-22)*q.x19+((-120)*q.x4+((-112)*q.x5+52*q.x6)))))))))<=0;dsimp only [q];unfold lossE at le;linarith only [le]) (LF6249 q duo) (ueC q b.p14) (ug9 q b.p12) (uoP q b.r1) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (atom4 q bad2) (ueR q b.p17) c8 d0 (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (ufd q r.ha) (ufe q r.sn) (atom10 q gate.crossFour68) (BF9002 q geo.tr.1) (BF9027 q band) (BF9023 q band) (BF9014 q band) (BF9026 q band) (uon q (by have v75:=band.mn;norm_num at v75;exact v75)) (LF5008 q duo) (atom19 q gate.short41b) (BF8001 q band) (BF8002 q band) (atom0 q bad5) (atom2 q bad3) (atom5 q bad0) a9 _g2 f0 h5 b0 c4 c5 c6 c7 b1 b8 b5 (uim q gFee pos) d6 b9 b2 f6 f7 d7 c9 b3 g0 c0 d9 b4 (ubz q pos) b6 c1 d2 c2 c3 e1 e2 e3 h6 e5 b7 e6 d1 d3
   .exact uBww (z:=q) (payR700282 q prices) (payR853086 q duo) (payR853090 q duo) b8 (atom4817 q failB) (atom4821 q bad11) (boost77x20707 q duo) (boost77x20713 q duo) (boost77x39653 q duo) (twinPrice77 q band) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (LF6249 q duo) (atom4 q bad2) (ueC q b.p14) (BF9025 q band) (BF9014 q band) (BF9026 q band) c3 (atom2 q bad3) (LF5008 q duo) (BF8002 q band) (atom0 q bad5) (atom5 q bad0) (atom6 q bad6) a9 _g2 f0 h5 b0 c4 c5 c6 c7 c8 b1 b5 (uin q gFee neg) d6 b9 b2 f6 f7 f1 d7 c9 b3 g0 c0 d9 b4 d0 b6 c1 f2 d2 c2 e1 e2 e3 e5 b7 e6 d1 d3
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=atom11 q gate.crossFour73
   have _g0:=atom12 q gate.cross3
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:=atom8 q gate.cross15
   have f0:=atom17 q failB
   have d4:=atom19 q gate.short41b
   have h4:=atom43 q fit.area
   have b0:=udf q b.p15
   have c4:=ue8 q r.r3
   have c6:=ud8 q r.r0
   have c7:=uen q r.r4
   have c8:=ueE q r.r6
   have b1:=umC q cut
   have d5:=uon q mn
   have b8:=upJ q cutX
   have b5:=uARn q mFee
   have d6:=uft q boost0
   have b9:=uej q band.cc
   have b2:=udW q r.dn
   have f8:=ulq q jt
   have c9:=ugu q r.ht
   have b3:=udy q r.un
   have f9:=uiE q gn
   have d8:=ufd q r.ha
   have d9:=uge q lm
   have e0:=ufe q r.sn
   have b4:=udX q b.p9
   have d0:=udY q b.p16
   have b6:=ud3 q b.p8
   have c1:=ueI q band.xx
   have g5:=uCJS q duo
   have e4:=uAf3 q duo
   have b7:=uATz q duo
   have d1:=uAgp q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwx (z:=q) _g0 b9 d8 (ueb q band.cap) e0 c1 (udt q b.n3) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (LF5008 q duo) (uwt q band) _g (udr q b.p10) c8 d0 (ug5 q rfl) (udh q b.n0) (uAwu q duo) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCJG q duo rfl) (LF5006 q prices) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 f0 d4 h4 b0 c4 c6 c7 b1 d5 b8 b5 (uim q gFee pos) (ugM q bad) d6 b2 f8 c9 b3 f9 d9 b4 (ubz q pos) b6 g5 e4 b7 d1
   .exact uBwy (z:=q) _g0 (ueb q band.cap) (udt q b.n3) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (LF5008 q duo) (atom10 q gate.crossFour68) (uwt q band) _g (udr q b.p10) b6 (ug5 q rfl) (udh q b.n0) (uAwu q duo) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCJG q duo rfl) (LF5006 q prices) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 f0 d4 h4 b0 c4 c6 c7 c8 b1 b5 (uin q gFee neg) (ugM q bad) d6 b9 b2 f8 c9 b3 f9 d8 d9 e0 b4 d0 c1 g5 e4 b7 d1
theorem uDfn {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d -> 0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 32 d C S74 -> 0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using duo
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom140972 q gate.crossRear9
 have _g0:=atom11 q gate.crossFour73
 have _g1:=ueI q band.xx
 have _g2:=uej q band.cc
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have f7:=atom11 q gate.crossFour73
 have d5:=atom12 q gate.cross3
 have e6:=atom13 q gate.crossEven73
 have f5:=atom18 q gate.short63
 have d6:=atom19 q gate.short41b
 have e3:=atom20 q gate.wr72
 have c1:=udf q b.p15
 have c0:=udr q b.p10
 have e4:=ug9 q b.p12
 have b8:=ueo q b.p11
 have e7:=uwd q b.r2
 have c2:=ueR q b.p17
 have c3:=uiy q b.r0
 have b0:=umC q cut
 have b1:=uon q mn
 have f6:=uoP q b.r1
 have e5:=uiz q b.r3
 have b2:=upJ q cutX
 have f0:=uAZn q b.s
 have b3:=udW q (le_refl 0)
 have b4:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have c4:=ueb q band.cap
 have b6:=udX q b.p9
 have c5:=udY q b.p16
 have d9:=uiN q b.p16
 have d2:=ud3 q b.p8
 have e8:=uhS q b.p13
 have e0:=ueC q b.p14
 have e1:=uuE q rfl
 have b7:=udh q b.n0
 have d3:=ueh q b.n1
 have c9:=udt q b.n3
 have d0:=give45 q _s
 have d7:=give51 q _s
 have d4:=give74 q _s
 have e2:=give80 q _s0 rfl (by norm_num [q])
 have f1:=give90 q _s1
 have c6:=uATq q _s0
 have b9:=uAAr q _s
 have d1:=uyt q _s
 have c8:=u2E q _s
 have e9:=uws q geo.tr.1
 have d8:=usA q geo.tr.2
 have f2:=uAvW q
 have c7:=u7N q band
 have f3:=uvs q geo.tr.1
 have f4:=u0M q geo.tr.2
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnn (z:=q) (payR700087 q _s) (payR950015 q gate.ex78x15) d9 c8 (LF5005 q _s) (LF5006 q _s) (LF6273 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9642 q gate.cross22) d8 (u2A q geo.tr.1) (uCFf q band) c9 c2 b2 b9 c7 a8 d6 c1 c0 b8 b0 b1 (uim q gFee pos) (ugS q bad) b3 b4 b5 c4 b6 (ubz q pos) d2 b7 d0 d4 c6
  .exact uBno (z:=q) _g2 _g1 (uqA q b.hz) c8 (LF5005 q _s) (uCFF q band) (uCFf q band) (BF8007 q band) c9 b2 b9 c7 a8 d6 c1 c0 b8 c2 c3 b0 b1 (uin q gFee neg) (ugS q bad) b3 b4 b5 c4 b6 c5 b7 d0 d4 c6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnp (z:=q) (LF5060 q _s) (BF9025 q band) a9 e3 c1 c0 e4 b8 e7 c2 c3 b0 b1 b2 (uim q gFee pos) (uf9 q bad) b3 b4 b5 c4 b6 (ubz q pos) c5 d9 d2 b7 d3 d0 d7 b9 c7 e9 f4
  .exact uBnq (z:=q) (LF5060 q _s) (BF9025 q band) a9 e3 c1 c0 e4 b8 e7 c2 c3 b0 b1 f6 b2 (uin q gFee neg) (uf9 q bad) b3 b4 b5 c4 b6 c5 b7 d3 d0 d7 b9 c7 f2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnr (z:=q) d5 (atom34 q bad) c1 c0 b8 b0 b1 b2 (uim q gFee pos) b3 b4 b5 b6 (ubz q pos) d2 b7 c9 c6 b9 d1
  .exact uBns (z:=q) d5 (atom34 q bad) c1 c0 b8 c3 b0 b1 b2 (uin q gFee neg) b3 b4 b5 b6 c5 d2 b7 c9 c6 b9 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnu (z:=q) a8 a9 f5 d6 e3 c1 c0 e4 b8 e7 c2 c3 b0 b1 b2 (uim q gFee pos) (ugA q bad) b3 b4 b5 c4 b6 (ubz q pos) c5 d9 b7 d3 d0 c6 b9 c8 c7 e9 d8
  .exact uBnv (z:=q) a8 a9 f5 d6 e3 c1 c0 b8 c2 c3 b0 b1 b2 (uin q gFee neg) (ugA q bad) b3 b4 b5 c4 b6 c5 b7 d3 d0 c6 b9 c8 c7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBnw (z:=q) (payR700017 q _s) (LF6273 q (by simpa only [q,mul_zero,add_zero] using prices)) _g c6 (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (BF9047 q band) d5 (by change (-1)*q.dt<=0;norm_num[q]) (LF5060 q _s) d4 d1 c2 d3 b9 (LF5219 q _s0) c7 (BF8005 q band) _g0 c1 c0 b8 b0 b1 b2 (u3q q mFee pos) (uim q gFee pos) (ugL q bad) b3 b4 b5 c4 b6 (ubz q pos) d2 e1 b7 d0 d7 e2 c8
  .exact uBnx (z:=q) (payR700017 q _s) (LF6273 q (by simpa only [q,mul_zero,add_zero] using prices)) _g c6 (BF9047 q band) d5 (by change (-1)*q.dt<=0;norm_num[q]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (LF5060 q _s) d4 (LF5219 q _s0) e6 d1 d3 b9 c7 (BF8005 q band) _g0 c1 c0 b8 c2 c3 b0 b1 b2 (u6H q mFee neg) (uin q gFee neg) (ugL q bad) b3 b4 b5 c4 b6 c5 e1 b7 d0 d7 e2 c8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBny (z:=q) c4 (LF5219 q _s0) d5 c1 c0 b8 c2 b0 b1 b2 (u3q q mFee pos) (uim q gFee pos) (ugK q bad) b3 b4 b5 b6 d2 e0 e1 b7 e2 c6 d1 c8
  .exact uBnz (z:=q) c4 (LF5219 q _s0) d5 c1 c0 b8 c2 c3 b0 b1 b2 (u6H q mFee neg) (uin q gFee neg) (ugK q bad) b3 b4 b5 b6 c5 e0 e1 b7 e2 c6 d1 c8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBn0 (z:=q) d5 c1 c0 b8 b0 b1 b2 (uim q gFee pos) (ugJ q bad) b3 b4 b5 b6 (ubz q pos) d2 b7 c9 c6 b9 d1
  .exact uBn1 (z:=q) d5 c1 c0 b8 c3 b0 b1 b2 (uin q gFee neg) (ugJ q bad) b3 b4 b5 b6 c5 d2 b7 c9 c6 b9 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBn2 (z:=q) (uqA q b.hz) (LF5005 q _s) (LF5006 q _s) a8 a9 d6 c0 c2 b0 b1 b2 (uim q gFee pos) (ugC q bad) b3 b4 b5 c4 b6 (ubz q pos) d9 b7 c9 d0 d4 c6 b9 c8 c7 f3 d8
  .exact uBn3 (z:=q) (uqA q b.hz) (LF5005 q _s) (LF5006 q _s) a8 a9 d6 c1 c0 b8 c2 c3 b0 b1 b2 (uin q gFee neg) (ugC q bad) b3 b4 b5 c4 b6 c5 b7 c9 d0 d4 c6 b9 c8 c7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBn5 (z:=q) d3 (LF5016 q _s) (LF5006 q _s) d5 e6 b8 c2 c3 b0 b1 b2 (u3q q mFee pos) (uim q gFee pos) (ugE q bad) b3 b4 b5 b6 (ubz q pos) c5 e1 b7 e2 b9 d1 c8
  .exact uBn6 (z:=q) d5 e6 b8 c3 b0 b1 e5 b2 (uin q gFee neg) (ugE q bad) b3 b4 b5 c4 b6 c5 e8 b7 c9 b9 d1 c8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBt3 (z:=q) d6 c1 c0 b8 c2 c3 b0 b1 b2 (uim q gFee pos) (ugB q bad) b3 b4 b5 b6 c5 b7 c9 c6 b9
  .exact uBt4 (z:=q) d6 b8 c2 c3 b0 b1 e5 b2 (uin q gFee neg) (ugB q bad) b3 b4 b5 b6 c5 e8 b7 c9 c6 b9
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBn7 (z:=q) (atom4822 q badx23) a8 c8 (LF5006 q _s) e0 (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (BF9026 q band) b2 c4 a9 (by change (-1)*q.dt<=0;norm_num[q]) (LF5217 q _s1) (LF5218 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d7 d4 (uhRWide q b.n3 badx6) d0 b9 c7 d6 e3 c1 c0 b8 c2 b0 b1 (uim q gFee pos) f0 (ulDWide q b.n3 badx23) b3 b4 b5 b6 d2 b7 d3 f1
  .exact uBn8 (z:=q) (payR1400022 q gate.shortK9) (payR950017 q gate.ex78x17) (atom4822 q badx23) a8 c8 (LF5006 q _s) e0 (BF9026 q band) c2 c4 a9 (by change (-1)*q.dt<=0;norm_num[q]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (LF5217 q _s1) (LF5218 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) b2 d7 d4 (uhRWide q b.n3 badx6) d0 b9 c7 d6 e3 c1 c0 b8 c3 b0 b1 (uin q gFee neg) f0 (ulDWide q b.n3 badx23) b3 b4 b5 b6 c5 d2 b7 d3 f1
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uAdG (z:=q) (payR700688 q _s) (payR950002 q gate.ex78x2) (payR950007 q gate.ex78x7) (payR950008 q gate.ex78x8) (payR950012 q gate.ex78x12) e4 e5 _g2 (uf5 q (le_refl 0)) d9 _g1 (u4b q _s) (LF5005 q _s) (LF5006 q _s) (LF5060 q _s) d8 (u2A q geo.tr.1) (uCFG q band) (BF8004 q geo.tr.2) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF9051 q band) (LF6273 q _s) b8 c3 c4 c5 d3 (u2E q _s) c9 d2 d4 (give51 q _s) (BF8007 q band) d5 e6 c1 c0 c2 b0 b1 b2 (uim q gFee pos) (umf q badR) (ugj q badL) b3 b4 b5 b6 (ubz q pos) b7 b9 d1
  .exact uAdH (z:=q) (payR700688 q _s) (payR950002 q gate.ex78x2) (payR950007 q gate.ex78x7) (payR950008 q gate.ex78x8) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) _g2 (uf5 q (le_refl 0)) _g1 e0 d4 (u4b q _s) (LF5005 q _s) (LF5006 q _s) (uCFG q band) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF9051 q band) (LF6273 q _s) c2 c4 d3 (u2E q _s) (give51 q _s) (LF5007 q _s) (BF8007 q band) d5 e6 b8 c3 b0 b1 e5 b2 (uin q gFee neg) (umf q badR) (ugj q badL) b3 b4 b5 b6 c5 e8 b7 c9 b9 d1
theorem uCYa {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d -> 0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 32 d C S74 -> 0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 32 d C -> 0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=atom11 q gate.crossFour73
 have _g1:=guard77x9640 q gate.nqFour76
 have _g2:=atom8 q gate.cross15
 have ex32:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  .exact .inl h
  .rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   .exact .inr (.inr (.inl z0))
   .exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   .exact .inr (.inr (.inr (.inl z0)))
  .exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have i6:=atom10 q gate.crossFour68
 have j5:=atom11 q gate.crossFour73
 have e1:=atom19 q gate.short41b
 have i7:=atom35 q fit.volume
 have b0:=udf q b.p15
 have b9:=ue8 q r.r3
 have c0:=udr q b.p10
 have i9:=ug9 q b.p12
 have c1:=ud8 q r.r0
 have c2:=uen q r.r4
 have f8:=ueo q b.p11
 have f9:=ueR q b.p17
 have b6:=ueE q r.r6
 have b1:=umC q cut
 have b7:=uon q mn
 have c3:=upJ q cutX
 have j0:=ury q ri
 have f5:=unh q r.bn
 have c9:=uej q band.cc
 have b2:=udW q r.dn
 have g1:=ujr q hoff
 have c5:=uf5 q r.tn
 have g2:=ugu q r.ht
 have d0:=udy q r.un
 have g3:=ujs q r.ixn
 have d1:=ufd q r.ha
 have b3:=ueb q band.cap
 have d3:=ufe q r.sn
 have b4:=udX q b.p9
 have b5:=udY q b.p16
 have j1:=uiN q b.p16
 have d4:=ud3 q b.p8
 have j2:=ujf q b.p13
 have d5:=ueI q band.xx
 have e2:=ueC q b.p14
 have g4:=ug5 q rfl
 have c4:=udh q b.n0
 have c6:=ueh q b.n1
 have b8:=udt q b.n3
 have f7:=give45 q prices
 have h3:=give51 q prices
 have e7:=give66 q duo
 have i0:=uAAr q prices
 have f2:=uyt q prices
 have d6:=uATy q duo
 have f3:=u4b q prices
 have d7:=uAAv q prices
 have c7:=u2E q prices
 have d8:=uAT6 q duo
 have d9:=uAT7 q duo
 have j4:=uml q geo.tr.1
 have g5:=uwt q band
 have i1:=u4R q ex32
 have i2:=u4S q band
 have i3:=uCFF q band
 have i4:=uCFG q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdV (z:=q) (payR700087 q prices) (LF6273 q prices) _g1 _g2 (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) _g0 c3 (u2E q prices) (LF5004 q prices) (LF5005 q prices) (LF5006 q prices) c0 b2 (LF5007 q prices) g5 i6 e1 i7 b0 b9 c1 c2 b6 b1 b7 (uim q gFee pos) (ugDOld77 q mv.tn bad) g2 d0 d1 b3 d3 b4 b5 c4 c6 b8 f3
  .exact uAdW (z:=q) (payR700087 q prices) (LF6273 q prices) _g1 _g2 (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) _g0 c3 (u2E q prices) (LF5004 q prices) (LF5005 q prices) (LF5006 q prices) b2 (LF5007 q prices) g5 i6 e1 i7 b0 b9 c1 c2 b6 b1 b7 (uin q gFee neg) (ugDOld77 q mv.tn bad) g2 d0 d1 b3 d3 b4 b5 c4 c6 b8 f3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBwz (z:=q) a8 e1 b0 c0 f8 f9 b1 b7 c3 (uim q gFee pos) (ugb q bad) b2 g1 c5 b3 b4 d4 e2 g4 c6 b8 c7
  .exact uAtr (z:=q) a8 e1 b0 c0 f8 f9 b6 b1 b7 c3 (uin q gFee neg) (ugb q bad) b2 g1 c5 g3 b3 b4 b5 e2 g4 c6 b8 c7
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBw0 (z:=q) (payR700093 q prices) (payR700282 q prices) (payR700819 q prices) (payR950012 q gate.ex78x12) (uwd q b.r2) (uiy q b.r0) (uoP q b.r1) b5 (uqA q b.hz) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8007 q band) a8 _g0 e1 b0 c0 i9 f8 f9 b1 b7 c3 (u3q q mFee pos) (uim q gFee pos) j0 f5 c9 b2 g1 c5 d0 b3 b4 (ubz q pos) j1 d4 j2 d5 e2 g4 c4 c6 b8 f7 h3 e7 i0 f2 d6 f3 d7 c7 d8 d9 g5 i3 i1 i2 i4 j4 (uhm q ⟨ht,bad⟩)
  .exact uBw1 (z:=q) (payR700093 q prices) (payR700282 q prices) (payR700819 q prices) (uqA q b.hz) (LF5006 q prices) (LF5015 q duo) (LF6273 q prices) _g1 (guard77x9642 q gate.cross22) (uiy q b.r0) (LF5014 q duo) (BF9026 q band) a8 a9 _g0 e1 b0 c0 f8 f9 b6 b1 b7 c3 (u6H q mFee neg) (uin q gFee neg) f5 c9 b2 g1 c5 d0 g3 b3 b4 b5 d5 e2 g4 c4 c6 b8 f7 h3 e7 i0 f2 d6 f3 d7 c7 d8 d9 g5 i1 i2 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .obtain ⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have jetE:JB+2*64<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl + 2*cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have e3:=atom17 q failB
    have g6:=atom27 q fit.size
    have f4:=atom46 q fit.high
    have b0:=udf q b.p15
    have b9:=ue8 q r.r3
    have c0:=udr q b.p10
    have c1:=ud8 q r.r0
    have c2:=uen q r.r4
    have b6:=ueE q r.r6
    have b1:=umC q cut
    have b7:=uon q mn
    have g9:=uBUB q jetE
    have c3:=upJ q cutX
    have c8:=uft q boost0
    have f6:=u3s q boostT
    have c9:=uej q band.cc
    have b2:=udW q r.dn
    have e4:=uiY q bound
    have e5:=uid q gm
    have c5:=uf5 q r.tn
    have e8:=uiE q gn
    have d1:=ufd q r.ha
    have e6:=ug3 q jn
    have b3:=ueb q band.cap
    have f0:=umJ q ln
    have d2:=uge q lm
    have d3:=ufe q r.sn
    have b4:=udX q b.p9
    have b5:=udY q b.p16
    have d4:=ud3 q b.p8
    have d5:=ueI q band.xx
    have e2:=ueC q b.p14
    have c4:=udh q b.n0
    have c6:=ueh q b.n1
    have b8:=udt q b.n3
    have h5:=uCKZ q jetPay
    have h6:=uCKe q jetPay
    have d6:=uATy q duo
    have d7:=uAAv q prices
    have c7:=u2E q prices
    have d8:=uAT6 q duo
    have d9:=uAT7 q duo
    have e0:=uAFC q band
    have e9:=uAvY q band
    have i5:=uAvZ q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact uBw6 (z:=q) (payR1500019 q failB) (boost77x154296 q jetPay) (boost77x20729 q jetPay) (payR700282 q prices) (payR700819 q prices) (payR800830 q jetPay) (payR950013 q gate.ex78x13) (rectPrice77 q band) (contour77 q band) (uADr q r.r1) (uk5 q r.r7) (ujf q b.p13) (atom4820 q bad10) (atom4821 q bad11) (boost77x156089 q jetPay) (usA q geo.tr.2) (u2A q geo.tr.1) (BF9051 q band) (step77x32 q band) (stairPrice77x32 q band) (atom4817 q failB) (atom4818 q bad8) (ug9 q b.p12) (uoP q b.r1) e2 (atom4819 q bad9) (LF5014 q duo) (uAAr q prices) (uml q geo.tr.1) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9023 q band) (BF9061 q band) (BF9026 q band) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (atom6 q bad6) (LF5029 q jetPay) (LF5030 q jetPay) (LF5015 q duo) (uiN q b.p16) (ueR q b.p17) d1 d3 (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8007 q band) (BF8008 q band) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom7 q bad7) e3 g6 f4 b0 b9 c0 c1 c2 b6 b1 b7 g9 c3 (u3q q mFee pos) (uim q gFee pos) c8 f6 c9 b2 e4 e5 c5 e6 b3 d2 b4 (ubz q pos) b5 d4 d5 c4 c6 b8 h5 h6 d6 d7 c7 d8 d9 e0 e9
    .exact uBw7 (z:=q) (uon q mn) (payR1500019 q failB) (payR2100014 q failB) (payR2482200 q jetPay) (give51 q prices) (payR5082000 q jetPay) (payR5082001 q prices) (payR5082003 q jetPay) (payR5083201 q jetPay) (payR5083202 q prices) (payR5083203 q duo) (payR5083204 q jetPay) (payR700282 q prices) (payR700819 q prices) (payR800830 q jetPay) (jointPrice32x78 q band) (rectPrice77 q band) (atom11 q gate.crossFour73) (uADr q r.r1) (ug9 q b.p12) (ueR q b.p17) (uk5 q r.r7) c3 (uiN q b.p16) (uhS q b.p13) (give74 q prices) (uAAr q prices) (boost77x20729 q jetPay) (boost77x20739 q jetPay) (boost77x154296 q jetPay) (boost77x156089 q jetPay) (boost77x157689 q jetPay) (boost77x158121 q jetPay) (boost77x162679 q jetPay) (uAAn q geo.tr.2) (BF8020 q mv.roof.sh) (step77x32 q band) (contour77 q band) (cash77 q cash (c32 rfl) (je rfl) g0 (m0 rfl) neg) (atom4817 q failB) (atom4818 q bad8) (atom4820 q bad10) (atom4821 q bad11) (LF5014 q duo) (BF9002 q geo.tr.1) (BF9023 q band) (BF9026 q band) (atom6 q bad6) (LF5029 q jetPay) (LF5030 q jetPay) (LF5015 q duo) d9 (LF5055 q jetPay) (BF8007 q band) (BF8014 q band) (BF8006 q band) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom7 q bad7) e3 g6 f4 b0 b9 c0 c1 c2 b6 b1 g9 (u6H q mFee neg) (uin q gFee neg) c8 f6 c9 b2 e4 e5 c5 e8 d1 e6 b3 f0 d2 d3 b4 b5 d4 d5 e2 c4 c6 b8 h5 h6 d6 d7 c7 d8 e0 e9 i5
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have jetD:JB+64<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl + cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have a9:=atom9 q gate.crossPlus73
    have e3:=atom17 q failB
    have e1:=atom19 q gate.short41b
    have g7:=atom20 q gate.wr72
    have f4:=atom46 q fit.high
    have b0:=udf q b.p15
    have b9:=ue8 q r.r3
    have c0:=udr q b.p10
    have c1:=ud8 q r.r0
    have c2:=uen q r.r4
    have b6:=ueE q r.r6
    have g8:=uApO q jetD
    have b1:=umC q cut
    have b7:=uon q mn
    have c3:=upJ q cutX
    have c8:=uft q boost0
    have f6:=u3s q boostT
    have c9:=uej q band.cc
    have b2:=udW q r.dn
    have e4:=uiY q bound
    have e5:=uid q gm
    have c5:=uf5 q r.tn
    have g2:=ugu q r.ht
    have d0:=udy q r.un
    have e8:=uiE q gn
    have d1:=ufd q r.ha
    have e6:=ug3 q jn
    have b3:=ueb q band.cap
    have f0:=umJ q ln
    have d2:=uge q lm
    have d3:=ufe q r.sn
    have b4:=udX q b.p9
    have b5:=udY q b.p16
    have d4:=ud3 q b.p8
    have d5:=ueI q band.xx
    have c4:=udh q b.n0
    have b8:=udt q b.n3
    have e7:=give66 q duo
    have f1:=uATq q duo
    have h8:=uCKt q jetPay
    have j3:=uCK1 q jetPay
    have h9:=uCK2 q jetPay
    have f2:=uyt q prices
    have d7:=uAAv q prices
    have c7:=u2E q prices
    have d8:=uAT6 q duo
    have d9:=uAT7 q duo
    have e0:=uAFC q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact uBw4 (z:=q) (payR700282 q prices) (payR809225 q jetPay) (payR809228 q jetPay) (payR809235 q jetPay) (rectPrice77 q band) (contour77 q band) a9 (uADr q r.r1) (uk5 q r.r7) c5 d5 (uAAr q prices) (LF5005 q prices) (LF6193i q jetPay) (usA q geo.tr.2) (u2A q geo.tr.1) f6 (LF6194i q jetPay) (ueC q b.p14) c9 (BF9003 q geo.tr.2) (BF9014 q band) (BF9061 q band) (BF9026 q band) (LF5010 q jetPay) (LF5011 q jetPay) (atom11 q gate.crossFour73) (uiN q b.p16) (ueR q b.p17) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (LF5012 q jetPay) (LF5013 q jetPay) (LF5014 q duo) (LF5015 q duo) (LF5016 q prices) (ug9 q b.p12) (ujf q b.p13) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))<=0;dsimp only [q];linarith only [mv.roof.lq]) (uml q geo.tr.1) (uCFG q band) (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8005 q band) (atom0 q bad5) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) e3 e1 g7 b0 b9 c0 c1 c2 b6 g8 b1 b7 c3 (u3q q mFee pos) (uim q gFee pos) c8 b2 e4 e5 d0 e8 d1 e6 b3 d2 d3 b4 (ubz q pos) b5 d4 c4 b8 e7 f1 h8 j3 h9 f2 d7 c7 d8 d9 e0
    .exact uBw5 (z:=q) (payR1500019 q failB) (udy q r.un) (ueh q b.n1) (payR700093 q prices) (payR700282 q prices) (payR700819 q prices) (payR809225 q jetPay) (payR809228 q jetPay) (payR809235 q jetPay) (payR950014 q gate.ex78x14) (contour77 q band) (atom4817 q failB) (atom4818 q bad8) (atom4821 q bad11) (LF5005 q prices) (BF8007 q band) (LF6193i q jetPay) (LF6194i q jetPay) (atom6 q bad6) (LF5010 q jetPay) (LF5011 q jetPay) (ueR q b.p17) (ueC q b.p14) (LF5014 q duo) (LF5016 q prices) (LF5006 q prices) (LF5012 q jetPay) (LF5013 q jetPay) (BF8005 q band) (BF8006 q band) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom5 q bad0) (atom7 q bad7) a9 e3 f4 b0 b9 c0 c1 c2 b6 g8 b1 (u6H q mFee neg) (uin q gFee neg) c8 f6 c9 b2 e4 e5 c5 g2 e8 d1 e6 b3 f0 d2 d3 b4 b5 d4 d5 c4 b8 e7 h8 h9 d7 d8 d9 e0
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have e3:=atom17 q failB
    have e1:=atom19 q gate.short41b
    have g7:=atom20 q gate.wr72
    have g6:=atom27 q fit.size
    have f4:=atom46 q fit.high
    have b0:=udf q b.p15
    have b9:=ue8 q r.r3
    have c0:=udr q b.p10
    have c1:=ud8 q r.r0
    have c2:=uen q r.r4
    have b6:=ueE q r.r6
    have b1:=umC q cut
    have b7:=uon q mn
    have c3:=upJ q cutX
    have c8:=uft q boost0
    have c9:=uej q band.cc
    have b2:=udW q r.dn
    have e4:=uiY q bound
    have e5:=uid q gm
    have c5:=uf5 q r.tn
    have d0:=udy q r.un
    have e6:=ug3 q jn
    have b3:=ueb q band.cap
    have f0:=umJ q ln
    have d2:=uge q lm
    have b4:=udX q b.p9
    have b5:=udY q b.p16
    have d4:=ud3 q b.p8
    have d5:=ueI q band.xx
    have e2:=ueC q b.p14
    have c4:=udh q b.n0
    have c6:=ueh q b.n1
    have b8:=udt q b.n3
    have e7:=give66 q duo
    have f1:=uATq q duo
    have h7:=uCKq q jetPay
    have f2:=uyt q prices
    have d6:=uATy q duo
    have f3:=u4b q prices
    have d7:=uAAv q prices
    have c7:=u2E q prices
    have d8:=uAT6 q duo
    have d9:=uAT7 q duo
    have e0:=uAFC q band
    have e9:=uAvY q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact uBw8 (z:=q) (ugu q r.ht) (ueC q b.p14) (LF5006 q prices) (LF5014 q duo) (LF5219 q duo) (payR700093 q prices) (payR700282 q prices) (payR700819 q prices) (payR810268 q jetPay) (payR810589 q jetPay) (payR847441 q duo) (payR950013 q gate.ex78x13) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (u3s q boostT) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (BF9023 q band) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) jf75 (LF5057 q jetPay) (LF5058 q jetPay) (LF5016 q prices) (atom0 q bad5) (atom2 q bad3) (atom7 q bad7) e3 e1 g7 g6 f4 b0 b9 c0 c1 c2 b6 b1 b7 c3 (u3q q mFee pos) (uim q gFee pos) c8 c9 b2 e4 e5 d0 e6 b3 f0 d2 b4 (ubz q pos) b5 d4 d5 c4 c6 b8 e7 f1 h7 f2 d6 f3 d7 c7 d8 d9 e0 e9
    .exact uBw9 (z:=q) (LF5006 q prices) (LF5014 q duo) (payR700282 q prices) (payR700819 q prices) (payR810589 q jetPay) (payR847441 q duo) (payR950013 q gate.ex78x13) (atom13 q gate.crossEven73) jf75 (LF5058 q jetPay) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom6 q bad6) (atom7 q bad7) e3 g6 f4 b0 b9 c0 c1 c2 b6 b1 (u6H q mFee neg) (uin q gFee neg) c8 c9 b2 e4 e5 c5 e6 b3 f0 d2 b4 b5 d4 d5 e2 c4 c6 b8 e7 h7 d6 d7 c7 d8 d9 e0 e9
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:=atom8 q gate.cross15
   have e3:=atom17 q failB
   have e1:=atom19 q gate.short41b
   have b0:=udf q b.p15
   have i8:=uADq q r.hb
   have b9:=ue8 q r.r3
   have c1:=ud8 q r.r0
   have c2:=uen q r.r4
   have b6:=ueE q r.r6
   have b1:=umC q cut
   have b7:=uon q mn
   have f5:=unh q r.bn
   have c8:=uft q boost0
   have b2:=udW q r.dn
   have h0:=ulq q jt
   have d0:=udy q r.un
   have e8:=uiE q gn
   have g3:=ujs q r.ixn
   have d1:=ufd q r.ha
   have b3:=ueb q band.cap
   have d2:=uge q lm
   have d3:=ufe q r.sn
   have b4:=udX q b.p9
   have b5:=udY q b.p16
   have f7:=give45 q prices
   have h4:=uCIz q duo
   have f1:=uATq q duo
   have d6:=uATy q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBw2 (z:=q) c1 b6 b5 (uej q band.cc) b4 (uAT7 q duo) (LF5006 q prices) (LF5014 q duo) (uAT6 q duo) (uwt q band) b9 (uf5 q r.tn) (udh q b.n0) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 e3 e1 b0 i8 c2 b1 b7 (u3q q mFee pos) (uim q gFee pos) (ugM q bad) f5 c8 b2 h0 d0 e8 g3 d1 b3 d2 d3 (ubz q pos) f7 h4 f1 d6
   .exact uBw3 (z:=q) (upJ q cutX) (ugu q r.ht) (payR700093 q prices) (payR700282 q prices) (uAAr q prices) (u2E q prices) (atom11 q gate.crossFour73) (uej q band.cc) (ueC q b.p14) (uAT7 q duo) (LF5006 q prices) (LF5014 q duo) (uAT6 q duo) (give74 q prices) (atom10 q gate.crossFour68) (uAAv q prices) (uwt q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (uf5 q r.tn) (udh q b.n0) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 e3 e1 b0 b9 c1 c2 b6 b1 b7 (u6H q mFee neg) (uin q gFee neg) (ugM q bad) f5 c8 b2 h0 d0 e8 d1 b3 d2 d3 b4 b5 f7 h4 f1 d6
theorem uDfo {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d -> 0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 32 d C S74 -> 0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using duo
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom140972 q gate.crossRear9
 have _g0:=guard77x9642 q gate.cross22
 have _g1:=atom11 q gate.crossFour73
 have _g2:=ueI q band.xx
 have _g3:=uej q band.cc
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have g0:=atom11 q gate.crossFour73
 have d7:=atom12 q gate.cross3
 have e1:=atom13 q gate.crossEven73
 have e7:=atom18 q gate.short63
 have d9:=atom19 q gate.short41b
 have e2:=atom20 q gate.wr72
 have c0:=udf q b.p15
 have c1:=udr q b.p10
 have e3:=ug9 q b.p12
 have b0:=ueo q b.p11
 have e8:=uwd q b.r2
 have b1:=ueR q b.p17
 have c3:=uiy q b.r0
 have b2:=umC q cut
 have b3:=uon q mn
 have f4:=uoP q b.r1
 have e4:=uiz q b.r3
 have b4:=upJ q cutX
 have b5:=udW q (le_refl 0)
 have b6:=ui6 q ht
 have b7:=udy q (le_refl 0)
 have c4:=ueb q band.cap
 have b8:=udX q b.p9
 have c5:=udY q b.p16
 have e0:=uiN q b.p16
 have d0:=ud3 q b.p8
 have e9:=uhS q b.p13
 have d4:=ueC q b.p14
 have f0:=uuE q rfl
 have c8:=ug5 q rfl
 have b9:=udh q b.n0
 have d5:=ueh q b.n1
 have c7:=udt q b.n3
 have d1:=give45 q _s
 have d8:=give51 q _s
 have d6:=give74 q _s
 have f5:=uCJs q _s1 rfl
 have f1:=uCJ9 q _s0 rfl (by norm_num [q])
 have d2:=uCKD q _s0 rfl
 have c2:=uAAr q _s
 have d3:=uyt q _s
 have e5:=u4b q _s
 have c6:=u2E q _s
 have f9:=uww q geo.tr.2
 have f2:=uws q geo.tr.1
 have e6:=usA q geo.tr.2
 have f3:=u2A q geo.tr.1
 have f6:=uAeu q geo.tr.1
 have c9:=u7N q band
 have f7:=uvs q geo.tr.1
 have f8:=u0M q geo.tr.2
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBn9 (z:=q) (uqA q b.hz) (LF5005 q _s) (uAws q _s0) b1 c7 c2 (BF9014 q band) a8 d9 c0 c1 b0 b2 b3 b4 (uim q gFee pos) (ugS q bad) b5 b6 b7 c4 b8 (ubz q pos) d0 c8 b9 d1 d6 d2
  .exact uBoA (z:=q) _g3 _g2 (uqA q b.hz) (LF5005 q _s) (uAws q _s0) c7 c2 (BF9014 q band) a8 d9 c0 c1 b0 b1 c3 b2 b3 b4 (uin q gFee neg) (ugS q bad) b5 b6 b7 c4 b8 c5 c8 b9 d1 d6 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoB (z:=q) f4 e7 (uqA q b.hz) (by change (-1)*q.dt<=0;norm_num[q]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | z => exact (Or.inr ⟨(LF6004 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6005 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) a9 e2 c0 c1 e3 b0 e8 b1 c3 b2 b3 b4 (uim q gFee pos) (uf9 q bad) b5 b6 b7 c4 b8 (ubz q pos) c5 e0 d0 b9 d5 d1 d8 c2 c9 f2 f8
  .exact uBoC (z:=q) e7 d0 d4 (uqA q b.hz) (by change (-1)*q.dt<=0;norm_num[q]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | z => exact (Or.inr ⟨(LF6004 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6005 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) a9 e2 c0 c1 e3 b0 e8 b1 c3 b2 b3 f4 b4 (uin q gFee neg) (uf9 q bad) b5 b6 b7 c4 b8 c5 e0 b9 d5 d1 d8 c2 f6 c9 f3 f9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoD (z:=q) d7 (atom34 q bad) c0 c1 b0 b1 b2 b3 b4 (uim q gFee pos) b5 b6 b7 b8 d0 d4 c8 b9 c7 d2 d3 c6
  .exact uBoE (z:=q) d7 (atom34 q bad) c0 c1 b0 b1 c3 b2 b3 b4 (uin q gFee neg) b5 b6 b7 b8 c5 d4 c8 b9 c7 d2 d3 c6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoG (z:=q) a8 a9 e7 d9 e2 c0 c1 e3 b0 e8 b1 c3 b2 b3 b4 (uim q gFee pos) (ugA q bad) b5 b6 b7 c4 b8 (ubz q pos) c5 e0 b9 d5 c7 d1 c2 c6 c9 f2 e6
  .exact uBoH (z:=q) a8 a9 e7 d9 e2 c0 c1 b0 b1 c3 b2 b3 b4 (uin q gFee neg) (ugA q bad) b5 b6 b7 c4 b8 c5 b9 d5 c7 d1 c2 c6 c9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoI (z:=q) (payR700017 q _s) (LF6273 q (by simpa only [q,mul_zero,add_zero] using prices)) _g c3 c5 (uAws q _s0) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | z => exact (Or.inr ⟨(LF6004 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6005 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) d7 b1 (by change (-1)*q.dt<=0;norm_num[q]) (LF5060 q _s) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) d1 d6 e1 d5 d3 c9 (BF8041 q band) _g1 c0 c1 b0 b2 b3 b4 (uim q gFee pos) (ugL q bad) b5 b6 b7 c4 b8 (ubz q pos) d0 f0 b9 d8 f1 c2 c6
  .exact uBoJ (z:=q) (payR700017 q _s) (LF6273 q (by simpa only [q,mul_zero,add_zero] using prices)) _g d0 d4 (uAws q _s0) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | z => exact (Or.inr ⟨(LF6004 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6005 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) d7 (by change (-1)*q.dt<=0;norm_num[q]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (LF5060 q _s) d1 d6 e1 d5 d3 c9 (BF8041 q band) _g1 c0 c1 b0 b1 c3 b2 b3 b4 (uin q gFee neg) (ugL q bad) b5 b6 b7 c4 b8 c5 f0 b9 d8 f1 c2 c6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoK (z:=q) d7 c0 c1 b0 b1 b2 b3 b4 (uim q gFee pos) (ugK q bad) b5 b6 b7 c4 b8 d0 d4 c8 b9 d2 d3 c6
  .exact uBoL (z:=q) d7 c0 c1 b0 b1 c3 b2 b3 b4 (uin q gFee neg) (ugK q bad) b5 b6 b7 c4 b8 c5 d4 c8 b9 d2 d3 c6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoM (z:=q) d7 c0 c1 b0 b1 b2 b3 b4 (uim q gFee pos) (ugJ q bad) b5 b6 b7 b8 d0 d4 c8 b9 c7 d2 d3 c6
  .exact uBoN (z:=q) d7 c0 c1 b0 b1 c3 b2 b3 b4 (uin q gFee neg) (ugJ q bad) b5 b6 b7 b8 c5 d4 c8 b9 c7 d2 d3 c6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoO (z:=q) c0 b0 d0 (uAws q _s0) (LF5006 q _s) (guard77x9640 q gate.nqFour76) _g0 a8 a9 d9 c1 b1 b2 b3 b4 (uim q gFee pos) (ugC q bad) b5 b6 b7 c4 b8 (ubz q pos) e0 c8 b9 c7 d1 d6 d2 c2 c6 c9 f7 e6
  .exact uBoP (z:=q) (uqA q b.hz) (LF5005 q _s) (LF5006 q _s) a8 a9 d9 c0 c1 b0 b1 c3 b2 b3 b4 (uin q gFee neg) (ugC q bad) b5 b6 b7 c4 b8 c5 c8 b9 c7 d1 d6 d2 c2 c6 c9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoR (z:=q) d7 e1 b0 b1 c3 b2 b3 b4 (uim q gFee pos) (ugE q bad) b5 b6 b7 c4 b8 (ubz q pos) c5 b9 c2 d3 c6
  .exact uBoS (z:=q) b1 d5 (LF5016 q _s) (LF5006 q _s) d7 e1 b0 c3 b2 b3 e4 b4 (uin q gFee neg) (ugE q bad) b5 b6 b7 b8 c5 e9 f0 b9 c7 f1 c2 d3 c6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBt6 (z:=q) a8 d9 c0 c1 b0 b1 c3 b2 b3 b4 (uim q gFee pos) (ugB q bad) b5 b6 b7 b8 c5 c8 b9 c7 d2 c2 e5
  .exact uBt7 (z:=q) a8 d9 b0 b1 c3 b2 b3 e4 b4 (uin q gFee neg) (ugB q bad) b5 b6 b7 b8 c5 e9 c8 b9 c7 d2 c2 e5
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBoT (z:=q) (payR1400022 q gate.shortK9) (payR950017 q gate.ex78x17) e7 (atom4822 q badx23) (atom4824 q bad75) _g0 a8 c6 (LF5006 q _s) d4 (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (BF9026 q band) b1 (by change (-1)*q.dt<=0;norm_num[q]) (LF5217 q _s1) (LF5218 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d8 d6 c2 c9 a9 e2 c0 c1 b0 b2 b3 b4 (uim q gFee pos) (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) b5 b6 b7 c4 b8 (ubz q pos) d0 c8 b9 d5 d1 f5
  .exact uBoU (z:=q) (payR1400022 q gate.shortK9) (payR950017 q gate.ex78x17) (atom4822 q badx23) a8 c6 (LF5006 q _s) d4 (BF9026 q band) (by change (-1)*q.dt<=0;norm_num[q]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (LF5217 q _s1) (LF5218 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d8 d6 c2 c9 a9 e2 c0 c1 b0 b1 b2 b3 b4 (uin q gFee neg) (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) b5 b6 b7 c4 b8 d0 c8 b9 d5 d1 f5
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uAdG (z:=q) (payR700688 q _s) (payR950002 q gate.ex78x2) (payR950007 q gate.ex78x7) (payR950008 q gate.ex78x8) (payR950012 q gate.ex78x12) e3 e4 _g3 (uf5 q (le_refl 0)) e0 _g2 e5 (LF5005 q _s) (LF5006 q _s) (LF5060 q _s) e6 f3 (uCFG q band) (BF8004 q geo.tr.2) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF9051 q band) (LF6273 q _s) b0 c3 c4 c5 d5 (u2E q _s) c7 d0 d6 (give51 q _s) (BF8007 q band) d7 e1 c0 c1 b1 b2 b3 b4 (uim q gFee pos) (umf q badR) (ugj q badL) b5 b6 b7 b8 (ubz q pos) b9 c2 d3
  .exact uAdH (z:=q) (payR700688 q _s) (payR950002 q gate.ex78x2) (payR950007 q gate.ex78x7) (payR950008 q gate.ex78x8) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) _g3 (uf5 q (le_refl 0)) _g2 d4 d6 e5 (LF5005 q _s) (LF5006 q _s) (uCFG q band) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF9051 q band) (LF6273 q _s) b1 c4 d5 (u2E q _s) (give51 q _s) (LF5007 q _s) (BF8007 q band) d7 e1 b0 c3 b2 b3 e4 b4 (uin q gFee neg) (umf q badR) (ugj q badL) b5 b6 b7 b8 c5 e9 b9 c7 c2 d3
theorem uCYb {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 32 d -> 0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 32 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 32 d C S74 -> 0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 32 d C -> 0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g5:=guard77x9640 q gate.nqFour76
 have _g6:=guard77x9642 q gate.cross22
 have _g7:=atom11 q gate.crossFour73
 have _g8:=atom8 q gate.cross15
 have ex32:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  .exact .inl h
  .rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   .exact .inr (.inr (.inl z0))
   .exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   .exact .inr (.inr (.inr (.inl z0)))
  .exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have g4:=atom10 q gate.crossFour68
 have e7:=atom12 q gate.cross3
 have e4:=atom19 q gate.short41b
 have i5:=atom35 q fit.volume
 have b0:=udf q b.p15
 have b7:=ue8 q r.r3
 have b8:=udr q b.p10
 have b9:=ud8 q r.r0
 have c0:=uen q r.r4
 have e5:=ueo q b.p11
 have d0:=ueR q b.p17
 have c1:=ueE q r.r6
 have b1:=umC q cut
 have b4:=uon q mn
 have b5:=upJ q cutX
 have e9:=ury q ri
 have f0:=unh q r.bn
 have f2:=uej q band.cc
 have b2:=udW q r.dn
 have g1:=ujr q hoff
 have e3:=uf5 q r.tn
 have f3:=ugu q r.ht
 have c7:=udy q r.un
 have g9:=ujs q r.ixn
 have d1:=ufd q r.ha
 have b6:=ueb q band.cap
 have d3:=ufe q r.sn
 have b3:=udX q b.p9
 have c2:=udY q b.p16
 have c3:=ud3 q b.p8
 have f4:=ueI q band.xx
 have f7:=ueC q b.p14
 have g2:=ug5 q rfl
 have c4:=udh q b.n0
 have d5:=ueh q b.n1
 have c5:=udt q b.n3
 have h3:=give45 q prices
 have h4:=give51 q prices
 have e1:=give68 q duo
 have f5:=uAwj q duo
 have j4:=uCJ8 q duo
 have f8:=uAws q duo
 have h9:=uAAr q prices
 have d4:=uyt q prices
 have e2:=uAgG q duo
 have c8:=u4b q prices
 have f6:=uAyT q duo
 have d6:=u2E q prices
 have g3:=uAy8 q duo
 have c9:=uAUE q duo
 have f9:=uwt q band
 have i0:=u4R q ex32
 have i1:=u4S q band
 have i3:=uCFH q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdV (z:=q) (payR700087 q prices) (LF6273 q prices) _g5 _g8 (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) _g7 b5 (u2E q prices) (LF5004 q prices) (LF5005 q prices) (LF5006 q prices) b8 b2 (LF5007 q prices) f9 g4 e4 i5 b0 b7 b9 c0 c1 b1 b4 (uim q gFee pos) (ugDOld77 q mv.tn bad) f3 c7 d1 b6 d3 b3 c2 c4 d5 c5 c8
  .exact uAdW (z:=q) (payR700087 q prices) (LF6273 q prices) _g5 _g8 (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (uej q band.cc) (ueI q band.xx) (u4S q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) _g7 b5 (u2E q prices) (LF5004 q prices) (LF5005 q prices) (LF5006 q prices) b2 (LF5007 q prices) f9 g4 e4 i5 b0 b7 b9 c0 c1 b1 b4 (uin q gFee neg) (ugDOld77 q mv.tn bad) f3 c7 d1 b6 d3 b3 c2 c4 d5 c5 c8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBxA (z:=q) a8 e4 b0 b8 e5 d0 b1 b4 b5 (uim q gFee pos) (ugb q bad) b2 e3 c7 b6 b3 c3 f7 d5 c5 d6
  .exact uAtr (z:=q) a8 e4 b0 b8 e5 d0 c1 b1 b4 b5 (uin q gFee neg) (ugb q bad) b2 g1 e3 g9 b6 b3 c2 f7 g2 d5 c5 d6
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBxB (z:=q) (payR700087 q prices) (payR700093 q prices) (payR700688 q prices) (payR855089 q duo) (payR855090 q duo) (payR950016 q gate.ex78x16) (LF5006 q prices) (LF6273 q prices) _g5 _g6 (BF9051 q band) (stairPrice77x32 q band) g1 g2 (uqA q b.hz) (BF9014 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6002 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6003 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z => exact (Or.inr ⟨(LF6004 q J75 jf75 jp75),(LF6005 q J75 jf75 jp75)⟩)) a8 g4 e7 e4 b0 b8 e5 d0 b1 b4 b5 (uim q gFee pos) e9 f0 f2 b2 e3 c7 b6 b3 c3 f4 f7 c4 d5 c5 h3 h4 e1 f5 j4 f8 h9 d4 e2 c8 f6 d6 g3 c9 f9 i0 i1 (uhm q ⟨ht,bad⟩)
  .exact uBxC (z:=q) (uqA q b.hz) (LF5006 q prices) (LF6273 q prices) _g6 (uiy q b.r0) (uAAv q prices) (BF9026 q band) a8 g4 e7 e4 b0 b8 e5 d0 c1 b1 b4 b5 (uin q gFee neg) f0 f2 b2 g1 e3 c7 g9 b6 b3 c2 f4 f7 g2 c4 d5 c5 h3 h4 e1 f5 f8 h9 d4 e2 c8 f6 d6 c9 f9 i3 i0 i1 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .obtain ⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h; cases h) rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,trial,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have j7:=atom11 q gate.crossFour73
    have e7:=atom12 q gate.cross3
    have i4:=atom13 q gate.crossEven73
    have d7:=atom17 q failB
    have b0:=udf q b.p15
    have b7:=ue8 q r.r3
    have b8:=udr q b.p10
    have b9:=ud8 q r.r0
    have c0:=uen q r.r4
    have e5:=ueo q b.p11
    have d0:=ueR q b.p17
    have c1:=ueE q r.r6
    have b1:=umC q cut
    have b4:=uon q mn
    have b5:=upJ q cutX
    have c6:=uft q boost0
    have b2:=udW q r.dn
    have d8:=uiY q bound
    have d9:=uid q gm
    have c7:=udy q r.un
    have e0:=ug3 q jn
    have b6:=ueb q band.cap
    have e6:=umJ q ln
    have d2:=uge q lm
    have h0:=uBUE q trialCap
    have b3:=udX q b.p9
    have c2:=udY q b.p16
    have c3:=ud3 q b.p8
    have c4:=udh q b.n0
    have c5:=udt q b.n3
    have e1:=give68 q duo
    have h5:=uCIh q trialPay
    have d4:=uyt q prices
    have e2:=uAgG q duo
    have c8:=u4b q prices
    have d6:=u2E q prices
    have c9:=uAUE q duo
    have e8:=uAFC q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact uBxH (z:=q) (payR700282 q prices) (payR855283 q duo) (atom6 q bad6) (ugu q r.ht) (by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF6002 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (BF9025 q band) b7 d8 c4 e2 c9 (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF5059 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) d0 c1 c2 (LF5016 q prices) (LF5006 q prices) (atom0 q bad5) (atom4 q bad2) (uAAv q prices) (uwt q band) (atom2 q bad3) (atom7 q bad7) e7 i4 d7 b0 b8 b9 c0 b1 b4 b5 (uim q gFee pos) c6 b2 d9 c7 e0 b6 d2 h0 b3 (ubz q pos) c3 c5 e1 h5 d4
    .exact uBxI (z:=q) (payR1500019 q failB) (payR700282 q prices) (payR855283 q duo) (BF9025 q band) (BF9051 q band) (atom4817 q failB) (ugu q r.ht) (LF5006 q prices) (by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF6002 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (uej q band.cc) (ueI q band.xx) (uAAv q prices) (by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF5059 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom6 q bad6) (atom7 q bad7) (atom11 q gate.crossFour73) e7 i4 d7 b0 b7 b8 b9 c0 e5 d0 c1 b1 b4 b5 (uin q gFee neg) c6 b2 d8 d9 c7 e0 b6 e6 d2 h0 b3 c2 c3 c4 c5 e1 h5 d4 e2 c8 d6 c9 e8
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have jetD:JB+64<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl + cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have cutX:=(band.cut32x73 rfl).2
    have gFee:=rebate.1.1
    norm_num at gFee
    have a9:=atom9 q gate.crossPlus73
    have e7:=atom12 q gate.cross3
    have d7:=atom17 q failB
    have i6:=urv q r.r2
    have b0:=udf q b.p15
    have b7:=ue8 q r.r3
    have b8:=udr q b.p10
    have i7:=uz4 q r.r5
    have i8:=ug9 q b.p12
    have b9:=ud8 q r.r0
    have c0:=uen q r.r4
    have d0:=ueR q b.p17
    have c1:=ueE q r.r6
    have g6:=uApO q jetD
    have b1:=umC q cut
    have b4:=uon q mn
    have i9:=uk5 q r.r7
    have b5:=upJ q cutX
    have j1:=uApR q le
    have e9:=ury q ri
    have c6:=uft q boost0
    have f1:=u3s q boostT
    have b2:=udW q r.dn
    have d8:=uiY q bound
    have d9:=uid q gm
    have f3:=ugu q r.ht
    have d1:=ufd q r.ha
    have e0:=ug3 q jn
    have b6:=ueb q band.cap
    have e6:=umJ q ln
    have d2:=uge q lm
    have d3:=ufe q r.sn
    have b3:=udX q b.p9
    have c2:=udY q b.p16
    have j2:=uiN q b.p16
    have c3:=ud3 q b.p8
    have j3:=ujf q b.p13
    have c4:=udh q b.n0
    have d5:=ueh q b.n1
    have c5:=udt q b.n3
    have h6:=uCKb q jetPay
    have h7:=uCKg q jetPay
    have d4:=uyt q prices
    have e2:=uAgG q duo
    have c8:=u4b q prices
    have f6:=uAyT q duo
    have g3:=uAy8 q duo
    have c9:=uAUE q duo
    have i2:=uqG q geo.tr.1
    have e8:=uAFC q band
    have g5:=uAvZ q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact uBxF (z:=q) (payR700282 q prices) (payR855283 q duo) f3 (by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF6002 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (BF9025 q band) (by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF5059 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (LF5016 q prices) (LF5006 q prices) (atom4 q bad2) (uAAv q prices) (uej q band.cc) (ueI q band.xx) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a9 e7 d7 i6 b0 b7 b8 i7 i8 b9 c0 d0 c1 g6 b1 b4 i9 b5 (uim q gFee pos) j1 e9 c6 f1 b2 d8 d9 d1 e0 b6 e6 d2 d3 b3 (ubz q pos) c2 j2 c3 j3 c4 d5 c5 h6 h7 d4 e2 c8 f6 g3 c9 e8 g5 i2
    .exact uBxG (z:=q) (payR1500019 q failB) (payR855283 q duo) (BF9025 q band) (BF9051 q band) (atom4817 q failB) (LF5005 q prices) d0 (uej q band.cc) c3 (ueI q band.xx) (LF5016 q prices) (LF5006 q prices) (atom4 q bad2) (by obtain ⟨trial,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact LF5059 q trial (by dsimp only [q];linarith only[trialCap]) trialPay) (uAAv q prices) (atom0 q bad5) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) e7 d7 b0 b7 b8 b9 c0 c1 g6 b1 b4 b5 (uin q gFee neg) c6 f1 b2 d8 d9 f3 d1 e0 b6 e6 d2 d3 b3 c2 c4 d5 c5 h6 h7 e2 c8 f6 c9 e8 g5
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have gFee:=rebate.1.1
    norm_num at gFee
    have d7:=atom17 q failB
    have b0:=udf q b.p15
    have b7:=ue8 q r.r3
    have b8:=udr q b.p10
    have b9:=ud8 q r.r0
    have c0:=uen q r.r4
    have b1:=umC q cut
    have j0:=u1h q b.cor
    have e9:=ury q ri
    have c6:=uft q boost0
    have f1:=u3s q boostT
    have f2:=uej q band.cc
    have b2:=udW q r.dn
    have d8:=uiY q bound
    have d9:=uid q gm
    have d1:=ufd q r.ha
    have e0:=ug3 q jn
    have e6:=umJ q ln
    have d2:=uge q lm
    have d3:=ufe q r.sn
    have b3:=udX q b.p9
    have c3:=ud3 q b.p8
    have f4:=ueI q band.xx
    have c4:=udh q b.n0
    have e1:=give68 q duo
    have f8:=uAws q duo
    have h8:=uCKs q jetPay
    have j5:=uCLA q jetPay
    have j6:=uCLW q jetPay
    have d4:=uyt q prices
    have c8:=u4b q prices
    have d6:=u2E q prices
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact uBxJ (z:=q) (u2A q geo.tr.1) (ugu q r.ht) (LF6005 q JB jf75 jetPay) (ueR q b.p17) (uiy q b.r0) (uqG q geo.tr.1) b8 (atom12 q gate.cross3) b9 (uon q (by have v75:=band.mn;norm_num at v75;exact v75)) (upJ q cutX) c6 b2 (udy q r.un) (ueb q band.cap) c3 (ueh q b.n1) (udt q b.n3) (atom2 q bad3) (uAgG q duo) (uAy8 q duo) (uAUE q duo) (ueo q b.p11) (LF5060 q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (atom19 q gate.short41b) (LF5016 q prices) (LF5006 q prices) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (LF5061 q JB jf75 jetPay) (atom11 q gate.crossFour73) (uAyT q duo) (atom1 q bad1) (ug9 q b.p12) (uk5 q r.r7) (uiN q b.p16) (ujf q b.p13) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (uAAv q prices) (ueE q r.r6) (udY q b.p16) (uwt q band) (uqG q geo.tr.1) (BF8005 q band) (atom0 q bad5) (atom6 q bad6) (atom7 q bad7) d7 b0 b7 c0 b1 (uim q gFee pos) j0 e9 f1 f2 d8 d9 d1 e0 d2 d3 b3 f4 c4 e1 f8 h8 d4 d6
    .exact uBxK (z:=q) (payR842490 q jetPay) (ugu q r.ht) (atom4817 q failB) (atom4819 q bad9) (atom4821 q bad11) (LF5005 q prices) (guard77x9642 q gate.cross22) b7 (ueE q r.r6) (uon q (by have v75:=band.mn;norm_num at v75;exact v75)) (upJ q cutX) (ueb q band.cap) (udY q b.p16) (udt q b.n3) (uAgG q duo) (uAUE q duo) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (atom7 q bad7) f1 (LF5016 q prices) (LF5006 q prices) (atom0 q bad5) (LF5061 q JB jf75 jetPay) (uAAv q prices) (atom2 q bad3) (uwt q band) (atom6 q bad6) d7 b0 b8 b9 c0 b1 (uin q gFee neg) c6 f2 b2 d8 d9 e0 e6 b3 (u6I q neg) c3 f4 c4 e1 h8 j5 j6 d4 c8 d6
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=guard77x9640 q gate.nqFour76
   have _g0:=atom11 q gate.crossFour73
   have _g1:=atom12 q gate.cross3
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have gFee:=rebate.1.1
   norm_num at gFee
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have d7:=atom17 q failB
   have e4:=atom19 q gate.short41b
   have b0:=udf q b.p15
   have b7:=ue8 q r.r3
   have b9:=ud8 q r.r0
   have c0:=uen q r.r4
   have c1:=ueE q r.r6
   have b1:=umC q cut
   have b4:=uon q mn
   have b5:=upJ q cutX
   have f0:=unh q r.bn
   have c6:=uft q boost0
   have b2:=udW q r.dn
   have e3:=uf5 q r.tn
   have g7:=ulq q jt
   have c7:=udy q r.un
   have g8:=uiE q gn
   have d1:=ufd q r.ha
   have b6:=ueb q band.cap
   have d2:=uge q lm
   have d3:=ufe q r.sn
   have b3:=udX q b.p9
   have c2:=udY q b.p16
   have c3:=ud3 q b.p8
   have f5:=uAwj q duo
   have c9:=uAUE q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBxD (z:=q) (ugu q r.ht) (payR700093 q prices) (payR700282 q prices) (uAAr q prices) (payR855283 q duo) (uej q band.cc) (ueI q band.xx) (ueC q b.p14) _g (BF8006 q band) (udt q b.n3) (LF5006 q prices) (LF5005 q prices) _g1 c1 d1 d3 c2 (udh q b.n0) (uAws q duo) (uAgG q duo) (u2E q prices) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) _g0 (give68 q duo) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (uAyT q duo) (LF5016 q prices) (uwt q band) a8 a9 d7 e4 b0 b7 b9 c0 b1 b4 b5 (uim q gFee pos) (ugM q bad) f0 c6 b2 e3 g7 c7 g8 b6 d2 b3 (ubz q pos) c3 f5 c9
   .exact uBxE (z:=q) (ugu q r.ht) (payR700093 q prices) (payR700282 q prices) (payR855283 q duo) (uk5 q r.r7) (ug3 q jn) (ueC q b.p14) (give45 q prices) (atom4817 q failB) (LF5060 q prices) (LF6273 q prices) _g (uAAn q geo.tr.2) (uAeu q geo.tr.1) (BF8006 q band) (BF9051 q band) (step77x32 q band) (uAAr q prices) (LF5005 q prices) (uiN q b.p16) (ueR q b.p17) (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (uej q band.cc) (ujf q b.p13) (ueI q band.xx) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (uz4 q r.r5) (give74 q prices) (uAvZ q band) (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) _g1 (udh q b.n0) (uAws q duo) (uAgG q duo) (u2E q prices) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (atom10 q gate.crossFour68) (udt q b.n3) (uAyT q duo) (LF5016 q prices) (LF5006 q prices) _g0 (give68 q duo) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (uwt q band) a8 a9 d7 e4 b0 b7 b9 c0 c1 b1 b4 b5 (uin q gFee neg) (ugM q bad) f0 c6 b2 e3 g7 c7 g8 d1 b6 d2 d3 b3 c2 f5 c9
end ProximityPrize.SubmissionBinaryLower.ucl
