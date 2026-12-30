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
theorem uDfa {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d -> 0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 128 d C S74 -> 0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using duo
 have _s0:=by simpa only [q,shift76] using prices
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom11130 q gate.crossEven73x77
 have _g0:=atom12 q gate.cross3
 have _g1:=BF9017 q gate.crossEven75
 have _g2:=atom9 q gate.crossPlus73
 have _g3:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have f6:=atom11 q gate.crossFour73
 have d7:=atom13 q gate.crossEven73
 have e4:=atom18 q gate.short63
 have f2:=atom19 q gate.short41b
 have e0:=atom20 q gate.wr72
 have d4:=atom28 q fine128
 have c1:=udf q b.p15
 have c2:=udr q b.p10
 have e3:=ug9 q b.p12
 have b0:=ueo q b.p11
 have e8:=uwd q b.r2
 have b1:=ueR q b.p17
 have c6:=uiy q b.r0
 have e9:=uoP q b.r1
 have e5:=uiz q b.r3
 have b2:=umS q cut
 have b9:=uoQ q mn
 have b3:=uARr q mFee
 have c7:=uej q band.cc
 have b4:=udW q (le_refl 0)
 have c4:=uf5 q (le_refl 0)
 have d8:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have c0:=ueb q band.cap
 have b6:=udX q b.p9
 have c8:=udY q b.p16
 have d9:=uiN q b.p16
 have c5:=ud3 q b.p8
 have f0:=ujf q b.p13
 have e6:=uhS q b.p13
 have b7:=ueI q band.xx
 have d3:=ueC q b.p14
 have b8:=udh q b.n0
 have d2:=ueh q b.n1
 have c9:=udt q b.n3
 have c3:=give22 q _s
 have d0:=give23 q _s
 have f1:=give40 q _s0
 have f4:=uCKB q _s1
 have d5:=uAf5 q _s0
 have e7:=uAAu q _s0
 have d1:=uAge q _s
 have f5:=uATc q geo.tr.2
 have e1:=uqG q geo.tr.1
 have e2:=usA q geo.tr.2
 have d6:=uAvg q band
 have f3:=uCFu q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5M (z:=q) f2 d4 c1 c2 b0 b1 b2 b9 b3 (ui4 q gFee pos) (ugS q bad) b4 b5 c0 b6 c5 b7 b8 c9 f1 d1
  .exact uB5N (z:=q) f2 d4 c1 c2 b0 b1 b2 b3 (ui5 q gFee neg) (ugS q bad) c7 b4 b5 c0 b6 c5 b7 b8 c9 f1 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5O (z:=q) e4 (uAvb q band) e0 c1 c2 e3 b0 e8 b1 c6 e9 b2 b9 b3 (ui4 q gFee pos) (uf9 q bad) b4 c4 b5 b6 (ubz q pos) c8 d9 b7 b8 d2 c3 d0 d6 e1 e2
  .exact uB5P (z:=q) (uAvb q band) e4 c5 (BF9050 q band) e0 c1 c2 e3 b0 e8 b1 c6 e9 b2 b9 b3 (ui5 q gFee neg) (uf9 q bad) c7 b4 c4 b5 b6 c8 f0 b7 d3 b8 d2 c3 d0 d6 f3 f5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5Q (z:=q) (payR700290 q _s0) (payR950000 q gate.ex78x0) c6 c8 (LF5211 q (by simpa only [q,mul_zero,add_zero] using duo)) _g _g0 b1 c4 d1 d9 d4 e1 e2 (BF9028 q band) _g1 d7 (atom34 q bad) c1 c2 b0 b2 b9 b3 (ui4 q gFee pos) b4 d8 b5 c0 b6 (ubz q pos) c5 b7 d3 b8 c9 c3 d5
  .exact uB5R (z:=q) (payR700290 q _s0) (payR950000 q gate.ex78x0) d2 (LF5211 q (by simpa only [q,mul_zero,add_zero] using duo)) _g _g0 e3 e8 d4 f1 d1 e6 (LF6259 q _s) d9 c7 e5 e9 f5 e1 e2 d6 f3 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9028 q band) (BF9039 q band) _g1 d7 (atom34 q bad) c1 c2 b0 b1 c6 b2 b9 b3 (ui5 q gFee neg) b4 d8 b5 c0 b6 c8 b7 d3 b8 c9 c3 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5S (z:=q) (uoP q b.r1) (payR1646850 q _s0) (payR1646851 q _s) (udY q b.p16) (LF6086 q _s) (payR950017 q gate.ex78x17) (BF9028 q band) e3 d9 f0 (u2A q geo.tr.1) c7 b1 e0 d4 (BF9020 q band) e4 c1 c2 b0 b2 b9 b3 (ui4 q gFee pos) (ugA q bad) b4 c4 b5 c0 b6 (ubz q pos) c5 b7 b8 c3 d0 d1
  .exact uB5T (z:=q) _g2 (uqA q b.hz) (LF6086 q _s) (uCEl q band) e0 d4 d3 (BF9020 q band) e4 c1 c2 b0 b1 b2 b3 (ui5 q gFee neg) (ugA q bad) c7 b4 c4 b5 c0 b6 c5 b7 b8 c3 d0 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5U (z:=q) (payR1400016 q gate.crossRear9) (payR1646850 q _s0) (payR950001 q gate.ex78x1) _g0 c7 d3 d6 _g3 d7 c1 c2 b0 b1 b2 b9 b3 (ui4 q gFee pos) (ugL q bad) b4 c4 b5 c0 b6 c5 b7 b8 d2 c3 d0
  .exact uB5V (z:=q) (payR1400016 q gate.crossRear9) (payR1646850 q _s0) (payR950001 q gate.ex78x1) _g0 d3 d6 _g3 d7 c1 c2 b0 b1 b2 b3 (ui5 q gFee neg) (ugL q bad) c7 b4 c4 b5 c0 b6 c5 b7 b8 d2 c3 d0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5W (z:=q) c7 d9 d2 _g e2 (u2A q geo.tr.1) (uCEm q band) (uAve q band) d1 b1 c6 c4 c8 d4 (BF9028 q band) _g1 _g0 (LF5211 q _s) d7 c1 c2 b0 b2 b9 b3 (ui4 q gFee pos) (ugK q bad) b4 d8 b5 c0 b6 (ubz q pos) c5 b7 d3 b8 c9 c3 d5
  .exact uB5X (z:=q) (payR700290 q _s0) (payR950000 q gate.ex78x0) _g d1 c4 d2 c7 d4 (BF9028 q band) _g1 _g0 (LF5211 q _s) d7 c1 c2 b0 b1 c6 b2 b9 b3 (ui5 q gFee neg) (ugK q bad) b4 d8 b5 c0 b6 c8 b7 d3 b8 c9 c3 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5Y (z:=q) (payR700290 q _s0) (payR950000 q gate.ex78x0) c6 c7 c8 (LF5211 q (by simpa only [q,mul_zero,add_zero] using duo)) _g _g0 b1 c4 d4 d3 d6 _g1 d7 c1 c2 b0 b2 b9 b3 (ui4 q gFee pos) (ugJ q bad) b4 d8 b5 c0 b6 (ubz q pos) c5 b7 b8 c9 c3 d5 d1
  .exact uB5Z (z:=q) (LF6259 q (by simpa only [q,mul_zero,add_zero] using duo)) (payR700290 q _s0) (payR950000 q gate.ex78x0) (payR950001 q gate.ex78x1) (LF5211 q (by simpa only [q,mul_zero,add_zero] using duo)) _g (uCEl q band) _g0 c7 c4 c5 d4 d3 d6 _g1 d7 c1 c2 b0 b1 c6 b2 b9 b3 (ui5 q gFee neg) (ugJ q bad) b4 d8 b5 c0 b6 c8 b7 b8 c9 c3 d5 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5a (z:=q) b1 _g2 c3 (LF6086 q _s) c7 d4 (BF9028 q band) e0 c1 c2 b0 b2 b9 b3 (ui4 q gFee pos) (ugC q bad) b4 c4 b5 c0 b6 (ubz q pos) c5 b7 b8 d1
  .exact uB5b (z:=q) _g2 c3 (LF6086 q _s) d3 d4 (BF9028 q band) e0 c1 c2 b0 b1 b2 b3 (ui5 q gFee neg) (ugC q bad) c7 b4 c4 b5 c0 b6 c5 b7 b8 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5c (z:=q) d7 b0 b1 c6 b2 b9 b3 (ui4 q gFee pos) (ugE q bad) b4 b5 c0 b6 (ubz q pos) c8 b7 b8 c9 d0 d5 e7 d1
  .exact uB5d (z:=q) d7 b0 b1 c6 e5 b2 b9 b3 (ui5 q gFee neg) (ugE q bad) b4 b5 c0 b6 c8 e6 b7 b8 c9 d0 d5 e7 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBth (z:=q) f2 c1 c2 b0 b1 c6 b2 b9 b3 (ui4 q gFee pos) (ugB q bad) b4 c4 b5 b6 c8 b7 b8 d2 c9 d0
  .exact uBti (z:=q) f2 b0 b1 c6 e5 b2 b9 b3 (ui5 q gFee neg) (ugB q bad) b4 c4 b5 b6 c8 e6 b7 b8 d2 c9 d0
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB5e (z:=q) (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) e3 d9 f0 e1 b1 d4 c4 d0 (LF5212 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e4 e0 c1 c2 b0 b2 b9 b3 (ui4 q gFee pos) (ulDWide q b.n3 badx23) b4 d8 b5 c0 b6 (ubz q pos) c5 b7 b8 d2 c3 f4
  .exact uB5f (z:=q) (payR1400022 q gate.shortK9) (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) c7 (BF9020 q band) d4 c4 d0 (LF5212 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e4 e0 c1 c2 b0 b1 b2 b9 b3 (ui5 q gFee neg) (ulDWide q b.n3 badx23) b4 d8 b5 c0 b6 c5 b7 b8 d2 c3 f4
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB5g (z:=q) d2 (by change q.dt<=0;norm_num[q]) d7 b0 b1 c6 b2 b9 b3 (ui4 q gFee pos) (ugj q badL) b4 b5 c0 b6 (ubz q pos) c8 b7 b8 c9 c3 d0 d5 e7
  .exact uB5h (z:=q) d2 (by change q.dt<=0;norm_num[q]) d7 b0 b1 c6 e5 b2 b9 b3 (ui5 q gFee neg) (ugj q badL) b4 b5 c0 b6 c8 e6 b7 b8 c9 c3 d0 d5 e7
theorem uCYN {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d -> 0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 128 d C S74 -> 0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 128 d C -> 0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have h6:=atom10 q gate.crossFour68
 have d7:=atom19 q gate.short41b
 have e2:=atom28 q fine128
 have b0:=udf q b.p15
 have c3:=ue8 q r.r3
 have d2:=udr q b.p10
 have f2:=ug9 q b.p12
 have c4:=ud8 q r.r0
 have c5:=uen q r.r4
 have d8:=ueo q b.p11
 have d9:=ueR q b.p17
 have c6:=ueE q r.r6
 have b1:=umS q cut
 have e0:=uoQ q mn
 have b2:=uARr q mFee
 have b5:=uej q band.cc
 have b6:=udW q r.dn
 have f3:=ujr q hoff
 have f4:=uf5 q r.tn
 have g4:=ugu q r.ht
 have c7:=udy q r.un
 have e4:=ufd q r.ha
 have b8:=ueb q band.cap
 have e6:=ufe q r.sn
 have b3:=udX q b.p9
 have c8:=udY q b.p16
 have f5:=uiN q b.p16
 have d3:=ud3 q b.p8
 have f6:=ujf q b.p13
 have b4:=ueI q band.xx
 have d4:=ueC q b.p14
 have f7:=ug5 q rfl
 have b7:=udh q b.n0
 have b9:=ueh q b.n1
 have c0:=udt q b.n3
 have c1:=give22 q duo
 have c2:=give23 q duo
 have d5:=uAfd q duo
 have f8:=uAwx q duo
 have e7:=uAwz q duo
 have c9:=uAf2 q duo
 have f0:=uAxu q duo
 have e8:=uAxy q duo
 have g8:=uAAu q prices
 have f9:=uAyr q duo
 have d6:=uAge q duo
 have d0:=uAgl q duo
 have h8:=uAFF q band
 have g9:=u0O q band
 have h9:=uAvk q band
 have i0:=uAvl q band
 have d1:=uqG q geo.tr.1
 have e1:=uCEl q band
 have h0:=uCEm q band
 have h3:=uCEn q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBvA (z:=q) (payR701507 q prices) c4 c6 c8 (guard77x9640 q gate.nqFour76) _g b9 c0 (give13 q prices) e2 b5 d4 (uATx q prices) e1 h6 d7 b0 c3 c5 b1 e0 b2 (ui4 q gFee pos) (ugDOld77 q mv.tn bad) g4 c7 e4 b8 e6 b3 (ubz q pos) b4 b7 c1 c2 g8 d6
  .exact uBvB (z:=q) (payR701507 q prices) b6 (uAvb q band) (uAAm q band) _g b9 c0 (give13 q prices) e2 b5 d4 e1 h6 d7 b0 c3 c4 c5 c6 b1 e0 b2 (ui5 q gFee neg) (ugDOld77 q mv.tn bad) g4 c7 e4 b8 e6 b3 c8 b4 b7 c1 c2 g8 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBvC (z:=q) d7 b0 d2 d8 d9 b1 e0 b2 (ui4 q gFee pos) (ugb q bad) b6 f3 b8 b3 d3 b4 f7 b9 c0 c1 c2
  .exact uBvD (z:=q) d7 b0 d2 d8 d9 b1 b2 (ui5 q gFee neg) (ugb q bad) b5 b6 f4 c7 b8 b3 d3 b4 b9 c0 c1 c2
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBvE (z:=q) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (LF6227 q duo) (LF6228 q duo) (uoP q b.r1) d1 (uiy q b.r0) d1 d7 e2 b0 d2 f2 d8 d9 b1 e0 b2 (ui4 q gFee pos) b5 b6 f3 f4 c7 b8 b3 (ubz q pos) f5 d3 f6 b4 d4 f7 b7 b9 c0 c1 c2 d5 f8 e7 c9 f0 e8 f9 d6 d0 e1 h0 h8 g9 d1 (uhm q ⟨ht,bad⟩)
  .exact uBvF (z:=q) d6 (uAFh q prices) c0 (LF6227 q duo) (LF6246 q duo) (LF6228 q duo) (BF9039 q band) (BF9020 q band) f3 f7 e1 d7 e2 b0 d2 d8 d9 b1 b2 (ui5 q gFee neg) b5 b6 f4 c7 b8 b3 d3 b4 d4 b7 b9 c1 c2 d5 e7 c9 e8 d0 h9 i0 h3 g9 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have f1:=atom17 q failB
   have e2:=atom28 q fine128
   have b0:=udf q b.p15
   have c3:=ue8 q r.r3
   have d2:=udr q b.p10
   have f2:=ug9 q b.p12
   have c4:=ud8 q r.r0
   have c5:=uen q r.r4
   have d8:=ueo q b.p11
   have d9:=ueR q b.p17
   have c6:=ueE q r.r6
   have h7:=uk5 q r.r7
   have b1:=umS q cut
   have e0:=uoQ q mn
   have b2:=uARr q mFee
   have e3:=uft q boost0
   have b5:=uej q band.cc
   have b6:=udW q r.dn
   have g1:=uiY q bound
   have g2:=uid q gm
   have e9:=uiE q gn
   have g5:=ug3 q jn
   have g6:=umJ q ln
   have e5:=uge q lm
   have b3:=udX q b.p9
   have c8:=udY q b.p16
   have f5:=uiN q b.p16
   have d3:=ud3 q b.p8
   have f6:=ujf q b.p13
   have b4:=ueI q band.xx
   have d4:=ueC q b.p14
   have b7:=udh q b.n0
   have b9:=ueh q b.n1
   have c0:=udt q b.n3
   have c1:=give22 q duo
   have c2:=give23 q duo
   have d5:=uAfd q duo
   have f8:=uAwx q duo
   have e7:=uAwz q duo
   have g7:=uCK6 q duo
   have c9:=uAf2 q duo
   have f0:=uAxu q duo
   have e8:=uAxy q duo
   have f9:=uAyr q duo
   have d0:=uAgl q duo
   have d1:=uqG q geo.tr.1
   have h4:=uCEo q band
   have g0:=uCEp q band
   have h5:=uCEq q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBvG (z:=q) (payR852382 q duo) (payR852388 q duo) (atom2 q bad3) (uADr q r.r1) (atom4817 q failB) (LF6227 q duo) (LF6228 q duo) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (u0O q band) (BF9003 q geo.tr.2) (BF9038 q band) (BF9049 q band) (BF9060 q band) (BF9020 q band) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))<=0;dsimp only [q];linarith only [mv.roof.lq]) (ufd q r.ha) (ufe q r.sn) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) d1 (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) f1 e2 b0 c3 d2 f2 c4 c5 d8 d9 c6 h7 b1 e0 b2 (ui4 q gFee pos) e3 b5 b6 g1 g2 e9 g5 g6 e5 b3 (ubz q pos) c8 f5 d3 f6 b4 d4 b7 b9 c0 c1 c2 f8 e7 g7 c9 f0 e8 f9 d0 h4 g0 d1
   .exact uBvH (z:=q) (payR1500019 q failB) (payR1616610 q prices) (payR852382 q duo) (payR852388 q duo) (atom2 q bad3) (uAge q duo) (atom6 q bad6) (LF6227 q duo) (LF6228 q duo) (LF6246 q duo) (atom4817 q failB) (uf5 q r.tn) (atom7 q bad7) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (u0O q band) (BF9039 q band) (BF9057 q band) (BF9055 q band) (BF9020 q band) c0 c6 c8 e2 (uAvk q band) (uCEm q band) g0 (BF8036 q band) (atom3 q bad4) f1 b0 c3 d2 c4 c5 b1 b2 (ui5 q gFee neg) e3 b5 b6 g1 g2 g5 g6 e5 b3 (u6I q neg) d3 b4 d4 b7 b9 c1 c2 d5 e7 g7 c9 f0 e8 d0 h5
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have f1:=atom17 q failB
   have d7:=atom19 q gate.short41b
   have b0:=udf q b.p15
   have c3:=ue8 q r.r3
   have c4:=ud8 q r.r0
   have c5:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=umS q cut
   have b2:=uARr q mFee
   have e3:=uft q boost0
   have b5:=uej q band.cc
   have b6:=udW q r.dn
   have g3:=ulq q jt
   have c7:=udy q r.un
   have e9:=uiE q gn
   have e4:=ufd q r.ha
   have b8:=ueb q band.cap
   have e5:=uge q lm
   have e6:=ufe q r.sn
   have b3:=udX q b.p9
   have c8:=udY q b.p16
   have b4:=ueI q band.xx
   have b7:=udh q b.n0
   have d5:=uAfd q duo
   have c9:=uAf2 q duo
   have d6:=uAge q duo
   have d0:=uAgl q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBvI (z:=q) (atom28 q fine128) b5 (ujr q hoff) (ug5 q rfl) (udt q b.n3) (uAxy q duo) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) f1 d7 b0 c3 c4 c5 c6 b1 b2 (ui4 q gFee pos) (ugM q bad) e3 b6 g3 c7 e9 e4 b8 e5 e6 b3 (ubz q pos) c8 b4 b7 d5 c9 d6 d0
   .exact uBvJ (z:=q) (atom28 q fine128) (uf5 q r.tn) (udt q b.n3) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) f1 d7 b0 c3 c4 c5 c6 b1 b2 (ui5 q gFee neg) (ugM q bad) e3 b5 b6 g3 c7 e9 e4 b8 e5 e6 b3 c8 b4 b7 d5 c9 d6 d0
theorem uDfb {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d -> 0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 128 d C S74 -> 0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using duo
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom11130 q gate.crossEven73x77
 have _g0:=atom12 q gate.cross3
 have _g1:=guard77x9640 q gate.nqFour76
 have _g2:=BF9017 q gate.crossEven75
 have _g3:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have h0:=atom11 q gate.crossFour73
 have d9:=atom13 q gate.crossEven73
 have e6:=atom18 q gate.short63
 have f5:=atom19 q gate.short41b
 have e7:=atom20 q gate.wr72
 have c4:=atom28 q fine128
 have b9:=udf q b.p15
 have c0:=udr q b.p10
 have f1:=ug9 q b.p12
 have b0:=ueo q b.p11
 have f9:=uwd q b.r2
 have b6:=ueR q b.p17
 have c1:=uiy q b.r0
 have g0:=uoP q b.r1
 have f2:=uiz q b.r3
 have b1:=umS q cut
 have b2:=uoQ q mn
 have d2:=uej q band.cc
 have b3:=udW q (le_refl 0)
 have c5:=uf5 q (le_refl 0)
 have c8:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have e0:=ueb q band.cap
 have b5:=udX q b.p9
 have c2:=udY q b.p16
 have e9:=uiN q b.p16
 have d5:=ud3 q b.p8
 have f3:=uhS q b.p13
 have b7:=ueI q band.xx
 have c9:=ueC q b.p14
 have d0:=uuE q rfl
 have b8:=udh q b.n0
 have d6:=ueh q b.n1
 have d7:=udt q b.n3
 have c3:=give12 q _s0
 have d3:=give13 q _s
 have g1:=give40 q _s
 have e3:=give47 q _s
 have d1:=give81 q _s0 rfl (by norm_num [q])
 have g2:=uCJr q _s1
 have d8:=uAf5 q _s
 have e4:=uATx q _s
 have c6:=uAye q _s
 have e5:=uCLx q _s
 have e1:=uCL3 q _s
 have c7:=uAgZ q _s
 have f4:=uml q geo.tr.1
 have e2:=usA q geo.tr.2
 have f6:=uAer q band
 have d4:=uAAm q band
 have e8:=uAet q band
 have f7:=uAvc q band
 have g3:=uvs q geo.tr.1
 have g4:=uAve q band
 have g5:=uCFv q band
 have g6:=uCFw q band
 have f0:=uCFx q band
 have g7:=uCFy q band
 have f8:=uCFz q band
 have g8:=uCF0 q band
 have g9:=uCF1 q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5i (z:=q) f5 c4 b9 c0 b0 b6 b1 b2 (ui4 q gFee pos) (ugS q bad) b3 b4 e0 b5 d5 b8 d7 c3 g1
  .exact uB5j (z:=q) f5 c4 b9 c0 b0 b6 c1 b1 b2 (ui5 q gFee neg) (ugS q bad) b3 b4 e0 b5 c2 b8 d7 c3 g1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5k (z:=q) (payR950017 q gate.ex78x17) b9 f1 b0 d5 (ujf q b.p13) c9 (uqA q b.hz) (guard77x9642 q gate.cross22) (uCEl q band) (BF8004 q geo.tr.2) (row68950 q band) e6 f0 f8 (BF9020 q band) e7 c4 c0 b6 b1 b2 (ui4 q gFee pos) (uf9 q bad) d2 b3 c5 c8 b4 b5 (ubz q pos) e9 b7 b8 d6 c3 d3 e3 c6 e5 e1 c7 g5 g6 d4 e8 f0 g3 e2
  .exact uB5l (z:=q) (payR1646850 q _s) (payR1649030 q _s) (payR1849040 q _s0) (ueb q band.cap) (span128x77 q band) e6 e3 (BF9048 q band) (BF9055 q band) (BF9050 q band) (BF9020 q band) e7 c4 b9 c0 b0 b6 c1 b1 b2 (ui5 q gFee neg) (uf9 q bad) d2 b3 c5 c8 b4 b5 c2 b7 c9 b8 d6 d3 c6 e5 e1 c7 g7 f8 g4 e8 f6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5m (z:=q) (LF6242 q _s0) _g0 b6 c4 c5 _g2 d9 (atom34 q bad) b9 c0 b0 b1 b2 (u1g q mFee pos) (ui4 q gFee pos) b3 c8 b4 b5 (ubz q pos) d5 b7 c9 d0 b8 d7 c3 d1 d8
  .exact uB5n (z:=q) d2 (LF6242 q _s0) _g0 c4 c5 _g2 d9 (atom34 q bad) b9 c0 b0 b6 c1 b1 b2 (uz5 q mFee neg) (ui5 q gFee neg) b3 c8 b4 b5 c2 b7 c9 d0 b8 d7 c3 d1 d8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5o (z:=q) d2 (u0O q band) (u2A q geo.tr.1) e6 e7 c4 b9 c0 f1 b0 f9 b6 c1 g0 b1 b2 (ui4 q gFee pos) (ugA q bad) b3 c5 b4 b5 (ubz q pos) c2 e9 d5 b7 b8 c3 d3 e3 c6 e5 e1 c7 f7 d4 f4 e2
  .exact uB5p (z:=q) (payR1646850 q _s) (BF9020 q band) (BF9048 q band) (u0O q band) e6 e7 c4 b9 c0 b0 b6 c1 b1 b2 (ui5 q gFee neg) (ugA q bad) d2 b3 c5 b4 b5 c2 b7 c9 b8 c3 d3 e3 c6 e5 e1 c7 f7 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5q (z:=q) (payR1849040 q _s0) (give12 q _s0) (payR700290 q _s) (payR950001 q gate.ex78x1) c1 c2 e9 e3 _g1 _g (u0O q band) e2 (u2A q geo.tr.1) (uAvb q band) e8 d8 d4 _g0 b6 b8 d6 e1 d9 c5 d2 c4 (BF8039 q band) _g3 b9 c0 b0 b1 b2 (u1g q mFee pos) (ui4 q gFee pos) (ugL q bad) b3 c8 b4 e0 b5 (ubz q pos) d5 b7 d0 d3 d1 c6 e5 c7
  .exact uB5r (z:=q) (payR700290 q _s) c9 e3 _g1 _g (u0O q band) (uAvb q band) e8 d8 d4 _g0 b8 d6 e1 d9 c5 d2 c4 (BF8039 q band) _g3 b9 c0 b0 b6 c1 b1 b2 (uz5 q mFee neg) (ui5 q gFee neg) (ugL q bad) b3 c8 b4 e0 b5 c2 b7 d0 d3 d1 c6 e5 c7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5s (z:=q) _g e0 (LF6242 q _s0) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) d9 b9 c0 b0 b1 b2 (u1g q mFee pos) (ui4 q gFee pos) (ugK q bad) b3 c8 b4 b5 (ubz q pos) d5 b7 c9 d0 b8 d7 c3 d1 d8
  .exact uB5t (z:=q) _g d2 e0 (LF6242 q _s0) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) d9 b9 c0 b0 b6 c1 b1 b2 (uz5 q mFee neg) (ui5 q gFee neg) (ugK q bad) b3 c8 b4 b5 c2 b7 c9 d0 b8 d7 c3 d1 d8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5u (z:=q) (LF6242 q _s0) _g d9 b9 c0 b0 b1 b2 (u1g q mFee pos) (ui4 q gFee pos) (ugJ q bad) b3 c8 b4 b5 (ubz q pos) d5 b7 c9 d0 b8 d7 c3 d1 d8
  .exact uB5v (z:=q) (LF6242 q _s0) _g d9 b9 c0 b0 b6 c1 b1 b2 (uz5 q mFee neg) (ui5 q gFee neg) (ugJ q bad) b3 c8 b4 b5 c2 b7 c9 d0 b8 d7 c3 d1 d8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5w (z:=q) d2 c9 f0 e6 e7 c4 b9 c0 f1 b0 f9 b6 c1 g0 b1 b2 (ui4 q gFee pos) (ugC q bad) b3 c5 b4 b5 (ubz q pos) c2 e9 d5 b7 b8 c3 d3 c6 e1 c7 g8 d4 f4 e2
  .exact uB5x (z:=q) d2 c9 f6 e6 e7 c4 b9 c0 b0 b6 c1 b1 b2 (ui5 q gFee neg) (ugC q bad) b3 c5 b4 b5 c2 b7 b8 c3 d3 c6 e1 c7 g9 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5y (z:=q) d9 c4 b0 b6 c1 b1 b2 (u1g q mFee pos) (ui4 q gFee pos) (ugE q bad) b3 b4 b5 (ubz q pos) c2 b7 d0 b8 d6 d1 e4 c6 c7
  .exact uB5z (z:=q) d9 c4 b0 b6 c1 f2 b1 b2 (uz5 q mFee neg) (ui5 q gFee neg) (ugE q bad) b3 b4 b5 c2 f3 b7 d0 b8 d6 d1 e4 c6 c7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtj (z:=q) f5 c4 b9 c0 b0 b6 c1 b1 b2 (ui4 q gFee pos) (ugB q bad) b3 c5 b4 b5 c2 b7 d7 c3 d3 e4
  .exact uBtk (z:=q) f5 c4 b0 b6 c1 f2 b1 b2 (ui5 q gFee neg) (ugB q bad) b3 c5 b4 b5 c2 f3 b7 d7 c3 d3 e4
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB50 (z:=q) c5 (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) b6 e9 f4 e2 d4 e0 c7 (LF5212 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e6 e7 c4 b9 c0 b0 b1 b2 (ui4 q gFee pos) (ulDWide q b.n3 badx23) b3 c8 b4 b5 (ubz q pos) d5 b7 b8 d6 g2 c6
  .exact uB51 (z:=q) (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) c5 d3 d2 (BF9048 q band) e0 c7 (LF5212 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e6 e7 c4 b9 c0 b0 b6 b1 b2 (ui5 q gFee neg) (ulDWide q b.n3 badx23) b3 c8 b4 b5 d5 b7 b8 d6 g2 c6
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB52 (z:=q) b9 c0 c6 (by change q.dt<=0;norm_num[q]) d9 c4 b0 b6 c1 b1 b2 (u1g q mFee pos) (ui4 q gFee pos) (ugj q badL) b3 b4 b5 (ubz q pos) c2 b7 d0 b8 d6 d1 d8 e4 c7
  .exact uB53 (z:=q) (payR1649030 q _s) (payR950010 q gate.ex78x10) _g0 c6 (by change q.dt<=0;norm_num[q]) d9 c4 b0 b6 c1 f2 b1 b2 (uz5 q mFee neg) (ui5 q gFee neg) (ugj q badL) b3 b4 b5 c2 f3 b7 d0 b8 d6 d1 d8 e4 c7
theorem uCYO {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d -> 0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 128 d C S74 -> 0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 128 d C -> 0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=guard77x9640 q gate.nqFour76
 have _g1:=atom11 q gate.crossFour73
 have env:(x 15-2*x 19)<512\/512<(x 15-2*x 19)\/joint<=64:=by
  rcases lt_trichotomy (x 15-2*x 19) 512 with h|h|h
  .exact .inl h
  .exact .inr (.inr ((band.envelope128 rfl).1 h))
  .exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
 have k7:=atom10 q gate.crossFour68
 have e7:=atom19 q gate.short41b
 have l4:=atom20 q gate.wr72
 have d0:=atom28 q fine128
 have f2:=urv q r.r2
 have b0:=udf q b.p15
 have b8:=ue8 q r.r3
 have c4:=udr q b.p10
 have e8:=ug9 q b.p12
 have b9:=ud8 q r.r0
 have c8:=uen q r.r4
 have f9:=ueo q b.p11
 have d1:=ueR q b.p17
 have b5:=ueE q r.r6
 have g8:=uk5 q r.r7
 have b1:=umS q cut
 have b6:=uoQ q mn
 have g9:=ury q ri
 have c0:=uej q band.cc
 have b3:=udW q r.dn
 have g1:=ujr q hoff
 have g2:=uf5 q r.tn
 have h8:=ugu q r.ht
 have e4:=udy q r.un
 have h9:=ujs q r.ixn
 have d2:=ufd q r.ha
 have c5:=ueb q band.cap
 have d3:=ufe q r.sn
 have b2:=udX q b.p9
 have b4:=udY q b.p16
 have e5:=uiN q b.p16
 have c9:=ud3 q b.p8
 have f6:=ujf q b.p13
 have c1:=ueI q band.xx
 have d5:=ueC q b.p14
 have g3:=ug5 q rfl
 have c2:=udh q b.n0
 have c6:=ueh q b.n1
 have b7:=udt q b.n3
 have c3:=give12 q duo
 have c7:=give13 q prices
 have i0:=give47 q prices
 have i1:=uCKl q duo
 have d4:=uATx q prices
 have f7:=uAx1 q duo
 have e6:=uAgF q duo
 have i8:=uAye q prices
 have g4:=uAAu q prices
 have e3:=uAFh q prices
 have i9:=uml q geo.tr.1
 have l3:=uAFF q band
 have j0:=u0O q band
 have j1:=uww q geo.tr.2
 have j2:=uAep q band
 have h0:=uATZ q geo.tr.1
 have j3:=uAvR q band
 have g5:=uCEr q band
 have j4:=uCEs q band
 have j5:=uCEt q band
 have h3:=uCEu q env
 have j6:=uAeq q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBvK (z:=q) (payR701507 q prices) b9 b5 b4 _g0 _g1 c6 b7 c7 d0 (uAgZ q prices) c0 d5 g5 a9 k7 e7 b0 b8 c8 b1 b6 (ui4 q gFee pos) (ugDOld77 q mv.tn bad) h8 e4 d2 c5 d3 b2 (ubz q pos) c1 c2 c3 d4 g4
  .exact uBvL (z:=q) (payR701507 q prices) _g0 _g1 c6 b7 c7 d0 (uAgZ q prices) c0 d5 g5 a9 k7 e7 b0 b8 b9 c8 b5 b1 b6 (ui5 q gFee neg) (ugDOld77 q mv.tn bad) h8 e4 d2 c5 d3 b2 b4 c1 c2 c3 d4 g4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBvM (z:=q) e7 d0 b0 c4 f9 d1 b1 b6 (ui4 q gFee pos) (ugb q bad) b3 g1 g2 c5 b2 c9 g3 c6 b7 c7
  .exact uBvN (z:=q) e7 d0 b0 c4 f9 d1 b5 b1 b6 (ui5 q gFee neg) (ugb q bad) b3 g1 g2 h9 c5 b2 b4 g3 c6 b7 c7
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBvO (z:=q) (boost77x28542 q duo) (boost77x29010 q duo) (LF6037 q duo) j1 h0 (BF9003 q geo.tr.2) (BF9039 q band) (BF9057 q band) (BF9020 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl (LF6172 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d => exact (Or.inr (Or.inl (LF6036 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z => exact (Or.inr (Or.inr (LF6173 q J75 jf75 jp75)))) (u3s q boostT) (uoP q b.r1) (uCL3 q prices) (uiy q b.r0) b4 d5 h3 (BF8004 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF5179j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5180j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5181j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5182j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF5183j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5184j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5185j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF5186j q J75 jf75 jp75),(LF5187j q J75 jf75 jp75)⟩))) e7 l4 d0 f2 b0 c4 e8 f9 d1 b1 b6 (u1g q mFee pos) (ui4 q gFee pos) g9 c0 b3 g1 g2 e4 c5 b2 (ubz q pos) e5 c9 f6 c1 g3 c2 c6 b7 c3 c7 i0 i1 d4 f7 e6 i8 e3 j3 g5 j2 j0 i9 (uhm q ⟨ht,bad⟩)
  .exact uBvP (z:=q) (payR1616610 q prices) (payR1649030 q prices) (boost77x20603 q duo) (boost77x28542 q duo) (boost77x29010 q duo) (u2A q geo.tr.1) (uAvb q band) (LF6037 q duo) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl (LF6172 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d => exact (Or.inr (Or.inl (LF6036 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z => exact (Or.inr (Or.inr (LF6173 q J75 jf75 jp75)))) (u3s q boostT) c9 (uiy q b.r0) (uCL3 q prices) (uCLx q prices) i9 j0 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF5179j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5180j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF5181j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5182j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF5183j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF5184j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5185j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF5186j q J75 jf75 jp75),(LF5187j q J75 jf75 jp75)⟩))) e7 d0 b0 c4 e8 f9 d1 b5 g8 b1 b6 (uz5 q mFee neg) (ui5 q gFee neg) c0 b3 g1 g2 e4 h9 c5 b2 b4 e5 c1 d5 g3 c2 c6 b7 c3 c7 i0 i1 d4 f7 e6 i8 e3 j4 j5 h3 l3 j6 h0 j1 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .obtain ⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have shape:=c128 rfl
    have jetE:JB+2*cash<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
    have gCash:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have mCash:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine128:=band.fine (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have d7:=atom17 q failB
    have d0:=atom28 q fine128
    have f2:=urv q r.r2
    have b0:=udf q b.p15
    have b8:=ue8 q r.r3
    have g7:=uz4 q r.r5
    have e8:=ug9 q b.p12
    have b9:=ud8 q r.r0
    have c8:=uen q r.r4
    have d1:=ueR q b.p17
    have b5:=ueE q r.r6
    have f3:=uApQ q cashmin
    have b1:=umS q cut
    have b6:=uoQ q mn
    have g9:=ury q ri
    have h5:=uApT q jetE
    have f4:=uft q boost0
    have f5:=u3s q boostT
    have k8:=uBUC q cashlo
    have c0:=uej q band.cc
    have b3:=udW q r.dn
    have d8:=uiY q bound
    have d9:=uid q gm
    have e0:=uiE q gn
    have d2:=ufd q r.ha
    have e1:=ug3 q jn
    have e9:=umJ q ln
    have e2:=uge q lm
    have d3:=ufe q r.sn
    have b2:=udX q b.p9
    have b4:=udY q b.p16
    have e5:=uiN q b.p16
    have c9:=ud3 q b.p8
    have f6:=ujf q b.p13
    have c1:=ueI q band.xx
    have d5:=ueC q b.p14
    have c2:=udh q b.n0
    have c6:=ueh q b.n1
    have b7:=udt q b.n3
    have c3:=give12 q duo
    have c7:=give13 q prices
    have l0:=uCKp q jetPay
    have i4:=uCKw q jetPay
    have i5:=uCKx q jetPay
    have i6:=uCK0 q jetPay
    have f7:=uAx1 q duo
    have e6:=uAgF q duo
    have f8:=uAgZ q prices
    have e3:=uAFh q prices
    have d6:=uqG q geo.tr.1
    have f0:=uAvS q band
    have g6:=uAer q band
    have f1:=uAvT q shape
    have k1:=uCEz q band
    have k2:=uCE0 q band
    have k3:=uCE1 q
    have k4:=uCE2 q shape
    have k5:=uCE3 q band
    have k6:=uCE4 q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact uBvU (z:=q) (payR1500019 q failB) (boost77x155479 q jetPay) (payR1602243 q jetPay) (payR1616610 q prices) (boost77x20603 q duo) (payR2323120 q jetPay) (boost77x29010 q duo) (payR701685 q prices) (payR802277 q jetPay) (payR802310 q jetPay) (boost77x20608 q duo) (boost77x20613 q jetPay) (boost77x20615 q jetPay) (boost77x28542 q duo) (boost77x29018 q jetPay) (boost77x29112 q jetPay) (boost77x161408 q duo) (boost77x161494 q duo) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8010 q band) (BF8037 q band) (LF6175i q jetPay) (LF6037 q duo) (atom4817 q failB) (atom4818 q bad8) d6 (uATZ q geo.tr.1) (uCEu q env) (BF9003 q geo.tr.2) (BF9058 q band) (BF9039 q band) (LF5222 q jetPay) (LF5223 q jetPay) (udr q b.p10) d6 (uATZ q geo.tr.1) (BF8004 q geo.tr.2) (BF8048 q band) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) d7 f2 b0 b8 g7 e8 b9 c8 d1 f3 b1 b6 (u1g q mFee pos) (ui4 q gFee pos) g9 h5 f4 f5 (uAZp q mCash pos) (uAZq q gCash pos) c0 b3 d8 d9 e0 d2 e1 e9 e2 d3 b2 (ubz q pos) e5 c9 f6 c1 d5 c2 c6 b7 c3 c7 l0 i4 i5 i6 f7 e6 f8 e3 k1 k2 f0 g6 k3 d6 k4
    .exact uBvV (z:=q) (uk5 q r.r7) (payR1500019 q failB) (payR1616610 q prices) (payR2100027 q failB) (payR2316790 q duo) (payR2316791 q jetPay) (payR2323120 q jetPay) (payR701685 q prices) (payR802277 q jetPay) d1 e5 (uhS q b.p13) (boost77x20603 q duo) (boost77x20608 q duo) (boost77x20613 q jetPay) (boost77x20615 q jetPay) (boost77x28542 q duo) (boost77x29018 q jetPay) (boost77x29112 q jetPay) (boost77x155479 q jetPay) (boost77x160714 q jetPay) (uAAn q geo.tr.2) (u2A q geo.tr.1) (uAeu q geo.tr.1) (uAve q band) (BF8010 q band) (BF8020 q mv.roof.sh) (BF9039 q band) (atom4817 q failB) (atom4818 q bad8) (udr q b.p10) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (LF6037 q duo) (LF6175i q jetPay) (uf5 q r.tn) c6 c9 (LF5223 q jetPay) (LF5222 q jetPay) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) b7 (uATx q prices) (uCEu q env) f0 (BF8048 q band) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) d7 d0 b0 b8 b9 c8 b5 f3 b1 b6 (uz5 q mFee neg) (ui5 q gFee neg) h5 f4 f5 k8 (uBUD q mCash neg) (uApU q gCash neg) c0 b3 d8 d9 e0 d2 e1 e2 d3 b2 b4 c1 c2 c3 c7 i4 i5 i6 f7 e6 f8 e3 k5 k6 f1
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have shape:=c128 rfl
    have jetD:JB+cash<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    have gCash:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have mCash:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have fine128:=band.fine (by decide)
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have d7:=atom17 q failB
    have d0:=atom28 q fine128
    have f2:=urv q r.r2
    have b0:=udf q b.p15
    have b8:=ue8 q r.r3
    have c4:=udr q b.p10
    have g7:=uz4 q r.r5
    have e8:=ug9 q b.p12
    have b9:=ud8 q r.r0
    have c8:=uen q r.r4
    have d1:=ueR q b.p17
    have b5:=ueE q r.r6
    have g8:=uk5 q r.r7
    have f3:=uApQ q cashmin
    have b1:=umS q cut
    have b6:=uoQ q mn
    have h4:=uApS q jetD
    have f5:=u3s q boostT
    have c0:=uej q band.cc
    have b3:=udW q r.dn
    have d8:=uiY q bound
    have d9:=uid q gm
    have e0:=uiE q gn
    have d2:=ufd q r.ha
    have e1:=ug3 q jn
    have e9:=umJ q ln
    have e2:=uge q lm
    have d3:=ufe q r.sn
    have b2:=udX q b.p9
    have b4:=udY q b.p16
    have e5:=uiN q b.p16
    have c9:=ud3 q b.p8
    have f6:=ujf q b.p13
    have c1:=ueI q band.xx
    have d5:=ueC q b.p14
    have b7:=udt q b.n3
    have c3:=give12 q duo
    have i2:=uCKm q jetPay
    have k9:=uCKo q jetPay
    have i7:=uCK4 q jetPay
    have d4:=uATx q prices
    have e3:=uAFh q prices
    have d6:=uqG q geo.tr.1
    have j7:=uCEv q band
    have j8:=uCEw q band
    have f0:=uAvS q band
    have g6:=uAer q band
    have f1:=uAvT q shape
    have j9:=uCEx q band
    have k0:=uCEy q band
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact uBvS (z:=q) (payR1500019 q failB) (payR1616610 q prices) (payR805184 q jetPay) (payR805195 q jetPay) (payR806592 q jetPay) (payR806597 q jetPay) (boost77x20608 q duo) (boost77x28542 q duo) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8037 q band) (uft q boost0) (LF6036i q jetPay) (LF6037 q duo) (atom4817 q failB) (atom4818 q bad8) (LF6038i q jetPay) (uml q geo.tr.1) d6 (uATZ q geo.tr.1) (uCEu q env) (BF9003 q geo.tr.2) (BF9039 q band) (BF9020 q band) (udh q b.n0) (ueh q b.n1) (LF5183 q jetPay) (LF5185 q jetPay) (LF5188 q jetPay) (give13 q prices) (uf5 q r.tn) d4 (LF5184 q jetPay) b5 d6 (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) d7 d0 f2 b0 b8 c4 g7 e8 b9 c8 d1 g8 f3 b1 b6 (u1g q mFee pos) (ui4 q gFee pos) h4 f5 (uAZp q mCash pos) (uAZq q gCash pos) c0 b3 d8 d9 e0 d2 e1 e9 e2 d3 b2 (ubz q pos) b4 e5 c9 f6 c1 d5 b7 c3 i2 k9 i7 e3 j7 j8 f0 g6 d6 f1
    .exact uBvT (z:=q) (payR1500019 q failB) (payR1602241 q duo) (payR1616610 q prices) (uBUC q cashlo) (ud3 q b.p8) (payR805184 q jetPay) (payR805195 q jetPay) (payR806592 q jetPay) d1 (uiz q b.r3) b6 (uft q boost0) (uhS q b.p13) (boost77x20598 q jetPay) (boost77x20599 q jetPay) (boost77x20608 q duo) (boost77x28542 q duo) (boost77x151234 q duo) (boost77x152936 q duo) (boost77x153243 q duo) (boost77x153823 q duo) (boost77x157390 q duo) (boost77x161408 q duo) (boost77x161494 q duo) (u0O q band) (uAAn q geo.tr.2) f1 (uAvb q band) (uAAm q band) (uAeu q geo.tr.1) (BF8010 q band) (BF8011 q band) (BF8048 q band) (BF9039 q band) (BF9057 q band) (atom4817 q failB) (atom4818 q bad8) (LF6036i q jetPay) (LF6037 q duo) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (uf5 q r.tn) (LF6038i q jetPay) (atom4819 q bad9) c4 (udh q b.n0) (ueh q b.n1) (LF5183 q jetPay) (LF5185 q jetPay) (uCEu q env) (BF8036 q band) (atom0 q bad5) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) d7 d0 b0 b8 b9 c8 b5 f3 b1 (uz5 q mFee neg) (ui5 q gFee neg) h4 f5 c0 b3 d8 d9 e0 d2 e1 e2 d3 b2 b4 c1 d5 b7 c3 i2 i7 d4 e3 j9 k0
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have d7:=atom17 q failB
    have b0:=udf q b.p15
    have b8:=ue8 q r.r3
    have c4:=udr q b.p10
    have b9:=ud8 q r.r0
    have b5:=ueE q r.r6
    have b1:=umS q cut
    have c0:=uej q band.cc
    have b3:=udW q r.dn
    have d8:=uiY q bound
    have d9:=uid q gm
    have e1:=ug3 q jn
    have c5:=ueb q band.cap
    have e9:=umJ q ln
    have b2:=udX q b.p9
    have b4:=udY q b.p16
    have c9:=ud3 q b.p8
    have c1:=ueI q band.xx
    have c2:=udh q b.n0
    have c6:=ueh q b.n1
    have c7:=give13 q prices
    have i3:=uCKr q jetPay
    have l1:=uCLL q jetPay
    have l2:=uCLP q jetPay
    have d4:=uATx q prices
    have e6:=uAgF q duo
    have g4:=uAAu q prices
    have f8:=uAgZ q prices
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact uBvW (z:=q) (uz4 q r.r5) (ug9 q b.p12) (uen q r.r4) (atom28 q fine128) b3 (uiN q b.p16) (ujf q b.p13) (give12 q duo) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom7 q bad7) jf75 (LF5225 q jetPay) b5 (ufd q r.ha) (ufe q r.sn) b4 (uqG q geo.tr.1) (atom6 q bad6) d7 b0 b8 c4 b9 b1 (ui4 q gFee pos) c0 d8 d9 e1 c5 e9 b2 c9 c1 c2 c6 c7 i3 l2 d4 g4 f8
    .exact uBvX (z:=q) (payR1646850 q prices) (uz4 q r.r5) (ug9 q b.p12) b1 (uiN q b.p16) (ujf q b.p13) (give12 q duo) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (uml q geo.tr.1) (uen q r.r4) (atom28 q fine128) c5 (ueC q b.p14) (udt q b.n3) (uAx1 q duo) (uAFh q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (atom2 q bad3) (atom7 q bad7) jf75 (LF5225 q jetPay) (atom3 q bad4) (atom6 q bad6) d7 b0 b8 c4 b9 b5 (uz5 q mFee neg) (ui5 q gFee neg) c0 b3 d8 d9 e1 e9 b2 b4 c9 c1 c2 c6 c7 i3 l1 d4 e6 f8
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have d7:=atom17 q failB
   have e7:=atom19 q gate.short41b
   have d0:=atom28 q fine128
   have b0:=udf q b.p15
   have b8:=ue8 q r.r3
   have c4:=udr q b.p10
   have b9:=ud8 q r.r0
   have c8:=uen q r.r4
   have b5:=ueE q r.r6
   have b1:=umS q cut
   have b6:=uoQ q mn
   have h6:=unh q r.bn
   have f4:=uft q boost0
   have b3:=udW q r.dn
   have h7:=ulq q jt
   have e4:=udy q r.un
   have e0:=uiE q gn
   have d2:=ufd q r.ha
   have c5:=ueb q band.cap
   have e2:=uge q lm
   have d3:=ufe q r.sn
   have b2:=udX q b.p9
   have b4:=udY q b.p16
   have c2:=udh q b.n0
   have b7:=udt q b.n3
   have c3:=give12 q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBvQ (z:=q) d7 e7 d0 b0 b8 c4 b9 c8 b5 b1 b6 (ui4 q gFee pos) (ugM q bad) h6 f4 b3 h7 e4 e0 c5 e2 b2 b4 c2 b7 c3
   .exact uBvR (z:=q) d7 e7 d0 b0 b8 b9 c8 b5 b1 b6 (ui5 q gFee neg) (ugM q bad) h6 f4 b3 h7 e4 e0 d2 c5 e2 d3 b2 b4 c2 b7 c3
theorem uDfc {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d -> 0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 128 d C S74 -> 0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using duo
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom12 q gate.cross3
 have _g0:=atom11130 q gate.crossEven73x77
 have _g1:=BF9017 q gate.crossEven75
 have _g2:=BF18176 q gate.crossEven75x77
 have _g3:=guard77x9640 q gate.nqFour76
 have _g4:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a9:=atom9 q gate.crossPlus73
 have g2:=atom10 q gate.crossFour68
 have g3:=atom11 q gate.crossFour73
 have d9:=atom13 q gate.crossEven73
 have e6:=atom18 q gate.short63
 have f4:=atom19 q gate.short41b
 have e8:=atom20 q gate.wr72
 have c5:=atom28 q fine128
 have c2:=udf q b.p15
 have c0:=udr q b.p10
 have e3:=ug9 q b.p12
 have b6:=ueo q b.p11
 have f6:=uwd q b.r2
 have b7:=ueR q b.p17
 have c3:=uiy q b.r0
 have e9:=uoP q b.r1
 have f0:=uiz q b.r3
 have b0:=umS q cut
 have b1:=uoQ q mn
 have d8:=uej q band.cc
 have b2:=udW q (le_refl 0)
 have c7:=uf5 q (le_refl 0)
 have c8:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have c9:=ueb q band.cap
 have b4:=udX q b.p9
 have c1:=udY q b.p16
 have e2:=uiN q b.p16
 have d4:=ud3 q b.p8
 have f1:=uhS q b.p13
 have b8:=ueI q band.xx
 have d5:=ueC q b.p14
 have e4:=uuE q rfl
 have c6:=ug5 q rfl
 have f7:=uqA q b.hz
 have b5:=udh q b.n0
 have d6:=ueh q b.n1
 have d1:=udt q b.n3
 have c4:=give18 q _s0
 have f8:=give40 q _s
 have f2:=give47 q _s
 have e5:=uCI0 q _s0 rfl (by norm_num [q])
 have d2:=uCJZ q _s0 rfl
 have d0:=uCJo q _s0 rfl
 have f9:=uCJt q _s1 rfl
 have b9:=uATt q _s0
 have d7:=uAf5 q _s
 have f3:=uAAu q _s
 have e7:=uqG q geo.tr.1
 have f5:=uws q geo.tr.1
 have e0:=usA q geo.tr.2
 have d3:=uAAm q band
 have g0:=uAvg q band
 have g1:=uCF2 q band
 have e1:=uCF3 q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB54 (z:=q) f4 c5 c2 c0 b6 b7 b0 b1 (ui4 q gFee pos) (ugS q bad) b2 b3 c9 b4 d4 b5 d1 c4 f8
  .exact uB55 (z:=q) f4 c5 c2 c0 b6 b7 c3 b0 b1 (ui5 q gFee neg) (ugS q bad) b2 b3 c9 b4 c1 b5 d1 c4 f8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB56 (z:=q) (u0O q band) e6 c7 d4 (BF9018 q band) (BF9020 q band) a9 e8 c5 c0 e3 b6 b7 c3 e9 b0 b1 (ui4 q gFee pos) (uf9 q bad) d8 b2 c8 b3 b4 (ubz q pos) c1 e2 b8 c6 b5 d6 c4 f2 d2 d0 b9 g0 d3 f5 e0
  .exact uB57 (z:=q) (u0O q band) (uAAn q geo.tr.2) e0 (u2A q geo.tr.1) (uCEm q band) e6 c7 d5 (uAye q _s) e2 e3 e9 f1 f0 e7 f5 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9048 q band) (BF9038 q band) (BF9049 q band) (BF9018 q band) (BF9020 q band) a9 e8 c5 c2 c0 b6 b7 c3 b0 b1 (ui5 q gFee neg) (uf9 q bad) d8 b2 c8 b3 b4 c1 b8 c6 b5 d6 c4 f2 d2 d0 b9 g1 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB58 (z:=q) _g (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6105 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) d9 (atom34 q bad) c2 c0 b6 b0 b1 (ui4 q gFee pos) b2 c8 b3 c9 b4 (ubz q pos) d4 b8 d5 b5 d1 c4 d7
  .exact uB59 (z:=q) _g (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6105 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) d9 (atom34 q bad) c2 c0 b6 b7 c3 b0 b1 (ui5 q gFee neg) b2 c8 b3 c9 b4 c1 b8 d5 b5 d1 c4 d7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6A (z:=q) a9 e6 c5 c2 c0 e3 b6 f6 b7 c3 e9 b0 b1 (ui4 q gFee pos) (ugA q bad) b2 c7 b3 b4 (ubz q pos) c1 e2 d4 b8 c6 b5 c4 f2 d2 d0 b9 e1 d3 e7 e0
  .exact uB6B (z:=q) a9 e6 c5 c2 c0 b6 b7 c3 b0 b1 (ui5 q gFee neg) (ugA q bad) d8 b2 c7 b3 b4 c1 b8 d5 c6 b5 c4 f2 d2 d0 b9 e1 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6C (z:=q) (payR1400016 q gate.crossRear9) (payR700290 q _s) (payR950001 q gate.ex78x1) e3 c3 c1 e2 (ujf q b.p13) (give13 q _s) _g3 _g0 (u0O q band) e0 (u2A q geo.tr.1) (uAvb q band) (uAet q band) (uAve q band) d3 _g c5 d6 (uAye q _s) d8 d5 c6 d0 b7 e1 _g4 d9 c2 c0 b6 b0 b1 (ui4 q gFee pos) (ugL q bad) b2 c8 b3 b4 (ubz q pos) d4 b8 e4 b5 c4 e5 d2 b9
  .exact uB6D (z:=q) (payR1400016 q gate.crossRear9) (payR700290 q _s) (payR950001 q gate.ex78x1) _g3 _g0 (uCEl q band) (uAve q band) d3 _g c5 d6 (uAye q _s) d8 d5 c6 d0 e1 _g4 d9 c2 c0 b6 b7 c3 b0 b1 (ui5 q gFee neg) (ugL q bad) b2 c8 b3 b4 c1 b8 e4 b5 c4 e5 d2 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6E (z:=q) (payR700290 q _s) (payR950000 q gate.ex78x0) c3 d8 c1 c6 d6 d0 (uCL3 q _s) _g0 _g b7 c7 _g1 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6105 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) (LF5213 q _s) c5 b9 (BF8034 q band) d9 c2 c0 b6 b0 b1 (ui4 q gFee pos) (ugK q bad) b2 c8 b3 c9 b4 (ubz q pos) d4 b8 d5 b5 d1 c4 d7
  .exact uB6F (z:=q) _g c7 d4 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6105 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) (LF5213 q _s) c5 b9 (BF8034 q band) d9 c2 c0 b6 b7 c3 b0 b1 (ui5 q gFee neg) (ugK q bad) b2 c8 b3 c9 b4 c1 b8 d5 b5 d1 c4 d7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6G (z:=q) (payR700290 q _s) (payR950004 q gate.ex78x4) b7 e2 _g0 e0 (u2A q geo.tr.1) _g2 _g c7 b9 _g1 d9 c2 c0 b6 b0 b1 (ui4 q gFee pos) (ugJ q bad) b2 c8 b3 c9 b4 (ubz q pos) d4 b8 d5 b5 d1 c4 d7
  .exact uB6H (z:=q) (payR700290 q _s) (payR950000 q gate.ex78x0) (payR950004 q gate.ex78x4) c5 d8 _g0 (uCEl q band) _g2 _g c7 b9 _g1 d9 c2 c0 b6 b7 c3 b0 b1 (ui5 q gFee neg) (ugJ q bad) b2 c8 b3 c9 b4 c1 b8 d5 b5 d1 c4 d7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6I (z:=q) a9 e6 e8 c5 c2 c0 e3 b6 f6 b7 c3 e9 b0 b1 (ui4 q gFee pos) (ugC q bad) b2 c7 b3 b4 (ubz q pos) c1 e2 d4 b8 c6 b5 c4 d2 d0 b9 e1 d3 e7 e0
  .exact uB6J (z:=q) a9 e6 e8 c5 c2 c0 b6 b7 c3 b0 b1 (ui5 q gFee neg) (ugC q bad) d8 b2 c7 b3 b4 c1 b8 d5 c6 b5 c4 d2 d0 b9 e1 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6K (z:=q) c9 c6 d0 d7 (uATx q _s) d9 c5 b6 b7 c3 b0 b1 (ui4 q gFee pos) (ugE q bad) b2 b3 b4 (ubz q pos) c1 b8 e4 b5 d1 e5 d2 b9 f3
  .exact uB6L (z:=q) b6 c3 c9 c6 d0 (uATx q _s) d9 c5 b7 f0 b0 b1 (ui5 q gFee neg) (ugE q bad) b2 b3 b4 c1 f1 b8 e4 b5 d1 e5 d2 b9 d7 f3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtm (z:=q) c2 c0 c7 b4 (uATx q _s) g2 f4 c5 b6 b7 c3 b0 b1 (ui4 q gFee pos) (ugB q bad) b2 b3 (ubz q pos) c1 b8 c6 f7 b5 d6 d1 d2 b9
  .exact uBtn (z:=q) c7 b4 (uATx q _s) g2 f4 c5 b6 b7 c3 f0 b0 b1 (ui5 q gFee neg) (ugB q bad) b2 b3 c1 f1 b8 c6 f7 b5 d6 d1 d2 b9
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB6M (z:=q) c7 (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) e3 e2 (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) b7 e7 d3 e6 c5 b9 (uAye q _s) (LF5212 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 e8 c2 c0 b6 b0 b1 (ui4 q gFee pos) (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) b2 c8 b3 c9 b4 (ubz q pos) d4 b8 c6 b5 d6 d0 f9
  .exact uB6N (z:=q) (atom4822 q badx23) (atom4823 q badx6) (atom4824 q bad75) c7 c4 d8 (BF9048 q band) e6 c5 b9 (uAye q _s) (LF5212 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 e8 c2 c0 b6 b7 b0 b1 (ui5 q gFee neg) (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) b2 c8 b3 c9 b4 d4 b8 c6 b5 d6 d0 f9
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB6O (z:=q) c9 d9 c5 b6 b7 c3 b0 b1 (ui4 q gFee pos) (ugj q badL) b2 c8 b3 b4 (ubz q pos) c1 b8 e4 b5 d6 e5 b9 d7
  .exact uB6P (z:=q) _g c9 (uATx q _s) (uAye q _s) (uAgZ q _s) d9 c5 b7 f0 b0 b1 (ui5 q gFee neg) (ugj q badL) b2 c8 b3 b4 c1 f1 b8 e4 b5 d6 e5 b9 d7 f3
theorem uCYP {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 128 d -> 0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 128 d C S74 -> 0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 128 d C -> 0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=guard77x9640 q gate.nqFour76
 have _g0:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
 have h0:=atom10 q gate.crossFour68
 have c9:=atom19 q gate.short41b
 have f0:=atom28 q fine128
 have b0:=udf q b.p15
 have c3:=ue8 q r.r3
 have c7:=udr q b.p10
 have f1:=ug9 q b.p12
 have c4:=ud8 q r.r0
 have c5:=uen q r.r4
 have e2:=ueo q b.p11
 have e3:=ueR q b.p17
 have b8:=ueE q r.r6
 have h4:=uk5 q r.r7
 have b1:=umS q cut
 have b2:=uoQ q mn
 have c8:=uej q band.cc
 have b9:=udW q r.dn
 have f4:=ujr q hoff
 have e4:=uf5 q r.tn
 have f6:=ugu q r.ht
 have c1:=udy q r.un
 have f8:=ujs q r.ixn
 have d3:=ufd q r.ha
 have b6:=ueb q band.cap
 have d5:=ufe q r.sn
 have b3:=udX q b.p9
 have b7:=udY q b.p16
 have g0:=uiN q b.p16
 have d0:=ud3 q b.p8
 have h5:=ujf q b.p13
 have b4:=ueI q band.xx
 have e8:=ueC q b.p14
 have e5:=ug5 q rfl
 have c0:=udh q b.n0
 have c2:=ueh q b.n1
 have d1:=udt q b.n3
 have c6:=give18 q duo
 have d6:=give33 q duo
 have d7:=uAxN q duo
 have d8:=uAxU q duo
 have b5:=uATt q duo
 have d9:=uAyK q duo
 have g1:=uAAu q prices
 have e1:=uAFh q prices
 have e9:=uml q geo.tr.1
 have h6:=uAFF q band
 have g2:=u0O q band
 have h7:=u4T q geo.tr.1
 have h8:=uww q geo.tr.2
 have g3:=uAep q band
 have g4:=uAvR q band
 have g5:=uAeq q band
 have g6:=uAvU q band
 have e6:=uCE5 q band
 have g7:=uCE6 q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBvY (z:=q) (payR701507 q prices) c4 b8 b7 e5 (uCJo q duo rfl) _g _g0 c2 d1 (give13 q prices) (uATx q prices) c8 e8 e6 a9 h0 c9 f0 b0 c3 c5 b1 b2 (ui4 q gFee pos) (ugDOld77 q mv.tn bad) f6 c1 d3 b6 d5 b3 (ubz q pos) b4 c0 b5 g1
  .exact uBvZ (z:=q) (payR701507 q prices) e5 (uCJo q duo rfl) _g _g0 c2 d1 (give13 q prices) (uATx q prices) c8 e8 e6 a9 h0 c9 f0 b0 c3 c4 c5 b8 b1 b2 (ui5 q gFee neg) (ugDOld77 q mv.tn bad) f6 c1 d3 b6 d5 b3 b7 b4 c0 b5 g1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBva (z:=q) c9 b0 c7 e2 e3 b1 b2 (ui4 q gFee pos) (ugb q bad) b9 e4 c1 b6 b3 d0 b4 c2 d1 b5
  .exact uBvb (z:=q) c9 b0 c7 e2 e3 b8 b1 b2 (ui5 q gFee neg) (ugb q bad) b9 e4 c1 f8 b6 b3 b7 b4 c2 d1 b5
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBvc (z:=q) (payR1616610 q prices) c0 (uqA q b.hz) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (uCJo q duo rfl) (uiy q b.r0) b7 (uCL3 q prices) (give13 q prices) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) e9 (BF9003 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 jp75),(LF6105 q J75 jf75 jp75)⟩)) c9 f0 b0 c7 f1 e2 e3 b1 b2 (ui4 q gFee pos) c8 b9 f4 e4 c1 b6 b3 (ubz q pos) g0 d0 h5 b4 e5 c2 d1 c6 d6 d7 d8 b5 d9 e1 g6 e6 g3 g2 e9 (uhm q ⟨ht,bad⟩)
  .exact uBvd (z:=q) (payR1616610 q prices) d0 (uqA q b.hz) c0 (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (uCJo q duo rfl) (give47 q prices) (uATx q prices) (uAye q prices) (uCL3 q prices) g0 e9 g2 (BF9038 q band) (BF9039 q band) (BF9020 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 jp75),(LF6105 q J75 jf75 jp75)⟩)) (uiy q b.r0) (give13 q prices) (BF8036 q band) c9 f0 b0 c7 f1 e2 e3 b8 h4 b1 b2 (ui5 q gFee neg) c8 b9 f4 e4 c1 f8 b6 b3 b7 b4 e8 e5 c2 d1 c6 d6 d7 d8 b5 d9 e1 g4 g7 h6 g5 h7 h8 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have e7:=atom17 q failB
   have b0:=udf q b.p15
   have c3:=ue8 q r.r3
   have c7:=udr q b.p10
   have c4:=ud8 q r.r0
   have c5:=uen q r.r4
   have b8:=ueE q r.r6
   have b1:=umS q cut
   have b2:=uoQ q mn
   have d2:=uft q boost0
   have c8:=uej q band.cc
   have b9:=udW q r.dn
   have f2:=uiY q bound
   have f3:=uid q gm
   have f9:=ug3 q jn
   have b6:=ueb q band.cap
   have d4:=uge q lm
   have b3:=udX q b.p9
   have b7:=udY q b.p16
   have d0:=ud3 q b.p8
   have b4:=ueI q band.xx
   have c0:=udh q b.n0
   have c2:=ueh q b.n1
   have c6:=give18 q duo
   have d6:=give33 q duo
   have d7:=uAxN q duo
   have d8:=uAxU q duo
   have b5:=uATt q duo
   have d9:=uAyK q duo
   have e0:=uAyp q duo
   have e1:=uAFh q prices
   have g8:=uCE7 q band
   have g9:=uCE8 q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBve (z:=q) (payR1500019 q failB) (payR1616610 q prices) (uz4 q r.r5) (u3s q boostT) (uiE q gn) (umJ q ln) (ug5 q rfl) (uCJo q duo rfl) (uATx q prices) (atom4817 q failB) (usA q geo.tr.2) (u2A q geo.tr.1) (uCEm q band) (uCEs q band) (uAve q band) (BF8048 q band) (udt q b.n3) (atom2 q bad3) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) c6 (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (ufd q r.ha) (ufe q r.sn) (uqA q b.hz) (atom7 q bad7) b8 b7 (give13 q prices) (ueC q b.p14) (uml q geo.tr.1) (u0O q band) (BF9002 q geo.tr.1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 jp75),(LF6105 q J75 jf75 jp75)⟩)) (uAFF q band) (u0O q band) (uAvR q band) (uCE6 q band) (BF8036 q band) (atom3 q bad4) (atom6 q bad6) e7 b0 c3 c7 c4 c5 b1 b2 (ui4 q gFee pos) d2 c8 b9 f2 f3 f9 d4 b3 (ubz q pos) d0 b4 c0 c2 d6 d7 d8 b5 d9 e0 e1 g8
   .exact uBvf (z:=q) (payR1500019 q failB) (payR1616610 q prices) (give47 q prices) (atom4817 q failB) (udt q b.n3) (atom2 q bad3) (ugu q r.ht) (ufd q r.ha) (ufe q r.sn) c2 (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom7 q bad7) (uqA q b.hz) (ug5 q rfl) (uCJo q duo rfl) (ueC q b.p14) (u0O q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6101 q T75 (by dsimp only [q];linarith only[tc75]) tp75),⟨(LF6102 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6103 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z => exact (Or.inr ⟨(LF6104 q J75 jf75 jp75),(LF6105 q J75 jf75 jp75)⟩)) (give13 q prices) (u0O q band) (uAvR q band) (BF8037 q band) (atom3 q bad4) (atom6 q bad6) e7 b0 c3 c7 c4 c5 b8 b1 b2 (ui5 q gFee neg) d2 c8 b9 f2 f3 f9 b6 d4 b3 b7 d0 b4 c0 c6 d6 d7 d8 b5 d9 e0 e1 g9
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have e7:=atom17 q failB
   have c9:=atom19 q gate.short41b
   have h3:=atom43 q fit.area
   have b0:=udf q b.p15
   have c3:=ue8 q r.r3
   have c4:=ud8 q r.r0
   have c5:=uen q r.r4
   have b8:=ueE q r.r6
   have b1:=umS q cut
   have b2:=uoQ q mn
   have d2:=uft q boost0
   have b9:=udW q r.dn
   have f5:=ulq q jt
   have c1:=udy q r.un
   have f7:=uiE q gn
   have d3:=ufd q r.ha
   have b6:=ueb q band.cap
   have d4:=uge q lm
   have d5:=ufe q r.sn
   have b3:=udX q b.p9
   have b7:=udY q b.p16
   have b4:=ueI q band.xx
   have c0:=udh q b.n0
   have c6:=give18 q duo
   have b5:=uATt q duo
   have e0:=uAyp q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBvg (z:=q) e7 c9 h3 b0 c3 c4 c5 b8 b1 b2 (ui4 q gFee pos) (ugM q bad) d2 b9 f5 c1 f7 d3 b6 d4 d5 b3 b7 b4 c0 c6 b5 e0
   .exact uBvh (z:=q) e7 c9 h3 b0 c3 c4 c5 b8 b1 b2 (ui5 q gFee neg) (ugM q bad) d2 b9 f5 c1 f7 d3 b6 d4 d5 b3 b7 b4 c0 c6 b5 e0
theorem uDfd {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d -> 0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 16 d C S74 -> 0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using duo
 have _g:=atom11 q gate.crossFour73
 have _g0:=atom8 q gate.cross15
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a9:=atom9 q gate.crossPlus73
 have e1:=atom10 q gate.crossFour68
 have e6:=atom11 q gate.crossFour73
 have e2:=atom12 q gate.cross3
 have d5:=atom19 q gate.short41b
 have d6:=atom20 q gate.wr72
 have b0:=udf q b.p15
 have b1:=udr q b.p10
 have b2:=ueo q b.p11
 have b3:=ueR q b.p17
 have b4:=up9 q cut
 have d4:=uuD q mn
 have d7:=uiy q b.r0
 have e3:=uiz q b.r3
 have b5:=uARm q mFee
 have c5:=uej q band.cc
 have b6:=udW q (le_refl 0)
 have c9:=uf5 q (le_refl 0)
 have d0:=ui6 q ht
 have b7:=udy q (le_refl 0)
 have b8:=ueb q band.cap
 have b9:=udX q b.p9
 have d8:=udY q b.p16
 have c4:=ud3 q b.p8
 have e5:=uhS q b.p13
 have c0:=ueI q band.xx
 have d9:=ueC q b.p14
 have c6:=ug5 q rfl
 have c1:=udh q b.n0
 have e0:=ueh q b.n1
 have c7:=udt q b.n3
 have d1:=uCIk q _s
 have c8:=uCKa q _s rfl
 have d2:=uAT0 q _s
 have c2:=uAT2 q _s
 have c3:=uAgq q _s
 have d3:=uAvV q band
 have e4:=uCF4 q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6Q (z:=q) d5 b0 b1 b2 b3 b4 d4 b5 (ujJ q gFee pos) (ugS q bad) c5 b6 c9 d0 b7 b8 b9 c4 c0 c1 c7 d1 d2 c2 c3 d3
  .exact uB6R (z:=q) d5 b0 b1 b2 b3 b4 b5 (ujK q gFee neg) (ugS q bad) c5 b6 c9 d0 b7 b8 b9 c4 c0 d9 c1 c7 d1 d2 c2 c3 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6S (z:=q) (LF6011 q _s) (payR850073 q _s) (payR950017 q gate.ex78x17) a9 d6 b0 b1 b2 b3 b4 b5 (ujJ q gFee pos) (uf9 q bad) c5 b6 d0 b7 b8 b9 c4 c0 c6 c1 e0 c8 c2
  .exact uB6T (z:=q) (LF6011 q _s) (payR850073 q _s) (payR950017 q gate.ex78x17) a9 d6 b0 b1 b2 b3 b4 b5 (ujK q gFee neg) (uf9 q bad) c5 b6 d0 b7 b8 b9 c4 c0 c6 c1 e0 c8 c2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6U (z:=q) e2 (atom34 q bad) b0 b1 b2 b3 b4 b5 (ujJ q gFee pos) c5 b6 c9 b7 b8 b9 c4 c0 c6 c1 c7 c8 c2 c3
  .exact uB6V (z:=q) e2 (atom34 q bad) b0 b1 b2 b3 b4 b5 (ujK q gFee neg) c5 b6 b7 b8 b9 c4 c0 c6 c1 c7 d1 c8 c2 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6W (z:=q) d5 d6 b0 b1 b2 b3 b4 d4 b5 (ujJ q gFee pos) (ugA q bad) c5 b6 c9 d0 b7 b8 b9 c4 c0 c1 c7 d1 d2 c2 c3 e4
  .exact uB6X (z:=q) d5 d6 b0 b1 b2 b3 b4 b5 (ujK q gFee neg) (ugA q bad) c5 b6 c9 d0 b7 b8 b9 c4 c0 d9 c1 c7 d1 d2 c2 c3 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6Y (z:=q) (payR850073 q _s) a9 d6 b0 b1 b2 b3 b4 b5 (ujJ q gFee pos) (ugL q bad) c5 b6 d0 b7 b8 b9 c4 c0 c6 c1 c8 c2 c3
  .exact uB6Z (z:=q) (payR850073 q _s) a9 d6 b0 b1 b2 b3 b4 b5 (ujK q gFee neg) (ugL q bad) c5 b6 d0 b7 b8 b9 c4 c0 c6 c1 c8 c2 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6a (z:=q) e2 b0 b1 b2 b3 b4 b5 (ujJ q gFee pos) (ugK q bad) c5 b6 b7 b8 b9 c4 c0 c6 c1 c7 d1 c8 c2 c3
  .exact uB6b (z:=q) e2 b0 b1 b2 b3 b4 b5 (ujK q gFee neg) (ugK q bad) c5 b6 b7 b8 b9 c4 c0 c6 c1 c7 d1 c8 c2 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6c (z:=q) e1 b0 b1 b2 b3 b4 b5 (ujJ q gFee pos) (ugJ q bad) c5 b6 c9 b7 b8 b9 c4 c0 c6 c1 c7 c8 c2 c3
  .exact uB6d (z:=q) e1 b0 b1 b2 b3 b4 b5 (ujK q gFee neg) (ugJ q bad) c5 b6 c9 b7 b8 b9 c4 c0 c6 c1 c7 c8 c2 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6e (z:=q) d5 b0 b1 b2 b3 b4 d4 b5 (ujJ q gFee pos) (ugC q bad) c5 b6 c9 d0 b7 b8 b9 c4 c0 c1 c7 d1 d2 c2 c3 d3
  .exact uB6f (z:=q) d5 b0 b1 b2 b3 b4 b5 (ujK q gFee neg) (ugC q bad) c5 b6 c9 d0 b7 b8 b9 c4 c0 d9 c1 c7 d1 d2 c2 c3 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6g (z:=q) a9 _g b0 b1 b2 b3 b4 d4 d7 b5 (ujJ q gFee pos) (ugE q bad) b6 c9 b7 b8 b9 d8 c0 c6 c1 c8 c2 c3
  .exact uB6h (z:=q) a9 _g b0 b1 b2 b3 b4 d4 d7 b5 (ujK q gFee neg) (ugE q bad) b6 c9 b7 b8 b9 d8 c0 c6 c1 c8 c2 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBto (z:=q) _g0 (ug9 q b.p12) (uwd q b.r2) d7 (uoP q b.r1) e3 c9 b9 d8 (uiN q b.p16) (uqA q b.hz) c7 d2 (usA q geo.tr.2) (u2A q geo.tr.1) d3 d5 b0 b1 b2 b3 b4 d4 b5 (ujJ q gFee pos) (ugB q bad) b6 d0 b7 b8 (ubz q pos) c4 c0 c1 d1 c2 c3
  .exact uBtp (z:=q) _g0 b0 b1 c5 c9 c4 (uqA q b.hz) c7 d2 d3 d5 b2 b3 b4 d4 d7 e3 b5 (ujK q gFee neg) (ugB q bad) b6 d0 b7 b8 b9 d8 e5 c0 c1 d1 c2 c3
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB6i (z:=q) (payR1400022 q gate.shortK9) (payR950017 q gate.ex78x17) (uqA q b.hz) (uCFW q band) (BF9634 q band) (LF6011 q _s) b3 d5 c5 d1 c3 c9 d2 d3 a9 d6 b0 b1 b2 b4 d4 b5 (ujJ q gFee pos) (uhRWide q b.n3 badx6) b6 d0 b7 b8 b9 (ubz q pos) c4 c0 c6 c1 e0 c8 c2
  .exact uB6j (z:=q) (payR1400022 q gate.shortK9) (payR950017 q gate.ex78x17) (uqA q b.hz) (uCFW q band) (BF9634 q band) (LF6011 q _s) d5 d1 c3 b4 c9 d2 d3 a9 d6 b0 b1 b2 b3 b5 (ujK q gFee neg) (uhRWide q b.n3 badx6) c5 b6 d0 b7 b8 b9 c4 c0 d9 c6 c1 e0 c8 c2
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB6k (z:=q) e1 b0 b1 b2 b3 b4 d4 b5 (ujJ q gFee pos) (umf q badR) b6 b7 b8 b9 c4 c0 c6 c1 c7 c8 d2 c2 c3
  .exact uB6l (z:=q) e1 b0 b1 b2 b3 b4 d4 d7 b5 (ujK q gFee neg) (umf q badR) b6 b7 b8 b9 d8 c0 c6 c1 c7 c8 d2 c2 c3
theorem uCYQ {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d -> 0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 16 d C S74 -> 0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 16 d C -> 0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g2:=atom12 q gate.cross3
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have c6:=atom10 q gate.crossFour68
 have g2:=atom11 q gate.crossFour73
 have d2:=atom19 q gate.short41b
 have f7:=atom35 q fit.volume
 have f8:=atom43 q fit.area
 have b0:=udf q b.p15
 have d3:=ue8 q r.r3
 have c7:=udr q b.p10
 have c2:=ud8 q r.r0
 have c3:=uen q r.r4
 have c8:=ueo q b.p11
 have c9:=ueR q b.p17
 have b1:=up9 q cut
 have c4:=ueE q r.r6
 have b2:=uARm q mFee
 have d4:=unh q r.bn
 have b3:=uej q band.cc
 have b4:=udW q r.dn
 have e9:=ujr q hoff
 have f0:=uf5 q r.tn
 have d6:=ugu q r.ht
 have b5:=udy q r.un
 have e2:=ufd q r.ha
 have b6:=ueb q band.cap
 have e3:=ufe q r.sn
 have c1:=udX q b.p9
 have c5:=udY q b.p16
 have d0:=ud3 q b.p8
 have b7:=ueI q band.xx
 have e4:=ug5 q rfl
 have b9:=udh q b.n0
 have f5:=ueh q b.n1
 have d8:=udt q b.n3
 have d1:=uAw4 q duo
 have d9:=uAw6 q duo
 have b8:=uAT0 q duo
 have c0:=uAT2 q duo
 have e0:=uAgq q duo
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBvi (z:=q) a9 c6 (atom11 q gate.crossFour73) f7 b0 d3 c2 c3 b1 c4 b2 (ujJ q gFee pos) (ugDOld77 q mv.tn bad) b3 b4 d6 b5 b6 c1 c5 b7 b9 b8 e0
  .exact uBvj (z:=q) a9 c6 f7 b0 d3 c2 c3 b1 c4 b2 (ujK q gFee neg) (ugDOld77 q mv.tn bad) b3 b4 d6 b5 e2 b6 e3 c1 c5 b7 b9 b8 e0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBvk (z:=q) e4 (uCKa q duo rfl) a8 d2 b0 c7 c8 c9 b1 b2 (ujJ q gFee pos) (ugb q bad) b3 b4 b5 b6 c1 d0 b7 f5 d8 d1 b8 c0
  .exact uBvl (z:=q) e4 (uCKa q duo rfl) a8 d2 b0 c7 c8 c9 b1 b2 (ujK q gFee neg) (ugb q bad) b3 b4 b5 b6 c1 d0 b7 f5 d8 d1 b8 c0
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBvm (z:=q) (payR851925 q duo) _g2 (LF6198 q duo) d2 b5 b6 a8 (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCKa q duo rfl) (LF5138 q duo) c6 f8 b0 c7 c8 c9 b1 b2 (ujJ q gFee pos) d4 b3 b4 e9 f0 c1 d0 b7 e4 b9 d1 d9 b8 c0 (u18 q ⟨ht,bad⟩)
  .exact uBvn (z:=q) (payR851925 q duo) _g2 (LF6198 q duo) d2 b5 b6 a8 (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCKa q duo rfl) (LF5138 q duo) c6 f8 b0 c7 c8 c9 b1 b2 (ujK q gFee neg) d4 b3 b4 e9 f0 c1 d0 b7 e4 b9 d1 d9 b8 c0 (u18 q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=atom11 q gate.crossFour73
   have _g0:=atom19 q gate.short41b
   have _g1:=atom8 q gate.cross15
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a9:=atom9 q gate.crossPlus73
   have c6:=atom10 q gate.crossFour68
   have e5:=atom17 q failB
   have b0:=udf q b.p15
   have e7:=uADq q r.hb
   have c2:=ud8 q r.r0
   have c3:=uen q r.r4
   have b1:=up9 q cut
   have e1:=uuD q mn
   have c4:=ueE q r.r6
   have b2:=uARm q mFee
   have d5:=uft q boost0
   have b3:=uej q band.cc
   have b4:=udW q r.dn
   have e8:=uid q gm
   have b5:=udy q r.un
   have f3:=ujs q r.ixn
   have e2:=ufd q r.ha
   have f4:=ug3 q jn
   have b6:=ueb q band.cap
   have d7:=uge q lm
   have e3:=ufe q r.sn
   have c5:=udY q b.p16
   have b7:=ueI q band.xx
   have b9:=udh q b.n0
   have d1:=uAw4 q duo
   have d9:=uAw6 q duo
   have b8:=uAT0 q duo
   have c0:=uAT2 q duo
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBvo (z:=q) (payR851925 q duo) (atom4 q bad2) (ue8 q r.r3) (umJ q ln) (atom4817 q failB) (atom4819 q bad9) (LF6177 q prices) (LF6256 q prices) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (uCFW q band) _g (atom0 q bad5) (LF6198 q duo) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (udr q b.p10) (ueo q b.p11) (ueR q b.p17) _g0 b3 (ugu q r.ht) (udX q b.p9) (ud3 q b.p8) (udt q b.n3) _g1 (uAgq q duo) c2 c4 (ujr q hoff) (uf5 q r.tn) c5 (ug5 q rfl) (LF5138 q duo) (BF8038 q band) (atom5 q bad0) a9 c6 e5 b0 e7 c3 b1 e1 b2 (ujJ q gFee pos) d5 b4 e8 b5 f3 e2 f4 b6 d7 e3 (ubz q pos) b7 b9 d1 d9 b8 c0
   .exact uBvp (z:=q) (payR851925 q duo) (atom4817 q failB) (atom4819 q bad9) (LF6177 q prices) (LF6256 q prices) (uCFW q band) (BF9634 q band) _g (atom0 q bad5) (LF6198 q duo) (ue8 q r.r3) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (udr q b.p10) (ueo q b.p11) (ueR q b.p17) _g0 (ugu q r.ht) (udX q b.p9) (ud3 q b.p8) (ueC q b.p14) (udt q b.n3) _g1 (atom4 q bad2) (uAgq q duo) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (LF5138 q duo) (ujr q hoff) (uf5 q r.tn) (ug5 q rfl) e1 (BF8038 q band) (atom5 q bad0) a9 c6 e5 b0 e7 c2 c3 b1 c4 b2 (ujK q gFee neg) d5 b3 b4 e8 b5 f3 e2 f4 b6 d7 e3 c5 b7 b9 d1 d9 b8 c0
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
   have c6:=atom10 q gate.crossFour68
   have e5:=atom17 q failB
   have d2:=atom19 q gate.short41b
   have b0:=udf q b.p15
   have d3:=ue8 q r.r3
   have c7:=udr q b.p10
   have f9:=uADr q r.r1
   have c2:=ud8 q r.r0
   have c3:=uen q r.r4
   have c8:=ueo q b.p11
   have c9:=ueR q b.p17
   have b1:=up9 q cut
   have e1:=uuD q mn
   have c4:=ueE q r.r6
   have g0:=uk5 q r.r7
   have b2:=uARm q mFee
   have d4:=unh q r.bn
   have d5:=uft q boost0
   have b3:=uej q band.cc
   have b4:=udW q r.dn
   have f1:=ulq q jt
   have d6:=ugu q r.ht
   have b5:=udy q r.un
   have f2:=uiE q gn
   have b6:=ueb q band.cap
   have d7:=uge q lm
   have c1:=udX q b.p9
   have c5:=udY q b.p16
   have d0:=ud3 q b.p8
   have b7:=ueI q band.xx
   have g1:=ueC q b.p14
   have b9:=udh q b.n0
   have d8:=udt q b.n3
   have b8:=uAT0 q duo
   have c0:=uAT2 q duo
   have e0:=uAgq q duo
   have e6:=uAvV q band
   have f6:=uAvW q
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBvq (z:=q) a8 c6 e5 d2 b0 d3 c7 f9 c2 c3 c8 c9 b1 e1 c4 g0 b2 (ujJ q gFee pos) (ugM q bad) d4 d5 b3 b4 f1 d6 b5 f2 b6 d7 c1 c5 d0 b7 b9 d8 b8 c0 e0 e6 f6
   .exact uBvr (z:=q) a8 c6 e5 d2 b0 d3 c7 c2 c3 c8 c9 b1 c4 b2 (ujK q gFee neg) (ugM q bad) d4 d5 b3 b4 f1 d6 b5 f2 b6 d7 c1 c5 d0 b7 g1 b9 d8 b8 c0 e0 e6
theorem uDfe {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d -> 0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 16 d C S74 -> 0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using duo
 have _g:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  .left
   unfold terminalSmall.ut8 at e
   linear_combination e
  .right
   unfold terminalSmall.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have e6:=atom10 q gate.crossFour68
 have g1:=atom11 q gate.crossFour73
 have d8:=atom12 q gate.cross3
 have d9:=atom13 q gate.crossEven73
 have e0:=atom19 q gate.short41b
 have e7:=atom20 q gate.wr72
 have b8:=udf q b.p15
 have b9:=udr q b.p10
 have e8:=ug9 q b.p12
 have b0:=ueo q b.p11
 have e9:=uwd q b.r2
 have b1:=ueR q b.p17
 have b2:=up9 q cut
 have c2:=uuD q mn
 have c5:=uiy q b.r0
 have f0:=uoP q b.r1
 have f1:=uiz q b.r3
 have g0:=uAZn q b.s
 have c9:=uej q band.cc
 have b3:=udW q (le_refl 0)
 have b7:=uf5 q (le_refl 0)
 have c3:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have c0:=ueb q band.cap
 have b5:=udX q b.p9
 have c6:=udY q b.p16
 have f2:=uiN q b.p16
 have d4:=ud3 q b.p8
 have f7:=ujf q b.p13
 have f3:=uhS q b.p13
 have c4:=ueI q band.xx
 have e4:=ueC q b.p14
 have c7:=uuE q rfl
 have e1:=ug5 q rfl
 have b6:=udh q b.n0
 have e5:=ueh q b.n1
 have d1:=udt q b.n3
 have d7:=give15 q _s
 have c8:=give19 q _s
 have c1:=give20 q _s
 have d0:=uATo q _s
 have e2:=uCJC q _s rfl (by norm_num [q])
 have d2:=uCKC q _s
 have d5:=uCKP q _s rfl (by norm_num [q])
 have e3:=uCKS q _s rfl
 have f8:=uCKd q (by simpa only [q,shift76] using spduo) rfl (by norm_num [q])
 have d6:=uAT8 q _s
 have f9:=uwv q shift
 have f4:=uqG q geo.tr.1
 have d3:=uyi q band
 have f5:=u2A q geo.tr.1
 have f6:=uAev q geo.tr.2
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6m (z:=q) (payR1007240 q _s) (payR1600280 q _s) (payR950015 q gate.ex78x15) (BF9053 q band) (uCFW q band) c0 a8 e6 e0 b8 b9 e8 b0 e9 b1 b2 c2 c5 f0 (urw q mFee pos) (ujJ q gFee pos) (ugS q bad) c9 b3 b7 c3 b4 b5 (ubz q pos) c6 d4 f7 e1 b6 d1 c1 e3 d6 d3 f4
  .exact uB6n (z:=q) (payR1007240 q _s) (payR1600280 q _s) (ueI q band.xx) (ueC q b.p14) (payR845028 q _s) (uCFW q band) a8 (BF9053 q band) c0 e6 e0 b8 b9 b0 b1 b2 c2 c5 (urx q mFee neg) (ujK q gFee neg) (ugS q bad) c9 b3 b7 c3 b4 b5 c6 e1 b6 d1 c1 d0 e3 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6o (z:=q) (payR1400003 q gate.short63) (payR1633400 q _s) (payR950017 q gate.ex78x17) c9 b7 d6 (LF5139 q _s) c1 d3 a9 e7 b8 b9 b0 b1 b2 c2 (urw q mFee pos) (ujJ q gFee pos) (uf9 q bad) b3 c3 b4 c0 b5 d4 c4 c7 b6 c8 e2 d2
  .exact uB6p (z:=q) (payR1007240 q _s) (payR1633400 q _s) (atom18 q gate.short63) d7 (BF9053 q band) (uqA q b.hz) d2 (LF5139 q _s) b2 b7 c1 d3 a9 e7 b8 b9 b0 b1 c5 (urx q mFee neg) (ujK q gFee neg) (uf9 q bad) c9 b3 c3 b4 c0 b5 c6 c4 e4 c7 b6 e5 c8 e2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6q (z:=q) b7 c0 c8 (LF5139 q _s) d8 d9 (atom34 q bad) b8 b9 b0 b1 b2 c2 (urw q mFee pos) (ujJ q gFee pos) b3 b4 b5 d4 c4 c7 b6 d1 d7 c1 d0 d5
  .exact uB6r (z:=q) b7 c0 c8 (LF5139 q _s) d8 d9 (atom34 q bad) b8 b9 b0 b1 b2 c5 (urx q mFee neg) (ujK q gFee neg) c9 b3 b4 b5 c6 c4 c7 b6 d1 d7 c1 d0 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6s (z:=q) (payR1007240 q _s) (payR1600280 q _s) (payR1646630 q _s) (payR950008 q gate.ex78x8) (payR950014 q gate.ex78x14) a8 a9 e0 e7 b8 b9 b0 b1 b2 c2 (urw q mFee pos) (ujJ q gFee pos) (ugA q bad) c9 b3 b7 c3 b4 c0 b5 (ubz q pos) d4 c4 e1 b6 c8 c1 e3 d6 d3
  .exact uB6t (z:=q) (payR1646630 q _s) (udt q b.n3) (payR950015 q gate.ex78x15) b7 (BF9053 q band) a8 a9 e0 e7 b8 b9 b0 b1 b2 c2 c5 (urx q mFee neg) (ujK q gFee neg) (ugA q bad) c9 b3 c3 b4 c0 b5 c6 c4 e1 b6 c8 c1 d2 e3 d6 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6u (z:=q) c7 a9 e2 d8 b7 d3 (LF5139 q _s) _g b8 b9 b0 b1 b2 c2 (urw q mFee pos) (ujJ q gFee pos) (ugL q bad) b3 c3 b4 c0 b5 d4 c4 b6 c8 c1 d0 d2
  .exact uB6v (z:=q) e4 c7 a9 e2 d8 b7 d3 (LF5139 q _s) _g b8 b9 b0 b1 b2 c5 (urx q mFee neg) (ujK q gFee neg) (ugL q bad) c9 b3 c3 b4 c0 b5 c6 c4 b6 c8 c1 d0 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6w (z:=q) e5 d2 (uAvV q band) b7 c0 c8 (LF5139 q _s) d8 d9 b8 b9 b0 b1 b2 c2 (urw q mFee pos) (ujJ q gFee pos) (ugK q bad) b3 b4 b5 d4 c4 c7 b6 d1 d7 c1 d0 d5
  .exact uB6x (z:=q) e4 e5 d2 (uAvV q band) b7 c0 c8 (LF5139 q _s) d8 d9 b8 b9 b0 b1 b2 c5 (urx q mFee neg) (ujK q gFee neg) (ugK q bad) c9 b3 b4 b5 c6 c4 c7 b6 d1 d7 c1 d0 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB6y (z:=q) d9 b7 d8 b8 b9 b0 b1 b2 c2 (urw q mFee pos) (ujJ q gFee pos) (ugJ q bad) b3 b4 c0 b5 d4 c4 c7 b6 d1 d7 c1 d0 d5
  .exact uB6z (z:=q) d9 b7 e4 d8 b8 b9 b0 b1 b2 c5 (urx q mFee neg) (ujK q gFee neg) (ugJ q bad) c9 b3 b4 c0 b5 c6 c4 c7 b6 d1 d7 c1 d0 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB60 (z:=q) (payR1007240 q _s) (payR1600280 q _s) (payR1633400 q _s) (payR1646630 q _s) (payR950015 q gate.ex78x15) (BF9053 q band) (uqA q b.hz) (BF9634 q band) c0 (BF8035 q band) a8 e6 e0 b8 b9 e8 b0 e9 b1 b2 c2 c5 f0 (urw q mFee pos) (ujJ q gFee pos) (ugC q bad) c9 b3 b7 c3 b4 b5 (ubz q pos) c6 f2 d4 f7 e1 b6 d1 c1 e3 d6 d3 f4
  .exact uB61 (z:=q) (payR1007240 q _s) (payR1400022 q gate.shortK9) (payR1600280 q _s) (payR1633400 q _s) (payR1646630 q _s) (ueI q band.xx) (ueC q b.p14) (payR845028 q _s) (payR950014 q gate.ex78x14) (payR950015 q gate.ex78x15) (uqA q b.hz) (BF9634 q band) f6 (BF9053 q band) c0 (BF8035 q band) a8 e6 e0 b8 b9 e8 b0 e9 b1 b2 c2 c5 f0 (urx q mFee neg) (ujK q gFee neg) (ugC q bad) c9 b3 b7 c3 b4 b5 c6 f2 d4 f3 e1 b6 d1 c1 d0 e3 d6 f9 d3 f5 f6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB62 (z:=q) d8 c0 c1 (LF5139 q _s) d9 b0 b1 b2 c2 c5 (urw q mFee pos) (ujJ q gFee pos) (ugE q bad) b3 c3 b4 b5 (ubz q pos) c6 c4 c7 b6 c8 d0 e2 d2 d5
  .exact uB63 (z:=q) d8 b0 c5 b7 c0 c1 (LF5139 q _s) _g d9 b1 b2 c2 f1 (urx q mFee neg) (ujK q gFee neg) (ugE q bad) b3 c3 b4 b5 c6 f3 c4 c7 b6 c8 d0 e2 d2 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtq (z:=q) (payR1007240 q _s) (payR1600280 q _s) b8 b9 e8 e9 f0 f1 b7 f2 (uqA q b.hz) c1 f9 (usA q geo.tr.2) f5 (uAvV q band) a8 e0 b0 b1 b2 c2 c5 (urw q mFee pos) (ujJ q gFee pos) (ugB q bad) b3 c3 b4 b5 (ubz q pos) c6 b6 d1 d2 d6
  .exact uBtr (z:=q) (payR1007240 q _s) (payR1600280 q _s) b8 b9 c9 b7 (uqA q b.hz) c1 (uAvV q band) a8 e0 b0 b1 b2 c2 c5 f1 (urx q mFee neg) (ujK q gFee neg) (ugB q bad) b3 c3 b4 b5 c6 f3 b6 d1 d2 d6
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB64 (z:=q) (payR1007240 q _s) (payR1400022 q gate.shortK9) (payR1600280 q _s) (payR1633400 q _s) (payR1650590 q _s) (payR950017 q gate.ex78x17) (BF9011 q band) (BF9634 q band) b1 e0 c9 b7 a8 d6 (LF5139 q _s) (BF8038 q band) a9 e7 b8 b9 b0 b2 c2 (urw q mFee pos) (ujJ q gFee pos) (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) b3 c3 b4 c0 b5 (ubz q pos) d4 c4 c7 b6 e5 c8 f8
  .exact uB65 (z:=q) (payR1007240 q _s) (payR1400022 q gate.shortK9) (payR1600280 q _s) (payR1633400 q _s) (payR1650590 q _s) (payR950017 q gate.ex78x17) (BF9011 q band) (BF9634 q band) (BF9053 q band) c0 d2 a8 d6 (LF6239 q _s) b1 b7 d0 (uhRWide q b.n3 badx6) b2 (LF5139 q _s) (BF8038 q band) a9 e0 e7 b8 b9 b0 c5 (urx q mFee neg) (ujK q gFee neg) g0 (ulDWide q b.n3 badx23) c9 b3 c3 b4 b5 c6 d4 c4 e4 c7 b6 e5 c8 f8
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB66 (z:=q) e6 b1 c0 d1 d0 d2 d9 c5 b7 c6 (BF8047 q band) _g d8 b8 b9 b0 b2 c2 (urw q mFee pos) (ujJ q gFee pos) (umf q badR) b3 c3 b4 b5 (ubz q pos) d4 c4 c7 b6 d7 c8 c1 d5
  .exact uB67 (z:=q) e6 c0 d1 d0 d2 d9 b7 (BF8047 q band) _g d8 b8 b9 b0 b1 b2 c2 c5 (urx q mFee neg) (ujK q gFee neg) (umf q badR) b3 c3 b4 b5 c6 c4 c7 b6 d7 c8 c1 d5
theorem uCYR {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d -> 0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 16 d C S74 -> 0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 16 d C -> 0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=guard77x9640 q gate.nqFour76
 have _g1:=atom11 q gate.crossFour73
 have _g2:=atom9 q gate.crossPlus73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have g3:=atom11 q gate.crossFour73
 have d2:=atom19 q gate.short41b
 have f2:=atom43 q fit.area
 have b0:=udf q b.p15
 have d7:=ue8 q r.r3
 have b6:=udr q b.p10
 have c6:=ud8 q r.r0
 have c7:=uen q r.r4
 have c1:=ueo q b.p11
 have d3:=ueR q b.p17
 have b7:=up9 q cut
 have b8:=uuD q mn
 have b9:=ueE q r.r6
 have c2:=uej q band.cc
 have b1:=udW q r.dn
 have e2:=ujr q hoff
 have f6:=uf5 q r.tn
 have b2:=udy q r.un
 have f3:=ujs q r.ixn
 have e4:=ufd q r.ha
 have b3:=ueb q band.cap
 have e6:=ufe q r.sn
 have b4:=udX q b.p9
 have c0:=udY q b.p16
 have c3:=ud3 q b.p8
 have c4:=ueI q band.xx
 have e1:=ueC q b.p14
 have e7:=ug5 q rfl
 have f8:=uqA q b.hz
 have c5:=udh q b.n0
 have c8:=ueh q b.n1
 have d4:=udt q b.n3
 have e8:=give15 q duo
 have d5:=give19 q duo
 have b5:=give20 q duo
 have c9:=uATo q duo
 have e9:=uAxD q duo
 have f9:=uCLH q duo
 have d0:=uAgI q duo
 have d1:=uAT8 q duo
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBvs (z:=q) (payR1650590 q duo) (uAT8 q duo) (payR950008 q gate.ex78x8) (payR950014 q gate.ex78x14) b9 c0 _g0 d7 c2 (uiY q bound) f3 e4 e6 (LF5139 q duo) _g1 b0 b6 c6 c7 b7 b8 (urw q mFee pos) (ujJ q gFee pos) (ugDOld77 q mv.tn bad) b1 b2 b3 b4 (ubz q pos) c3 c4 c5 c8 d5 b5 c9 f9
  .exact uBvt (z:=q) (payR1400022 q gate.shortK9) (payR1650590 q duo) (uAT8 q duo) (payR950014 q gate.ex78x14) _g0 (LF5139 q duo) _g1 b0 d7 c6 c7 b7 b8 b9 (urx q mFee neg) (ujK q gFee neg) (ugDOld77 q mv.tn bad) b1 b2 e4 b3 e6 b4 c0 c4 c5 c8 d5 b5 c9 f9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBvu (z:=q) a8 d2 b0 b6 c1 d3 b7 b8 (urw q mFee pos) (ujJ q gFee pos) (ugb q bad) b1 e2 b2 b3 b4 c3 c4 e7 c8 d4 e8 b5
  .exact uBvv (z:=q) a8 d2 b0 b6 c1 d3 b9 (urx q mFee neg) (ujK q gFee neg) (ugb q bad) c2 b1 e2 b2 f3 b3 b4 c0 c4 e1 e7 c8 d4 e8 b5
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBvw (z:=q) a8 g3 (atom27 q fit.size) (uuE q rfl) c5 c8 d4 c9 (uCJC q duo rfl (by norm_num [q,ht,hu])) (uCKC q duo) (LF5139 q duo) (LF6256 q prices) (uAvV q band) (unh q r.bn) b2 b3 e8 _g2 (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) d2 f2 b0 b6 c1 d3 b7 b8 (urw q mFee pos) (ujJ q gFee pos) b1 e2 f6 b4 c3 c4 e7 f8 d5 b5 e9 d0 d1 (uhm q ⟨ht,bad⟩)
  .exact uBvx (z:=q) e1 c8 d4 (uCKC q duo) (LF6239 q duo) (LF6256 q prices) _g0 (uAvV q band) b7 b8 (uiy q b.r0) (unh q r.bn) f6 _g2 d1 (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) d2 f2 b0 b6 c1 d3 b9 (urx q mFee neg) (ujK q gFee neg) c2 b1 e2 b2 f3 b3 b4 c0 c4 e7 f8 e8 d5 b5 e9 d0 (u18 q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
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
   have a9:=atom9 q gate.crossPlus73
   have f0:=atom10 q gate.crossFour68
   have f1:=atom17 q failB
   have d2:=atom19 q gate.short41b
   have g0:=atom20 q gate.wr72
   have g4:=atom46 q fit.high
   have b0:=udf q b.p15
   have d7:=ue8 q r.r3
   have b6:=udr q b.p10
   have c6:=ud8 q r.r0
   have c7:=uen q r.r4
   have c1:=ueo q b.p11
   have b7:=up9 q cut
   have b8:=uuD q mn
   have b9:=ueE q r.r6
   have d8:=unh q r.bn
   have d9:=uft q boost0
   have c2:=uej q band.cc
   have b1:=udW q r.dn
   have f4:=uiY q bound
   have f5:=uid q gm
   have g1:=ugu q r.ht
   have b2:=udy q r.un
   have e3:=uiE q gn
   have e4:=ufd q r.ha
   have e0:=ug3 q jn
   have b3:=ueb q band.cap
   have g2:=umJ q ln
   have e5:=uge q lm
   have e6:=ufe q r.sn
   have b4:=udX q b.p9
   have c0:=udY q b.p16
   have c3:=ud3 q b.p8
   have c4:=ueI q band.xx
   have e1:=ueC q b.p14
   have c5:=udh q b.n0
   have c8:=ueh q b.n1
   have d5:=give19 q duo
   have b5:=give20 q duo
   have c9:=uATo q duo
   have e9:=uAxD q duo
   have d0:=uAgI q duo
   have d1:=uAT8 q duo
   have d6:=uyi q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBvy (z:=q) (ueR q b.p17) (payR1400011 q gate.nqFour76) (payR1633400 q duo) (payR1646630 q duo) (payR2460600 q prices) (payR2460601 q duo) (udt q b.n3) (payR700301 q prices) (payR701925 q prices) (payR703601 q prices) (BF9011 q band) f0 c6 c7 d8 c2 b2 b3 a9 (give15 q duo) c9 (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) d2 b5 (atom4 q bad2) d7 g0 d5 (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) d6 (atom5 q bad0) a8 f1 g4 b0 b6 c1 b7 b8 b9 (urw q mFee pos) (ujJ q gFee pos) d9 b1 f4 f5 e4 e0 g2 e6 b4 c0 c3 c4 e1 c5 c8 e9 d0 d1
   .exact uBvz (z:=q) (payR1633400 q duo) (payR1646630 q duo) (payR1650590 q duo) (udt q b.n3) (payR701925 q prices) (payR703601 q prices) (payR950012 q gate.ex78x12) (payR950016 q gate.ex78x16) (BF9011 q band) a8 (ueR q b.p17) e1 (give15 q duo) (LF6166 q prices) (LF6177 q prices) (BF9053 q band) (atom0 q bad5) (atom4 q bad2) (atom5 q bad0) a9 f0 f1 d2 g0 b0 d7 b6 c6 c7 b7 b8 b9 (urx q mFee neg) (ujK q gFee neg) d8 d9 c2 b1 f4 f5 g1 b2 e3 e0 b3 e5 b4 c0 c3 c4 c5 d5 b5 c9 d0 d1 d6
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=guard77x9640 q gate.nqFour76
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have f0:=atom10 q gate.crossFour68
   have f1:=atom17 q failB
   have d2:=atom19 q gate.short41b
   have f2:=atom43 q fit.area
   have b0:=udf q b.p15
   have b6:=udr q b.p10
   have c6:=ud8 q r.r0
   have c7:=uen q r.r4
   have c1:=ueo q b.p11
   have d3:=ueR q b.p17
   have b7:=up9 q cut
   have b8:=uuD q mn
   have b9:=ueE q r.r6
   have d8:=unh q r.bn
   have d9:=uft q boost0
   have c2:=uej q band.cc
   have b1:=udW q r.dn
   have f7:=ulq q jt
   have b2:=udy q r.un
   have e3:=uiE q gn
   have e0:=ug3 q jn
   have b3:=ueb q band.cap
   have e5:=uge q lm
   have b4:=udX q b.p9
   have c0:=udY q b.p16
   have c3:=ud3 q b.p8
   have c5:=udh q b.n0
   have d4:=udt q b.n3
   have b5:=give20 q duo
   have c9:=uATo q duo
   have d0:=uAgI q duo
   have d1:=uAT8 q duo
   have d6:=uyi q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBv0 (z:=q) (payR1646630 q duo) (ugu q r.ht) (payR700301 q prices) (payR701925 q prices) (payR950015 q gate.ex78x15) (LF5140 q prices) (LF6166 q prices) _g (uCFW q band) a8 a9 f0 f1 d2 f2 b0 b6 c6 c7 c1 d3 b7 b8 b9 (urw q mFee pos) (ujJ q gFee pos) (ugM q bad) d8 d9 c2 b1 f7 b2 e3 e0 b3 e5 b4 (ubz q pos) c0 c3 c5 d4 b5 d0 d1 d6
   .exact uBv1 (z:=q) (uuD q mn) (payR1646630 q duo) (ugu q r.ht) (payR700301 q prices) (payR701925 q prices) (payR950015 q gate.ex78x15) (ueI q band.xx) d1 (LF5140 q prices) (LF6166 q prices) (LF6177 q prices) (LF6239 q duo) _g (uCFW q band) (BF9053 q band) f0 f1 d2 f2 b0 b6 c6 c7 c1 d3 b7 b9 (urx q mFee neg) (ujK q gFee neg) (ugM q bad) d8 d9 c2 b1 f7 b2 e3 e0 b3 e5 b4 c0 c3 c5 d4 b5 c9 d0 d6
end ProximityPrize.SubmissionBinaryLower.ucl
