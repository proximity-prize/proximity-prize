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
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x17
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x18
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x19
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x20
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x5
import ProximityPrize.SubmissionBinaryLower.PriceLift85x9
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
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
private theorem shift76 (d:Line53) (g:ℤ): d.total g 0 0 = d.total g 0 (2*0+0):=by norm_num
theorem uDfp {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d -> 0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 512 d C S74 -> 0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have _g4:=atom18 q gate.short63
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
 have e4:=atom10 q gate.crossFour68
 have e5:=atom11 q gate.crossFour73
 have d4:=atom13 q gate.crossEven73
 have e2:=atom19 q gate.short41b
 have d8:=atom20 q gate.wr72
 have d3:=atom30 q fine512
 have c1:=udf q b.p15
 have c2:=udr q b.p10
 have b0:=ueo q b.p11
 have b9:=ueR q b.p17
 have c9:=uiy q b.r0
 have e0:=uiz q b.r3
 have b1:=um3 q cut
 have b2:=un3 q mn
 have c3:=uARx q mFee
 have b3:=udW q (le_refl 0)
 have d1:=uf5 q (le_refl 0)
 have c5:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have c0:=ueb q band.cap
 have b5:=udX q b.p9
 have d0:=udY q b.p16
 have c6:=ud3 q b.p8
 have e1:=uhS q b.p13
 have b8:=ueI q band.xx
 have c4:=ueC q b.p14
 have d5:=ug5 q rfl
 have b6:=udh q b.n0
 have d7:=ueh q b.n1
 have c7:=udt q b.n3
 have e3:=give42 q _s
 have d6:=uCJa q _s0 rfl
 have c8:=uCJc q _s0
 have d2:=uAAq q _s
 have d9:=uAyW q _s
 have b7:=uyu q _s
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdI (z:=q) e2 c1 c2 b0 b9 b1 b2 (ugS q bad) (ujN q gFee pos) b3 b4 c0 b5 c6 c4 b6 c7 e3 b7
  .exact uAdJ (z:=q) e2 c1 c2 b0 b9 c9 b1 b2 (ugS q bad) (ujO q gFee neg) b3 b4 c0 b5 d0 c4 b6 c7 e3 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoV (z:=q) (ug9 q b.p12) b9 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) _g4 d1 (uAFg q _s) (LF6171 q _s0) d7 d3 (BF9046 q band) d8 c1 c2 b0 b1 b2 c3 (uf9 q bad) (ujN q gFee pos) b3 c5 b4 c0 b5 (ubz q pos) c6 b8 c4 b6 c8 b7
  .exact uBoW (z:=q) (payR1648920 q _s) (payR2048481 q _s0) (payR950017 q gate.ex78x17) _g4 d1 (LF6171 q _s0) (uAFg q _s) d7 c9 d3 d0 (BF9046 q band) d8 c1 c2 b0 b9 b1 b2 c3 (uf9 q bad) (ujO q gFee neg) b3 c5 b4 c0 b5 c6 b8 c4 b6 c8 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdK (z:=q) (payR700331 q _s) _g d4 (atom34 q bad) c1 c2 b0 b1 b2 (ujN q gFee pos) b3 c5 b4 c0 b5 (ubz q pos) c6 b8 c4 b6 c7 d2 b7
  .exact uAdL (z:=q) (payR700331 q _s) _g d4 (atom34 q bad) c1 c2 b0 b9 c9 b1 b2 (ujO q gFee neg) b3 c5 b4 c0 b5 d0 b8 c4 b6 c7 d2 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoY (z:=q) (payR1400003 q gate.short63) (payR1648920 q _s) (atom30 q fine512) (uAFg q _s) (BF9046 q band) d8 c1 c2 b0 b1 b2 c3 (ujN q gFee pos) (ugA q bad) b3 d1 b4 c0 b5 (ubz q pos) c6 b8 c4 b6 c8 b7
  .exact uBoZ (z:=q) (uiy q b.r0) (payR1400003 q gate.short63) (payR1648920 q _s) (atom30 q fine512) (udY q b.p16) (uAFg q _s) (BF9046 q band) d8 c1 c2 b0 b9 b1 b2 c3 (ujO q gFee neg) (ugA q bad) b3 d1 b4 c0 b5 c6 b8 c4 b6 c8 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoa (z:=q) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) d3 d1 d7 (uAFg q _s) (LF6171 q _s0) _g1 _g (uCFL q band) _g0 _g3 d4 c1 c2 b0 b9 b1 b2 c3 (ujN q gFee pos) (ugL q bad) b3 c5 b4 c0 b5 c6 b8 c4 b6 c8 b7
  .exact uBob (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) d3 c9 d1 d0 d7 (uAFg q _s) (LF6171 q _s0) _g1 _g (uCFL q band) _g0 _g3 d4 c1 c2 b0 b9 b1 b2 c3 (ujO q gFee neg) (ugL q bad) b3 c5 b4 c0 b5 c6 b8 c4 b6 c8 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdM (z:=q) b9 (uiN q b.p16) _g (usA q geo.tr.2) (u2A q geo.tr.1) (BF18176 q gate.crossEven75x77) _g2 d4 c1 c2 b0 b1 b2 (ujN q gFee pos) (ugK q bad) b3 c5 b4 c0 b5 (ubz q pos) c6 b8 c4 b6 c7 d2 b7
  .exact uAdN (z:=q) (payR700331 q _s) d3 (BF9046 q band) _g2 d4 c1 c2 b0 b9 c9 b1 b2 (ujO q gFee neg) (ugK q bad) b3 c5 b4 c0 b5 d0 b8 c4 b6 c7 d2 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdO (z:=q) (payR700331 q _s) _g d4 c1 c2 b0 b1 b2 (ujN q gFee pos) (ugJ q bad) b3 c5 b4 c0 b5 (ubz q pos) c6 b8 c4 b6 c7 d2 b7
  .exact uAdP (z:=q) (payR700331 q _s) _g _g0 d4 c1 c2 b0 b9 c9 b1 b2 (ujO q gFee neg) (ugJ q bad) b3 c5 b4 c0 b5 d0 b8 c4 b6 c7 d2 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoc (z:=q) d8 c1 c2 b0 b1 b2 c3 (ujN q gFee pos) (ugC q bad) b3 d1 b4 c0 b5 (ubz q pos) c6 b8 c4 b6 c8 b7
  .exact uBod (z:=q) d8 c1 c2 b0 b9 c9 b1 b2 c3 (ujO q gFee neg) (ugC q bad) b3 d1 b4 c0 b5 d0 b8 c4 b6 c8 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBof (z:=q) d3 d2 (uAFg q _s) d4 b0 b9 c9 b1 b2 c3 (ujN q gFee pos) (ugE q bad) b3 b4 c0 b5 (ubz q pos) d0 b8 d5 b6 c7 d6 c8 d9 b7
  .exact uBog (z:=q) d3 d2 (uAFg q _s) d4 b0 b9 c9 e0 b1 b2 c3 (ujO q gFee neg) (ugE q bad) b3 b4 c0 b5 d0 e1 b8 d5 b6 c7 d6 c8 d9 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBt8 (z:=q) d1 e4 e2 d3 c1 c2 b0 b9 c9 b1 b2 c3 (ujN q gFee pos) (ugB q bad) b3 b4 b5 d0 b8 d5 b6 c7 d6 d9 b7
  .exact uBt9 (z:=q) d1 e4 e2 d3 b0 b9 c9 e0 b1 b2 c3 (ujO q gFee neg) (ugB q bad) b3 b4 b5 d0 e1 b8 d5 b6 c7 d6 d9 b7
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBoh (z:=q) b9 (give52 q _s) b7 (atom4823 q badx6) (atom4824 q bad75) d1 d3 (uAFg q _s) (LF5220 q _s1) (ulDWide q b.n3 badx23) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 d8 c1 c2 b0 b1 b2 c3 (ujN q gFee pos) (uhRWide q b.n3 badx6) b3 c5 b4 b5 (ubz q pos) c6 b8 d5 b6 d7 d6 c8
  .exact uBoi (z:=q) (give52 q _s) b7 (atom4823 q badx6) (atom4824 q bad75) d1 d3 (uAFg q _s) (LF5220 q _s1) (ulDWide q b.n3 badx23) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 d8 c1 c2 b0 b9 b1 b2 c3 (ujO q gFee neg) (uhRWide q b.n3 badx6) b3 c5 b4 b5 c6 b8 d5 b6 d7 d6 c8
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBoj (z:=q) c0 c6 d2 (uAFg q _s) d4 d3 b0 b9 c9 b1 b2 c3 (ujN q gFee pos) (ugj q badL) b3 c5 b4 b5 (ubz q pos) d0 b8 d5 b6 c7 d6 c8 b7
  .exact uBok (z:=q) c0 d2 d9 (uAFg q _s) d4 d3 b0 b9 c9 e0 b1 b2 c3 (ujO q gFee neg) (ugj q badL) b3 c5 b4 b5 d0 e1 b8 d5 b6 c7 d6 c8 b7
theorem uCYc {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d -> 0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 512 d C S74 -> 0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 512 d C -> 0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have g1:=atom10 q gate.crossFour68
 have g2:=atom11 q gate.crossFour73
 have e6:=atom19 q gate.short41b
 have d0:=atom30 q fine512
 have b0:=udf q b.p15
 have b8:=ue8 q r.r3
 have b5:=udr q b.p10
 have g5:=ug9 q b.p12
 have d1:=ud8 q r.r0
 have b9:=uen q r.r4
 have d7:=ueo q b.p11
 have d8:=ueR q b.p17
 have d9:=ueE q r.r6
 have b1:=um3 q cut
 have b2:=un3 q mn
 have c0:=uARx q mFee
 have e0:=uej q band.cc
 have b4:=udW q r.dn
 have e7:=ujr q hoff
 have c7:=uf5 q r.tn
 have f3:=ugu q r.ht
 have c1:=udy q r.un
 have g8:=ujs q r.ixn
 have e1:=ufd q r.ha
 have c2:=ueb q band.cap
 have e2:=ufe q r.sn
 have b3:=udX q b.p9
 have e3:=udY q b.p16
 have g9:=uiN q b.p16
 have d5:=ud3 q b.p8
 have h0:=ujf q b.p13
 have c3:=ueI q band.xx
 have c4:=ueC q b.p14
 have e8:=ug5 q rfl
 have c8:=udh q b.n0
 have b6:=ueh q b.n1
 have b7:=udt q b.n3
 have f5:=uCJb q duo
 have e9:=uAxI q duo
 have f6:=uAyW q prices
 have c9:=uAgd q duo
 have f0:=uAyt q duo
 have d6:=uAyy q duo
 have c5:=uAgr q duo
 have c6:=uyu q prices
 have f7:=uml q geo.tr.1
 have e4:=uCFI q band
 have f8:=uAFD q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBxL (z:=q) (payR950016 q gate.ex78x16) g2 (uAFg q prices) e4 g1 e6 d0 b0 b8 b9 b1 b2 (ujN q gFee pos) (ugDOld77 q mv.tn bad) f3 c1 e1 c2 e2 b3 (ubz q pos) c8 b6 b7 f6
  .exact uBxM (z:=q) (payR950016 q gate.ex78x16) g2 (uAFg q prices) e0 e4 g1 e6 d0 b0 b8 d1 b9 d9 b1 b2 (ujO q gFee neg) (ugDOld77 q mv.tn bad) f3 c1 e1 c2 e2 b3 e3 c8 b6 b7 f6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBxN (z:=q) e6 b0 b5 d7 d8 b1 b2 (ugb q bad) (ujN q gFee pos) b4 e7 c2 b3 d5 c4 e8 b6 b7 c6
  .exact uBxO (z:=q) e6 b0 b5 d7 d8 d9 b1 b2 (ugb q bad) (ujO q gFee neg) b4 c7 c1 g8 c2 b3 e3 c4 b6 b7 c6
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBxP (z:=q) (uAFg q prices) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) f7 _g0 e6 d0 b0 b5 g5 d7 d8 b1 b2 c0 (ujN q gFee pos) e0 b4 e7 c7 c1 b3 (ubz q pos) g9 d5 h0 c3 e8 c8 b6 b7 f5 e9 c9 f0 d6 c5 c6 e4 f7 (uhm q ⟨ht,bad⟩)
  .exact uBxQ (z:=q) e7 c4 e8 (uAFg q prices) (LF6162 q duo) _g0 d0 b0 b5 d7 d8 b1 b2 c0 (ujO q gFee neg) b4 c7 c1 b3 d5 c3 b6 b7 f5 c9 d6 c5 c6 f8 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have e5:=atom17 q failB
   have d0:=atom30 q fine512
   have b0:=udf q b.p15
   have b8:=ue8 q r.r3
   have b5:=udr q b.p10
   have d1:=ud8 q r.r0
   have b9:=uen q r.r4
   have b1:=um3 q cut
   have b2:=un3 q mn
   have c0:=uARx q mFee
   have g6:=ury q ri
   have d2:=uft q boost0
   have e0:=uej q band.cc
   have b4:=udW q r.dn
   have f1:=uiY q bound
   have c7:=uf5 q r.tn
   have d3:=uiE q gn
   have f4:=ug3 q jn
   have c2:=ueb q band.cap
   have d4:=uge q lm
   have b3:=udX q b.p9
   have d5:=ud3 q b.p8
   have c3:=ueI q band.xx
   have c4:=ueC q b.p14
   have b6:=ueh q b.n1
   have b7:=udt q b.n3
   have e9:=uAxI q duo
   have c9:=uAgd q duo
   have f0:=uAyt q duo
   have d6:=uAyy q duo
   have c5:=uAgr q duo
   have f9:=uCFJ q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBxR (z:=q) (uk5 q r.r7) (uid q gm) (atom4817 q failB) (LF6162 q duo) (uml q geo.tr.1) (ug9 q b.p12) c7 (uiN q b.p16) (ujf q b.p13) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (ueE q r.r6) (ufd q r.ha) (ufe q r.sn) (udY q b.p16) (udh q b.n0) (uml q geo.tr.1) (BF8003 q geo.tr.1) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) e5 d0 b0 b8 b5 d1 b9 b1 b2 c0 (ujN q gFee pos) g6 d2 e0 b4 f1 d3 f4 d4 b3 d5 c3 c4 b6 b7 e9 c9 f0 d6 c5 f9
   .exact uBxS (z:=q) (uid q gm) (atom4817 q failB) (atom3 q bad4) e5 b0 b8 b5 b9 b1 b2 c0 (ujO q gFee neg) d2 b4 f1 c7 d3 f4 c2 d4 b3 (u6I q neg) c3 c4 b6 b7 d6 c5
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have e5:=atom17 q failB
   have g3:=atom20 q gate.wr72
   have d0:=atom30 q fine512
   have g4:=atom43 q fit.area
   have b0:=udf q b.p15
   have b8:=ue8 q r.r3
   have b5:=udr q b.p10
   have d1:=ud8 q r.r0
   have b9:=uen q r.r4
   have d9:=ueE q r.r6
   have b1:=um3 q cut
   have b2:=un3 q mn
   have c0:=uARx q mFee
   have g7:=unh q r.bn
   have d2:=uft q boost0
   have b4:=udW q r.dn
   have f2:=ulq q jt
   have c1:=udy q r.un
   have d3:=uiE q gn
   have e1:=ufd q r.ha
   have c2:=ueb q band.cap
   have d4:=uge q lm
   have e2:=ufe q r.sn
   have b3:=udX q b.p9
   have e3:=udY q b.p16
   have c3:=ueI q band.xx
   have c4:=ueC q b.p14
   have c8:=udh q b.n0
   have c9:=uAgd q duo
   have c5:=uAgr q duo
   have c6:=uyu q prices
   have g0:=uCFK q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBxT (z:=q) e5 g3 d0 g4 b0 b8 b5 b9 b1 b2 c0 (ujN q gFee pos) (ugM q bad) g7 d2 b4 f2 c1 d3 d4 b3 c3 c8 c9 c5 c6 g0
   .exact uBxU (z:=q) e5 g3 g4 b0 b8 d1 b9 d9 b1 b2 c0 (ujO q gFee neg) (ugM q bad) d2 b4 f2 c1 d3 e1 c2 d4 e2 b3 e3 c3 c4 c8 c5 c6
theorem uDfq {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d -> 0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 512 d C S74 -> 0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using duo
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom11130 q gate.crossEven73x77
 have _g0:=atom12 q gate.cross3
 have _g1:=BF9017 q gate.crossEven75
 have _g2:=atom11 q gate.crossFour73
 have _g3:=u2A q geo.tr.1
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
 have f1:=atom10 q gate.crossFour68
 have f2:=atom11 q gate.crossFour73
 have d5:=atom13 q gate.crossEven73
 have d7:=atom18 q gate.short63
 have e4:=atom19 q gate.short41b
 have e5:=atom20 q gate.wr72
 have d1:=atom30 q fine512
 have c1:=udf q b.p15
 have c0:=udr q b.p10
 have b6:=ueo q b.p11
 have b9:=ueR q b.p17
 have c6:=uiy q b.r0
 have e2:=uiz q b.r3
 have b0:=um3 q cut
 have b1:=un3 q mn
 have d8:=uej q band.cc
 have b2:=udW q (le_refl 0)
 have d0:=uf5 q (le_refl 0)
 have d2:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have c2:=ueb q band.cap
 have b4:=udX q b.p9
 have c7:=udY q b.p16
 have d9:=uiN q b.p16
 have d3:=ud3 q b.p8
 have e3:=uhS q b.p13
 have b7:=ueI q band.xx
 have c3:=ueC q b.p14
 have c4:=ug5 q rfl
 have b5:=udh q b.n0
 have d6:=ueh q b.n1
 have c8:=udt q b.n3
 have e6:=give42 q _s
 have e7:=uCIr q _s0 rfl
 have c5:=uCJK q _s0 rfl
 have e8:=uCKK q _s1 rfl
 have d4:=uAAq q _s
 have c9:=uAFg q _s
 have b8:=uyu q _s
 have e9:=uws q geo.tr.1
 have e0:=usA q geo.tr.2
 have e1:=uAey q band
 have f0:=uAvh q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdI (z:=q) e4 c1 c0 b6 b9 b0 b1 (ugS q bad) (ujN q gFee pos) b2 b3 c2 b4 d3 c3 b5 c8 e6 b8
  .exact uAdJ (z:=q) e4 c1 c0 b6 b9 c6 b0 b1 (ugS q bad) (ujO q gFee neg) b2 b3 c2 b4 c7 c3 b5 c8 e6 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBol (z:=q) (payR1646871 q _s0) (payR950017 q gate.ex78x17) d7 (LF6051 q _s0) a9 e5 d1 c0 b9 b0 b1 (uf9 q bad) (ujN q gFee pos) b2 d0 d2 b3 b4 (ubz q pos) d9 b7 c4 b5 d6 e7 c5 c9 e1 e9 e0
  .exact uBom (z:=q) (payR2048850 q _s0) (ueb q band.cap) (uyu q _s) (payR950017 q gate.ex78x17) d7 (LF6051 q _s0) (LF6199 q _s0) a9 e5 d1 c1 c0 b6 b9 c6 b0 b1 (uf9 q bad) (ujO q gFee neg) d8 b2 d0 d2 b3 b4 c7 b7 c4 b5 d6 e7 c5 c9 f0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdK (z:=q) (payR700331 q _s) _g d5 (atom34 q bad) c1 c0 b6 b0 b1 (ujN q gFee pos) b2 d2 b3 c2 b4 (ubz q pos) d3 b7 c3 b5 c8 d4 b8
  .exact uAdL (z:=q) (payR700331 q _s) _g d5 (atom34 q bad) c1 c0 b6 b9 c6 b0 b1 (ujO q gFee neg) b2 d2 b3 c2 b4 c7 b7 c3 b5 c8 d4 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBon (z:=q) (payR1646871 q _s0) (payR1648920 q _s) (payR950017 q gate.ex78x17) (BF9046 q band) b9 d9 e0 _g3 d1 c9 a9 d7 c1 c0 b6 b0 b1 (ujN q gFee pos) (ugA q bad) b2 d0 b3 c2 b4 (ubz q pos) d3 b7 c3 c4 b5 c5 b8
  .exact uBoo (z:=q) d8 (uqA q b.hz) (give52 q _s) (uCFL q band) d1 c9 a9 d7 c1 c0 b6 b9 c6 b0 b1 (ujO q gFee neg) (ugA q bad) b2 d0 b3 c2 b4 c7 b7 c3 c4 b5 c5 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoq (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) (ug9 q b.p12) b9 d9 (ujf q b.p13) (LF6051 q _s0) (LF6199 q _s0) _g3 d8 e1 _g0 d0 d1 d6 _g2 d5 c1 c0 b6 b0 b1 (ujN q gFee pos) (ugL q bad) b2 b3 c2 b4 (ubz q pos) d3 b7 c3 c4 b5 c5 c9 b8
  .exact uBor (z:=q) (payR1400016 q gate.crossRear9) (payR1648920 q _s) (payR950001 q gate.ex78x1) (LF6051 q _s0) (LF6199 q _s0) (guard77x9640 q gate.nqFour76) _g d8 e1 _g0 d0 d1 d6 _g2 d5 c1 c0 b6 b9 c6 b0 b1 (ujO q gFee neg) (ugL q bad) b2 b3 c2 b4 c7 b7 c3 c4 b5 c5 c9 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdM (z:=q) b9 d9 _g e0 _g3 (BF18176 q gate.crossEven75x77) _g1 d5 c1 c0 b6 b0 b1 (ujN q gFee pos) (ugK q bad) b2 d2 b3 c2 b4 (ubz q pos) d3 b7 c3 b5 c8 d4 b8
  .exact uAdN (z:=q) (payR700331 q _s) d1 (BF9046 q band) _g1 d5 c1 c0 b6 b9 c6 b0 b1 (ujO q gFee neg) (ugK q bad) b2 d2 b3 c2 b4 c7 b7 c3 b5 c8 d4 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdO (z:=q) (payR700331 q _s) _g d5 c1 c0 b6 b0 b1 (ujN q gFee pos) (ugJ q bad) b2 d2 b3 c2 b4 (ubz q pos) d3 b7 c3 b5 c8 d4 b8
  .exact uAdP (z:=q) (payR700331 q _s) _g _g0 d5 c1 c0 b6 b9 c6 b0 b1 (ujO q gFee neg) (ugJ q bad) b2 d2 b3 c2 b4 c7 b7 c3 b5 c8 d4 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBos (z:=q) c9 a9 d7 c1 c0 b6 b0 b1 (ujN q gFee pos) (ugC q bad) b2 d0 b3 c2 b4 (ubz q pos) d3 b7 c3 c4 b5 c5 b8
  .exact uBot (z:=q) (payR1648920 q _s) c9 a9 d7 c1 c0 b6 b9 c6 b0 b1 (ujO q gFee neg) (ugC q bad) b2 d0 b3 c2 b4 c7 b7 c3 c4 b5 c5 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBou (z:=q) d4 (uAyW q _s) d5 d1 b6 b9 c6 b0 b1 (ujN q gFee pos) (ugE q bad) b2 b3 c2 b4 (ubz q pos) c7 b7 c4 b5 c8 c5 c9 b8
  .exact uBov (z:=q) d4 (uAyW q _s) d5 d1 b6 b9 c6 e2 b0 b1 (ujO q gFee neg) (ugE q bad) b2 b3 c2 b4 c7 e3 b7 c4 b5 c8 c5 c9 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuA (z:=q) d0 (uAyW q _s) f1 e4 d1 c1 c0 b6 b9 c6 b0 b1 (ujN q gFee pos) (ugB q bad) b2 b3 b4 c7 b7 c4 b5 d6 c8 c5 b8
  .exact uBuB (z:=q) d0 (uAyW q _s) f1 e4 d1 b6 b9 c6 e2 b0 b1 (ujO q gFee neg) (ugB q bad) b2 b3 b4 c7 e3 b7 c4 b5 d6 c8 c5 b8
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBow (z:=q) b9 (give52 q _s) b8 (atom4823 q badx6) (atom4824 q bad75) e5 d0 d1 (LF5220 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 d7 c1 c0 b6 b0 b1 (uAZi q mFee pos) (ujN q gFee pos) (ulDWide q b.n3 badx23) b2 d2 b3 b4 (ubz q pos) d3 b7 c3 c4 b5 d6 c5 e8 c9
  .exact uBox (z:=q) (give52 q _s) b8 (atom4823 q badx6) (atom4824 q bad75) e5 d0 d1 (LF5220 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 d7 c1 c0 b6 b9 b0 b1 (uAZj q mFee neg) (ujO q gFee neg) (ulDWide q b.n3 badx23) b2 d2 b3 b4 d3 b7 c3 c4 b5 d6 c5 e8 c9
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBoy (z:=q) d3 d4 (by change q.dt<=0;norm_num[q]) d5 d1 b6 b9 c6 b0 b1 (ujN q gFee pos) (ugj q badL) b2 b3 c2 b4 (ubz q pos) c7 b7 c4 b5 c8 c5 c9 b8
  .exact uBoz (z:=q) d4 (by change q.dt<=0;norm_num[q]) (uAyW q _s) d5 d1 b6 b9 c6 e2 b0 b1 (ujO q gFee neg) (ugj q badL) b2 b3 c2 b4 c7 e3 b7 c4 b5 c8 c5 c9 b8
theorem uCYd {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d -> 0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 512 d C S74 -> 0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 512 d C -> 0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have g6:=atom10 q gate.crossFour68
 have g7:=atom11 q gate.crossFour73
 have f4:=atom13 q gate.crossEven73
 have d4:=atom19 q gate.short41b
 have h8:=atom27 q fit.size
 have c5:=atom30 q fine512
 have f0:=urv q r.r2
 have b4:=udf q b.p15
 have c0:=ue8 q r.r3
 have d1:=udr q b.p10
 have e5:=ug9 q b.p12
 have d5:=ud8 q r.r0
 have c1:=uen q r.r4
 have e6:=ueo q b.p11
 have d2:=ueR q b.p17
 have c6:=ueE q r.r6
 have g9:=uk5 q r.r7
 have b0:=um3 q cut
 have b1:=un3 q mn
 have h3:=ury q ri
 have d7:=uej q band.cc
 have b5:=udW q r.dn
 have f1:=ujr q hoff
 have e7:=uf5 q r.tn
 have f7:=ugu q r.ht
 have c2:=udy q r.un
 have f8:=ujs q r.ixn
 have c7:=ufd q r.ha
 have c8:=ueb q band.cap
 have c9:=ufe q r.sn
 have b2:=udX q b.p9
 have d0:=udY q b.p16
 have e8:=uiN q b.p16
 have d3:=ud3 q b.p8
 have f2:=ujf q b.p13
 have c3:=ueI q band.xx
 have f3:=ug5 q rfl
 have b6:=udh q b.n0
 have b8:=ueh q b.n1
 have b3:=udt q b.n3
 have g0:=give52 q prices
 have e0:=uAwe q duo
 have e1:=uAAq q prices
 have b9:=uAFg q prices
 have h5:=uCLa q duo
 have h6:=uCLq q duo
 have e2:=uAyP q duo
 have e3:=uAy0 q duo
 have b7:=uyu q prices
 have c4:=uAgv q prices
 have g1:=uml q geo.tr.1
 have e4:=uATb q band
 have h7:=uAAn q geo.tr.2
 have g4:=uCFL q band
 have g5:=uAva q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAts (z:=q) (payR950016 q gate.ex78x16) g7 (uAyW q prices) e4 g6 d4 c5 b4 c0 c1 b0 b1 (ujN q gFee pos) (ugDOld77 q mv.tn bad) f7 c2 c7 c8 c9 b2 (ubz q pos) b6 b8 b3 b9
  .exact uAtt (z:=q) (payR950016 q gate.ex78x16) g7 d7 (uAyW q prices) e4 g6 d4 c5 b4 c0 d5 c1 c6 b0 b1 (ujO q gFee neg) (ugDOld77 q mv.tn bad) f7 c2 c7 c8 c9 b2 d0 b6 b8 b3 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtu (z:=q) d4 b4 d1 e6 d2 b0 b1 (ugb q bad) (ujN q gFee pos) b5 e7 c2 c8 b2 d3 b8 b3 b9 b7
  .exact uAtv (z:=q) d4 b4 d1 e6 d2 c6 b0 b1 (ugb q bad) (ujO q gFee neg) b5 f1 e7 f8 c8 b2 d0 f3 b8 b3 b9 b7
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBxV (z:=q) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (uAyW q prices) (BF9003 q geo.tr.2) (BF9041 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6109 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6110 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6111 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6112 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6113 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6114 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF6115 q J75 jf75 jp75)))) g1 (atom11 q gate.crossFour73) c5 f0 b4 d1 e5 e6 d2 b0 b1 (uAZi q mFee pos) (ujN q gFee pos) h3 d7 b5 f1 e7 c2 b2 (ubz q pos) e8 d3 f2 c3 f3 b6 b8 b3 g0 e0 e1 b9 h5 h6 e2 e3 b7 c4 g4 g1 (uhm q ⟨ht,bad⟩)
  .exact uBxW (z:=q) (payR845558 q duo) (uiz q b.r3) (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (uwd q b.r2) (BF9041 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6109 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6110 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6111 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6112 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6113 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6114 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF6115 q J75 jf75 jp75)))) (uiy q b.r0) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) d3 (ueC q b.p14) (uAyW q prices) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF5063j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5064j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩) | d => exact (Or.inr (Or.inl ⟨(LF5065j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5066j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF5067j q J75 jf75 jp75)))) f4 h8 c5 b4 d1 e5 e6 d2 c6 g9 b0 b1 (uAZj q mFee neg) (ujO q gFee neg) d7 b5 f1 e7 c2 f8 b2 d0 e8 c3 f3 b6 b8 b3 g0 e0 e1 b9 e2 e3 b7 c4 e4 g5 h7 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have f4:=atom13 q gate.crossEven73
   have e9:=atom17 q failB
   have c5:=atom30 q fine512
   have f0:=urv q r.r2
   have b4:=udf q b.p15
   have c0:=ue8 q r.r3
   have g8:=uz4 q r.r5
   have e5:=ug9 q b.p12
   have d5:=ud8 q r.r0
   have c1:=uen q r.r4
   have d2:=ueR q b.p17
   have c6:=ueE q r.r6
   have b0:=um3 q cut
   have b1:=un3 q mn
   have d6:=uft q boost0
   have d7:=uej q band.cc
   have b5:=udW q r.dn
   have f5:=uiY q bound
   have h4:=uid q gm
   have d8:=uiE q gn
   have c7:=ufd q r.ha
   have f9:=ug3 q jn
   have d9:=uge q lm
   have c9:=ufe q r.sn
   have b2:=udX q b.p9
   have d0:=udY q b.p16
   have e8:=uiN q b.p16
   have d3:=ud3 q b.p8
   have f2:=ujf q b.p13
   have c3:=ueI q band.xx
   have b6:=udh q b.n0
   have b8:=ueh q b.n1
   have b3:=udt q b.n3
   have e0:=uAwe q duo
   have e1:=uAAq q prices
   have b9:=uAFg q prices
   have e2:=uAyP q duo
   have e3:=uAy0 q duo
   have b7:=uyu q prices
   have c4:=uAgv q prices
   have e4:=uATb q band
   have g2:=uqG q geo.tr.1
   have g3:=uAFD q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBxX (z:=q) (payR1500019 q failB) (payR845558 q duo) (uf5 q r.tn) (atom4817 q failB) (atom7 q bad7) (uAyW q prices) (BF9003 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6109 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6110 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6111 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6112 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6113 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6114 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF6115 q J75 jf75 jp75)))) (LF5068 q duo) (atom3 q bad4) f4 e9 c5 f0 c0 g8 e5 c1 d2 b0 b1 (uAZi q mFee pos) (ujN q gFee pos) d6 b5 f5 h4 d8 c7 f9 d9 c9 b2 (ubz q pos) e8 d3 f2 c3 b6 b8 b3 e0 e1 b9 e2 e3 b7 c4 g3 g2
   .exact uBxY (z:=q) (payR1500019 q failB) (payR845558 q duo) (boost77x153744 q duo) (BF8051 q band) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (atom4817 q failB) (atom7 q bad7) (uf5 q r.tn) (uAyW q prices) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6109 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6110 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6111 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6112 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6113 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6114 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF6115 q J75 jf75 jp75)))) (udr q b.p10) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (atom6 q bad6) (ueC q b.p14) (LF5068 q duo) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF5063j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5064j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩) | d => exact (Or.inr (Or.inl ⟨(LF5065j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5066j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF5067j q J75 jf75 jp75)))) (atom3 q bad4) e9 c5 b4 c0 d5 c1 c6 b0 b1 (uAZj q mFee neg) (ujO q gFee neg) d6 d7 b5 f5 d8 c7 f9 d9 c9 b2 d0 d3 c3 b6 b8 b3 e0 e1 b9 e2 e3 b7 c4 e4
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have e9:=atom17 q failB
   have d4:=atom19 q gate.short41b
   have c5:=atom30 q fine512
   have b4:=udf q b.p15
   have c0:=ue8 q r.r3
   have d1:=udr q b.p10
   have d5:=ud8 q r.r0
   have c1:=uen q r.r4
   have c6:=ueE q r.r6
   have b0:=um3 q cut
   have b1:=un3 q mn
   have h0:=uApR q le
   have d6:=uft q boost0
   have b5:=udW q r.dn
   have f6:=ulq q jt
   have c2:=udy q r.un
   have d8:=uiE q gn
   have c7:=ufd q r.ha
   have c8:=ueb q band.cap
   have d9:=uge q lm
   have c9:=ufe q r.sn
   have b2:=udX q b.p9
   have d0:=udY q b.p16
   have c3:=ueI q band.xx
   have b6:=udh q b.n0
   have b3:=udt q b.n3
   have b7:=uyu q prices
   have c4:=uAgv q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBxZ (z:=q) e9 d4 c5 b4 c0 d1 c1 b0 b1 (ujN q gFee pos) h0 (ugM q bad) d6 b5 f6 c2 d8 c8 d9 b2 c3 b6 b3 b7 c4
   .exact uBxa (z:=q) e9 d4 c5 b4 c0 d5 c1 c6 b0 b1 (ujO q gFee neg) (ugM q bad) d6 b5 f6 c2 d8 c7 c8 d9 c9 b2 d0 c3 b6 b3 b7 c4
theorem uDfr {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d -> 0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 512 d C S74 -> 0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 512 d C -> 0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a9:=atom9 q gate.crossPlus73
 have f4:=atom10 q gate.crossFour68
 have f5:=atom11 q gate.crossFour73
 have d5:=atom13 q gate.crossEven73
 have d7:=atom18 q gate.short63
 have e6:=atom19 q gate.short41b
 have e7:=atom20 q gate.wr72
 have d2:=atom30 q fine512
 have c2:=udf q b.p15
 have c0:=udr q b.p10
 have b7:=ueo q b.p11
 have b9:=ueR q b.p17
 have c6:=uiy q b.r0
 have e4:=uiz q b.r3
 have b0:=um3 q cut
 have b1:=un3 q mn
 have e8:=ury q ri
 have d8:=uej q band.cc
 have b2:=udW q (le_refl 0)
 have d0:=uf5 q (le_refl 0)
 have d1:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have c1:=ueb q band.cap
 have b4:=udX q b.p9
 have c7:=udY q b.p16
 have d9:=uiN q b.p16
 have d3:=ud3 q b.p8
 have e5:=uhS q b.p13
 have b8:=ueI q band.xx
 have c3:=ueC q b.p14
 have c4:=ug5 q rfl
 have e9:=uqA q b.hz
 have b5:=udh q b.n0
 have d6:=ueh q b.n1
 have c8:=udt q b.n3
 have f0:=give42 q _s
 have e0:=uCIn q _s0 rfl
 have c5:=uCJO q _s0 rfl
 have d4:=uAAq q _s
 have c9:=uAFg q _s
 have b6:=uyu q _s
 have f1:=uws q geo.tr.1
 have e1:=usA q geo.tr.2
 have f2:=uvs q geo.tr.1
 have f3:=u0M q geo.tr.2
 have e2:=uAey q band
 have e3:=uAvh q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdI (z:=q) e6 c2 c0 b7 b9 b0 b1 (ugS q bad) (ujN q gFee pos) b2 b3 c1 b4 d3 c3 b5 c8 f0 b6
  .exact uAdJ (z:=q) e6 c2 c0 b7 b9 c6 b0 b1 (ugS q bad) (ujO q gFee neg) b2 b3 c1 b4 c7 c3 b5 c8 f0 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBo1 (z:=q) b7 c6 c7 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | z => exact (Or.inr ⟨(LF6123 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6124 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) d7 c3 (uCIo q _s0) a9 e7 d2 c0 b9 b0 b1 (uf9 q bad) (ujN q gFee pos) b2 d0 d1 b3 b4 (ubz q pos) d9 b8 c4 b5 d6 e0 c5 c9 b6 e2 f2 e1
  .exact uBo2 (z:=q) d7 (BF8051 q band) c3 d3 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75)),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))⟩) | z => exact (Or.inr ⟨(LF6123 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6124 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩)) (uCIo q _s0) a9 e7 d2 c2 c0 b7 b9 c6 b0 b1 (uf9 q bad) (ujO q gFee neg) d8 b2 d0 d1 b3 b4 c7 b8 c4 b5 d6 e0 c5 c9 b6 e3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdK (z:=q) (payR700331 q _s) _g d5 (atom34 q bad) c2 c0 b7 b0 b1 (ujN q gFee pos) b2 d1 b3 c1 b4 (ubz q pos) d3 b8 c3 b5 c8 d4 b6
  .exact uAdL (z:=q) (payR700331 q _s) _g d5 (atom34 q bad) c2 c0 b7 b9 c6 b0 b1 (ujO q gFee neg) b2 d1 b3 c1 b4 c7 b8 c3 b5 c8 d4 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBo3 (z:=q) (payR1646641 q _s0) (payR1648920 q _s) (ueh q b.n1) (give52 q _s) (BF9046 q band) b9 d9 e1 (u2A q geo.tr.1) d2 c9 a9 d7 c2 c0 b7 b0 b1 (ujN q gFee pos) (ugA q bad) b2 d0 b3 c1 b4 (ubz q pos) d3 b8 c3 c4 b5 c5 b6
  .exact uBo4 (z:=q) d8 e9 (give52 q _s) (uCFL q band) d2 c9 a9 d7 c2 c0 b7 b9 c6 b0 b1 (ujO q gFee neg) (ugA q bad) b2 d0 b3 c1 b4 c7 b8 c3 c4 b5 c5 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBo5 (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) _g1 _g _g0 d0 c3 d6 d8 e3 _g3 d5 d2 c2 c0 b7 b0 b1 (ujN q gFee pos) (ugL q bad) b2 b3 c1 b4 (ubz q pos) d3 b8 c4 b5 c5 c9 b6
  .exact uBo6 (z:=q) (payR1400016 q gate.crossRear9) (payR1646641 q _s0) (payR1648920 q _s) (payR950001 q gate.ex78x1) _g1 _g (back77x140784 q _s0) _g0 d0 c3 d6 d8 e2 _g3 d5 d2 c2 c0 b7 b9 c6 b0 b1 (ujO q gFee neg) (ugL q bad) b2 b3 c1 b4 c7 b8 c4 b5 c5 c9 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdM (z:=q) b9 d9 _g e1 (u2A q geo.tr.1) (BF18176 q gate.crossEven75x77) _g2 d5 c2 c0 b7 b0 b1 (ujN q gFee pos) (ugK q bad) b2 d1 b3 c1 b4 (ubz q pos) d3 b8 c3 b5 c8 d4 b6
  .exact uAdN (z:=q) (payR700331 q _s) d2 (BF9046 q band) _g2 d5 c2 c0 b7 b9 c6 b0 b1 (ujO q gFee neg) (ugK q bad) b2 d1 b3 c1 b4 c7 b8 c3 b5 c8 d4 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdO (z:=q) (payR700331 q _s) _g d5 c2 c0 b7 b0 b1 (ujN q gFee pos) (ugJ q bad) b2 d1 b3 c1 b4 (ubz q pos) d3 b8 c3 b5 c8 d4 b6
  .exact uAdP (z:=q) (payR700331 q _s) _g _g0 d5 c2 c0 b7 b9 c6 b0 b1 (ujO q gFee neg) (ugJ q bad) b2 d1 b3 c1 b4 c7 b8 c3 b5 c8 d4 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBo7 (z:=q) c9 a9 d7 c2 c0 b7 b0 b1 (ujN q gFee pos) (ugC q bad) b2 d0 b3 c1 b4 (ubz q pos) d3 b8 c3 c4 b5 c5 b6
  .exact uBo8 (z:=q) (payR1400001 q gate.wr72) (payR1646641 q _s0) c9 a9 d7 c2 c0 b7 b9 c6 b0 b1 (ujO q gFee neg) (ugC q bad) b2 d0 b3 c1 b4 c7 b8 c3 c4 b5 c5 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBo9 (z:=q) d4 c9 (uAyW q _s) d5 d2 b7 b9 c6 b0 b1 (ujN q gFee pos) (ugE q bad) e8 b2 b3 c1 b4 (ubz q pos) c7 b8 c4 b5 c8 c5 b6
  .exact uBpA (z:=q) d4 c9 (uAyW q _s) d5 d2 b7 b9 c6 e4 b0 b1 (ujO q gFee neg) (ugE q bad) e8 b2 b3 c1 b4 c7 e5 b8 c4 b5 c8 c5 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuC (z:=q) c2 c0 d0 (uAyW q _s) f4 e6 d2 b7 b9 c6 b0 b1 (ujN q gFee pos) (ugB q bad) b2 d1 b3 b4 (ubz q pos) c7 b8 c4 b5 c8 c5 b6
  .exact uBuD (z:=q) d0 b4 (uAyW q _s) f4 e6 d2 b7 b9 c6 e4 b0 b1 (ujO q gFee neg) (ugB q bad) b2 d1 b3 c7 e5 b8 c4 e9 b5 c8 c5 b6
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBpC (z:=q) (atom4823 q badx6) (atom4824 q bad75) (ulDWide q b.n3 badx23) (uCJP q _s0) (LF5220 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (give52 q _s) a9 d7 e7 d2 c0 b9 b0 b1 (ujN q gFee pos) (uhRWide q b.n3 badx6) b2 d0 d1 b3 c1 b4 (ubz q pos) d9 b8 c4 b5 d6 e0 c5 c9 b6 e2 f1 f3
  .exact uBpD (z:=q) (atom4823 q badx6) (atom4824 q bad75) d7 (uCJP q _s0) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (LF5220 q _s1) (ulDWide q b.n3 badx23) (uCIo q _s0) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (give52 q _s) a9 e7 d2 c2 c0 b7 b9 b0 b1 (ujO q gFee neg) (uhRWide q b.n3 badx6) d8 b2 d0 d1 b3 b4 d3 b8 c4 b5 d6 e0 c5 c9 b6 e3
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBpE (z:=q) d3 d4 (by change q.dt<=0;norm_num[q]) d5 d2 b7 b9 c6 b0 b1 (ujN q gFee pos) (ugj q badL) b2 b3 c1 b4 (ubz q pos) c7 b8 c4 b5 c8 c5 c9 b6
  .exact uBpF (z:=q) d4 (by change q.dt<=0;norm_num[q]) (uAyW q _s) d5 d2 b7 b9 c6 e4 b0 b1 (ujO q gFee neg) (ugj q badL) b2 b3 c1 b4 c7 e5 b8 c4 b5 c8 c5 c9 b6
theorem uCYe {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 512 d -> 0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 512 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 512 d C S74 -> 0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 512 d C -> 0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
 have g0:=atom10 q gate.crossFour68
 have d7:=atom19 q gate.short41b
 have d1:=atom30 q fine512
 have b0:=udf q b.p15
 have c0:=ue8 q r.r3
 have b8:=udr q b.p10
 have e6:=ug9 q b.p12
 have c7:=ud8 q r.r0
 have c1:=uen q r.r4
 have d8:=ueo q b.p11
 have d9:=ueR q b.p17
 have c6:=ueE q r.r6
 have g3:=uk5 q r.r7
 have b1:=um3 q cut
 have b2:=un3 q mn
 have e2:=uej q band.cc
 have b4:=udW q r.dn
 have e3:=ujr q hoff
 have e0:=uf5 q r.tn
 have f0:=ugu q r.ht
 have c2:=udy q r.un
 have f2:=ujs q r.ixn
 have d3:=ufd q r.ha
 have b5:=ueb q band.cap
 have d5:=ufe q r.sn
 have b3:=udX q b.p9
 have c3:=udY q b.p16
 have f4:=uiN q b.p16
 have c8:=ud3 q b.p8
 have g4:=ujf q b.p13
 have c4:=ueI q band.xx
 have e4:=ug5 q rfl
 have b6:=udh q b.n0
 have c9:=ueh q b.n1
 have b9:=udt q b.n3
 have f6:=give52 q prices
 have f7:=uCJP q duo
 have c5:=uAfx q duo
 have f8:=uAAq q prices
 have d0:=uAFg q prices
 have d6:=uAyJ q duo
 have b7:=uyu q prices
 have g6:=uml q geo.tr.1
 have g7:=uAAn q geo.tr.2
 have f9:=uATZ q geo.tr.1
 have e5:=uAFD q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAts (z:=q) (payR950016 q gate.ex78x16) _g (uAyW q prices) (uATb q band) g0 d7 d1 b0 c0 c1 b1 b2 (ujN q gFee pos) (ugDOld77 q mv.tn bad) f0 c2 d3 b5 d5 b3 (ubz q pos) b6 c9 b9 d0
  .exact uAtt (z:=q) (payR950016 q gate.ex78x16) _g e2 (uAyW q prices) (uATb q band) g0 d7 d1 b0 c0 c7 c1 c6 b1 b2 (ujO q gFee neg) (ugDOld77 q mv.tn bad) f0 c2 d3 b5 d5 b3 c3 b6 c9 b9 d0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtu (z:=q) d7 b0 b8 d8 d9 b1 b2 (ugb q bad) (ujN q gFee pos) b4 e0 c2 b5 b3 c8 c9 b9 d0 b7
  .exact uAtv (z:=q) d7 b0 b8 d8 d9 c6 b1 b2 (ugb q bad) (ujO q gFee neg) b4 e3 e0 f2 b5 b3 c3 e4 c9 b9 d0 b7
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBxb (z:=q) (uiy q b.r0) (u3s q boostT) c3 b9 (uAgv q prices) (BF9003 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z => exact (Or.inr ⟨(LF6123 q J75 jf75 jp75),(LF6124 q J75 jf75 jp75)⟩)) a9 d7 d1 b0 b8 e6 d8 d9 b1 b2 (ujN q gFee pos) e2 b4 e3 e0 c2 b3 (ubz q pos) f4 c8 g4 c4 e4 b6 c9 f6 f7 c5 f8 d0 d6 b7 e5 g6 (uhm q ⟨ht,bad⟩)
  .exact uBxc (z:=q) (uiy q b.r0) (unh q r.bn) b9 c8 (uAgv q prices) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z => exact (Or.inr ⟨(LF6123 q J75 jf75 jp75),(LF6124 q J75 jf75 jp75)⟩)) d7 d1 b0 b8 e6 d8 d9 c6 g3 b1 b2 (ujO q gFee neg) e2 b4 e3 e0 c2 f2 b3 c3 f4 c4 e4 b6 c9 f6 f7 c5 f8 d0 d6 b7 e5 f9 g7 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have e1:=atom17 q failB
   have d1:=atom30 q fine512
   have b0:=udf q b.p15
   have c0:=ue8 q r.r3
   have b8:=udr q b.p10
   have c7:=ud8 q r.r0
   have c1:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=um3 q cut
   have b2:=un3 q mn
   have d2:=uft q boost0
   have b4:=udW q r.dn
   have e7:=uiY q bound
   have e8:=uid q gm
   have f3:=ug3 q jn
   have b5:=ueb q band.cap
   have d4:=uge q lm
   have b3:=udX q b.p9
   have c3:=udY q b.p16
   have c8:=ud3 q b.p8
   have c4:=ueI q band.xx
   have b6:=udh q b.n0
   have b9:=udt q b.n3
   have c5:=uAfx q duo
   have d6:=uAyJ q duo
   have b7:=uyu q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBxd (z:=q) (payR1500019 q failB) (payR856706 q duo) (uz4 q r.r5) (uiE q gn) (uAFg q prices) (atom4817 q failB) (ueh q b.n1) (atom2 q bad3) (uAgv q prices) (uf5 q r.tn) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (atom7 q bad7) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (ufd q r.ha) (ufe q r.sn) (uml q geo.tr.1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z => exact (Or.inr ⟨(LF6123 q J75 jf75 jp75),(LF6124 q J75 jf75 jp75)⟩)) c0 (atom6 q bad6) (uAFD q band) (atom3 q bad4) e1 d1 b0 b8 c7 c1 b1 b2 (ujN q gFee pos) d2 b4 e7 e8 f3 b5 d4 b3 (ubz q pos) c8 c4 b6 b9 c5 d6 b7
   .exact uBxe (z:=q) (payR1500019 q failB) (payR856706 q duo) (atom4817 q failB) (ueh q b.n1) (uAFg q prices) (uAgv q prices) (uej q band.cc) (uf5 q r.tn) (atom2 q bad3) (atom7 q bad7) (BF9041 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl ⟨(LF6121 q T75 (by dsimp only [q];linarith only[tc75]) tp75),(LF6122 q T75 (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z => exact (Or.inr ⟨(LF6123 q J75 jf75 jp75),(LF6124 q J75 jf75 jp75)⟩)) c8 (atom6 q bad6) (uAFD q band) (atom3 q bad4) e1 d1 b0 c0 b8 c7 c1 c6 b1 b2 (ujO q gFee neg) d2 b4 e7 e8 f3 b5 d4 b3 c3 c4 b6 b9 c5 d6 b7
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a9:=atom9 q gate.crossPlus73
   have e1:=atom17 q failB
   have g1:=atom20 q gate.wr72
   have g2:=atom43 q fit.area
   have b0:=udf q b.p15
   have c0:=ue8 q r.r3
   have b8:=udr q b.p10
   have c7:=ud8 q r.r0
   have c1:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=um3 q cut
   have b2:=un3 q mn
   have d2:=uft q boost0
   have b4:=udW q r.dn
   have e9:=ulq q jt
   have c2:=udy q r.un
   have f1:=uiE q gn
   have d3:=ufd q r.ha
   have b5:=ueb q band.cap
   have d4:=uge q lm
   have d5:=ufe q r.sn
   have b3:=udX q b.p9
   have c3:=udY q b.p16
   have c4:=ueI q band.xx
   have f5:=ueC q b.p14
   have b6:=udh q b.n0
   have g5:=uCIo q duo
   have c5:=uAfx q duo
   have b7:=uyu q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBxf (z:=q) (uf5 q r.tn) d3 d5 (udt q b.n3) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (23068672+((-12)*q.x10+((-44)*q.x14+((-27)*q.x15+((-60)*q.x17+(16*q.x18+((-22)*q.x19+((-120)*q.x4+((-112)*q.x5+52*q.x6)))))))))<=0;dsimp only [q];unfold lossE at le;linarith only [le]) (uAgv q prices) a9 e1 g1 g2 b0 c0 b8 c1 b1 b2 (ujN q gFee pos) (ugM q bad) d2 b4 e9 c2 f1 b5 d4 b3 c4 f5 b6 g5 c5 b7
   .exact uBxg (z:=q) e1 g1 g2 b0 c0 c7 c1 c6 b1 b2 (ujO q gFee neg) (ugM q bad) d2 b4 e9 c2 f1 d3 b5 d4 d5 b3 c3 c4 f5 b6 c5 b7
theorem uDfs {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d -> 0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 64 d C S74 -> 0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using duo
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom18 q gate.short63
 have _g0:=guard77x9642 q gate.cross22
 have _g1:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have e6:=atom11 q gate.crossFour73
 have d5:=atom12 q gate.cross3
 have d8:=atom13 q gate.crossEven73
 have d9:=atom19 q gate.short41b
 have e0:=atom20 q gate.wr72
 have c3:=atom65 q triple
 have c0:=udf q b.p15
 have c1:=udr q b.p10
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have c8:=uiy q b.r0
 have e5:=uiz q b.r3
 have b2:=ume q cut
 have b8:=uph q mn
 have c2:=usm q cutX
 have b3:=uARp q mFee
 have e1:=uej q band.cc
 have b4:=udW q (le_refl 0)
 have c6:=uf5 q (le_refl 0)
 have c4:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have d4:=ueb q band.cap
 have b6:=udX q b.p9
 have c7:=udY q b.p16
 have c5:=ud3 q b.p8
 have e2:=uhS q b.p13
 have e3:=ueI q band.xx
 have c9:=ug5 q rfl
 have b7:=udh q b.n0
 have d0:=ueh q b.n1
 have d7:=udt q b.n3
 have d1:=give11 q _s0
 have e4:=give38 q _s
 have d2:=give93 q _s0
 have d3:=uCJw q _s0 rfl
 have b9:=uwx q _s
 have d6:=uAgA q _s
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpG (z:=q) c2 c6 b7 d1 (LF6018 q _s0) a8 d9 c3 c0 c1 b0 b1 b2 b8 b3 (ui2 q gFee pos) (ugS q bad) b4 c4 b5 d4 b6 c5 c9 d7 d3 b9
  .exact uBpH (z:=q) e1 c6 e3 b7 d1 (LF6018 q _s0) a8 d9 c3 c0 c1 b0 b1 b2 b8 b3 (ui3 q gFee neg) (ugS q bad) b4 c4 b5 d4 b6 c5 c9 d7 d3 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpI (z:=q) d0 (uAxf q _s) (LF6018 q _s0) (BF9015 q band) (BF9016 q band) b8 _g (give59 q _s) e0 c3 c0 c1 b0 b1 b2 c2 b3 (ui2 q gFee pos) (uf9 q bad) b4 c4 b5 d4 b6 (ubz q pos) c5 b7 d2 b9
  .exact uBpJ (z:=q) c2 d0 (uAxf q _s) (LF6018 q _s0) (BF9015 q band) (BF9016 q band) c8 b8 _g c7 (give59 q _s) e0 c3 c0 c1 b0 b1 b2 b3 (ui3 q gFee neg) (uf9 q bad) e1 b4 c4 b5 d4 b6 c5 e3 b7 d2 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpK (z:=q) d1 (LF6018 q _s0) d5 (atom34 q bad) c3 c0 c1 b0 b1 b2 b8 c2 b3 (ui2 q gFee pos) b4 c4 b5 b6 c5 c9 b7 d7 d3 b9 d6
  .exact uBpL (z:=q) d1 (LF6018 q _s0) d5 (atom34 q bad) c3 c0 c1 b0 b1 c8 b2 b8 c2 b3 (ui3 q gFee neg) b4 c4 b5 b6 c7 c9 b7 d7 d3 b9 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpN (z:=q) _g (LF6018 q _s0) a9 e0 c3 c0 c1 b0 b1 b2 b8 b3 (ui2 q gFee pos) (ugA q bad) b4 c6 b5 d4 b6 c5 c9 b7 d3 b9
  .exact uBpO (z:=q) _g (LF6018 q _s0) a9 e0 c3 c0 c1 b0 b1 c8 b2 b8 b3 (ui3 q gFee neg) (ugA q bad) b4 c6 b5 d4 b6 c7 c9 b7 d3 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpP (z:=q) (give59 q _s) (uAxf q _s) (LF6018 q _s0) (uCFM q band) (BF8022 q band) d5 (uoP q b.r1) c7 e2 d0 _g1 d8 c3 c0 c1 b0 b1 b2 b8 c2 b3 (ui2 q gFee pos) (ugL q bad) b4 c6 b5 d4 b6 c5 b7 d2 b9
  .exact uBpQ (z:=q) c8 (give59 q _s) (uAxf q _s) (LF6018 q _s0) (uCFM q band) (BF8022 q band) d5 (uoP q b.r1) c7 e2 d0 _g1 d8 c3 c0 c1 b0 b1 b2 b8 c2 b3 (ui3 q gFee neg) (ugL q bad) b4 c6 b5 d4 b6 c5 b7 d2 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpR (z:=q) d8 (LF6018 q _s0) d5 c3 c0 c1 b0 b1 b2 b8 c2 b3 (ui2 q gFee pos) (ugK q bad) b4 c4 b5 d4 b6 c5 c9 b7 d3 b9 d6
  .exact uBpS (z:=q) d8 (LF6018 q _s0) d5 c3 c0 c1 b0 b1 c8 b2 b8 c2 b3 (ui3 q gFee neg) (ugK q bad) b4 c4 b5 d4 b6 c7 c9 b7 d3 b9 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpT (z:=q) d1 (LF6018 q _s0) d5 c3 c0 c1 b0 b1 b2 b8 c2 b3 (ui2 q gFee pos) (ugJ q bad) b4 c4 b5 b6 c5 c9 b7 d7 d3 b9 d6
  .exact uBpU (z:=q) d1 (LF6018 q _s0) d5 c3 c0 c1 b0 b1 c8 b2 b8 c2 b3 (ui3 q gFee neg) (ugJ q bad) b4 c4 b5 b6 c7 c9 b7 d7 d3 b9 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpV (z:=q) b1 c2 c6 b9 (uAxf q _s) (LF6018 q _s0) a9 d9 e0 c3 c0 c1 b0 b2 b8 b3 (ui2 q gFee pos) (ugC q bad) b4 c4 b5 b6 (ubz q pos) c5 c9 b7 e4 d3
  .exact uBpW (z:=q) c6 e3 b9 (uAxf q _s) (LF6018 q _s0) a9 d9 e0 c3 c0 c1 b0 b1 b2 b3 (ui3 q gFee neg) (ugC q bad) e1 b4 c4 b5 b6 c5 c9 b7 e4 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpY (z:=q) d0 (uAxf q _s) d5 d8 c3 b0 b1 c8 b2 b8 c2 b3 (ui2 q gFee pos) (ugE q bad) b4 b5 b6 (ubz q pos) c7 b7 d1 e4 d2 b9
  .exact uBpZ (z:=q) d0 (uAxf q _s) d5 d8 c3 b0 b1 c8 e5 b2 b8 c2 b3 (ui3 q gFee neg) (ugE q bad) b4 b5 b6 c7 e2 b7 d1 e4 d2 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuE (z:=q) (uAxf q _s) d9 c3 c0 c1 b0 b1 c8 b2 b8 c2 b3 (ui2 q gFee pos) (ugB q bad) b4 c6 b5 b6 c7 b7 d0 d1 d2
  .exact uBuF (z:=q) (uAxf q _s) d9 c3 c0 c1 b0 b1 c8 b2 b8 c2 b3 (ui3 q gFee neg) (ugB q bad) b4 c6 b5 b6 c7 b7 d0 d1 d2
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBpa (z:=q) (atom4822 q badx23) (LF6181 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF6182 q (by simpa only [q,mul_zero,add_zero] using duo)) _g0 _g c6 e1 (BF9019 q band) b1 b9 a9 (uAxf q _s) (LF5221 q _s1) (ulDWide q b.n3 badx23) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d9 e0 c3 c0 c1 b0 b2 b8 c2 b3 (ui2 q gFee pos) (uhRWide q b.n3 badx6) b4 c4 b5 b6 (ubz q pos) c5 b7 d0 d2
  .exact uBpb (z:=q) (atom4822 q badx23) _g0 (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (LF6181 q _s) c6 (LF6182 q _s0) (give59 q _s) (ueC q b.p14) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9056 q band) (BF9005 q band) b8 c2 b9 a9 (uAxf q _s) (LF5221 q _s1) (ulDWide q b.n3 badx23) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d9 e0 c3 c0 c1 b0 b1 b2 b3 (ui3 q gFee neg) (uhRWide q b.n3 badx6) e1 b4 c4 b5 b6 c5 e3 b7 d0 d2
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBpc (z:=q) c4 (uAxf q _s) d6 c5 d0 d5 d8 c3 b0 b1 c8 b2 b8 c2 b3 (ui2 q gFee pos) (ugj q badL) b4 c6 b5 b6 (ubz q pos) c7 b7 d1 d2 b9
  .exact uBpd (z:=q) c4 (uAxf q _s) d6 (uwd q b.r2) (uoP q b.r1) d0 d5 d8 c3 b0 b1 c8 e5 b2 b8 c2 b3 (ui3 q gFee neg) (ugj q badL) b4 c6 b5 b6 c7 e2 b7 d1 d2 b9
theorem uCYf {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d -> 0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 64 d C S74 -> 0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 64 d C -> 0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f7:=atom11 q gate.crossFour73
 have f4:=atom19 q gate.short41b
 have c2:=atom65 q triple
 have b0:=udf q b.p15
 have d4:=ue8 q r.r3
 have b4:=udr q b.p10
 have c3:=ud8 q r.r0
 have d5:=uen q r.r4
 have d0:=ueo q b.p11
 have d1:=ueR q b.p17
 have b7:=ueE q r.r6
 have b1:=ume q cut
 have d2:=uph q mn
 have e0:=usm q cutX
 have b5:=uARp q mFee
 have c4:=uej q band.cc
 have b6:=udW q r.dn
 have e1:=ujr q hoff
 have c7:=uf5 q r.tn
 have d6:=ugu q r.ht
 have c8:=udy q r.un
 have f5:=ujs q r.ixn
 have e7:=ufd q r.ha
 have c5:=ueb q band.cap
 have e9:=ufe q r.sn
 have b2:=udX q b.p9
 have b8:=udY q b.p16
 have b9:=ud3 q b.p8
 have d8:=ueI q band.xx
 have e2:=ug5 q rfl
 have c0:=udh q b.n0
 have d3:=ueh q b.n1
 have b3:=udt q b.n3
 have c9:=give11 q duo
 have f0:=give38 q prices
 have f6:=give93 q duo
 have e3:=uAxW q duo
 have c1:=uwx q prices
 have d9:=uAy7 q duo
 have c6:=uAgw q duo
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBxh (z:=q) (payR950011 q gate.ex78x11) _g0 c2 b0 d4 c3 d5 b7 b1 d2 e0 b5 (ui2 q gFee pos) (ugDOld77 q mv.tn bad) d6 c8 e7 c5 e9 b2 b8 c0 d3 b3 c9 c1
  .exact uBxi (z:=q) (payR950011 q gate.ex78x11) _g0 c2 b0 d4 c3 d5 b7 b1 d2 e0 b5 (ui3 q gFee neg) (ugDOld77 q mv.tn bad) d6 c8 e7 c5 e9 b2 b8 c0 d3 b3 c9 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBxj (z:=q) f4 c2 b0 b4 d0 d1 b1 d2 (ui2 q gFee pos) (ugb q bad) b6 e1 c7 c5 b2 b9 e2 d3 b3 c1
  .exact uAtw (z:=q) f4 c2 b0 b4 d0 d1 b7 b1 d2 (ui3 q gFee neg) (ugb q bad) b6 e1 c7 f5 c5 b2 b8 e2 d3 b3 c1
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBxk (z:=q) (payR701923 q prices) (LF6018 q duo) c2 b0 b4 d0 b1 e0 b5 (ui2 q gFee pos) c4 b6 c7 c8 c5 b2 b9 d8 d3 b3 c9 f0 e3 c1 d9 c6 (uhm q ⟨ht,bad⟩)
  .exact uBxl (z:=q) c0 c2 b0 b4 d0 d1 b1 b5 (ui3 q gFee neg) c4 b6 e1 c7 c8 b2 b9 d8 e2 d3 b3 c9 f0 f6 c1 d9 c6 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have f3:=atom17 q failB
   have c2:=atom65 q triple
   have b0:=udf q b.p15
   have d4:=ue8 q r.r3
   have b4:=udr q b.p10
   have c3:=ud8 q r.r0
   have d5:=uen q r.r4
   have b7:=ueE q r.r6
   have b1:=ume q cut
   have b5:=uARp q mFee
   have e4:=uft q boost0
   have c4:=uej q band.cc
   have b6:=udW q r.dn
   have e5:=uiY q bound
   have e6:=uid q gm
   have c7:=uf5 q r.tn
   have d7:=ug3 q jn
   have e8:=uge q lm
   have b2:=udX q b.p9
   have b8:=udY q b.p16
   have b9:=ud3 q b.p8
   have d8:=ueI q band.xx
   have c0:=udh q b.n0
   have b3:=udt q b.n3
   have c9:=give11 q duo
   have e3:=uAxW q duo
   have d9:=uAy7 q duo
   have c6:=uAgw q duo
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBxm (z:=q) (payR1500019 q failB) (payR851476 q duo) (uz4 q r.r5) (uk5 q r.r7) (umJ q ln) (atom4817 q failB) (atom4818 q bad8) (atom4821 q bad11) (uph q mn) (usm q cutX) (atom6 q bad6) (atom7 q bad7) (LF6018 q duo) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (uwx q prices) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) c3 b7 b8 (ueR q b.p17) (uoP q b.r1) (BF9019 q band) (ug9 q b.p12) c7 b9 (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (ujr q hoff) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (ug5 q rfl) (BF8003 q geo.tr.1) (atom0 q bad5) (atom2 q bad3) f3 c2 b0 d4 b4 d5 b1 b5 (ui2 q gFee pos) e4 c4 b6 e5 e6 d7 e8 b2 d8 c0 b3 c9 e3 d9 c6
   .exact uBxn (z:=q) (payR851476 q duo) (umJ q ln) (atom4817 q failB) (atom4821 q bad11) (boost77x152233 q duo) b4 c0 (atom6 q bad6) (atom7 q bad7) (LF6018 q duo) (BF9019 q band) (atom0 q bad5) (atom2 q bad3) f3 c2 b0 d4 c3 d5 b7 b1 b5 (ui3 q gFee neg) e4 c4 b6 e5 e6 c7 d7 e8 b2 b8 b9 d8 b3 c9 d9 c6
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have f2:=atom10 q gate.crossFour68
   have c2:=atom65 q triple
   have b0:=udf q b.p15
   have b4:=udr q b.p10
   have c3:=ud8 q r.r0
   have d0:=ueo q b.p11
   have d1:=ueR q b.p17
   have b7:=ueE q r.r6
   have b1:=ume q cut
   have d2:=uph q mn
   have b5:=uARp q mFee
   have c4:=uej q band.cc
   have b6:=udW q r.dn
   have d6:=ugu q r.ht
   have c8:=udy q r.un
   have d7:=ug3 q jn
   have c5:=ueb q band.cap
   have b2:=udX q b.p9
   have b8:=udY q b.p16
   have b9:=ud3 q b.p8
   have c0:=udh q b.n0
   have b3:=udt q b.n3
   have f1:=uCJx q duo
   have c1:=uwx q prices
   have c6:=uAgw q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBxo (z:=q) (ue8 q r.r3) (usm q cutX) (ufd q r.ha) (ufe q r.sn) (give38 q prices) (uAy7 q duo) (by change (-1)*q.back<=0;dsimp only [q];linarith only [mv.bn]) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (LF6018 q duo) (uen q r.r4) b7 (uft q boost0) c4 b8 (ueI q band.xx) (ug5 q rfl) (give11 q duo) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCJw q duo rfl) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) f2 c2 b0 b4 c3 d0 d1 b1 d2 b5 (ui2 q gFee pos) (ugM q bad) b6 d6 c8 d7 c5 b2 b9 c0 b3 f1 c1 c6
   .exact uBxp (z:=q) (ufd q r.ha) (ufe q r.sn) (give38 q prices) (uAy7 q duo) (by change (-1)*q.back<=0;dsimp only [q];linarith only [mv.bn]) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (LF6018 q duo) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ueI q band.xx) (ug5 q rfl) (give11 q duo) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCJw q duo rfl) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) f2 c2 b0 b4 c3 d1 b7 b1 b5 (ui3 q gFee neg) (ugM q bad) c4 b6 d6 c8 d7 c5 b2 b8 b9 c0 b3 f1 c1 c6
theorem uDft {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d -> 0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 64 d C S74 -> 0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 64 d C -> 0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using duo
 have _s0:=by simpa only [q,shift76] using prices
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom18 q gate.short63
 have _g0:=guard77x9642 q gate.cross22
 have _g1:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have e4:=atom11 q gate.crossFour73
 have d5:=atom12 q gate.cross3
 have d9:=atom13 q gate.crossEven73
 have d7:=atom19 q gate.short41b
 have d8:=atom20 q gate.wr72
 have c4:=atom65 q triple
 have b9:=udf q b.p15
 have c0:=udr q b.p10
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have c6:=uiy q b.r0
 have e0:=uiz q b.r3
 have b2:=ume q cut
 have b3:=uph q mn
 have b4:=usm q cutX
 have e2:=u1h q b.cor
 have b5:=udW q (le_refl 0)
 have d2:=uf5 q (le_refl 0)
 have c2:=ui6 q ht
 have b6:=udy q (le_refl 0)
 have c3:=ueb q band.cap
 have b7:=udX q b.p9
 have c7:=udY q b.p16
 have d1:=ud3 q b.p8
 have e1:=uhS q b.p13
 have c9:=ug5 q rfl
 have b8:=udh q b.n0
 have d3:=ueh q b.n1
 have c8:=udt q b.n3
 have d6:=give59 q _s0
 have d0:=give94 q _s rfl
 have e3:=uCKO q _s1
 have c5:=uAxf q _s0
 have c1:=uwx q _s0
 have d4:=uAgA q _s0
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpe (z:=q) (give38 q _s0) (give95 q _s) a8 d7 c4 b9 c0 b0 b1 b2 b3 b4 (uxe q mFee pos) (ui2 q gFee pos) (ugS q bad) b5 c2 b6 c3 b7 d1 c9 c8 d0 c1
  .exact uBpf (z:=q) (give38 q _s0) (give95 q _s) a8 d7 c4 b9 c0 b0 b1 c6 b2 b3 b4 (uxf q mFee neg) (ui3 q gFee neg) (ugS q bad) b5 c2 b6 c3 b7 c7 c9 c8 d0 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpg (z:=q) b1 b4 _g c5 c1 d2 (ueC q b.p14) (BF9015 q band) (BF9016 q band) d8 c4 b9 c0 b0 b2 b3 (ui2 q gFee pos) (uf9 q bad) b5 c2 b6 c3 b7 (ubz q pos) d1 b8 d3 d6
  .exact uBph (z:=q) b4 _g c5 c1 d2 (ueC q b.p14) (BF9015 q band) (BF9016 q band) d8 c4 b9 c0 b0 b1 c6 b2 b3 (ui3 q gFee neg) (uf9 q bad) b5 c2 b6 c3 b7 c7 b8 d3 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpj (z:=q) (give95 q _s) d5 (atom34 q bad) c4 b9 c0 b0 b1 b2 b3 b4 (uxe q mFee pos) (ui2 q gFee pos) b5 c2 b6 c3 b7 d1 c9 b8 c8 d0 d4
  .exact uBpk (z:=q) (give95 q _s) d5 (atom34 q bad) c4 b9 c0 b0 b1 c6 b2 b3 b4 (uxf q mFee neg) (ui3 q gFee neg) b5 c2 b6 c3 b7 c7 c9 b8 c8 d0 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpl (z:=q) a8 d7 (give38 q _s0) c5 (uCFM q band) (BF8022 q band) (give95 q _s) a9 d8 c4 b9 c0 b0 b1 b2 b3 b4 (uxe q mFee pos) (ui2 q gFee pos) (ugA q bad) b5 d2 b6 c3 b7 d1 c9 b8 d0 c1
  .exact uBpm (z:=q) a8 d7 (give38 q _s0) c5 (uCFM q band) (BF8022 q band) (give95 q _s) a9 d8 c4 b9 c0 b0 b1 c6 b2 b3 b4 (uxf q mFee neg) (ui3 q gFee neg) (ugA q bad) b5 d2 b6 c3 b7 c7 c9 b8 d0 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpn (z:=q) (payR1400016 q gate.crossRear9) (payR1646990 q _s0) (payR950001 q gate.ex78x1) (ueC q b.p14) c5 (uCFM q band) (BF8022 q band) d5 b4 d2 d4 _g1 d9 c4 b9 c0 b0 b1 b2 b3 (ui2 q gFee pos) (ugL q bad) b5 b6 c3 b7 d1 b8 d3 d6 c1
  .exact uBpo (z:=q) (payR1400016 q gate.crossRear9) (payR1646990 q _s0) (payR950001 q gate.ex78x1) (ueC q b.p14) c5 (uCFM q band) (BF8022 q band) d5 b4 d2 d4 _g1 d9 c4 b9 c0 b0 b1 c6 b2 b3 (ui3 q gFee neg) (ugL q bad) b5 b6 c3 b7 c7 b8 d3 d6 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpp (z:=q) (give95 q _s) d5 c4 b9 c0 b0 b1 b2 b3 b4 (uxe q mFee pos) (ui2 q gFee pos) (ugK q bad) b5 c2 b6 c3 b7 d1 c9 b8 d0 c1 d4
  .exact uBpq (z:=q) (give95 q _s) d5 c4 b9 c0 b0 b1 c6 b2 b3 b4 (uxf q mFee neg) (ui3 q gFee neg) (ugK q bad) b5 c2 b6 c3 b7 c7 c9 b8 d0 c1 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpr (z:=q) (give95 q _s) d5 c4 b9 c0 b0 b1 b2 b3 b4 (uxe q mFee pos) (ui2 q gFee pos) (ugJ q bad) b5 c2 b6 c3 b7 d1 c9 b8 c8 d0 d4
  .exact uBps (z:=q) (give95 q _s) d5 c4 b9 c0 b0 b1 c6 b2 b3 b4 (uxf q mFee neg) (ui3 q gFee neg) (ugJ q bad) b5 c2 b6 c3 b7 c7 c9 b8 c8 d0 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpu (z:=q) (payR1400003 q gate.short63) (payR1646990 q _s0) d7 d2 c8 c5 (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (BF9015 q band) (BF9016 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl (LF6071 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75))) | d => exact (Or.inr (Or.inl (LF6072 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75)))) | z => exact (Or.inr (Or.inr (LF6073 q J75 jf75 (by simpa only [q,shift76] using jp75))))) b1 (give95 q _s) a9 d8 c4 b9 c0 b0 b2 b3 b4 (uxe q mFee pos) (ui2 q gFee pos) (ugC q bad) b5 c2 b6 c3 b7 (ubz q pos) d1 c9 b8 d0 c1
  .exact uBpv (z:=q) (payR1400003 q gate.short63) (payR1646990 q _s0) d7 d2 (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) d1 c8 c5 (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (BF9015 q band) (BF9016 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl (LF6071 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75))) | d => exact (Or.inr (Or.inl (LF6072 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75)))) | z => exact (Or.inr (Or.inr (LF6073 q J75 jf75 (by simpa only [q,shift76] using jp75))))) (give95 q _s) a9 d8 c4 b9 c0 b0 b1 c6 b2 b3 b4 (uxf q mFee neg) (ui3 q gFee neg) (ugC q bad) b5 c2 b6 c3 b7 c7 c9 b8 d0 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpw (z:=q) d9 c4 b0 b1 c6 b2 b3 b4 (ui2 q gFee pos) e2 (ugE q bad) b5 b6 b7 (ubz q pos) c7 b8 d3 c8 c5 c1
  .exact uBpx (z:=q) d9 c4 b0 b1 c6 e0 b2 b3 b4 (ui3 q gFee neg) e2 (ugE q bad) b5 b6 b7 c7 e1 b8 d3 c8 c5 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtg (z:=q) d7 c4 b9 c0 b0 b1 c6 b2 b3 b4 (ui2 q gFee pos) (ugB q bad) b5 c2 b6 b7 c7 b8 c8 c5 c1
  .exact uAth (z:=q) d7 c4 b0 b1 c6 e0 b2 b3 b4 (ui3 q gFee neg) (ugB q bad) b5 c2 b6 b7 c7 e1 b8 c8 c5 c1
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBpy (z:=q) b4 c5 (atom4822 q badx23) (atom4824 q bad75) (LF6181 q (by simpa only [q,mul_zero,add_zero] using prices)) _g0 _g (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (BF9019 q band) b1 d2 d3 a9 (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (LF5221 q _s1) d8 c4 b9 c0 b0 b2 b3 (ui2 q gFee pos) (ulDWide q b.n3 badx23) b5 c2 b6 c3 b7 (ubz q pos) d1 b8 d6 e3 c1
  .exact uBpz (z:=q) b4 (atom4822 q badx23) (atom4824 q bad75) _g0 c5 (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (LF6181 q _s0) (ueC q b.p14) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9056 q band) (BF9005 q band) d2 d3 a9 (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (LF5221 q _s1) d8 c4 b9 c0 b0 b1 b2 b3 (ui3 q gFee neg) (ulDWide q b.n3 badx23) b5 c2 b6 c3 b7 d1 b8 d6 e3 c1
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBp0 (z:=q) b9 c0 d5 d4 d9 c4 b0 b1 c6 b2 b3 b4 (ui2 q gFee pos) (ugj q badL) b5 c2 b6 b7 (ubz q pos) c7 b8 d3 c8 c5 c1
  .exact uBp1 (z:=q) (payR704606 q _s0) d5 d4 d9 c4 b0 b1 c6 e0 b2 b3 b4 (ui3 q gFee neg) (ugj q badL) b5 c2 b6 b7 c7 e1 b8 d3 c8 c5 c1
theorem uCYg {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d -> 0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 64 d C S74 -> 0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 64 d C -> 0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=atom11 q gate.crossFour73
 have _g1:=atom9 q gate.crossPlus73
 have _g2:=atom8 q gate.cross15
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f1:=atom10 q gate.crossFour68
 have f8:=atom19 q gate.short41b
 have i1:=atom20 q gate.wr72
 have c0:=atom65 q triple
 have b0:=udf q b.p15
 have c6:=ue8 q r.r3
 have d1:=udr q b.p10
 have d6:=ug9 q b.p12
 have c1:=ud8 q r.r0
 have c7:=uen q r.r4
 have d7:=ueo q b.p11
 have c2:=ueR q b.p17
 have b9:=ueE q r.r6
 have b4:=ume q cut
 have b5:=uph q mn
 have g6:=unh q r.bn
 have d4:=uej q band.cc
 have b6:=udW q r.dn
 have g7:=ujr q hoff
 have e6:=uf5 q r.tn
 have e7:=ugu q r.ht
 have d2:=udy q r.un
 have g8:=ujs q r.ixn
 have c8:=ufd q r.ha
 have c3:=ueb q band.cap
 have d0:=ufe q r.sn
 have b1:=udX q b.p9
 have b7:=udY q b.p16
 have d9:=uiN q b.p16
 have c4:=ud3 q b.p8
 have e9:=ujf q b.p13
 have h0:=ug5 q rfl
 have b3:=udh q b.n0
 have c5:=ueh q b.n1
 have b2:=udt q b.n3
 have f3:=give59 q prices
 have f4:=uAw3 q duo
 have b8:=uwx q prices
 have d3:=uAUC q duo
 have e0:=uml q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtx (z:=q) _g0 (ueC q b.p14) (uCFM q band) (BF8022 q band) f1 f8 c0 b0 c6 c1 c7 b9 b4 b5 (ui2 q gFee pos) (ugDOld77 q mv.tn bad) e7 d2 c8 c3 d0 b1 b7 b3 c5 b2 b8
  .exact uAty (z:=q) _g0 (ueC q b.p14) (uCFM q band) (BF8022 q band) f1 f8 c0 b0 c6 c1 c7 b9 b4 b5 (ui3 q gFee neg) (ugDOld77 q mv.tn bad) e7 d2 c8 c3 d0 b1 b7 b3 c5 b2 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBxq (z:=q) f8 c0 b0 d1 d7 c2 b4 b5 (ui2 q gFee pos) (ugb q bad) b6 d2 c3 b1 c4 c5 b2 f3 b8
  .exact uBxr (z:=q) f8 c0 b0 d1 d7 c2 b9 b4 b5 (ui3 q gFee neg) (ugb q bad) b6 d2 g8 c3 b1 b7 c5 b2 f3 b8
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBxs (z:=q) (payR700002 q prices) _g2 _g1 (urv q r.r2) (uqA q b.hz) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (uoP q b.r1) (ueC q b.p14) (uAxf q prices) e0 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) (BF9008 q band) (BF9021 q band) (BF9009 q band) (BF9004 q band) (BF9019 q band) (BF9005 q band) (u3s q boostT) b3 f3 b8 d4 (ueI q band.xx) b2 (uAy9 q duo) (usm q (band.cut64x73 rfl).2) (uwd q b.r2) (uiy q b.r0) b7 (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF5069j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5070j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5071j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF5072j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5073j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF5074j q J75 jf75 jp75)))) (BF8017 q band) (BF8018 q band) (BF8019 q band) i1 c0 b0 d1 d6 d7 c2 b4 b5 (uxe q mFee pos) (ui2 q gFee pos) g6 b6 g7 e6 d2 c3 b1 (ubz q pos) d9 c4 e9 h0 c5 f4 d3 e0 (utf q ⟨ht,bad⟩)
  .exact uBxt (z:=q) (payR700002 q prices) _g2 _g1 (uqA q b.hz) (give38 q prices) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (uAxf q prices) d6 (uiz q b.r3) d9 (uwd q b.r2) e0 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) (BF9008 q band) (BF9004 q band) (BF9019 q band) (BF9005 q band) (uiy q b.r0) (u3s q boostT) g7 h0 b3 b8 f1 c4 (ueI q band.xx) (ueC q b.p14) b2 (give95 q duo) (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) f3 (uAy9 q duo) (BF8020 q mv.roof.sh) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF5069j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF5070j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF5071j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF5072j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF5073j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF5074j q J75 jf75 jp75)))) (BF8017 q band) (BF8021 q band) (BF8018 q band) (BF8019 q band) i1 c0 b0 d1 d7 c2 b9 b4 b5 (uxf q mFee neg) (ui3 q gFee neg) g6 d4 b6 e6 d2 g8 c3 b1 b7 c5 f4 d3 (utf q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .obtain ⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have cuts:=c64 rfl
    have jetE:JB+2*cash<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
    have gCash:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have mCash:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have triple:=band.triple64x73 rfl
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have e1:=atom17 q failB
    have c0:=atom65 q triple
    have f7:=urv q r.r2
    have b0:=udf q b.p15
    have c6:=ue8 q r.r3
    have e2:=uz4 q r.r5
    have d6:=ug9 q b.p12
    have c1:=ud8 q r.r0
    have c7:=uen q r.r4
    have c2:=ueR q b.p17
    have b9:=ueE q r.r6
    have e3:=uApP q cashmin
    have b4:=ume q cut
    have b5:=uph q mn
    have g5:=uApT q jetE
    have f2:=uft q boost0
    have e4:=u3s q boostT
    have d4:=uej q band.cc
    have b6:=udW q r.dn
    have d5:=uiY q bound
    have e5:=uid q gm
    have e6:=uf5 q r.tn
    have e8:=uiE q gn
    have c8:=ufd q r.ha
    have c9:=ug3 q jn
    have d8:=uge q lm
    have d0:=ufe q r.sn
    have b1:=udX q b.p9
    have b7:=udY q b.p16
    have d9:=uiN q b.p16
    have c4:=ud3 q b.p8
    have e9:=ujf q b.p13
    have f0:=ueC q b.p14
    have b3:=udh q b.n0
    have c5:=ueh q b.n1
    have b2:=udt q b.n3
    have h4:=uCIl q jetPay
    have h5:=uCKU q jetPay
    have i4:=uCKV q jetPay
    have f4:=uAw3 q duo
    have h7:=uCKf q jetPay
    have i5:=uCKj q jetPay
    have h8:=uCKk q jetPay
    have b8:=uwx q prices
    have f5:=uAy9 q duo
    have d3:=uAUC q duo
    have f6:=uqG q geo.tr.1
    have i0:=uCFM q band
    have f9:=uCFN q band
    have g1:=uCFO q cuts
    have g2:=uCFP q cuts
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact uBxy (z:=q) (payR800008 q jetPay) (payR800086 q jetPay) (uADr q r.r1) b9 (uk5 q r.r7) b7 (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (atom4817 q failB) (atom4818 q bad8) (atom4819 q bad9) (udr q b.p10) (uml q geo.tr.1) f6 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9008 q band) (BF9019 q band) (BF9005 q band) (ujs q r.ixn) (unh q r.bn) (udy q r.un) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (LF5098 q jetPay) (uml q geo.tr.1) f6 g1 g2 (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8022 q band) (BF8025 q band) (BF8026 q band) (BF8023 q band) (BF8027 q gate.crossCubic) (BF8017 q band) (BF8019 q band) (BF8028 q band) (BF8029 q (c64 rfl)) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) e1 c0 f7 b0 c6 e2 d6 c1 c7 c2 e3 b4 b5 (uxe q mFee pos) (ui2 q gFee pos) g5 f2 e4 (uAZp q mCash pos) (uAZq q gCash pos) d4 b6 d5 e5 e6 e8 c8 c9 d8 d0 b1 (ubz q pos) d9 c4 e9 f0 b3 c5 b2 h4 h5 i4 f4 h7 i5 h8 b8 f5 i0 f9 f6 g1
    .exact uBxz (z:=q) (payR1500019 q failB) (payR1646990 q prices) (payR1900011 q jetPay) (payR2100014 q failB) (payR3050018 q mv.base53.r7) (payR5000700 q jetPay) (payR5001001 q jetPay) (payR5001100 q jetPay) (payR5001300 q jetPay) (payR700002 q prices) (payR700286 q prices) (payR702763 q prices) (payR800008 q jetPay) (payR800009 q jetPay) (payR800086 q jetPay) (jointPrice64x78 q band) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (atom4817 q failB) (atom4818 q bad8) (atom4819 q bad9) c2 (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) d9 (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) e2 (uml q geo.tr.1) (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9004 q band) (BF9005 q band) (udy q r.un) c4 (ujs q r.ixn) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (unh q r.bn) f0 (atom46 q fit.high) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (ueI q band.xx) f5 (uAxf q prices) (udr q b.p10) f2 (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (LF5098 q jetPay) (LF5124 q jetPay) (BF8022 q band) (BF8030 q band) (BF8025 q band) (BF8026 q band) (BF8017 q band) (BF8021 q band) (BF8018 q band) (BF8031 q band) (BF8029 q (c64 rfl)) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) e1 c0 b0 c6 c1 c7 b9 e3 b4 b5 (uxf q mFee neg) (ui3 q gFee neg) g5 e4 (uApU q gCash neg) d4 b6 d5 e5 e6 e8 c8 c9 d8 d0 b1 b7 b3 c5 b2 h4 h5 h7 h8 b8 d3 f9 g2
   | d =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    have jetD:JB+cash<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have cut:=band.cutAll73 (by decide)
    norm_num at cut
    have triple:=band.triple64x73 rfl
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have e1:=atom17 q failB
    have c0:=atom65 q triple
    have f7:=urv q r.r2
    have b0:=udf q b.p15
    have c6:=ue8 q r.r3
    have e2:=uz4 q r.r5
    have d6:=ug9 q b.p12
    have c1:=ud8 q r.r0
    have c7:=uen q r.r4
    have c2:=ueR q b.p17
    have b9:=ueE q r.r6
    have e3:=uApP q cashmin
    have b4:=ume q cut
    have b5:=uph q mn
    have g4:=uApS q jetD
    have e4:=u3s q boostT
    have b6:=udW q r.dn
    have d5:=uiY q bound
    have e8:=uiE q gn
    have c8:=ufd q r.ha
    have c9:=ug3 q jn
    have c3:=ueb q band.cap
    have d8:=uge q lm
    have d0:=ufe q r.sn
    have b1:=udX q b.p9
    have b7:=udY q b.p16
    have d9:=uiN q b.p16
    have c4:=ud3 q b.p8
    have e9:=ujf q b.p13
    have b3:=udh q b.n0
    have b2:=udt q b.n3
    have h6:=uCKW q jetPay
    have e0:=uml q geo.tr.1
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact uBxw (z:=q) (payR1500019 q failB) (payR701833 q prices) (payR806834 q jetPay) (atom10 q gate.crossFour68) (uADr q r.r1) (uk5 q r.r7) (unh q r.bn) (ugu q r.ht) (udy q r.un) (uAxf q prices) (uAUC q duo) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (LF6189i q jetPay) (atom4817 q failB) (atom4818 q bad8) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (ueC q b.p14) (BF9015 q band) (BF9019 q band) b0 c1 b9 (uoP q b.r1) (uft q boost0) b1 b7 (uwx q prices) (uAy9 q duo) (atom2 q bad3) (udr q b.p10) (atom6 q bad6) (LF5073 q jetPay) (uf5 q r.tn) (ueh q b.n1) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (LF5088 q jetPay) (uej q band.cc) (ueI q band.xx) (LF5072 q jetPay) (usm q (band.cut64x73 rfl).2) (uCFM q band) (uCFO q (c64 rfl)) (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8022 q band) (BF8023 q band) (atom0 q bad5) (atom1 q bad1) (atom7 q bad7) e1 c0 f7 c6 e2 d6 c7 c2 e3 b4 b5 (uxe q mFee pos) (ui2 q gFee pos) g4 e4 b6 d5 e8 c8 c9 c3 d8 d0 (ubz q pos) d9 c4 e9 b3 b2 h6 e0
    .exact uBxx (z:=q) (payR1500019 q failB) (payR1646990 q prices) (payR700002 q prices) (payR702763 q prices) (payR807760 q jetPay) (atom8 q gate.cross15) (uk5 q r.r7) (ugu q r.ht) (uAxf q prices) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (atom4817 q failB) (atom4818 q bad8) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (usm q (band.cut64x73 rfl).2) c2 (uft q boost0) (uAy9 q duo) (uCFM q band) (uCFO q (c64 rfl)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9004 q band) (BF9019 q band) (udr q b.p10) (uej q band.cc) (atom6 q bad6) (uwx q prices) (LF5073 q jetPay) (ueC q b.p14) (uf5 q r.tn) c4 (ueh q b.n1) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (atom2 q bad3) (LF5088 q jetPay) (ueI q band.xx) (LF5072 q jetPay) e2 d6 (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) e0 (uCFM q band) (uCFN q band) (uCFO q (c64 rfl)) (BF8020 q mv.roof.sh) (BF8022 q band) (BF8017 q band) (BF8021 q band) (BF8018 q band) (BF8019 q band) (BF8024 q band) (atom0 q bad5) (atom1 q bad1) (atom7 q bad7) e1 c0 b0 c6 c1 c7 b9 e3 b4 b5 (uxf q mFee neg) (ui3 q gFee neg) g4 e4 b6 d5 e8 c8 c9 c3 d8 d0 b1 b7 b3 b2 h6
   | z =>
    obtain ⟨cash,cashmin,cashlo,g0,je,jd,m0,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:Site74:=⟨JB,back,boost,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have triple:=band.triple64x73 rfl
    have gFee:=rebate.1.1
    norm_num at gFee
    have mFee:=rebate.1.2
    norm_num at mFee
    have e1:=atom17 q failB
    have c0:=atom65 q triple
    have b0:=udf q b.p15
    have c6:=ue8 q r.r3
    have d1:=udr q b.p10
    have c1:=ud8 q r.r0
    have c7:=uen q r.r4
    have b9:=ueE q r.r6
    have f2:=uft q boost0
    have d4:=uej q band.cc
    have b6:=udW q r.dn
    have d5:=uiY q bound
    have e5:=uid q gm
    have c8:=ufd q r.ha
    have c9:=ug3 q jn
    have i2:=umJ q ln
    have d8:=uge q lm
    have d0:=ufe q r.sn
    have b1:=udX q b.p9
    have b7:=udY q b.p16
    have g9:=ueI q band.xx
    have f0:=ueC q b.p14
    have b3:=udh q b.n0
    have c5:=ueh q b.n1
    have b2:=udt q b.n3
    have i3:=uCKQ q jetPay
    have h9:=uCLM q jetPay
    have b8:=uwx q prices
    have f5:=uAy9 q duo
    have d3:=uAUC q duo
    by_contra! bad
    obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    .exact uBx0 (z:=q) (uz4 q r.r5) (ume q cut) (u3s q boostT) (ueb q band.cap) (uiN q b.p16) (ujf q b.p13) (atom0 q bad5) (atom1 q bad1) (LF5074 q jetPay) (uqG q geo.tr.1) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) e1 c0 b0 c6 c7 (uxe q mFee pos) (ui2 q gFee pos) f2 d4 d5 e5 c8 c9 d8 d0 b1 g9 f0 b3 c5 h9 b8 f5 d3
    .exact uBx1 (z:=q) (uf5 q r.tn) c8 (ueb q band.cap) d0 (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom7 q bad7) (LF5074 q jetPay) (atom6 q bad6) e1 c0 b0 c6 d1 c1 c7 b9 (uxf q mFee neg) (ui3 q gFee neg) d4 b6 d5 e5 c9 i2 b1 b7 g9 f0 b3 c5 b2 i3 h9 b8
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have f1:=atom10 q gate.crossFour68
   have c0:=atom65 q triple
   have b0:=udf q b.p15
   have d1:=udr q b.p10
   have c1:=ud8 q r.r0
   have d7:=ueo q b.p11
   have c2:=ueR q b.p17
   have b9:=ueE q r.r6
   have b4:=ume q cut
   have b5:=uph q mn
   have g3:=usm q cutX
   have b6:=udW q r.dn
   have e7:=ugu q r.ht
   have d2:=udy q r.un
   have c9:=ug3 q jn
   have c3:=ueb q band.cap
   have b1:=udX q b.p9
   have b7:=udY q b.p16
   have c4:=ud3 q b.p8
   have b3:=udh q b.n0
   have b2:=udt q b.n3
   have h3:=give95 q duo
   have b8:=uwx q prices
   have d3:=uAUC q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBxu (z:=q) (payR1646990 q prices) (give38 q prices) (payR700002 q prices) (payR701923 q prices) (payR702763 q prices) (unh q r.bn) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) f1 c0 b0 d1 c1 d7 c2 b4 b5 g3 (uxe q mFee pos) (ui2 q gFee pos) (ugM q bad) b6 e7 d2 c9 c3 b1 c4 b3 b2 h3 b8 d3
   .exact uBxv (z:=q) (payR700002 q prices) (payR702763 q prices) (unh q r.bn) c4 (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) f1 c0 b0 d1 c1 d7 c2 b9 b4 b5 g3 (uxf q mFee neg) (ui3 q gFee neg) (ugM q bad) b6 e7 d2 c9 c3 b1 b7 b3 b2 h3 b8 d3
end ProximityPrize.SubmissionBinaryLower.ucl
