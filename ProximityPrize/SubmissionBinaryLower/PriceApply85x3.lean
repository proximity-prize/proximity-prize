import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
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
import ProximityPrize.SubmissionBinaryLower.PriceLift85x11
import ProximityPrize.SubmissionBinaryLower.PriceLift85x5
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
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
set_option maxHeartbeats 90000000
private theorem shift76 (d:Line53) (g:ℤ): d.total g 0 0 = d.total g 0 (2*0+0):=by norm_num
theorem stf128 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom11130 q gate.crossEven73x77
 have _g0:=atom12 q gate.cross3
 have _g1:=atom18 q gate.short63
 have _g2:=BF9017 q gate.crossEven75
 have _g3:=guard77x9640 q gate.nqFour76
 have _g4:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine128:=band.fine (by decide)
 have a9:=atom9 q gate.crossPlus73
 have g3:=atom10 q gate.crossFour68
 have h8:=atom11 q gate.crossFour73
 have d8:=atom13 q gate.crossEven73
 have f7:=atom19 q gate.short41b
 have e8:=atom20 q gate.wr72
 have b9:=atom28 q fine128
 have c2:=udf q b.p15
 have c0:=udr q b.p10
 have f0:=ug9 q b.p12
 have b0:=ueo q b.p11
 have b6:=ueR q b.p17
 have c4:=uiy q b.r0
 have f2:=uoP q b.r1
 have f8:=uiz q b.r3
 have b1:=umS q cut
 have c1:=uoQ q mn
 have b7:=uARs q tFee
 have c8:=uej q band.cc
 have b2:=udW q (le_refl 0)
 have b8:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have c9:=ueb q band.cap
 have b4:=udX q b.p9
 have c5:=udY q b.p16
 have e0:=uiN q b.p16
 have c3:=ud3 q b.p8
 have g4:=ujf q b.p13
 have f9:=uhS q b.p13
 have d5:=ueI q band.xx
 have d1:=ueC q b.p14
 have d6:=uuE q rfl
 have e1:=ug5 q rfl
 have b5:=udh q b.n0
 have e7:=ueh q b.n1
 have d2:=udt q b.n3
 have e2:=give48 q _s
 have g5:=give50 q _s
 have d7:=uCIv q _s rfl (by norm_num [q])
 have e3:=uCIx q _s rfl
 have f3:=uCI9 q _s rfl
 have f4:=uCJD q _s rfl
 have f1:=uCJL q _s rfl
 have g6:=uCKL q (by simpa only [q,shift76] using spprices)
 have d3:=uCLc q _s
 have g7:=uAyX q _s
 have c6:=uAgO q _s
 have d9:=uAgR q _s
 have e4:=uAyh q _s
 have c7:=uAgj q _s
 have d4:=uAy6 q _s
 have h6:=uml q geo.tr.1
 have h7:=uww q geo.tr.2
 have g8:=uqG q geo.tr.1
 have e5:=usA q geo.tr.2
 have e6:=uAvb q band
 have d0:=uAAm q band
 have e9:=uAet q band
 have g9:=uCFg q band
 have f5:=uvs q geo.tr.1
 have f6:=uCFh q band
 have h0:=uCFi q band
 have h1:=uCFj q band
 have h2:=uCFk q band
 have g0:=uCFl q band
 have g1:=uAve q band
 have h3:=uCFm q band
 have h4:=uCFn q band
 have h5:=uCFo q band
 have g2:=uCFp q band
 constructor
 .by_contra! bad
  exact uB2c (z:=q) b9 (LF6022 q _s) (atom8 q gate.cross15) (uCJM q _s) g3 f7 c2 c0 b0 b6 b1 b7 (ugS q bad) c8 b2 b8 b3 c9 b4 c3 e1 b5 e3 f1 e4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2d (z:=q) e9 _g1 (LF6022 q _s) (BF9020 q band) e8 b9 c0 f0 b0 b6 c4 f2 b1 c1 b7 (uf9 q bad) b2 b8 b3 b4 (ubz q pos) c5 e0 c3 b5 e7 e2 c6 c7 d4 g9 d0 f5 e5
  .exact uB2e (z:=q) (uqA q b.hz) (guard77x9642 q gate.cross22) (u0O q band) (uCEm q band) _g1 (LF6022 q _s) e9 g1 e8 b9 c2 c0 b0 b6 b1 b7 (uf9 q bad) c8 b2 b8 b3 b4 c3 d1 b5 e7 e2 c6 c7 d4 f6 d0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2f (z:=q) (payR700326 q _s) (payR950000 q gate.ex78x0) _g _g0 c1 b9 d8 (atom34 q bad) c2 c0 b0 b6 b1 b7 b2 b8 b3 c9 b4 (ubz q pos) c3 d5 d6 b5 d2 d7 d3 e4
  .exact uB2g (z:=q) (LF6240 q _s) (payR700326 q _s) (payR950000 q gate.ex78x0) _g _g0 b9 d8 (atom34 q bad) c2 c0 b0 b6 c4 b1 b7 c8 b2 b8 b3 c9 b4 c5 d5 d6 b5 d2 d7 d3 e4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2h (z:=q) (uej q band.cc) (BF9018 q band) b5 (LF6022 q _s) (uwd q b.r2) _g1 c9 d4 (by change (-1)*q.dt<=0;norm_num[q]) d1 e6 (uCJM q _s) a9 e8 b9 c2 c0 f0 b0 b6 c4 f2 b1 c1 b7 (ugA q bad) b2 b8 b3 b4 (ubz q pos) c5 e0 c3 e1 e3 f3 f4 f1 c6 d9 c7 h0 d0 f5 e5
  .exact uB2i (z:=q) (BF9018 q band) (BF9048 q band) b5 (LF6022 q _s) _g1 c9 d4 (by change (-1)*q.dt<=0;norm_num[q]) (uCJM q _s) a9 e8 b9 c2 c0 b0 b6 b1 b7 (ugA q bad) c8 b2 b8 b3 b4 c3 d1 e1 e3 f3 f4 f1 c6 d9 c7 h1 d0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2j (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) f0 e0 g4 (LF6022 q _s) _g3 _g (u2A q geo.tr.1) e7 c6 e6 _g0 d8 b9 c8 d1 d4 b6 f6 _g4 c2 c0 b0 b1 c1 b7 (ugL q bad) b2 b8 b3 c9 b4 (ubz q pos) c3 d5 d6 b5 e2 g5 d7 c7
  .exact uB2k (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) _g3 _g e7 c6 (LF6022 q _s) e6 d0 _g0 d8 b9 c3 d1 d4 f6 _g4 c2 c0 b0 b6 c4 b1 b7 (ugL q bad) c8 b2 b8 b3 c9 b4 c5 d5 d6 b5 e2 g5 d7 c7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2l (z:=q) _g (by change (-1)*q.dt<=0;norm_num[q]) (LF6240 q _s) (LF6022 q _s) d4 c8 _g0 d2 (BF9028 q band) _g2 b0 b9 c3 d9 d8 c2 c0 b6 b1 c1 b7 (ugK q bad) b2 b8 b3 c9 b4 (ubz q pos) d5 d1 d6 b5 d7 d3 e4
  .exact uB2m (z:=q) (payR700326 q _s) (uAgO q _s) (payR950000 q gate.ex78x0) _g _g0 (LF6022 q _s) (by change (-1)*q.dt<=0;norm_num[q]) (LF6240 q _s) c1 c3 d4 d2 g0 (BF9020 q band) _g2 b9 d9 d8 c2 c0 b0 b6 c4 b1 b7 (ugK q bad) c8 b2 b8 b3 c9 b4 c5 d5 d1 d6 b5 d7 d3 e4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2n (z:=q) (payR700326 q _s) e0 (LF6022 q _s) _g e5 (u2A q geo.tr.1) (uCEl q band) _g2 _g0 c1 b9 d8 c2 c0 b0 b6 b1 b7 (ugJ q bad) b2 b8 b3 c9 b4 (ubz q pos) c3 d5 d6 b5 d2 d7 d3 e4
  .exact uB2o (z:=q) (payR700326 q _s) c1 (uf5 q (le_refl 0)) c3 d1 (LF6022 q _s) (uCEl q band) d0 _g2 _g0 b9 d8 c2 c0 b0 b6 c4 b1 b7 (ugJ q bad) c8 b2 b8 b3 c9 b4 c5 d5 d6 b5 d2 d7 d3 e4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2p (z:=q) (ug9 q b.p12) (uoP q b.r1) (BF9018 q band) f7 b9 (by change (-1)*q.dt<=0;norm_num[q]) (LF6022 q _s) d1 c9 c2 b0 c4 c5 d0 (uCJM q _s) a9 e8 c0 b6 b1 c1 b7 (ugC q bad) c8 b2 b8 b3 b4 (ubz q pos) e0 e1 b5 e3 f3 f4 f1 c7 h2 g0 e6 g1 d0 f5 e5
  .exact uB2q (z:=q) f7 b9 (by change (-1)*q.dt<=0;norm_num[q]) (LF6022 q _s) c9 (BF9018 q band) (uCJM q _s) a9 e8 c2 c0 b0 b6 b1 b7 (ugC q bad) c8 b2 b8 b3 b4 c3 d1 e1 b5 e3 f3 f4 f1 c7 h3 h4 e6 h5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2r (z:=q) d8 b9 b0 b6 c4 b1 c1 (ugE q bad) b2 b8 b3 (ukz q fee pos) b4 (ubz q pos) c5 b5 d2 d3 c6 d9
  .exact uB2s (z:=q) d8 b9 b0 c4 f8 b1 c1 b7 (ugE q bad) b2 b8 b3 b4 c5 f9 b5 d2 d3 g7 c6 d9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtS (z:=q) (by change q.dt<=0;norm_num[q]) g3 f7 b9 b0 b6 c4 b1 c1 (ugB q bad) b2 b3 (ukz q fee pos) b4 (ubz q pos) c5 e1 b5 d2 e3 c6 c7
  .exact uBtT (z:=q) (by change q.dt<=0;norm_num[q]) g3 f7 b9 b0 b6 c4 f8 b1 c1 b7 (ugB q bad) b2 b3 b4 c5 f9 e1 b5 d2 e3 c6 c7
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB2t (z:=q) (atom4822 q badx23) (atom4824 q bad75) (LF6022 q _s) c8 d1 (BF9018 q band) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) _g1 b9 e8 c2 c0 f0 b0 b6 c4 f2 b1 c1 b7 (ulDWide q b.n3 badx23) b2 b8 b3 b4 (ubz q pos) c5 e0 c3 b5 e7 e2 g6 c6 c7 d4 g2 d0 e9 h6 e5
  .exact uB2u (z:=q) (LF6022 q _s) (atom4822 q badx23) (atom4824 q bad75) (BF9018 q band) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) _g1 b9 e8 c2 c0 f0 b0 b6 c4 f2 b1 c1 b7 (ulDWide q b.n3 badx23) c8 b2 b8 b3 b4 (u6I q neg) c5 e0 c3 g4 d1 b5 e7 e2 g6 c6 c7 d4 g2 d0 e9 g8 h7
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB2v (z:=q) b7 c3 d9 d8 b9 b0 b6 c4 b1 c1 (ugj q badL) b2 b8 b3 (ukz q fee pos) b4 (ubz q pos) c5 d5 d6 b5 d7 d3 c6 c7
  .exact uB2w (z:=q) e2 d8 b9 b0 c4 f8 b1 c1 b7 (ugj q badL) b2 b8 b3 b4 c5 f9 b5 d3 g7 c6 d9 c7
theorem uCYG {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g1:=guard77x9640 q gate.nqFour76
 have _g2:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine128:=band.fine (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have e7:=atom10 q gate.crossFour68
 have e9:=atom19 q gate.short41b
 have d1:=atom28 q fine128
 have h0:=urv q r.r2
 have b0:=udf q b.p15
 have d2:=ue8 q r.r3
 have b7:=udr q b.p10
 have h3:=ug9 q b.p12
 have c0:=ud8 q r.r0
 have d3:=uen q r.r4
 have d4:=ueo q b.p11
 have d5:=ueR q b.p17
 have c5:=ueE q r.r6
 have b1:=umS q cut
 have e4:=uoQ q mn
 have b2:=uARs q tFee
 have b3:=uej q band.cc
 have b8:=udW q r.dn
 have f3:=ujr q hoff
 have f4:=uf5 q r.tn
 have d6:=ugu q r.ht
 have c1:=udy q r.un
 have d7:=ufd q r.ha
 have c6:=ueb q band.cap
 have d9:=ufe q r.sn
 have b4:=udX q b.p9
 have c7:=udY q b.p16
 have h4:=uiN q b.p16
 have b9:=ud3 q b.p8
 have h5:=ujf q b.p13
 have e0:=ueI q band.xx
 have c8:=ueC q b.p14
 have f7:=ug5 q rfl
 have b6:=udh q b.n0
 have c2:=ueh q b.n1
 have b5:=udt q b.n3
 have f8:=give48 q prices
 have e1:=uAwa q prices
 have c3:=uAfq q prices
 have e2:=uAwy q prices
 have g2:=uAyX q prices
 have c4:=uAgO q prices
 have c9:=uAgR q prices
 have h6:=uAyh q prices
 have e5:=uAgj q prices
 have e3:=uAy5 q prices
 have g3:=uAy6 q prices
 have e6:=uAez q band
 have h7:=uAFF q band
 have d0:=u0O q band
 have g4:=uCGJ q band
 have g5:=uAep q band
 have e8:=uqG q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact done79 (z:=q) (payR700054 q prices) (payR700055 q prices) _g1 _g2 (LF6022 q prices) (LF6023 q prices) c9 b3 c8 c6 c0 c5 c7 e6 d0 e7 e9 d1 b0 d2 d3 b1 e4 b2 (ugDOld77 q mv.tn bad) d6 c1 d7 d9 b4 (ubz q pos) b6 c2 b5 g2 c4
  .exact done80 (z:=q) (payR1400022 q gate.shortK9) (payR700054 q prices) (payR700055 q prices) (payR950014 q gate.ex78x14) _g1 _g2 (LF6022 q prices) (LF6023 q prices) c9 c8 c6 e6 d0 e7 e9 d1 b0 d2 c0 d3 c5 b1 b2 (ugDOld77 q mv.tn bad) b3 d6 c1 d7 d9 b4 c7 b6 c2 b5 g2 c4
 .by_contra! bad
  exact done81 (z:=q) e9 d1 b0 b7 d4 d5 b1 b2 (ugb q bad) b3 b8 c1 c6 b4 b9 c2 b5 c4 h6
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact done82 (z:=q) (LF6174 q prices) (LF6146 q prices) (LF6022 q prices) (LF6023 q prices) e4 (uiy q b.r0) e8 d1 h0 b0 b7 h3 d4 d5 b1 b2 b3 b8 f3 f4 c1 c6 (ukz q fee pos) b4 (ubz q pos) h4 b9 h5 e0 c8 f7 b6 c2 b5 f8 e1 c3 e2 c4 c9 e5 e3 g3 g4 e6 g5 d0 e8 (uhm q ⟨ht,bad⟩)
  .exact done83 (z:=q) (LF6147 q prices) (LF6148 q prices) (LF6174 q prices) (LF6146 q prices) g3 (LF6022 q prices) (LF6023 q prices) (BF9038 q band) (BF9044 q band) (BF9049 q band) (BF9055 q band) (BF9050 q band) (LF5277 q prices) d1 b0 b7 d4 d5 b1 b2 b3 b8 f3 f4 c1 c6 b4 b9 e0 c8 f7 b6 c2 b5 f8 e1 c3 e2 c4 c9 e5 e3 g4 e6 h7 d0 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have fine128:=band.fine (by decide)
   have g9:=atom17 q failB
   have d1:=atom28 q fine128
   have b0:=udf q b.p15
   have d2:=ue8 q r.r3
   have b7:=udr q b.p10
   have c0:=ud8 q r.r0
   have d3:=uen q r.r4
   have c5:=ueE q r.r6
   have b1:=umS q cut
   have b2:=uARs q tFee
   have f0:=uft q boost0
   have b3:=uej q band.cc
   have b8:=udW q r.dn
   have f1:=uiY q bound
   have f2:=uid q gm
   have f5:=uiE q gn
   have d7:=ufd q r.ha
   have d8:=ug3 q jn
   have c6:=ueb q band.cap
   have f6:=uge q lm
   have d9:=ufe q r.sn
   have b4:=udX q b.p9
   have c7:=udY q b.p16
   have b9:=ud3 q b.p8
   have e0:=ueI q band.xx
   have c8:=ueC q b.p14
   have b6:=udh q b.n0
   have c2:=ueh q b.n1
   have b5:=udt q b.n3
   have e1:=uAwa q prices
   have c3:=uAfq q prices
   have e2:=uAwy q prices
   have c4:=uAgO q prices
   have e5:=uAgj q prices
   have e3:=uAy5 q prices
   have d0:=u0O q band
   have g6:=uCEf q band
   have g7:=uCEg q band
   have g8:=uCEh q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact done84 (z:=q) (payR1500019 q failB) (give50 q prices) (payR700838 q prices) (payR700842 q prices) (atom2 q bad3) (atom7 q bad7) (atom4817 q failB) (urv q r.r2) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (LF6022 q prices) (LF6146 q prices) (LF6147 q prices) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (LF6148 q prices) (uoQ q mn) (uqG q geo.tr.1) (BF9049 q band) (BF9050 q band) (BF9020 q band) (atom6 q bad6) (LF5277 q prices) (uAFF q band) (atom3 q bad4) g9 d1 b0 d2 b7 c0 d3 c5 b1 b2 f0 b3 b8 f1 f2 f5 d7 d8 f6 d9 b4 (ubz q pos) c7 b9 e0 c8 b6 c2 b5 e1 c3 e2 c4 e3 g6 g7 d0
   .exact done85 (z:=q) (payR700838 q prices) (payR700842 q prices) (atom2 q bad3) (atom4817 q failB) (LF6022 q prices) (LF6146 q prices) (LF6147 q prices) (ueR q b.p17) (uoQ q mn) (atom7 q bad7) (LF6148 q prices) (uCGJ q band) (BF9003 q geo.tr.2) (BF9038 q band) (BF9050 q band) (BF9020 q band) (atom6 q bad6) (LF5277 q prices) d0 (atom3 q bad4) g9 d1 b0 d2 b7 c0 d3 c5 b1 b2 f0 b3 b8 f1 f2 f5 d7 d8 c6 f6 d9 b4 c7 b9 e0 c8 b6 c2 b5 e1 c3 e2 c4 e5 e3 g8
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=atom12 q gate.cross3
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have e7:=atom10 q gate.crossFour68
   have b0:=udf q b.p15
   have b7:=udr q b.p10
   have c0:=ud8 q r.r0
   have d4:=ueo q b.p11
   have d5:=ueR q b.p17
   have c5:=ueE q r.r6
   have b1:=umS q cut
   have e4:=uoQ q mn
   have b2:=uARs q tFee
   have b3:=uej q band.cc
   have b8:=udW q r.dn
   have d6:=ugu q r.ht
   have c1:=udy q r.un
   have d8:=ug3 q jn
   have b4:=udX q b.p9
   have c7:=udY q b.p16
   have b9:=ud3 q b.p8
   have b6:=udh q b.n0
   have b5:=udt q b.n3
   have f9:=uCIy q prices
   have g0:=uCJA q prices
   have g1:=uCJM q prices
   have c3:=uAfq q prices
   have c9:=uAgR q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact done86 (z:=q) (ue8 q r.r3) (atom28 q fine128) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) (LF6022 q prices) _g (uen q r.r4) b3 (ueb q band.cap) (uAwa q prices) (uAyh q prices) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) e7 b0 b7 c0 d4 b1 e4 b2 (ugM q bad) b8 d6 c1 d8 b4 (ubz q pos) b9 b6 b5 f9 g0 g1 c3 c9
   .exact done87 (z:=q) (ue8 q r.r3) (atom28 q fine128) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) (LF6022 q prices) _g (uen q r.r4) (ueb q band.cap) (uAwa q prices) (uAyh q prices) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) e7 b0 b7 c0 d5 c5 b1 b2 (ugM q bad) b3 b8 d6 c1 d8 b4 c7 b9 b6 b5 f9 g0 g1 c3 c9
theorem stf16 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom11 q gate.crossFour73
 have _g0:=atom18 q gate.short63
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have e7:=atom11 q gate.crossFour73
 have d9:=atom12 q gate.cross3
 have d3:=atom19 q gate.short41b
 have e1:=atom20 q gate.wr72
 have b0:=udf q b.p15
 have b1:=udr q b.p10
 have d7:=ug9 q b.p12
 have b2:=ueo q b.p11
 have b3:=ueR q b.p17
 have c2:=up9 q cut
 have d4:=uuD q mn
 have c7:=uiy q b.r0
 have d5:=uoP q b.r1
 have e4:=uiz q b.r3
 have e5:=give0 q (by simpa only [q,shift76] using spprices)
 have d0:=give1 q _s
 have c3:=uej q band.cc
 have b4:=udW q (le_refl 0)
 have b5:=uf5 q (le_refl 0)
 have e2:=ui6 q ht
 have b6:=udy q (le_refl 0)
 have b7:=ueb q band.cap
 have b8:=udX q b.p9
 have c8:=udY q b.p16
 have c4:=ud3 q b.p8
 have e0:=ujf q b.p13
 have e6:=uhS q b.p13
 have c5:=ueI q band.xx
 have d1:=ueC q b.p14
 have b9:=udh q b.n0
 have d8:=ueh q b.n1
 have c6:=udt q b.n3
 have e3:=uCJj q _s
 have c0:=uATv q _s
 have c1:=uATw q _s
 have c9:=uAxs q _s
 have d6:=uqG q geo.tr.1
 have d2:=uyi q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact done88 (z:=q) (payR1648320 q _s) (BF9053 q band) a8 d3 b0 b1 d7 b2 b3 c2 c7 d5 (ugS q bad) d0 c3 b4 b5 b6 b7 (ukz q fee pos) b8 (ubz q pos) c8 c4 e0 c5 b9 c6 c0 c1 c9 d2 d6
  .exact done89 (z:=q) (payR950015 q gate.ex78x15) c4 (uqA q b.hz) (BF9053 q band) a8 d3 b0 b1 d7 b2 b3 c2 c7 d5 (ugS q bad) d0 c3 b4 b5 b6 b7 (urz q fee neg) b8 c8 e0 c5 d1 b9 c6 c0 c1 c9 d2 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact done90 (z:=q) _g0 c2 d4 c7 b5 c8 (uiN q b.p16) c1 (usA q geo.tr.2) (u2A q geo.tr.1) (uAvV q band) e1 b0 b1 b2 b3 (uf9 q bad) c3 b4 e2 b6 b7 (ukz q fee pos) b8 (ubz q pos) c4 c5 b9 d8 e3 c0
  .exact done91 (z:=q) (BF9053 q band) b5 c4 c1 (by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [tFee]) c2 _g0 d2 e1 b0 b1 b2 b3 c7 (uf9 q bad) c3 b4 e2 b6 b7 (urz q fee neg) b8 c8 c5 d1 b9 d8 e3 c0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact done92 (z:=q) d9 (atom34 q bad) b0 b1 b2 b3 c2 c3 b4 b5 b6 b7 (ukz q fee pos) b8 c4 b9 c6 c0 c1 c9
  .exact done93 (z:=q) d9 (atom34 q bad) b0 b1 b2 b3 c3 b4 b5 b6 b7 (urz q fee neg) b8 c4 d1 b9 c6 c0 c1 c9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact done94 (z:=q) (payR1648320 q _s) a8 d3 b0 b1 b2 b3 c2 (ugA q bad) d0 c3 b4 b5 b6 b7 (ukz q fee pos) b8 (ubz q pos) c4 c5 b9 c6 c0 c1 c9 d2
  .exact done95 (z:=q) (payR950015 q gate.ex78x15) c4 (uqA q b.hz) (BF9053 q band) a8 d3 b0 b1 d7 b2 b3 c2 c7 d5 (ugA q bad) d0 c3 b4 b5 b6 b7 (urz q fee neg) b8 c8 e0 c5 d1 b9 c6 c0 c1 c9 d2 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact done96 (z:=q) (payR1400000 q gate.short41b) (payR1646650 q _s) (payR950015 q gate.ex78x15) d9 e1 d1 d8 (uAvV q band) a9 _g b0 b1 b2 b3 c2 (ugL q bad) c3 b4 b5 b6 b7 (ukz q fee pos) b8 c4 c5 b9 e3 c0 c1
  .exact done97 (z:=q) a8 d9 e1 c2 d8 (uAvV q band) (BF9053 q band) a9 _g b0 b1 b2 b3 (ugL q bad) c3 b4 b5 b6 b7 (urz q fee neg) b8 c4 c5 d1 b9 e3 c0 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact done98 (z:=q) d9 b0 b1 b2 b3 c2 (ugK q bad) c3 b4 b5 b6 b7 (ukz q fee pos) b8 c4 b9 c6 c0 c1 c9
  .exact done99 (z:=q) d9 b0 b1 b2 b3 (ugK q bad) c3 b4 b5 b6 b7 (urz q fee neg) b8 c4 d1 b9 c6 c0 c1 c9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBl4 (z:=q) d9 b0 b1 b2 b3 c2 (ugJ q bad) c3 b4 b5 b6 b7 (ukz q fee pos) b8 c4 b9 c6 c0 c1 c9
  .exact uBl9 (z:=q) d9 b0 b1 b2 b3 (ugJ q bad) c3 b4 b5 b6 b7 (urz q fee neg) b8 c4 d1 b9 c6 c0 c1 c9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmK (z:=q) (payR1648320 q _s) (BF9053 q band) a8 d3 b0 b1 d7 b2 b3 c2 c7 d5 (ugC q bad) d0 c3 b4 b5 b6 b7 (ukz q fee pos) b8 (ubz q pos) c8 c4 e0 c5 b9 c6 c0 c1 d2 d6
  .exact uBmV (z:=q) (payR950015 q gate.ex78x15) c4 (uqA q b.hz) (BF9053 q band) a8 d3 b0 b1 d7 b2 b3 c2 c7 d5 (ugC q bad) d0 c3 b4 b5 b6 b7 (urz q fee neg) b8 c8 e0 c5 d1 b9 c6 c0 c1 d2 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmg (z:=q) a9 _g b0 b1 b2 b3 c2 d4 c7 (ugE q bad) d0 b4 b5 b6 b7 (ukz q fee pos) b8 c8 c5 b9 c0 c1
  .exact uBmr (z:=q) a9 _g b0 b1 b2 b3 c2 d4 c7 (ugE q bad) d0 b4 b5 b6 b7 (urz q fee neg) b8 c8 c5 b9 c0 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBm2 (z:=q) (payR1648320 q _s) d7 (uwd q b.r2) d5 e4 b8 (uiN q b.p16) (uqA q b.hz) c6 (usA q geo.tr.2) (u2A q geo.tr.1) (uAvV q band) a8 d3 b0 b1 b2 b3 c2 d4 c7 (ugB q bad) d0 b4 b5 b6 b7 (ukz q fee pos) (ubz q pos) c8 c5 b9 c0 c1
  .exact uBnD (z:=q) (payR1648320 q _s) b0 b1 c3 b8 c6 c9 (uAvV q band) a8 d3 b2 b3 c2 d4 c7 d5 e4 (ugB q bad) d0 b4 b5 b6 b7 (urz q fee neg) c8 e6 c5 b9 c0 c1
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBnO (z:=q) (payR1646650 q _s) (payR950016 q gate.ex78x16) (payR950017 q gate.ex78x17) (BF9053 q band) (uqA q b.hz) (atom4823 q badx6) (guard77x9642 q gate.cross22) (LF6237 q _s) (uhRWide q b.n3 badx6) b3 d0 c3 b5 a8 d8 (by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [tFee]) (BF8038 q band) a9 d3 e1 b0 b1 b2 c2 d4 (ulDWide q b.n3 badx23) e5 b4 e2 b6 b7 (ukz q fee pos) b8 (ubz q pos) c4 c5 b9 c0 c1
  .exact uBnZ (z:=q) (payR1400022 q gate.shortK9) (payR950016 q gate.ex78x16) (payR950017 q gate.ex78x17) (uqA q b.hz) (atom4823 q badx6) (BF9053 q band) (BF9634 q band) (LF6237 q _s) (uhRWide q b.n3 badx6) b3 d0 b5 d1 a8 (by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [tFee]) d8 (BF8038 q band) a9 d3 e1 b0 b1 b2 c2 c7 (ulDWide q b.n3 badx23) e5 c3 b4 e2 b6 b7 (urz q fee neg) b8 c8 c4 c5 b9 c0 c1
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBnk (z:=q) (payR1400011 q gate.nqFour76) _g b0 b1 b2 b3 c2 d4 c7 (umf q badR) b4 b5 b6 b7 (ukz q fee pos) b8 c8 b9 c6 c0 c1 c9
  .exact uBnt (z:=q) (payR1400011 q gate.nqFour76) _g b0 b1 b2 b3 c2 c7 (umf q badR) c3 b4 b5 b6 b7 (urz q fee neg) b8 c8 b9 c6 c0 c1 c9
theorem movf16 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f2:=atom10 q gate.crossFour68
 have c4:=atom19 q gate.short41b
 have e2:=atom35 q fit.volume
 have d2:=atom43 q fit.area
 have b0:=udf q b.p15
 have d3:=ue8 q r.r3
 have b6:=udr q b.p10
 have c2:=ud8 q r.r0
 have d4:=uen q r.r4
 have c5:=ueo q b.p11
 have c6:=ueR q b.p17
 have b7:=up9 q cut
 have b8:=ueE q r.r6
 have f3:=u1h q b.cor
 have b1:=uej q band.cc
 have b2:=udW q r.dn
 have d6:=ujr q hoff
 have c7:=uf5 q r.tn
 have e0:=ugu q r.ht
 have c8:=udy q r.un
 have f4:=ujs q r.ixn
 have e9:=ufd q r.ha
 have b3:=ueb q band.cap
 have f1:=ufe q r.sn
 have b4:=udX q b.p9
 have b9:=udY q b.p16
 have c0:=ud3 q b.p8
 have d0:=ueC q b.p14
 have d8:=ug5 q rfl
 have d9:=udh q b.n0
 have b5:=udt q b.n3
 have c9:=uATv q prices
 have c1:=uATw q prices
 have d1:=uAxs q prices
 have c3:=uAgN q prices
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBn4 (z:=q) f2 d2 b0 d3 c2 d4 b7 b8 (ugDOld77 q mv.tn bad) b1 b2 e0 c8 e9 b3 f1 (ukz q fee pos) b4 b9 d9 b5 c1 d1
  .exact uBoF (z:=q) f2 d2 b0 d3 c2 d4 b7 b8 (ugDOld77 q mv.tn bad) b1 b2 e0 c8 e9 b3 f1 (urz q fee neg) b4 b9 d9 b5 c1 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBoQ (z:=q) c4 e2 d2 b0 b6 c5 c6 b7 (ugb q bad) b1 b2 d6 c7 b3 (ukz q fee pos) b4 c0 d8 b5 d1
  .exact uBoX (z:=q) c4 e2 d2 b0 b6 c5 c6 (ugb q bad) f3 b1 b2 d6 c7 b3 (urz q fee neg) b4 c0 d8 b5 d1
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBoe (z:=q) (payR1400003 q gate.short63) (payR701401 q prices) (payR704081 q prices) c4 d2 b0 b6 c5 c6 b7 b1 b2 c7 c8 b3 (ukz q fee pos) b4 c0 b5 c9 d1 c3 (u18 q ⟨ht,bad⟩)
  .exact uBop (z:=q) (payR704081 q prices) c4 d2 b0 b6 c5 c6 b8 b1 b2 c7 c8 f4 b3 (urz q fee neg) b4 b9 d0 b5 c1 d1 c3 (u18 q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=atom10 q gate.crossFour68
   have _g0:=atom8 q gate.cross15
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have e1:=atom17 q failB
   have c4:=atom19 q gate.short41b
   have f5:=atom46 q fit.high
   have b0:=udf q b.p15
   have d3:=ue8 q r.r3
   have b6:=udr q b.p10
   have c2:=ud8 q r.r0
   have d4:=uen q r.r4
   have b7:=up9 q cut
   have b8:=ueE q r.r6
   have d5:=uft q boost0
   have b1:=uej q band.cc
   have b2:=udW q r.dn
   have e5:=uiY q bound
   have e6:=uid q gm
   have e0:=ugu q r.ht
   have d7:=ug3 q jn
   have b3:=ueb q band.cap
   have b4:=udX q b.p9
   have b9:=udY q b.p16
   have c0:=ud3 q b.p8
   have d0:=ueC q b.p14
   have d9:=udh q b.n0
   have b5:=udt q b.n3
   have c9:=uATv q prices
   have c1:=uATw q prices
   have c3:=uAgN q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBo0 (z:=q) (payR701401 q prices) (ueo q b.p11) _g0 (give1 q prices) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (LF6160 q prices) (BF9053 q band) d3 (ujr q hoff) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) d0 (ug5 q rfl) c1 (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [tFee]) _g (ueR q b.p17) (uf5 q r.tn) a9 (uAxs q prices) (LF5279 q prices) (BF8035 q band) (atom0 q bad5) (atom4 q bad2) (atom5 q bad0) e1 c4 b0 b6 c2 d4 b7 b8 d5 b1 b2 e5 e6 d7 b3 (ukz q fee pos) b4 b9 c0 d9 b5 c9 c3
   .exact uBpB (z:=q) (payR701401 q prices) (uqA q b.hz) (BF9053 q band) b7 (uAxs q prices) (LF6160 q prices) (ueo q b.p11) (ueR q b.p17) c4 (ujr q hoff) (udy q r.un) (ug5 q rfl) b5 _g0 (give1 q prices) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (by have tFee:=tight rfl;norm_num at tFee;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [tFee]) d4 c9 _g (uf5 q r.tn) (LF5279 q prices) (BF8035 q band) (BF8038 q band) (atom0 q bad5) (atom4 q bad2) (atom5 q bad0) a9 e1 f5 b0 d3 b6 c2 b8 d5 b1 b2 e5 e6 e0 d7 b3 (urz q fee neg) b4 b9 c0 d0 d9 c1 c3
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have e1:=atom17 q failB
   have c4:=atom19 q gate.short41b
   have e2:=atom35 q fit.volume
   have d2:=atom43 q fit.area
   have b0:=udf q b.p15
   have b6:=udr q b.p10
   have c2:=ud8 q r.r0
   have c5:=ueo q b.p11
   have c6:=ueR q b.p17
   have b7:=up9 q cut
   have b8:=ueE q r.r6
   have e4:=unh q r.bn
   have d5:=uft q boost0
   have b1:=uej q band.cc
   have b2:=udW q r.dn
   have d6:=ujr q hoff
   have c7:=uf5 q r.tn
   have e7:=ulq q jt
   have c8:=udy q r.un
   have e8:=uiE q gn
   have d7:=ug3 q jn
   have b3:=ueb q band.cap
   have f0:=uge q lm
   have b4:=udX q b.p9
   have b9:=udY q b.p16
   have c0:=ud3 q b.p8
   have d0:=ueC q b.p14
   have d8:=ug5 q rfl
   have b5:=udt q b.n3
   have c9:=uATv q prices
   have c1:=uATw q prices
   have c3:=uAgN q prices
   have e3:=uyi q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBpM (z:=q) (payR1646650 q prices) (payR701401 q prices) e1 c4 e2 b0 b6 c2 c5 c6 b7 b8 (ugM q bad) e4 d5 b1 b2 d6 c7 e7 c8 e8 d7 b3 f0 (ukz q fee pos) b4 (ubz q pos) b9 c0 d8 b5 c9 c1 c3 e3
   .exact uBpX (z:=q) (atom8 q gate.cross15) (give1 q prices) (ueI q band.xx) (uqA q b.hz) (BF9053 q band) e1 c4 d2 b0 b6 c2 c5 c6 b7 b8 (ugM q bad) e4 d5 b1 b2 d6 c7 e7 c8 e8 d7 b3 f0 (urz q fee neg) b4 b9 c0 d0 d8 b5 c9 c1 c3 e3
theorem uDfW {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine2048:=band.fine2048 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have e0:=atom11 q gate.crossFour73
 have c9:=atom13 q gate.crossEven73
 have d6:=atom19 q gate.short41b
 have d9:=atom20 q gate.wr72
 have c3:=atom31 q fine2048
 have c1:=udf q b.p15
 have c2:=udr q b.p10
 have b0:=ueo q b.p11
 have c5:=ueR q b.p17
 have d0:=uiy q b.r0
 have d7:=uiz q b.r3
 have b1:=um5 q cut
 have b2:=unN q mn
 have b3:=uAR3 q tFee
 have b4:=udW q (le_refl 0)
 have b5:=ui6 q ht
 have b6:=udy q (le_refl 0)
 have b7:=udX q b.p9
 have d1:=udY q b.p16
 have c4:=ud3 q b.p8
 have d8:=uhS q b.p13
 have d2:=ueI q band.xx
 have b9:=ueC q b.p14
 have d3:=ug5 q rfl
 have c0:=udh q b.n0
 have c6:=ueh q b.n1
 have c7:=udt q b.n3
 have d4:=uCJ4 q _s rfl
 have c8:=uCLf q _s
 have d5:=uAT3 q _s
 have b8:=uAT5 q _s
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2x (z:=q) (ug9 q b.p12) c5 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) a8 d6 c1 c2 b0 b1 b2 (ugS q bad) b3 b4 b5 b6 b7 (ubz q pos) c4 d2 b9 d3 c7 d4 d5 b8
  .exact uB2y (z:=q) (uej q band.cc) (uf5 q (le_refl 0)) (LF6186 q _s) (BF8012 q band) (BF8013 q band) a8 d6 c1 c2 b0 c5 b1 b2 (ugS q bad) b3 b4 b5 b6 b7 c4 d2 b9 d3 c7 d4 d5 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2z (z:=q) d9 c3 c1 c2 b0 b1 b2 (uf9 q bad) b3 b4 b5 b6 b7 (ubz q pos) c4 b9 c0 c6 b8
  .exact uB20 (z:=q) d9 c3 c1 c2 b0 c5 b1 b2 (uf9 q bad) b3 b4 b5 b6 b7 c4 b9 c0 c6 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB21 (z:=q) c9 c3 (atom34 q bad) c1 c2 b0 b1 b2 b3 b4 b5 b6 b7 (ubz q pos) c4 b9 c0 c7 c8 b8
  .exact uB22 (z:=q) c9 c3 (atom34 q bad) c1 c2 b0 c5 d0 b1 b2 b3 b4 b5 b6 b7 d1 b9 c0 c7 c8 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB23 (z:=q) a9 d6 c3 c1 c2 b0 b1 b2 (ugA q bad) b3 b4 b5 b6 b7 (ubz q pos) c4 d2 b9 d3 d4 d5 b8
  .exact uB24 (z:=q) a9 d6 c3 c1 c2 b0 c5 b1 b2 (ugA q bad) b3 b4 b5 b6 b7 c4 d2 b9 d3 d4 d5 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB25 (z:=q) _g c9 c3 c1 c2 b0 b1 b2 b3 (ugL q bad) b4 b5 b6 b7 (ubz q pos) c4 b9 c0 c6 b8
  .exact uB26 (z:=q) _g c9 c3 c1 c2 b0 c5 b1 b2 b3 (ugL q bad) b4 b5 b6 b7 c4 b9 c0 c6 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB27 (z:=q) c9 c3 c1 c2 b0 b1 b2 b3 (ugK q bad) b4 b5 b6 b7 (ubz q pos) c4 b9 c0 c7 c8 b8
  .exact uB28 (z:=q) c9 c3 c1 c2 b0 c5 d0 b1 b2 b3 (ugK q bad) b4 b5 b6 b7 d1 b9 c0 c7 c8 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB29 (z:=q) c9 c3 c1 c2 b0 b1 b2 b3 (ugJ q bad) b4 b5 b6 b7 (ubz q pos) c4 b9 c0 c7 c8 b8
  .exact uB3A (z:=q) c9 c3 c1 c2 b0 c5 d0 b1 b2 b3 (ugJ q bad) b4 b5 b6 b7 d1 b9 c0 c7 c8 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3B (z:=q) a8 (by change (-1)*q.dt<=0;norm_num[q]) (LF6186 q _s) (BF9022 q band) a9 d6 c3 c1 c2 b0 b1 b2 b3 (ugC q bad) b4 b5 b6 b7 (ubz q pos) c4 d2 b9 d3 c0 d4 b8
  .exact uB3C (z:=q) (by change (-1)*q.dt<=0;norm_num[q]) (LF6186 q _s) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (BF9022 q band) a9 d6 c3 c1 c2 b0 c5 b1 b2 b3 (ugC q bad) b4 b5 b6 b7 c4 d2 b9 d3 c0 d4 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3D (z:=q) c9 c3 b0 c5 d0 b1 b2 b3 (ugE q bad) b4 b5 b6 b7 (ubz q pos) d1 c0 c6 c8 d5 b8
  .exact uB3E (z:=q) c9 c3 b0 d0 d7 b1 b2 b3 (ugE q bad) b4 b5 b6 b7 d1 d8 c0 c6 c7 c8 d5 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtU (z:=q) d6 c3 b0 c5 d0 b1 b2 b3 (ugB q bad) b4 b5 b6 b7 (ubz q pos) d1 c0 c6 c7 b8
  .exact uBtV (z:=q) d6 c3 b0 c5 d0 d7 b1 b2 b3 (ugB q bad) b4 b5 b6 b7 d1 d8 c0 c6 c7 b8
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB3F (z:=q) (payR1400000 q gate.short41b) (payR1400022 q gate.shortK9) (payR2350710 q _s) (usA q geo.tr.2) (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) c5 (BF9002 q geo.tr.1) d9 c3 c1 c2 b0 b1 b2 b3 (uhRWide q b.n3 badx6) b4 b5 b6 b7 (ubz q pos) c4 b9 c0 c6 b8
  .exact uB3G (z:=q) (atom4823 q badx6) (LF6257 q _s) (atom18 q gate.short63) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (BF8013 q band) d9 c3 c1 c2 b0 c5 b1 b2 b3 (uhRWide q b.n3 badx6) b4 b5 b6 b7 c4 b9 c0 c6 b8
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB3H (z:=q) c9 c3 b0 c5 b1 b2 b3 (ugj q badL) b4 b5 b6 b7 (ubz q pos) c4 b9 c0 c6 c8 b8
  .exact uB3I (z:=q) c9 c3 b0 d0 d7 b1 b2 b3 (ugj q badL) b4 b5 b6 b7 d1 d8 b9 c0 c6 c7 c8 b8
theorem uCYH {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=guard77x9640 q gate.nqFour76
 have _g0:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine2048:=band.fine2048 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have d8:=atom10 q gate.crossFour68
 have d5:=atom19 q gate.short41b
 have c5:=atom31 q fine2048
 have b0:=udf q b.p15
 have d0:=ue8 q r.r3
 have b8:=udr q b.p10
 have e1:=ug9 q b.p12
 have c6:=ud8 q r.r0
 have d6:=uen q r.r4
 have c7:=ueo q b.p11
 have c8:=ueR q b.p17
 have d1:=ueE q r.r6
 have b1:=um5 q cut
 have b2:=unN q mn
 have b3:=uAR3 q tFee
 have c4:=udW q r.dn
 have d9:=ujr q hoff
 have d7:=uf5 q r.tn
 have d2:=ugu q r.ht
 have c1:=udy q r.un
 have e5:=ufd q r.ha
 have e7:=ufe q r.sn
 have b4:=udX q b.p9
 have d4:=udY q b.p16
 have e8:=uiN q b.p16
 have b9:=ud3 q b.p8
 have e9:=ujf q b.p13
 have b5:=ueC q b.p14
 have e0:=ug5 q rfl
 have c2:=udh q b.n0
 have c9:=ueh q b.n1
 have b6:=udt q b.n3
 have b7:=uAT3 q prices
 have c0:=uAT5 q prices
 have c3:=uAgo q prices
 have f2:=uml q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBpi (z:=q) (payR700076 q prices) (uz4 q r.r5) e1 b9 (ueI q band.xx) (LF5233 q prices) _g _g0 c8 d5 e8 e9 (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) f2 d8 c5 b0 d0 d6 b1 b2 b3 (ugDOld77 q mv.tn bad) d2 c1 e5 e7 b4 (ubz q pos) b5 c2 c9 b6 b7 c0
  .exact uBpt (z:=q) (payR700076 q prices) _g d5 (ueI q band.xx) (LF5233 q prices) _g0 (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (BF8013 q band) d8 c5 b0 d0 c6 d6 d1 b1 b2 b3 (ugDOld77 q mv.tn bad) d2 c1 e5 e7 b4 d4 b5 c2 c9 b6 b7 c0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBp4 (z:=q) d5 c5 b0 b8 c7 b1 b2 (ugb q bad) b3 c4 d9 d7 b4 (ubz q pos) b9 b5 e0 c9 b6 b7
  .exact uBqF (z:=q) d5 c5 b0 b8 c7 c8 b1 b2 (ugb q bad) b3 c4 d7 c1 b4 b9 b5 c9 b6 b7
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBqQ (z:=q) d5 c5 b0 b8 e1 c7 c8 b1 b2 b3 c4 d9 d7 c1 b4 (ubz q pos) e8 b9 e9 b5 e0 c9 b6 b7 c0 c3 f2 (uhm q ⟨ht,bad⟩)
  .exact uBqb (z:=q) d5 c5 b0 b8 c7 c8 b1 b2 b3 c4 d9 d7 c1 b4 b9 b5 e0 c9 b6 b7 c0 c3 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have fine2048:=band.fine2048 (by decide)
   have f3:=atom17 q failB
   have c5:=atom31 q fine2048
   have b0:=udf q b.p15
   have d0:=ue8 q r.r3
   have b8:=udr q b.p10
   have c6:=ud8 q r.r0
   have d6:=uen q r.r4
   have d1:=ueE q r.r6
   have b1:=um5 q cut
   have b2:=unN q mn
   have b3:=uAR3 q tFee
   have e2:=uft q boost0
   have e3:=uiY q bound
   have e4:=uid q gm
   have d3:=ug3 q jn
   have e6:=umJ q ln
   have b4:=udX q b.p9
   have d4:=udY q b.p16
   have b9:=ud3 q b.p8
   have b5:=ueC q b.p14
   have c2:=udh q b.n0
   have b6:=udt q b.n3
   have b7:=uAT3 q prices
   have c0:=uAT5 q prices
   have c3:=uAgo q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBqm (z:=q) (atom2 q bad3) (atom6 q bad6) f3 c5 b0 d0 b8 d6 b1 b2 b3 e2 e3 e4 d3 e6 b4 (ubz q pos) b5 c2 b6 b7 c0 c3
   .exact uBqx (z:=q) (atom2 q bad3) (atom6 q bad6) f3 c5 b0 d0 b8 c6 d1 b1 b2 b3 e2 e3 e4 d3 e6 b4 d4 b9 b5 c2 b6 b7 c0 c3
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have d8:=atom10 q gate.crossFour68
   have b0:=udf q b.p15
   have b8:=udr q b.p10
   have c6:=ud8 q r.r0
   have c7:=ueo q b.p11
   have c8:=ueR q b.p17
   have d1:=ueE q r.r6
   have b1:=um5 q cut
   have b2:=unN q mn
   have b3:=uAR3 q tFee
   have c4:=udW q r.dn
   have d2:=ugu q r.ht
   have c1:=udy q r.un
   have d3:=ug3 q jn
   have b4:=udX q b.p9
   have d4:=udY q b.p16
   have b9:=ud3 q b.p8
   have f0:=ueI q band.xx
   have b5:=ueC q b.p14
   have c2:=udh q b.n0
   have b6:=udt q b.n3
   have f1:=uCJ5 q prices
   have b7:=uAT3 q prices
   have c0:=uAT5 q prices
   have c3:=uAgo q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBq8 (z:=q) (uen q r.r4) (uft q boost0) (ug5 q rfl) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCJ4 q prices rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) d8 b0 b8 c6 c7 b1 b2 b3 (ugM q bad) c4 d2 c1 d3 b4 (ubz q pos) b9 f0 b5 c2 b6 f1 b7 c0 c3
   .exact uBrJ (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ug5 q rfl) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCJ4 q prices rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) d8 b0 b8 c6 c8 d1 b1 b2 b3 (ugM q bad) c4 d2 c1 d3 b4 d4 b9 f0 b5 c2 b6 f1 b7 c0 c3
theorem stf256 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spprices
 have _g:=atom12 q gate.cross3
 have _g0:=atom18 q gate.short63
 have _g1:=atom11130 q gate.crossEven73x77
 have _g2:=BF9017 q gate.crossEven75
 have _g3:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have f5:=atom10 q gate.crossFour68
 have g0:=atom11 q gate.crossFour73
 have d9:=atom13 q gate.crossEven73
 have e9:=atom19 q gate.short41b
 have e6:=atom20 q gate.wr72
 have c1:=atom29 q fine256
 have c4:=udf q b.p15
 have c2:=udr q b.p10
 have f0:=ug9 q b.p12
 have b0:=ueo q b.p11
 have b7:=ueR q b.p17
 have c7:=uiy q b.r0
 have f1:=uiz q b.r3
 have b1:=um2 q cut
 have b6:=upi q mn
 have b8:=uARw q tFee
 have c8:=uej q band.cc
 have b2:=udW q (le_refl 0)
 have b9:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have c9:=ueb q band.cap
 have b4:=udX q b.p9
 have d0:=udY q b.p16
 have e0:=uiN q b.p16
 have c6:=ud3 q b.p8
 have f2:=ujf q b.p13
 have f3:=uhS q b.p13
 have c0:=ueI q band.xx
 have d1:=ueC q b.p14
 have c3:=ug5 q rfl
 have b5:=udh q b.n0
 have e7:=ueh q b.n1
 have d2:=udt q b.n3
 have d7:=uCJE q _s rfl
 have c5:=uCJI q _s rfl
 have e1:=uCJf q _s rfl
 have e8:=uCJh q _s rfl
 have e3:=uCLY q _s
 have d5:=uAx6 q _s
 have f6:=uAgK q _s
 have e4:=uAgP q _s
 have d3:=uAyf q _s
 have d4:=uAyi q _s
 have f9:=uww q geo.tr.2
 have f4:=uws q geo.tr.1
 have e2:=usA q geo.tr.2
 have e5:=u2A q geo.tr.1
 have d8:=uAFE q band
 have f7:=uvs q geo.tr.1
 have d6:=uCFq q band
 have f8:=u0M q geo.tr.2
 constructor
 .by_contra! bad
  exact uB3J (z:=q) b5 (atom8 q gate.cross15) (LF6030 q _s) f5 e9 c1 c4 c2 b0 b7 b1 b8 (ugS q bad) c8 b2 b9 b3 c9 b4 c6 c3 d2 d7 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3K (z:=q) _g0 (by change (-1)*q.dt<=0;norm_num[q]) (LF6030 q _s) (LF6042 q _s) d1 (LF6127 q _s) c1 (uCJJ q _s) e3 a9 e6 c2 b0 b7 c7 b1 b6 b8 (uf9 q bad) c8 b2 b9 b3 b4 (ubz q pos) d0 e0 c0 c3 b5 e7 d7 c5 e1 e8 e4 d6 d8 f4 e2
  .exact uB3L (z:=q) (payR701450 q _s) (by change (-1)*q.dt<=0;norm_num[q]) (LF6030 q _s) _g0 (LF6042 q _s) (LF6127 q _s) c1 (uCJJ q _s) e3 a9 e6 c4 c2 f0 b0 b7 c7 b1 b6 b8 (uf9 q bad) c8 b2 b9 b3 b4 (u6I q neg) d0 e0 c6 f2 c0 d1 c3 b5 e7 d7 c5 e1 e8 e4 d6 d8 e5 f9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3M (z:=q) (payR701499 q _s) _g b7 e0 c0 (LF6045 q _s) e2 e5 d9 c1 (atom34 q bad) c4 c2 b0 b1 b6 b8 b2 b9 b3 c9 b4 (ubz q pos) c6 b5 d2 d5 d4
  .exact uB3N (z:=q) _g b6 c0 d1 (LF6045 q _s) (uCFE q band) d9 c1 (atom34 q bad) c4 c2 b0 b7 c7 b1 b8 c8 b2 b9 b3 c9 b4 d0 b5 d2 d5 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3O (z:=q) (payR701450 q _s) (payR950017 q gate.ex78x17) e2 (uCFE q band) f0 b7 _g0 c1 c8 e0 f2 (by change (-1)*q.dt<=0;norm_num[q]) (LF6127 q _s) (LF6030 q _s) (LF6045 q _s) (LF6042 q _s) f4 d8 e3 (uCJF q _s) (uCJJ q _s) (uCJg q _s) a9 c4 c2 b0 b1 b6 b8 (ugA q bad) b2 b9 b3 c9 b4 (ubz q pos) c6 c0 c3 b5 d7 c5 e4 d3
  .exact uB3P (z:=q) (payR701450 q _s) (payR950017 q gate.ex78x17) (LF6045 q _s) (LF6030 q _s) (LF6042 q _s) (by change (-1)*q.dt<=0;norm_num[q]) (LF6127 q _s) b6 b5 d3 (uCJF q _s) d1 (uCJg q _s) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) e6 c1 (uCJJ q _s) d6 a9 c4 c2 b0 b7 b1 b8 (ugA q bad) c8 b2 b9 b3 c9 b4 c6 c0 c3 d7 c5 e1 e3 e4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3Q (z:=q) (payR1400016 q gate.crossRear9) (payR701450 q _s) d5 (LF6042 q _s) (LF6045 q _s) (LF6127 q _s) _g (uCJg q _s) (by change (-1)*q.dt<=0;norm_num[q]) d1 b7 c1 (uCJJ q _s) d6 _g3 d9 c4 c2 b0 b1 b6 b8 (ugL q bad) b2 b3 c9 b4 (ubz q pos) c6 c0 c3 b5 c5 e1 e3 d3
  .exact uB3R (z:=q) (payR1400016 q gate.crossRear9) (payR701450 q _s) (LF6045 q _s) (LF6042 q _s) (LF6127 q _s) _g (uCJg q _s) (by change (-1)*q.dt<=0;norm_num[q]) d1 b6 c1 (uCJJ q _s) d6 _g3 d9 c4 c2 b0 b7 b1 b8 (ugL q bad) c8 b2 b3 c9 b4 c6 c0 c3 b5 c5 e1 e3 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3S (z:=q) b7 e0 d1 _g1 e2 e5 d8 _g c0 (by change (-1)*q.dt<=0;norm_num[q]) (LF6045 q _s) d2 _g2 d9 c1 c4 c2 b0 b1 b6 b8 (ugK q bad) b2 b9 b3 c9 b4 (ubz q pos) c6 b5 d5 d3 d4
  .exact uB3T (z:=q) b6 _g1 (uCFE q band) (BF18176 q gate.crossEven75x77) _g c0 d1 (by change (-1)*q.dt<=0;norm_num[q]) (LF6045 q _s) d2 _g2 d9 c1 c4 c2 b0 b7 c7 b1 b8 (ugK q bad) c8 b2 b9 b3 c9 b4 d0 b5 d5 d3 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3U (z:=q) b7 e0 d1 e2 e5 d8 _g c0 (LF6045 q _s) d9 c1 c4 c2 b0 b1 b6 b8 (ugJ q bad) b2 b9 b3 c9 b4 (ubz q pos) c6 b5 d2 d5 d4
  .exact uB3V (z:=q) b6 (uCFE q band) _g c0 d1 (LF6045 q _s) d9 c1 c4 c2 b0 b7 c7 b1 b8 (ugJ q bad) c8 b2 b9 b3 c9 b4 d0 b5 d2 d5 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3W (z:=q) b7 e6 (by change (-1)*q.dt<=0;norm_num[q]) (LF6030 q _s) (BF9032 q band) a9 e9 c1 c4 c2 b0 b1 b6 b8 (ugC q bad) b2 b9 b3 b4 (ubz q pos) c6 c3 b5 d7 d3 d4
  .exact uB3X (z:=q) e6 (by change (-1)*q.dt<=0;norm_num[q]) (LF6030 q _s) d1 b6 d6 a9 e9 c1 c4 c2 b0 b7 b1 b8 (ugC q bad) c8 b2 b9 b3 b4 c6 c3 b5 d7 d3 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3Y (z:=q) d9 c1 b0 b7 c7 b1 b6 (ugE q bad) b2 b9 b3 (ukz q fee pos) b4 (ubz q pos) d0 c0 c3 b5 d2 c5 d5 d3
  .exact uB3Z (z:=q) d9 c1 b0 c7 f1 b1 b6 b8 (ugE q bad) b2 b9 b3 b4 d0 f3 c0 c3 b5 d2 c5 d5 f6 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtW (z:=q) f5 e9 c1 b0 b7 c7 b1 b6 (ugB q bad) b2 b9 b3 (ukz q fee pos) b4 (ubz q pos) d0 c0 c3 b5 d2 c5 d4
  .exact uBtX (z:=q) f5 e9 c1 b0 b7 c7 f1 b1 b6 b8 (ugB q bad) b2 b9 b3 b4 d0 f3 c0 c3 b5 d2 c5 d4
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB3a (z:=q) (atom4822 q badx23) (atom4824 q bad75) (guard77x9642 q gate.cross22) (by change (-1)*q.dt<=0;norm_num[q]) (LF6042 q _s) (LF6127 q _s) (ulDWide q b.n3 badx23) _g0 (uCJF q _s) (uCJg q _s) (LF5189 q _s0) c4 (uoP q b.r1) c1 (uCJJ q _s) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) c7 d0 a9 e6 c2 f0 b0 b7 b1 b6 b8 (uhRWide q b.n3 badx6) c8 b2 b9 b3 c9 b4 (ubz q pos) e0 c6 f2 c0 c3 b5 e7 d7 c5 e1 e8 e4 d6 d8 f7 f8
  .exact uB3b (z:=q) (payR1947710 q _s) (payR950017 q gate.ex78x17) (by change (-1)*q.dt<=0;norm_num[q]) (LF6042 q _s) (LF6127 q _s) (ulDWide q b.n3 badx23) (uCJF q _s) (uCJg q _s) (LF5189 q _s0) b6 _g0 c1 (uCJJ q _s) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 e6 c4 c2 b0 b7 b1 b8 (uhRWide q b.n3 badx6) c8 b2 b9 b3 b4 c6 c0 d1 c3 b5 e7 d7 c5 e1 e8 e4 d6 d8
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB3c (z:=q) d9 c1 b0 b7 c7 b1 b6 b8 (ugj q badL) b2 b9 b3 b4 (ubz q pos) d0 c0 c3 b5 c5 d5 d3 d4
  .exact uB3d (z:=q) d9 c1 b0 c7 f1 b1 b6 b8 (ugj q badL) b2 b9 b3 b4 d0 f3 c0 c3 b5 d2 c5 d5 f6 d3
theorem uCYI {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g1:=guard77x9640 q gate.nqFour76
 have _g2:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine256:=band.fine256 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have d7:=atom10 q gate.crossFour68
 have d8:=atom19 q gate.short41b
 have d9:=atom29 q fine256
 have b0:=udf q b.p15
 have c6:=ue8 q r.r3
 have b7:=udr q b.p10
 have c4:=ud8 q r.r0
 have e2:=uen q r.r4
 have c7:=ueo q b.p11
 have c8:=ueR q b.p17
 have c9:=ueE q r.r6
 have b1:=um2 q cut
 have e0:=upi q mn
 have b2:=uARw q tFee
 have b5:=uej q band.cc
 have c5:=udW q r.dn
 have e6:=ujr q hoff
 have e7:=uf5 q r.tn
 have d0:=ugu q r.ht
 have c0:=udy q r.un
 have e8:=ufd q r.ha
 have d5:=ueb q band.cap
 have f0:=ufe q r.sn
 have b3:=udX q b.p9
 have d2:=udY q b.p16
 have g1:=uiN q b.p16
 have b8:=ud3 q b.p8
 have f1:=ueI q band.xx
 have b9:=ueC q b.p14
 have f2:=ug5 q rfl
 have b6:=udh q b.n0
 have c1:=ueh q b.n1
 have b4:=udt q b.n3
 have c2:=uAfe q prices
 have f4:=uCJJ q prices
 have f5:=uCJg q prices
 have d3:=uAxS q prices
 have f6:=uAx6 q prices
 have d4:=uAgK q prices
 have c3:=uAgP q prices
 have e1:=uAyi q prices
 have g2:=uml q geo.tr.1
 have f8:=uAe0 q band
 have d6:=uCEi q band
 have f9:=uAvQ q geo.tr.2
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrU (z:=q) (payR1400022 q gate.shortK9) (payR1907200 q prices) (payR700716 q prices) (payR700720 q prices) (payR701450 q prices) (payR950014 q gate.ex78x14) (payR950016 q gate.ex78x16) _g1 _g2 (LF6030 q prices) (LF6042 q prices) (LF6127 q prices) d6 d7 d8 d9 b0 c6 e2 b1 e0 b2 (ugDOld77 q mv.tn bad) d0 c0 e8 f0 b3 (ubz q pos) b6 c1 b4 d4 c3
  .exact uBrf (z:=q) (payR1400022 q gate.shortK9) (upi q mn) (payR1907200 q prices) (payR700716 q prices) (payR700720 q prices) (payR701450 q prices) (payR950014 q gate.ex78x14) (payR950016 q gate.ex78x16) _g1 _g2 (LF6030 q prices) (LF6042 q prices) (LF6127 q prices) b9 f8 d7 d8 d9 b0 c6 c4 e2 c9 b1 b2 (ugDOld77 q mv.tn bad) b5 d0 c0 e8 f0 b3 d2 b6 c1 b4 d4 c3
 .by_contra! bad
  exact uBrq (z:=q) d8 d9 b0 b7 c7 c8 b1 b2 (ugb q bad) b5 c5 c0 d5 b3 b8 c1 b4 c3 e1
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBr1 (z:=q) (LF6030 q prices) (payR700265 q prices) (LF6039 q prices) (LF6040 q prices) (LF6041 q prices) (LF6042 q prices) b6 (LF6043 q prices) b4 (LF5234 q prices) (LF5235 q prices) d8 d9 b0 b7 c7 c8 b1 e0 b2 b5 c5 e6 e7 c0 b3 (ubz q pos) g1 b8 f1 b9 f2 c1 c2 f4 f5 d3 f6 c3 e1 d6 g2 f9 (uhm q ⟨ht,bad⟩)
  .exact uBsC (z:=q) (uqA q b.hz) (uAyf q prices) (LF6039 q prices) (LF6040 q prices) (LF6041 q prices) (LF6042 q prices) b6 (LF6127 q prices) e0 (LF6043 q prices) d6 b4 (LF5234 q prices) (LF5235 q prices) d8 d9 b0 b7 c7 c8 b1 b2 b5 c5 e6 e7 c0 b3 b8 f1 b9 f2 c1 c2 f4 f5 d3 f6 c3 e1 f8 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have g0:=atom17 q failB
   have b0:=udf q b.p15
   have c6:=ue8 q r.r3
   have b7:=udr q b.p10
   have c4:=ud8 q r.r0
   have c9:=ueE q r.r6
   have b1:=um2 q cut
   have b2:=uARw q tFee
   have e3:=uft q boost0
   have b5:=uej q band.cc
   have e4:=uiY q bound
   have e5:=uid q gm
   have d1:=ug3 q jn
   have e9:=umJ q ln
   have b3:=udX q b.p9
   have d2:=udY q b.p16
   have b8:=ud3 q b.p8
   have b9:=ueC q b.p14
   have b6:=udh q b.n0
   have c1:=ueh q b.n1
   have b4:=udt q b.n3
   have c2:=uAfe q prices
   have d3:=uAxS q prices
   have d4:=uAgK q prices
   have c3:=uAgP q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBsN (z:=q) (payR700265 q prices) (payR701499 q prices) (atom2 q bad3) (uqA q b.hz) (atom4817 q failB) (atom4818 q bad8) (LF6040 q prices) (LF6127 q prices) (uf5 q r.tn) (ueI q band.xx) (uCJJ q prices) (LF6041 q prices) (LF6045 q prices) (uen q r.r4) (udW q r.dn) (atom6 q bad6) (atom7 q bad7) (uAyf q prices) (uAyi q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (LF5234 q prices) (atom29 q fine256) (LF5235 q prices) (uAe0 q band) (atom3 q bad4) g0 b0 c6 b7 c4 b1 b2 e3 b5 e4 e5 d1 e9 b3 (ubz q pos) b8 b9 b6 c1 b4 c2 d3 d4 c3
   .exact uBsY (z:=q) (payR700265 q prices) (atom2 q bad3) (uqA q b.hz) (atom4817 q failB) (atom4818 q bad8) (LF6040 q prices) (LF6127 q prices) (uf5 q r.tn) (ueI q band.xx) (uCJJ q prices) (LF6041 q prices) (LF6045 q prices) (uen q r.r4) (udW q r.dn) (atom6 q bad6) (atom7 q bad7) (uAyf q prices) (uAyi q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (LF5234 q prices) (atom29 q fine256) (LF5235 q prices) (uAe0 q band) (atom3 q bad4) g0 b0 c6 b7 c4 c9 b1 b2 e3 b5 e4 e5 d1 e9 b3 d2 b8 b9 b6 c1 b4 c2 d3 d4 c3
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have d7:=atom10 q gate.crossFour68
   have b0:=udf q b.p15
   have b7:=udr q b.p10
   have c4:=ud8 q r.r0
   have c7:=ueo q b.p11
   have c8:=ueR q b.p17
   have c9:=ueE q r.r6
   have b1:=um2 q cut
   have b2:=uARw q tFee
   have b5:=uej q band.cc
   have c5:=udW q r.dn
   have d0:=ugu q r.ht
   have c0:=udy q r.un
   have d1:=ug3 q jn
   have d5:=ueb q band.cap
   have b3:=udX q b.p9
   have d2:=udY q b.p16
   have b8:=ud3 q b.p8
   have b9:=ueC q b.p14
   have b6:=udh q b.n0
   have b4:=udt q b.n3
   have c2:=uAfe q prices
   have f3:=uCJF q prices
   have f7:=uAyf q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBsj (z:=q) (uen q r.r4) (atom29 q fine256) (ueI q band.xx) (uAyi q prices) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF6041 q prices) (LF6045 q prices) (LF6030 q prices) d7 b0 b7 c4 c7 b1 b2 (ugM q bad) b5 c5 d0 c0 d1 d5 b3 (ubz q pos) b8 b9 b6 b4 c2 f3 f7
   .exact uBsu (z:=q) (uen q r.r4) (atom29 q fine256) (ueI q band.xx) (uAyi q prices) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF6041 q prices) (LF6045 q prices) (LF6030 q prices) d7 b0 b7 c4 c8 c9 b1 b2 (ugM q bad) b5 c5 d0 c0 d1 d5 b3 d2 b8 b9 b6 b4 c2 f3 f7
theorem stf32 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spprices
 have _g:=atom11130 q gate.crossEven73x77
 have _g0:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have f8:=atom10 q gate.crossFour68
 have g5:=atom11 q gate.crossFour73
 have e1:=atom12 q gate.cross3
 have e7:=atom13 q gate.crossEven73
 have g1:=atom18 q gate.short63
 have e6:=atom19 q gate.short41b
 have f3:=atom20 q gate.wr72
 have c5:=udf q b.p15
 have c1:=udr q b.p10
 have e2:=ug9 q b.p12
 have b0:=ueo q b.p11
 have f1:=uwd q b.r2
 have b4:=ueR q b.p17
 have c3:=uiy q b.r0
 have c9:=umC q cut
 have d4:=uon q mn
 have f4:=uoP q b.r1
 have f5:=uiz q b.r3
 have d3:=upJ q cutX
 have b6:=uARo q tFee
 have b8:=uej q band.cc
 have b1:=udW q (le_refl 0)
 have d0:=uf5 q (le_refl 0)
 have c6:=ui6 q ht
 have b2:=udy q (le_refl 0)
 have b7:=ueb q band.cap
 have b5:=udX q b.p9
 have c4:=udY q b.p16
 have e9:=uiN q b.p16
 have d7:=ud3 q b.p8
 have f9:=ujf q b.p13
 have g0:=uhS q b.p13
 have c2:=ueI q band.xx
 have d8:=ueC q b.p14
 have f6:=uuE q rfl
 have d9:=ug5 q rfl
 have g3:=uqA q b.hz
 have b3:=udh q b.n0
 have d1:=ueh q b.n1
 have c8:=udt q b.n3
 have b9:=give7 q _s
 have d2:=give35 q _s
 have f0:=give44 q _s
 have d5:=give63 q _s
 have g2:=uCI3 q _s0 rfl
 have f7:=uCKF q _s rfl (by norm_num [q])
 have e3:=uCLI q _s rfl
 have d6:=uAxz q _s
 have g4:=uAyS q _s
 have c7:=uAT1 q _s
 have c0:=uAgW q _s
 have f2:=uml q geo.tr.1
 have e8:=uws q geo.tr.1
 have e4:=usA q geo.tr.2
 have e0:=uATa q band
 have e5:=u7N q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3e (z:=q) c8 c0 b4 b8 d0 c2 b3 b9 c7 (BF9014 q band) a8 f8 e6 c5 c1 b0 c9 d4 d3 b6 (ugS q bad) b1 c6 b2 b7 b5 (ubz q pos) d7 d9 d2 f0 e3
  .exact uB3f (z:=q) c8 c0 d0 b3 b9 c7 (BF9014 q band) a8 f8 e6 c5 c1 b0 b4 b6 (ugS q bad) b8 b1 c6 b2 b7 b5 d7 c2 d8 d9 d2 f0 e3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3g (z:=q) a9 g1 f3 c5 c1 e2 b0 f1 b4 c3 c9 d4 f4 d3 b6 (uf9 q bad) b8 b1 d0 c6 b2 b7 (ukz q fee pos) b5 (ubz q pos) c4 e9 c2 b3 d1 b9 d5 c7 c0 e5 f2 e4
  .exact uB3h (z:=q) a9 g1 f3 c5 c1 e2 b0 b4 c3 c9 d4 d3 b6 (uf9 q bad) b8 b1 d0 c6 b2 b7 b5 c4 f9 c2 d8 b3 d1 b9 d5 c7 c0 e5 f2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3i (z:=q) e1 (atom34 q bad) c5 c1 b0 b4 c3 b6 b8 b1 c6 b2 b7 (ukz q fee pos) b5 c4 b3 c8 d6 c7 c0
  .exact uB3j (z:=q) e1 b9 c0 e7 (atom34 q bad) c5 c1 b0 b4 c3 b6 b8 b1 c6 b2 b7 b5 c4 c2 d8 d9 b3 c8 d2 e3 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3k (z:=q) a8 a9 e6 f3 c5 c1 e2 b0 f1 b4 c3 c9 d4 f4 d3 b6 (ugA q bad) b8 b1 c6 b2 b7 (ukz q fee pos) b5 (ubz q pos) c4 e9 c2 d9 b3 d1 c8 b9 d2 d5 e3 c7 c0 e0 e8 e4
  .exact uB3l (z:=q) a8 a9 e6 f3 c5 c1 b0 b4 b6 (ugA q bad) b8 b1 c6 b2 b7 b5 d7 c2 d8 d9 b3 d1 c8 b9 d2 d5 e3 c7 c0 e0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3m (z:=q) (payR1400016 q gate.crossRear9) (payR1646570 q _s) (payR950001 q gate.ex78x1) (BF9027 q band) d4 d3 (by change q.dt<=0;norm_num[q]) (LF5190 q _s) d6 e1 b8 d0 c2 b9 e0 _g0 e7 c5 c1 b0 b4 c9 b6 (ugL q bad) b1 b2 b7 b5 (ubz q pos) d7 b3 d1 d5 c7 c0
  .exact uB3n (z:=q) (payR1400016 q gate.crossRear9) (payR1646570 q _s) (payR950001 q gate.ex78x1) c3 c4 c7 (LF5190 q _s) d5 d6 (by change q.dt<=0;norm_num[q]) e1 e0 (BF8005 q band) _g0 e7 c5 c1 b0 b4 b6 (ugL q bad) b8 b1 d0 b2 b7 b5 d7 c2 d8 b3 d1 b9 c0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3o (z:=q) (LF5190 q _s) e1 e7 c5 c1 b0 b4 c3 b6 (ugK q bad) b8 b1 c6 b2 b7 (ukz q fee pos) b5 c4 c2 f6 b3 f7 d6 c0
  .exact uB3p (z:=q) e1 e7 c5 c1 b0 b4 c3 b6 (ugK q bad) b8 b1 c6 b2 b7 b5 c4 c2 d8 b3 b9 d2 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3q (z:=q) d2 e1 c5 c1 b0 b4 c3 b6 (ugJ q bad) b8 b1 c6 b2 b7 (ukz q fee pos) b5 c4 b3 c8 d6 c7 c0
  .exact uB3r (z:=q) b4 b9 c0 e1 c5 c1 b0 c3 b6 (ugJ q bad) b8 b1 c6 b2 b7 b5 c4 d7 c2 d8 d9 b3 c8 d2 e3 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3s (z:=q) (payR1400022 q gate.shortK9) (payR1646570 q _s) a8 a9 f8 e6 c5 c1 e2 b0 f1 b4 c3 c9 d4 f4 d3 b6 (ugC q bad) b8 b1 d0 c6 b2 b7 (ukz q fee pos) b5 (ubz q pos) c4 e9 c2 d9 b3 c8 b9 d2 f0 d5 e3 c7 c0 e0 e8 e4
  .exact uB3t (z:=q) (payR1400022 q gate.shortK9) (payR1646570 q _s) (payR950017 q gate.ex78x17) a8 a9 f8 e6 c5 c1 b0 b4 b6 (ugC q bad) b8 b1 d0 c6 b2 b7 b5 d7 c2 d8 d9 b3 c8 b9 d2 f0 d5 e3 c7 c0 e0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB3u (z:=q) (by change q.dt<=0;norm_num[q]) (LF5190 q _s) e7 b0 b4 c3 c9 d4 d3 (ugE q bad) b1 b2 b7 (ukz q fee pos) b5 (ubz q pos) c4 f6 b3 d1 b9 f7 d6 c0
  .exact uB3v (z:=q) b0 c3 d1 c8 (LF5190 q _s) e1 e7 c9 f5 b6 (ugE q bad) b8 b1 b2 b7 b5 c4 g0 c2 f6 b3 b9 d2 f7 d6 g4 c0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtY (z:=q) e6 b0 b4 c3 c9 d4 d3 (ugB q bad) b1 d0 b2 (ukz q fee pos) b5 (ubz q pos) c4 b3 d1 c8 b9
  .exact uBtZ (z:=q) f8 e6 b0 b4 c3 c9 f5 d3 b6 (ugB q bad) b1 d0 b2 c4 g0 c2 g3 b3 d1 c8 b9
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB3w (z:=q) (payR1400003 q gate.short63) (payR1400022 q gate.shortK9) (payR1646570 q _s) (payR950017 q gate.ex78x17) b8 d7 (atom4822 q badx23) (atom4824 q bad75) f4 (LF6238 q _s) b9 (LF5205 q _s0) d0 a9 e6 f3 c5 c1 e2 b0 f1 b4 c3 c9 d4 d3 b6 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) b1 c6 b2 b7 b5 (ubz q pos) c4 e9 c2 d9 b3 d1 d5 g2 c7 c0 e5 e8 e4
  .exact uB3x (z:=q) (payR1400022 q gate.shortK9) (payR950017 q gate.ex78x17) g1 (atom4822 q badx23) (atom4824 q bad75) d2 (LF6238 q _s) (BF9061 q band) b9 (LF5205 q _s0) d0 a9 e6 f3 c5 c1 e2 b0 b4 c3 c9 d4 d3 b6 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) b8 b1 c6 b2 b7 b5 c4 d7 f9 c2 d8 d9 b3 d1 d5 g2 c7 c0 e5 f2
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB3y (z:=q) (boost77x157097 q _s) (payR1646570 q _s) (payR703882 q _s) (payR950001 q gate.ex78x1) (payR950009 q gate.ex78x9) (payR950010 q gate.ex78x10) (umf q badR) f0 c7 _g (u2A q geo.tr.1) (uCFG q band) (uAeu q geo.tr.1) d2 c1 b8 e9 c2 d8 e2 f5 f9 d5 f2 e8 e4 e5 (BF9003 q geo.tr.2) (BF9014 q band) (BF9064 q band) (BF9061 q band) (BF9026 q band) (BF9051 q band) d0 c8 (LF5190 q _s) d7 e1 e0 e7 b0 b4 c3 c9 d4 d3 b6 (ugj q badL) b1 c6 b2 b7 b5 (ubz q pos) c4 b3 d1 b9 d6 c0
  .exact uB3z (z:=q) (payR1646570 q _s) (payR703882 q _s) (payR950009 q gate.ex78x9) (payR950010 q gate.ex78x10) c6 d7 d6 c7 _g (atom140972 q gate.crossRear9) (boost77x157097 q (by simpa only [q,mul_zero,add_zero] using prices)) (u2A q geo.tr.1) (uCFG q band) (uAeu q geo.tr.1) c1 e9 d8 d2 (LF6238 q _s) e2 f1 f0 d5 f2 e8 e4 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9014 q band) (BF9064 q band) (BF9061 q band) (BF9026 q band) (BF9051 q band) c8 (LF5190 q _s) b4 e1 d4 d3 e5 e7 b0 c3 c9 f5 b6 (umf q badR) (ugj q badL) b8 b1 d0 b2 b7 b5 c4 g0 c2 f6 b3 d1 b9 f7 c0
theorem movf32 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g2:=atom11 q gate.crossFour73
 have _g3:=atom8 q gate.cross15
 have ex32:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  .exact .inl h
  .rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   .exact .inr (.inr (.inl z0))
   .exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   .exact .inr (.inr (.inr (.inl z0)))
  .exact .inr (.inl h)
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f3:=atom10 q gate.crossFour68
 have h0:=atom11 q gate.crossFour73
 have c4:=atom19 q gate.short41b
 have h3:=atom27 q fit.size
 have b0:=udf q b.p15
 have c5:=ue8 q r.r3
 have d1:=udr q b.p10
 have c6:=ud8 q r.r0
 have c7:=uen q r.r4
 have e7:=ueo q b.p11
 have d6:=ueR q b.p17
 have c8:=ueE q r.r6
 have b7:=umC q cut
 have e9:=upJ q cutX
 have b1:=uARo q tFee
 have f4:=unh q r.bn
 have b2:=uej q band.cc
 have b3:=udW q r.dn
 have f7:=ujr q hoff
 have f0:=uf5 q r.tn
 have f9:=ugu q r.ht
 have c0:=udy q r.un
 have d8:=ufd q r.ha
 have b4:=ueb q band.cap
 have e0:=ufe q r.sn
 have b5:=udX q b.p9
 have c9:=udY q b.p16
 have d2:=ud3 q b.p8
 have b6:=ueI q band.xx
 have b8:=ueC q b.p14
 have g2:=ug5 q rfl
 have g3:=uqA q b.hz
 have d3:=udh q b.n0
 have c1:=ueh q b.n1
 have c2:=udt q b.n3
 have d0:=give7 q prices
 have e1:=give35 q prices
 have f1:=give44 q prices
 have g4:=give63 q prices
 have e2:=give65 q prices
 have e3:=give72 q prices
 have e4:=give88 q prices
 have e5:=uAwZ q prices
 have d4:=uAfr q prices
 have g5:=uCKE q prices
 have e6:=uAxV q prices
 have g6:=uCLJ q prices
 have g7:=uAxz q prices
 have g8:=uAyS q prices
 have b9:=uAT1 q prices
 have c3:=uAgW q prices
 have d5:=uwt q band
 have g9:=u4R q ex32
 have f2:=u4S q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBs5 (z:=q) (payR702665 q prices) (uz4 q r.r5) d6 (uiN q b.p16) (ujf q b.p13) (guard77x9640 q gate.nqFour76) (u2A q geo.tr.1) (uon q (by have hv:=band.mn;norm_num at hv;exact hv)) b1 _g3 b9 c3 h0 b2 b3 b6 (LF6243 q prices) d5 f3 c4 b0 c5 c6 c7 c8 b7 e9 (ugDOld77 q mv.tn bad) f9 c0 d8 b4 e0 (ukz q fee pos) b5 (ubz q pos) c9 d3 c1 c2 d0 g8
  .exact uBtG (z:=q) (payR702665 q prices) f2 (uCFf q band) b8 _g3 b9 c3 h0 b3 (LF6243 q prices) d5 f3 c4 b0 c5 c6 c7 c8 b7 b1 (ugDOld77 q mv.tn bad) b2 f9 c0 d8 b4 e0 b5 c9 b6 d3 c1 c2 d0 g8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtR (z:=q) c4 b0 d1 e7 d6 b1 (ugb q bad) b2 b3 c0 b4 (ukz q fee pos) b5 d2 b8 c1 c2 f1 c3
  .exact uBtc (z:=q) c4 b0 d1 e7 d6 b1 (ugb q bad) b2 b3 f0 c0 b4 b5 d2 b6 b8 c1 c2 d0 c3
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBtl (z:=q) (payR700565 q prices) (payR700566 q prices) (LF6116 q prices) (LF6117 q prices) (LF6118 q prices) f3 _g2 c4 h3 b0 d1 e7 d6 b7 b1 f4 b2 b3 f7 f0 c0 b4 (ukz q fee pos) b5 (ubz q pos) d2 b6 b8 g2 g3 d3 c1 c2 d0 e1 f1 g4 e2 e3 e4 e5 d4 g5 e6 g6 g7 b9 c3 d5 g9 f2 (uhm q ⟨ht,bad⟩)
  .exact uBtu (z:=q) (payR700565 q prices) (payR700566 q prices) (LF6116 q prices) (LF6117 q prices) (LF6118 q prices) f3 _g2 c4 h3 b0 d1 e7 d6 b7 b1 f4 b2 b3 f7 f0 c0 b4 b5 d2 b6 b8 g2 g3 d3 c1 c2 d0 e1 f1 g4 e2 e3 e4 e5 d4 g5 e6 g6 g7 b9 c3 d5 g9 f2 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g0:=atom11 q gate.crossFour73
   have _g1:=atom12 q gate.cross3
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have e8:=atom17 q failB
   have c4:=atom19 q gate.short41b
   have b0:=udf q b.p15
   have c5:=ue8 q r.r3
   have d1:=udr q b.p10
   have c6:=ud8 q r.r0
   have c7:=uen q r.r4
   have c8:=ueE q r.r6
   have b7:=umC q cut
   have b1:=uARo q tFee
   have d7:=uft q boost0
   have b2:=uej q band.cc
   have b3:=udW q r.dn
   have f5:=uiY q bound
   have f6:=uid q gm
   have g1:=ug3 q jn
   have b4:=ueb q band.cap
   have d9:=uge q lm
   have b5:=udX q b.p9
   have c9:=udY q b.p16
   have d2:=ud3 q b.p8
   have b6:=ueI q band.xx
   have b8:=ueC q b.p14
   have d3:=udh q b.n0
   have c1:=ueh q b.n1
   have c2:=udt q b.n3
   have d0:=give7 q prices
   have e2:=give65 q prices
   have e3:=give72 q prices
   have e5:=uAwZ q prices
   have d4:=uAfr q prices
   have e6:=uAxV q prices
   have b9:=uAT1 q prices
   have c3:=uAgW q prices
   have d5:=uwt q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBt5 (z:=q) (payR1646570 q prices) (payR700565 q prices) (payR700566 q prices) (atom1 q bad1) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (uiy q b.r0) (uk5 q r.r7) (ugu q r.ht) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (atom4817 q failB) (atom4819 q bad9) (atom4821 q bad11) (LF6238 q prices) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF9051 q band) _g1 (LF6116 q prices) (LF6117 q prices) (LF6118 q prices) _g0 (LF5236 q prices) (LF5190 q prices) b8 (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (BF8001 q band) (BF8006 q band) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom7 q bad7) e8 c4 b0 c5 d1 c6 c7 c8 b7 b1 d7 b2 b3 f5 f6 g1 b4 d9 b5 (ubz q pos) c9 d2 b6 d3 c1 c2 d0 e2 e3 e5 d4 e6 b9 c3 d5
   .exact uBuG (z:=q) (payR1646570 q prices) (payR700565 q prices) (payR700566 q prices) (atom1 q bad1) (atom4817 q failB) (atom4821 q bad11) (boost77x39652 q prices) (BF8007 q band) (BF9051 q band) _g1 (LF6116 q prices) (LF6117 q prices) (LF6118 q prices) _g0 (LF5236 q prices) (LF5190 q prices) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (BF8001 q band) (BF8006 q band) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom7 q bad7) e8 c4 b0 c5 d1 c6 c7 c8 b7 b1 d7 b2 b3 f5 f6 g1 b4 d9 b5 c9 d2 b6 b8 d3 c1 c2 d0 e2 e3 e5 d4 e6 b9 c3 d5
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=atom12 q gate.cross3
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have tFee:=tight rfl
   norm_num at tFee
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have e8:=atom17 q failB
   have c4:=atom19 q gate.short41b
   have h4:=atom43 q fit.area
   have b0:=udf q b.p15
   have c5:=ue8 q r.r3
   have c6:=ud8 q r.r0
   have c7:=uen q r.r4
   have c8:=ueE q r.r6
   have b7:=umC q cut
   have h5:=uon q mn
   have e9:=upJ q cutX
   have b1:=uARo q tFee
   have d7:=uft q boost0
   have b2:=uej q band.cc
   have b3:=udW q r.dn
   have f8:=ulq q jt
   have c0:=udy q r.un
   have g0:=uiE q gn
   have d8:=ufd q r.ha
   have b4:=ueb q band.cap
   have d9:=uge q lm
   have e0:=ufe q r.sn
   have b5:=udX q b.p9
   have c9:=udY q b.p16
   have b6:=ueI q band.xx
   have b8:=ueC q b.p14
   have e1:=give35 q prices
   have e4:=give88 q prices
   have d4:=uAfr q prices
   have b9:=uAT1 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBuP (z:=q) (payR1646570 q prices) (ug3 q jn) (payR700562 q prices) (LF6117 q prices) (uf5 q r.tn) (udr q b.p10) _g c6 (ueR q b.p17) c8 b2 (ujr q hoff) c9 (ud3 q b.p8) (ug5 q rfl) (udh q b.n0) (udt q b.n3) (by change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0;dsimp only [q];linarith only [fit.width]) (LF5236 q prices) (unh q r.bn) b6 (give7 q prices) (uAgW q prices) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uwt q band) a8 a9 e8 c4 h4 b0 c5 c7 b7 h5 e9 b1 (ugM q bad) d7 b3 f8 c0 g0 d8 b4 d9 e0 b5 (ubz q pos) e1 e4 b9
   .exact uBuW (z:=q) (payR1646570 q prices) (ug3 q jn) (payR700562 q prices) (LF6117 q prices) (uf5 q r.tn) (udr q b.p10) _g (ueR q b.p17) (ujr q hoff) b4 (ud3 q b.p8) (ug5 q rfl) (udh q b.n0) (udt q b.n3) (by change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0;dsimp only [q];linarith only [fit.width]) (LF5236 q prices) (unh q r.bn) (give7 q prices) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) b7 (uAgW q prices) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (uwt q band) a8 a9 e8 c4 h4 b0 c5 c6 c7 c8 b1 (ugM q bad) d7 b2 b3 f8 c0 g0 d8 d9 e0 b5 c9 b6 b8 e1 e4 d4 b9
end ProximityPrize.SubmissionBinaryLower.ucl
