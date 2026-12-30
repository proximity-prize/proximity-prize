import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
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
theorem stf512 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spprices
 have _g:=atom12 q gate.cross3
 have _g0:=atom11130 q gate.crossEven73x77
 have _g1:=atom9 q gate.crossPlus73
 have _g2:=guard77x9642 q gate.cross22
 have _g3:=atom11 q gate.crossFour73
 have _g4:=atom8 q gate.cross15
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have f6:=atom11 q gate.crossFour73
 have d7:=atom13 q gate.crossEven73
 have e9:=atom18 q gate.short63
 have e7:=atom19 q gate.short41b
 have e0:=atom20 q gate.wr72
 have c4:=atom30 q fine512
 have c2:=udf q b.p15
 have c0:=udr q b.p10
 have e3:=ug9 q b.p12
 have b5:=ueo q b.p11
 have c1:=ueR q b.p17
 have d3:=uiy q b.r0
 have e4:=uiz q b.r3
 have b0:=um3 q cut
 have b6:=un3 q mn
 have b7:=uARy q tFee
 have d4:=uej q band.cc
 have b1:=udW q (le_refl 0)
 have b2:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have c5:=ueb q band.cap
 have b4:=udX q b.p9
 have d5:=udY q b.p16
 have d8:=uiN q b.p16
 have c7:=ud3 q b.p8
 have e5:=ujf q b.p13
 have e6:=uhS q b.p13
 have c3:=ueI q band.xx
 have c6:=ueC q b.p14
 have b8:=udh q b.n0
 have c8:=ueh q b.n1
 have d2:=udt q b.n3
 have c9:=uAwc q _s
 have d0:=uAwf q _s
 have d6:=uCLd q _s
 have f0:=uAyY q _s
 have d9:=uAgS q _s
 have b9:=uAyw q _s
 have f5:=uww q geo.tr.2
 have e8:=uws q geo.tr.1
 have e1:=usA q geo.tr.2
 have e2:=u2A q geo.tr.1
 have f1:=uAeu q geo.tr.1
 have f2:=uvs q geo.tr.1
 have f3:=u0M q geo.tr.2
 have d1:=uCFr q band
 have f4:=uCFs q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB30 (z:=q) c1 (uf5 q (le_refl 0)) d8 e1 e2 (uCFL q band) c4 c3 _g4 (LF6031 q _s) e7 c2 c0 b5 b0 b6 b7 (ugS q bad) b1 b2 b3 b4 (ubz q pos) c7 c6 d2 c9 d9 b9
  .exact uB31 (z:=q) d4 (uf5 q (le_refl 0)) _g2 (boost77x21002 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x21004 q (by simpa only [q,mul_zero,add_zero] using prices)) (uCFL q band) c4 c3 _g4 (LF6031 q _s) e7 c2 c0 b5 c1 b0 b6 b7 (ugS q bad) b1 b2 b3 b4 c7 c6 d2 c9 d9 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB32 (z:=q) _g1 (uf5 q (le_refl 0)) (uqA q b.hz) (LF6024 q _s) e0 c4 c0 c1 b0 b6 b7 (uf9 q bad) b1 b2 b3 b4 (ubz q pos) d8 c3 b8 c8 d0 b9 d1 f2 e1
  .exact uB33 (z:=q) e9 (by change (-1)*q.dt<=0;norm_num[q]) (LF6024 q _s) e0 c4 c2 c0 e3 b5 c1 d3 b0 b6 b7 (uf9 q bad) d4 b1 b2 b3 b4 d5 d8 c7 e5 c3 c6 b8 c8 d0 b9 f1 d1 e2 f5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB34 (z:=q) (payR702660 q _s) _g e3 c1 d8 e5 e2 d7 (atom34 q bad) c2 c0 b5 b0 b6 b7 b1 b2 b3 c5 b4 (ubz q pos) c7 c6 b8 d2 c9 d6
  .exact uB35 (z:=q) _g c4 d4 (uCFL q band) d7 (atom34 q bad) c2 c0 b5 c1 d3 b0 b6 b7 b1 b2 b3 c5 b4 d5 c6 b8 d2 c9 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB36 (z:=q) (payR950017 q gate.ex78x17) (uqA q b.hz) (LF6024 q _s) (LF6031 q _s) _g2 e1 (uCFL q band) e3 d8 e5 c1 e2 e0 c4 c2 c0 b5 b0 b6 b7 (ugA q bad) b1 b2 b3 c5 b4 (ubz q pos) c7 c9 d9 b9
  .exact uB37 (z:=q) (payR702039 q _s) b6 (LF6024 q _s) d4 d1 e0 c4 c2 c0 b5 c1 b0 b7 (ugA q bad) b1 b2 b3 c5 b4 c7 c6 c9 d9 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB38 (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) (uf5 q (le_refl 0)) (LF6024 q _s) d4 d1 _g c8 _g3 d7 c4 c2 c0 b5 b0 b6 b7 (ugL q bad) b1 b2 b3 c5 b4 (ubz q pos) c7 c3 b8 d0 b9
  .exact uB39 (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) (LF6024 q _s) d4 d1 _g c8 _g3 d7 c4 c2 c0 b5 c1 b0 b7 (ugL q bad) b1 b2 b3 c5 b4 c7 c3 c6 b8 d0 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4A (z:=q) _g0 _g d8 c1 e8 e1 d7 c2 c0 b5 b0 b6 b7 (ugK q bad) b1 b2 b3 c5 b4 (ubz q pos) c7 c6 b8 d2 c9 d6
  .exact uB4B (z:=q) _g0 _g b9 d4 c4 d1 d7 c2 c0 b5 c1 d3 b0 b6 b7 (ugK q bad) b1 b2 b3 c5 b4 d5 c6 b8 d2 c9 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4C (z:=q) (payR702660 q _s) _g0 _g d7 c2 c0 b5 b0 b6 b7 (ugJ q bad) b1 b2 b3 c5 b4 (ubz q pos) c7 c6 b8 d2 c9 d6
  .exact uB4D (z:=q) (payR702660 q _s) c4 d4 c7 b9 (uCFL q band) (BF8043 q gate.crossEven75) _g d7 c2 c0 b5 c1 d3 b0 b6 b7 (ugJ q bad) b1 b2 b3 c5 b4 d5 c6 b8 d2 c9 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4E (z:=q) (payR702039 q _s) (payR950017 q gate.ex78x17) c3 _g1 (by change (-1)*q.dt<=0;norm_num[q]) (LF6031 q _s) c4 d1 e0 c2 c0 b5 b0 b6 b7 (ugC q bad) b1 b2 b3 c5 b4 (ubz q pos) c7 c6 b8 c9 b9
  .exact uB4F (z:=q) (payR1946810 q _s) (udt q b.n3) (payR702039 q _s) (uAgS q _s) (payR950015 q gate.ex78x15) (payR950017 q gate.ex78x17) c3 _g1 (by change (-1)*q.dt<=0;norm_num[q]) (LF6031 q _s) d4 c4 d1 e0 c2 c0 b5 c1 b0 b6 b7 (ugC q bad) b1 b2 b3 c5 b4 c7 c6 b8 c9 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4G (z:=q) c8 d7 c4 b5 c1 d3 b0 b6 (ugE q bad) b1 b2 b3 (ukz q fee pos) b4 (ubz q pos) d5 c3 b8 d0 d6 d9 b9
  .exact uB4H (z:=q) c8 b9 d7 c4 b5 d3 e4 b0 b6 b7 (ugE q bad) b1 b2 b3 b4 d5 e6 c3 b8 d2 d0 d6 f0 d9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBta (z:=q) c8 e7 c4 b5 c1 d3 b0 b6 (ugB q bad) b1 b2 b3 (ukz q fee pos) b4 (ubz q pos) d5 c3 b8 d2 d0 b9
  .exact uBtb (z:=q) c8 e7 c4 b5 c1 d3 e4 b0 b6 b7 (ugB q bad) b1 b2 b3 b4 d5 e6 c3 b8 d2 d0 b9
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB4I (z:=q) (LF5206 q _s0) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e9 e0 c4 c0 c1 b0 b6 b7 (uhRWide q b.n3 badx6) b1 b2 b3 c5 b4 (ubz q pos) d8 c3 c6 b8 c8 d0 b9 d1 e8 f3
  .exact uB4J (z:=q) (payR1946810 q _s) (payR702039 q _s) (payR702660 q _s) (payR950017 q gate.ex78x17) e9 (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (LF5206 q _s0) (ulDWide q b.n3 badx23) e0 c4 c2 c0 b5 c1 b0 b7 (uhRWide q b.n3 badx6) d4 b1 b2 b3 b4 c7 c3 c6 b8 c8 d0 b9 f4
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB4K (z:=q) c2 c0 c8 d7 c4 b5 c1 d3 b0 b6 b7 (ugj q badL) b1 b2 b3 c5 b4 (ubz q pos) d5 c3 b8 d0 d6 b9
  .exact uB4L (z:=q) c8 d7 c4 b5 d3 e4 b0 b6 b7 (ugj q badL) b1 b2 b3 c5 b4 d5 e6 c3 b8 d0 d6 f0 b9
theorem uCYJ {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have e1:=atom10 q gate.crossFour68
 have d7:=atom19 q gate.short41b
 have c5:=atom30 q fine512
 have b0:=udf q b.p15
 have e2:=uADq q r.hb
 have b6:=udr q b.p10
 have g2:=ug9 q b.p12
 have e4:=uen q r.r4
 have d1:=ueo q b.p11
 have b9:=ueR q b.p17
 have c6:=ueE q r.r6
 have b1:=um3 q cut
 have d2:=un3 q mn
 have b2:=uARy q tFee
 have d8:=uej q band.cc
 have c7:=udW q r.dn
 have e8:=ujr q hoff
 have d9:=uf5 q r.tn
 have d3:=ugu q r.ht
 have c0:=udy q r.un
 have e9:=ufd q r.ha
 have d5:=ueb q band.cap
 have f1:=ufe q r.sn
 have b3:=udX q b.p9
 have c8:=udY q b.p16
 have f2:=uiN q b.p16
 have b7:=ud3 q b.p8
 have f3:=ujf q b.p13
 have c1:=ueI q band.xx
 have b4:=ueC q b.p14
 have f4:=ug5 q rfl
 have b5:=udh q b.n0
 have b8:=ueh q b.n1
 have c2:=udt q b.n3
 have f5:=uAwf q prices
 have c9:=uAxR q prices
 have c3:=uAf8 q prices
 have f6:=uAyY q prices
 have c4:=uAgS q prices
 have f7:=uAyw q prices
 have e0:=uml q geo.tr.1
 have f9:=uAvn q band
 have g0:=uCEj q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuX (z:=q) (payR1400022 q gate.shortK9) (payR700714 q prices) (payR950014 q gate.ex78x14) (payR950015 q gate.ex78x15) (payR950016 q gate.ex78x16) (LF6024 q prices) (LF6141 q prices) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFL q band) (atom11 q gate.crossFour73) (ue8 q r.r3) b9 f2 f3 (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) e0 e1 d7 c5 b0 e2 e4 b1 d2 b2 (ugDOld77 q mv.tn bad) d3 c0 e9 f1 b3 (ubz q pos) b5 b8 c2 f6 c4
  .exact uBuY (z:=q) (payR700714 q prices) (LF6024 q prices) (guard77x9640 q gate.nqFour76) (ue8 q r.r3) (ud8 q r.r0) b4 (LF6141 q prices) d2 (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) b9 e0 f9 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) e1 d7 c5 b0 e2 e4 d1 c6 b1 b2 (ugDOld77 q mv.tn bad) d8 d3 c0 e9 f1 b3 c8 b5 b8 c2 f6 c4
 .by_contra! bad
  exact uBuZ (z:=q) d7 c5 b0 b6 d1 b9 b1 b2 (ugb q bad) c7 d9 c0 d5 b3 b7 b4 b8 c2 c4
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBua (z:=q) d7 c5 b0 b6 g2 d1 b9 b1 b2 d8 c7 e8 d9 c0 b3 (ubz q pos) f2 b7 f3 c1 b4 f4 b5 b8 c2 f5 c9 c3 c4 f7 g0 e0 (uhm q ⟨ht,bad⟩)
  .exact uBub (z:=q) d7 c5 b0 b6 d1 b9 b1 b2 d8 c7 e8 d9 c0 b3 b7 c1 b4 f4 b5 b8 c2 f5 c9 c3 c4 f7 f9 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have fine512:=band.fine512 (by decide)
   have g1:=atom17 q failB
   have c5:=atom30 q fine512
   have b0:=udf q b.p15
   have e3:=ue8 q r.r3
   have b6:=udr q b.p10
   have d0:=ud8 q r.r0
   have c6:=ueE q r.r6
   have b1:=um3 q cut
   have b2:=uARy q tFee
   have e5:=uft q boost0
   have e6:=uiY q bound
   have e7:=uid q gm
   have d4:=ug3 q jn
   have d5:=ueb q band.cap
   have f0:=umJ q ln
   have b3:=udX q b.p9
   have c8:=udY q b.p16
   have b7:=ud3 q b.p8
   have c1:=ueI q band.xx
   have b4:=ueC q b.p14
   have b5:=udh q b.n0
   have b8:=ueh q b.n1
   have d6:=give97 q prices
   have c9:=uAxR q prices
   have c3:=uAf8 q prices
   have f8:=uCL5 q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBuc (z:=q) (payR700610 q prices) (uz4 q r.r5) (uf5 q r.tn) (atom4817 q failB) (atom4818 q bad8) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (LF6024 q prices) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (udt q b.n3) (atom3 q bad4) (LF6126 q prices) (uml q geo.tr.1) (uen q r.r4) (un3 q (by have v75:=band.mn;norm_num at v75;exact v75)) (udW q r.dn) (ufd q r.ha) (ufe q r.sn) (uAyw q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom2 q bad3) (uej q band.cc) (atom7 q bad7) (uAvn q band) (atom6 q bad6) g1 c5 b0 e3 b6 d0 b1 b2 e5 e6 e7 d4 d5 f0 b3 (ubz q pos) b7 c1 b4 b5 b8 d6 c9 c3 f8
   .exact uBud (z:=q) (payR1500019 q failB) (payR700610 q prices) (uf5 q r.tn) (atom4817 q failB) (atom4818 q bad8) (un3 q mn) (udt q b.n3) (LF6125 q prices) (LF6024 q prices) (atom3 q bad4) (LF6126 q prices) (uCEj q band) (uen q r.r4) (udW q r.dn) (ufd q r.ha) (ufe q r.sn) (uAyw q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom2 q bad3) (uej q band.cc) (atom7 q bad7) (uAvn q band) (atom6 q bad6) g1 c5 b0 e3 b6 d0 c6 b1 b2 e5 e6 e7 d4 d5 f0 b3 c8 b7 c1 b4 b5 b8 d6 c9 c3 f8
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have e1:=atom10 q gate.crossFour68
   have b0:=udf q b.p15
   have b6:=udr q b.p10
   have d0:=ud8 q r.r0
   have b9:=ueR q b.p17
   have c6:=ueE q r.r6
   have b1:=um3 q cut
   have d2:=un3 q mn
   have b2:=uARy q tFee
   have c7:=udW q r.dn
   have d3:=ugu q r.ht
   have c0:=udy q r.un
   have d4:=ug3 q jn
   have b3:=udX q b.p9
   have c8:=udY q b.p16
   have b7:=ud3 q b.p8
   have c1:=ueI q band.xx
   have b4:=ueC q b.p14
   have b5:=udh q b.n0
   have c2:=udt q b.n3
   have d6:=give97 q prices
   have g3:=uAwc q prices
   have c3:=uAf8 q prices
   have c4:=uAgS q prices
   by_contra! bad
   exact uBue (z:=q) (uen q r.r4) (uft q boost0) (uCL5 q prices) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) e1 b0 b6 d0 b9 c6 b1 d2 b2 (ugM q bad) c7 d3 c0 d4 b3 c8 b7 c1 b4 b5 c2 d6 g3 c3 c4
theorem stf64 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spprices
 have _g:=atom11130 q gate.crossEven73x77
 have _g0:=BF9017 q gate.crossEven75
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
 have e5:=atom11 q gate.crossFour73
 have d3:=atom12 q gate.cross3
 have d4:=atom13 q gate.crossEven73
 have e0:=atom19 q gate.short41b
 have d8:=atom20 q gate.wr72
 have c6:=atom65 q triple
 have c2:=udf q b.p15
 have c3:=udr q b.p10
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have d0:=uiy q b.r0
 have e1:=uiz q b.r3
 have b2:=ume q cut
 have c7:=uph q mn
 have d9:=usm q cutX
 have b6:=uARq q tFee
 have b8:=uej q band.cc
 have b3:=udW q (le_refl 0)
 have b9:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have c8:=ueb q band.cap
 have b5:=udX q b.p9
 have d1:=udY q b.p16
 have c4:=ud3 q b.p8
 have e2:=uhS q b.p13
 have d5:=ueI q band.xx
 have d6:=ug5 q rfl
 have b7:=udh q b.n0
 have e3:=ueh q b.n1
 have c9:=udt q b.n3
 have e4:=uAwS q _s
 have d7:=uCJ2 q _s rfl
 have c5:=uAxg q _s
 have d2:=uCLh q _s
 have c0:=uCLv q _s
 have c1:=uAyg q _s
 constructor
 .by_contra! bad
  exact uB4M (z:=q) e0 c6 c2 c3 b0 b1 b2 b6 (ugS q bad) b8 b3 b9 b4 c8 b5 c4 c9 e4 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4N (z:=q) d8 b8 d5 c7 (ueC q b.p14) c0 (BF9015 q band) (BF9016 q band) a9 c6 c2 c3 b0 b1 b2 d9 b6 (uf9 q bad) b3 b9 b4 c8 b5 (ubz q pos) c4 d6 b7 d7 c5 c1
  .exact uB4O (z:=q) c7 d9 (ueC q b.p14) c0 d8 (BF9015 q band) (BF9016 q band) (BF9008 q band) a9 c6 c2 c3 b0 b1 b2 b6 (uf9 q bad) b8 b3 b9 b4 c8 b5 c4 d5 d6 b7 d7 c5 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4P (z:=q) (payR700056 q _s) b8 (uiN q b.p16) (ueC q b.p14) c5 c1 (LF6025 q _s) _g (usA q geo.tr.2) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF8022 q band) (quadPrice76 q band) d3 c7 d4 (atom34 q bad) c6 c2 c3 b0 b1 b2 b6 b3 b9 b4 c8 b5 (ubz q pos) c4 b7 c9 d2 c0
  .exact uB4Q (z:=q) (payR700056 q _s) c7 c4 (ueC q b.p14) c5 c1 (LF6025 q _s) (uCFM q band) (BF8022 q band) (BF8043 q gate.crossEven75) d3 d4 (atom34 q bad) c6 c2 c3 b0 b1 d0 b2 b6 b8 b3 b9 b4 c8 b5 d1 b7 c9 d2 c0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4R (z:=q) (payR950017 q gate.ex78x17) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) e0 d0 c7 b8 d1 (uiN q b.p16) d5 (ueC q b.p14) (uqA q b.hz) b7 (guard77x9642 q gate.cross22) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF8022 q band) (quadPrice76 q band) (octPrice77 q band) a9 d8 c6 c2 c3 b0 b1 b2 d9 b6 (ugA q bad) b3 b9 b4 c8 b5 (ubz q pos) c4 d6 d7 c0 c1
  .exact uB4S (z:=q) (atom8 q gate.cross15) c7 d9 (ueC q b.p14) (uqA q b.hz) b7 (uCFM q band) (BF8022 q band) a9 d8 c6 c2 c3 b0 b1 b2 b6 (ugA q bad) b8 b3 b9 b4 c8 b5 c4 d5 d6 d7 c0 c1
 .by_contra! bad
  exact uB4T (z:=q) (payR700056 q _s) (payR703951 q _s) (LF6025 q _s) (atom140972 q gate.crossRear9) d3 d2 (by change q.dt<=0;norm_num[q]) (ueC q b.p14) e3 (BF9015 q band) (BF9016 q band) (atom11 q gate.crossFour73) d4 c6 c2 c3 b0 b1 b2 b6 (ugL q bad) b8 b3 b4 c8 b5 c4 b7 c5 c0 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4U (z:=q) (payR700056 q _s) _g d3 b8 c5 c1 c7 (LF6025 q _s) (ueC q b.p14) (BF9015 q band) (BF9016 q band) _g0 d4 c6 c2 c3 b0 b1 b2 b6 (ugK q bad) b3 b9 b4 c8 b5 (ubz q pos) c4 b7 c9 d2 c0
  .exact uB4V (z:=q) (payR700056 q _s) _g d3 c4 c5 c1 (LF6025 q _s) (ueC q b.p14) c7 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9015 q band) (BF9016 q band) _g0 d4 c6 c2 c3 b0 b1 d0 b2 b6 (ugK q bad) b8 b3 b9 b4 c8 b5 d1 b7 c9 d2 c0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4W (z:=q) (payR700056 q _s) d3 (LF6025 q _s) b8 c5 c1 (BF9015 q band) (BF9016 q band) _g0 d4 c6 c2 c3 b0 b1 b2 b6 (ugJ q bad) b3 b9 b4 c8 b5 (ubz q pos) c4 b7 c9 d2 c0
  .exact uB4X (z:=q) (payR700056 q _s) (payR700708 q _s) d3 (LF6025 q _s) c4 c5 c1 (BF9015 q band) (BF9016 q band) _g0 d4 c6 c2 c3 b0 b1 d0 b2 b6 (ugJ q bad) b8 b3 b9 b4 c8 b5 d1 b7 c9 d2 c0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4Y (z:=q) b1 b8 b7 (ueC q b.p14) (BF9015 q band) (BF9016 q band) e0 d8 c6 c2 c3 b0 b2 c7 b6 (ugC q bad) b3 b9 b4 c8 b5 (ubz q pos) c4 c0 c1
  .exact uB4Z (z:=q) b7 (ueC q b.p14) (BF9015 q band) (BF9016 q band) e0 d8 c6 c2 c3 b0 b1 b2 b6 (ugC q bad) b8 b3 b9 b4 c8 b5 c4 c0 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4a (z:=q) d3 d4 c6 b0 b1 d0 b2 c7 (ugE q bad) b3 b4 (ukz q fee pos) b5 (ubz q pos) d1 b7 c9 c5 c0 c1
  .exact uB4b (z:=q) d3 d4 c6 b0 b1 d0 e1 b2 c7 b6 (ugE q bad) b3 b4 b5 d1 e2 b7 c9 c5 c0 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtd (z:=q) (payR700708 q _s) d3 b1 d0 d1 (uqA q b.hz) b7 e4 b8 (BF9019 q band) e0 c6 c2 c3 b0 b2 c7 b6 (ugB q bad) b3 b9 b4 b5 (ubz q pos) c4 c9 c5 c0 c1
  .exact uBte (z:=q) (payR703951 q _s) (uf5 q (le_refl 0)) d5 (back77x140559 q _s) (atom10 q gate.crossFour68) e1 e2 (uqA q b.hz) b7 e4 b8 (BF9019 q band) e0 c6 c2 c3 b0 b1 d0 b2 c7 b6 (ugB q bad) b3 b9 b4 b5 d1 c9 c5 c0 c1
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB4c (z:=q) (atom4822 q badx23) (atom4824 q bad75) (ulDWide q b.n3 badx23) b1 b8 (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (by change (-1)*q.dt<=0;norm_num[q]) (LF5207 q _s0) a9 d8 c6 c2 c3 b0 b2 c7 d9 b6 (uhRWide q b.n3 badx6) b3 b9 b4 b5 (ubz q pos) c4 d6 b7 e3 d7 c5
  .exact uB4d (z:=q) (atom4822 q badx23) (atom4824 q bad75) (ulDWide q b.n3 badx23) (ueC q b.p14) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (by change (-1)*q.dt<=0;norm_num[q]) (LF5207 q _s0) a9 d8 c6 c2 c3 b0 b1 b2 b6 (uhRWide q b.n3 badx6) b8 b3 b9 b4 b5 c4 d5 d6 b7 e3 d7 c5
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB4e (z:=q) (umf q badR) b8 c1 (LF6025 q _s) _g (quadPrice76 q band) d3 c4 d4 c6 b0 b1 d0 b2 c7 b6 (ugj q badL) b3 b9 b4 b5 (ubz q pos) d1 b7 c9 c5 d2 c0
  .exact uB4f (z:=q) (payR700708 q _s) b8 _g (BF9005 q band) d3 d4 c6 b0 b1 d0 e1 b2 c7 b6 (ugj q badL) b3 b9 b4 b5 d1 e2 b7 c9 c5 d2 c0
theorem movf64 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=guard77x9640 q gate.nqFour76
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have tFee:=tight rfl
 norm_num at tFee
 have triple:=band.triple64x73 rfl
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have f9:=atom10 q gate.crossFour68
 have e8:=atom19 q gate.short41b
 have b7:=atom65 q triple
 have b0:=udf q b.p15
 have b8:=ue8 q r.r3
 have d0:=udr q b.p10
 have c7:=ud8 q r.r0
 have b9:=uen q r.r4
 have e1:=ueo q b.p11
 have e2:=ueR q b.p17
 have c8:=ueE q r.r6
 have b1:=ume q cut
 have e3:=uph q mn
 have e4:=usm q cutX
 have b2:=uARq q tFee
 have b3:=uej q band.cc
 have b6:=udW q r.dn
 have f1:=ujr q hoff
 have e5:=uf5 q r.tn
 have d2:=ugu q r.ht
 have c0:=udy q r.un
 have c1:=ufd q r.ha
 have c2:=ueb q band.cap
 have c3:=ufe q r.sn
 have b4:=udX q b.p9
 have c9:=udY q b.p16
 have e6:=ud3 q b.p8
 have b5:=ueI q band.xx
 have c6:=ueC q b.p14
 have d8:=ug5 q rfl
 have c4:=udh q b.n0
 have d4:=ueh q b.n1
 have c5:=udt q b.n3
 have d5:=uAwV q prices
 have f6:=uCJ3 q prices
 have d9:=uAxg q prices
 have e7:=uCLR q prices
 have d6:=uAyg q prices
 have d7:=uAys q prices
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuf (z:=q) (payR702601 q prices) b3 c2 b5 c6 d8 (uCJ2 q prices rfl) d9 _g (quadPrice76 q band) (LF6009 q prices) e8 (LF5238 q prices) f9 b7 b0 b8 b9 b1 e3 e4 b2 (ugDOld77 q mv.tn bad) d2 c0 c1 c3 b4 (ubz q pos) c4 d4 c5 f6 e7 d6
  .exact uBug (z:=q) (payR702601 q prices) c2 d8 (uCJ2 q prices rfl) d9 _g (quadPrice76 q band) (LF6009 q prices) e8 c6 (LF5238 q prices) f9 b7 b0 b8 c7 b9 c8 b1 b2 (ugDOld77 q mv.tn bad) b3 d2 c0 c1 c3 b4 c9 b5 c4 d4 c5 f6 e7 d6
 .by_contra! bad
  exact uBuh (z:=q) c2 c6 a8 e8 b7 b0 d0 e1 e2 b1 b2 (ugb q bad) b3 b6 e5 c0 b4 e6 b5 d4 c5 e7 d6
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBui (z:=q) (LF6009 q prices) (LF6010 q prices) (BF9008 q band) (BF9009 q band) (uCL7 q prices) (LF5239 q prices) b7 b0 d0 e1 e2 b1 b2 b3 b6 f1 e5 c0 c2 (ukz q fee pos) b4 (ubz q pos) e6 b5 d8 d4 c5 d5 d9 d6 d7 (uhm q ⟨ht,bad⟩)
  .exact uBuj (z:=q) (LF6009 q prices) (LF6010 q prices) (BF9008 q band) (BF9009 q band) b1 (uCL7 q prices) (LF5239 q prices) b7 b0 d0 e1 e2 b2 b3 b6 f1 e5 c0 c2 b4 e6 b5 c6 d8 d4 c5 d5 d9 d6 d7 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have triple:=band.triple64x73 rfl
   have e0:=atom17 q failB
   have b7:=atom65 q triple
   have b0:=udf q b.p15
   have b8:=ue8 q r.r3
   have d0:=udr q b.p10
   have c7:=ud8 q r.r0
   have b9:=uen q r.r4
   have c8:=ueE q r.r6
   have b1:=ume q cut
   have b2:=uARq q tFee
   have d1:=uft q boost0
   have b3:=uej q band.cc
   have b6:=udW q r.dn
   have e9:=uiY q bound
   have f0:=uid q gm
   have c1:=ufd q r.ha
   have f4:=ug3 q jn
   have d3:=uge q lm
   have c3:=ufe q r.sn
   have b4:=udX q b.p9
   have c9:=udY q b.p16
   have b5:=ueI q band.xx
   have c6:=ueC q b.p14
   have c4:=udh q b.n0
   have c5:=udt q b.n3
   have d5:=uAwV q prices
   have d7:=uAys q prices
   have f8:=uCL7 q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBuk (z:=q) (payR1500019 q failB) (payR703344 q prices) (atom4817 q failB) (atom4818 q bad8) (atom4821 q bad11) (uph q mn) c1 c3 (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (LF6251 q prices) c6 (atom0 q bad5) (atom1 q bad1) (uAxg q prices) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (ueh q b.n1) c7 c8 (uf5 q r.tn) c9 (atom3 q bad4) (ueR q b.p17) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9008 q band) (BF9019 q band) (atom6 q bad6) (uAyg q prices) (LF5240 q prices) (atom2 q bad3) (atom7 q bad7) e0 b7 b0 b8 d0 b9 b1 b2 d1 b3 b6 e9 f0 f4 d3 b4 (ubz q pos) b5 c4 c5 d5 d7 f8
   .exact uBul (z:=q) (payR704604 q prices) (atom0 q bad5) (atom1 q bad1) (ueb q band.cap) (ud3 q b.p8) (atom4821 q bad11) (LF6251 q prices) (quadPrice76 q band) (atom4817 q failB) (atom4818 q bad8) (uf5 q r.tn) (ueh q b.n1) (uAxg q prices) b1 (atom6 q bad6) (uAyg q prices) (LF5240 q prices) (atom2 q bad3) (atom7 q bad7) e0 b7 b0 b8 c7 b9 c8 b2 d1 b3 b6 e9 f0 c1 f4 d3 c3 b4 c9 b5 c6 c4 c5 d5 d7 f8
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have tFee:=tight rfl
   norm_num at tFee
   have triple:=band.triple64x73 rfl
   have a8:=atom8 q gate.cross15
   have e0:=atom17 q failB
   have g0:=atom43 q fit.area
   have b7:=atom65 q triple
   have b0:=udf q b.p15
   have b8:=ue8 q r.r3
   have c7:=ud8 q r.r0
   have b9:=uen q r.r4
   have c8:=ueE q r.r6
   have b1:=ume q cut
   have e3:=uph q mn
   have e4:=usm q cutX
   have b2:=uARq q tFee
   have d1:=uft q boost0
   have b3:=uej q band.cc
   have b6:=udW q r.dn
   have f2:=ulq q jt
   have d2:=ugu q r.ht
   have c0:=udy q r.un
   have f3:=uiE q gn
   have c1:=ufd q r.ha
   have c2:=ueb q band.cap
   have d3:=uge q lm
   have c3:=ufe q r.sn
   have b4:=udX q b.p9
   have c9:=udY q b.p16
   have b5:=ueI q band.xx
   have c4:=udh q b.n0
   have f5:=uAwS q prices
   have f7:=uCJ6 q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBum (z:=q) b3 (uAyg q prices) (uCL7 q prices) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF5240 q prices) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 e0 g0 b7 b0 b8 b9 b1 e3 e4 b2 (ugM q bad) d1 b6 f2 d2 c0 f3 c1 c2 d3 c3 b4 (ubz q pos) c4 f5 f7
   .exact uBun (z:=q) (udr q b.p10) (ud3 q b.p8) (uAyg q prices) (uCL7 q prices) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uCLv q prices) (LF5240 q prices) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 e0 g0 b7 b0 b8 c7 b9 c8 b1 b2 (ugM q bad) d1 b3 b6 f2 d2 c0 f3 c1 c2 d3 c3 b4 c9 b5 c4 f5 f7
theorem uDfX {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d -> 0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 1024 d C S74 -> 0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C -> 0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using duo
 have _s0:=by simpa only [q,shift76] using prices
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom12 q gate.cross3
 have _g0:=atom11 q gate.crossFour73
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
 have e3:=atom11 q gate.crossFour73
 have d1:=atom13 q gate.crossEven73
 have d5:=atom18 q gate.short63
 have e0:=atom19 q gate.short41b
 have d6:=atom20 q gate.wr72
 have c2:=atom30 q fine512
 have b8:=udf q b.p15
 have b9:=udr q b.p10
 have b0:=ueo q b.p11
 have c1:=ueR q b.p17
 have c9:=uiy q b.r0
 have d8:=uiz q b.r3
 have b1:=um4 q cut
 have b2:=unM q mn
 have c4:=uARz q mFee
 have b3:=udW q (le_refl 0)
 have c8:=uf5 q (le_refl 0)
 have c3:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have d7:=ueb q band.cap
 have b5:=udX q b.p9
 have d0:=udY q b.p16
 have c5:=ud3 q b.p8
 have d9:=uhS q b.p13
 have d2:=ueI q band.xx
 have c0:=ueC q b.p14
 have b6:=udh q b.n0
 have d4:=ueh q b.n1
 have c6:=udt q b.n3
 have e1:=give43 q _s0
 have e2:=give53 q _s0
 have c7:=give89 q _s
 have d3:=uAf6 q _s0
 have b7:=uwz q _s0
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdX (z:=q) e0 b8 b9 b0 c1 b1 b2 (ugS q bad) (ujP q gFee pos) b3 b4 d7 b5 c5 c0 b6 c6 e1 b7
  .exact uAdY (z:=q) e0 b8 b9 b0 c1 c9 b1 b2 (ugS q bad) (ujQ q gFee neg) b3 b4 d7 b5 d0 c0 b6 c6 e1 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4g (z:=q) c8 (LF5208 q _s) (LF5209 q _s) d6 c2 b8 b9 b0 b1 b2 c4 (uf9 q bad) (ujP q gFee pos) b3 c3 b4 b5 (ubz q pos) c5 c0 b6 c7 b7
  .exact uB4h (z:=q) c8 (LF5208 q _s) (LF5209 q _s) d6 c2 b8 b9 b0 c1 b1 b2 c4 (uf9 q bad) (ujQ q gFee neg) b3 c3 b4 b5 c5 c0 b6 c7 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdZ (z:=q) d1 c2 (atom34 q bad) b8 b9 b0 b1 b2 (ujP q gFee pos) b3 c3 b4 b5 (ubz q pos) c5 d2 c0 b6 c6 d3 b7
  .exact uAda (z:=q) d1 c2 (atom34 q bad) b8 b9 b0 c1 c9 b1 b2 (ujQ q gFee neg) b3 c3 b4 b5 d0 d2 c0 b6 c6 d3 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4i (z:=q) (LF5208 q _s) (LF5209 q _s) d5 c2 b8 b9 b0 b1 b2 c4 (ugA q bad) (ujP q gFee pos) b3 c8 b4 b5 (ubz q pos) c5 c0 b6 c7 b7
  .exact uB4j (z:=q) (LF5208 q _s) (LF5209 q _s) d5 c2 b8 b9 b0 c1 b1 b2 c4 (ugA q bad) (ujQ q gFee neg) b3 c8 b4 b5 c5 c0 b6 c7 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4k (z:=q) _g c8 (LF5208 q _s) (LF5209 q _s) _g0 d1 c2 b8 b9 b0 b1 b2 c4 (ujP q gFee pos) (ugL q bad) b3 c3 b4 b5 (ubz q pos) c5 c0 b6 c7 b7
  .exact uB4l (z:=q) _g c8 (LF5208 q _s) (LF5209 q _s) _g0 d1 c2 b8 b9 b0 c1 b1 b2 c4 (ujQ q gFee neg) (ugL q bad) b3 c3 b4 b5 c5 c0 b6 c7 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdb (z:=q) _g (ug9 q b.p12) c1 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (uCFb q band) (uCFt q band) d1 c2 b8 b9 b0 b1 b2 (ujP q gFee pos) (ugK q bad) b3 c3 b4 b5 (ubz q pos) c5 d2 c0 b6 c6 d3 b7
  .exact uAdc (z:=q) (atom11130 q gate.crossEven73x77) d1 c2 b8 b9 b0 c1 c9 b1 b2 (ujQ q gFee neg) (ugK q bad) b3 c3 b4 b5 d0 d2 c0 b6 c6 d3 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdd (z:=q) d1 c2 b8 b9 b0 b1 b2 (ugJ q bad) (ujP q gFee pos) b3 c3 b4 b5 (ubz q pos) c5 d2 c0 b6 c6 d3 b7
  .exact uAde (z:=q) d1 c2 b8 b9 b0 c1 c9 b1 b2 (ugJ q bad) (ujQ q gFee neg) b3 c3 b4 b5 d0 d2 c0 b6 c6 d3 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4m (z:=q) d5 (LF5208 q _s) (LF5209 q _s) d6 c2 b8 b9 b0 b1 b2 c4 (ujP q gFee pos) (ugC q bad) b3 c8 b4 b5 (ubz q pos) c5 c0 b6 c7 b7
  .exact uB4n (z:=q) d5 (LF5208 q _s) (LF5209 q _s) d6 c2 b8 b9 b0 c1 c9 b1 b2 c4 (ujQ q gFee neg) (ugC q bad) b3 c8 b4 b5 d0 c0 b6 c7 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4o (z:=q) d2 d4 d3 (uAzG q _s0) (LF5209 q _s) d1 c2 b0 c1 c9 b1 b2 c4 (ujP q gFee pos) (ugE q bad) b3 c3 b4 d7 b5 (ubz q pos) d0 b6 c6 c7 b7
  .exact uB4p (z:=q) d2 d3 (uAzG q _s0) (LF5208 q _s) (LF5209 q _s) d1 c2 b0 c1 c9 d8 b1 b2 c4 (ujQ q gFee neg) (ugE q bad) b3 c3 b4 d7 b5 d0 d9 b6 c6 c7 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAte (z:=q) e0 c2 b8 b9 b0 c1 c9 b1 b2 (ujP q gFee pos) (ugB q bad) b3 b4 b5 d0 b6 d4 c6 e2 b7
  .exact uAtf (z:=q) e0 c2 b0 c1 c9 d8 b1 b2 (ujQ q gFee neg) (ugB q bad) b3 b4 b5 d0 d9 b6 d4 c6 e2 b7
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB4q (z:=q) (LF5208 q _s) (payR700018 q _s0) d5 c8 c0 (uAzG q _s0) (LF5209 q _s) (LF5210 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d6 c2 b8 b9 b0 b1 b2 c4 (ujP q gFee pos) (uhRWide q b.n3 badx6) b3 c3 b4 b5 (ubz q pos) c5 b6 d4 c7 b7
  .exact uB4r (z:=q) (LF5208 q _s) (payR700018 q _s0) d5 c8 c0 (uAzG q _s0) (LF5209 q _s) (LF5210 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d6 c2 b8 b9 b0 c1 b1 b2 c4 (ujQ q gFee neg) (uhRWide q b.n3 badx6) b3 c3 b4 b5 c5 b6 d4 c7 b7
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB4s (z:=q) b0 c8 c5 d4 (uAzG q _s0) (LF5209 q _s) d1 c2 b8 b9 c1 b1 b2 c4 (ujP q gFee pos) (ugj q badL) b3 c3 b4 b5 (ubz q pos) c0 b6 c6 c7 b7
  .exact uB4t (z:=q) c8 d4 (uAzG q _s0) (LF5209 q _s) d1 c2 b0 c1 c9 d8 b1 b2 c4 (ujQ q gFee neg) (ugj q badL) b3 c3 b4 b5 d0 d9 c0 b6 c6 c7 b7
theorem uCYK {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d -> 0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 1024 d C S74 -> 0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 1024 d C -> 0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=atom10 q gate.crossFour68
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
 have g2:=atom11 q gate.crossFour73
 have e6:=atom19 q gate.short41b
 have d5:=atom30 q fine512
 have e1:=urv q r.r2
 have b5:=udf q b.p15
 have c1:=ue8 q r.r3
 have c5:=udr q b.p10
 have e2:=ug9 q b.p12
 have d6:=ud8 q r.r0
 have c6:=uen q r.r4
 have d9:=ueo q b.p11
 have c9:=ueR q b.p17
 have d0:=ueE q r.r6
 have b0:=um4 q cut
 have b1:=unM q mn
 have c2:=uARz q mFee
 have b7:=udW q r.dn
 have e9:=ujr q hoff
 have d1:=uf5 q r.tn
 have f1:=ugu q r.ht
 have b8:=udy q r.un
 have g1:=ujs q r.ixn
 have d2:=ufd q r.ha
 have c7:=ueb q band.cap
 have d3:=ufe q r.sn
 have b2:=udX q b.p9
 have c8:=udY q b.p16
 have e3:=uiN q b.p16
 have d4:=ud3 q b.p8
 have e4:=ujf q b.p13
 have c3:=ueI q band.xx
 have b3:=ueC q b.p14
 have f6:=ug5 q rfl
 have b6:=udh q b.n0
 have b9:=ueh q b.n1
 have c0:=udt q b.n3
 have d8:=give89 q duo
 have c4:=uAgi q duo
 have b4:=uwz q prices
 have e5:=uml q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuo (z:=q) (payR700018 q prices) (payR950016 q gate.ex78x16) _g e6 d2 d3 (uAzG q prices) _g0 d5 b5 c1 c5 c6 b0 b1 (ujP q gFee pos) (ugDOld77 q mv.tn bad) b7 f1 b8 b2 (ubz q pos) b3 b6 b9 c0 b4
  .exact uAti (z:=q) (payR1400022 q gate.shortK9) (payR950016 q gate.ex78x16) (uCFb q band) _g e6 (uAzG q prices) _g0 d5 b5 c1 d6 c6 d0 b0 b1 (ujQ q gFee neg) (ugDOld77 q mv.tn bad) b7 f1 b8 d2 d3 b2 c8 b3 b6 b9 c0 b4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtj (z:=q) e6 b5 c5 d9 c9 b0 b1 (ugb q bad) (ujP q gFee pos) b7 d1 b8 c7 b2 d4 b3 b9 c0 b4
  .exact uAtk (z:=q) e6 b5 c5 d9 c9 d0 b0 b1 (ugb q bad) (ujQ q gFee neg) b7 d1 b8 g1 c7 b2 c8 b3 b9 c0 b4
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBup (z:=q) (uoP q b.r1) b6 (uAzG q prices) (uAAx q prices) (LF5241 q prices) (LF5208 q duo) (LF5209 q duo) d5 e1 b5 c5 e2 d9 c9 b0 b1 c2 (ujP q gFee pos) b7 e9 d1 b8 c7 b2 (ubz q pos) e3 d4 e4 c3 b3 f6 b9 c0 d8 c4 b4 e5 (uhm q ⟨ht,bad⟩)
  .exact uBuq (z:=q) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (BF9010 q band) (uiy q b.r0) c8 b6 (uAzG q prices) (uAAx q prices) e9 f6 (LF5208 q duo) (LF5209 q duo) d5 b5 c5 d9 c9 b0 b1 c2 (ujQ q gFee neg) b7 d1 b8 c7 b2 d4 c3 b3 b9 c0 d8 c4 b4 (uhm q ⟨ht,bad⟩)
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
   have e0:=atom17 q failB
   have d5:=atom30 q fine512
   have e1:=urv q r.r2
   have b5:=udf q b.p15
   have c1:=ue8 q r.r3
   have c5:=udr q b.p10
   have f9:=uz4 q r.r5
   have e2:=ug9 q b.p12
   have d6:=ud8 q r.r0
   have c6:=uen q r.r4
   have c9:=ueR q b.p17
   have d0:=ueE q r.r6
   have b0:=um4 q cut
   have b1:=unM q mn
   have c2:=uARz q mFee
   have d7:=uft q boost0
   have e7:=uiY q bound
   have e8:=uid q gm
   have d2:=ufd q r.ha
   have f3:=ug3 q jn
   have f4:=umJ q ln
   have d3:=ufe q r.sn
   have b2:=udX q b.p9
   have c8:=udY q b.p16
   have e3:=uiN q b.p16
   have d4:=ud3 q b.p8
   have e4:=ujf q b.p13
   have c3:=ueI q band.xx
   have b3:=ueC q b.p14
   have b6:=udh q b.n0
   have b9:=ueh q b.n1
   have c0:=udt q b.n3
   have d8:=give89 q duo
   have c4:=uAgi q duo
   have b4:=uwz q prices
   have e5:=uml q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBur (z:=q) (udW q r.dn) (LF5241 q prices) (LF5208 q duo) (LF5209 q duo) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (atom3 q bad4) e0 d5 e1 c1 f9 e2 c9 b0 b1 c2 (ujP q gFee pos) d7 e7 e8 d2 f3 f4 d3 b2 (ubz q pos) e3 d4 e4 c3 b3 b6 b9 c0 d8 c4 b4 e5
   .exact uBus (z:=q) (payR2017430 q prices) (payR2017431 q duo) (payR700018 q prices) (half77 q band) (LF6252 q prices) (uCFb q band) c1 (udW q r.dn) (uAzG q prices) (LF5241 q prices) (LF5208 q duo) (LF5209 q duo) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (atom3 q bad4) e0 d5 b5 c5 d6 c6 d0 b0 b1 c2 (ujQ q gFee neg) d7 e7 e8 f3 f4 b2 c8 d4 c3 b3 b6 b9 c0 d8 c4 b4
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have e0:=atom17 q failB
   have f7:=atom20 q gate.wr72
   have f8:=atom43 q fit.area
   have b5:=udf q b.p15
   have c1:=ue8 q r.r3
   have d6:=ud8 q r.r0
   have c6:=uen q r.r4
   have d0:=ueE q r.r6
   have b0:=um4 q cut
   have b1:=unM q mn
   have c2:=uARz q mFee
   have g0:=unh q r.bn
   have d7:=uft q boost0
   have b7:=udW q r.dn
   have d1:=uf5 q r.tn
   have f0:=ulq q jt
   have b8:=udy q r.un
   have f2:=uiE q gn
   have d2:=ufd q r.ha
   have c7:=ueb q band.cap
   have f5:=uge q lm
   have d3:=ufe q r.sn
   have b2:=udX q b.p9
   have c8:=udY q b.p16
   have c3:=ueI q band.xx
   have b3:=ueC q b.p14
   have b6:=udh q b.n0
   have c4:=uAgi q duo
   have b4:=uwz q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBut (z:=q) e0 f7 f8 b5 c1 c6 b0 b1 c2 (ujP q gFee pos) (ugM q bad) g0 d7 b7 d1 f0 b8 f2 c7 f5 b2 c3 b3 b6 c4 b4
   .exact uBuu (z:=q) e0 f7 f8 b5 c1 d6 c6 d0 b0 b1 c2 (ujQ q gFee neg) (ugM q bad) d7 b7 f0 b8 f2 d2 c7 f5 d3 b2 c8 c3 b3 b6 c4 b4
theorem uDfY {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d -> 0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 1024 d C S74 -> 0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C -> 0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using duo
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom12 q gate.cross3
 have _g0:=atom11 q gate.crossFour73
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
 have e8:=atom11 q gate.crossFour73
 have d5:=atom13 q gate.crossEven73
 have d7:=atom18 q gate.short63
 have e4:=atom19 q gate.short41b
 have e5:=atom20 q gate.wr72
 have c3:=atom30 q fine512
 have b9:=udf q b.p15
 have c0:=udr q b.p10
 have b0:=ueo q b.p11
 have c2:=ueR q b.p17
 have c7:=uiy q b.r0
 have e0:=uiz q b.r3
 have b1:=um4 q cut
 have b2:=unM q mn
 have b3:=udW q (le_refl 0)
 have c5:=uf5 q (le_refl 0)
 have d3:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have d9:=ueb q band.cap
 have b5:=udX q b.p9
 have c8:=udY q b.p16
 have d0:=ud3 q b.p8
 have e1:=uhS q b.p13
 have b7:=ueI q band.xx
 have c1:=ueC q b.p14
 have e2:=ug5 q rfl
 have b6:=udh q b.n0
 have d1:=ueh q b.n1
 have c6:=udt q b.n3
 have e7:=give43 q _s
 have d6:=give53 q _s
 have d4:=uAwb q _s0
 have c9:=uAwg q _s0
 have e3:=uCJT q _s0 rfl
 have d2:=uAf6 q _s
 have c4:=uAzG q _s
 have b8:=uwz q _s
 have d8:=uCFt q band
 have e6:=uAvf q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdX (z:=q) e4 b9 c0 b0 c2 b1 b2 (ugS q bad) (ujP q gFee pos) b3 b4 d9 b5 d0 c1 b6 c6 e7 b8
  .exact uAdY (z:=q) e4 b9 c0 b0 c2 c7 b1 b2 (ugS q bad) (ujQ q gFee neg) b3 b4 d9 b5 c8 c1 b6 c6 e7 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4u (z:=q) d6 (usA q geo.tr.2) (uCFb q band) d7 c5 d1 (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) c2 d8 (BF9002 q geo.tr.1) e5 c3 b9 c0 b0 b1 b2 (uf9 q bad) (ujP q gFee pos) b3 d3 b4 b5 (ubz q pos) d0 b7 c1 b6 c9 c4
  .exact uB4v (z:=q) (payR1400016 q gate.crossRear9) (payR1950460 q _s) b8 (LF6218 q _s0) d7 c3 a9 e5 b9 c0 b0 c2 c7 b1 b2 (uAR0 q mFee neg) (uf9 q bad) (ujQ q gFee neg) b3 c5 b4 b5 c8 b7 e2 b6 d1 d6 d4 e3 c4 d8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdZ (z:=q) d5 c3 (atom34 q bad) b9 c0 b0 b1 b2 (ujP q gFee pos) b3 d3 b4 b5 (ubz q pos) d0 b7 c1 b6 c6 d2 b8
  .exact uAda (z:=q) d5 c3 (atom34 q bad) b9 c0 b0 c2 c7 b1 b2 (ujQ q gFee neg) b3 d3 b4 b5 c8 b7 c1 b6 c6 d2 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4w (z:=q) c4 d7 c3 b9 c0 b0 b1 b2 (ugA q bad) (ujP q gFee pos) b3 c5 b4 b5 (ubz q pos) d0 b7 c1 b6 c9 b8
  .exact uB4x (z:=q) c4 d7 c3 b9 c0 b0 c2 c7 b1 b2 (ugA q bad) (ujQ q gFee neg) b3 c5 b4 b5 c8 b7 c1 b6 c9 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB4y (z:=q) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) d6 (LF6252 q _s) (uCFb q band) _g c5 d1 _g0 d5 c3 b9 c0 b0 b1 b2 (ujP q gFee pos) (ugL q bad) b3 b4 b5 (ubz q pos) d0 b7 c1 b6 c9 c4 b8
  .exact uB4z (z:=q) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) d6 (LF6252 q _s) (uCFb q band) d8 (BF8033 q band) _g c5 d1 _g0 d5 c3 b9 c0 b0 c2 c7 b1 b2 (ujQ q gFee neg) (ugL q bad) b3 b4 b5 c8 b7 c1 b6 c9 c4 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdb (z:=q) _g (ug9 q b.p12) c2 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (uCFb q band) d8 d5 c3 b9 c0 b0 b1 b2 (ujP q gFee pos) (ugK q bad) b3 d3 b4 b5 (ubz q pos) d0 b7 c1 b6 c6 d2 b8
  .exact uAdc (z:=q) (atom11130 q gate.crossEven73x77) d5 c3 b9 c0 b0 c2 c7 b1 b2 (ujQ q gFee neg) (ugK q bad) b3 d3 b4 b5 c8 b7 c1 b6 c6 d2 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdd (z:=q) d5 c3 b9 c0 b0 b1 b2 (ugJ q bad) (ujP q gFee pos) b3 d3 b4 b5 (ubz q pos) d0 b7 c1 b6 c6 d2 b8
  .exact uAde (z:=q) d5 c3 b9 c0 b0 c2 c7 b1 b2 (ugJ q bad) (ujQ q gFee neg) b3 d3 b4 b5 c8 b7 c1 b6 c6 d2 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB40 (z:=q) c4 d7 c3 b9 c0 b0 b1 b2 (ujP q gFee pos) (ugC q bad) b3 c5 b4 b5 (ubz q pos) d0 b7 c1 b6 c9 b8
  .exact uB41 (z:=q) c4 d7 c3 b9 c0 b0 c2 c7 b1 b2 (ujQ q gFee neg) (ugC q bad) b3 c5 b4 b5 c8 b7 c1 b6 c9 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB42 (z:=q) d9 d1 c3 d5 b0 c2 c7 b1 b2 (ujP q gFee pos) (ugE q bad) b3 b4 b5 (ubz q pos) c8 b7 b6 c6 d4 c9 d2 c4 b8
  .exact uB43 (z:=q) d9 d1 c3 d5 b0 c2 c7 e0 b1 b2 (ujQ q gFee neg) (ugE q bad) b3 b4 b5 c8 e1 b7 b6 c6 d4 c9 d2 c4 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtf (z:=q) c5 c3 d1 e4 b9 c0 b0 c2 c7 b1 b2 (ujP q gFee pos) (ugB q bad) b3 b4 b5 c8 b7 b6 c6 d6 d4 c4 b8
  .exact uBtg (z:=q) c5 c3 d1 e4 b0 c2 c7 e0 b1 b2 (ujQ q gFee neg) (ugB q bad) b3 b4 b5 c8 e1 b7 b6 c6 d6 d4 c4 b8
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB44 (z:=q) (give53 q _s) (LF6252 q _s) (payR700018 q _s) (uwz q _s) (BF9010 q band) (half77 q band) c1 d7 c3 (LF5210 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) c9 a9 e5 b9 c0 b0 b1 b2 (uAZk q mFee pos) (ujP q gFee pos) (uhRWide q b.n3 badx6) b3 c5 d3 b4 b5 (ubz q pos) d0 b7 e2 b6 d1 d4 e3 c4 e6
  .exact uB45 (z:=q) (payR1950460 q _s) (payR1950461 q _s0) (payR700018 q _s) (payR950016 q gate.ex78x16) c1 d7 c3 (LF5210 q _s1) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) c9 a9 e5 b9 c0 b0 c2 b1 b2 (uAR0 q mFee neg) (ujQ q gFee neg) (uhRWide q b.n3 badx6) b3 c5 d3 b4 b5 d0 b7 e2 b6 d1 d6 d4 e3 c4 e6
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB46 (z:=q) c1 (by change q.dt<=0;norm_num[q]) c5 c3 d5 b0 c2 b1 b2 (ujP q gFee pos) (ugj q badL) b3 b4 b5 (ubz q pos) d0 b7 b6 c6 d4 c9 d2 c4 b8
  .exact uB47 (z:=q) c1 d1 (by change q.dt<=0;norm_num[q]) c5 c3 d5 b0 c2 c7 e0 b1 b2 (ujQ q gFee neg) (ugj q badL) b3 b4 b5 c8 e1 b7 b6 c6 d4 c9 d2 c4 b8
theorem uCYL {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d -> 0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 1024 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 1024 d C S74 -> 0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 1024 d C -> 0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have g0:=atom10 q gate.crossFour68
 have d4:=atom19 q gate.short41b
 have d5:=atom30 q fine512
 have b4:=udf q b.p15
 have b9:=ue8 q r.r3
 have c9:=udr q b.p10
 have e3:=ug9 q b.p12
 have d6:=ud8 q r.r0
 have c4:=uen q r.r4
 have e4:=ueo q b.p11
 have d0:=ueR q b.p17
 have c5:=ueE q r.r6
 have g3:=uk5 q r.r7
 have b0:=um4 q cut
 have b1:=unM q mn
 have g4:=ury q ri
 have b5:=udW q r.dn
 have e5:=uf5 q r.tn
 have f0:=ugu q r.ht
 have b7:=udy q r.un
 have f1:=ujs q r.ixn
 have c6:=ufd q r.ha
 have c7:=ueb q band.cap
 have c8:=ufe q r.sn
 have b2:=udX q b.p9
 have c0:=udY q b.p16
 have e6:=uiN q b.p16
 have e0:=ud3 q b.p8
 have c1:=ueI q band.xx
 have b8:=ueC q b.p14
 have b6:=udh q b.n0
 have d1:=ueh q b.n1
 have b3:=udt q b.n3
 have f3:=give53 q prices
 have f4:=uAwb q duo
 have f5:=uAwg q duo
 have e1:=uAxK q duo
 have e2:=uAx5 q prices
 have f6:=uCL4 q duo
 have d2:=uAzG q prices
 have c2:=uwz q prices
 have c3:=uAAx q prices
 have g8:=uww q geo.tr.2
 have f7:=uws q geo.tr.1
 have f8:=usA q geo.tr.2
 have d3:=uCEk q band
 have f9:=u2A q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuv (z:=q) (payR1400022 q gate.shortK9) (payR700018 q prices) (payR950016 q gate.ex78x16) g0 d4 d5 b4 b9 c4 b0 b1 (ujP q gFee pos) (ugDOld77 q mv.tn bad) f0 b7 c6 c8 b2 (ubz q pos) b8 b6 d1 b3 d2
  .exact uBuw (z:=q) (payR1400022 q gate.shortK9) (payR950016 q gate.ex78x16) (atom11 q gate.crossFour73) (uCFb q band) g0 d4 d5 b4 b9 d6 c4 c5 b0 b1 (ujQ q gFee neg) (ugDOld77 q mv.tn bad) f0 b7 c6 c8 b2 c0 b8 b6 d1 b3 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBux (z:=q) d4 b4 c9 e4 d0 b0 b1 (ugb q bad) (ujP q gFee pos) b5 e5 b7 c7 b2 e0 b8 d1 b3 d2
  .exact uBuy (z:=q) d4 b4 c9 e4 d0 c5 b0 b1 (ugb q bad) (ujQ q gFee neg) b5 e5 b7 f1 c7 b2 c0 b8 d1 b3 d2
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBuz (z:=q) e3 (uiy q b.r0) (uoP q b.r1) c0 e2 (LF5241 q prices) (LF6217 q duo) (BF9010 q band) b6 (LF5242 q duo) f3 f6 d3 d5 b4 c9 e4 d0 b0 b1 (uAZk q mFee pos) (ujP q gFee pos) g4 b5 e5 b7 c7 b2 (ubz q pos) e6 e0 c1 b8 d1 b3 f4 f5 e1 d2 c2 c3 f7 f8 (uhm q ⟨ht,bad⟩)
  .exact uBu0 (z:=q) (LF6217 q duo) (LF6218 q duo) d3 (BF9010 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨⟨(LF6219 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6220 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(LF6221 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6222 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6223 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6224 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6225 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z => exact (Or.inr (Or.inr (LF6226 q J75 jf75 jp75)))) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5242 q duo) (uiy q b.r0) c2 (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (LF5243 q duo) (LF5241 q prices) e0 (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) d3 (BF8020 q mv.roof.sh) (BF8033 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl (LF5244j q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d => exact (Or.inr (Or.inl (LF5245j q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z => exact (Or.inr (Or.inr (LF5246j q J75 jf75 jp75)))) d5 b4 c9 e3 e4 d0 c5 g3 b0 b1 (uAR0 q mFee neg) (ujQ q gFee neg) b5 e5 b7 f1 c7 b2 c0 e6 c1 b8 b6 d1 b3 f3 f4 f5 e1 e2 f6 d2 c3 d3 f9 g8 (uhm q ⟨ht,bad⟩)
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
   have e7:=atom17 q failB
   have d5:=atom30 q fine512
   have g1:=urv q r.r2
   have b4:=udf q b.p15
   have b9:=ue8 q r.r3
   have g2:=uz4 q r.r5
   have e3:=ug9 q b.p12
   have d6:=ud8 q r.r0
   have c4:=uen q r.r4
   have d0:=ueR q b.p17
   have c5:=ueE q r.r6
   have b0:=um4 q cut
   have b1:=unM q mn
   have d7:=uft q boost0
   have b5:=udW q r.dn
   have e8:=uiY q bound
   have d8:=uiE q gn
   have c6:=ufd q r.ha
   have f2:=ug3 q jn
   have d9:=uge q lm
   have c8:=ufe q r.sn
   have b2:=udX q b.p9
   have c0:=udY q b.p16
   have e6:=uiN q b.p16
   have e0:=ud3 q b.p8
   have g6:=ujf q b.p13
   have c1:=ueI q band.xx
   have b6:=udh q b.n0
   have b3:=udt q b.n3
   have e1:=uAxK q duo
   have e2:=uAx5 q prices
   have c2:=uwz q prices
   have c3:=uAAx q prices
   have g7:=uml q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBu1 (z:=q) (payR700018 q prices) (ueC q b.p14) (atom4817 q failB) (uCL4 q duo) (usA q geo.tr.2) (BF9010 q band) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5241 q prices) (LF5242 q duo) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (ueh q b.n1) (atom3 q bad4) e7 d5 g1 b9 g2 e3 d0 b0 b1 (uAZk q mFee pos) (ujP q gFee pos) d7 b5 e8 d8 c6 f2 d9 c8 b2 (ubz q pos) e6 e0 g6 c1 b6 b3 e1 e2 c2 c3 g7
   .exact uBu2 (z:=q) (payR1500019 q failB) (give53 q prices) (payR700018 q prices) (uAzG q prices) (umJ q ln) (ueh q b.n1) (LF6218 q duo) (boost77x39673 q duo) (atom4817 q failB) (udr q b.p10) (LF5243 q duo) (LF5241 q prices) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (atom6 q bad6) (LF5242 q duo) (BF8033 q band) (atom3 q bad4) e7 d5 b4 b9 d6 c4 c5 b0 b1 (uAR0 q mFee neg) (ujQ q gFee neg) d7 b5 e8 d8 c6 f2 d9 c8 b2 c0 c1 b6 b3 e1 e2 c2 c3
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have e7:=atom17 q failB
   have d4:=atom19 q gate.short41b
   have b4:=udf q b.p15
   have b9:=ue8 q r.r3
   have c9:=udr q b.p10
   have d6:=ud8 q r.r0
   have c4:=uen q r.r4
   have c5:=ueE q r.r6
   have b0:=um4 q cut
   have b1:=unM q mn
   have g5:=unh q r.bn
   have d7:=uft q boost0
   have b5:=udW q r.dn
   have e9:=ulq q jt
   have b7:=udy q r.un
   have d8:=uiE q gn
   have c6:=ufd q r.ha
   have c7:=ueb q band.cap
   have d9:=uge q lm
   have c8:=ufe q r.sn
   have b2:=udX q b.p9
   have c0:=udY q b.p16
   have c1:=ueI q band.xx
   have b8:=ueC q b.p14
   have b6:=udh q b.n0
   have b3:=udt q b.n3
   have c2:=uwz q prices
   have c3:=uAAx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBu3 (z:=q) e7 d4 b4 b9 c9 c4 b0 b1 (ujP q gFee pos) (ugM q bad) g5 d7 b5 e9 b7 d8 c7 d9 b2 c1 b8 b6 b3 c2 c3
   .exact uAtl (z:=q) e7 d4 b4 b9 d6 c4 c5 b0 b1 (ujQ q gFee neg) (ugM q bad) d7 b5 e9 b7 d8 c6 c7 d9 c8 b2 c0 c1 b8 b6 b3 c2 c3
theorem uDfZ {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d -> 0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 1024 d C S74 -> 0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C -> 0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spduo
 have _g:=atom12 q gate.cross3
 have _g0:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have e2:=atom11 q gate.crossFour73
 have d0:=atom13 q gate.crossEven73
 have d4:=atom18 q gate.short63
 have e0:=atom19 q gate.short41b
 have d5:=atom20 q gate.wr72
 have c3:=atom30 q fine512
 have b8:=udf q b.p15
 have b9:=udr q b.p10
 have b7:=ueo q b.p11
 have c2:=ueR q b.p17
 have c7:=uiy q b.r0
 have d8:=uiz q b.r3
 have b0:=um4 q cut
 have b1:=unM q mn
 have b2:=udW q (le_refl 0)
 have d1:=uf5 q (le_refl 0)
 have c4:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have d6:=ueb q band.cap
 have b4:=udX q b.p9
 have c8:=udY q b.p16
 have c9:=ud3 q b.p8
 have d9:=uhS q b.p13
 have c0:=ueI q band.xx
 have c1:=ueC q b.p14
 have b5:=udh q b.n0
 have d2:=ueh q b.n1
 have c5:=udt q b.n3
 have e1:=give43 q _s
 have d7:=give53 q _s
 have c6:=uAwi q (by simpa only [q,shift76] using duo)
 have d3:=uAf6 q _s
 have b6:=uwz q _s
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdX (z:=q) e0 b8 b9 b7 c2 b0 b1 (ugS q bad) (ujP q gFee pos) b2 b3 d6 b4 c9 c1 b5 c5 e1 b6
  .exact uAdY (z:=q) e0 b8 b9 b7 c2 c7 b0 b1 (ugS q bad) (ujQ q gFee neg) b2 b3 d6 b4 c8 c1 b5 c5 e1 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB48 (z:=q) d4 (ug9 q b.p12) c2 (uiN q b.p16) (ujf q b.p13) d2 (uAzG q _s) (LF6252 q _s) (u2A q geo.tr.1) (uCFb q band) (uCFt q band) d5 c3 b8 b9 b7 b0 b1 (uf9 q bad) (ujP q gFee pos) b2 c4 b3 b4 (ubz q pos) c9 c0 c1 b5 c6 b6
  .exact uB49 (z:=q) (payR1950460 q _s) (payR859656 q (by simpa only [q,shift76] using duo)) (payR950013 q gate.ex78x13) d4 d1 (LF6252 q _s) d2 (uAzG q _s) (BF9010 q band) d5 c3 b8 b9 b7 c2 c7 b0 b1 (uf9 q bad) (ujQ q gFee neg) b2 c4 b3 b4 c8 c0 c1 b5 c6 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdZ (z:=q) d0 c3 (atom34 q bad) b8 b9 b7 b0 b1 (ujP q gFee pos) b2 c4 b3 b4 (ubz q pos) c9 c0 c1 b5 c5 d3 b6
  .exact uAda (z:=q) d0 c3 (atom34 q bad) b8 b9 b7 c2 c7 b0 b1 (ujQ q gFee neg) b2 c4 b3 b4 c8 c0 c1 b5 c5 d3 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5A (z:=q) d4 c3 b8 b9 b7 b0 b1 (ugA q bad) (ujP q gFee pos) b2 d1 b3 b4 (ubz q pos) c9 c0 c1 b5 c6 b6
  .exact uB5B (z:=q) d4 c3 b8 b9 b7 c2 c7 b0 b1 (ugA q bad) (ujQ q gFee neg) b2 d1 b3 b4 c8 c0 c1 b5 c6 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5C (z:=q) (payR1400016 q gate.crossRear9) (payR700018 q _s) (payR950001 q gate.ex78x1) _g _g0 d0 c3 b8 b9 b7 b0 b1 (ujP q gFee pos) (ugL q bad) b2 c4 b3 b4 (ubz q pos) c9 c0 c1 b5 c6 b6
  .exact uB5D (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) _g d1 (uAzG q _s) (LF6252 q _s) (uCFb q band) (uCFt q band) (BF8033 q band) _g0 d0 c3 b8 b9 b7 c2 c7 b0 b1 (ujQ q gFee neg) (ugL q bad) b2 c4 b3 b4 c8 c0 c1 b5 c6 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdb (z:=q) _g (ug9 q b.p12) c2 (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (uCFb q band) (uCFt q band) d0 c3 b8 b9 b7 b0 b1 (ujP q gFee pos) (ugK q bad) b2 c4 b3 b4 (ubz q pos) c9 c0 c1 b5 c5 d3 b6
  .exact uAdc (z:=q) (atom11130 q gate.crossEven73x77) d0 c3 b8 b9 b7 c2 c7 b0 b1 (ujQ q gFee neg) (ugK q bad) b2 c4 b3 b4 c8 c0 c1 b5 c5 d3 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdd (z:=q) d0 c3 b8 b9 b7 b0 b1 (ugJ q bad) (ujP q gFee pos) b2 c4 b3 b4 (ubz q pos) c9 c0 c1 b5 c5 d3 b6
  .exact uAde (z:=q) d0 c3 b8 b9 b7 c2 c7 b0 b1 (ugJ q bad) (ujQ q gFee neg) b2 c4 b3 b4 c8 c0 c1 b5 c5 d3 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5E (z:=q) d5 c3 b8 b9 b7 b0 b1 (ujP q gFee pos) (ugC q bad) b2 d1 b3 b4 (ubz q pos) c9 c0 c1 b5 c6 b6
  .exact uB5F (z:=q) d5 c3 b8 b9 b7 c2 c7 b0 b1 (ujQ q gFee neg) (ugC q bad) b2 d1 b3 b4 c8 c0 c1 b5 c6 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB5G (z:=q) d0 c3 b7 c2 c7 b0 b1 (ujP q gFee pos) (ugE q bad) b2 c4 b3 d6 b4 (ubz q pos) c8 c0 b5 c5 c6 b6
  .exact uB5H (z:=q) d0 c3 b7 c2 c7 d8 b0 b1 (ujQ q gFee neg) (ugE q bad) b2 c4 b3 d6 b4 c8 d9 c0 b5 c5 c6 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAte (z:=q) e0 c3 b8 b9 b7 c2 c7 b0 b1 (ujP q gFee pos) (ugB q bad) b2 b3 b4 c8 b5 d2 c5 d7 b6
  .exact uAtf (z:=q) e0 c3 b7 c2 c7 d8 b0 b1 (ujQ q gFee neg) (ugB q bad) b2 b3 b4 c8 d9 b5 d2 c5 d7 b6
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB5I (z:=q) d7 (atom4822 q badx23) (atom4824 q bad75) (LF6252 q _s) (usA q geo.tr.2) (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) c2 (BF9002 q geo.tr.1) (ulDWide q b.n3 badx23) d4 c1 (uAzG q _s) (LF5210 q _s0) d5 c3 b8 b9 b7 b0 b1 (ujP q gFee pos) (uhRWide q b.n3 badx6) b2 c4 b3 b4 (ubz q pos) c9 c0 b5 d2 c6 b6
  .exact uB5J (z:=q) (atom4822 q badx23) (atom4824 q bad75) d7 (ulDWide q b.n3 badx23) d4 c1 (uAzG q _s) (LF5210 q _s0) d5 c3 b8 b9 b7 c2 b0 b1 (ujQ q gFee neg) (uhRWide q b.n3 badx6) b2 c4 b3 b4 c9 c0 b5 d2 c6 b6
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB5K (z:=q) d0 c3 b8 b9 c2 b0 b1 (ujP q gFee pos) (ugj q badL) b2 c4 b3 b4 (ubz q pos) c0 c1 b5 c5 c6 b6
  .exact uB5L (z:=q) d0 c3 b7 c2 c7 d8 b0 b1 (ujQ q gFee neg) (ugj q badL) b2 c4 b3 b4 c8 d9 c0 c1 b5 c5 c6 b6
theorem uCYM {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 1024 d -> 0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 1024 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 1024 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 1024 d C S74 -> 0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 1024 d C -> 0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=atom10 q gate.crossFour68
 have _g0:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have f6:=atom11 q gate.crossFour73
 have d1:=atom19 q gate.short41b
 have d2:=atom30 q fine512
 have b0:=udf q b.p15
 have c0:=ue8 q r.r3
 have c6:=udr q b.p10
 have f1:=ug9 q b.p12
 have c1:=ud8 q r.r0
 have c2:=uen q r.r4
 have d6:=ueo q b.p11
 have e1:=ueR q b.p17
 have c7:=ueE q r.r6
 have f2:=uk5 q r.r7
 have b1:=um4 q cut
 have b2:=unM q mn
 have b3:=udW q r.dn
 have d7:=uf5 q r.tn
 have e5:=ugu q r.ht
 have b9:=udy q r.un
 have e7:=ujs q r.ixn
 have d8:=ufd q r.ha
 have c9:=ueb q band.cap
 have d9:=ufe q r.sn
 have b4:=udX q b.p9
 have c8:=udY q b.p16
 have f4:=uiN q b.p16
 have c3:=ud3 q b.p8
 have c4:=ueI q band.xx
 have b5:=ueC q b.p14
 have b8:=udh q b.n0
 have d0:=ueh q b.n1
 have b6:=udt q b.n3
 have e9:=uAwi q duo
 have d5:=uAyI q duo
 have b7:=uwz q prices
 have c5:=uAAx q prices
 have f5:=uww q geo.tr.2
 have f0:=uATZ q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBu4 (z:=q) (payR700018 q prices) (payR950016 q gate.ex78x16) _g d1 d8 d9 (uAzG q prices) _g0 d2 b0 c0 c1 c2 b1 b2 (ujP q gFee pos) (ugDOld77 q mv.tn bad) b3 e5 b9 b4 (ubz q pos) c3 b5 b8 d0 b6 b7
  .exact uAti (z:=q) (payR1400022 q gate.shortK9) (payR950016 q gate.ex78x16) (uCFb q band) _g d1 (uAzG q prices) _g0 d2 b0 c0 c1 c2 c7 b1 b2 (ujQ q gFee neg) (ugDOld77 q mv.tn bad) b3 e5 b9 d8 d9 b4 c8 b5 b8 d0 b6 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtj (z:=q) d1 b0 c6 d6 e1 b1 b2 (ugb q bad) (ujP q gFee pos) b3 d7 b9 c9 b4 c3 b5 d0 b6 b7
  .exact uAtk (z:=q) d1 b0 c6 d6 e1 c7 b1 b2 (ugb q bad) (ujQ q gFee neg) b3 d7 b9 e7 c9 b4 c8 b5 d0 b6 b7
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBu5 (z:=q) b8 b6 (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF6008 q J75 jf75 jp75))) d2 b0 c6 d6 b1 b2 (ujP q gFee pos) b3 d7 b9 b4 (ubz q pos) c3 c4 b5 d0 e9 d5 b7 c5 (uhm q ⟨ht,bad⟩)
  .exact uBu6 (z:=q) (payR700018 q prices) (payR855695 q duo) (uAzG q prices) (LF5241 q prices) (uiy q b.r0) b8 b6 c3 (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF6008 q J75 jf75 jp75))) d2 b0 c6 f1 d6 e1 c7 f2 b1 b2 (ujQ q gFee neg) b3 d7 b9 e7 c9 b4 c8 f4 c4 b5 d0 e9 d5 b7 c5 f0 f5 (uhm q ⟨ht,bad⟩)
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
   have e0:=atom17 q failB
   have d2:=atom30 q fine512
   have b0:=udf q b.p15
   have c0:=ue8 q r.r3
   have c6:=udr q b.p10
   have c1:=ud8 q r.r0
   have c2:=uen q r.r4
   have c7:=ueE q r.r6
   have b1:=um4 q cut
   have b2:=unM q mn
   have d3:=uft q boost0
   have b3:=udW q r.dn
   have e2:=uiY q bound
   have e3:=uid q gm
   have e8:=ug3 q jn
   have d4:=uge q lm
   have b4:=udX q b.p9
   have c8:=udY q b.p16
   have c3:=ud3 q b.p8
   have c4:=ueI q band.xx
   have b5:=ueC q b.p14
   have b8:=udh q b.n0
   have b6:=udt q b.n3
   have d5:=uAyI q duo
   have b7:=uwz q prices
   have c5:=uAAx q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBu7 (z:=q) (payR1500019 q failB) (payR700018 q prices) (payR855695 q duo) (atom7 q bad7) (umJ q ln) (atom4817 q failB) (ueh q b.n1) (uAzG q prices) (atom2 q bad3) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF6008 q J75 jf75 jp75))) c2 (atom3 q bad4) (LF5241 q prices) (BF8033 q band) (atom6 q bad6) e0 d2 b0 c0 c6 c1 b1 b2 (ujP q gFee pos) d3 b3 e2 e3 e8 d4 b4 (ubz q pos) c3 c4 b5 b8 b6 d5 b7 c5
   .exact uBu8 (z:=q) (payR700018 q prices) (payR855695 q duo) (ueh q b.n1) (uAzG q prices) (ufd q r.ha) (ufe q r.sn) (atom7 q bad7) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6007 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF6008 q J75 jf75 jp75))) (atom3 q bad4) (LF5241 q prices) (BF8033 q band) (atom6 q bad6) e0 d2 b0 c0 c6 c1 c2 c7 b1 b2 (ujQ q gFee neg) d3 b3 e2 e3 e8 d4 b4 c8 c4 b5 b8 b6 d5 b7 c5
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have e0:=atom17 q failB
   have d1:=atom19 q gate.short41b
   have b0:=udf q b.p15
   have c0:=ue8 q r.r3
   have c1:=ud8 q r.r0
   have c2:=uen q r.r4
   have c7:=ueE q r.r6
   have b1:=um4 q cut
   have b2:=unM q mn
   have f3:=unh q r.bn
   have d3:=uft q boost0
   have b3:=udW q r.dn
   have e4:=ulq q jt
   have b9:=udy q r.un
   have e6:=uiE q gn
   have d8:=ufd q r.ha
   have c9:=ueb q band.cap
   have d4:=uge q lm
   have d9:=ufe q r.sn
   have b4:=udX q b.p9
   have c8:=udY q b.p16
   have c3:=ud3 q b.p8
   have c4:=ueI q band.xx
   have b5:=ueC q b.p14
   have b8:=udh q b.n0
   have b6:=udt q b.n3
   have b7:=uwz q prices
   have c5:=uAAx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBu9 (z:=q) e0 d1 b0 c0 c1 c2 b1 b2 (ujP q gFee pos) (ugM q bad) f3 d3 b3 e4 b9 e6 c9 d4 b4 c3 c4 b5 b8 b6 b7 c5
   .exact uAtl (z:=q) e0 d1 b0 c0 c1 c2 c7 b1 b2 (ujQ q gFee neg) (ugM q bad) d3 b3 e4 b9 e6 d8 c9 d4 d9 b4 c8 c4 b5 b8 b6 b7 c5
end ProximityPrize.SubmissionBinaryLower.ucl
