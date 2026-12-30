import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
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
import ProximityPrize.SubmissionBinaryLower.PriceLift85x1
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
import ProximityPrize.SubmissionBinaryLower.PriceLift85x0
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
theorem uDfu {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d -> 0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 64 d C S74 -> 0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 64 d C -> 0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spduo
 have _s1:=by simpa only [q,shift76] using duo
 have _g:=atom18 q gate.short63
 have _g0:=guard77x9642 q gate.cross22
 have _g1:=atom11 q gate.crossFour73
 have _g2:=atom9 q gate.crossPlus73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have e1:=atom11 q gate.crossFour73
 have d8:=atom12 q gate.cross3
 have d3:=atom13 q gate.crossEven73
 have e0:=atom19 q gate.short41b
 have d6:=atom20 q gate.wr72
 have c2:=atom65 q triple
 have c0:=udf q b.p15
 have c1:=udr q b.p10
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have c5:=uiy q b.r0
 have d9:=uiz q b.r3
 have b2:=ume q cut
 have b3:=uph q mn
 have b4:=usm q cutX
 have b5:=udW q (le_refl 0)
 have d4:=uf5 q (le_refl 0)
 have c3:=ui6 q ht
 have b6:=udy q (le_refl 0)
 have c8:=ueb q band.cap
 have b7:=udX q b.p9
 have c4:=udY q b.p16
 have d0:=ud3 q b.p8
 have d7:=uhS q b.p13
 have b9:=udh q b.n0
 have d2:=ueh q b.n1
 have c6:=udt q b.n3
 have c7:=uAwo q _s1
 have d1:=uAwq q _s1
 have c9:=uAxf q _s
 have b8:=uwx q _s
 have d5:=uAgA q _s
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBp2 (z:=q) e0 c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q gFee pos) (ugS q bad) b5 c3 b6 c8 b7 d0 c6 c7 b8
  .exact uBp3 (z:=q) e0 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q gFee neg) (ugS q bad) b5 c3 b6 c8 b7 c4 c6 c7 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBp5 (z:=q) d2 c9 d4 (ueC q b.p14) (BF9015 q band) (BF9016 q band) _g (give59 q _s) d6 c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q gFee pos) (uf9 q bad) b5 c3 b6 c8 b7 d0 b9 d1 b8
  .exact uBp6 (z:=q) d2 c9 d4 (ueC q b.p14) (BF9015 q band) (BF9016 q band) _g (give59 q _s) d6 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q gFee neg) (uf9 q bad) b5 c3 b6 c8 b7 c4 b9 d1 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBp7 (z:=q) d3 (atom34 q bad) c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q gFee pos) b5 c3 b6 b7 d0 b9 c6 c7 b8 d5
  .exact uBp8 (z:=q) d3 (atom34 q bad) c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q gFee neg) b5 c3 b6 b7 c4 b9 c6 c7 b8 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBp9 (z:=q) (payR1400003 q gate.short63) (payR1647070 q _s1) (give59 q _s) (payR950017 q gate.ex78x17) d6 c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q gFee pos) (ugA q bad) b5 d4 b6 c8 b7 d0 b9 c7 b8
  .exact uBqA (z:=q) (payR1400003 q gate.short63) (payR1647070 q _s1) (give59 q _s) (payR950017 q gate.ex78x17) d6 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q gFee neg) (ugA q bad) b5 d4 b6 c8 b7 c4 b9 c7 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqB (z:=q) (payR1400016 q gate.crossRear9) (payR1646990 q _s) (payR950001 q gate.ex78x1) (give59 q _s) c9 (uCFM q band) (BF8022 q band) d8 (uoP q b.r1) d4 c4 d7 d2 _g1 d3 c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q gFee pos) (ugL q bad) b5 b6 c8 b7 d0 b9 c7 d1 b8
  .exact uBqC (z:=q) (payR1400016 q gate.crossRear9) (payR1646990 q _s) (payR950001 q gate.ex78x1) (ueC q b.p14) (give59 q _s) c9 (uCFM q band) (BF8022 q band) d8 (uoP q b.r1) d4 d0 d7 d2 _g1 d3 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q gFee neg) (ugL q bad) b5 b6 c8 b7 c4 b9 c7 d1 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqD (z:=q) d3 c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q gFee pos) (ugK q bad) b5 c3 b6 b7 d0 b9 c6 c7 b8 d5
  .exact uBqE (z:=q) d3 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q gFee neg) (ugK q bad) b5 c3 b6 b7 c4 b9 c6 c7 b8 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqG (z:=q) d3 c2 c0 c1 b0 b1 b2 b3 b4 (ui2 q gFee pos) (ugJ q bad) b5 c3 b6 b7 d0 b9 c6 c7 b8 d5
  .exact uBqH (z:=q) d3 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q gFee neg) (ugJ q bad) b5 c3 b6 b7 c4 b9 c6 c7 b8 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqI (z:=q) (payR1400000 q gate.short41b) (payR1647070 q _s1) (give38 q _s) (payR950017 q gate.ex78x17) b1 (BF9015 q band) (BF9016 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6081 q J75 jf75 (by simpa only [q,shift76] using jp75)))) d6 c2 c0 c1 b0 b2 b3 b4 (ui2 q gFee pos) (ugC q bad) b5 c3 b6 c8 b7 (ubz q pos) d0 b9 c7 b8
  .exact uBqJ (z:=q) (payR1400000 q gate.short41b) (payR1647070 q _s1) (payR704606 q _s) (payR950017 q gate.ex78x17) (BF9015 q band) (BF9016 q band) (BF9008 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6081 q J75 jf75 (by simpa only [q,shift76] using jp75)))) d6 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui3 q gFee neg) (ugC q bad) b5 c3 b6 c8 b7 c4 b9 c7 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqK (z:=q) c0 c1 d2 d8 d3 c2 b0 b1 c5 b2 b3 b4 (ui2 q gFee pos) (ugE q bad) b5 b6 b7 (ubz q pos) c4 b9 c6 d1 c9 b8
  .exact uBqL (z:=q) d2 d8 d3 c2 b0 b1 c5 d9 b2 b3 b4 (ui3 q gFee neg) (ugE q bad) b5 b6 b7 c4 d7 b9 c6 d1 c9 b8
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtg (z:=q) e0 c2 c0 c1 b0 b1 c5 b2 b3 b4 (ui2 q gFee pos) (ugB q bad) b5 c3 b6 b7 c4 b9 c6 c9 b8
  .exact uAth (z:=q) e0 c2 b0 b1 c5 d9 b2 b3 b4 (ui3 q gFee neg) (ugB q bad) b5 c3 b6 b7 c4 d7 b9 c6 c9 b8
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBqM (z:=q) (atom4822 q badx23) (atom4824 q bad75) (LF6181 q (by simpa only [q,mul_zero,add_zero] using prices)) _g0 _g d4 (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (BF9019 q band) b1 c9 b8 _g2 (LF5221 q _s0) (ulDWide q b.n3 badx23) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d6 c2 c0 c1 b0 b2 b3 b4 (ui2 q gFee pos) (uhRWide q b.n3 badx6) b5 c3 b6 c8 b7 (ubz q pos) d0 b9 d2 d1
  .exact uBqN (z:=q) (atom4822 q badx23) (atom4824 q bad75) _g0 (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (LF6181 q _s) (give59 q _s) (ueC q b.p14) d4 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9056 q band) (BF9005 q band) c9 b8 _g2 (LF5221 q _s0) (ulDWide q b.n3 badx23) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d6 c2 c0 c1 b0 b1 b2 b3 b4 (ui3 q gFee neg) (uhRWide q b.n3 badx6) b5 c3 b6 c8 b7 d0 b9 d2 d1
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBqO (z:=q) d5 (by change q.dt<=0;norm_num[q]) d8 d3 c2 b0 b1 c5 b2 b3 b4 (ui2 q gFee pos) (ugj q badL) b5 b6 b7 (ubz q pos) c4 b9 c6 d1 c9 b8
  .exact uBqP (z:=q) (payR704606 q _s) d2 d5 (by change q.dt<=0;norm_num[q]) d8 d3 c2 b0 b1 c5 d9 b2 b3 b4 (ui3 q gFee neg) (ugj q badL) b5 b6 b7 c4 d7 b9 c6 d1 c9 b8
theorem uCYh {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d -> 0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 64 d C S74 -> 0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 64 d C -> 0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g2:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have d9:=atom10 q gate.crossFour68
 have e2:=atom19 q gate.short41b
 have c3:=atom65 q triple
 have b0:=udf q b.p15
 have c7:=ue8 q r.r3
 have b6:=udr q b.p10
 have f1:=ug9 q b.p12
 have b8:=ud8 q r.r0
 have c8:=uen q r.r4
 have c9:=ueo q b.p11
 have d0:=ueR q b.p17
 have b9:=ueE q r.r6
 have f2:=uk5 q r.r7
 have b1:=ume q cut
 have b2:=uph q mn
 have c4:=usm q cutX
 have f3:=uej q band.cc
 have d1:=udW q r.dn
 have e0:=ujr q hoff
 have d6:=uf5 q r.tn
 have d3:=ugu q r.ht
 have c5:=udy q r.un
 have d4:=ujs q r.ixn
 have d7:=ufd q r.ha
 have c0:=ueb q band.cap
 have d8:=ufe q r.sn
 have b3:=udX q b.p9
 have c1:=udY q b.p16
 have d2:=ud3 q b.p8
 have f4:=ueI q band.xx
 have e1:=ug5 q rfl
 have b7:=udh q b.n0
 have c2:=ueh q b.n1
 have b4:=udt q b.n3
 have e8:=uAwq q duo
 have e9:=uCKA q duo
 have c6:=uAfw q duo
 have b5:=uwx q prices
 have f5:=uyj q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtx (z:=q) _g2 (ueC q b.p14) (uCFM q band) (BF8022 q band) d9 e2 c3 b0 c7 b8 c8 b9 b1 b2 (ui2 q gFee pos) (ugDOld77 q mv.tn bad) d3 c5 d7 c0 d8 b3 c1 b7 c2 b4 b5
  .exact uAty (z:=q) _g2 (ueC q b.p14) (uCFM q band) (BF8022 q band) d9 e2 c3 b0 c7 b8 c8 b9 b1 b2 (ui3 q gFee neg) (ugDOld77 q mv.tn bad) d3 c5 d7 c0 d8 b3 c1 b7 c2 b4 b5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBx2 (z:=q) e2 c3 b0 b6 c9 d0 b1 b2 (ui2 q gFee pos) (ugb q bad) d1 d6 c5 c0 b3 d2 c2 b4 b5
  .exact uAtw (z:=q) e2 c3 b0 b6 c9 d0 b9 b1 b2 (ui3 q gFee neg) (ugb q bad) d1 e0 d6 d4 c0 b3 c1 e1 c2 b4 b5
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBx3 (z:=q) (payR700002 q prices) (payR702763 q prices) b4 (give59 q prices) (uAxf q prices) (uCFM q band) (BF8022 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF6081 q J75 jf75 jp75))) b7 c7 b8 c8 b9 (uiY q bound) d4 d7 d8 c1 c3 b0 b6 c9 d0 b1 b2 c4 (ui2 q gFee pos) d1 e0 d6 c5 c0 b3 d2 e1 c2 e8 e9 c6 b5 (uhm q ⟨ht,bad⟩)
  .exact uBx4 (z:=q) (payR700002 q prices) (ueC q b.p14) b4 (uAxf q prices) (quadPrice76 q band) (give59 q prices) (by change q.dt<=0;dsimp only [q];linarith only [ht]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF6081 q J75 jf75 jp75))) (uiy q b.r0) b7 c7 b8 c8 b9 (uiY q bound) d7 d8 c3 b0 b6 f1 c9 d0 f2 b1 b2 c4 (ui3 q gFee neg) f3 d1 e0 d6 c5 d4 c0 b3 c1 f4 e1 c2 e8 e9 c6 b5 f5 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have f0:=atom17 q failB
   have c3:=atom65 q triple
   have b0:=udf q b.p15
   have c7:=ue8 q r.r3
   have b6:=udr q b.p10
   have b8:=ud8 q r.r0
   have c8:=uen q r.r4
   have b9:=ueE q r.r6
   have b1:=ume q cut
   have b2:=uph q mn
   have c4:=usm q cutX
   have e3:=uft q boost0
   have e4:=uiY q bound
   have e5:=uid q gm
   have d5:=ug3 q jn
   have e6:=umJ q ln
   have b3:=udX q b.p9
   have c1:=udY q b.p16
   have d2:=ud3 q b.p8
   have b7:=udh q b.n0
   have c2:=ueh q b.n1
   have b4:=udt q b.n3
   have c6:=uAfw q duo
   have b5:=uwx q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBx5 (z:=q) (payR1646990 q prices) (payR2429700 q duo) (payR2756801 q duo) (payR4229700 q prices) (payR4229701 q duo) (BF9005 q band) (ug9 q b.p12) (atom19 q gate.short41b) (uej q band.cc) (ueI q band.xx) (atom35 q fit.volume) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (BF9002 q geo.tr.1) c8 (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (atom0 q bad5) (uAwo q duo) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (atom11 q gate.crossFour73) (udW q r.dn) (uCKA q duo) (atom1 q bad1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5128j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5128j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF5129j q J75 jf75 jp75))) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) f0 c3 b0 c7 b6 b8 b1 b2 c4 (ui2 q gFee pos) e3 e4 e5 d5 e6 b3 (ubz q pos) d2 b7 c2 b4 c6 b5
   .exact uBx6 (z:=q) (ueR q b.p17) (uk5 q r.r7) (payR1646990 q prices) (payR2429700 q duo) (payR2756801 q duo) (uf5 q r.tn) (ufd q r.ha) (payR3050004 q mv.sn) (payR3050012 q mv.base53.r1) (payR4556800 q prices) (payR4556801 q duo) (payR700002 q prices) (BF9003 q geo.tr.2) (BF9005 q band) (BF9015 q band) (uej q band.cc) (udW q r.dn) (ueb q band.cap) d2 (ueI q band.xx) (atom0 q bad5) (uAwo q duo) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (atom10 q gate.crossFour68) (atom35 q fit.volume) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (atom1 q bad1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5128j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5128j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF5129j q J75 jf75 jp75))) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) f0 c3 b0 c7 b6 b8 c8 b9 b1 b2 c4 (ui3 q gFee neg) e3 e4 e5 d5 e6 b3 c1 b7 c2 b4 c6 b5
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have d9:=atom10 q gate.crossFour68
   have c3:=atom65 q triple
   have b0:=udf q b.p15
   have b6:=udr q b.p10
   have b8:=ud8 q r.r0
   have c9:=ueo q b.p11
   have d0:=ueR q b.p17
   have b9:=ueE q r.r6
   have b1:=ume q cut
   have b2:=uph q mn
   have c4:=usm q cutX
   have d1:=udW q r.dn
   have d3:=ugu q r.ht
   have c5:=udy q r.un
   have d4:=ujs q r.ixn
   have d5:=ug3 q jn
   have c0:=ueb q band.cap
   have b3:=udX q b.p9
   have c1:=udY q b.p16
   have d2:=ud3 q b.p8
   have b7:=udh q b.n0
   have b4:=udt q b.n3
   have e7:=uAwo q duo
   have c6:=uAfw q duo
   have b5:=uwx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBx7 (z:=q) (payR700002 q prices) (payR702763 q prices) d9 c3 b0 b6 b8 c9 d0 b1 b2 c4 (ui2 q gFee pos) (ugM q bad) d1 d3 c5 d5 c0 b3 d2 b7 b4 e7 c6 b5
   .exact uBx8 (z:=q) (payR700002 q prices) (payR702763 q prices) d9 c3 b0 b6 c9 d0 b9 b1 b2 c4 (ui3 q gFee neg) (ugM q bad) d1 d3 c5 d4 d5 c0 b3 c1 b7 b4 e7 c6 b5
theorem uDgk {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spprices
 have _g:=atom18 q gate.short63
 have _g0:=atom11 q gate.crossFour73
 have _g1:=atom12 q gate.cross3
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have e5:=atom10 q gate.crossFour68
 have e8:=atom11 q gate.crossFour73
 have d5:=atom13 q gate.crossEven73
 have e2:=atom19 q gate.short41b
 have d7:=atom20 q gate.wr72
 have d0:=atom30 q fine512
 have c0:=udf q b.p15
 have c1:=udr q b.p10
 have b6:=ueo q b.p11
 have c2:=ueR q b.p17
 have c8:=uiy q b.r0
 have d9:=uiz q b.r3
 have b0:=um4 q cut
 have b1:=unM q mn
 have b2:=udW q (le_refl 0)
 have c3:=uf5 q (le_refl 0)
 have c4:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have e3:=ueb q band.cap
 have b8:=udX q b.p9
 have c6:=udY q b.p16
 have c9:=ud3 q b.p8
 have e0:=uhS q b.p13
 have b4:=ueI q band.xx
 have b9:=ueC q b.p14
 have e6:=ug5 q rfl
 have e4:=uqA q b.hz
 have b5:=udh q b.n0
 have d1:=ueh q b.n1
 have c5:=udt q b.n3
 have d3:=uAfk q _s
 have c7:=uCJR q _s
 have d6:=uAfl q _s
 have e7:=uCJX q _s rfl
 have d4:=uCKT q _s
 have d2:=uCLU q _s
 have e1:=uAyn q _s
 have b7:=uAgt q _s
 have d8:=uAvf q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqR (z:=q) e2 d0 c0 c1 b6 b0 b1 (ugS q bad) b2 c3 b3 (uer q fee pos) b8 (ubz q pos) c9 b4 b9 b5 c5 b7
  .exact uBqS (z:=q) e2 d0 c0 c1 b6 c2 c8 b0 b1 (ugS q bad) b2 c3 b3 (ues q fee neg) b8 c6 b4 b9 b5 c5 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqT (z:=q) d0 d1 d4 (LF6014 q _s) c3 d8 _g d7 c0 c1 b6 b0 b1 (uf9 q bad) b2 c4 b3 (uer q fee pos) b8 (ubz q pos) c9 b4 b9 b5 c7 d6
  .exact uBqU (z:=q) (payR1946610 q _s) (payR702598 q _s) (payR950017 q gate.ex78x17) (half77 q band) d0 d4 b7 (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) c3 d1 (LF6014 q _s) d8 _g d7 c0 c1 b6 c2 c8 b0 b1 (uf9 q bad) b2 c4 b3 (ues q fee neg) b8 c6 b4 b9 b5 c7 d6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqV (z:=q) d5 d0 (atom34 q bad) c0 c1 b6 b0 b1 b2 c4 b3 (uer q fee pos) b8 (ubz q pos) c9 b4 b9 b5 c5 d2 b7
  .exact uBqW (z:=q) d5 d0 (atom34 q bad) c0 c1 b6 c2 c8 b0 b1 b2 c4 b3 (ues q fee neg) b8 c6 b4 b9 b5 c5 d2 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqX (z:=q) (uCFb q band) _g d4 (LF6014 q _s) d7 d0 c0 c1 b6 b0 b1 (ugA q bad) b2 c3 b3 (uer q fee pos) b8 (ubz q pos) c9 b4 b9 b5 c7 b7
  .exact uBqY (z:=q) (uej q band.cc) (uCFb q band) _g d4 (LF6014 q _s) d7 d0 c0 c1 b6 c2 c8 b0 b1 (ugA q bad) b2 c3 b3 (ues q fee neg) b8 c6 b4 b9 b5 c7 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqZ (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) d4 (uCFb q band) c3 (LF6014 q _s) _g1 (LF5131 q _s) _g0 d5 c0 c1 b6 b0 b1 (ugL q bad) b2 c4 b3 (uer q fee pos) b8 (ubz q pos) c9 b4 b9 b5 d3 c7 b7
  .exact uBqa (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) d4 (uCFb q band) c3 (LF6014 q _s) _g1 (LF5131 q _s) _g0 d5 c0 c1 b6 c2 c8 b0 b1 (ugL q bad) b2 c4 b3 (ues q fee neg) b8 c6 b4 b9 b5 d3 c7 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqc (z:=q) d5 d0 c0 c1 b6 b0 b1 (ugK q bad) b2 c4 b3 (uer q fee pos) b8 (ubz q pos) c9 b4 b9 b5 c5 d2 b7
  .exact uBqd (z:=q) d5 d0 c0 c1 b6 c2 c8 b0 b1 (ugK q bad) b2 c4 b3 (ues q fee neg) b8 c6 b4 b9 b5 c5 d2 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqe (z:=q) d5 d0 c0 c1 b6 b0 b1 (ugJ q bad) b2 c4 b3 (uer q fee pos) b8 (ubz q pos) c9 b4 b9 b5 c5 d2 b7
  .exact uBqf (z:=q) d5 d0 c0 c1 b6 c2 c8 b0 b1 (ugJ q bad) b2 c4 b3 (ues q fee neg) b8 c6 b4 b9 b5 c5 d2 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqg (z:=q) d7 d0 c0 c1 b6 b0 b1 (ugC q bad) b2 c3 b3 (uer q fee pos) b8 (ubz q pos) c9 b4 b9 b5 b7
  .exact uBqh (z:=q) (BF9010 q band) d7 d0 c0 c1 b6 c2 c8 b0 b1 (ugC q bad) b2 c3 b3 (ues q fee neg) b8 c6 b4 b9 b5 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqi (z:=q) d1 d2 (LF5131 q _s) d5 b6 c2 c8 b0 b1 (ugE q bad) b2 b3 e3 (uer q fee pos) b8 (ubz q pos) c6 b4 b5 c5 d3 c7 e1 b7
  .exact uBqj (z:=q) c3 b9 (LF6014 q _s) d1 d2 (LF5131 q _s) d5 b6 c2 c8 d9 b0 b1 (ugE q bad) b2 b3 e3 (ues q fee neg) b8 c6 e0 b4 b5 c5 d3 c7 e1 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuH (z:=q) _g0 c3 (LF5131 q _s) e5 e2 b6 c2 c8 b0 b1 (ugB q bad) b2 b3 (uer q fee pos) (ubz q pos) c6 b4 e4 b5 d1 c5 d3 d4 b7
  .exact uBuI (z:=q) (LF6014 q _s) _g0 c3 c7 (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (LF5131 q _s) e5 e2 c2 d9 b0 b1 (ugB q bad) b2 b3 (ues q fee neg) c6 e0 b4 e4 b5 d1 c5 d3 d6 d4 b7
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBqk (z:=q) (payR1946610 q _s) (uCKT q _s) (payR950016 q gate.ex78x16) (LF6014 q _s) _g c3 c7 b7 (LF5226 q _s0) (LF5131 q _s) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d7 c0 c1 b6 b0 b1 (uhRWide q b.n3 badx6) b2 c4 b3 (uer q fee pos) b8 (ubz q pos) c9 b4 b9 b5 d1 d6
  .exact uBql (z:=q) (payR1946610 q _s) (LF6014 q _s) (payR950017 q gate.ex78x17) _g b1 c3 c7 (LF5226 q _s0) (LF5131 q _s) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (ulDWide q b.n3 badx23) a9 d7 c0 c1 b6 c2 b0 (uhRWide q b.n3 badx6) b2 c4 b3 (ues q fee neg) b8 c9 b4 b9 e6 b5 d1 d3 d6 e7 d4 b7 d8
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBqn (z:=q) b9 (LF6014 q _s) d1 d2 (LF5131 q _s) d5 b6 c2 b0 b1 (ugj q badL) b2 c4 b3 (uer q fee pos) b8 (ubz q pos) c9 b4 b5 c5 d3 c7 e1 b7
  .exact uBqo (z:=q) _g1 b9 (LF6014 q _s) d1 d2 (LF5131 q _s) d5 b6 c2 c8 d9 b0 b1 (ugj q badL) b2 c4 b3 (ues q fee neg) b8 c6 e0 b4 b5 c5 d3 c7 d6 b7
theorem uCYs {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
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
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f3:=atom11 q gate.crossFour73
 have d1:=atom19 q gate.short41b
 have d0:=atom30 q fine512
 have b0:=udf q b.p15
 have b7:=ue8 q r.r3
 have c2:=udr q b.p10
 have c3:=ud8 q r.r0
 have b8:=uen q r.r4
 have d9:=ueo q b.p11
 have d2:=ueR q b.p17
 have c6:=ueE q r.r6
 have b1:=um4 q cut
 have b6:=unM q mn
 have b2:=udW q r.dn
 have e0:=ujr q hoff
 have e1:=uf5 q r.tn
 have e8:=ugu q r.ht
 have c7:=udy q r.un
 have e4:=ujs q r.ixn
 have d4:=ufd q r.ha
 have f1:=ueb q band.cap
 have d6:=ufe q r.sn
 have b3:=udX q b.p9
 have c8:=udY q b.p16
 have c4:=ud3 q b.p8
 have b4:=ueI q band.xx
 have b5:=ueC q b.p14
 have e2:=ug5 q rfl
 have b9:=udh q b.n0
 have c0:=ueh q b.n1
 have c9:=udt q b.n3
 have d7:=uAfk q prices
 have d8:=uAfl q prices
 have c5:=uAgB q prices
 have f2:=uAyn q prices
 have c1:=uAgt q prices
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBx9 (z:=q) (payR701787 q prices) (uz4 q r.r5) c3 d2 d4 d6 (uiN q b.p16) c4 (ujf q b.p13) _g (u2A q geo.tr.1) (LF6014 q prices) (BF9010 q band) _g0 d0 b0 b7 c2 b8 b1 b6 (ugDOld77 q mv.tn bad) b2 e8 c7 (uer q fee pos) b3 (ubz q pos) b4 b5 b9 c0 f2 c1
  .exact uByA (z:=q) (payR701787 q prices) (LF5131 q prices) _g (ugD77 q mv.tn bad) (LF6014 q prices) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (BF9010 q band) _g0 d0 b0 b7 c3 b8 c6 b1 b6 (ugDOld77 q mv.tn bad) b2 e8 c7 d4 d6 (ues q fee neg) b3 c8 b4 b5 b9 c0 f2 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByB (z:=q) d1 b0 c2 d9 d2 b1 b6 (ugb q bad) b2 e0 e1 f1 (uer q fee pos) b3 c4 b4 b5 e2 c0 c9 c1
  .exact uByC (z:=q) d1 d0 b0 c2 d9 d2 c6 b1 (ugb q bad) b2 e0 e1 e4 f1 (ues q fee neg) b3 c8 b4 b5 e2 c0 c9 c1
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uByD (z:=q) (payR701734 q prices) (LF6178 q prices) d2 (LF6014 q prices) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (LF6176 q prices) (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (LF6179 q prices) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9010 q band) e0 e2 (uCJR q prices) (LF5130 q prices) (LF5131 q prices) b7 b8 (uiY q bound) e4 d4 d6 b9 (uCKT q prices) (BF8033 q band) d1 d0 b0 c2 d9 b1 b6 b2 e1 c7 (uer q fee pos) b3 (ubz q pos) c4 b4 b5 c0 c9 d7 d8 c5 c1 (uhm q ⟨ht,bad⟩)
  .exact uByE (z:=q) (LF6178 q prices) (payR701734 q prices) e0 e2 (LF6176 q prices) (LF6014 q prices) (uiy q b.r0) (uCKT q prices) (by change q.dt<=0;dsimp only [q];linarith only [ht]) (LF5130 q prices) (LF5131 q prices) (BF8033 q band) d1 d0 b0 c2 d9 d2 c6 b1 b6 b2 e1 c7 e4 (ues q fee neg) b3 c8 b4 b5 c0 c9 d7 d8 c5 c1 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have e3:=atom17 q failB
   have b0:=udf q b.p15
   have b7:=ue8 q r.r3
   have c2:=udr q b.p10
   have c3:=ud8 q r.r0
   have b8:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=um4 q cut
   have b6:=unM q mn
   have d3:=uft q boost0
   have b2:=udW q r.dn
   have e5:=uiY q bound
   have e6:=uid q gm
   have f0:=ug3 q jn
   have d5:=uge q lm
   have b3:=udX q b.p9
   have c8:=udY q b.p16
   have c4:=ud3 q b.p8
   have b4:=ueI q band.xx
   have b5:=ueC q b.p14
   have b9:=udh q b.n0
   have c0:=ueh q b.n1
   have d7:=uAfk q prices
   have d8:=uAfl q prices
   have c5:=uAgB q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uByF (z:=q) (payR701733 q prices) (payR701734 q prices) (uf5 q r.tn) (atom4817 q failB) (LF5131 q prices) (atom3 q bad4) (LF6014 q prices) (LF6178 q prices) (udt q b.n3) (LF6179 q prices) b8 (atom6 q bad6) (atom7 q bad7) (uAgt q prices) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (LF5132 q prices) (atom30 q fine512) (LF5133 q prices) (BF8033 q band) (atom1 q bad1) (atom2 q bad3) e3 b0 b7 c2 c3 b1 b6 d3 b2 e5 e6 f0 d5 (uer q fee pos) b3 (ubz q pos) c4 b4 b5 b9 c0 d7 d8 c5
   .exact uByG (z:=q) (payR701733 q prices) (payR701734 q prices) (uf5 q r.tn) (umJ q ln) (atom4817 q failB) c4 (atom3 q bad4) (LF6014 q prices) (LF6178 q prices) (LF6179 q prices) (udt q b.n3) (atom6 q bad6) (atom7 q bad7) (LF5132 q prices) (uAgt q prices) (LF5133 q prices) (LF5131 q prices) (BF8033 q band) (atom1 q bad1) (atom2 q bad3) e3 b0 b7 c2 c3 b8 c6 b1 b6 d3 b2 e5 e6 f0 d5 (ues q fee neg) b3 c8 b4 b5 b9 c0 d7 d8 c5
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have e3:=atom17 q failB
   have d1:=atom19 q gate.short41b
   have d0:=atom30 q fine512
   have b0:=udf q b.p15
   have b7:=ue8 q r.r3
   have c3:=ud8 q r.r0
   have b8:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=um4 q cut
   have b6:=unM q mn
   have d3:=uft q boost0
   have b2:=udW q r.dn
   have e7:=ulq q jt
   have c7:=udy q r.un
   have e9:=uiE q gn
   have d4:=ufd q r.ha
   have d5:=uge q lm
   have d6:=ufe q r.sn
   have b3:=udX q b.p9
   have c8:=udY q b.p16
   have c4:=ud3 q b.p8
   have b4:=ueI q band.xx
   have b5:=ueC q b.p14
   have b9:=udh q b.n0
   have c9:=udt q b.n3
   have c5:=uAgB q prices
   have c1:=uAgt q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uByH (z:=q) e3 d1 d0 b0 b7 c3 b8 b1 b6 (ugM q bad) d3 b2 e7 c7 e9 d5 (uer q fee pos) b3 (ubz q pos) c4 b4 b5 b9 c9 c5 c1
   .exact uByI (z:=q) e3 d1 d0 b0 b7 c3 b8 c6 b1 b6 (ugM q bad) d3 b2 e7 c7 e9 d4 d5 d6 (ues q fee neg) b3 c8 b4 b5 b9 c9 c5 c1
theorem stp128 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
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
 have fine128:=band.fine (by decide)
 have g0:=atom10 q gate.crossFour68
 have g3:=atom11 q gate.crossFour73
 have e8:=atom12 q gate.cross3
 have d6:=atom13 q gate.crossEven73
 have e3:=atom18 q gate.short63
 have f3:=atom19 q gate.short41b
 have e1:=atom20 q gate.wr72
 have d4:=atom28 q fine128
 have b8:=udf q b.p15
 have b9:=udr q b.p10
 have e4:=ug9 q b.p12
 have b6:=ueo q b.p11
 have b7:=ueR q b.p17
 have c4:=uiy q b.r0
 have e9:=uoP q b.r1
 have f0:=uiz q b.r3
 have b4:=umS q cut
 have c1:=uoQ q mn
 have g1:=ury q ri
 have c8:=uej q band.cc
 have b0:=udW q (le_refl 0)
 have c5:=uf5 q (le_refl 0)
 have d3:=ui6 q ht
 have b1:=udy q (le_refl 0)
 have c6:=ueb q band.cap
 have b5:=udX q b.p9
 have c0:=udY q b.p16
 have e5:=uiN q b.p16
 have d5:=ud3 q b.p8
 have f1:=uhS q b.p13
 have b2:=ueI q band.xx
 have c2:=ueC q b.p14
 have d8:=uuE q rfl
 have e6:=uqA q b.hz
 have b3:=udh q b.n0
 have d9:=ueh q b.n1
 have c9:=udt q b.n3
 have d0:=give6 q _s
 have c7:=give9 q _s
 have c3:=give28 q _s
 have f7:=uCJq q _s0
 have d1:=uAwr q _s
 have e0:=uCJz q _s rfl (by norm_num [q])
 have d2:=uCLS q _s
 have f2:=uAyl q _s
 have g2:=uml q geo.tr.1
 have e7:=usA q geo.tr.2
 have d7:=uAAm q band
 have f8:=uAvd q band
 have f4:=uvs q geo.tr.1
 have e2:=uCF5 q band
 have f5:=uCF6 q band
 have f6:=uCF7 q band
 have f9:=uCF8 q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqp (z:=q) f3 b8 b9 b6 b7 b4 c1 (ugS q bad) b0 c5 b1 c6 (uer q fee pos) b5 d5 b2 b3 c9 c3 d1
  .exact uBqq (z:=q) f3 b8 b9 b6 b7 c4 (ugS q bad) c8 b0 c5 b1 c6 (ues q fee neg) b5 c0 b2 c2 b3 c9 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqr (z:=q) (payR950017 q gate.ex78x17) b8 d5 (ujf q b.p13) c2 e6 (guard77x9642 q gate.cross22) e3 d7 (BF9020 q band) e1 b9 e4 b6 b7 c4 e9 b4 c1 (uf9 q bad) c8 b0 c5 b1 (uer q fee pos) b5 (ubz q pos) c0 e5 b2 b3 d9 d0 c7 e2 f4 e7
  .exact uBqs (z:=q) (uCEm q band) (uAvb q band) e3 (BF9048 q band) e1 b8 b9 b6 b7 c4 b4 (uf9 q bad) c8 b0 c5 b1 (ues q fee neg) b5 c0 b2 c2 b3 d9 d0 c7 f8 d7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqt (z:=q) d6 (atom34 q bad) b8 b9 b6 b4 c1 b0 d3 b1 c6 (uer q fee pos) b5 (ubz q pos) d5 b2 c2 b3 c9 d1 d2
  .exact uBqu (z:=q) d6 (atom34 q bad) b8 b9 b6 b7 c4 b4 c1 b0 d3 b1 c6 (ues q fee neg) b5 c0 b2 c2 b3 c9 d1 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqv (z:=q) (payR1400003 q gate.short63) (payR1648250 q _s) (payR1648580 q _s) (payR950017 q gate.ex78x17) e1 d4 b8 b9 e4 b6 b7 c4 e9 b4 c1 (ugA q bad) b0 c5 b1 (uer q fee pos) b5 (ubz q pos) c0 e5 b2 b3 d0 c7 c3 d1 f5 g2 e7
  .exact uBqw (z:=q) (payR1400003 q gate.short63) (payR1648250 q _s) e1 d4 b8 b9 b6 b7 c4 b4 (ugA q bad) c8 b0 c5 b1 (ues q fee neg) b5 c0 b2 c2 b3 d0 c7 c3 d1 f6 d7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBqy (z:=q) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) (guard77x9640 q gate.nqFour76) _g e8 b7 d4 c3 c8 c2 e2 _g0 d6 b8 b9 b6 b4 c1 (ugL q bad) b0 c5 b1 (uer q fee pos) b5 (ubz q pos) d5 b2 d8 b3 d9 d0 c7 e0
  .exact uBqz (z:=q) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) d2 (uAvb q band) d7 e8 d4 c2 c3 e2 _g0 d6 b8 b9 b6 b7 c4 b4 (ugL q bad) c8 b0 c5 b1 (ues q fee neg) b5 c0 b2 d8 b3 d9 d0 c7 e0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBq0 (z:=q) _g d6 b8 b9 b6 b4 c1 (ugK q bad) b0 d3 b1 c6 (uer q fee pos) b5 (ubz q pos) d5 b2 c2 b3 c9 d1 d2
  .exact uBq1 (z:=q) _g d6 b8 b9 b6 b7 c4 b4 c1 (ugK q bad) b0 d3 b1 c6 (ues q fee neg) b5 c0 b2 c2 b3 c9 d1 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBq2 (z:=q) (payR1648250 q _s) (payR950001 q gate.ex78x1) e8 d6 b8 b9 b6 b4 c1 (ugJ q bad) b0 d3 b1 c6 (uer q fee pos) b5 (ubz q pos) d5 b2 c2 b3 c9 d1 d2
  .exact uBq3 (z:=q) (payR1648250 q _s) (payR950001 q gate.ex78x1) e8 d6 b8 b9 b6 b7 c4 b4 c1 (ugJ q bad) b0 d3 b1 c6 (ues q fee neg) b5 c0 b2 c2 b3 c9 d1 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBq4 (z:=q) (payR1648250 q _s) b8 c8 e3 (BF9003 q geo.tr.2) (BF9028 q band) (BF9044 q band) (BF9039 q band) (BF9020 q band) e1 d4 b9 e4 b6 b7 c4 e9 b4 c1 (ugC q bad) b0 c5 d3 b1 (uer q fee pos) b5 (ubz q pos) c0 e5 d5 b2 b3 d0 c7 c3 d1 f5 f4 e7
  .exact uBq5 (z:=q) (payR1648250 q _s) e3 (BF9028 q band) (BF9048 q band) (BF9038 q band) (BF9044 q band) (BF9058 q band) e1 d4 b8 b9 b6 b7 c4 b4 (ugC q bad) c8 b0 c5 d3 b1 (ues q fee neg) b5 c0 b2 c2 b3 d0 c7 c3 d1 f9 d7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBq6 (z:=q) d4 c6 f2 d6 b6 b7 c4 b4 c1 (ugE q bad) b0 b1 (uer q fee pos) b5 (ubz q pos) c0 b2 d8 b3 c9 c7 c3 d1 e0 d2
  .exact uBq7 (z:=q) c5 c6 e8 d6 d4 b7 f0 b4 (ugE q bad) c8 b0 b1 (ues q fee neg) b5 c0 f1 b2 d8 b3 c7 c3 e0 d2 f2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuJ (z:=q) g0 f3 d4 b6 b7 c4 b4 c1 (ugB q bad) b0 c5 b1 (uer q fee pos) (ubz q pos) c0 b2 e6 b3 c9 c7 c3
  .exact uBuK (z:=q) g0 f3 d4 b7 f0 b4 (ugB q bad) g1 c8 b0 b1 (ues q fee neg) c0 f1 b2 e6 b3 c9 c7 c3 d2
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBq9 (z:=q) (payR1400022 q gate.shortK9) (atom9 q gate.crossPlus73) e4 e5 (ujf q b.p13) e6 c3 (atom4823 q badx6) (atom4824 q bad75) (u2A q geo.tr.1) c5 b7 c8 f6 (BF9018 q band) d4 (LF5227 q _s0) (uhRWide q b.n3 badx6) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e3 e1 b8 b9 b6 b4 c1 (ulDWide q b.n3 badx23) b0 d3 b1 c6 (uer q fee pos) b5 (ubz q pos) d5 b2 b3 d9 d0 f7
  .exact uBrA (z:=q) (atom4823 q badx6) (atom4824 q bad75) c5 e2 (BF9018 q band) b4 d4 (LF5227 q _s0) (uhRWide q b.n3 badx6) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e3 e1 b8 b9 b6 b7 (ulDWide q b.n3 badx23) c8 b0 d3 b1 c6 (ues q fee neg) b5 d5 b2 c2 b3 d9 d0 f7
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBrB (z:=q) d4 c6 (by change q.dt<=0;norm_num[q]) d6 b6 b7 c4 b4 c1 (ugj q badL) b0 b1 (uer q fee pos) b5 (ubz q pos) c0 b2 d8 b3 c9 d0 c7 c3 e0 d2
  .exact uBrC (z:=q) c6 c2 d0 (by change q.dt<=0;norm_num[q]) d6 b7 f0 b4 (umf q badR) (ugj q badL) c8 b0 b1 (ues q fee neg) b5 c0 f1 b2 d8 b3 c9 c7 c3 e0 d2 f2
theorem uCYt {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have h7:=atom11 q gate.crossFour73
 have d5:=atom19 q gate.short41b
 have e3:=atom28 q fine128
 have b0:=udf q b.p15
 have c4:=ue8 q r.r3
 have b4:=udr q b.p10
 have e7:=ug9 q b.p12
 have c5:=ud8 q r.r0
 have c6:=uen q r.r4
 have e1:=ueo q b.p11
 have d6:=ueR q b.p17
 have b5:=ueE q r.r6
 have g6:=uk5 q r.r7
 have b6:=umS q cut
 have d1:=uoQ q mn
 have b7:=uej q band.cc
 have b1:=udW q r.dn
 have e4:=ujr q hoff
 have e5:=uf5 q r.tn
 have f1:=ugu q r.ht
 have c7:=udy q r.un
 have f3:=ujs q r.ixn
 have g7:=ufd q r.ha
 have b8:=ueb q band.cap
 have g8:=ufe q r.sn
 have b2:=udX q b.p9
 have b9:=udY q b.p16
 have g9:=uiN q b.p16
 have c1:=ud3 q b.p8
 have h0:=ujf q b.p13
 have b3:=ueI q band.xx
 have c0:=ueC q b.p14
 have e6:=ug5 q rfl
 have d2:=udh q b.n0
 have c2:=ueh q b.n1
 have c3:=udt q b.n3
 have c8:=give6 q prices
 have d4:=give9 q prices
 have d3:=give28 q prices
 have c9:=uAff q prices
 have d9:=uAxB q prices
 have e0:=uAxt q prices
 have f6:=uAyl q prices
 have d0:=uAgX q prices
 have h3:=uml q geo.tr.1
 have h4:=u0O q band
 have h6:=uyj q geo.tr.1
 have f7:=uAvQ q geo.tr.2
 have f8:=uAeq q band
 have f9:=uAvU q band
 have g0:=uCFQ q band
 have g1:=uCFR q band
 have g2:=uCFS q band
 have g3:=uCFT q band
 have g4:=uCFU q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByJ (z:=q) (payR950013 q gate.ex78x13) c3 b4 c1 b7 c0 (BF9028 q band) _g b0 c4 c5 c6 b5 b6 d1 (ugDOld77 q mv.tn bad) b1 f1 c7 b8 (uer q fee pos) b2 (ubz q pos) b9 b3 d2 c2 c8 d4 f6
  .exact uByK (z:=q) (payR1022440 q prices) (payR950013 q gate.ex78x13) (guard77x9640 q gate.nqFour76) d6 b6 c3 (BF9028 q band) _g b0 c4 c5 c6 b5 (ugDOld77 q mv.tn bad) b7 b1 f1 c7 g7 b8 g8 (ues q fee neg) b2 b9 b3 c0 d2 c2 c8 d4 f6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByL (z:=q) d5 b0 b4 e1 d6 b6 d1 (ugb q bad) b1 e5 c7 b8 (uer q fee pos) b2 c1 b3 c2 c3 c8 d3
  .exact uByM (z:=q) d5 b0 b4 e1 d6 b5 (ugb q bad) b7 b1 e4 f3 b8 (ues q fee neg) b2 b9 b3 c0 e6 c2 c3 d3
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uByN (z:=q) (LF6229 q prices) (LF6119 q prices) (BF9044 q band) (LF5134 q prices) (LF5135 q prices) d5 e3 b0 b4 e7 e1 d6 b6 d1 b7 b1 e4 e5 c7 (uer q fee pos) b2 (ubz q pos) g9 c1 h0 b3 c0 e6 d2 c2 c3 c8 d4 d3 c9 d9 e0 d0 f9 g0 g1 h4 h3 f7 (uhm q ⟨ht,bad⟩)
  .exact uByO (z:=q) (LF6229 q prices) (LF6253 q prices) (LF6119 q prices) (LF6254 q prices) (uiy q b.r0) (LF5134 q prices) (LF5135 q prices) (BF8034 q band) d5 e3 b0 b4 e7 e1 d6 b5 g6 b6 b7 b1 e4 e5 c7 f3 (ues q fee neg) b2 b9 b3 c0 e6 d2 c2 c3 c8 d4 d3 c9 d9 e0 d0 g2 g3 g4 f8 h6 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have e2:=atom17 q failB
   have e3:=atom28 q fine128
   have b0:=udf q b.p15
   have c4:=ue8 q r.r3
   have b4:=udr q b.p10
   have c5:=ud8 q r.r0
   have c6:=uen q r.r4
   have b5:=ueE q r.r6
   have b6:=umS q cut
   have d1:=uoQ q mn
   have d7:=uft q boost0
   have b7:=uej q band.cc
   have b1:=udW q r.dn
   have e8:=uiY q bound
   have e9:=uid q gm
   have f4:=ug3 q jn
   have b8:=ueb q band.cap
   have d8:=uge q lm
   have b2:=udX q b.p9
   have b9:=udY q b.p16
   have c1:=ud3 q b.p8
   have b3:=ueI q band.xx
   have c0:=ueC q b.p14
   have c2:=ueh q b.n1
   have c3:=udt q b.n3
   have c8:=give6 q prices
   have d4:=give9 q prices
   have c9:=uAff q prices
   have d9:=uAxB q prices
   have e0:=uAxt q prices
   have d0:=uAgX q prices
   have h5:=uAvi q band
   have g5:=uCFV q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uByP (z:=q) (payR1005720 q prices) (payR1500019 q failB) (payR1605690 q prices) (uz4 q r.r5) (uk5 q r.r7) (atom4817 q failB) (usA q geo.tr.2) (u2A q geo.tr.1) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (LF6119 q prices) (LF6120 q prices) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (ufd q r.ha) (ufe q r.sn) (uf5 q r.tn) c0 (LF6254 q prices) (uml q geo.tr.1) (u0O q band) (BF9044 q band) (BF9049 q band) (BF9020 q band) (udh q b.n0) (LF5134 q prices) (uCFS q band) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) e2 e3 b0 c4 b4 c5 c6 b5 b6 d1 d7 b7 b1 e8 e9 f4 b8 d8 (uer q fee pos) b2 (ubz q pos) b9 c1 b3 c2 c3 c8 c9 d9 e0 d0 g5
   .exact uByQ (z:=q) (payR1005720 q prices) (payR1500019 q failB) (payR1605690 q prices) (give28 q prices) (boost77x20832 q prices) (uAvb q band) (uAet q band) (BF8037 q band) (BF8048 q band) (LF6119 q prices) (atom4817 q failB) (LF6120 q prices) (ueR q b.p17) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (uf5 q r.tn) (u0O q band) (BF9039 q band) (udh q b.n0) (LF5134 q prices) (uAvU q band) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) e2 e3 b0 c4 b4 c5 c6 b5 b6 d7 b7 b1 e8 e9 f4 b8 d8 (ues q fee neg) b2 b9 c1 b3 c0 c2 c3 c8 d4 c9 d9 e0 d0 h5
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have e2:=atom17 q failB
   have d5:=atom19 q gate.short41b
   have b0:=udf q b.p15
   have c4:=ue8 q r.r3
   have b4:=udr q b.p10
   have c5:=ud8 q r.r0
   have c6:=uen q r.r4
   have b5:=ueE q r.r6
   have b6:=umS q cut
   have d1:=uoQ q mn
   have d7:=uft q boost0
   have b7:=uej q band.cc
   have b1:=udW q r.dn
   have f0:=ulq q jt
   have c7:=udy q r.un
   have f2:=uiE q gn
   have b8:=ueb q band.cap
   have d8:=uge q lm
   have b2:=udX q b.p9
   have b9:=udY q b.p16
   have c1:=ud3 q b.p8
   have b3:=ueI q band.xx
   have c0:=ueC q b.p14
   have d2:=udh q b.n0
   have d3:=give28 q prices
   have c9:=uAff q prices
   have f5:=uAwr q prices
   have d0:=uAgX q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uByR (z:=q) c4 (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) e2 d5 b0 b4 c5 c6 b5 b6 d1 (ugM q bad) d7 b1 f0 c7 f2 b8 d8 (uer q fee pos) b2 b9 c1 b3 d2 d3 c9 f5 d0
   .exact uByS (z:=q) (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) e2 d5 b0 c4 c5 c6 b5 (ugM q bad) d7 b7 b1 f0 c7 f2 b8 d8 (ues q fee neg) b2 b9 c1 b3 c0 d2 d3 c9 f5 d0
theorem stp16 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom11 q gate.crossFour73
 have _g0:=atom10 q gate.crossFour68
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have e9:=atom11 q gate.crossFour73
 have d8:=atom12 q gate.cross3
 have d5:=atom13 q gate.crossEven73
 have d4:=atom19 q gate.short41b
 have e2:=atom20 q gate.wr72
 have c0:=udf q b.p15
 have c1:=udr q b.p10
 have e6:=ug9 q b.p12
 have b0:=ueo q b.p11
 have e7:=uwd q b.r2
 have b1:=ueR q b.p17
 have c4:=up9 q cut
 have d7:=uuD q mn
 have c5:=uiy q b.r0
 have e3:=uoP q b.r1
 have d9:=uiz q b.r3
 have e4:=give2 q (by simpa only [q,shift76] using spprices)
 have c2:=uej q band.cc
 have b2:=udW q (le_refl 0)
 have b3:=uf5 q (le_refl 0)
 have b4:=udy q (le_refl 0)
 have b5:=ueb q band.cap
 have b6:=udX q b.p9
 have c6:=udY q b.p16
 have d3:=ud3 q b.p8
 have e8:=ujf q b.p13
 have e0:=uhS q b.p13
 have b7:=ueI q band.xx
 have d1:=ueC q b.p14
 have e1:=uqA q b.hz
 have b8:=udh q b.n0
 have c8:=ueh q b.n1
 have c7:=udt q b.n3
 have c9:=uAfg q _s
 have b9:=uATr q _s
 have d0:=uATs q _s
 have c3:=uAUD q _s
 have e5:=uqG q geo.tr.1
 have d2:=uyi q band
 have d6:=uCFW q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByT (z:=q) d6 a8 d4 c0 c1 b0 b1 c4 (ugS q bad) c2 b2 b3 b4 b5 (uer q fee pos) b6 (ubz q pos) d3 b7 b8 c7 c9 b9 d0 c3 d2
  .exact uByU (z:=q) (payR1648930 q _s) (payR950015 q gate.ex78x15) d6 a8 d4 c0 c1 b0 b1 c5 (ugS q bad) c2 b2 b3 b4 b5 (ues q fee neg) b6 c6 b7 d1 b8 c7 c9 b9 d0 c3 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByV (z:=q) a9 e2 c0 c1 b0 b1 c4 (uf9 q bad) c2 b2 b3 b4 b5 (uer q fee pos) b6 d3 b7 b8 c8 b9 c3
  .exact uByW (z:=q) (payR1400003 q gate.short63) (payR1649400 q _s) (payR950017 q gate.ex78x17) a9 e2 c0 c1 b0 b1 c5 (uf9 q bad) c2 b2 b3 b4 b5 (ues q fee neg) b6 c6 b7 d1 b8 c8 b9 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByX (z:=q) d5 (atom34 q bad) c0 c1 b0 b1 c4 c2 b2 b3 b4 b5 (uer q fee pos) b6 d3 b7 b8 c8 c7 b9 c3
  .exact uByY (z:=q) d5 (atom34 q bad) c0 c1 b0 b1 c5 c2 b2 b3 b4 b5 (ues q fee neg) b6 c6 b7 d1 b8 c8 c7 b9 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByZ (z:=q) a8 d4 c0 c1 b0 b1 c4 (ugA q bad) c2 b2 b3 b4 b5 (uer q fee pos) b6 (ubz q pos) d3 b7 b8 c7 c9 b9 d0 c3 d2
  .exact uBya (z:=q) (payR1648930 q _s) (payR950015 q gate.ex78x15) a8 d4 c0 c1 b0 b1 c5 (ugA q bad) c2 b2 b3 b4 b5 (ues q fee neg) b6 c6 b7 d1 b8 c7 c9 b9 d0 c3 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByb (z:=q) a9 _g c0 c1 b0 b1 c4 (ugL q bad) c2 b2 b3 b4 b5 (uer q fee pos) b6 d3 b7 b8 c8 b9 c3
  .exact uByc (z:=q) a9 _g c0 c1 b0 b1 c5 (ugL q bad) c2 b2 b3 b4 b5 (ues q fee neg) b6 c6 b7 d1 b8 c8 b9 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByd (z:=q) d5 c0 c1 b0 b1 c4 (ugK q bad) c2 b2 b3 b4 b5 (uer q fee pos) b6 d3 b7 b8 c8 c7 b9 c3
  .exact uBye (z:=q) d5 c0 c1 b0 b1 c5 (ugK q bad) c2 b2 b3 b4 b5 (ues q fee neg) b6 c6 b7 d1 b8 c8 c7 b9 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByf (z:=q) d8 d5 c0 c1 b0 b1 c4 (ugJ q bad) c2 b2 b3 b4 b5 (uer q fee pos) b6 d3 b7 b8 c7 b9 c3
  .exact uByg (z:=q) d8 d5 c0 c1 b0 b1 c5 (ugJ q bad) c2 b2 b3 b4 b5 (ues q fee neg) b6 c6 b7 d1 b8 c7 b9 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByh (z:=q) (uuD q mn) (uiN q b.p16) (ud3 q b.p8) (payR4891000 q _s) (payR4891100 q _s) (payR4891200 q _s) e1 (BF9634 q band) a8 d4 c0 c1 e6 b0 b1 c4 c5 e3 (ugC q bad) c2 b2 b3 b4 b5 (uer q fee pos) b6 (ubz q pos) c6 e8 b7 b8 c7 c9 b9 d0 d6 d2 e5
  .exact uByi (z:=q) (payR1648930 q _s) (payR4891000 q _s) (payR4891100 q _s) (payR4891200 q _s) (payR950015 q gate.ex78x15) e1 (BF9634 q band) a8 d4 c0 c1 b0 b1 c4 c5 (ugC q bad) c2 b2 b3 b4 b5 (ues q fee neg) b6 c6 b7 d1 b8 c7 c9 b9 d0 d6 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByj (z:=q) _g0 d0 _g d8 b0 b1 c4 d7 c5 (ugE q bad) b2 b3 b4 b5 (uer q fee pos) b6 (ubz q pos) c6 b7 b8 c9 b9 c3
  .exact uByk (z:=q) _g0 d0 _g d8 b0 b1 c4 c5 d9 (ugE q bad) c2 b2 b3 b4 b5 (ues q fee neg) b6 c6 e0 b7 b8 c9 b9 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByl (z:=q) c2 b5 b6 d3 (by change ((-318958000)+(1000*q.x1+(2600*q.x4+(1300*q.x5+(-1197)*q.x6))))<=0;dsimp only [q];linarith only [b.short39]) (by change ((-294240000000)+(1000000*q.x1+((-78860)*q.x27+(2409906*q.x4+(1204858*q.x5+(-1123419)*q.x6)))))<0;dsimp only [q];linarith only [gate.cross13]) e1 d0 (BF9053 q band) a8 d4 c0 c1 b0 b1 c4 d7 c5 (ugB q bad) b2 b3 b4 (uer q fee pos) (ubz q pos) c6 b7 b8 c7 c9 b9 c3
  .exact uBym (z:=q) c0 c1 b1 c5 c2 b5 b6 d1 d0 (by change ((-318958000)+(1000*q.x1+(2600*q.x4+(1300*q.x5+(-1197)*q.x6))))<=0;dsimp only [q];linarith only [b.short39]) (by change ((-294240000000)+(1000000*q.x1+((-78860)*q.x27+(2409906*q.x4+(1204858*q.x5+(-1123419)*q.x6)))))<0;dsimp only [q];linarith only [gate.cross13]) (BF9053 q band) a8 d4 b0 e7 c4 d7 e3 d9 (ugB q bad) b2 b3 b4 (ues q fee neg) c6 e0 b7 e1 b8 c7 c9 b9 c3
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uByn (z:=q) (payR1400022 q gate.shortK9) (payR1650440 q _s) d4 c9 b9 a8 c4 d2 a9 e2 c0 c1 b0 b1 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) e4 c2 b2 b3 b4 b5 (uer q fee pos) b6 (ubz q pos) d3 b7 b8 c8 c3
  .exact uByo (z:=q) (payR1400022 q gate.shortK9) (payR1650440 q _s) b1 d4 c9 b9 a8 d2 a9 e2 c0 c1 b0 c5 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) e4 c2 b2 b3 b4 b5 (ues q fee neg) b6 c6 d3 b7 d1 b8 c8 c3
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uByp (z:=q) a8 d5 d9 e0 c8 d0 (uAvV q band) d8 c0 c1 b0 b1 c4 d7 c5 (umf q badR) (ugj q badL) b2 b3 b4 b5 (uer q fee pos) b6 c6 b7 b8 c7 b9 c3
  .exact uByq (z:=q) a8 d5 c0 c1 c2 d1 c8 d0 (uAvV q band) d8 b0 b1 c4 d7 c5 d9 (umf q badR) (ugj q badL) b2 b3 b4 b5 (ues q fee neg) b6 c6 e0 b7 b8 c7 b9 c3
theorem movp16 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g4:=atom11 q gate.crossFour73
 have _g5:=atom12 q gate.cross3
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have f9:=atom11 q gate.crossFour73
 have d6:=atom19 q gate.short41b
 have e8:=atom43 q fit.area
 have b0:=udf q b.p15
 have e9:=ue8 q r.r3
 have c0:=udr q b.p10
 have c5:=ud8 q r.r0
 have d7:=uen q r.r4
 have c8:=ueo q b.p11
 have c1:=ueR q b.p17
 have c2:=up9 q cut
 have g0:=uuD q mn
 have c3:=ueE q r.r6
 have c6:=unh q r.bn
 have b1:=uej q band.cc
 have b2:=udW q r.dn
 have c9:=ujr q hoff
 have d0:=uf5 q r.tn
 have f2:=ugu q r.ht
 have b3:=udy q r.un
 have e4:=ujs q r.ixn
 have f3:=ufd q r.ha
 have b4:=ueb q band.cap
 have f5:=ufe q r.sn
 have b5:=udX q b.p9
 have c4:=udY q b.p16
 have c7:=ud3 q b.p8
 have b6:=ueI q band.xx
 have d9:=ueC q b.p14
 have d1:=ug5 q rfl
 have f6:=uqA q b.hz
 have e6:=udh q b.n0
 have d4:=ueh q b.n1
 have b7:=udt q b.n3
 have d2:=uAfg q prices
 have e0:=uAxA q prices
 have e1:=uAxF q prices
 have b8:=uATr q prices
 have d3:=uATs q prices
 have e2:=uAyb q prices
 have b9:=uAUD q prices
 have d5:=uyi q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByr (z:=q) _g4 b0 e9 c5 d7 c2 c3 (ugDOld77 q mv.tn bad) b1 b2 f2 b3 f3 b4 f5 (uer q fee pos) b5 c4 b6 e6 d4 b7 b8 b9
  .exact uBys (z:=q) _g4 b0 e9 c5 d7 c3 (ugDOld77 q mv.tn bad) b1 b2 f2 b3 f3 b4 f5 (ues q fee neg) b5 c4 b6 d9 e6 d4 b7 b8 b9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uByt (z:=q) d0 b8 a8 d6 b0 c0 c8 c1 c2 (ugb q bad) b1 b2 c9 b3 b4 (uer q fee pos) b5 c7 b6 d1 d4 b7 d2 b9
  .exact uByu (z:=q) (uiy q b.r0) (u1h q b.cor) d0 b8 a8 d6 b0 c0 c8 c1 c3 (ugb q bad) b1 b2 c9 b3 e4 b4 (ues q fee neg) b5 c4 b6 d9 d1 d4 b7 d2 b9
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uByv (z:=q) f9 _g5 d4 (LF6165 q prices) a8 d6 e8 b0 c0 c8 c1 c2 g0 c6 b1 b2 c9 d0 b3 b4 (uer q fee pos) b5 (ubz q pos) c7 b6 d1 f6 b7 d2 e0 e1 b8 d3 e2 b9 d5 (uhm q ⟨ht,bad⟩)
  .exact uByw (z:=q) f9 _g5 (uiy q b.r0) d4 (LF6165 q prices) a8 d6 e8 b0 c0 c8 c1 c2 c3 c6 b1 b2 c9 d0 b3 e4 b4 (ues q fee neg) b5 c4 b6 d9 d1 f6 b7 d2 e0 e1 b8 d3 e2 b9 d5 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g0:=atom11 q gate.crossFour73
   have _g1:=atom9 q gate.crossPlus73
   have _g2:=atom19 q gate.short41b
   have _g3:=atom8 q gate.cross15
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have f8:=atom10 q gate.crossFour68
   have e7:=atom17 q failB
   have b0:=udf q b.p15
   have c0:=udr q b.p10
   have c5:=ud8 q r.r0
   have d7:=uen q r.r4
   have c1:=ueR q b.p17
   have c2:=up9 q cut
   have c3:=ueE q r.r6
   have c6:=unh q r.bn
   have d8:=uft q boost0
   have b1:=uej q band.cc
   have b2:=udW q r.dn
   have f0:=uiY q bound
   have g1:=uid q gm
   have b3:=udy q r.un
   have e3:=uiE q gn
   have f4:=ug3 q jn
   have b4:=ueb q band.cap
   have e5:=uge q lm
   have b5:=udX q b.p9
   have c4:=udY q b.p16
   have c7:=ud3 q b.p8
   have b6:=ueI q band.xx
   have e6:=udh q b.n0
   have b7:=udt q b.n3
   have e0:=uAxA q prices
   have e1:=uAxF q prices
   have b8:=uATr q prices
   have d3:=uATs q prices
   have e2:=uAyb q prices
   have b9:=uAUD q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uByx (z:=q) (payR701696 q prices) (payR950015 q gate.ex78x15) _g0 _g1 (LF6165 q prices) (ueo q b.p11) c1 _g2 b1 (ujr q hoff) (ug5 q rfl) _g3 (uAfg q prices) b8 b9 (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (atom0 q bad5) (ue8 q r.r3) (uuD q (by have v75:=band.mn;norm_num at v75;exact v75)) f0 (uf5 q r.tn) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (LF5136 q prices) (LF5137 q prices) (BF8035 q band) (atom5 q bad0) f8 e7 b0 c0 c5 d7 c2 c3 c6 d8 b2 b3 e3 f4 b4 e5 (uer q fee pos) b5 (ubz q pos) c4 c7 b6 b7 e0 e1 d3 e2
   .exact uByy (z:=q) (payR1400011 q gate.nqFour76) (payR701696 q prices) (payR950016 q gate.ex78x16) (ueo q b.p11) (uiy q b.r0) (uqA q b.hz) (uAvV q band) _g0 _g1 (LF6165 q prices) (uf5 q r.tn) (ue8 q r.r3) d7 _g2 (ujr q hoff) b3 (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (ueC q b.p14) (ug5 q rfl) _g3 (uAfg q prices) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) c6 (ueh q b.n1) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (atom0 q bad5) c2 (LF5136 q prices) (LF5137 q prices) (BF8035 q band) (atom4 q bad2) (atom5 q bad0) f8 e7 b0 c0 c5 c1 c3 d8 b1 b2 f0 g1 f4 b4 (ues q fee neg) b5 c4 c7 b6 e6 b7 e0 e1 b8 e2 b9
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=guard77x9640 q gate.nqFour76
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a8:=atom8 q gate.cross15
   have e7:=atom17 q failB
   have d6:=atom19 q gate.short41b
   have e8:=atom43 q fit.area
   have b0:=udf q b.p15
   have c0:=udr q b.p10
   have c5:=ud8 q r.r0
   have c8:=ueo q b.p11
   have c1:=ueR q b.p17
   have c2:=up9 q cut
   have c3:=ueE q r.r6
   have c6:=unh q r.bn
   have d8:=uft q boost0
   have b1:=uej q band.cc
   have b2:=udW q r.dn
   have c9:=ujr q hoff
   have d0:=uf5 q r.tn
   have f1:=ulq q jt
   have b3:=udy q r.un
   have e3:=uiE q gn
   have e4:=ujs q r.ixn
   have b4:=ueb q band.cap
   have e5:=uge q lm
   have b5:=udX q b.p9
   have c4:=udY q b.p16
   have c7:=ud3 q b.p8
   have b6:=ueI q band.xx
   have d9:=ueC q b.p14
   have d1:=ug5 q rfl
   have b7:=udt q b.n3
   have d2:=uAfg q prices
   have b8:=uATr q prices
   have d3:=uATs q prices
   have b9:=uAUD q prices
   have d5:=uyi q band
   have f7:=uAvX q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uByz (z:=q) (payR1648930 q prices) (payR1649260 q prices) (payR950015 q gate.ex78x15) (LF6165 q prices) _g (uCFW q band) a8 e7 d6 e8 b0 c0 c5 c8 c1 c2 c3 (ugM q bad) c6 d8 b1 b2 c9 d0 f1 b3 e3 b4 e5 (uer q fee pos) b5 (ubz q pos) c4 c7 b6 d1 b7 d2 b8 d3 b9 f7
   .exact uBy0 (z:=q) (payR1649260 q prices) (LF6165 q prices) _g (uCFW q band) a8 e7 d6 e8 b0 c0 c5 c8 c1 c2 c3 (ugM q bad) c6 d8 b1 b2 c9 d0 f1 b3 e3 e4 b4 e5 (ues q fee neg) b5 c4 c7 b6 d9 d1 b7 d2 b8 d3 b9 d5
theorem uDgl {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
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
 have fine2048:=band.fine2048 (by decide)
 have e2:=atom10 q gate.crossFour68
 have e3:=atom11 q gate.crossFour73
 have d2:=atom13 q gate.crossEven73
 have d9:=atom18 q gate.short63
 have e0:=atom19 q gate.short41b
 have d4:=atom20 q gate.wr72
 have c2:=atom31 q fine2048
 have c0:=udf q b.p15
 have c1:=udr q b.p10
 have b7:=ueo q b.p11
 have c3:=ueR q b.p17
 have c7:=uiy q b.r0
 have d5:=uiz q b.r3
 have b0:=um5 q cut
 have b6:=unN q mn
 have d6:=ury q ri
 have e1:=uej q band.cc
 have b1:=udW q (le_refl 0)
 have d3:=uf5 q (le_refl 0)
 have d1:=ui6 q ht
 have b2:=udy q (le_refl 0)
 have b8:=udX q b.p9
 have c5:=udY q b.p16
 have c8:=ud3 q b.p8
 have d7:=uhS q b.p13
 have b3:=ueI q band.xx
 have b9:=ueC q b.p14
 have d8:=uqA q b.hz
 have b4:=udh q b.n0
 have c4:=ueh q b.n1
 have c6:=udt q b.n3
 have c9:=uAw2 q _s
 have d0:=uCLV q _s
 have b5:=uAUB q _s
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrD (z:=q) e0 c2 c0 c1 b7 b0 b6 (ugS q bad) b1 d3 b2 (uer q fee pos) b8 (ubz q pos) c8 b3 b9 b4 c6 b5
  .exact uBrE (z:=q) e0 c2 c0 c1 b7 c3 c7 b0 b6 (ugS q bad) b1 d3 b2 (ues q fee neg) b8 c5 b3 b9 b4 c6 b5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrF (z:=q) d4 c2 c0 c1 b7 b0 b6 (uf9 q bad) b1 b2 (uer q fee pos) b8 (ubz q pos) c8 b3 b9 b4 c4 c9 b5
  .exact uBrG (z:=q) d9 d1 d4 c2 c0 c1 b7 c3 c7 b0 b6 (uf9 q bad) b1 b2 (ues q fee neg) b8 c5 b3 b9 b4 c4 c9 b5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrH (z:=q) d2 c2 (atom34 q bad) c0 c1 b7 b0 b6 b1 d1 b2 (uer q fee pos) b8 (ubz q pos) c8 b3 b9 b4 c6 d0 b5
  .exact uBrI (z:=q) d2 c2 (atom34 q bad) c0 c1 b7 c3 c7 b0 b6 b1 d1 b2 (ues q fee neg) b8 c5 b3 b9 b4 c6 d0 b5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrK (z:=q) d9 c2 c0 c1 b7 b0 b6 (ugA q bad) b1 b2 (uer q fee pos) b8 (ubz q pos) c8 b3 b9 b4 c4 c9 b5
  .exact uBrL (z:=q) d9 c2 c0 c1 b7 c3 c7 b0 b6 (ugA q bad) b1 b2 (ues q fee neg) b8 c5 b3 b9 b4 c4 c9 b5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrM (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) _g d2 c2 c0 c1 b7 b0 b6 (ugL q bad) b1 b2 (uer q fee pos) b8 (ubz q pos) c8 b3 b9 b4 c4 c9 b5
  .exact uBrN (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) (atom12 q gate.cross3) _g d2 c2 c0 c1 b7 c3 c7 b0 b6 (ugL q bad) b1 b2 (ues q fee neg) b8 c5 b3 b9 b4 c4 c9 b5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrO (z:=q) d2 c2 c0 c1 b7 b0 b6 (ugK q bad) b1 d1 b2 (uer q fee pos) b8 (ubz q pos) c8 b3 b9 b4 c6 d0 b5
  .exact uBrP (z:=q) d2 c2 c0 c1 b7 c3 c7 b0 b6 (ugK q bad) b1 d1 b2 (ues q fee neg) b8 c5 b3 b9 b4 c6 d0 b5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrQ (z:=q) d2 c2 c0 c1 b7 b0 b6 (ugJ q bad) b1 d1 b2 (uer q fee pos) b8 (ubz q pos) c8 b3 b9 b4 c6 d0 b5
  .exact uBrR (z:=q) d2 c2 c0 c1 b7 c3 c7 b0 b6 (ugJ q bad) b1 d1 b2 (ues q fee neg) b8 c5 b3 b9 b4 c6 d0 b5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrS (z:=q) d4 c2 c0 c1 b7 b0 b6 (ugC q bad) b1 d3 b2 (uer q fee pos) b8 (ubz q pos) c8 b3 b9 b4 b5
  .exact uBrT (z:=q) d4 c2 c0 c1 b7 c3 c7 b0 b6 (ugC q bad) b1 d3 b2 (ues q fee neg) b8 c5 b3 b9 b4 b5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrV (z:=q) d2 c2 b7 c3 c7 b0 b6 (ugE q bad) d6 b1 b2 (uer q fee pos) b8 (ubz q pos) c5 b3 b9 b4 c4 d0 b5
  .exact uBrW (z:=q) d2 c2 b7 c3 c7 d5 b0 b6 (ugE q bad) d6 b1 b2 (ues q fee neg) b8 c5 d7 b3 b9 b4 c4 d0 b5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuL (z:=q) e2 e0 c2 b7 c3 c7 b0 b6 (ugB q bad) b1 b2 (uer q fee pos) (ubz q pos) c5 b3 d8 b4 c4 c6 c9 b5
  .exact uBuM (z:=q) e2 e0 c2 c3 d5 b0 (ugB q bad) d6 e1 b1 b2 (ues q fee neg) c5 d7 b3 d8 b4 c4 c6 c9 b5
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBrX (z:=q) (payR1400022 q gate.shortK9) d9 (atom4824 q bad75) (LF5228 q (by simpa only [q,mul_zero,add_zero] using spprices)) (usA q geo.tr.2) (u2A q geo.tr.1) (ug9 q b.p12) c3 d8 (atom9 q gate.crossPlus73) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (BF9002 q geo.tr.1) d3 b5 (BF8013 q band) d4 c2 c0 c1 b7 b0 b6 (uhRWide q b.n3 badx6) b1 d1 b2 (uer q fee pos) b8 (ubz q pos) c8 b3 b9 b4 c4 c9
  .exact uBrY (z:=q) (atom4822 q badx23) (atom4824 q bad75) e1 b5 (ulDWide q b.n3 badx23) (LF5228 q (by simpa only [q,shift76] using spprices)) d4 c2 c0 c1 b7 c3 b0 b6 (uhRWide q b.n3 badx6) b1 d1 b2 (ues q fee neg) b8 c8 b3 b9 b4 c4 c9
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBrZ (z:=q) d2 c2 b7 c3 b0 b6 (ugj q badL) b1 b2 (uer q fee pos) b8 (ubz q pos) c8 b3 b9 b4 c4 c6 d0 b5
  .exact uBra (z:=q) d2 c2 c3 d5 b0 b6 (umf q badR) (ugj q badL) b1 b2 (ues q fee neg) b8 c5 d7 b3 b9 b4 c4 c6 d0 b5
theorem uCYu {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f3:=atom11 q gate.crossFour73
 have e2:=atom19 q gate.short41b
 have c1:=atom31 q fine2048
 have b0:=udf q b.p15
 have c2:=ue8 q r.r3
 have b9:=udr q b.p10
 have c4:=ud8 q r.r0
 have c5:=uen q r.r4
 have d4:=ueo q b.p11
 have d7:=ueR q b.p17
 have c6:=ueE q r.r6
 have b1:=um5 q cut
 have b2:=unN q mn
 have b3:=udW q r.dn
 have d8:=ujr q hoff
 have d5:=uf5 q r.tn
 have e6:=ugu q r.ht
 have c7:=udy q r.un
 have e8:=ujs q r.ixn
 have d9:=ufd q r.ha
 have e0:=ufe q r.sn
 have b4:=udX q b.p9
 have c8:=udY q b.p16
 have c9:=ud3 q b.p8
 have b5:=ueI q band.xx
 have b6:=ueC q b.p14
 have e1:=ug5 q rfl
 have b8:=udh q b.n0
 have c0:=ueh q b.n1
 have d0:=udt q b.n3
 have f0:=uAw2 q prices
 have d3:=uAx3 q prices
 have c3:=uAgh q prices
 have b7:=uAUB q prices
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBy1 (z:=q) (payR700505 q prices) _g c1 b0 c2 c4 c5 b1 b2 (ugDOld77 q mv.tn bad) b3 e6 c7 (uer q fee pos) b4 (ubz q pos) c9 b5 b6 b8 c0 d0 b7
  .exact uBy2 (z:=q) (payR700505 q prices) (uej q band.cc) (BF8013 q band) _g c1 b0 c2 c4 c5 c6 b1 b2 (ugDOld77 q mv.tn bad) b3 e6 c7 d9 e0 (ues q fee neg) b4 c8 b5 b6 b8 c0 d0 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBy3 (z:=q) e2 c1 b0 b9 d4 d7 b1 b2 (ugb q bad) b3 d8 d5 (uer q fee pos) b4 c9 b5 b6 e1 c0 d0 b7
  .exact uBy4 (z:=q) e2 c1 b0 b9 d4 d7 c6 b1 b2 (ugb q bad) b3 d8 d5 e8 (ues q fee neg) b4 c8 b5 b6 e1 c0 d0 b7
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBy5 (z:=q) c1 b0 b9 d4 b1 b2 b3 d8 d5 c7 (uer q fee pos) b4 (ubz q pos) c9 b5 b6 e1 b8 c0 d0 f0 d3 c3 b7 (uhm q ⟨ht,bad⟩)
  .exact uBy6 (z:=q) c1 b0 b9 d4 d7 c6 b1 b2 b3 d5 c7 e8 (ues q fee neg) b4 c8 b5 b6 b8 c0 d0 f0 d3 c3 b7 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have d6:=atom17 q failB
   have c1:=atom31 q fine2048
   have b0:=udf q b.p15
   have c2:=ue8 q r.r3
   have b9:=udr q b.p10
   have c4:=ud8 q r.r0
   have c5:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=um5 q cut
   have b2:=unN q mn
   have d1:=uft q boost0
   have b3:=udW q r.dn
   have e3:=uiY q bound
   have e4:=uid q gm
   have e9:=ug3 q jn
   have d2:=uge q lm
   have b4:=udX q b.p9
   have c8:=udY q b.p16
   have c9:=ud3 q b.p8
   have b5:=ueI q band.xx
   have b6:=ueC q b.p14
   have b8:=udh q b.n0
   have c0:=ueh q b.n1
   have d3:=uAx3 q prices
   have c3:=uAgh q prices
   have b7:=uAUB q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBy7 (z:=q) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (atom6 q bad6) d6 c1 b0 c2 b9 c4 b1 b2 d1 b3 e3 e4 e9 d2 (uer q fee pos) b4 (ubz q pos) c9 b5 b6 b8 c0 d3 c3 b7
   .exact uBy8 (z:=q) (payR1500019 q failB) (uAw2 q prices) c9 (atom4817 q failB) (atom6 q bad6) d6 c1 b0 c2 b9 c4 c5 c6 b1 b2 d1 b3 e3 e4 e9 d2 (ues q fee neg) b4 c8 b5 b6 b8 c0 d3 c3 b7
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have d6:=atom17 q failB
   have e2:=atom19 q gate.short41b
   have f2:=atom20 q gate.wr72
   have c1:=atom31 q fine2048
   have f1:=atom43 q fit.area
   have b0:=udf q b.p15
   have c2:=ue8 q r.r3
   have b9:=udr q b.p10
   have c4:=ud8 q r.r0
   have c5:=uen q r.r4
   have c6:=ueE q r.r6
   have b1:=um5 q cut
   have b2:=unN q mn
   have d1:=uft q boost0
   have b3:=udW q r.dn
   have e5:=ulq q jt
   have c7:=udy q r.un
   have e7:=uiE q gn
   have d9:=ufd q r.ha
   have d2:=uge q lm
   have e0:=ufe q r.sn
   have b4:=udX q b.p9
   have c8:=udY q b.p16
   have b5:=ueI q band.xx
   have b6:=ueC q b.p14
   have b8:=udh q b.n0
   have c3:=uAgh q prices
   have b7:=uAUB q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBy9 (z:=q) d6 e2 c1 f1 b0 c2 b9 c5 b1 b2 (ugM q bad) d1 b3 e5 c7 e7 d2 (uer q fee pos) b4 (ubz q pos) b5 b6 b8 c3 b7
   .exact uBzA (z:=q) d6 f2 c1 f1 b0 c2 c4 c5 c6 b1 b2 (ugM q bad) d1 b3 e5 c7 e7 d9 d2 e0 (ues q fee neg) b4 c8 b5 b6 b8 c3 b7
end ProximityPrize.SubmissionBinaryLower.ucl
