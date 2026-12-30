import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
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
theorem uDff {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d -> 0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 16 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 16 d C S74 -> 0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using duo
 have _g:=BF9017 q gate.crossEven75
 have _g0:=atom11 q gate.crossFour73
 have _g1:=guard77x9642 q gate.cross22
 have _g2:=atom10 q gate.crossFour68
 have _g3:=atom18 q gate.short63
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have f2:=atom11 q gate.crossFour73
 have d9:=atom12 q gate.cross3
 have e0:=atom13 q gate.crossEven73
 have e1:=atom19 q gate.short41b
 have e6:=atom20 q gate.wr72
 have c5:=udf q b.p15
 have c6:=udr q b.p10
 have d6:=ug9 q b.p12
 have b0:=ueo q b.p11
 have e2:=uwd q b.r2
 have b1:=ueR q b.p17
 have b2:=up9 q cut
 have c4:=uuD q mn
 have b3:=uiy q b.r0
 have d7:=uoP q b.r1
 have e3:=uiz q b.r3
 have f1:=uAZn q b.s
 have d0:=uej q band.cc
 have b4:=udW q (le_refl 0)
 have b5:=uf5 q (le_refl 0)
 have d3:=ui6 q ht
 have b6:=udy q (le_refl 0)
 have b7:=ueb q band.cap
 have b8:=udX q b.p9
 have b9:=udY q b.p16
 have d8:=ud3 q b.p8
 have e7:=uhS q b.p13
 have c0:=ueI q band.xx
 have c8:=uuE q rfl
 have e4:=ug5 q rfl
 have c1:=udh q b.n0
 have d4:=ueh q b.n1
 have c9:=udt q b.n3
 have c2:=give5 q _s
 have c3:=give14 q _s
 have c7:=uCKJ q _s rfl (by norm_num [q])
 have e8:=uCK7 q (by simpa only [q,shift76] using spduo)
 have e5:=uCK8 q _s rfl
 have d5:=uCLB q _s rfl (by norm_num [q])
 have d1:=uAga q _s
 have e9:=uml q geo.tr.1
 have f0:=uqG q geo.tr.1
 have d2:=uyi q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB68 (z:=q) (BF9053 q band) (BF9634 q band) b5 (uCKI q _s) d0 (uqA q b.hz) b3 b9 (BF9011 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6013 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a8 e1 c5 c6 b0 b1 b2 c4 (ujJ q gFee pos) (ugS q bad) b4 d3 b6 b7 b8 d8 c0 e4 c1 c9 c2 c3 c7 e5 d1 d2
  .exact uB69 (z:=q) (payR950015 q gate.ex78x15) _g1 (BF9053 q band) (BF9634 q band) b5 (uCKI q _s) d0 (uqA q b.hz) d6 d7 e2 e3 e9 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9011 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6013 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a8 e1 c5 c6 b0 b1 b2 c4 b3 (ujK q gFee neg) (ugS q bad) b4 d3 b6 b7 b8 b9 c0 e4 c1 c9 c2 c3 c7 e5 d1 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB7A (z:=q) d6 e2 d7 c8 c7 (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (BF9053 q band) d8 (uCKI q _s) (by change q.dt<=0;norm_num[q]) _g3 d0 d2 a9 e6 c5 c6 b0 b1 b2 c4 b3 (ujJ q gFee pos) (uf9 q bad) b4 b5 b6 b7 b8 b9 c0 c1 d4 c2 c3
  .exact uB7B (z:=q) c8 c7 (BF9053 q band) c4 (uCKI q _s) (by change q.dt<=0;norm_num[q]) _g3 d2 a9 e6 c5 c6 b0 b1 b2 b3 (ujK q gFee neg) (uf9 q bad) d0 b4 b5 b6 b7 b8 b9 c0 c1 d4 c2 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB7C (z:=q) d3 c7 (uAvV q band) d9 b5 _g c3 e0 (atom34 q bad) c5 c6 b0 b1 b2 c4 b3 (ujJ q gFee pos) b4 b6 b7 b8 b9 c0 c8 c1 d4 c9 c2 d5 d1
  .exact uB7D (z:=q) d3 c7 (uAvV q band) d9 d0 b5 _g c3 e0 (atom34 q bad) c5 c6 b0 b1 b2 c4 b3 (ujK q gFee neg) b4 b6 b7 b8 b9 c0 c8 c1 d4 c9 c2 d5 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB7E (z:=q) e6 d6 d7 b5 (uqA q b.hz) c9 (uCKI q _s) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (BF9053 q band) a8 e1 c5 c6 b0 b1 b2 c4 b3 (ujJ q gFee pos) (ugA q bad) d0 b4 d3 b6 b7 b8 b9 d8 c0 c8 c1 c2 c3 c7 d1 d2
  .exact uB7F (z:=q) b5 c9 (uCKI q _s) (uCK9 q _s) _g1 (BF9053 q band) a8 e1 c5 c6 d6 b0 e2 b1 b2 c4 b3 d7 (ujK q gFee neg) (ugA q bad) d0 b4 d3 b6 b7 b8 b9 c0 c8 c1 c2 c3 c7 d1 d2 f0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB7G (z:=q) a9 _g0 c5 c6 b0 b1 b2 c4 b3 (ujJ q gFee pos) (ugL q bad) b4 b5 b6 b7 b8 b9 c0 c1 d4 c2 c3
  .exact uB7H (z:=q) a9 _g0 c5 c6 b0 b1 b2 b3 (ujK q gFee neg) (ugL q bad) d0 b4 b5 b6 b7 b8 b9 c0 c1 d4 c2 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB7I (z:=q) d3 c7 (uAvV q band) d9 _g b5 c3 e0 c5 c6 b0 b1 b2 c4 b3 (ujJ q gFee pos) (ugK q bad) b4 b6 b7 b8 b9 c0 c8 c1 d4 c9 c2 d5 d1
  .exact uB7J (z:=q) d3 c7 (uAvV q band) d9 _g d0 b5 c3 e0 c5 c6 b0 b1 b2 c4 b3 (ujK q gFee neg) (ugK q bad) b4 b6 b7 b8 b9 c0 c8 c1 d4 c9 c2 d5 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB7K (z:=q) d3 d4 c7 (uAvV q band) b5 c3 d9 e0 c5 c6 b0 b1 b2 c4 b3 (ujJ q gFee pos) (ugJ q bad) b4 b6 b7 b8 b9 c0 c8 c1 c9 c2 d5 d1
  .exact uB7L (z:=q) d3 d4 c7 (uAvV q band) d0 b5 c3 d9 e0 c5 c6 b0 b1 b2 c4 b3 (ujK q gFee neg) (ugJ q bad) b4 b6 b7 b8 b9 c0 c8 c1 c9 c2 d5 d1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB7M (z:=q) d0 (uqA q b.hz) (uAAn q geo.tr.2) (usA q geo.tr.2) (uCFW q band) (uAeu q geo.tr.1) (BF8004 q geo.tr.2) (BF9053 q band) (BF9634 q band) b5 (uCKI q _s) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6013 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a8 e1 c5 c6 d6 b0 e2 b1 b2 c4 b3 d7 e3 (ujJ q gFee pos) (ugC q bad) b4 d3 b6 b7 b8 b9 d8 c0 e4 c1 c9 c2 c3 c7 e5 d1 d2 e9
  .exact uB7N (z:=q) d6 e2 d7 d0 (uqA q b.hz) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFW q band) (BF8004 q geo.tr.2) (BF9053 q band) (BF9634 q band) b5 (uCKI q _s) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6013 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a8 e1 c5 c6 b0 b1 b2 c4 b3 (ujK q gFee neg) (ugC q bad) b4 d3 b6 b7 b8 b9 c0 e4 c1 c9 c2 c3 c7 e5 d1 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB7O (z:=q) c9 c3 d1 (uCKI q _s) d9 e0 b0 b1 b2 c4 b3 (ujJ q gFee pos) (ugE q bad) b4 b5 b6 b7 b8 (ubz q pos) b9 c0 c8 c1 c2 c7 d5
  .exact uB7P (z:=q) b0 c4 b3 c9 d1 (uCKI q _s) d9 e0 b1 b2 e3 (ujK q gFee neg) (ugE q bad) d0 b4 b5 b6 b7 b8 b9 e7 c0 c8 c1 c2 c3 c7 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBts (z:=q) (payR950015 q gate.ex78x15) d6 e2 e3 b5 (uiN q b.p16) c8 (uqA q b.hz) c9 c3 d1 (usA q geo.tr.2) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF9053 q band) b3 b8 b9 (uCKI q _s) (uCK9 q _s) a8 e1 c5 c6 b0 b1 b2 c4 (ujJ q gFee pos) (ugB q bad) b4 d3 b6 b7 (ubz q pos) d8 c0 e4 c1 c2 c7 e5
  .exact uBtt (z:=q) (payR950015 q gate.ex78x15) c5 c6 d0 b5 b8 (uqA q b.hz) c9 c3 (uCKI q _s) d1 (BF9053 q band) c8 (uCK9 q _s) a8 e1 b0 b1 b2 c4 b3 d7 e3 (ujK q gFee neg) (ugB q bad) b4 d3 b6 b7 b9 e7 c0 e4 c1 c2 c7 e5
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB7Q (z:=q) d6 e2 b3 d7 b9 (uiN q b.p16) c8 c7 (atom4823 q badx6) (guard77x9640 q gate.nqFour76) _g1 (usA q geo.tr.2) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF9053 q band) b1 e1 a8 (by change q.dt<=0;norm_num[q]) (uCKI q _s) (uhRWide q b.n3 badx6) _g0 d0 d2 a9 e6 c5 c6 b0 b2 c4 (ujJ q gFee pos) (ulDWide q b.n3 badx23) b4 b5 b6 b7 b8 (ubz q pos) d8 c0 c1 d4 c2 c3 e8
  .exact uB7R (z:=q) (payR1400022 q gate.shortK9) (payR950016 q gate.ex78x16) a9 (uqA q b.hz) (uCFW q band) (BF9053 q band) (BF9634 q band) b2 e1 c8 c3 c7 a8 (by change q.dt<=0;norm_num[q]) (uhRWide q b.n3 badx6) _g0 d8 d2 e6 c5 c6 b0 b1 c4 b3 (ujK q gFee neg) f1 (ulDWide q b.n3 badx23) d0 b4 b5 b6 b7 b8 b9 c0 c1 d4 c2 e8
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB7S (z:=q) _g2 c5 c6 b3 b9 c9 (by change q.dt<=0;norm_num[q]) (uCKI q _s) d4 e0 d2 d9 b0 b1 b2 c4 (ujJ q gFee pos) (umf q badR) (ugj q badL) b4 b5 b6 b7 b8 (ubz q pos) d8 c0 c8 c1 c2 c3 d5
  .exact uB7T (z:=q) _g2 c5 c6 c9 (by change q.dt<=0;norm_num[q]) (uCKI q _s) d0 d4 e0 d1 d2 d9 b0 b1 b2 c4 b3 e3 (ujK q gFee neg) (umf q badR) (ugj q badL) b4 b5 b6 b7 b8 b9 e7 c0 c8 c1 c2 c3 d5
theorem uCYS {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d -> 0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 16 d C S74 -> 0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 16 d C -> 0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g3:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have g5:=atom11 q gate.crossFour73
 have d2:=atom19 q gate.short41b
 have e8:=atom43 q fit.area
 have b7:=udf q b.p15
 have b8:=udr q b.p10
 have g2:=ug9 q b.p12
 have c7:=ud8 q r.r0
 have c8:=uen q r.r4
 have c5:=ueo q b.p11
 have b0:=ueR q b.p17
 have b1:=up9 q cut
 have b9:=uuD q mn
 have c0:=ueE q r.r6
 have g3:=uk5 q r.r7
 have f0:=uej q band.cc
 have b2:=udW q r.dn
 have f2:=ujr q hoff
 have e7:=uf5 q r.tn
 have e0:=ugu q r.ht
 have b6:=udy q r.un
 have d0:=ujs q r.ixn
 have e2:=ufd q r.ha
 have c6:=ueb q band.cap
 have e3:=ufe q r.sn
 have b3:=udX q b.p9
 have c1:=udY q b.p16
 have c9:=ud3 q b.p8
 have b4:=ueI q band.xx
 have f6:=ug5 q rfl
 have c2:=udh q b.n0
 have e4:=ueh q b.n1
 have b5:=udt q b.n3
 have c3:=give5 q duo
 have c4:=give14 q duo
 have f7:=uCKI q duo
 have d7:=uAw7 q duo
 have f8:=uCK9 q duo
 have d9:=uAga q duo
 have g4:=uyj q geo.tr.1
 have f9:=uCE9 q geo.tr.2
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBv2 (z:=q) (payR950013 q gate.ex78x13) _g3 c7 c8 b0 b1 b9 c0 (ujJ q gFee pos) (ugDOld77 q mv.tn bad) b2 e0 b6 c6 b3 c1 c9 b4 c2 e4 b5 c3 c4
  .exact uBv3 (z:=q) (payR950013 q gate.ex78x13) _g3 c7 c8 b0 b1 c0 (ujK q gFee neg) (ugDOld77 q mv.tn bad) f0 b2 e0 b6 e2 c6 e3 b3 c1 b4 c2 e4 b5 c3 c4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBv4 (z:=q) a8 d2 b7 b8 b0 b1 b9 (ujJ q gFee pos) (ugb q bad) b2 e7 b6 c6 b3 (ubz q pos) b4 e4 b5 c3 c4
  .exact uBv5 (z:=q) a8 d2 b7 b8 c5 b0 b1 c0 (ujK q gFee neg) (ugb q bad) f0 b2 f2 b6 d0 c6 b3 c1 b4 f6 e4 b5 c3 c4
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBv6 (z:=q) (payR855080 q duo) e8 b7 b8 c5 b0 b1 b9 (ujJ q gFee pos) b2 f2 e7 c6 b3 c9 b4 f6 c2 b5 f7 d7 f8 d9 (u18 q ⟨ht,bad⟩)
  .exact uBv7 (z:=q) (payR855080 q duo) e8 b7 b8 g2 c5 b0 b1 b9 c0 g3 (ujK q gFee neg) b2 e7 b6 d0 c6 b3 c1 b4 c2 b5 f7 d7 f8 d9 g4 f9 (u18 q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g0:=guard77x9640 q gate.nqFour76
   have _g1:=guard77x9642 q gate.cross22
   have _g2:=atom12 q gate.cross3
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a8:=atom8 q gate.cross15
   have e5:=atom10 q gate.crossFour68
   have e6:=atom17 q failB
   have d2:=atom19 q gate.short41b
   have b7:=udf q b.p15
   have e9:=ue8 q r.r3
   have b8:=udr q b.p10
   have c7:=ud8 q r.r0
   have c8:=uen q r.r4
   have c5:=ueo q b.p11
   have b0:=ueR q b.p17
   have b1:=up9 q cut
   have b9:=uuD q mn
   have c0:=ueE q r.r6
   have d3:=unh q r.bn
   have d4:=uft q boost0
   have b2:=udW q r.dn
   have f1:=uid q gm
   have b6:=udy q r.un
   have e1:=uiE q gn
   have d0:=ujs q r.ixn
   have f4:=ug3 q jn
   have c6:=ueb q band.cap
   have d5:=uge q lm
   have b3:=udX q b.p9
   have c1:=udY q b.p16
   have c9:=ud3 q b.p8
   have b4:=ueI q band.xx
   have c2:=udh q b.n0
   have b5:=udt q b.n3
   have c3:=give5 q duo
   have c4:=give14 q duo
   have d6:=give17 q duo
   have d7:=uAw7 q duo
   have d8:=uAxE q duo
   have d1:=uyi q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBv8 (z:=q) (payR1400001 q gate.wr72) (payR701925 q prices) (payR703601 q prices) (payR950017 q gate.ex78x17) _g0 _g1 (BF9053 q band) (BF9634 q band) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) _g2 (atom0 q bad5) (LF6166 q prices) (LF6256 q prices) (uf5 q r.tn) (LF6177 q prices) (by change ((-1)*q.db+q.du)<=0;dsimp only [q];linarith only [bound]) (atom4819 q bad9) d0 (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (BF9011 q band) (atom4 q bad2) (LF5140 q prices) (atom5 q bad0) a8 e5 e6 d2 b7 e9 b8 c7 c8 c5 b0 b1 b9 c0 (ujJ q gFee pos) d3 d4 b2 f1 b6 f4 c6 d5 b3 c1 c9 b4 c2 b5 c3 c4 d6 d7 d8 d1
   .exact uBv9 (z:=q) (payR1400001 q gate.wr72) (payR701925 q prices) (payR703601 q prices) (payR950017 q gate.ex78x17) _g0 _g1 (BF9053 q band) (BF9634 q band) (uiy q b.r0) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) _g2 (atom0 q bad5) (LF6166 q prices) (LF6256 q prices) (uf5 q r.tn) (LF6177 q prices) (by change ((-1)*q.db+q.du)<=0;dsimp only [q];linarith only [bound]) (atom4819 q bad9) e9 (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (BF9011 q band) (atom4 q bad2) (LF5140 q prices) (atom5 q bad0) a8 e5 e6 d2 b7 b8 c7 c8 c5 b0 b1 b9 c0 (ujK q gFee neg) d3 d4 b2 f1 b6 e1 d0 f4 c6 d5 b3 c1 c9 b4 c2 b5 c3 c4 d6 d7 d8 d1
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a8:=atom8 q gate.cross15
   have e5:=atom10 q gate.crossFour68
   have e6:=atom17 q failB
   have d2:=atom19 q gate.short41b
   have e8:=atom43 q fit.area
   have b7:=udf q b.p15
   have g1:=uADq q r.hb
   have b8:=udr q b.p10
   have c7:=ud8 q r.r0
   have c8:=uen q r.r4
   have c5:=ueo q b.p11
   have b0:=ueR q b.p17
   have b1:=up9 q cut
   have b9:=uuD q mn
   have c0:=ueE q r.r6
   have d3:=unh q r.bn
   have d4:=uft q boost0
   have b2:=udW q r.dn
   have f3:=ulq q jt
   have e0:=ugu q r.ht
   have b6:=udy q r.un
   have e1:=uiE q gn
   have d0:=ujs q r.ixn
   have e2:=ufd q r.ha
   have f5:=umJ q ln
   have d5:=uge q lm
   have e3:=ufe q r.sn
   have b3:=udX q b.p9
   have c1:=udY q b.p16
   have c9:=ud3 q b.p8
   have b4:=ueI q band.xx
   have c2:=udh q b.n0
   have b5:=udt q b.n3
   have c3:=give5 q duo
   have c4:=give14 q duo
   have d6:=give17 q duo
   have d8:=uAxE q duo
   have d9:=uAga q duo
   have d1:=uyi q band
   have g0:=uAvX q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwA (z:=q) (ue8 q r.r3) (LF6166 q prices) (ueb q band.cap) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) e5 e6 d2 e8 b7 b8 c7 c8 c5 b0 b1 b9 c0 (ujJ q gFee pos) (ugM q bad) d3 d4 b2 f3 b6 e1 e2 f5 d5 e3 b3 (ubz q pos) c1 c9 b4 c2 b5 c3 c4 d6 d8 d9 d1
   .exact uBwB (z:=q) (uej q band.cc) (LF6177 q prices) (ue8 q r.r3) (LF6166 q prices) d1 (ueb q band.cap) c9 (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 e5 e6 d2 b7 g1 b8 c7 c8 c5 b0 b1 b9 c0 (ujK q gFee neg) (ugM q bad) d3 d4 b2 f3 e0 b6 e1 d0 e2 f5 d5 e3 b3 c1 b4 c2 b5 c3 c4 d6 d8 d9 g0
theorem uDfg {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d -> 0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 2048 d C S74 -> 0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C -> 0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using duo
 have _s0:=by simpa only [q,shift76] using prices
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have e3:=atom10 q gate.crossFour68
 have e4:=atom11 q gate.crossFour73
 have d1:=atom13 q gate.crossEven73
 have e2:=atom18 q gate.short63
 have d6:=atom19 q gate.short41b
 have d5:=atom20 q gate.wr72
 have c1:=atom31 q fine2048
 have b9:=udf q b.p15
 have c0:=udr q b.p10
 have b0:=ueo q b.p11
 have c2:=ueR q b.p17
 have c5:=uiy q b.r0
 have e0:=uiz q b.r3
 have b1:=um5 q cut
 have b2:=unN q mn
 have d7:=uAR2 q mFee
 have b3:=udW q (le_refl 0)
 have d3:=uf5 q (le_refl 0)
 have d2:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have b5:=udX q b.p9
 have c6:=udY q b.p16
 have c4:=ud3 q b.p8
 have e1:=uhS q b.p13
 have c3:=ueI q band.xx
 have b8:=ueC q b.p14
 have d8:=ug5 q rfl
 have b6:=udh q b.n0
 have c7:=ueh q b.n1
 have c8:=udt q b.n3
 have d0:=give54 q _s0
 have d9:=uCI4 q _s rfl
 have c9:=uAf7 q _s0
 have d4:=uAAt q _s0
 have b7:=uwy q _s0
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB7U (z:=q) b6 (LF6085 q _s) a8 d6 c1 b9 c0 b0 b1 b2 (ugS q bad) d7 (ujR q gFee pos) b3 d3 b4 b5 (ubz q pos) c4 c3 b8 d8 c8 d9 b7
  .exact uB7V (z:=q) c4 b6 (LF6085 q _s) a8 d6 c1 b9 c0 b0 c2 c5 b1 b2 (ugS q bad) d7 (ujS q gFee neg) b3 d3 b4 b5 c6 c3 b8 d8 c8 d9 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdf (z:=q) d5 c1 b9 c0 b0 b1 b2 (uf9 q bad) (ujR q gFee pos) b3 b4 b5 (ubz q pos) c4 b8 b6 c7 d0 b7
  .exact uAdg (z:=q) d5 c1 b9 c0 b0 c2 c5 b1 b2 (uf9 q bad) (ujS q gFee neg) b3 b4 b5 c6 b8 b6 c7 d0 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdh (z:=q) d1 c1 (atom34 q bad) b9 c0 b0 b1 b2 (ujR q gFee pos) b3 d2 b4 b5 (ubz q pos) c4 c3 b8 b6 c8 c9 b7
  .exact uAdi (z:=q) d1 c1 (atom34 q bad) b9 c0 b0 c2 c5 b1 b2 (ujS q gFee neg) b3 d2 b4 b5 c6 c3 b8 b6 c8 c9 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdj (z:=q) d5 c1 b9 c0 b0 b1 b2 (ugA q bad) (ujR q gFee pos) b3 d3 b4 b5 (ubz q pos) c4 b8 b6 d0 b7
  .exact uAdk (z:=q) e2 d5 c1 b9 c0 b0 c2 c5 b1 b2 (ugA q bad) (ujS q gFee neg) b3 d3 b4 b5 c6 b8 b6 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdl (z:=q) _g d1 c1 b9 c0 b0 b1 b2 (ujR q gFee pos) (ugL q bad) b3 b4 b5 (ubz q pos) c4 b8 b6 c7 d0 b7
  .exact uAdm (z:=q) _g d1 c1 b9 c0 b0 c2 c5 b1 b2 (ujS q gFee neg) (ugL q bad) b3 b4 b5 c6 b8 b6 c7 d0 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdn (z:=q) d1 c1 b9 c0 b0 b1 b2 (ujR q gFee pos) (ugK q bad) b3 d2 b4 b5 (ubz q pos) c4 c3 b8 b6 c8 c9 b7
  .exact uAdo (z:=q) d1 c1 b9 c0 b0 c2 c5 b1 b2 (ujS q gFee neg) (ugK q bad) b3 d2 b4 b5 c6 c3 b8 b6 c8 c9 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdp (z:=q) d1 c1 b9 c0 b0 b1 b2 (ugJ q bad) (ujR q gFee pos) b3 d2 b4 b5 (ubz q pos) c4 c3 b8 b6 c8 c9 b7
  .exact uAdq (z:=q) d1 c1 b9 c0 b0 c2 c5 b1 b2 (ugJ q bad) (ujS q gFee neg) b3 d2 b4 b5 c6 c3 b8 b6 c8 c9 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB7W (z:=q) d6 d5 d3 (LF6085 q _s) a9 e3 c1 b9 c0 b0 b1 b2 d7 (ujR q gFee pos) (ugC q bad) b3 d2 b4 b5 (ubz q pos) c4 c3 b8 d8 b6 d9 b7
  .exact uB7X (z:=q) d6 d5 d3 (LF6085 q _s) a9 e3 c1 b9 c0 b0 c2 b1 b2 d7 (ujS q gFee neg) (ugC q bad) b3 d2 b4 b5 c4 c3 b8 d8 b6 d9 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtc (z:=q) d1 c1 b0 c2 c5 b1 b2 (ujR q gFee pos) (ugE q bad) b3 b4 b5 (ubz q pos) c6 c3 b8 b6 c7 c9 d4 b7
  .exact uAtd (z:=q) d1 c1 b0 c2 c5 e0 b1 b2 (ujS q gFee neg) (ugE q bad) b3 b4 b5 c6 e1 c3 b8 b6 c7 c9 d4 b7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdQ (z:=q) d6 c1 b9 c0 b0 c2 c5 b1 b2 (ujR q gFee pos) (ugB q bad) b3 b4 b5 c6 b6 c8 d0 d4 b7
  .exact uAdR (z:=q) d6 c1 b0 c2 c5 e0 b1 b2 (ujS q gFee neg) (ugB q bad) b3 b4 b5 c6 e1 b6 c8 d0 d4 b7
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uAdC (z:=q) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e2 (LF5215 q _s1) d5 c1 b9 c0 b0 b1 b2 (ujR q gFee pos) (uhRWide q b.n3 badx6) b3 b4 b5 (ubz q pos) c4 b8 b6 c7 d0 b7
  .exact uAdD (z:=q) (ui6 q ht) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e2 (LF5215 q _s1) d5 c1 b9 c0 b0 c2 b1 b2 (ujS q gFee neg) (uhRWide q b.n3 badx6) b3 b4 b5 c4 b8 b6 c7 d0 b7
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uAdE (z:=q) d1 c1 b0 c2 b1 b2 (ujR q gFee pos) (ugj q badL) b3 b4 b5 (ubz q pos) c4 c3 b8 b6 c7 c9 d4 b7
  .exact uAdF (z:=q) d1 c1 b0 c2 c5 e0 b1 b2 (ujS q gFee neg) (ugj q badL) b3 b4 b5 c6 e1 c3 b8 b6 c7 c9 d4 b7
theorem uCYT {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d -> 0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 2048 d C S74 -> 0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C -> 0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have e1:=atom10 q gate.crossFour68
 have e4:=atom19 q gate.short41b
 have c1:=atom31 q fine2048
 have b4:=udf q b.p15
 have d1:=ue8 q r.r3
 have b5:=udr q b.p10
 have c7:=ud8 q r.r0
 have d2:=uen q r.r4
 have d0:=ueo q b.p11
 have d3:=ueR q b.p17
 have c8:=ueE q r.r6
 have b0:=um5 q cut
 have b1:=unN q mn
 have c2:=uAR2 q mFee
 have b6:=udW q r.dn
 have d8:=uf5 q r.tn
 have d5:=ugu q r.ht
 have b9:=udy q r.un
 have f2:=ujs q r.ixn
 have e6:=ufd q r.ha
 have e8:=ufe q r.sn
 have b2:=udX q b.p9
 have c9:=udY q b.p16
 have f3:=uiN q b.p16
 have c3:=ud3 q b.p8
 have c4:=ueI q band.xx
 have b3:=ueC q b.p14
 have b7:=udh q b.n0
 have c0:=ueh q b.n1
 have b8:=udt q b.n3
 have e9:=give54 q prices
 have d7:=uAyQ q duo
 have e0:=uAAt q prices
 have c5:=uwy q prices
 have c6:=uAgk q prices
 have e3:=uAzB q prices
 have f4:=uml q geo.tr.1
 have f1:=usA q geo.tr.2
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdS (z:=q) e1 e4 c1 b4 d1 d2 b0 b1 (ujR q gFee pos) (ugDOld77 q mv.tn bad) d5 b9 e6 e8 b2 (ubz q pos) b3 b7 c0 b8 e0
  .exact uAdT (z:=q) e1 e4 c1 b4 d1 c7 d2 c8 b0 b1 (ujS q gFee neg) (ugDOld77 q mv.tn bad) d5 b9 e6 e8 b2 c9 b3 b7 c0 b8 e0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdU (z:=q) e4 c1 b4 b5 d0 b0 b1 (ugb q bad) (ujR q gFee pos) b6 d8 b9 b2 (ubz q pos) c3 b3 c0 b8 e0
  .exact uAtm (z:=q) e4 c1 b4 b5 d0 d3 c8 b0 b1 (ugb q bad) (ujS q gFee neg) b6 d8 b9 f2 b2 c9 b3 c0 b8 e0
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBwC (z:=q) c1 b5 d0 d3 b0 b1 c2 (ujR q gFee pos) b6 d8 b9 b2 (ubz q pos) f3 c3 c4 b3 b7 c0 e9 d7 c5 c6 e3 f4 f1 (uhm q ⟨ht,bad⟩)
  .exact uBwD (z:=q) c1 b4 b5 d0 d3 b0 b1 c2 (ujS q gFee neg) b6 d8 b9 b2 c3 c4 b3 b7 c0 e9 d7 c5 c6 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have e2:=atom17 q failB
   have c1:=atom31 q fine2048
   have b4:=udf q b.p15
   have d1:=ue8 q r.r3
   have b5:=udr q b.p10
   have c7:=ud8 q r.r0
   have d2:=uen q r.r4
   have c8:=ueE q r.r6
   have b0:=um5 q cut
   have b1:=unN q mn
   have c2:=uAR2 q mFee
   have d4:=uft q boost0
   have b6:=udW q r.dn
   have e5:=uiY q bound
   have d9:=uiE q gn
   have e7:=ug3 q jn
   have d6:=uge q lm
   have b2:=udX q b.p9
   have c9:=udY q b.p16
   have c3:=ud3 q b.p8
   have c4:=ueI q band.xx
   have b3:=ueC q b.p14
   have b7:=udh q b.n0
   have c0:=ueh q b.n1
   have b8:=udt q b.n3
   have d7:=uAyQ q duo
   have c5:=uwy q prices
   have c6:=uAgk q prices
   have e3:=uAzB q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwE (z:=q) (atom4817 q failB) (LF6085 q duo) (atom3 q bad4) (uCLb q prices) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (uf5 q r.tn) (BF9022 q band) b5 (ug9 q b.p12) (uiN q b.p16) b7 c0 (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (atom6 q bad6) (ueR q b.p17) c8 (ufd q r.ha) (ufe q r.sn) c9 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (uml q geo.tr.1) (atom2 q bad3) (atom7 q bad7) e2 c1 b4 d1 c7 d2 b0 b1 c2 (ujR q gFee pos) d4 b6 e5 d9 e7 d6 b2 c3 c4 b3 b8 d7 c5 c6 e3
   .exact uBwF (z:=q) (payR1500019 q failB) (atom4817 q failB) (LF6085 q duo) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (ufd q r.ha) (ufe q r.sn) b8 (atom3 q bad4) (uCLb q prices) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (BF9022 q band) (atom6 q bad6) (atom7 q bad7) e2 c1 b4 d1 b5 c7 d2 c8 b0 b1 c2 (ujS q gFee neg) d4 b6 e5 e7 d6 b2 c9 c4 b3 b7 c0 d7 c5 c6
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have e1:=atom10 q gate.crossFour68
   have e2:=atom17 q failB
   have c1:=atom31 q fine2048
   have b4:=udf q b.p15
   have b5:=udr q b.p10
   have c7:=ud8 q r.r0
   have d0:=ueo q b.p11
   have d3:=ueR q b.p17
   have c8:=ueE q r.r6
   have b0:=um5 q cut
   have b1:=unN q mn
   have c2:=uAR2 q mFee
   have d4:=uft q boost0
   have b6:=udW q r.dn
   have d5:=ugu q r.ht
   have b9:=udy q r.un
   have d9:=uiE q gn
   have d6:=uge q lm
   have b2:=udX q b.p9
   have c9:=udY q b.p16
   have c3:=ud3 q b.p8
   have c4:=ueI q band.xx
   have b3:=ueC q b.p14
   have b7:=udh q b.n0
   have b8:=udt q b.n3
   have f0:=uCI5 q duo
   have c5:=uwy q prices
   have c6:=uAgk q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwG (z:=q) (uf5 q r.tn) (LF6085 q duo) (ue8 q r.r3) (uen q r.r4) (ufd q r.ha) (ufe q r.sn) (uAzB q prices) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (q.x20+(q.x27+(-1)*q.x8))<=0;dsimp only [q];ring_nf <;> norm_num) (uCI4 q duo rfl) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) e1 e2 c1 b4 b5 c7 d0 b0 b1 c2 (ujR q gFee pos) (ugM q bad) d4 b6 d5 b9 d9 d6 b2 (ubz q pos) c3 c4 b3 b7 b8 f0 c5 c6
   .exact uBwH (z:=q) (ue8 q r.r3) (uen q r.r4) (uf5 q r.tn) (ufd q r.ha) (ufe q r.sn) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) e1 e2 c1 b4 b5 c7 d3 c8 b0 b1 c2 (ujS q gFee neg) (ugM q bad) d4 b6 d5 b9 d9 d6 b2 c9 c3 c4 b3 b7 b8 f0 c5 c6
theorem uDfh {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d -> 0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 2048 d C S74 -> 0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C -> 0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spduo
 have _g:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have e2:=atom10 q gate.crossFour68
 have e3:=atom11 q gate.crossFour73
 have d1:=atom13 q gate.crossEven73
 have e1:=atom18 q gate.short63
 have d6:=atom19 q gate.short41b
 have d4:=atom20 q gate.wr72
 have c1:=atom31 q fine2048
 have b9:=udf q b.p15
 have c0:=udr q b.p10
 have b0:=ueo q b.p11
 have c2:=ueR q b.p17
 have c3:=uiy q b.r0
 have d9:=uiz q b.r3
 have b1:=um5 q cut
 have b2:=unN q mn
 have b3:=udW q (le_refl 0)
 have d5:=uf5 q (le_refl 0)
 have d2:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have b5:=udX q b.p9
 have c4:=udY q b.p16
 have c5:=ud3 q b.p8
 have e0:=uhS q b.p13
 have c7:=ueI q band.xx
 have b7:=ueC q b.p14
 have d7:=ug5 q rfl
 have b8:=udh q b.n0
 have c8:=ueh q b.n1
 have c6:=udt q b.n3
 have d0:=give54 q _s
 have d8:=uCI1 q (by simpa only [q,shift76] using duo) rfl
 have c9:=uAf7 q _s
 have d3:=uAAt q _s
 have b6:=uwy q _s
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBl5 (z:=q) (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h <;> rw[h] at h76;left;change (20480+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (20480+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75)),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75)),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75))⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75)),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75)),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75))⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF6058 q J75 jf75 (by simpa only [q,shift76] using jp75)),⟨(LF6059 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6060 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩⟩))) a8 d6 c1 b9 c0 b0 b1 b2 (ugS q bad) (ujR q gFee pos) b3 d5 b4 b5 (ubz q pos) c5 b7 d7 c6 d8 b6
  .exact uBl6 (z:=q) (payR2351471 q (by simpa only [q,shift76] using duo)) (ui6 q ht) (payR950015 q gate.ex78x15) (BF9022 q band) a8 d6 c1 b9 c0 b0 c2 c3 b1 b2 (ugS q bad) (ujS q gFee neg) b3 d5 b4 b5 c4 b7 d7 c6 d8 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdf (z:=q) d4 c1 b9 c0 b0 b1 b2 (uf9 q bad) (ujR q gFee pos) b3 b4 b5 (ubz q pos) c5 b7 b8 c8 d0 b6
  .exact uAdg (z:=q) d4 c1 b9 c0 b0 c2 c3 b1 b2 (uf9 q bad) (ujS q gFee neg) b3 b4 b5 c4 b7 b8 c8 d0 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdh (z:=q) d1 c1 (atom34 q bad) b9 c0 b0 b1 b2 (ujR q gFee pos) b3 d2 b4 b5 (ubz q pos) c5 c7 b7 b8 c6 c9 b6
  .exact uAdi (z:=q) d1 c1 (atom34 q bad) b9 c0 b0 c2 c3 b1 b2 (ujS q gFee neg) b3 d2 b4 b5 c4 c7 b7 b8 c6 c9 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdj (z:=q) d4 c1 b9 c0 b0 b1 b2 (ugA q bad) (ujR q gFee pos) b3 d5 b4 b5 (ubz q pos) c5 b7 b8 d0 b6
  .exact uAdk (z:=q) e1 d4 c1 b9 c0 b0 c2 c3 b1 b2 (ugA q bad) (ujS q gFee neg) b3 d5 b4 b5 c4 b7 b8 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdl (z:=q) _g d1 c1 b9 c0 b0 b1 b2 (ujR q gFee pos) (ugL q bad) b3 b4 b5 (ubz q pos) c5 b7 b8 c8 d0 b6
  .exact uAdm (z:=q) _g d1 c1 b9 c0 b0 c2 c3 b1 b2 (ujS q gFee neg) (ugL q bad) b3 b4 b5 c4 b7 b8 c8 d0 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdn (z:=q) d1 c1 b9 c0 b0 b1 b2 (ujR q gFee pos) (ugK q bad) b3 d2 b4 b5 (ubz q pos) c5 c7 b7 b8 c6 c9 b6
  .exact uAdo (z:=q) d1 c1 b9 c0 b0 c2 c3 b1 b2 (ujS q gFee neg) (ugK q bad) b3 d2 b4 b5 c4 c7 b7 b8 c6 c9 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdp (z:=q) d1 c1 b9 c0 b0 b1 b2 (ugJ q bad) (ujR q gFee pos) b3 d2 b4 b5 (ubz q pos) c5 c7 b7 b8 c6 c9 b6
  .exact uAdq (z:=q) d1 c1 b9 c0 b0 c2 c3 b1 b2 (ugJ q bad) (ujS q gFee neg) b3 d2 b4 b5 c4 c7 b7 b8 c6 c9 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBl7 (z:=q) (payR2346690 q _s) (payR2346691 q (by simpa only [q,shift76] using duo)) (udt q b.n3) (payR950015 q gate.ex78x15) (ug9 q b.p12) c2 c1 a8 (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (BF9002 q geo.tr.1) a9 e2 d6 b9 c0 b0 b1 b2 (ujR q gFee pos) (ugC q bad) b3 d2 b4 b5 (ubz q pos) c5 b7 d7 b8 d8 b6
  .exact uBl8 (z:=q) d4 d5 c1 c5 a8 c6 (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h <;> rw[h] at h76;left;change (20480+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (20480+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75)),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75)),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75))⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75)),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75)),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75))⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF6058 q J75 jf75 (by simpa only [q,shift76] using jp75)),⟨(LF6059 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6060 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩⟩))) a9 e2 d6 b9 c0 b0 c2 c3 b1 b2 (ujS q gFee neg) (ugC q bad) b3 d2 b4 b5 c4 b7 d7 b8 d8 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAtc (z:=q) d1 c1 b0 c2 c3 b1 b2 (ujR q gFee pos) (ugE q bad) b3 b4 b5 (ubz q pos) c4 c7 b7 b8 c8 c9 d3 b6
  .exact uAtd (z:=q) d1 c1 b0 c2 c3 d9 b1 b2 (ujS q gFee neg) (ugE q bad) b3 b4 b5 c4 e0 c7 b7 b8 c8 c9 d3 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdQ (z:=q) d6 c1 b9 c0 b0 c2 c3 b1 b2 (ujR q gFee pos) (ugB q bad) b3 b4 b5 c4 b8 c6 d0 d3 b6
  .exact uAdR (z:=q) d6 c1 b0 c2 c3 d9 b1 b2 (ujS q gFee neg) (ugB q bad) b3 b4 b5 c4 e0 b8 c6 d0 d3 b6
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uAdC (z:=q) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e1 (LF5215 q _s0) d4 c1 b9 c0 b0 b1 b2 (ujR q gFee pos) (uhRWide q b.n3 badx6) b3 b4 b5 (ubz q pos) c5 b7 b8 c8 d0 b6
  .exact uAdD (z:=q) (ui6 q ht) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e1 (LF5215 q _s0) d4 c1 b9 c0 b0 c2 b1 b2 (ujS q gFee neg) (uhRWide q b.n3 badx6) b3 b4 b5 c5 b7 b8 c8 d0 b6
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uAdE (z:=q) d1 c1 b0 c2 b1 b2 (ujR q gFee pos) (ugj q badL) b3 b4 b5 (ubz q pos) c5 c7 b7 b8 c8 c9 d3 b6
  .exact uAdF (z:=q) d1 c1 b0 c2 c3 d9 b1 b2 (ujS q gFee neg) (ugj q badL) b3 b4 b5 c4 e0 c7 b7 b8 c8 c9 d3 b6
theorem uCYU {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d -> 0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 2048 d C S74 -> 0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C -> 0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have e0:=atom10 q gate.crossFour68
 have e2:=atom19 q gate.short41b
 have c0:=atom31 q fine2048
 have f4:=urv q r.r2
 have b5:=udf q b.p15
 have c8:=ue8 q r.r3
 have b6:=udr q b.p10
 have f5:=ug9 q b.p12
 have c6:=ud8 q r.r0
 have c9:=uen q r.r4
 have d0:=ueo q b.p11
 have d1:=ueR q b.p17
 have c1:=ueE q r.r6
 have b0:=um5 q cut
 have b1:=unN q mn
 have b7:=udW q r.dn
 have e5:=ujr q hoff
 have d7:=uf5 q r.tn
 have d3:=ugu q r.ht
 have b9:=udy q r.un
 have e7:=ujs q r.ixn
 have e8:=ufd q r.ha
 have f0:=ufe q r.sn
 have b2:=udX q b.p9
 have c2:=udY q b.p16
 have f7:=uiN q b.p16
 have c3:=ud3 q b.p8
 have f8:=ujf q b.p13
 have d5:=ueI q band.xx
 have b3:=ueC q b.p14
 have f1:=ug5 q rfl
 have b8:=udh q b.n0
 have c4:=ueh q b.n1
 have b4:=udt q b.n3
 have d8:=uAxH q duo
 have d6:=uAxd q duo
 have c7:=uAAt q prices
 have c5:=uwy q prices
 have f9:=uml q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdS (z:=q) e0 e2 c0 b5 c8 c9 b0 b1 (ujR q gFee pos) (ugDOld77 q mv.tn bad) d3 b9 e8 f0 b2 (ubz q pos) b3 b8 c4 b4 c7
  .exact uAdT (z:=q) e0 e2 c0 b5 c8 c6 c9 c1 b0 b1 (ujS q gFee neg) (ugDOld77 q mv.tn bad) d3 b9 e8 f0 b2 c2 b3 b8 c4 b4 c7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdU (z:=q) e2 c0 b5 b6 d0 b0 b1 (ugb q bad) (ujR q gFee pos) b7 d7 b9 b2 (ubz q pos) c3 b3 c4 b4 c7
  .exact uAtm (z:=q) e2 c0 b5 b6 d0 d1 c1 b0 b1 (ugb q bad) (ujS q gFee neg) b7 d7 b9 e7 b2 c2 b3 c4 b4 c7
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBwI (z:=q) (LF5191 q duo) b8 b4 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (give54 q prices) c0 f4 b6 f5 d1 b0 b1 (uAZl q mFee pos) (ujR q gFee pos) b7 e5 d7 b9 b2 (ubz q pos) f7 c3 f8 d5 b3 f1 c4 d8 d6 c7 c5 f9 (uhm q ⟨ht,bad⟩)
  .exact uBwJ (z:=q) (uiz q b.r3) (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (give54 q prices) (uCLb q prices) (BF9003 q geo.tr.2) (BF9022 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF6058 q J75 jf75 jp75),⟨(LF6059 q J75 jf75 jp75),(LF6060 q J75 jf75 jp75)⟩⟩))) (uiy q b.r0) (LF5191 q duo) b8 b4 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) c0 b5 b6 d0 d1 c1 b0 b1 (uAZm q mFee neg) (ujS q gFee neg) b7 e5 d7 b9 e7 b2 c2 d5 b3 f1 c4 d8 d6 c7 c5 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have e1:=atom17 q failB
   have c0:=atom31 q fine2048
   have b5:=udf q b.p15
   have c8:=ue8 q r.r3
   have b6:=udr q b.p10
   have c6:=ud8 q r.r0
   have c9:=uen q r.r4
   have c1:=ueE q r.r6
   have b0:=um5 q cut
   have b1:=unN q mn
   have f6:=ury q ri
   have d2:=uft q boost0
   have b7:=udW q r.dn
   have e3:=uiY q bound
   have e4:=uid q gm
   have e9:=ug3 q jn
   have d4:=uge q lm
   have b2:=udX q b.p9
   have c2:=udY q b.p16
   have c3:=ud3 q b.p8
   have d5:=ueI q band.xx
   have b3:=ueC q b.p14
   have b8:=udh q b.n0
   have c4:=ueh q b.n1
   have b4:=udt q b.n3
   have d8:=uAxH q duo
   have d9:=uAxb q duo
   have d6:=uAxd q duo
   have f3:=uCLb q prices
   have c5:=uwy q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwK (z:=q) (payR1500019 q failB) (uAgk q prices) (atom4817 q failB) f3 (BF9022 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF6058 q J75 jf75 jp75),⟨(LF6059 q J75 jf75 jp75),(LF6060 q J75 jf75 jp75)⟩⟩))) b6 (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) d6 (LF5191 q duo) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (atom3 q bad4) (ueR q b.p17) c1 (uiy q b.r0) c2 (uml q geo.tr.1) (atom6 q bad6) (atom7 q bad7) e1 c0 b5 c8 c6 c9 b0 b1 (uAZl q mFee pos) (ujR q gFee pos) f6 d2 b7 e3 e4 e9 d4 b2 c3 d5 b3 b8 b4 d8 c5
   .exact uBwL (z:=q) (payR1500019 q failB) (payR2351471 q duo) (payR2428100 q prices) (payR2428101 q duo) (give54 q prices) (uAAt q prices) (atom4817 q failB) c3 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF6058 q J75 jf75 jp75),⟨(LF6059 q J75 jf75 jp75),(LF6060 q J75 jf75 jp75)⟩⟩))) (LF5191 q duo) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (atom6 q bad6) c0 (uf5 q r.tn) b4 (uAgk q prices) (BF8013 q band) (atom3 q bad4) e1 b5 c8 b6 c6 c9 c1 b0 b1 (uAZm q mFee neg) (ujS q gFee neg) d2 b7 e3 e4 e9 d4 b2 c2 d5 b3 b8 c4 d9 d6 f3 c5
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have e0:=atom10 q gate.crossFour68
   have e1:=atom17 q failB
   have c0:=atom31 q fine2048
   have b5:=udf q b.p15
   have b6:=udr q b.p10
   have c6:=ud8 q r.r0
   have d0:=ueo q b.p11
   have d1:=ueR q b.p17
   have c1:=ueE q r.r6
   have b0:=um5 q cut
   have b1:=unN q mn
   have d2:=uft q boost0
   have b7:=udW q r.dn
   have d3:=ugu q r.ht
   have b9:=udy q r.un
   have e6:=uiE q gn
   have d4:=uge q lm
   have b2:=udX q b.p9
   have c2:=udY q b.p16
   have c3:=ud3 q b.p8
   have b3:=ueC q b.p14
   have b8:=udh q b.n0
   have b4:=udt q b.n3
   have f2:=uCI2 q duo
   have d9:=uAxb q duo
   have c5:=uwy q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwM (z:=q) (ue8 q r.r3) (uen q r.r4) (ueI q band.xx) (ug5 q rfl) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uAgk q prices) (uCI1 q duo rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) e0 e1 c0 b5 b6 c6 d0 b0 b1 (uAZl q mFee pos) (ujR q gFee pos) (ugM q bad) d2 b7 d3 b9 e6 d4 b2 (ubz q pos) c3 b3 b8 b4 f2 d9 c5
   .exact uBwN (z:=q) (ue8 q r.r3) (uen q r.r4) (ufd q r.ha) (ufe q r.sn) (ueI q band.xx) (ug5 q rfl) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (uAgk q prices) (uCI1 q duo rfl) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) e0 e1 c0 b5 b6 c6 d1 c1 b0 b1 (uAZm q mFee neg) (ujS q gFee neg) (ugM q bad) d2 b7 d3 b9 e6 d4 b2 c2 c3 b3 b8 b4 f2 d9 c5
theorem uDfi {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d -> 0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 2048 d C S74 -> 0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C -> 0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spduo
 have _g:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have e1:=atom11 q gate.crossFour73
 have d1:=atom13 q gate.crossEven73
 have e0:=atom18 q gate.short63
 have d6:=atom19 q gate.short41b
 have d7:=atom20 q gate.wr72
 have c1:=atom31 q fine2048
 have b9:=udf q b.p15
 have c0:=udr q b.p10
 have b0:=ueo q b.p11
 have c2:=ueR q b.p17
 have c4:=uiy q b.r0
 have d8:=uiz q b.r3
 have b1:=um5 q cut
 have b2:=unN q mn
 have b3:=udW q (le_refl 0)
 have d3:=uf5 q (le_refl 0)
 have d2:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have b5:=udX q b.p9
 have c5:=udY q b.p16
 have c6:=ud3 q b.p8
 have d9:=uhS q b.p13
 have c3:=ueI q band.xx
 have b8:=ueC q b.p14
 have b7:=udh q b.n0
 have c7:=ueh q b.n1
 have c8:=udt q b.n3
 have d0:=give54 q _s
 have d4:=give98 q (by simpa only [q,shift76] using duo)
 have c9:=uAf7 q _s
 have d5:=uAAt q _s
 have b6:=uwy q _s
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmA (z:=q) c3 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6084 q J75 jf75 (by simpa only [q,shift76] using jp75)))) d6 c1 b9 c0 b0 b1 b2 (ugS q bad) (ujR q gFee pos) b3 d3 b4 b5 (ubz q pos) c6 b8 c8 d4 b6
  .exact uBmB (z:=q) d2 b7 (BF8012 q band) (BF8013 q band) c3 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6084 q J75 jf75 (by simpa only [q,shift76] using jp75)))) d6 c1 b9 c0 b0 c2 c4 b1 b2 (ugS q bad) (ujS q gFee neg) b3 d3 b4 b5 c5 b8 c8 d4 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdf (z:=q) d7 c1 b9 c0 b0 b1 b2 (uf9 q bad) (ujR q gFee pos) b3 b4 b5 (ubz q pos) c6 b8 b7 c7 d0 b6
  .exact uAdg (z:=q) d7 c1 b9 c0 b0 c2 c4 b1 b2 (uf9 q bad) (ujS q gFee neg) b3 b4 b5 c5 b8 b7 c7 d0 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdh (z:=q) d1 c1 (atom34 q bad) b9 c0 b0 b1 b2 (ujR q gFee pos) b3 d2 b4 b5 (ubz q pos) c6 c3 b8 b7 c8 c9 b6
  .exact uAdi (z:=q) d1 c1 (atom34 q bad) b9 c0 b0 c2 c4 b1 b2 (ujS q gFee neg) b3 d2 b4 b5 c5 c3 b8 b7 c8 c9 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdj (z:=q) d7 c1 b9 c0 b0 b1 b2 (ugA q bad) (ujR q gFee pos) b3 d3 b4 b5 (ubz q pos) c6 b8 b7 d0 b6
  .exact uAdk (z:=q) e0 d7 c1 b9 c0 b0 c2 c4 b1 b2 (ugA q bad) (ujS q gFee neg) b3 d3 b4 b5 c5 b8 b7 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdl (z:=q) _g d1 c1 b9 c0 b0 b1 b2 (ujR q gFee pos) (ugL q bad) b3 b4 b5 (ubz q pos) c6 b8 b7 c7 d0 b6
  .exact uAdm (z:=q) _g d1 c1 b9 c0 b0 c2 c4 b1 b2 (ujS q gFee neg) (ugL q bad) b3 b4 b5 c5 b8 b7 c7 d0 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdn (z:=q) d1 c1 b9 c0 b0 b1 b2 (ujR q gFee pos) (ugK q bad) b3 d2 b4 b5 (ubz q pos) c6 c3 b8 b7 c8 c9 b6
  .exact uAdo (z:=q) d1 c1 b9 c0 b0 c2 c4 b1 b2 (ujS q gFee neg) (ugK q bad) b3 d2 b4 b5 c5 c3 b8 b7 c8 c9 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdp (z:=q) d1 c1 b9 c0 b0 b1 b2 (ugJ q bad) (ujR q gFee pos) b3 d2 b4 b5 (ubz q pos) c6 c3 b8 b7 c8 c9 b6
  .exact uAdq (z:=q) d1 c1 b9 c0 b0 c2 c4 b1 b2 (ugJ q bad) (ujS q gFee neg) b3 d2 b4 b5 c5 c3 b8 b7 c8 c9 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmC (z:=q) (payR2346690 q _s) (ui6 q ht) (udt q b.n3) (payR4695500 q (by simpa only [q,shift76] using duo)) (payR950015 q gate.ex78x15) c3 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6084 q J75 jf75 (by simpa only [q,shift76] using jp75)))) d6 c1 b9 c0 b0 b1 b2 (ujR q gFee pos) (ugC q bad) b3 d3 b4 b5 (ubz q pos) c6 b8 b7 d4 b6
  .exact uBmD (z:=q) (payR2346000 q _s) (payR2346690 q _s) (ui6 q ht) (payR4672100 q _s) (payR4672101 q (by simpa only [q,shift76] using duo)) (payR950015 q gate.ex78x15) c2 d8 d9 c3 c8 c7 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9034 q band) (BF9022 q band) (by have h76:=rebate.1.1;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h <;> rw[h] at h76;left;change (86016+(4*q.sr+((-21)*q.x15+((-42)*q.x18+84*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (86016+(4*q.sr+((-24)*q.x10+(48*q.x14+(27*q.x15+(48*q.x17+((-90)*q.x18+84*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6084 q J75 jf75 (by simpa only [q,shift76] using jp75)))) d6 c1 b9 c0 b0 c4 b1 b2 (ujS q gFee neg) (ugC q bad) b3 d3 b4 b5 c5 c6 b8 b7 d4 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmE (z:=q) d1 b0 c2 c4 b1 b2 (ujR q gFee pos) (ugE q bad) b3 b4 b5 (ubz q pos) c5 c3 b8 b7 c7 d4 c9 d5 b6
  .exact uBmF (z:=q) d1 b0 c2 c4 d8 b1 b2 (ujS q gFee neg) (ugE q bad) b3 b4 b5 c5 d9 c3 b8 b7 c7 d4 c9 d5 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdQ (z:=q) d6 c1 b9 c0 b0 c2 c4 b1 b2 (ujR q gFee pos) (ugB q bad) b3 b4 b5 c5 b7 c8 d0 d5 b6
  .exact uAdR (z:=q) d6 c1 b0 c2 c4 d8 b1 b2 (ujS q gFee neg) (ugB q bad) b3 b4 b5 c5 d9 b7 c8 d0 d5 b6
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uAdC (z:=q) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e0 (LF5215 q _s0) d7 c1 b9 c0 b0 b1 b2 (ujR q gFee pos) (uhRWide q b.n3 badx6) b3 b4 b5 (ubz q pos) c6 b8 b7 c7 d0 b6
  .exact uAdD (z:=q) (ui6 q ht) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e0 (LF5215 q _s0) d7 c1 b9 c0 b0 c2 b1 b2 (ujS q gFee neg) (uhRWide q b.n3 badx6) b3 b4 b5 c6 b8 b7 c7 d0 b6
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uAdE (z:=q) d1 c1 b0 c2 b1 b2 (ujR q gFee pos) (ugj q badL) b3 b4 b5 (ubz q pos) c6 c3 b8 b7 c7 c9 d5 b6
  .exact uAdF (z:=q) d1 c1 b0 c2 c4 d8 b1 b2 (ujS q gFee neg) (ugj q badL) b3 b4 b5 c5 d9 c3 b8 b7 c7 c9 d5 b6
theorem uCYV {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d -> 0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 2048 d C S74 -> 0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C -> 0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f2:=atom10 q gate.crossFour68
 have c5:=atom19 q gate.short41b
 have c6:=atom31 q fine2048
 have b4:=udf q b.p15
 have c8:=ue8 q r.r3
 have b7:=udr q b.p10
 have f4:=ug9 q b.p12
 have c7:=ud8 q r.r0
 have c2:=uen q r.r4
 have d5:=ueo q b.p11
 have c9:=ueR q b.p17
 have c3:=ueE q r.r6
 have b0:=um5 q cut
 have b1:=unN q mn
 have b5:=udW q r.dn
 have e4:=ujr q hoff
 have d6:=uf5 q r.tn
 have e6:=ugu q r.ht
 have b8:=udy q r.un
 have e8:=ujs q r.ixn
 have d7:=ufd q r.ha
 have d8:=ufe q r.sn
 have b2:=udX q b.p9
 have c4:=udY q b.p16
 have f5:=uiN q b.p16
 have d2:=ud3 q b.p8
 have f6:=ujf q b.p13
 have b9:=ueI q band.xx
 have b3:=ueC q b.p14
 have f0:=ug5 q rfl
 have d3:=udh q b.n0
 have b6:=ueh q b.n1
 have d9:=udt q b.n3
 have d4:=uAx4 q duo
 have e0:=uAAt q prices
 have c0:=uwy q prices
 have c1:=uAgb q duo
 have f7:=uml q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdS (z:=q) f2 c5 c6 b4 c8 c2 b0 b1 (ujR q gFee pos) (ugDOld77 q mv.tn bad) e6 b8 d7 d8 b2 (ubz q pos) b3 d3 b6 d9 e0
  .exact uAdT (z:=q) f2 c5 c6 b4 c8 c7 c2 c3 b0 b1 (ujS q gFee neg) (ugDOld77 q mv.tn bad) e6 b8 d7 d8 b2 c4 b3 d3 b6 d9 e0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uAdU (z:=q) c5 c6 b4 b7 d5 b0 b1 (ugb q bad) (ujR q gFee pos) b5 d6 b8 b2 (ubz q pos) d2 b3 b6 d9 e0
  .exact uBwO (z:=q) c5 c6 b4 b7 d5 c9 c3 b0 b1 (ugb q bad) (ujS q gFee neg) b5 e4 d6 e8 b2 c4 b3 f0 b6 d9 e0
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBwP (z:=q) c5 c6 f4 d5 c9 b0 b1 (ujR q gFee pos) b5 e4 d6 b8 b2 (ubz q pos) f5 d2 f6 b9 b3 f0 b6 d4 c0 c1 f7 (u18 q ⟨ht,bad⟩)
  .exact uBwQ (z:=q) (payR855506 q duo) c5 c6 b4 b7 d5 c9 c3 b0 b1 (ujS q gFee neg) b5 d6 b8 e8 b2 c4 b9 b3 b6 d4 c0 c1 (u18 q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have e1:=atom17 q failB
   have c6:=atom31 q fine2048
   have b4:=udf q b.p15
   have c8:=ue8 q r.r3
   have b7:=udr q b.p10
   have c7:=ud8 q r.r0
   have c2:=uen q r.r4
   have c3:=ueE q r.r6
   have b0:=um5 q cut
   have b1:=unN q mn
   have d0:=uft q boost0
   have b5:=udW q r.dn
   have e2:=uiY q bound
   have e3:=uid q gm
   have d7:=ufd q r.ha
   have e9:=ug3 q jn
   have d1:=uge q lm
   have d8:=ufe q r.sn
   have b2:=udX q b.p9
   have c4:=udY q b.p16
   have b9:=ueI q band.xx
   have b3:=ueC q b.p14
   have b6:=ueh q b.n1
   have d4:=uAx4 q duo
   have c0:=uwy q prices
   have c1:=uAgb q duo
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwR (z:=q) (ud8 q r.r0) (ueE q r.r6) (payR2346000 q prices) (payR2346001 q duo) (udY q b.p16) (ud3 q b.p8) (udh q b.n0) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) e1 c6 b4 c8 b7 c2 b0 b1 (ujR q gFee pos) d0 b5 e2 e3 e9 d1 b2 b9 b3 b6 d4 c0 c1
   .exact uBwS (z:=q) (payR2321730 q prices) (payR2321731 q duo) (udh q b.n0) (udt q b.n3) (give54 q prices) (uAAt q prices) (atom3 q bad4) (atom7 q bad7) e1 c6 b4 c8 c7 c2 c3 b0 b1 (ujS q gFee neg) d0 b5 e2 e3 d7 e9 d1 d8 b2 c4 b9 b3 b6 d4 c0 c1
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have e1:=atom17 q failB
   have c5:=atom19 q gate.short41b
   have f3:=atom43 q fit.area
   have b4:=udf q b.p15
   have b7:=udr q b.p10
   have c7:=ud8 q r.r0
   have c2:=uen q r.r4
   have c9:=ueR q b.p17
   have c3:=ueE q r.r6
   have b0:=um5 q cut
   have b1:=unN q mn
   have d0:=uft q boost0
   have b5:=udW q r.dn
   have e5:=ulq q jt
   have b8:=udy q r.un
   have e7:=uiE q gn
   have d1:=uge q lm
   have b2:=udX q b.p9
   have c4:=udY q b.p16
   have d2:=ud3 q b.p8
   have b9:=ueI q band.xx
   have b3:=ueC q b.p14
   have d3:=udh q b.n0
   have f1:=give98 q duo
   have c0:=uwy q prices
   have c1:=uAgb q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwT (z:=q) e1 c5 f3 b4 b7 c7 c2 b0 b1 (ujR q gFee pos) (ugM q bad) d0 b5 e5 b8 e7 d1 b2 (ubz q pos) d2 b9 b3 d3 f1 c0 c1
   .exact uBwU (z:=q) e1 c5 f3 b4 b7 c7 c9 c3 b0 b1 (ujS q gFee neg) (ugM q bad) d0 b5 e5 b8 e7 d1 b2 c4 d2 b9 b3 d3 f1 c0 c1
theorem uDfj {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d -> 0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 256 d C S74 -> 0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using duo
 have _s0:=by simpa only [q,shift76] using prices
 have _s1:=by simpa only [q,shift76] using spduo
 have _g:=atom12 q gate.cross3
 have _g0:=atom11130 q gate.crossEven73x77
 have _g1:=atom18 q gate.short63
 have _g2:=BF9017 q gate.crossEven75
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
 have e6:=atom11 q gate.crossFour73
 have d6:=atom13 q gate.crossEven73
 have e2:=atom19 q gate.short41b
 have d8:=atom20 q gate.wr72
 have c5:=atom29 q fine256
 have c1:=udf q b.p15
 have c2:=udr q b.p10
 have b0:=ueo q b.p11
 have b8:=ueR q b.p17
 have d1:=uiy q b.r0
 have e1:=uiz q b.r3
 have b1:=um2 q cut
 have b9:=upi q mn
 have b2:=uARu q mFee
 have d2:=uej q band.cc
 have b3:=udW q (le_refl 0)
 have c3:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have c6:=ueb q band.cap
 have b5:=udX q b.p9
 have c8:=udY q b.p16
 have c7:=ud3 q b.p8
 have d9:=uhS q b.p13
 have b6:=ueI q band.xx
 have d7:=ueC q b.p14
 have b7:=udh q b.n0
 have d5:=ueh q b.n1
 have c9:=udt q b.n3
 have e3:=give41 q _s0
 have d0:=uAwn q _s
 have c4:=uAfn q _s
 have d3:=uAwp q _s
 have e4:=uAxZ q _s
 have d4:=uATu q _s0
 have c0:=uAAs q _s0
 have e0:=uAyV q _s0
 have e5:=uAT4 q _s0
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmG (z:=q) b7 (by change (-1)*q.dt<=0;norm_num[q]) e2 c5 c1 c2 b0 b8 b1 b9 b2 (ujL q gFee pos) (ugS q bad) b3 b4 c6 b5 c7 b6 c9 e3 c4 c0
  .exact uBmH (z:=q) d1 c8 b7 (by change (-1)*q.dt<=0;norm_num[q]) e2 c5 c1 c2 b0 b8 b1 b9 b2 (ujM q gFee neg) (ugS q bad) b3 b4 c6 b5 c7 b6 c9 e3 c4 c0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmI (z:=q) b8 (give25 q _s0) (by change (-1)*q.dt<=0;norm_num[q]) (LF6082 q _s) b6 (give27 q _s0) c0 _g1 c5 (uAAw q _s0) (BF9032 q band) d8 c1 c2 b0 b1 b9 b2 (ujL q gFee pos) (uf9 q bad) b3 c3 b4 b5 (ubz q pos) c7 b7 d5 d0 d3
  .exact uBmJ (z:=q) (give25 q _s0) (by change (-1)*q.dt<=0;norm_num[q]) (LF6082 q _s) b6 (give27 q _s0) c0 c5 (uAAw q _s0) (BF9032 q band) d8 c1 c2 b0 b8 b1 b2 (ujM q gFee neg) (uf9 q bad) d2 b3 c3 b4 b5 c7 b7 d5 d0 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmL (z:=q) _g b8 d2 (uiN q b.p16) (LF6185 q _s) (usA q geo.tr.2) (u2A q geo.tr.1) (uAFE q band) d5 (LF6137 q _s) c6 c0 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) d6 (atom34 q bad) c1 c2 b0 b1 b9 b2 (ujL q gFee pos) b3 c3 b4 b5 (ubz q pos) c7 b6 d7 b7 c9 c4 d4
  .exact uBmM (z:=q) (payR700068 q _s0) (payR950004 q gate.ex78x4) _g0 d5 (LF6185 q _s) (LF6137 q _s) c6 c0 d6 (atom34 q bad) c1 c2 b0 b8 d1 b1 b9 b2 (ujM q gFee neg) b3 c3 b4 b5 c8 b6 d7 b7 c9 c4 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmN (z:=q) (uiy q b.r0) (payR1400000 q gate.short41b) (payR1651460 q _s0) (payR1651461 q _s) (udY q b.p16) (payR950017 q gate.ex78x17) (BF9032 q band) _g1 c5 b8 d2 (uiN q b.p16) (give27 q _s0) (LF6075 q _s0) (usA q geo.tr.2) (u2A q geo.tr.1) (uAFE q band) (LF6082 q _s) b7 (by change (-1)*q.dt<=0;norm_num[q]) d8 c1 c2 b0 b1 b9 b2 (ujL q gFee pos) (ugA q bad) b3 c3 b4 c6 b5 (ubz q pos) c7 b6 d0 c4 d3 c0
  .exact uBmO (z:=q) (payR1400000 q gate.short41b) (payR1651460 q _s0) (payR1651461 q _s) (payR950017 q gate.ex78x17) _g1 c5 d1 d2 c8 (give25 q _s0) (give27 q _s0) (LF6075 q _s0) (uCFE q band) (uAFE q band) (LF6082 q _s) b9 (by change (-1)*q.dt<=0;norm_num[q]) d8 c1 c2 b0 b8 b1 b2 (ujM q gFee neg) (ugA q bad) b3 c3 b4 c6 b5 c7 b6 b7 d0 c4 d3 c0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmP (z:=q) (payR700068 q _s0) c5 d2 (uf5 q (le_refl 0)) (give25 q _s0) (give27 q _s0) (uAAw q _s0) (LF6075 q _s0) (uCFE q band) (uAFE q band) (LF6180 q _s) (LF6082 q _s) _g (uoP q b.r1) c6 c8 d9 c0 _g3 d6 c1 c2 b0 b8 b1 b9 b2 (ujL q gFee pos) (ugL q bad) b3 c3 b4 b5 c7 b6 b7 d0 c4 d3
  .exact uBmQ (z:=q) (payR700068 q _s0) c5 b9 (uf5 q (le_refl 0)) (give25 q _s0) (give27 q _s0) (uAAw q _s0) (LF6075 q _s0) (uCFE q band) (uAFE q band) (LF6180 q _s) (LF6082 q _s) _g (uoP q b.r1) c6 c8 d9 c0 _g3 d6 c1 c2 b0 b8 b1 b2 (ujM q gFee neg) (ugL q bad) d2 b3 c3 b4 b5 c7 b6 b7 d0 c4 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmR (z:=q) c5 b8 d2 (uf5 q (le_refl 0)) (uiN q b.p16) d5 _g0 (usA q geo.tr.2) (u2A q geo.tr.1) (uAes q band) (uAFE q band) c6 c0 (LF6180 q _s) (LF6185 q _s) (LF6137 q _s) _g2 _g (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) d6 c1 c2 b0 b1 b9 b2 (ujL q gFee pos) (ugK q bad) b3 c3 b4 b5 (ubz q pos) c7 b6 d7 b7 c9 c4 d4
  .exact uBmS (z:=q) c5 d2 (uf5 q (le_refl 0)) (uiN q b.p16) d5 (give25 q _s0) (give27 q _s0) _g0 (uAAn q geo.tr.2) (u2A q geo.tr.1) (uAes q band) (uCFE q band) (uAeu q geo.tr.1) (uAFE q band) (BF18176 q gate.crossEven75x77) c6 c0 (LF6180 q _s) (LF6185 q _s) (LF6137 q _s) _g2 _g d6 c1 c2 b0 b8 d1 b1 b9 b2 (ujM q gFee neg) (ugK q bad) b3 c3 b4 b5 c8 b6 d7 b7 c9 c4 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmT (z:=q) (payR1651460 q _s0) (payR700068 q _s0) (payR950005 q gate.ex78x5) _g0 c5 (LF6137 q _s) _g c6 c0 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) d6 c1 c2 b0 b1 b9 b2 (ujL q gFee pos) (ugJ q bad) b3 c3 b4 b5 (ubz q pos) c7 b6 d7 b7 c9 c4 d4
  .exact uBmU (z:=q) d5 (LF6082 q _s) (LF6185 q _s) (uCFE q band) (uAFE q band) c5 d2 (LF6137 q _s) _g c6 c0 d6 c1 c2 b0 b8 d1 b1 b9 b2 (ujM q gFee neg) (ugJ q bad) b3 c3 b4 b5 c8 b6 d7 b7 c9 c4 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmW (z:=q) b8 c5 (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (LF6082 q _s) (LF6075 q _s0) (give25 q _s0) d2 (give27 q _s0) (ug9 q b.p12) (uoP q b.r1) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9032 q band) (BF9033 q band) c6 c0 (by change (-1)*q.dt<=0;norm_num[q]) d8 c1 c2 b0 b1 b9 b2 (ujL q gFee pos) (ugC q bad) b3 c3 b4 b5 (ubz q pos) c7 b6 b7 d0 c4 d3
  .exact uBmX (z:=q) (payR1400000 q gate.short41b) (payR1849420 q _s0) (payR950015 q gate.ex78x15) (give25 q _s0) (LF6170 q _s) c5 (BF9032 q band) d1 b9 c6 c8 c0 (by change (-1)*q.dt<=0;norm_num[q]) d8 c1 c2 b0 b8 b1 b2 (ujM q gFee neg) (ugC q bad) d2 b3 c3 b4 b5 c7 b6 b7 d0 c4 d3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBmY (z:=q) d4 (LF6137 q _s) d3 (LF5193 q _s) d6 c5 b0 b8 d1 b1 b9 b2 (ujL q gFee pos) (ugE q bad) b3 b4 b5 (ubz q pos) c8 b6 b7 c9 d0 c4 c0 e0
  .exact uBmZ (z:=q) d4 (LF6137 q _s) d3 (LF5193 q _s) d6 c5 b0 b8 d1 e1 b1 b9 b2 (ujM q gFee neg) (ugE q bad) b3 b4 b5 c8 d9 b6 b7 c9 d0 c4 c0 e0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtv (z:=q) c1 c2 c9 e2 c5 b0 b8 d1 b1 b9 b2 (ujL q gFee pos) (ugB q bad) b3 b4 b5 (ubz q pos) c8 b6 b7 e4 c0 e0 e5
  .exact uBtw (z:=q) c9 e2 c5 b0 b8 d1 e1 b1 b9 b2 (ujM q gFee neg) (ugB q bad) b3 b4 b5 c8 d9 b6 b7 e4 c0 e0 e5
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBma (z:=q) (payR1651461 q _s) (ueb q band.cap) (LF6082 q _s) (payR950017 q gate.ex78x17) b8 _g1 c5 b6 _g4 (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (by change (-1)*q.dt<=0;norm_num[q]) (LF5193 q _s) (LF5216 q _s1) d8 c1 c2 b0 b1 b9 b2 (ujL q gFee pos) (uhRWide q b.n3 badx6) b3 c3 b4 b5 (ubz q pos) c7 b7 d5 d0 d3
  .exact uBmb (z:=q) (payR1651460 q _s0) (payR1651461 q _s) (LF6082 q _s) (payR950017 q gate.ex78x17) (BF9032 q band) _g1 c5 b6 _g4 (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (by change (-1)*q.dt<=0;norm_num[q]) (LF5193 q _s) (LF5216 q _s1) d8 c1 c2 b0 b8 b1 b2 (ujM q gFee neg) (uhRWide q b.n3 badx6) d2 b3 c3 b4 b5 c7 b7 d5 d0 d3
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBmc (z:=q) c1 c2 d4 (uAAw q _s0) (LF6082 q _s) (LF6137 q _s) c6 c7 d6 c5 b0 b8 d1 b1 b9 b2 (ujL q gFee pos) (ugj q badL) b3 c3 b4 b5 (ubz q pos) c8 b6 b7 c9 d0 c4 c0
  .exact uBmd (z:=q) d4 (uAAw q _s0) (LF6082 q _s) (LF6137 q _s) c6 d6 c5 b0 b8 d1 e1 b1 b9 b2 (ujM q gFee neg) (ugj q badL) b3 c3 b4 b5 c8 d9 b6 b7 c9 d0 c4 c0
theorem uCYW {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d -> 0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 256 d C S74 -> 0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 256 d C -> 0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have g3:=atom10 q gate.crossFour68
 have c8:=atom19 q gate.short41b
 have c4:=atom29 q fine256
 have b0:=udf q b.p15
 have d2:=ue8 q r.r3
 have b5:=udr q b.p10
 have f0:=ug9 q b.p12
 have c5:=ud8 q r.r0
 have d3:=uen q r.r4
 have c9:=ueo q b.p11
 have c6:=ueR q b.p17
 have d4:=ueE q r.r6
 have b1:=um2 q cut
 have b9:=upi q mn
 have b6:=uARu q mFee
 have d5:=uej q band.cc
 have b7:=udW q r.dn
 have e5:=ujr q hoff
 have d9:=uf5 q r.tn
 have f4:=ugu q r.ht
 have c3:=udy q r.un
 have g6:=ujs q r.ixn
 have f5:=ufd q r.ha
 have c0:=ueb q band.cap
 have f7:=ufe q r.sn
 have b2:=udX q b.p9
 have d0:=udY q b.p16
 have f8:=uiN q b.p16
 have c1:=ud3 q b.p8
 have f9:=ujf q b.p13
 have b3:=ueI q band.xx
 have d7:=ueC q b.p14
 have e6:=ug5 q rfl
 have b8:=udh q b.n0
 have c2:=ueh q b.n1
 have b4:=udt q b.n3
 have g0:=uAwn q duo
 have e0:=uAfn q duo
 have g1:=uAwp q duo
 have e7:=uAw9 q duo
 have e1:=uAxL q duo
 have e2:=uAxM q duo
 have e8:=uAxj q duo
 have c7:=uAAs q prices
 have e9:=uAyL q duo
 have g2:=uAyV q prices
 have d8:=uAzM q duo
 have d1:=uAFG q band
 have g9:=uATc q geo.tr.2
 have e4:=uCFA q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBwV (z:=q) _g0 b3 (give27 q prices) (give25 q prices) b6 (LF6082 q duo) d1 g3 c8 c4 b0 d2 d3 b1 b9 (ujL q gFee pos) (ugDOld77 q mv.tn bad) f4 c3 f5 c0 f7 b2 (ubz q pos) b8 c2 b4 g2
  .exact uBwW (z:=q) _g0 b3 (give27 q prices) (give25 q prices) b6 (LF6082 q duo) d1 g3 c8 c4 b0 d2 c5 d3 d4 b1 b9 (ujM q gFee neg) (ugDOld77 q mv.tn bad) f4 c3 f5 c0 f7 b2 d0 b8 c2 b4 g2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBwX (z:=q) c8 b0 b5 c9 c6 b1 b9 (ujL q gFee pos) (ugb q bad) b7 e5 d9 c0 b2 c1 b3 e6 c2 b4 c7
  .exact uBwY (z:=q) c8 b0 b5 c9 c6 d4 b1 b9 (ujM q gFee neg) (ugb q bad) b7 d9 c3 g6 c0 b2 d0 b3 c2 b4 c7
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBwZ (z:=q) (LF5192 q duo) (LF6082 q duo) e4 f0 f8 f9 (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (give25 q prices) (uAzJ q prices) e4 c8 c4 b0 b5 c9 c6 b1 b9 b6 (ujL q gFee pos) d5 b7 e5 d9 c3 c0 b2 (ubz q pos) c1 b3 d7 e6 b8 c2 b4 g0 e0 g1 e7 e1 e8 c7 e9 d8 d1 (uhm q ⟨ht,bad⟩)
  .exact uBwa (z:=q) (uoP q b.r1) (LF6082 q duo) (uiy q b.r0) d1 (BF9033 q band) b4 (uAAw q prices) (LF5192 q duo) (LF5193 q duo) g0 c8 c4 b0 b5 f0 c9 c6 b1 b9 b6 (ujM q gFee neg) d5 b7 e5 d9 c3 c0 b2 (u6I q neg) d0 f8 c1 f9 b3 d7 e6 b8 c2 g1 e1 e2 c7 d8 e4 g9 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=uCFA q geo.tr.1
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have g4:=atom17 q failB
   have c4:=atom29 q fine256
   have b0:=udf q b.p15
   have d2:=ue8 q r.r3
   have b5:=udr q b.p10
   have c5:=ud8 q r.r0
   have d3:=uen q r.r4
   have b1:=um2 q cut
   have b6:=uARu q mFee
   have f1:=uft q boost0
   have d5:=uej q band.cc
   have b7:=udW q r.dn
   have f2:=uiY q bound
   have f3:=uid q gm
   have g5:=uiE q gn
   have d6:=ug3 q jn
   have g7:=umJ q ln
   have f6:=uge q lm
   have b2:=udX q b.p9
   have c1:=ud3 q b.p8
   have b3:=ueI q band.xx
   have d7:=ueC q b.p14
   have b8:=udh q b.n0
   have c2:=ueh q b.n1
   have b4:=udt q b.n3
   have e7:=uAw9 q duo
   have e1:=uAxL q duo
   have e2:=uAxM q duo
   have g8:=uAxZ q duo
   have e8:=uAxj q duo
   have e9:=uAyL q duo
   have e3:=uAyv q duo
   have d8:=uAzM q duo
   have d1:=uAFG q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwb (z:=q) (LF6082 q duo) _g (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) (give27 q prices) (LF5192 q duo) (ueE q r.r6) (upi q (by have v75:=band.mn;norm_num at v75;exact v75)) (udY q b.p16) (by change (232783872+((-208)*q.x10+((-228)*q.x14+((-253)*q.x15+((-380)*q.x17+(132*q.x18+((-6)*q.x19+((-1040)*q.x4+((-1040)*q.x5+1040*q.x6)))))))))<=0;dsimp only [q];have r75:=ri;unfold ufj qDegree uDegree yDegree at r75;linarith only [r75]) (LF5193 q duo) (uAAs q prices) (ufd q r.ha) (ufe q r.sn) _g (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) g4 c4 b0 d2 b5 c5 d3 b1 b6 (ujL q gFee pos) f1 d5 b7 f2 f3 g5 d6 f6 b2 c1 b3 d7 b8 c2 b4 e7 e2 g8 e8 e9 e3 d8 d1
   .exact uBwc (z:=q) (payR1500019 q failB) (payR700305 q prices) (uAAs q prices) (atom2 q bad3) f6 d8 (atom4817 q failB) (atom4818 q bad8) d3 c4 (uf5 q r.tn) (ueb q band.cap) (atom6 q bad6) (atom7 q bad7) (LF5192 q duo) (atom3 q bad4) g4 b0 d2 b5 c5 b1 b6 (ujM q gFee neg) f1 d5 b7 f2 f3 d6 g7 b2 (u6I q neg) c1 b3 d7 b8 c2 b4 e1 e2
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
   have c8:=atom19 q gate.short41b
   have c4:=atom29 q fine256
   have b0:=udf q b.p15
   have b5:=udr q b.p10
   have c5:=ud8 q r.r0
   have c9:=ueo q b.p11
   have c6:=ueR q b.p17
   have d4:=ueE q r.r6
   have b1:=um2 q cut
   have b9:=upi q mn
   have b6:=uARu q mFee
   have b7:=udW q r.dn
   have c3:=udy q r.un
   have d6:=ug3 q jn
   have c0:=ueb q band.cap
   have b2:=udX q b.p9
   have d0:=udY q b.p16
   have c1:=ud3 q b.p8
   have b3:=ueI q band.xx
   have b8:=udh q b.n0
   have b4:=udt q b.n3
   have e0:=uAfn q duo
   have c7:=uAAs q prices
   have e3:=uAyv q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBwd (z:=q) (ue8 q r.r3) (uen q r.r4) d4 (uft q boost0) (ujr q hoff) (ufd q r.ha) (ufe q r.sn) d0 (ug5 q rfl) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) c8 c4 b0 b5 c5 c9 c6 b1 b9 b6 (ujL q gFee pos) (ugM q bad) b7 c3 d6 c0 b2 c1 b3 b8 b4 e0 c7 e3
   .exact uBwe (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (uf5 q r.tn) (ufd q r.ha) (ufe q r.sn) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) c8 c4 b0 b5 c5 c6 d4 b1 b9 b6 (ujM q gFee neg) (ugM q bad) b7 c3 d6 c0 b2 d0 c1 b3 b8 b4 e0 c7 e3
end ProximityPrize.SubmissionBinaryLower.ucl
