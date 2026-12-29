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
import ProximityPrize.SubmissionBinaryLower.TZH4New66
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
import ProximityPrize.SubmissionBinaryLower.G5Gates77Bridge
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
private theorem wcc (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem uDfu {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 64 d C S74->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 64 d C->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Fits60 x z:=by
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a65:=wmZ q triple
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a143:=ume q cut
 have a144:=uph q mn
 have a159:=usm q cutX
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a551:=XmF q (by simpa only [q,wcc] using duo)
 have a558:=uAwq q (by simpa only [q,wcc] using duo)
 have a714:=quM q (by simpa only [q,wcc] using prices)
 have a728:=uwx q (by simpa only [q,wcc] using prices)
 have a777:=uAgA q (by simpa only [q,wcc] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp2 (z:=q) a19 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) (ugS q bad) a294 a300 a302 a307 a320 a331 a350 a551 a728
  ·exact uBp3 (z:=q) a19 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (ugS q bad) a294 a300 a302 a307 a320 a327 a350 a551 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp5 (z:=q) a349 a714 a298 (ueC q b.p14) (wky q band) (wkt q band) (wfk q gate.short63) (zvz q (by simpa only [q,wcc] using prices)) a20 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) (uf9 q bad) a294 a300 a302 a307 a320 a331 a348 a558 a728
  ·exact uBp6 (z:=q) a349 a714 a298 (ueC q b.p14) (wky q band) (wkt q band) (wfk q gate.short63) (zvz q (by simpa only [q,wcc] using prices)) a20 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (uf9 q bad) a294 a300 a302 a307 a320 a327 a348 a558 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp7 (z:=q) a13 (weX q bad) a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) a294 a300 a302 a320 a331 a348 a350 a551 a728 a777
  ·exact uBp8 (z:=q) a13 (weX q bad) a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) a294 a300 a302 a320 a327 a348 a350 a551 a728 a777
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp9 (z:=q) ⟨⟨⟨(wg1 q gate.crossPlus73),(zU5 q (by simpa only [q,wcc] using prices))⟩,⟨(ueC q b.p14),⟨(g5ofgplain_hz q b.hz),a714⟩⟩⟩,(zEd q band)⟩ a20 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) (ugA q bad) a294 a298 a302 a307 a320 a331 a348 a551 a728
  ·exact uBqA (z:=q) ⟨⟨⟨(wg1 q gate.crossPlus73),(zU5 q (by simpa only [q,wcc] using prices))⟩,⟨(ueC q b.p14),(g5ofgplain_hz q b.hz)⟩⟩,(zEd q band)⟩ a20 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (ugA q bad) a294 a298 a302 a307 a320 a327 a348 a551 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqB (z:=q) ⟨(zvz q (by simpa only [q,wcc] using prices)),a300⟩ a12 (uoP q b.r1) a298 a327 a333 a349 (wcX q gate.crossFour73) a13 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) (ugL q bad) a294 a302 a307 a320 a331 a348 a551 a558 a728
  ·exact uBqC (z:=q) ⟨(zvz q (by simpa only [q,wcc] using prices)),a300⟩ a12 (uoP q b.r1) a298 a331 a333 a349 (wcX q gate.crossFour73) a13 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (ugL q bad) a294 a302 a307 a320 a327 a348 a551 a558 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqD (z:=q) a13 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) (ugK77_weak q bad) a294 a300 a302 a320 a331 a348 a350 a551 a728 a777
  ·exact uBqE (z:=q) a13 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (ugK77_weak q bad) a294 a300 a302 a320 a327 a348 a350 a551 a728 a777
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqG (z:=q) a13 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) (ugJ77_weak q bad) a294 a300 a302 a320 a331 a348 a350 a551 a728 a777
  ·exact uBqH (z:=q) a13 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (ugJ77_weak q bad) a294 a300 a302 a320 a327 a348 a350 a551 a728 a777
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqI (z:=q) a130 (wky q band) (wkt q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zCI q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zCI q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr (qCl q J75 jf75 (by simpa only [q,wcc] using jp75)))) a20 a65 a115 a118 a127 a143 a144 a159 (ui2 q gFee pos) (ugC q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a551 a728
  ·exact uBqJ (z:=q) (wky q band) (wkt q band) (zka q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zCI q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (zCI q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,wcc] using tp75))) | z =>exact (Or.inr (qCl q J75 jf75 (by simpa only [q,wcc] using jp75)))) a20 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (ugC q bad) a294 a300 a302 a307 a320 a327 a348 a551 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqK (z:=q) a115 a118 a349 a12 a13 a65 a127 a130 a134 a143 a144 a159 (ui2 q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a348 a350 a558 a714 a728
  ·exact uBqL (z:=q) a349 a12 a13 a65 a127 a130 a134 a140 a143 a144 a159 (ui3 q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a348 a350 a558 a714 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtg (z:=q) a19 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui2 q gFee pos) (ugB q bad) a294 a300 a302 a320 a327 a348 a350 a714 a728
  ·exact uAth (z:=q) a19 a65 a127 a130 a134 a140 a143 a144 a159 (ui3 q gFee neg) (ugB q bad) a294 a300 a302 a320 a327 a333 a348 a350 a714 a728
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqM (z:=q) ⟨⟨⟨⟨a20,a65⟩,⟨(wg1 q gate.crossPlus73),⟨(zU3 q (by simpa only [q,wcc] using spduo)),a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨a115,⟨a118,a320⟩⟩⟩⟩,⟨⟨⟨a294,a302⟩,⟨a143,⟨a144,a159⟩⟩⟩,⟨⟨a728,⟨(ui2 q gFee pos),(qWf q (by simpa only [q,wcc] using prices))⟩⟩,⟨(g3variation q bad).2.1,⟨(g3variation q bad).1,a714⟩⟩⟩⟩⟩
  ·exact uBqN (z:=q) ⟨⟨⟨⟨a20,a65⟩,⟨(wg1 q gate.crossPlus73),⟨(zU3 q (by simpa only [q,wcc] using spduo)),a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨a115,⟨a118,a320⟩⟩⟩⟩,⟨⟨⟨a294,a302⟩,⟨a143,⟨a144,a159⟩⟩⟩,⟨⟨a728,⟨(ui3 q gFee neg),(qWf q (by simpa only [q,wcc] using prices))⟩⟩,⟨(g3variation q bad).2.1,⟨(g3variation q bad).1,a714⟩⟩⟩⟩⟩
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqO (z:=q) a777 (by change q.dt<=0;norm_num[q]) a12 a13 a65 a127 a130 a134 a143 a144 a159 (ui2 q gFee pos) (ugj q badL) a294 a302 a320 (ubz q pos) a327 a348 a350 a558 a714 a728
  ·exact uBqP (z:=q) a349 a777 (by change q.dt<=0;norm_num[q]) a12 a13 a65 a127 a130 a134 a140 a143 a144 a159 (ui3 q gFee neg) (ugj q badL) a294 a302 a320 a327 a333 a348 a350 a558 a714 a728
theorem uCYh {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 64 d C S74->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 64 d C->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=wei q gate.crossFour68
 have a19:=wdN q gate.short41b
 have a65:=wmZ q triple
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a143:=ume q cut
 have a144:=uph q mn
 have a159:=usm q cutX
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a558:=uAwq q duo
 have a583:=uCKA q duo
 have a641:=uAfw q duo
 have a728:=uwx q prices
 have a991:=uyj q geo.tr.1
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtx (z:=q) a10 a19 a65 a115 a117 a125 a126 a133 a143 a144 (ui2 q gFee pos) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a728
  ·exact uAty (z:=q) a10 a19 a65 a115 a117 a125 a126 a133 a143 a144 (ui3 q gFee neg) (ugD q bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBx2 (z:=q) a19 a65 a115 a118 a127 a130 a143 a144 (ui2 q gFee pos) (ugb q bad) a294 a298 a302 a307 a320 a331 a349 a350 a728
  ·exact uAtw (z:=q) a19 a65 a115 a118 a127 a130 a133 a143 a144 (ui3 q gFee neg) (ugb q bad) a294 a297 a298 a304 a307 a320 a327 a346 a349 a350 a728
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBx3 (z:=q) ⟨⟨⟨⟨⟨⟨a65,⟨a641,(zvz q prices)⟩⟩,⟨a307,⟨a331,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨⟨a118,a350⟩,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨(g5ofgplain_p14 q b.p14),a302⟩⟩,⟨a346,⟨a349,a298⟩⟩⟩,⟨⟨a293,⟨a143,a144⟩⟩,⟨⟨a159,a297⟩,⟨a728,(ui2 q gFee pos)⟩⟩⟩⟩⟩,(uhm q ⟨ht,bad⟩)⟩,⟨(g5bandg5D120 q band),(g5bandg5D204 q band)⟩⟩
  ·exact uBx4 (z:=q) ⟨⟨⟨⟨⟨a65,⟨a641,(zvz q prices)⟩⟩,⟨a327,⟨a307,a127⟩⟩⟩,⟨⟨a130,⟨a115,a118⟩⟩,⟨a350,⟨a337,a320⟩⟩⟩⟩,⟨⟨⟨a294,⟨(g5ofgplain_p14 q b.p14),a302⟩⟩,⟨(by change q.dt<=0;dsimp only [q];linarith only [ht]),⟨a349,a293⟩⟩⟩,⟨⟨(uiy q b.r0),⟨a143,a144⟩⟩,⟨a159,⟨a728,(ui3 q gFee neg)⟩⟩⟩⟩⟩,⟨(uhm q ⟨ht,bad⟩),(g5bandg5D204 q band)⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=wef q failB
   have a65:=wmZ q triple
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a143:=ume q cut
   have a144:=uph q mn
   have a159:=usm q cutX
   have a285:=uft q boost0
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a641:=uAfw q duo
   have a728:=uwx q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBx5 (z:=q) (ug9 q b.p12) (wdN q gate.short41b) (uej q band.cc) (ueI q band.xx) (wr6 q fit.volume) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (wiv q geo.tr.1) a126 (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (wnp q bad5) (XmF q duo) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (wcX q gate.crossFour73) (udW q r.dn) (uCKA q duo) (zin q bad1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (qaV q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (qaV q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z =>exact (Or.inr (xal q J75 jf75 jp75))) (wiC q bad3) (wg9 q bad6) (whI q bad7) a17 a65 a115 a117 a118 a125 a143 a144 a159 (ui2 q gFee pos) a285 a295 a296 a306 a311 a320 (ubz q pos) a331 a348 a349 a350 a641 a728
   ·exact uBx6 (z:=q) (uej q band.cc) (udW q r.dn) (ueb q band.cap) a331 (ueI q band.xx) (wnp q bad5) (XmF q duo) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (wei q gate.crossFour68) (wr6 q fit.volume) (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) (zin q bad1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (qaV q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d =>obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (qaV q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z =>exact (Or.inr (xal q J75 jf75 jp75))) (wiC q bad3) (wg9 q bad6) (whI q bad7) a17 a65 a115 a117 a118 a125 a126 a133 a143 a144 a159 (ui3 q gFee neg) a285 a295 a296 a306 a311 a320 a327 a348 a349 a350 a641 a728
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have a10:=wei q gate.crossFour68
   have a65:=wmZ q triple
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a143:=ume q cut
   have a144:=uph q mn
   have a159:=usm q cutX
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a304:=ujs q r.ixn
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a551:=XmF q duo
   have a641:=uAfw q duo
   have a728:=uwx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBx7 (z:=q) a10 a65 a115 a118 a125 a127 a130 a143 a144 a159 (ui2 q gFee pos) (ugM q bad) a294 a301 a302 a306 a307 a320 a331 a348 a350 a551 a641 a728
   ·exact uBx8 (z:=q) a10 a65 a115 a118 a127 a130 a133 a143 a144 a159 (ui3 q gFee neg) (ugM q bad) a294 a301 a302 a304 a306 a307 a320 a327 a348 a350 a551 a641 a728
theorem uDgk {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23))
 :Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a9:=wg1 q gate.crossPlus73
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a30:=wic q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a189:=um4 q cut
 have a190:=unM q mn
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a499:=uAfk q (by simpa only [q,wcc] using prices)
 have a523:=uCJR q (by simpa only [q,wcc] using prices)
 have a524:=uAfl q (by simpa only [q,wcc] using prices)
 have a533:=uCJX q (by simpa only [q,wcc] using prices) rfl
 have a613:=uCKT q (by simpa only [q,wcc] using prices)
 have a746:=uCLU q (by simpa only [q,wcc] using prices)
 have a875:=uAyn q (by simpa only [q,wcc] using prices)
 have a944:=Vnp q (by simpa only [q,wcc] using prices)
 have a1115:=uAvf q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqR (z:=q) a19 a30 a115 a118 a127 a189 a190 (ugS q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a944
  ·exact uBqS (z:=q) a19 a30 a115 a118 a127 a130 a134 a189 a190 (ugS q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqT (z:=q) a30 a349 a613 (wzu q (by simpa only [q,wcc] using prices)) a298 a1115 (wfk q gate.short63) a20 a115 a118 a127 a189 a190 (uf9 q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a523 a524
  ·exact uBqU (z:=q) a30 a613 a944 (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) a298 a349 (wzu q (by simpa only [q,wcc] using prices)) a1115 (wfk q gate.short63) a20 a115 a118 a127 a130 a134 a189 a190 (uf9 q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a523 a524
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqV (z:=q) a13 a30 (weX q bad) a115 a118 a127 a189 a190 a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a746 a944
  ·exact uBqW (z:=q) a13 a30 (weX q bad) a115 a118 a127 a130 a134 a189 a190 a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a746 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqX (z:=q) ⟨a9,⟨a347,(zgM q (by simpa only [q,wcc] using prices))⟩⟩ (wfk q gate.short63) a613 (wzu q (by simpa only [q,wcc] using prices)) a20 a30 a115 a118 a127 a189 a190 (ugA q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a523 a944
  ·exact uBqY (z:=q) ⟨a9,⟨a347,(zgM q (by simpa only [q,wcc] using prices))⟩⟩ (wfk q gate.short63) a613 (wzu q (by simpa only [q,wcc] using prices)) a20 a30 a115 a118 a127 a130 a134 a189 a190 (ugA q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a523 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqZ (z:=q) a298 (wzu q (by simpa only [q,wcc] using prices)) (wdJ q gate.cross3) (zgM q (by simpa only [q,wcc] using prices)) (wcX q gate.crossFour73) a13 a115 a118 a127 a189 a190 (ugL q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a499 a523 a944
  ·let wG1269:=(g5NeedG1269_of_g77 ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(x 1),0,0,0,0,0,0,0,0,0,0,0,0,z,(x 4),(x 5),(x 6),0,0,0⟩ gate.g77)
   exact uBqa (z:=q) ⟨wG1269.1,wG1269.2⟩ a298 (wzu q (by simpa only [q,wcc] using prices)) (wdJ q gate.cross3) (zgM q (by simpa only [q,wcc] using prices)) (wcX q gate.crossFour73) a13 a115 a118 a127 a130 a134 a189 a190 (ugL q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a499 a523 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqc (z:=q) a13 a30 a115 a118 a127 a189 a190 (ugK77_weak q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a746 a944
  ·exact uBqd (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ugK77_weak q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a746 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqe (z:=q) a13 a30 a115 a118 a127 a189 a190 (ugJ77_weak q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a746 a944
  ·exact uBqf (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ugJ77_weak q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a746 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqg (z:=q) a20 a30 a115 a118 a127 a189 a190 (ugC q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a944
  ·exact uBqh (z:=q) a20 a30 a115 a118 a127 a130 a134 a189 a190 (ugC q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqi (z:=q) a349 a746 (zgM q (by simpa only [q,wcc] using prices)) a13 a127 a130 a134 a189 a190 (ugE q bad) a294 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a348 a350 a499 a523 a875 a944
  ·exact uBqj (z:=q) a298 a341 (wzu q (by simpa only [q,wcc] using prices)) a349 a746 (zgM q (by simpa only [q,wcc] using prices)) a13 a127 a130 a134 a140 a189 a190 (ugE q bad) a294 a302 a307 (ues q fee neg) a320 a327 a333 a337 a348 a350 a499 a523 a875 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuH (z:=q) (wcX q gate.crossFour73) a298 (zgM q (by simpa only [q,wcc] using prices)) a10 a19 a127 a130 a134 a189 a190 (ugB q bad) a294 a302 (uer q fee pos) (ubz q pos) a327 a337 a347 a348 a349 a350 a499 a613 a944
  ·exact uBuI (z:=q) (wzu q (by simpa only [q,wcc] using prices)) (wcX q gate.crossFour73) a298 a523 (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (zgM q (by simpa only [q,wcc] using prices)) a10 a19 a130 a140 a189 a190 (ugB q bad) a294 a302 (ues q fee neg) a327 a333 a337 a347 a348 a349 a350 a499 a524 a613 a944
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqk (z:=q) ⟨⟨a130,(g3variation q bad).2.1⟩,⟨(g3variation q bad).1,⟨a613,(wzu q (by simpa only [q,wcc] using prices))⟩⟩⟩ (wfk q gate.short63) a298 a523 a944 (xVt q (by simpa only [q,wcc] using spprices)) (zgM q (by simpa only [q,wcc] using prices)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a20 a115 a118 a127 a189 a190 (wet q b.n3 badx6) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a524
  ·exact uBql (z:=q) (wfk q gate.short63) a190 a298 a523 (xVt q (by simpa only [q,wcc] using spprices)) (zgM q (by simpa only [q,wcc] using prices)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (wfc q b.n3 badx23) a9 a20 a115 a118 a127 a130 a189 (wet q b.n3 badx6) a294 a300 a302 (ues q fee neg) a320 a331 a337 a341 a346 a348 a349 a499 a524 a533 a613 a944 a1115
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqn (z:=q) a341 (wzu q (by simpa only [q,wcc] using prices)) a349 a746 (zgM q (by simpa only [q,wcc] using prices)) a13 a127 a130 a189 a190 (ugj q badL) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a350 a499 a523 a875 a944
  ·exact uBqo (z:=q) (wdJ q gate.cross3) a341 (wzu q (by simpa only [q,wcc] using prices)) a349 a746 (zgM q (by simpa only [q,wcc] using prices)) a13 a127 a130 a134 a140 a189 a190 (ugj q badL) a294 a300 a302 (ues q fee neg) a320 a327 a333 a337 a348 a350 a499 a523 a524 a944
theorem uCYs {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23))
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=wcX q gate.crossFour73
 have a19:=wdN q gate.short41b
 have a30:=wic q fine512
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a189:=um4 q cut
 have a190:=unM q mn
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a499:=uAfk q prices
 have a524:=uAfl q prices
 have a804:=uAgB q prices
 have a875:=uAyn q prices
 have a944:=Vnp q prices
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBx9 (z:=q) (wzu q prices) (wu3 q band) (wcX q gate.crossFour73) a30 a115 a117 a118 a126 a189 a190 (ugD q bad) a294 a301 a302 (uer q fee pos) a320 (ubz q pos) a337 a341 a348 a349 a875 a944
  ·let wG398:=(ex.G398 badSpan)
   exact uByA (z:=q) ⟨⟨⟨⟨⟨(wcX q gate.crossFour73),⟨a875,a327⟩⟩,⟨a348,⟨a115,a350⟩⟩⟩,⟨⟨a337,⟨a320,a294⟩⟩,⟨a341,⟨a302,a349⟩⟩⟩⟩,⟨⟨⟨a133,⟨a305,a313⟩⟩,⟨a126,⟨a117,a125⟩⟩⟩,⟨⟨a189,⟨(ues q fee neg),a301⟩⟩,⟨⟨(ugD q bad),(wzu q prices)⟩,⟨a944,(zgM q prices)⟩⟩⟩⟩⟩,⟨(wu3 q band),wG398⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByB (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugb q bad) a294 a297 a298 a307 (uer q fee pos) a320 a331 a337 a341 a346 a349 a350 a944
  ·exact uByC (z:=q) a19 a30 a115 a118 a127 a130 a133 a189 (ugb q bad) a294 a297 a298 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a349 a350 a944
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByD (z:=q) ⟨⟨⟨⟨⟨a19,⟨a30,a804⟩⟩,⟨a331,⟨a127,a115⟩⟩⟩,⟨⟨a118,⟨a350,a337⟩⟩,⟨a320,⟨a294,a341⟩⟩⟩⟩,⟨⟨⟨a302,⟨(ubz q pos),a346⟩⟩,⟨a349,⟨a298,a190⟩⟩⟩,⟨⟨a189,⟨(uer q fee pos),a297⟩⟩,⟨(xSg q prices),⟨a944,(zgM q prices)⟩⟩⟩⟩⟩,⟨(uhm q ⟨ht,bad⟩),(wu3 q band)⟩⟩
  ·exact uByE (z:=q) a297 a346 (xNI q prices) (wzu q prices) (uiy q b.r0) (uCKT q prices) (by change q.dt<=0;dsimp only [q];linarith only [ht]) (xSg q prices) (zgM q prices) (zeZ q band) a19 a30 a115 a118 a127 a130 a133 a189 a190 a294 a298 a302 a304 (ues q fee neg) a320 a327 a337 a341 a349 a350 a499 a524 a804 a944 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a17:=wef q failB
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a499:=uAfk q prices
   have a524:=uAfl q prices
   have a804:=uAgB q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByF (z:=q) ⟨(g5ofgmove_tn q r.tn),⟨(wix q failB),(zgM q prices)⟩⟩ (wjt q bad4) (wzu q prices) (xTa q prices) (udt q b.n3) (xeR q prices) a126 (wg9 q bad6) (whI q bad7) (Vnp q prices) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (xTN q prices) (wic q fine512) (xWW q prices) (zeZ q band) (zin q bad1) (wiC q bad3) a17 a115 a117 a118 a125 a189 a190 a285 a294 a295 a296 a306 a312 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a499 a524 a804
   ·exact uByG (z:=q) ⟨(g5ofgmove_tn q r.tn),⟨(g5ofgwork3 q ln),(wix q failB)⟩⟩ a331 (wjt q bad4) (wzu q prices) (xTa q prices) (xeR q prices) (udt q b.n3) (wg9 q bad6) (whI q bad7) (xTN q prices) (Vnp q prices) (xWW q prices) (zgM q prices) (zeZ q band) (zin q bad1) (wiC q bad3) a17 a115 a117 a118 a125 a126 a133 a189 a190 a285 a294 a295 a296 a306 a312 (ues q fee neg) a320 a327 a337 a341 a348 a349 a499 a524 a804
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a30:=wic q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a804:=uAgB q prices
   have a944:=Vnp q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByH (z:=q) a17 a19 a30 a115 a117 a125 a126 a189 a190 (ugM q bad) a285 a294 a299 a302 a303 a312 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a804 a944
   ·exact uByI (z:=q) a17 a19 a30 a115 a117 a125 a126 a133 a189 a190 (ugM q bad) a285 a294 a299 a302 a303 a305 a312 a313 (ues q fee neg) a320 a327 a337 a341 a348 a350 a804 a944
theorem FJc {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a28:=wmW q fine128
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a275:=ury q ri
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a355:=jAz q (by simpa only [q,wcc] using prices)
 have a358:=jju q (by simpa only [q,wcc] using prices)
 have a377:=xnQ q (by simpa only [q,wcc] using prices)
 have a561:=uCJq q (by simpa only [q,wcc] using spprices)
 have a571:=uAwr q (by simpa only [q,wcc] using prices)
 have a572:=uCJz q (by simpa only [q,wcc] using prices) rfl (by norm_num [q])
 have a743:=uCLS q (by simpa only [q,wcc] using prices)
 have a873:=uAyl q (by simpa only [q,wcc] using prices)
 have a966:=uml q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1080:=jOU q band
 have a1084:=uAvd q band
 have a1099:=uvs q geo.tr.1
 have a1131:=uCF5 q band
 have a1132:=uCF6 q band
 have a1133:=uCF7 q band
 have a1134:=uCF8 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqp (z:=q) a19 a115 a118 a127 a130 a151 a152 (ugS q bad) a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a348 a350 a377 a571
  ·exact uBqq (z:=q) a19 a115 a118 a127 a130 a134 (ugS q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a377
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqr (z:=q) a18 a1080 (wqu q band) a20 a118 a122 a127 a130 a134 a139 a151 a152 (uf9 q bad) a293 a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a327 a330 a337 a348 a349 a355 a358 a1131 a1099 a1011
  ·exact uBqs (z:=q) a18 (zK9 q band) a20 a115 a118 a127 a130 a134 a151 (uf9 q bad) a293 a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a349 a355 a358 a1084 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqt (z:=q) a13 (weX q bad) a115 a118 a127 a151 a152 a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a571 a743
  ·exact uBqu (z:=q) a13 (weX q bad) a115 a118 a127 a130 a134 a151 a152 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a571 a743
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqv (z:=q) a20 a28 a115 a118 a122 a127 a130 a134 a139 a151 a152 (ugA q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a327 a330 a337 a348 a355 a358 a377 a571 a1132 a966 a1011
  ·exact uBqw (z:=q) a20 a28 a115 a118 a127 a130 a134 a151 (ugA q bad) a293 a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a355 a358 a377 a571 a1133 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqy (z:=q) a12 a130 a28 a377 a293 a341 a1131 (wcX q gate.crossFour73) a13 a115 a118 a127 a151 a152 (ugL q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a345 a348 a349 a355 a358 a572
  ·exact uBqz (z:=q) ⟨⟨⟨⟨⟨(wcX q gate.crossFour73),⟨a13,a28⟩⟩,⟨a327,⟨a348,a127⟩⟩⟩,⟨⟨a130,⟨a115,a118⟩⟩,⟨a337,⟨a320,a294⟩⟩⟩⟩,⟨⟨⟨a341,⟨a302,a349⟩⟩,⟨a298,⟨a293,a134⟩⟩⟩,⟨⟨a151,⟨(ues q fee neg),(ugL q bad)⟩⟩,⟨a377,⟨a355,a358⟩⟩⟩⟩⟩,⟨a1131,(zK9 q band)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq0 (z:=q) a13 a115 a118 a127 a151 a152 (ugK77_weak q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a571 a743
  ·exact uBq1 (z:=q) a13 a115 a118 a127 a130 a134 a151 a152 (ugK77_weak q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a571 a743
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq2 (z:=q) a13 a115 a118 a127 a151 a152 (ugJ77_weak q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a571 a743
  ·exact uBq3 (z:=q) a13 a115 a118 a127 a130 a134 a151 a152 (ugJ77_weak q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a571 a743
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq4 (z:=q) a115 a293 a18 (wio q geo.tr.2) (zeF q band) (zUV q band) (zrB q band) (wqu q band) a20 a28 a118 a122 a127 a130 a134 a139 a151 a152 (ugC q bad) a294 a298 a300 a302 (uer q fee pos) a320 (ubz q pos) a327 a330 a331 a337 a348 a355 a358 a377 a571 a1132 a1099 a1011
  ·exact uBq5 (z:=q) a18 (zeF q band) (zK9 q band) (zTq q band) (zUV q band) (xMN q band) a20 a28 a115 a118 a127 a130 a134 a151 (ugC q bad) a293 a294 a298 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a355 a358 a377 a571 a1134 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq6 (z:=q) a28 a307 a873 a13 a127 a130 a134 a151 a152 (ugE q bad) a294 a302 (uer q fee pos) a320 (ubz q pos) a327 a337 a345 a348 a350 a358 a377 a571 a572 a743
  ·exact uBq7 (z:=q) a298 a307 a12 a13 a28 a130 a140 a151 (ugE q bad) a293 a294 a302 (ues q fee neg) a320 a327 a333 a337 a345 a348 a358 a377 a572 a743 a873
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuJ (z:=q) a10 a19 a28 a127 a130 a134 a151 a152 (ugB q bad) a294 a298 a302 (uer q fee pos) (ubz q pos) a327 a337 a347 a348 a350 a358 a377
  ·exact uBuK (z:=q) a10 a19 a28 a130 a140 a151 (ugB q bad) a275 a293 a294 a302 (ues q fee neg) a327 a333 a337 a347 a348 a350 a358 a377 a743
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq9 (z:=q) ⟨⟨⟨⟨a18,a28⟩,⟨(xOn q (by simpa only [q,wcc] using spprices)),⟨(g3variation q bad).2.2,a307⟩⟩⟩,⟨⟨a331,a348⟩,⟨a127,⟨a130,a115⟩⟩⟩⟩,⟨⟨⟨a118,a337⟩,⟨a320,⟨a294,a302⟩⟩⟩,⟨⟨a349,⟨a298,a151⟩⟩,⟨a152,⟨(uer q fee pos),(g3variation q bad).1⟩⟩⟩⟩⟩
  ·exact uBrA (z:=q) ⟨⟨⟨⟨a18,a28⟩,⟨(xOn q (by simpa only [q,wcc] using spprices)),⟨(g3variation q bad).2.2,a307⟩⟩⟩,⟨⟨a331,a348⟩,⟨a127,⟨a130,a115⟩⟩⟩⟩,⟨⟨⟨a118,a337⟩,⟨a320,⟨a294,a302⟩⟩⟩,⟨⟨a349,⟨a298,a293⟩⟩,⟨a151,⟨(ues q fee neg),(g3variation q bad).1⟩⟩⟩⟩⟩
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrB (z:=q) a28 a307 (by change q.dt<=0;norm_num[q]) a13 a127 a130 a134 a151 a152 (ugj q badL) a294 a302 (uer q fee pos) a320 (ubz q pos) a327 a337 a345 a348 a350 a355 a358 a377 a572 a743
  ·exact uBrC (z:=q) a307 a341 a355 (by change q.dt<=0;norm_num[q]) a13 a130 a140 a151 (umf q badR) (ugj q badL) a293 a294 a302 (ues q fee neg) a320 a327 a333 a337 a345 a348 a350 a358 a377 a572 a743 a873
theorem uCYt {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23))
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=wcX q gate.crossFour73
 have a19:=wdN q gate.short41b
 have a28:=wmW q fine128
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a355:=jAz q prices
 have a358:=jju q prices
 have a377:=xnQ q prices
 have a462:=uAff q prices
 have a637:=uAxB q prices
 have a759:=uAxt q prices
 have a873:=uAyl q prices
 have a883:=uAgX q prices
 have a966:=uml q geo.tr.1
 have a970:=u0O q band
 have a991:=uyj q geo.tr.1
 have a1008:=uAvQ q geo.tr.2
 have a1026:=uAeq q band
 have a1040:=uAvU q band
 have a1071:=uCFQ q band
 have a1072:=uCFR q band
 have a1073:=uCFS q band
 have a1074:=uCFT q band
 have a1075:=uCFU q band
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByJ (z:=q) a350 a118 a331 a293 a341 (zeF q band) (wcX q gate.crossFour73) a115 a117 a125 a126 a133 a151 a152 (ugD q bad) a294 a301 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a348 a349 a355 a358 a873
  ·exact uByK (z:=q) a130 a151 a350 (zeF q band) (wcX q gate.crossFour73) a115 a117 a125 a126 a133 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 (ues q fee neg) a320 a327 a337 a341 a348 a349 a355 a358 a873
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByL (z:=q) a19 a115 a118 a127 a130 a151 a152 (ugb q bad) a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a349 a350 a355 a377
  ·exact uByM (z:=q) a19 a115 a118 a127 a130 a133 (ugb q bad) a293 a294 a297 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a349 a350 a377
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByN (z:=q) ⟨⟨⟨⟨⟨a637,⟨a28,(FCz q prices)⟩⟩,⟨⟨a759,a883⟩,⟨(xPg q prices),(qEf q prices)⟩⟩⟩,⟨⟨(qDh q prices),⟨a307,a331⟩⟩,⟨⟨a127,a130⟩,⟨a115,a118⟩⟩⟩⟩,⟨⟨⟨a350,⟨a337,a320⟩⟩,⟨⟨a294,(ubz q pos)⟩,⟨a346,a349⟩⟩⟩,⟨⟨⟨a298,a293⟩,⟨a151,a152⟩⟩,⟨⟨(uer q fee pos),a297⟩,⟨a355,a358⟩⟩⟩⟩⟩,⟨a1071,(uhm q ⟨ht,bad⟩)⟩⟩
  ·exact uByO (z:=q) ⟨⟨⟨⟨⟨⟨a637,⟨a28,(FCz q prices)⟩⟩,⟨⟨a759,a883⟩,⟨(xPg q prices),(qEf q prices)⟩⟩⟩,⟨⟨⟨(qDh q prices),a327⟩,⟨a307,a127⟩⟩,⟨⟨a130,a115⟩,⟨a118,a350⟩⟩⟩⟩,⟨⟨⟨a337,⟨a320,a294⟩⟩,⟨⟨a341,a346⟩,⟨a349,a298⟩⟩⟩,⟨⟨⟨a293,(uiy q b.r0)⟩,⟨a151,(ues q fee neg)⟩⟩,⟨⟨a297,(xSC q prices)⟩,⟨a355,a358⟩⟩⟩⟩⟩,a1074⟩,⟨a1026,(uhm q ⟨ht,bad⟩)⟩⟩
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have a17:=wef q failB
   have a28:=wmW q fine128
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a355:=jAz q prices
   have a358:=jju q prices
   have a462:=uAff q prices
   have a637:=uAxB q prices
   have a759:=uAxt q prices
   have a883:=uAgX q prices
   have a972:=uAvi q band
   have a1076:=uCFV q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByP (z:=q) ⟨⟨⟨⟨⟨⟨⟨a637,(wiC q bad3)⟩,⟨a28,⟨(wg9 q bad6),(whI q bad7)⟩⟩⟩,⟨⟨(xHS q bad11),⟨a759,(xPj q prices)⟩⟩,⟨a883,⟨(qDh q prices),a327⟩⟩⟩⟩,⟨⟨⟨a331,⟨(udh q b.n0),(ueR q b.p17)⟩⟩,⟨a115,⟨a118,a350⟩⟩⟩,⟨⟨a337,⟨a320,a294⟩⟩,⟨(ubz q pos),⟨a349,(uf5 q r.tn)⟩⟩⟩⟩⟩,⟨⟨⟨⟨a293,a133⟩,⟨a151,⟨(ufd q r.ha),(ufe q r.sn)⟩⟩⟩,⟨⟨a126,⟨a117,a125⟩⟩,⟨a285,⟨(ug9 q b.p12),a306⟩⟩⟩⟩,⟨⟨⟨a152,⟨(uiN q b.p16),(uer q fee pos)⟩⟩,⟨(ujf q b.p13),⟨a295,a296⟩⟩⟩,⟨⟨(by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]),⟨(wix q failB),(xSC q prices)⟩⟩,⟨(wth q bad8),⟨(g5ofgmove_r5 q r.r5),(by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg])⟩⟩⟩⟩⟩⟩,⟨a1076,(uCFS q band)⟩⟩,⟨⟨(uml q geo.tr.1),(u0O q band)⟩,⟨(wqu q band),(uAvU q band)⟩⟩⟩
   ·let wG414:=(ex.G414 j l g jn jt jo ln lm gn gm w77)
    exact uByQ (z:=q) ⟨⟨⟨⟨⟨⟨⟨⟨a637,(wiC q bad3)⟩,⟨a28,⟨(wg9 q bad6),(whI q bad7)⟩⟩⟩,⟨⟨(xHS q bad11),⟨a759,wG414.2.1.1⟩⟩,⟨wG414.2.1.2,⟨wG414.2.2.1,wG414.2.2.2⟩⟩⟩⟩,⟨⟨⟨(xPj q prices),⟨a883,(qEf q prices)⟩⟩,⟨(qDh q prices),⟨a327,a331⟩⟩⟩,⟨⟨(udh q b.n0),⟨(ueR q b.p17),a115⟩⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩⟩,⟨⟨⟨⟨a320,a294⟩,⟨a341,⟨a349,(uf5 q r.tn)⟩⟩⟩,⟨⟨a293,⟨a133,a151⟩⟩,⟨a126,⟨a117,a125⟩⟩⟩⟩,⟨⟨⟨a285,⟨a312,a306⟩⟩,⟨(ues q fee neg),⟨a295,a296⟩⟩⟩,⟨⟨(by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]),⟨(wix q failB),(xSC q prices)⟩⟩,⟨(wth q bad8),⟨(xnQ q prices),a355⟩⟩⟩⟩⟩⟩,a972⟩,⟨(uAvU q band),⟨(u0O q band),(qmX q band)⟩⟩⟩,⟨⟨wG414.1.1,wG414.1.2.1⟩,⟨wG414.1.2.2,⟨(g5bandg5D112 q band),(wqu q band)⟩⟩⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a377:=xnQ q prices
   have a462:=uAff q prices
   have a571:=uAwr q prices
   have a883:=uAgX q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByR (z:=q) a117 (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) a17 a19 a115 a118 a125 a126 a133 a151 a152 (ugM q bad) a285 a294 a299 a302 a303 a307 a312 (uer q fee pos) a320 a327 a331 a337 a348 a377 a462 a571 a883
   ·exact uByS (z:=q) (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (by change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) a17 a19 a115 a117 a125 a126 a133 (ugM q bad) a285 a293 a294 a299 a302 a303 a307 a312 (ues q fee neg) a320 a327 a331 a337 a341 a348 a377 a462 a571 a883
theorem stp16 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23))
 :Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a8:=wii q gate.cross15
 have a9:=wg1 q gate.crossPlus73
 have a11:=wcX q gate.crossFour73
 have a12:=wdJ q gate.cross3
 have a13:=wgk q gate.crossEven73
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a132:=uuD q mn
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a278:=give2 q (by simpa only [q,wcc] using spprices)
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a463:=VxG q (by simpa only [q,wcc] using prices)
 have a715:=VEs q (by simpa only [q,wcc] using prices)
 have a716:=XaB q (by simpa only [q,wcc] using prices)
 have a947:=XiO q (by simpa only [q,wcc] using prices)
 have a1001:=uqG q geo.tr.1
 have a1005:=uyi q band
 have a1077:=uCFW q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByT (z:=q) ⟨⟨⟨⟨⟨a19,⟨(g5ofggate_cross13 q gate.cross13),a716⟩⟩,⟨a307,⟨a331,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a302⟩⟩,⟨(ubz q pos),⟨a298,a293⟩⟩⟩,⟨⟨a131,⟨(uer q fee pos),(ugS q bad)⟩⟩,⟨a347,⟨a715,a947⟩⟩⟩⟩⟩,⟨(qj9 q band),(g5bandg5D198 q band)⟩⟩
  ·exact uByU (z:=q) ⟨⟨⟨⟨⟨a19,⟨(g5ofggate_cross13 q gate.cross13),a716⟩⟩,⟨a327,⟨a307,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a341⟩⟩,⟨a302,⟨a298,a293⟩⟩⟩,⟨⟨a134,⟨(ues q fee neg),(ugS q bad)⟩⟩,⟨a347,⟨a715,a947⟩⟩⟩⟩⟩,⟨(qj9 q band),(g5bandg5D198 q band)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByV (z:=q) a9 a20 a115 a118 a127 a130 a131 (uf9 q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a348 a349 a715 a947
  ·exact uByW (z:=q) a9 a20 a115 a118 a127 a130 a134 (uf9 q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a349 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByX (z:=q) a13 (weX q bad) a115 a118 a127 a130 a131 a293 a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a348 a349 a350 a715 a947
  ·exact uByY (z:=q) a13 (weX q bad) a115 a118 a127 a130 a134 a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a349 a350 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByZ (z:=q) a8 a19 a115 a118 a127 a130 a131 (ugA q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a350 a463 a715 a716 a947 a1005
  ·exact uBya (z:=q) a8 a19 a115 a118 a127 a130 a134 (ugA q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a463 a715 a716 a947 a1005
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByb (z:=q) a9 (wcX q gate.crossFour73) a115 a118 a127 a130 a131 (ugL q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a348 a349 a715 a947
  ·exact uByc (z:=q) a9 (wcX q gate.crossFour73) a115 a118 a127 a130 a134 (ugL q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a349 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByd (z:=q) a13 a115 a118 a127 a130 a131 (ugK77_weak q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a348 a349 a350 a715 a947
  ·exact uBye (z:=q) a13 a115 a118 a127 a130 a134 (ugK77_weak q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a349 a350 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByf (z:=q) a12 a13 a115 a118 a127 a130 a131 (ugJ77_weak q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a348 a350 a715 a947
  ·exact uByg (z:=q) a12 a13 a115 a118 a127 a130 a134 (ugJ77_weak q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByh (z:=q) ⟨⟨⟨⟨⟨a19,(g5ofggate_cross13 q gate.cross13)⟩,⟨a716,⟨a307,a331⟩⟩⟩,⟨⟨a348,⟨a127,a130⟩⟩,⟨a115,⟨a118,a350⟩⟩⟩⟩,⟨⟨⟨a337,⟨a320,a294⟩⟩,⟨a302,⟨(ubz q pos),a298⟩⟩⟩,⟨⟨a293,⟨a131,(uer q fee pos)⟩⟩,⟨(ugC q bad),⟨a347,a715⟩⟩⟩⟩⟩,⟨(g5gG2rankpair76 q (band.g2Rank16 rfl).1),(g5gG2rankuA2fStrict q (band.g2Rank16 rfl).2.2)⟩⟩
  ·exact uByi (z:=q) ⟨⟨⟨⟨⟨a19,⟨(g5ofggate_cross13 q gate.cross13),a716⟩⟩,⟨a327,⟨a307,a348⟩⟩⟩,⟨⟨a127,⟨a130,a115⟩⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩,⟨⟨⟨a320,⟨a294,a341⟩⟩,⟨a302,⟨a298,a293⟩⟩⟩,⟨⟨a134,⟨a131,(ues q fee neg)⟩⟩,⟨(ugC q bad),⟨a347,a715⟩⟩⟩⟩⟩,⟨(g5gG2rankpair76 q (band.g2Rank16 rfl).1),(g5gG2rankuA2fStrict q (band.g2Rank16 rfl).2.2)⟩⟩
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByj (z:=q) (wei q gate.crossFour68) a716 (wcX q gate.crossFour73) a12 a127 a130 a131 a132 a134 (ugE q bad) a294 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a348 a463 a715 a947
  ·exact uByk (z:=q) (wei q gate.crossFour68) a716 (wcX q gate.crossFour73) a12 a127 a130 a131 a134 a140 (ugE q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a333 a337 a348 a463 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByl (z:=q) a293 a307 a320 a331 (by change ((-318339000)+(1000*q.x1+(2600*q.x4+(1300*q.x5+(-1197)*q.x6))))<=0;dsimp only [q];linarith only [b.short39]) (by change ((-293222141077)+(1000000*q.x1+((-78860)*q.x27+(2409906*q.x4+(1204858*q.x5+(-1123419)*q.x6)))))<0;dsimp only [q];linarith only [gate.cross13]) a347 a716 (qj9 q band) a8 a19 a115 a118 a127 a130 a131 a132 a134 (ugB q bad) a294 a298 a302 (uer q fee pos) (ubz q pos) a327 a337 a348 a350 a463 a715 a947
  ·exact uBym (z:=q) a115 a118 a130 a134 a293 a307 a320 a341 a716 (by change ((-318339000)+(1000*q.x1+(2600*q.x4+(1300*q.x5+(-1197)*q.x6))))<=0;dsimp only [q];linarith only [b.short39]) (by change ((-293222141077)+(1000000*q.x1+((-78860)*q.x27+(2409906*q.x4+(1204858*q.x5+(-1123419)*q.x6)))))<0;dsimp only [q];linarith only [gate.cross13]) (qj9 q band) a8 a19 a127 a129 a131 a132 a139 a140 (ugB q bad) a294 a298 a302 (ues q fee neg) a327 a333 a337 a347 a348 a350 a463 a715 a947
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByn (z:=q) a19 a463 a715 a8 a131 a1005 a9 a20 a115 a118 a127 a130 (wfc q b.n3 badx23) (wet q b.n3 badx6) a278 a293 a294 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a349 a947
  ·exact uByo (z:=q) a130 a19 a463 a715 a8 a1005 a9 a20 a115 a118 a127 a134 (wfc q b.n3 badx23) (wet q b.n3 badx6) a278 a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a331 a337 a341 a348 a349 a947
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByp (z:=q) ⟨(g5ofC7V q (by simpa only [q,wcc] using prices)),(g5ofG77_gG2tightgaterv10p0f1k24 q gate.g77)⟩ a12 a115 a118 a127 a130 a131 a132 a134 (umf q badR) (ugj q badL) a294 a298 a302 a307 (uer q fee pos) a320 a327 a337 a348 a350 a715 a947
  ·exact uByq (z:=q) ⟨⟨⟨⟨a13,a8⟩,⟨(g5ofggate_cross13 q gate.cross13),a716⟩⟩,⟨⟨a115,a118⟩,⟨a341,⟨a349,a293⟩⟩⟩⟩,(qj9 q band)⟩ a12 a127 a130 a131 a132 a134 a140 (umf q badR) (ugj q badL) a294 a298 a302 a307 (ues q fee neg) a320 a327 a333 a337 a348 a350 a715 a947
theorem FFh {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=wii q gate.cross15
 have a11:=wcX q gate.crossFour73
 have a19:=wdN q gate.short41b
 have a43:=wkr q fit.area
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a132:=uuD q mn
 have a133:=ueE q r.r6
 have a284:=unh q r.bn
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a463:=VxG q prices
 have a636:=uAxA q prices
 have a649:=uAxF q prices
 have a715:=VEs q prices
 have a716:=XaB q prices
 have a842:=uAyb q prices
 have a947:=XiO q prices
 have a1005:=uyi q band
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByr (z:=q) (wcX q gate.crossFour73) a115 a117 a125 a126 a131 a133 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 (uer q fee pos) a320 a327 a337 a348 a349 a350 a715 a947
  ·exact uBys (z:=q) (wcX q gate.crossFour73) a115 a117 a125 a126 a133 (ugD q bad) a293 a294 a301 a302 a305 a307 a313 (ues q fee neg) a320 a327 a337 a341 a348 a349 a350 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByt (z:=q) a298 a715 a8 a19 a115 a118 a127 a130 a131 (ugb q bad) a293 a294 a297 a302 a307 (uer q fee pos) a320 a331 a337 a346 a349 a350 a463 a947
  ·exact uByu (z:=q) (uiy q b.r0) (u1h q b.cor) a298 a715 a8 a19 a115 a118 a127 a130 a133 (ugb q bad) a293 a294 a297 a302 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a349 a350 a463 a947
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByv (z:=q) a11 (wdJ q gate.cross3) a349 (qBQ q prices) a8 a19 a43 a115 a118 a127 a130 a131 a132 a284 a293 a294 a297 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a346 a347 a350 a463 a636 a649 a715 a716 a842 a947 a1005 (uhm q ⟨ht,bad⟩)
  ·exact uByw (z:=q) a11 (wdJ q gate.cross3) (uiy q b.r0) a349 (qBQ q prices) a8 a19 a43 a115 a118 a127 a130 a131 a133 a284 a293 a294 a297 a298 a302 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a347 a350 a463 a636 a649 a715 a716 a842 a947 a1005 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=wei q gate.crossFour68
   have a17:=wef q failB
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a130:=ueR q b.p17
   have a131:=up9 q cut
   have a133:=ueE q r.r6
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a636:=uAxA q prices
   have a649:=uAxF q prices
   have a715:=VEs q prices
   have a716:=XaB q prices
   have a842:=uAyb q prices
   have a947:=XiO q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByx (z:=q) (wcX q gate.crossFour73) (wg1 q gate.crossPlus73) (qBQ q prices) (ueo q b.p11) a130 (wdN q gate.short41b) a293 (ujr q hoff) (ug5 q rfl) (wii q gate.cross15) (VxG q prices) a715 a947 (by change ((-19610)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (wnp q bad5) (ue8 q r.r3) (uuD q (by have v75:=band.mn;norm_num at v75;exact v75)) a295 (uf5 q r.tn) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (xMw q prices) (xUe q prices) (zUm q band) (zdH q bad0) a10 a17 a115 a118 a125 a126 a131 a133 a284 a285 a294 a302 a303 a306 a307 a312 (uer q fee pos) a320 (ubz q pos) a327 a331 a337 a350 a636 a649 a716 a842
   ·exact uByy (z:=q) ⟨⟨⟨⟨⟨⟨(wnp q bad5),a10⟩,⟨a17,⟨(wdN q gate.short41b),(zfL q bad2)⟩⟩⟩,⟨⟨(zdH q bad0),(wii q gate.cross15)⟩,⟨(wg1 q gate.crossPlus73),⟨a842,(qBQ q prices)⟩⟩⟩⟩,⟨⟨⟨(zeg q bad9),a327⟩,⟨a307,⟨a331,(ueo q b.p11)⟩⟩⟩,⟨⟨a130,a115⟩,⟨a118,⟨a350,a337⟩⟩⟩⟩⟩,⟨⟨⟨⟨a320,a294⟩,⟨(ueC q b.p14),⟨a302,(ug5 q rfl)⟩⟩⟩,⟨⟨a293,(g5ofgplain_r0 q b.r0)⟩,⟨a133,⟨a126,a125⟩⟩⟩⟩,⟨⟨⟨a285,(by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm])⟩,⟨a306,⟨a131,(ues q fee neg)⟩⟩⟩,⟨⟨(ujr q hoff),⟨a296,(wix q failB)⟩⟩,⟨(g5ofgfits_low q fit.low),⟨a715,a947⟩⟩⟩⟩⟩⟩,⟨(zUm q band),(g5bandg5D113 q band)⟩⟩
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a8:=wii q gate.cross15
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a43:=wkr q fit.area
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a131:=up9 q cut
   have a133:=ueE q r.r6
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a297:=ujr q hoff
   have a298:=uf5 q r.tn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a304:=ujs q r.ixn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a346:=ug5 q rfl
   have a350:=udt q b.n3
   have a463:=VxG q prices
   have a715:=VEs q prices
   have a716:=XaB q prices
   have a947:=XiO q prices
   have a1005:=uyi q band
   have a1048:=uAvX q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByz (z:=q) ⟨⟨⟨(wei q gate.crossFour68),(g5ofgplain_odd q b.odd)⟩,⟨(qBQ q prices),(g5ofgmove_ha q r.ha)⟩⟩,⟨⟨(g5ofgmove_sn q r.sn),(g5ofgmove_r4 q r.r4)⟩,⟨(g5ofgmove_r3 q r.r3),(g5ofgfits_range q fit.range)⟩⟩⟩ a8 a17 a19 a43 a115 a118 a125 a127 a130 a131 a133 (ugM q bad) a284 a285 a293 a294 a297 a298 a299 a302 a303 a307 a312 (uer q fee pos) a320 (ubz q pos) a327 a331 a337 a346 a350 a463 a715 a716 a947 a1048
   ·exact uBy0 (z:=q) ⟨⟨(wei q gate.crossFour68),⟨(qBQ q prices),(g5ofgmove_ha q r.ha)⟩⟩,⟨⟨(g5ofgmove_sn q r.sn),(g5ofgmove_r4 q r.r4)⟩,⟨(g5ofgmove_r3 q r.r3),(g5ofgfits_range q fit.range)⟩⟩⟩ a8 a17 a19 a43 a115 a118 a125 a127 a130 a131 a133 (ugM q bad) a284 a285 a293 a294 a297 a298 a299 a302 a303 a304 a307 a312 (ues q fee neg) a320 a327 a331 a337 a341 a346 a350 a463 a715 a716 a947 a1005
theorem uDgl {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a10:=wei q gate.crossFour68
 have a11:=wcX q gate.crossFour73
 have a13:=wgk q gate.crossEven73
 have a18:=wfk q gate.short63
 have a19:=wdN q gate.short41b
 have a20:=wge q gate.wr72
 have a31:=woO q fine2048
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a275:=ury q ri
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a614:=uAw2 q (by simpa only [q,wcc] using prices)
 have a747:=uCLV q (by simpa only [q,wcc] using prices)
 have a945:=VVQ q (by simpa only [q,wcc] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrD (z:=q) a19 a31 a115 a118 a127 a204 a205 (ugS q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a945
  ·exact uBrE (z:=q) a19 a31 a115 a118 a127 a130 a134 a204 a205 (ugS q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrF (z:=q) a20 a31 a115 a118 a127 a204 a205 (uf9 q bad) a294 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a614 a945
  ·exact uBrG (z:=q) a20 a31 a115 a118 a127 a130 a134 a204 a205 (uf9 q bad) a294 a302 (ues q fee neg) a320 a327 a337 a341 a348 a349 a614 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrH (z:=q) a13 a31 (weX q bad) a115 a118 a127 a204 a205 a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a747 a945
  ·exact uBrI (z:=q) a13 a31 (weX q bad) a115 a118 a127 a130 a134 a204 a205 a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a747 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrK (z:=q) a18 a31 a115 a118 a127 a204 a205 (ugA q bad) a294 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a614 a945
  ·exact uBrL (z:=q) a18 a31 a115 a118 a127 a130 a134 a204 a205 (ugA q bad) a294 a302 (ues q fee neg) a320 a327 a337 a341 a348 a349 a614 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrM (z:=q) (wcX q gate.crossFour73) a13 a31 a115 a118 a127 a204 a205 (ugL q bad) a294 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a614 a945
  ·exact uBrN (z:=q) (wcX q gate.crossFour73) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ugL q bad) a294 a302 (ues q fee neg) a320 a327 a337 a341 a348 a349 a614 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrO (z:=q) a13 a31 a115 a118 a127 a204 a205 (ugK77_weak q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a747 a945
  ·exact uBrP (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ugK77_weak q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a747 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrQ (z:=q) a13 a31 a115 a118 a127 a204 a205 (ugJ77_weak q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a747 a945
  ·exact uBrR (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ugJ77_weak q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a747 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrS (z:=q) a20 a31 a115 a118 a127 a204 a205 (ugC q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a945
  ·exact uBrT (z:=q) a20 a31 a115 a118 a127 a130 a134 a204 a205 (ugC q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrV (z:=q) a13 a31 a127 a130 a134 a204 a205 (ugE q bad) a275 a294 a302 (uer q fee pos) a320 (ubz q pos) a327 a337 a341 a348 a349 a747 a945
  ·exact uBrW (z:=q) a13 a31 a127 a130 a134 a140 a204 a205 (ugE q bad) a275 a294 a302 (ues q fee neg) a320 a327 a333 a337 a341 a348 a349 a747 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuL (z:=q) a10 a19 a31 a127 a130 a134 a204 a205 (ugB q bad) a294 a302 (uer q fee pos) (ubz q pos) a327 a337 a347 a348 a349 a350 a614 a945
  ·exact uBuM (z:=q) a10 a19 a31 a130 a140 a204 (ugB q bad) a275 a293 a294 a302 (ues q fee neg) a327 a333 a337 a347 a348 a349 a350 a614 a945
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrX (z:=q) ⟨⟨(Vr4 q (by simpa only [q,wcc] using spprices)),a18⟩,⟨(g3variation q bad).2.1,(g3variation q bad).1⟩⟩ (ug9 q b.p12) a130 a347 (wg1 q gate.crossPlus73) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (wiv q geo.tr.1) a298 a945 (zKg q band) a20 a31 a115 a118 a127 a204 a205 (wet q b.n3 badx6) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a614
  ·exact uBrY (z:=q) (zGJ q badx23) (zGZ q bad75) a293 a945 (wfc q b.n3 badx23) (Vr4 q (by simpa only [q,wcc] using spprices)) a20 a31 a115 a118 a127 a130 a204 a205 (wet q b.n3 badx6) a294 a300 a302 (ues q fee neg) a320 a331 a337 a341 a348 a349 a614
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrZ (z:=q) a13 a31 a127 a130 a204 a205 (ugj q badL) a294 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a350 a747 a945
  ·exact uBra (z:=q) a13 a31 a130 a140 a204 a205 (umf q badR) (ugj q badL) a294 a302 (ues q fee neg) a320 a327 a333 a337 a341 a348 a349 a350 a747 a945
theorem uCYu {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (ex:Extra77 x z ee db dt du ix sl back boost) (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.wgZ
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=wcX q gate.crossFour73
 have a19:=wdN q gate.short41b
 have a31:=woO q fine2048
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a204:=um5 q cut
 have a205:=unN q mn
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a614:=uAw2 q prices
 have a775:=uAx3 q prices
 have a901:=uAgh q prices
 have a945:=VVQ q prices
 constructor
 ·by_contra badSpan
  have bad:=lt_of_not_ge (fun h => badSpan (Or.inl h))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBy1 (z:=q) (wcX q gate.crossFour73) a31 a115 a117 a125 a126 a204 a205 (ugD q bad) a294 a301 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a350 a945
  ·exact uBy2 (z:=q) (wcX q gate.crossFour73) a31 a115 a117 a125 a126 a133 a204 a205 (ugD q bad) a294 a301 a302 a305 a313 (ues q fee neg) a320 a327 a337 a341 a348 a349 a350 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBy3 (z:=q) a19 a31 a115 a118 a127 a130 a204 a205 (ugb q bad) a294 a297 a298 (uer q fee pos) a320 a331 a337 a341 a346 a349 a350 a945
  ·exact uBy4 (z:=q) a19 a31 a115 a118 a127 a130 a133 a204 a205 (ugb q bad) a294 a297 a298 a304 (ues q fee neg) a320 a327 a337 a341 a346 a349 a350 a945
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBy5 (z:=q) a31 a115 a118 a127 a204 a205 a294 a297 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a346 a348 a349 a350 a614 a775 a901 a945 (uhm q ⟨ht,bad⟩)
  ·exact uBy6 (z:=q) a31 a115 a118 a127 a130 a133 a204 a205 a294 a298 a302 a304 (ues q fee neg) a320 a327 a337 a341 a348 a349 a350 a614 a775 a901 a945 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB w77
  constructor
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have a17:=wef q failB
   have a31:=woO q fine2048
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a775:=uAx3 q prices
   have a901:=uAgh q prices
   have a945:=VVQ q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBy7 (z:=q) ⟨a126,(wix q failB)⟩ (wg9 q bad6) a17 a31 a115 a117 a118 a125 a204 a205 a285 a294 a295 a296 a306 a312 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a775 a901 a945
   ·exact uBy8 (z:=q) (wix q failB) (wg9 q bad6) a17 a31 a115 a117 a118 a125 a126 a133 a204 a205 a285 a294 a295 a296 a306 a312 (ues q fee neg) a320 a327 a337 a341 a348 a349 a775 a901 a945
  ·let q:wb9:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have a17:=wef q failB
   have a19:=wdN q gate.short41b
   have a20:=wge q gate.wr72
   have a31:=woO q fine2048
   have a43:=wkr q fit.area
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a901:=uAgh q prices
   have a945:=VVQ q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBy9 (z:=q) a17 a19 a31 a43 a115 a117 a118 a126 a204 a205 (ugM q bad) a285 a294 a299 a302 a303 a312 (uer q fee pos) a320 (ubz q pos) a337 a341 a348 a901 a945
   ·exact uBzA (z:=q) a17 a20 a31 a43 a115 a117 a125 a126 a133 a204 a205 (ugM q bad) a285 a294 a299 a302 a303 a305 a312 a313 (ues q fee neg) a320 a327 a337 a341 a348 a901 a945
end ProximityPrize.SubmissionBinaryLower.ucl
