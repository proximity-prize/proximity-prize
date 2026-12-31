import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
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
import ProximityPrize.SubmissionBinaryLower.PriceLift85x1
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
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
private theorem useAtom78x5003 (q:Site74) (h:q.x1+3*(q.x4+q.x5)≤348200) : F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))≤0
 linarith only[h]
private theorem useAtom78x5043 (q:Site74) (h:q.x4+q.x5≤20272) : F5043 q:=by
 change ((-20272)+(q.x4+q.x5))≤0
 linarith only[h]
private theorem useAtom78x5156 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))≤2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0≤q.x6) : F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))≤0
 linarith only[h,nn]
private theorem shift76 (d:Line53) (g:ℤ): d.total g 0 0 = d.total g 0 (2*0+0):=by norm_num
theorem uDfu {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d → 0≤d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 64 d C S74 → 0≤d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 64 d C → 0≤d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q triple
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
 have a551:=uAwo q (by simpa only [q,shift76] using duo)
 have a558:=uAwq q (by simpa only [q,shift76] using duo)
 have a714:=uAxf q (by simpa only [q,shift76] using prices)
 have a728:=uwx q (by simpa only [q,shift76] using prices)
 have a777:=uAgA q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp2 (z:=q) (give38 q (by simpa only [q,shift76] using prices)) a19 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) (ugS q bad) a294 a300 a302 a307 a320 a331 a350 a551 a728
  ·exact uBp3 (z:=q) (give38 q (by simpa only [q,shift76] using prices)) a19 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (ugS q bad) a294 a300 a302 a307 a320 a327 a350 a551 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp5 (z:=q) a349 a714 a298 (ueC q b.p14) (BF9015 q band) (BF9016 q band) (atom18 q gate.short63) (give59 q (by simpa only [q,shift76] using prices)) a20 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) (uf9 q bad) a294 a300 a302 a307 a320 a331 a348 a558 a728
  ·exact uBp6 (z:=q) a349 a714 a298 (ueC q b.p14) (BF9015 q band) (BF9016 q band) (atom18 q gate.short63) (give59 q (by simpa only [q,shift76] using prices)) a20 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (uf9 q bad) a294 a300 a302 a307 a320 a327 a348 a558 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp7 (z:=q) a13 (atom34 q bad) a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) a294 a300 a302 a320 a331 a348 a350 a551 a728 a777
  ·exact uBp8 (z:=q) a13 (atom34 q bad) a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) a294 a300 a302 a320 a327 a348 a350 a551 a728 a777
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp9 (z:=q) (uej q band.cc) (ueI q band.xx) (ueC q b.p14) (uqA q b.hz) (give38 q (by simpa only [q,shift76] using prices)) a714 (guard77x9640 q gate.nqFour76) (BF9005 q band) (BF9015 q band) (stairPrice77 q band) a20 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) (ugA q bad) a294 a298 a302 a307 a320 a331 a348 a551 a728
  ·exact uBqA (z:=q) (uej q band.cc) (ueI q band.xx) (ueC q b.p14) (uqA q b.hz) (give38 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (BF9005 q band) (BF9015 q band) (stairPrice77 q band) a20 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (ugA q bad) a294 a298 a302 a307 a320 a327 a348 a551 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqB (z:=q) a777 (atom140972 q gate.crossRear9) a300 (give59 q (by simpa only [q,shift76] using prices)) a714 (uCFM q band) (BF8022 q band) a12 (uoP q b.r1) a298 a327 a333 a349 (atom11 q gate.crossFour73) a13 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) (ugL q bad) a294 a302 a307 a320 a331 a348 a551 a558 a728
  ·exact uBqC (z:=q) a777 (atom140972 q gate.crossRear9) a300 (ueC q b.p14) (give59 q (by simpa only [q,shift76] using prices)) a714 (uCFM q band) (BF8022 q band) a12 (uoP q b.r1) a298 a331 a333 a349 (atom11 q gate.crossFour73) a13 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (ugL q bad) a294 a302 a307 a320 a327 a348 a551 a558 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqD (z:=q) a13 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) (ugK q bad) a294 a300 a302 a320 a331 a348 a350 a551 a728 a777
  ·exact uBqE (z:=q) a13 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (ugK q bad) a294 a300 a302 a320 a327 a348 a350 a551 a728 a777
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqG (z:=q) a13 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) (ugJ q bad) a294 a300 a302 a320 a331 a348 a350 a551 a728 a777
  ·exact uBqH (z:=q) a13 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (ugJ q bad) a294 a300 a302 a320 a327 a348 a350 a551 a728 a777
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqI (z:=q) (atom18 q gate.short63) (uej q band.cc) (ueI q band.xx) (ueC q b.p14) a350 (give38 q (by simpa only [q,shift76] using prices)) (boost77x241025 q (by simpa only [q,shift76] using prices)) (quadPrice76 q band) (octPrice77 q band) a19 a298 (uqA q b.hz) (guard77x9640 q gate.nqFour76) a130 (BF9015 q band) (BF9016 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6081 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a20 a65 a115 a118 a127 a143 a144 a159 (ui2 q gFee pos) (ugC q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a551 a728
  ·exact uBqJ (z:=q) (atom18 q gate.short63) (ueC q b.p14) a350 (give38 q (by simpa only [q,shift76] using prices)) (boost77x241025 q (by simpa only [q,shift76] using prices)) (quadPrice76 q band) (octPrice77 q band) a19 (ueI q band.xx) (uej q band.cc) a298 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9015 q band) (BF9016 q band) (BF9008 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6081 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a20 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ui3 q gFee neg) (ugC q bad) a294 a300 a302 a307 a320 a327 a348 a551 a728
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
  ·exact uBqM (z:=q) (atom4822 q badx23) (atom4824 q bad75) (LF6181 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9642 q gate.cross22) (atom18 q gate.short63) a298 (uej q band.cc) (BF9019 q band) a130 a714 a728 (atom9 q gate.crossPlus73) (LF5221 q (by simpa only [q,shift76] using spduo)) (ulDWide q b.n3 badx23) (useAtom78x5156 q bad75 b.n3) a20 a65 a115 a118 a127 a143 a144 a159 (ui2 q gFee pos) (uhRWide q b.n3 badx6) a294 a300 a302 a307 a320 (ubz q pos) a331 a348 a349 a558
  ·exact uBqN (z:=q) (atom4822 q badx23) (atom4824 q bad75) (guard77x9642 q gate.cross22) (uiN q b.p16) (uej q band.cc) (ueI q band.xx) (LF6181 q (by simpa only [q,shift76] using prices)) (give59 q (by simpa only [q,shift76] using prices)) (ueC q b.p14) a298 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9056 q band) (BF9005 q band) a714 a728 (atom9 q gate.crossPlus73) (LF5221 q (by simpa only [q,shift76] using spduo)) (ulDWide q b.n3 badx23) (useAtom78x5156 q bad75 b.n3) a20 a65 a115 a118 a127 a130 a143 a144 a159 (ui3 q gFee neg) (uhRWide q b.n3 badx6) a294 a300 a302 a307 a320 a331 a348 a349 a558
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqO (z:=q) a115 a118 (uej q band.cc) a298 a331 (ueI q band.xx) a349 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (quadPrice76 q band) a777 (ui6 q rfl) a12 a13 a65 a127 a130 a134 a143 a144 a159 (ui2 q gFee pos) (ugj q badL) a294 a302 a320 (ubz q pos) a327 a348 a350 a558 a714 a728
  ·exact uBqP (z:=q) (uej q band.cc) a298 (ueI q band.xx) (quadPrice76 q band) (fourGrid78 q band) (atom140972 q gate.crossRear9) (ug9 q b.p12) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) a349 a777 (ui6 q rfl) a12 a13 a65 a127 a130 a134 a140 a143 a144 a159 (ui3 q gFee neg) (ugj q badL) a294 a302 a320 a327 a333 a348 a350 a558 a714 a728
theorem uCYh {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d → 0≤d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 64 d C S74 → 0≤d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 64 d C → 0≤d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a65:=atom65 q triple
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
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtx (z:=q) (atom11 q gate.crossFour73) (ueC q b.p14) (uCFM q band) (BF8022 q band) a10 a19 a65 a115 a117 a125 a126 a133 a143 a144 (ui2 q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a728
  ·exact uAty (z:=q) (atom11 q gate.crossFour73) (ueC q b.p14) (uCFM q band) (BF8022 q band) a10 a19 a65 a115 a117 a125 a126 a133 a143 a144 (ui3 q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a728
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBx2 (z:=q) a19 a65 a115 a118 a127 a130 a143 a144 (ui2 q gFee pos) (ugb q bad) a294 a298 a302 a307 a320 a331 a349 a350 a728
  ·exact uAtw (z:=q) a19 a65 a115 a118 a127 a130 a133 a143 a144 (ui3 q gFee neg) (ugb q bad) a294 a297 a298 a304 a307 a320 a327 a346 a349 a350 a728
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBx3 (z:=q) a19 (unh q r.bn) (ui6 q ht) (boost77x241048 q prices) (octPrice77 q band) a293 a337 (ueC q b.p14) (quadPrice76 q band) a350 (give59 q prices) (uAxf q prices) (uCFM q band) (BF8022 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF6081 q J75 jf75 jp75))) a348 a117 a125 a126 a133 (uiY q bound) a304 a305 a313 a327 a65 a115 a118 a127 a130 a143 a144 a159 (ui2 q gFee pos) a294 a297 a298 a302 a307 a320 a331 a346 a349 a558 a583 a641 a728 (uhm q ⟨ht,bad⟩)
  ·exact uBx4 (z:=q) (boost77x241048 q prices) (octPrice77 q band) a19 (unh q r.bn) (BF9015 q band) (BF9016 q band) (ueC q b.p14) a350 (uAxf q prices) (quadPrice76 q band) (give59 q prices) (ui6 q ht) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF6081 q J75 jf75 jp75))) (uiy q b.r0) a348 a117 a125 a126 a133 (uiY q bound) a305 a313 a65 a115 a118 a122 a127 a130 a138 a143 a144 a159 (ui3 q gFee neg) a293 a294 a297 a298 a302 a304 a307 a320 a327 a337 a346 a349 a558 a583 a641 a728 a991 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=atom17 q failB
   have a65:=atom65 q triple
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
   ·exact uBx5 (z:=q) (atom4818 q bad8) (atom180567 q failB) (boost77x241141 q prices) (stairPrice77 q band) a133 a327 (ueC q b.p14) (atom4817 q failB) (atom4819 q bad9) (atom4821 q bad11) (BF9005 q band) (BF9015 q band) (ug9 q b.p12) (atom19 q gate.short41b) (uej q band.cc) (ueI q band.xx) (atom35 q fit.volume) (ujf q b.p13) (uiN q b.p16) (u3s q boostT) (BF9002 q geo.tr.1) a126 (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (atom0 q bad5) (uAwo q duo) (uge q lm) (atom11 q gate.crossFour73) (udW q r.dn) (uCKA q duo) (atom1 q bad1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5128j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5128j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF5129j q J75 jf75 jp75))) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a65 a115 a117 a118 a125 a143 a144 a159 (ui2 q gFee pos) a285 a295 a296 a306 a311 a320 (ubz q pos) a331 a348 a349 a350 a641 a728
   ·exact uBx6 (z:=q) (atom4818 q bad8) (atom180567 q failB) (boost77x241141 q prices) (ueC q b.p14) (atom4817 q failB) (atom4819 q bad9) (atom4821 q bad11) (BF9005 q band) (BF9015 q band) (BF9016 q band) (uej q band.cc) (udW q r.dn) (ueb q band.cap) a331 (ueI q band.xx) (atom0 q bad5) (uAwo q duo) (uge q lm) (atom10 q gate.crossFour68) (atom35 q fit.volume) (u3s q boostT) (atom1 q bad1) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5128j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF5128j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z => exact (Or.inr (LF5129j q J75 jf75 jp75))) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a65 a115 a117 a118 a125 a126 a133 a143 a144 a159 (ui3 q gFee neg) a285 a295 a296 a306 a311 a320 a327 a348 a349 a350 a641 a728
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have gFee:=rebate.1.1
   norm_num at gFee
   have a10:=atom10 q gate.crossFour68
   have a65:=atom65 q triple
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
   have a551:=uAwo q duo
   have a641:=uAfw q duo
   have a728:=uwx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBx7 (z:=q) (uej q band.cc) (ueI q band.xx) (ueC q b.p14) (uCFM q band) (BF8022 q band) (quadPrice76 q band) a10 a65 a115 a118 a125 a127 a130 a143 a144 a159 (ui2 q gFee pos) (ugM q bad) a294 a301 a302 a306 a307 a320 a331 a348 a350 a551 a641 a728
   ·exact uBx8 (z:=q) (atom8 q gate.cross15) (atom17 q failB) (ue8 q r.r3) a125 (uen q r.r4) (uiy q b.r0) (uft q boost0) (uej q band.cc) (ulq q jt) (uiE q gn) (ufd q r.ha) (uge q lm) (ufe q r.sn) (ueI q band.xx) (ueC q b.p14) (uCFM q band) (BF8022 q band) (quadPrice76 q band) a10 a65 a115 a118 a127 a130 a133 a143 a144 a159 (ui3 q gFee neg) (ugM q bad) a294 a301 a302 a304 a306 a307 a320 a327 a348 a350 a551 a641 a728
theorem uDgk {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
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
 have a499:=uAfk q (by simpa only [q,shift76] using prices)
 have a523:=uCJR q (by simpa only [q,shift76] using prices)
 have a524:=uAfl q (by simpa only [q,shift76] using prices)
 have a533:=uCJX q (by simpa only [q,shift76] using prices) rfl
 have a613:=uCKT q (by simpa only [q,shift76] using prices)
 have a746:=uCLU q (by simpa only [q,shift76] using prices)
 have a875:=uAyn q (by simpa only [q,shift76] using prices)
 have a944:=uAgt q (by simpa only [q,shift76] using prices)
 have a1115:=uAvf q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqR (z:=q) a19 a30 a115 a118 a127 a189 a190 (ugS q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a944
  ·exact uBqS (z:=q) a19 a30 a115 a118 a127 a130 a134 a189 a190 (ugS q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqT (z:=q) a30 a349 a613 (LF6014 q (by simpa only [q,shift76] using prices)) a298 a1115 (atom18 q gate.short63) a20 a115 a118 a127 a189 a190 (uf9 q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a523 a524
  ·exact uBqU (z:=q) (guard77x9642 q gate.cross22) a347 (guard77x9640 q gate.nqFour76) (rate78i6x186580 q prices) (half77 q band) a30 a613 a944 (uej q band.cc) a298 a349 (LF6014 q (by simpa only [q,shift76] using prices)) a1115 (atom18 q gate.short63) a20 a115 a118 a127 a130 a134 a189 a190 (uf9 q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a523 a524
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqV (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a189 a190 a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a746 a944
  ·exact uBqW (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a130 a134 a189 a190 a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a746 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqX (z:=q) a9 (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) a347 (BF9002 q geo.tr.1) (uCFb q band) (atom18 q gate.short63) a613 (LF6014 q (by simpa only [q,shift76] using prices)) a20 a30 a115 a118 a127 a189 a190 (ugA q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a523 a944
  ·exact uBqY (z:=q) a300 (boost77x241095 q (by simpa only [q,shift76] using spprices)) (uej q band.cc) (uCFb q band) (atom18 q gate.short63) a613 (LF6014 q (by simpa only [q,shift76] using prices)) a20 a30 a115 a118 a127 a130 a134 a189 a190 (ugA q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a523 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqZ (z:=q) (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (uCFt q band) (BF9002 q geo.tr.1) a746 (atom140972 q gate.crossRear9) a613 (uCFb q band) a298 (LF6014 q (by simpa only [q,shift76] using prices)) (atom12 q gate.cross3) (LF5131 q (by simpa only [q,shift76] using prices)) (atom11 q gate.crossFour73) a13 a115 a118 a127 a189 a190 (ugL q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a499 a523 a944
  ·exact uBqa (z:=q) (boost77x241095 q (by simpa only [q,shift76] using spprices)) (uCFt q band) (split145014 q gate.cross145014) a746 (atom140972 q gate.crossRear9) a613 (uCFb q band) a298 (LF6014 q (by simpa only [q,shift76] using prices)) (atom12 q gate.cross3) (LF5131 q (by simpa only [q,shift76] using prices)) (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a134 a189 a190 (ugL q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a499 a523 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqc (z:=q) a13 a30 a115 a118 a127 a189 a190 (ugK q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a746 a944
  ·exact uBqd (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ugK q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a746 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqe (z:=q) a13 a30 a115 a118 a127 a189 a190 (ugJ q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a746 a944
  ·exact uBqf (z:=q) a13 a30 a115 a118 a127 a130 a134 a189 a190 (ugJ q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a746 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqg (z:=q) a9 a19 (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) a347 (uCGD q band) (BF9002 q geo.tr.1) a20 a30 a115 a118 a127 a189 a190 (ugC q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a944
  ·exact uBqh (z:=q) (atom18 q gate.short63) a300 (boost77x241095 q (by simpa only [q,shift76] using spprices)) a19 (uej q band.cc) a347 (LF6014 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9010 q band) a20 a30 a115 a118 a127 a130 a134 a189 a190 (ugC q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqi (z:=q) a349 a746 (LF5131 q (by simpa only [q,shift76] using prices)) a13 a127 a130 a134 a189 a190 (ugE q bad) a294 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a348 a350 a499 a523 a875 a944
  ·exact uBqj (z:=q) a298 a341 (LF6014 q (by simpa only [q,shift76] using prices)) a349 a746 (LF5131 q (by simpa only [q,shift76] using prices)) a13 a127 a130 a134 a140 a189 a190 (ugE q bad) a294 a302 a307 (ues q fee neg) a320 a327 a333 a337 a348 a350 a499 a523 a875 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuH (z:=q) (atom11 q gate.crossFour73) a298 (LF5131 q (by simpa only [q,shift76] using prices)) a10 a19 a127 a130 a134 a189 a190 (ugB q bad) a294 a302 (uer q fee pos) (ubz q pos) a327 a337 a347 a348 a349 a350 a499 a613 a944
  ·exact uBuI (z:=q) (LF6014 q (by simpa only [q,shift76] using prices)) (atom11 q gate.crossFour73) a298 a523 (uej q band.cc) (LF5131 q (by simpa only [q,shift76] using prices)) a10 a19 a130 a140 a189 a190 (ugB q bad) a294 a302 (ues q fee neg) a327 a333 a337 a347 a348 a349 a350 a499 a524 a613 a944
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqk (z:=q) a130 a347 a613 (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) (LF6014 q (by simpa only [q,shift76] using prices)) (atom18 q gate.short63) a298 a523 a944 (LF5226 q (by simpa only [q,shift76] using spprices)) (LF5131 q (by simpa only [q,shift76] using prices)) (useAtom78x5156 q bad75 b.n3) a20 a115 a118 a127 a189 a190 (uhRWide q b.n3 badx6) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a524
  ·exact uBql (z:=q) (uej q band.cc) a347 (atom4822 q badx23) (atom4824 q bad75) (LF6014 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (atom18 q gate.short63) a190 a298 a523 (LF5226 q (by simpa only [q,shift76] using spprices)) (LF5131 q (by simpa only [q,shift76] using prices)) (useAtom78x5156 q bad75 b.n3) (ulDWide q b.n3 badx23) a9 a20 a115 a118 a127 a130 a189 (uhRWide q b.n3 badx6) a294 a300 a302 (ues q fee neg) a320 a331 a337 a341 a346 a348 a349 a499 a524 a533 a613 a944 a1115
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqn (z:=q) a341 (LF6014 q (by simpa only [q,shift76] using prices)) a349 a746 (LF5131 q (by simpa only [q,shift76] using prices)) a13 a127 a130 a189 a190 (ugj q badL) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a350 a499 a523 a875 a944
  ·exact uBqo (z:=q) (atom12 q gate.cross3) a341 (LF6014 q (by simpa only [q,shift76] using prices)) a349 a746 (LF5131 q (by simpa only [q,shift76] using prices)) a13 a127 a130 a134 a140 a189 a190 (ugj q badL) a294 a300 a302 (ues q fee neg) a320 a327 a333 a337 a348 a350 a499 a523 a524 a944
theorem uCYs {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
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
 have a944:=uAgt q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBx9 (z:=q) a350 (LF5131 q prices) (ugD78a q mv.dn mv.tn bad) (uz4 q r.r5) a125 a130 a305 a313 (uiN q b.p16) a331 (ujf q b.p13) (guard77x9640 q gate.nqFour76) (u2A q geo.tr.1) (LF6014 q prices) (BF9010 q band) (atom11 q gate.crossFour73) a30 a115 a117 a118 a126 a189 a190 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 (uer q fee pos) a320 (ubz q pos) a337 a341 a348 a349 a875 a944
  ·exact uByA (z:=q) a350 (ugD78a q mv.dn mv.tn bad) (LF5131 q prices) (guard77x9640 q gate.nqFour76) (ugD77a q mv.dn mv.tn bad) (LF6014 q prices) (uej q band.cc) (BF9010 q band) (atom11 q gate.crossFour73) a30 a115 a117 a125 a126 a133 a189 a190 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a305 a313 (ues q fee neg) a320 a327 a337 a341 a348 a349 a875 a944
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByB (z:=q) a19 a115 a118 a127 a130 a189 a190 (ugb q bad) a294 a297 a298 a307 (uer q fee pos) a320 a331 a337 a341 a346 a349 a350 a944
  ·exact uByC (z:=q) a19 a30 a115 a118 a127 a130 a133 a189 (ugb q bad) a294 a297 a298 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a349 a350 a944
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByD (z:=q) (half77 q band) (LF6178 q prices) a130 (LF6014 q prices) (uiN q b.p16) (LF6176 q prices) (ug9 q b.p12) (ujf q b.p13) (urv q mv.roof.ldeg) (LF6179 q prices) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9010 q band) a297 a346 (uCJR q prices) (LF5130 q prices) (LF5131 q prices) a117 a126 (uiY q bound) a304 a305 a313 a348 (uCKT q prices) (BF8033 q band) a19 a30 a115 a118 a127 a189 a190 a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a349 a350 a499 a524 a804 a944 (uhm q ⟨ht,bad⟩)
  ·exact uByE (z:=q) (payJX520202 q prices) (LF6178 q prices) a297 a346 (LF6176 q prices) (LF6014 q prices) (uiy q b.r0) (uCKT q prices) (ui6 q ht) (LF5130 q prices) (LF5131 q prices) (BF8033 q band) a19 a30 a115 a118 a127 a130 a133 a189 a190 a294 a298 a302 a304 (ues q fee neg) a320 a327 a337 a341 a349 a350 a499 a524 a804 a944 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a17:=atom17 q failB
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
   ·exact uByF (z:=q) (atom4818 q bad8) (atom180567 q failB) (BF9003 q geo.tr.2) (half77 q band) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (BF9002 q geo.tr.1) (uf5 q r.tn) (atom4817 q failB) (LF5131 q prices) (atom3 q bad4) (LF6014 q prices) (LF6178 q prices) (udt q b.n3) (LF6179 q prices) a126 (atom6 q bad6) (atom7 q bad7) (uAgt q prices) (umJ q ln) (LF5132 q prices) (atom30 q fine512) (LF5133 q prices) (BF8033 q band) (atom1 q bad1) (atom2 q bad3) a17 a115 a117 a118 a125 a189 a190 a285 a294 a295 a296 a306 a312 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a499 a524 a804
   ·exact uByG (z:=q) (atom180607 q failB) (uiE q gn) (payJX520200 q prices) (payJX520202 q prices) (uf5 q r.tn) (umJ q ln) (atom4817 q failB) a331 (atom3 q bad4) (LF6014 q prices) (LF6178 q prices) (LF6179 q prices) (udt q b.n3) (atom6 q bad6) (atom7 q bad7) (LF5132 q prices) (uAgt q prices) (LF5133 q prices) (LF5131 q prices) (BF8033 q band) (atom1 q bad1) (atom2 q bad3) a17 a115 a117 a118 a125 a126 a133 a189 a190 a285 a294 a295 a296 a306 a312 (ues q fee neg) a320 a327 a337 a341 a348 a349 a499 a524 a804
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a30:=atom30 q fine512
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
   have a944:=uAgt q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByH (z:=q) a17 a19 a30 a115 a117 a125 a126 a189 a190 (ugM q bad) a285 a294 a299 a302 a303 a312 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a804 a944
   ·exact uByI (z:=q) a17 a19 a30 a115 a117 a125 a126 a133 a189 a190 (ugM q bad) a285 a294 a299 a302 a303 a305 a312 a313 (ues q fee neg) a320 a327 a337 a341 a348 a350 a804 a944
theorem stp128 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q fine128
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
 have a355:=give6 q (by simpa only [q,shift76] using prices)
 have a358:=give9 q (by simpa only [q,shift76] using prices)
 have a377:=give28 q (by simpa only [q,shift76] using prices)
 have a561:=uCJq q (by simpa only [q,shift76] using spprices)
 have a571:=uAwr q (by simpa only [q,shift76] using prices)
 have a572:=uCJz q (by simpa only [q,shift76] using prices) rfl (by norm_num [q])
 have a743:=uCLS q (by simpa only [q,shift76] using prices)
 have a873:=uAyl q (by simpa only [q,shift76] using prices)
 have a966:=uml q geo.tr.1
 have a1011:=usA q geo.tr.2
 have a1080:=uAAm q band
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
  ·exact uBqr (z:=q) a115 a331 (ujf q b.p13) a341 a347 (guard77x9642 q gate.cross22) a18 a1080 (BF9020 q band) a20 a118 a122 a127 a130 a134 a139 a151 a152 (uf9 q bad) a293 a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a327 a330 a337 a348 a349 a355 a358 a1131 a1099 a1011
  ·exact uBqs (z:=q) (uCEm q band) (uAvb q band) a18 (BF9048 q band) a20 a115 a118 a127 a130 a134 a151 (uf9 q bad) a293 a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a349 a355 a358 a1084 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqt (z:=q) a13 (atom34 q bad) a115 a118 a127 a151 a152 a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a571 a743
  ·exact uBqu (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a134 a151 a152 a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a571 a743
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqv (z:=q) a18 a293 (u0O q band) (BF8048 q band) (rate78i6x186280 q prices) (guard77x9642 q gate.cross22) a347 (guard77x9640 q gate.nqFour76) (uAAm q band) (BF9039 q band) a20 a28 a115 a118 a122 a127 a130 a134 a139 a151 a152 (ugA q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a327 a330 a337 a348 a355 a358 a377 a571 a1132 a966 a1011
  ·exact uBqw (z:=q) a18 (uAez q band) (rate78i6x186280 q prices) (rate78i6x186342 q prices) (guard77x9642 q gate.cross22) a152 a347 (guard77x9640 q gate.nqFour76) (uCFw q band) (BF9028 q band) (BF9039 q band) (row68950 q band) a20 a28 a115 a118 a127 a130 a134 a151 (ugA q bad) a293 a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a355 a358 a377 a571 a1133 a1080
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqy (z:=q) (uAAm q band) (BF9039 q band) a743 (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) a12 a130 a28 a377 a293 a341 a1131 (atom11 q gate.crossFour73) a13 a115 a118 a127 a151 a152 (ugL q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a345 a348 a349 a355 a358 a572
  ·exact uBqz (z:=q) (uAFF q band) (atom140972 q gate.crossRear9) a743 (uAvb q band) a1080 a12 a28 a341 a377 a1131 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a134 a151 (ugL q bad) a293 a294 a298 a302 (ues q fee neg) a320 a327 a337 a345 a348 a349 a355 a358 a572
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq0 (z:=q) a349 (boost77x241097 q (by simpa only [q,shift76] using spprices)) (atom11130 q gate.crossEven73x77) a13 a115 a118 a127 a151 a152 (ugK q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a571 a743
  ·exact uBq1 (z:=q) a349 (boost77x241097 q (by simpa only [q,shift76] using spprices)) (atom11130 q gate.crossEven73x77) a13 a115 a118 a127 a130 a134 a151 a152 (ugK q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a571 a743
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq2 (z:=q) a28 (boost77x241097 q (by simpa only [q,shift76] using spprices)) a130 a330 (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) a12 a13 a115 a118 a127 a151 a152 (ugJ q bad) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a571 a743
  ·exact uBq3 (z:=q) a349 a355 (boost77x241028 q (by simpa only [q,shift76] using prices)) (boost77x241097 q (by simpa only [q,shift76] using spprices)) a28 a293 a377 (atom11130 q gate.crossEven73x77) (BF9028 q band) a12 a13 a115 a118 a127 a130 a134 a151 a152 (ugJ q bad) a294 a300 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a571 a743
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq4 (z:=q) (boost77x241028 q (by simpa only [q,shift76] using prices)) a966 (uAez q band) (uAAm q band) (bandU791354 q band) a19 (rate78i6x186342 q prices) (guard77x9642 q gate.cross22) (rate78i6x186280 q prices) a347 (guard77x9640 q gate.nqFour76) (BF9048 q band) (row68950 q band) a115 a293 a18 (BF9003 q geo.tr.2) (BF9028 q band) (BF9044 q band) (BF9039 q band) (BF9020 q band) a20 a28 a118 a122 a127 a130 a134 a139 a151 a152 (ugC q bad) a294 a298 a300 a302 (uer q fee pos) a320 (ubz q pos) a327 a330 a331 a337 a348 a355 a358 a377 a571 a1132 a1099 a1011
  ·exact uBq5 (z:=q) (boost77x241028 q (by simpa only [q,shift76] using prices)) (BF8010 q band) a19 a152 (rate78i6x186342 q prices) (guard77x9642 q gate.cross22) (rate78i6x186280 q prices) a347 (guard77x9640 q gate.nqFour76) a18 (BF9028 q band) (BF9048 q band) (BF9038 q band) (BF9044 q band) (BF9058 q band) a20 a28 a115 a118 a127 a130 a134 a151 (ugC q bad) a293 a294 a298 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a355 a358 a377 a571 a1134 a1080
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
  ·exact uBq9 (z:=q) a134 a139 a327 (atom4822 q badx23) (guard77x9640 q gate.nqFour76) (atom9 q gate.crossPlus73) a122 a330 (ujf q b.p13) a347 a377 (atom4823 q badx6) (atom4824 q bad75) (u2A q geo.tr.1) a298 a130 a293 a1133 (BF9018 q band) a28 (LF5227 q (by simpa only [q,shift76] using spprices)) (uhRWide q b.n3 badx6) (useAtom78x5156 q bad75 b.n3) a18 a20 a115 a118 a127 a151 a152 (ulDWide q b.n3 badx23) a294 a300 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a349 a355 a561
  ·exact uBrA (z:=q) (atom4823 q badx6) (atom4824 q bad75) a298 a1131 (BF9018 q band) a151 a28 (LF5227 q (by simpa only [q,shift76] using spprices)) (uhRWide q b.n3 badx6) (useAtom78x5156 q bad75 b.n3) a18 a20 a115 a118 a127 a130 (ulDWide q b.n3 badx23) a293 a294 a300 a302 a307 (ues q fee neg) a320 a331 a337 a341 a348 a349 a355 a561
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrB (z:=q) a28 a307 (ui6 q rfl) a13 a127 a130 a134 a151 a152 (ugj q badL) a294 a302 (uer q fee pos) a320 (ubz q pos) a327 a337 a345 a348 a350 a355 a358 a377 a572 a743
  ·exact uBrC (z:=q) a307 a341 a355 (ui6 q rfl) a13 a130 a140 a151 (umf q badR) (ugj q badL) a293 a294 a302 (ues q fee neg) a320 a327 a333 a337 a345 a348 a350 a358 a377 a572 a743 a873
theorem uCYt {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a28:=atom28 q fine128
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
 have a355:=give6 q prices
 have a358:=give9 q prices
 have a377:=give28 q prices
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
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByJ (z:=q) (u0O q band) (BF8048 q band) (uz4 q r.r5) a130 a305 a313 a330 a332 (BF9002 q geo.tr.1) (guard77x9640 q gate.nqFour76) a350 a118 a331 a293 a341 (BF9028 q band) (atom11 q gate.crossFour73) a115 a117 a125 a126 a133 a151 a152 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a348 a349 a355 a358 a873
  ·exact uByK (z:=q) (uAFF q band) (uAvb q band) (BF9048 q band) (guard77x9640 q gate.nqFour76) a130 a151 a350 (BF9028 q band) (atom11 q gate.crossFour73) a115 a117 a125 a126 a133 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 (ues q fee neg) a320 a327 a337 a341 a348 a349 a355 a358 a873
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByL (z:=q) a19 a115 a118 a127 a130 a151 a152 (ugb q bad) a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a349 a350 a355 a377
  ·exact uByM (z:=q) a19 a115 a118 a127 a130 a133 (ugb q bad) a293 a294 a297 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a349 a350 a377
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByN (z:=q) (urv q r.r2) (LF6253 q prices) (LF6254 q prices) (BF9003 q geo.tr.2) (LF6229 q prices) (LF6119 q prices) (BF9044 q band) (LF5134 q prices) (LF5135 q prices) a19 a28 a115 a118 a122 a127 a130 a151 a152 a293 a294 a297 a298 a302 (uer q fee pos) a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a348 a349 a350 a355 a358 a377 a462 a637 a759 a883 a1040 a1071 a1072 a970 a966 a1008 (uhm q ⟨ht,bad⟩)
  ·exact uByO (z:=q) (LF6120 q prices) (rate78i6x184414 q prices) (rate78i6x184432 q prices) (u0O q band) (uAet q band) (BF8010 q band) (BF8011 q band) (span128x77 q band) (row68950 q band) (LF6229 q prices) (LF6253 q prices) (LF6119 q prices) (LF6254 q prices) (uiy q b.r0) (LF5134 q prices) (LF5135 q prices) (BF8034 q band) a19 a28 a115 a118 a122 a127 a130 a133 a138 a151 a293 a294 a297 a298 a302 a304 (ues q fee neg) a320 a327 a337 a341 a346 a348 a349 a350 a355 a358 a377 a462 a637 a759 a883 a1073 a1074 a1075 a1026 a991 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have a17:=atom17 q failB
   have a28:=atom28 q fine128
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
   have a355:=give6 q prices
   have a358:=give9 q prices
   have a462:=uAff q prices
   have a637:=uAxB q prices
   have a759:=uAxt q prices
   have a883:=uAgX q prices
   have a972:=uAvi q band
   have a1076:=uCFV q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByP (z:=q) (give28 q prices) (atom180567 q failB) (rate78i6x184414 q prices) (rate78i6x184432 q prices) (rate78i6x186520 q prices) (boost77x241028 q prices) (boost77x241142 q spprices) (atom791719 q failB) (atom792419 q failB) (atom792426 q failB) (uCEr q band) (BF9039 q band) (bandU791339 q band) (uiE q gn) (rate78i8x149240 q prices) (rate78i8x149241 q prices) (atom180591 q failB) (atom180607 q failB) (uiy q b.r0) (BF9048 q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) a358 (atom4818 q bad8) (boost77x20832 q prices) (uz4 q r.r5) (uk5 q r.r7) (atom4817 q failB) (usA q geo.tr.2) (u2A q geo.tr.1) (umJ q ln) (LF6119 q prices) (LF6120 q prices) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (ufd q r.ha) (ufe q r.sn) (uf5 q r.tn) a341 (LF6254 q prices) (uml q geo.tr.1) (u0O q band) (BF9044 q band) (BF9049 q band) (BF9020 q band) (udh q b.n0) (LF5134 q prices) (uCFS q band) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a28 a115 a117 a118 a125 a126 a133 a151 a152 a285 a293 a294 a295 a296 a306 a307 a312 (uer q fee pos) a320 (ubz q pos) a327 a331 a337 a349 a350 a355 a462 a637 a759 a883 a1076
   ·exact uByQ (z:=q) (atom4818 q bad8) (rate78i8x149240 q prices) (atom180567 q failB) (boost77x241028 q prices) (boost77x241142 q spprices) (boost77x241325 q spprices) (atom791719 q failB) (atom792419 q failB) (atom792426 q failB) (atom792429 q failB) (cash796612 q (pay78.1.2.1 rfl rfl neg)) (span128x77 q band) (bandU791334 q band) (bandU791339 q band) (bandU791354 q band) (shapeU791744 q band) (zero792159 q band) (uiE q gn) (atom180591 q failB) (atom180607 q failB) (rate78i6x186520 q prices) (rate78i6x184414 q prices) (rate78i6x184432 q prices) (BF9050 q band) (BF9055 q band) (give28 q prices) (boost77x20832 q prices) (uAvb q band) (uAet q band) (BF8037 q band) (BF8048 q band) (LF6119 q prices) (atom4817 q failB) (LF6120 q prices) (ueR q b.p17) (umJ q ln) (uf5 q r.tn) (u0O q band) (BF9039 q band) (udh q b.n0) (LF5134 q prices) (uAvU q band) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a28 a115 a117 a118 a125 a126 a133 a151 a285 a293 a294 a295 a296 a306 a307 a312 (ues q fee neg) a320 a327 a331 a337 a341 a349 a350 a355 a358 a462 a637 a759 a883 a972
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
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
   have a377:=give28 q prices
   have a462:=uAff q prices
   have a571:=uAwr q prices
   have a883:=uAgX q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByR (z:=q) a117 (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (useAtom78x5003 q fit.range) a17 a19 a115 a118 a125 a126 a133 a151 a152 (ugM q bad) a285 a294 a299 a302 a303 a307 a312 (uer q fee pos) a320 a327 a331 a337 a348 a377 a462 a571 a883
   ·exact uByS (z:=q) (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (useAtom78x5003 q fit.range) a17 a19 a115 a117 a125 a126 a133 (ugM q bad) a285 a293 a294 a299 a302 a303 a307 a312 (ues q fee neg) a320 a327 a331 a337 a341 a348 a377 a462 a571 a883
theorem stp16 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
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
 have a278:=give2 q (by simpa only [q,shift76] using spprices)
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
 have a463:=uAfg q (by simpa only [q,shift76] using prices)
 have a715:=uATr q (by simpa only [q,shift76] using prices)
 have a716:=uATs q (by simpa only [q,shift76] using prices)
 have a947:=uAUD q (by simpa only [q,shift76] using prices)
 have a1001:=uqG q geo.tr.1
 have a1005:=uyi q band
 have a1077:=uCFW q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByT (z:=q) (BF186313 q band) a1077 a8 a19 a115 a118 a127 a130 a131 (ugS q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a350 a463 a715 a716 a947 a1005
  ·exact uByU (z:=q) (BF9634 q band) a347 (guard77x9640 q gate.nqFour76) (BF9053 q band) a1077 a8 a19 a115 a118 a127 a130 a134 (ugS q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a463 a715 a716 a947 a1005
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByV (z:=q) a9 a20 a115 a118 a127 a130 a131 (uf9 q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a348 a349 a715 a947
  ·exact uByW (z:=q) (atom18 q gate.short63) a347 (guard77x9642 q gate.cross22) (BF9053 q band) a9 a20 a115 a118 a127 a130 a134 (uf9 q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a349 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByX (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a131 a293 a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a348 a349 a350 a715 a947
  ·exact uByY (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a134 a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a349 a350 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByZ (z:=q) a8 a19 a115 a118 a127 a130 a131 (ugA q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a350 a463 a715 a716 a947 a1005
  ·exact uBya (z:=q) a347 (guard77x9640 q gate.nqFour76) (BF9053 q band) a8 a19 a115 a118 a127 a130 a134 (ugA q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a463 a715 a716 a947 a1005
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByb (z:=q) a9 (atom11 q gate.crossFour73) a115 a118 a127 a130 a131 (ugL q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a348 a349 a715 a947
  ·exact uByc (z:=q) a9 (atom11 q gate.crossFour73) a115 a118 a127 a130 a134 (ugL q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a349 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByd (z:=q) a13 a115 a118 a127 a130 a131 (ugK q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a348 a349 a350 a715 a947
  ·exact uBye (z:=q) a13 a115 a118 a127 a130 a134 (ugK q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a349 a350 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByf (z:=q) a12 a13 a115 a118 a127 a130 a131 (ugJ q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 a331 a337 a348 a350 a715 a947
  ·exact uByg (z:=q) a12 a13 a115 a118 a127 a130 a134 (ugJ q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByh (z:=q) (BF186313 q band) a347 (BF9634 q band) a8 a19 a115 a118 a122 a127 a130 a131 a134 a139 (ugC q bad) a293 a294 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a332 a337 a348 a350 a463 a715 a716 a1077 a1005 a1001
  ·exact uByi (z:=q) (BF186313 q band) a947 (guard77x9640 q gate.nqFour76) (BF9053 q band) a347 (BF9634 q band) a8 a19 a115 a118 a127 a130 a131 a134 (ugC q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a337 a341 a348 a350 a463 a715 a716 a1077 a1005
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByj (z:=q) (atom10 q gate.crossFour68) a716 (atom11 q gate.crossFour73) a12 a127 a130 a131 a132 a134 (ugE q bad) a294 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a327 a337 a348 a463 a715 a947
  ·exact uByk (z:=q) (atom10 q gate.crossFour68) a716 (atom11 q gate.crossFour73) a12 a127 a130 a131 a134 a140 (ugE q bad) a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a333 a337 a348 a463 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByl (z:=q) a293 a307 a320 a331 (by change ((-319566000)+(1000*q.x1+(2600*q.x4+(1300*q.x5+(-1197)*q.x6))))≤0;dsimp only [q];linarith only [b.short39]) (by change ((-294341000000)+(1000000*q.x1+((-78860)*q.x27+(2409906*q.x4+(1204858*q.x5+(-1123419)*q.x6)))))<0;dsimp only [q];linarith only [gate.cross13]) a347 a716 (BF9053 q band) a8 a19 a115 a118 a127 a130 a131 a132 a134 (ugB q bad) a294 a298 a302 (uer q fee pos) (ubz q pos) a327 a337 a348 a350 a463 a715 a947
  ·exact uBym (z:=q) a115 a118 a130 a134 a293 a307 a320 a341 a716 (by change ((-319566000)+(1000*q.x1+(2600*q.x4+(1300*q.x5+(-1197)*q.x6))))≤0;dsimp only [q];linarith only [b.short39]) (by change ((-294341000000)+(1000000*q.x1+((-78860)*q.x27+(2409906*q.x4+(1204858*q.x5+(-1123419)*q.x6)))))<0;dsimp only [q];linarith only [gate.cross13]) (BF9053 q band) a8 a19 a127 a129 a131 a132 a139 a140 (ugB q bad) a294 a298 a302 (ues q fee neg) a327 a333 a337 a347 a348 a350 a463 a715 a947
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByn (z:=q) a347 (atom4823 q badx6) (guard77x9640 q gate.nqFour76) a19 a463 a715 a8 a131 a1005 a9 a20 a115 a118 a127 a130 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) a278 a293 a294 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a348 a349 a947
  ·exact uByo (z:=q) (atom10 q gate.crossFour68) (u1h q b.cor) a716 (BF9053 q band) a347 (atom4823 q badx6) (guard77x9640 q gate.nqFour76) a130 a19 a463 a715 a8 a1005 a9 a20 a115 a118 a127 a134 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) a278 a293 a294 a298 a302 a307 (ues q fee neg) a320 a327 a331 a337 a341 a348 a349 a947
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByp (z:=q) a8 a13 a140 a333 a349 a716 (uAvV q band) a12 a115 a118 a127 a130 a131 a132 a134 (umf q badR) (ugj q badL) a294 a298 a302 a307 (uer q fee pos) a320 a327 a337 a348 a350 a715 a947
  ·exact uByq (z:=q) a8 a13 a115 a118 a293 a341 a349 a716 (uAvV q band) a12 a127 a130 a131 a132 a134 a140 (umf q badR) (ugj q badL) a294 a298 a302 a307 (ues q fee neg) a320 a327 a333 a337 a348 a350 a715 a947
theorem movp16 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a43:=atom43 q fit.area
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
 have a463:=uAfg q prices
 have a636:=uAxA q prices
 have a649:=uAxF q prices
 have a715:=uATr q prices
 have a716:=uATs q prices
 have a842:=uAyb q prices
 have a947:=uAUD q prices
 have a1005:=uyi q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByr (z:=q) (atom11 q gate.crossFour73) a115 a117 a125 a126 a131 a133 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 (uer q fee pos) a320 a327 a337 a348 a349 a350 a715 a947
  ·exact uBys (z:=q) (atom11 q gate.crossFour73) a115 a117 a125 a126 a133 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 (ues q fee neg) a320 a327 a337 a341 a348 a349 a350 a715 a947
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByt (z:=q) a298 a715 a8 a19 a115 a118 a127 a130 a131 (ugb q bad) a293 a294 a297 a302 a307 (uer q fee pos) a320 a331 a337 a346 a349 a350 a463 a947
  ·exact uByu (z:=q) (uiy q b.r0) (u1h q b.cor) a298 a715 a8 a19 a115 a118 a127 a130 a133 (ugb q bad) a293 a294 a297 a302 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a349 a350 a463 a947
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByv (z:=q) a11 (atom12 q gate.cross3) a349 (LF6165 q prices) a8 a19 a43 a115 a118 a127 a130 a131 a132 a284 a293 a294 a297 a298 a302 a307 (uer q fee pos) a320 (ubz q pos) a331 a337 a346 a347 a350 a463 a636 a649 a715 a716 a842 a947 a1005 (uhm q ⟨ht,bad⟩)
  ·exact uByw (z:=q) (atom10 q gate.crossFour68) (atom35 q fit.volume) (u1h q b.cor) a348 (BF186323 q band) a11 (atom12 q gate.cross3) (uiy q b.r0) a349 (LF6165 q prices) a8 a19 a43 a115 a118 a127 a130 a131 a133 a284 a293 a294 a297 a298 a302 a304 a307 (ues q fee neg) a320 a327 a337 a341 a346 a347 a350 a463 a636 a649 a715 a716 a842 a947 a1005 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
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
   have a715:=uATr q prices
   have a716:=uATs q prices
   have a842:=uAyb q prices
   have a947:=uAUD q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByx (z:=q) (atom4 q bad2) (atom35 q fit.volume) (ugu q r.ht) a348 (ueh q b.n1) (atom4817 q failB) (atom180567 q failB) (boost77x241051 q prices) (BF9053 q band) (guard77x9642 q gate.cross22) (BF186313 q band) (atom4819 q bad9) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) (atom9 q gate.crossPlus73) (LF6165 q prices) (ueo q b.p11) a130 (atom19 q gate.short41b) a293 (ujr q hoff) (ug5 q rfl) (atom8 q gate.cross15) (uAfg q prices) a715 a947 (useAtom78x5043 q fit.low) (uid q gm) (atom0 q bad5) (ue8 q r.r3) (uuD q (by have v75:=band.mn;norm_num at v75;exact v75)) a295 (uf5 q r.tn) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (LF5136 q prices) (LF5137 q prices) (BF8035 q band) (atom5 q bad0) a10 a17 a115 a118 a125 a126 a131 a133 a284 a285 a294 a302 a303 a306 a307 a312 (uer q fee pos) a320 (ubz q pos) a327 a331 a337 a350 a636 a649 a716 a842
   ·exact uByy (z:=q) (atom35 q fit.volume) (u1h q b.cor) (ugu q r.ht) (umJ q ln) a716 (boost77x241051 q prices) (BF9053 q band) (guard77x9642 q gate.cross22) (BF186313 q band) (atom4817 q failB) (atom4819 q bad9) (guard77x9640 q gate.nqFour76) (ueo q b.p11) (uiy q b.r0) (uqA q b.hz) (uAvV q band) (atom11 q gate.crossFour73) (atom9 q gate.crossPlus73) (LF6165 q prices) (uf5 q r.tn) (ue8 q r.r3) a126 (atom19 q gate.short41b) (ujr q hoff) a302 (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (ueC q b.p14) (ug5 q rfl) (atom8 q gate.cross15) (uAfg q prices) (useAtom78x5003 q fit.range) a284 (ueh q b.n1) (uge q lm) (atom0 q bad5) a131 (LF5136 q prices) (LF5137 q prices) (BF8035 q band) (atom4 q bad2) (atom5 q bad0) a10 a17 a115 a118 a125 a130 a133 a285 a293 a294 a295 a296 a306 a307 (ues q fee neg) a320 a327 a331 a337 a348 a350 a636 a649 a715 a842 a947
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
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
   have a463:=uAfg q prices
   have a715:=uATr q prices
   have a716:=uATs q prices
   have a947:=uAUD q prices
   have a1005:=uyi q band
   have a1048:=uAvX q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByz (z:=q) (atom9 q gate.crossPlus73) (atom10 q gate.crossFour68) (atom18 q gate.short63) (atom27 q fit.size) (atom35 q fit.volume) (udh q b.n0) (atom180567 q failB) (BF9053 q band) (BF186313 q band) (uiz q b.r3) (uhS q b.p13) (ug3 q jn) (uqA q b.hz) (uAyb q prices) (BF9634 q band) (LF6165 q prices) (guard77x9640 q gate.nqFour76) (uCFW q band) a8 a17 a19 a43 a115 a118 a125 a127 a130 a131 a133 (ugM q bad) a284 a285 a293 a294 a297 a298 a299 a302 a303 a307 a312 (uer q fee pos) a320 (ubz q pos) a327 a331 a337 a346 a350 a463 a715 a716 a947 a1048
   ·exact uBy0 (z:=q) (atom9 q gate.crossPlus73) (atom10 q gate.crossFour68) (atom20 q gate.wr72) (atom35 q fit.volume) (uiy q b.r0) (udh q b.n0) (BF9053 q band) (BF186313 q band) (uqA q b.hz) (BF9634 q band) (LF6165 q prices) (guard77x9640 q gate.nqFour76) (uCFW q band) a8 a17 a19 a43 a115 a118 a125 a127 a130 a131 a133 (ugM q bad) a284 a285 a293 a294 a297 a298 a299 a302 a303 a304 a307 a312 (ues q fee neg) a320 a327 a331 a337 a341 a346 a350 a463 a715 a716 a947 a1005
theorem uDgl {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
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
 have a614:=uAw2 q (by simpa only [q,shift76] using prices)
 have a747:=uCLV q (by simpa only [q,shift76] using prices)
 have a945:=uAUB q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrD (z:=q) a19 a31 a115 a118 a127 a204 a205 (ugS q bad) a294 a298 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a945
  ·exact uBrE (z:=q) a19 a31 a115 a118 a127 a130 a134 a204 a205 (ugS q bad) a294 a298 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrF (z:=q) a20 a31 a115 a118 a127 a204 a205 (uf9 q bad) a294 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a614 a945
  ·exact uBrG (z:=q) a18 a300 a20 a31 a115 a118 a127 a130 a134 a204 a205 (uf9 q bad) a294 a302 (ues q fee neg) a320 a327 a337 a341 a348 a349 a614 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrH (z:=q) a13 a31 (atom34 q bad) a115 a118 a127 a204 a205 a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a747 a945
  ·exact uBrI (z:=q) a13 a31 (atom34 q bad) a115 a118 a127 a130 a134 a204 a205 a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a747 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrK (z:=q) a18 a31 a115 a118 a127 a204 a205 (ugA q bad) a294 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a614 a945
  ·exact uBrL (z:=q) a18 a31 a115 a118 a127 a130 a134 a204 a205 (ugA q bad) a294 a302 (ues q fee neg) a320 a327 a337 a341 a348 a349 a614 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrM (z:=q) a747 (atom140972 q gate.crossRear9) (atom11 q gate.crossFour73) a13 a31 a115 a118 a127 a204 a205 (ugL q bad) a294 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a614 a945
  ·exact uBrN (z:=q) a747 (atom140972 q gate.crossRear9) a300 (atom12 q gate.cross3) (atom11 q gate.crossFour73) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ugL q bad) a294 a302 (ues q fee neg) a320 a327 a337 a341 a348 a349 a614 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrO (z:=q) a13 a31 a115 a118 a127 a204 a205 (ugK q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a747 a945
  ·exact uBrP (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ugK q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a747 a945
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrQ (z:=q) a13 a31 a115 a118 a127 a204 a205 (ugJ q bad) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a350 a747 a945
  ·exact uBrR (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ugJ q bad) a294 a300 a302 (ues q fee neg) a320 a327 a337 a341 a348 a350 a747 a945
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
  ·exact uBrX (z:=q) (atom4822 q badx23) (guard77x9640 q gate.nqFour76) a18 (atom4824 q bad75) (LF5228 q (by simpa only [q,mul_zero,add_zero] using spprices)) (usA q geo.tr.2) (u2A q geo.tr.1) (ug9 q b.p12) a130 a347 (atom9 q gate.crossPlus73) (ujf q b.p13) (uiN q b.p16) (BF9002 q geo.tr.1) a298 a945 (BF8013 q band) a20 a31 a115 a118 a127 a204 a205 (uhRWide q b.n3 badx6) a294 a300 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a614
  ·exact uBrY (z:=q) (atom4822 q badx23) (atom4824 q bad75) a293 a945 (ulDWide q b.n3 badx23) (LF5228 q (by simpa only [q,shift76] using spprices)) a20 a31 a115 a118 a127 a130 a204 a205 (uhRWide q b.n3 badx6) a294 a300 a302 (ues q fee neg) a320 a331 a337 a341 a348 a349 a614
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrZ (z:=q) a13 a31 a127 a130 a204 a205 (ugj q badL) a294 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a350 a747 a945
  ·exact uBra (z:=q) a300 (atom11130 q gate.crossEven73x77) a13 a31 a130 a140 a204 a205 (umf q badR) (ugj q badL) a294 a302 (ues q fee neg) a320 a327 a333 a337 a341 a348 a349 a350 a747 a945
theorem uCYu {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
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
 have a945:=uAUB q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBy1 (z:=q) (uz4 q r.r5) a130 a305 a313 (uiN q b.p16) (ujf q b.p13) (BF9002 q geo.tr.1) (atom11 q gate.crossFour73) a31 a115 a117 a125 a126 a204 a205 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a350 a945
  ·exact uBy2 (z:=q) (ugD78a q mv.dn mv.tn bad) (guard77x9640 q gate.nqFour76) (uej q band.cc) (BF8013 q band) (atom11 q gate.crossFour73) a31 a115 a117 a125 a126 a133 a204 a205 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a305 a313 (ues q fee neg) a320 a327 a337 a341 a348 a349 a350 a945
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
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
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
   have a945:=uAUB q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBy7 (z:=q) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (atom6 q bad6) a17 a31 a115 a117 a118 a125 a204 a205 a285 a294 a295 a296 a306 a312 (uer q fee pos) a320 (ubz q pos) a331 a337 a341 a348 a349 a775 a901 a945
   ·exact uBy8 (z:=q) (atom3 q bad4) (uAw2 q prices) (boost77x241143 q spprices) (atom7 q bad7) a331 (atom180591 q failB) (atom180607 q failB) (atom6 q bad6) a17 a31 a115 a117 a118 a125 a126 a133 a204 a205 a285 a294 a295 a296 a306 a312 (ues q fee neg) a320 a327 a337 a341 a348 a349 a775 a901 a945
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a20:=atom20 q gate.wr72
   have a31:=atom31 q fine2048
   have a43:=atom43 q fit.area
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
   have a945:=uAUB q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBy9 (z:=q) a17 a19 a31 a43 a115 a117 a118 a126 a204 a205 (ugM q bad) a285 a294 a299 a302 a303 a312 (uer q fee pos) a320 (ubz q pos) a337 a341 a348 a901 a945
   ·exact uBzA (z:=q) a17 a20 a31 a43 a115 a117 a125 a126 a133 a204 a205 (ugM q bad) a285 a294 a299 a302 a303 a305 a312 a313 (ues q fee neg) a320 a327 a337 a341 a348 a901 a945
end ProximityPrize.SubmissionBinaryLower.ucl
