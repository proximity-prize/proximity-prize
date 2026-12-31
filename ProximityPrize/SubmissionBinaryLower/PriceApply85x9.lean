import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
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
private theorem w1 {x t a i:ℚ} (h:0<=x) (g:1640000<144*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 90000000
private theorem h5 (q:Site74) (h:q.x1+3*(q.x4+q.x5)<=348200):F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem J8 (q:Site74) (h:q.x4+q.x5<=20272):F5043 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem w6 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem uDfu {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 64 d C S74->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 64 d C->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have D1:=(band.cut64x73 rfl).2
 have L4:=band.triple64x73 rfl
 have w5:=rebate.1.1
 norm_num at w5
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q L4
 have y5:=udf q b.p15
 have y7:=udr q b.p10
 have y8:=ueo q b.p11
 have y9:=ueR q b.p17
 have z8:=uiy q b.r0
 have H5:=uiz q b.r3
 have w9:=ume q cut
 have p0:=uph q mn
 have j3:=usm q D1
 have y1:=udW q (le_refl 0)
 have z4:=uf5 q (le_refl 0)
 have w0:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z6:=ueb q band.cap
 have y2:=udX q b.p9
 have z0:=udY q b.p16
 have z5:=ud3 q b.p8
 have h7:=uhS q b.p13
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z1:=udt q b.n3
 have L0:=uAwo q (by simpa only [q,y0] using duo)
 have L9:=uAwq q (by simpa only [q,y0] using duo)
 have J1:=uAxf q (by simpa only [q,y0] using prices)
 have p4:=uwx q (by simpa only [q,y0] using prices)
 have S0:=uAgA q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp2 (z:=q) (give38 q (by simpa only [q,y0] using prices)) a19 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) (ugS q bad) y1 w0 y3 z6 y2 z5 z1 L0 p4
  ·exact uBp3 (z:=q) (give38 q (by simpa only [q,y0] using prices)) a19 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (ugS q bad) y1 w0 y3 z6 y2 z0 z1 L0 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp5 (z:=q) (uqA q b.hz) (payR4011577000 q (by simpa only [q,y0] using prices)) z3 J1 z4 (ueC q b.p14) (BF9015 q band) (BF9016 q band) (atom18 q gate.short63) (give59 q (by simpa only [q,y0] using prices)) a20 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) (uf9 q bad) y1 w0 y3 z6 y2 z5 y4 L9 p4
  ·exact uBp6 (z:=q) (uqA q b.hz) (payR4011577000 q (by simpa only [q,y0] using prices)) z3 J1 z4 (ueC q b.p14) (BF9015 q band) (BF9016 q band) (atom18 q gate.short63) (give59 q (by simpa only [q,y0] using prices)) a20 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (uf9 q bad) y1 w0 y3 z6 y2 z0 y4 L9 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp7 (z:=q) a13 (atom34 q bad) a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) y1 w0 y3 y2 z5 y4 z1 L0 p4 S0
  ·exact uBp8 (z:=q) a13 (atom34 q bad) a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) y1 w0 y3 y2 z0 y4 z1 L0 p4 S0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBp9 (z:=q) (atom19 q gate.short41b) (ui6 q ht) (payR3016306000 q (by simpa only [q,y0] using prices)) (payR4011577000 q (by simpa only [q,y0] using prices)) (uej q band.cc) (ueI q band.xx) (ueC q b.p14) (uqA q b.hz) (give38 q (by simpa only [q,y0] using prices)) J1 (guard77x9640 q gate.nqFour76) (BF9005 q band) (BF9015 q band) (stairPrice77 q band) a20 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) (ugA q bad) y1 z4 y3 z6 y2 z5 y4 L0 p4
  ·exact uBqA (z:=q) (atom19 q gate.short41b) (ui6 q ht) (payR3016306000 q (by simpa only [q,y0] using prices)) (payR4011577000 q (by simpa only [q,y0] using prices)) (uej q band.cc) (ueI q band.xx) (ueC q b.p14) (uqA q b.hz) (give38 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (BF9005 q band) (BF9015 q band) (stairPrice77 q band) a20 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (ugA q bad) y1 z4 y3 z6 y2 z0 y4 L0 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqB (z:=q) (payR4011577000 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) S0 (atom140972 q gate.crossRear9) w0 (give59 q (by simpa only [q,y0] using prices)) J1 (uCFM q band) (BF8022 q band) a12 (uoP q b.r1) z4 z0 h7 z3 (atom11 q gate.crossFour73) a13 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) (ugL q bad) y1 y3 z6 y2 z5 y4 L0 L9 p4
  ·exact uBqC (z:=q) (payR4011577000 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) S0 (atom140972 q gate.crossRear9) w0 (ueC q b.p14) (give59 q (by simpa only [q,y0] using prices)) J1 (uCFM q band) (BF8022 q band) a12 (uoP q b.r1) z4 z5 h7 z3 (atom11 q gate.crossFour73) a13 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (ugL q bad) y1 y3 z6 y2 z0 y4 L0 L9 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqD (z:=q) a13 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) (ugK q bad) y1 w0 y3 y2 z5 y4 z1 L0 p4 S0
  ·exact uBqE (z:=q) a13 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (ugK q bad) y1 w0 y3 y2 z0 y4 z1 L0 p4 S0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqG (z:=q) a13 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) (ugJ q bad) y1 w0 y3 y2 z5 y4 z1 L0 p4 S0
  ·exact uBqH (z:=q) a13 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (ugJ q bad) y1 w0 y3 y2 z0 y4 z1 L0 p4 S0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqI (z:=q) (payR3016306000 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (uej q band.cc) (ueI q band.xx) (ueC q b.p14) z1 (give38 q (by simpa only [q,y0] using prices)) (boost77x241025 q (by simpa only [q,y0] using prices)) (quadPrice76 q band) (octPrice77 q band) a19 z4 (uqA q b.hz) (guard77x9640 q gate.nqFour76) y9 (BF9015 q band) (BF9016 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (LF6081 q J75 jf75 (by simpa only [q,y0] using jp75)))) a20 a65 y5 y7 y8 w9 p0 j3 (ui2 q w5 pos) (ugC q bad) y1 w0 y3 z6 y2 (ubz q pos) z5 y4 L0 p4
  ·exact uBqJ (z:=q) (payR3016306000 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (ueC q b.p14) z1 (give38 q (by simpa only [q,y0] using prices)) (boost77x241025 q (by simpa only [q,y0] using prices)) (quadPrice76 q band) (octPrice77 q band) a19 (ueI q band.xx) (uej q band.cc) z4 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9015 q band) (BF9016 q band) (BF9008 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (LF6081 q J75 jf75 (by simpa only [q,y0] using jp75)))) a20 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (ugC q bad) y1 w0 y3 z6 y2 z0 y4 L0 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqK (z:=q) y5 y7 z3 a12 a13 a65 y8 y9 z8 w9 p0 j3 (ui2 q w5 pos) (ugE q bad) y1 y3 y2 (ubz q pos) z0 y4 z1 L9 J1 p4
  ·exact uBqL (z:=q) z3 a12 a13 a65 y8 y9 z8 H5 w9 p0 j3 (ui3 q w5 neg) (ugE q bad) y1 y3 y2 z0 h7 y4 z1 L9 J1 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtg (z:=q) a19 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui2 q w5 pos) (ugB q bad) y1 w0 y3 y2 z0 y4 z1 J1 p4
  ·exact uAth (z:=q) a19 a65 y8 y9 z8 H5 w9 p0 j3 (ui3 q w5 neg) (ugB q bad) y1 w0 y3 y2 z0 h7 y4 z1 J1 p4
 ·by_contra! bad
  have w4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqM (z:=q) (uqA q b.hz) (payR4011577000 q (by simpa only [q,y0] using prices)) (atom4822 q w4) (atom4824 q j5) (LF6181 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9642 q gate.cross22) (atom18 q gate.short63) z4 (uej q band.cc) (BF9019 q band) y9 J1 p4 (atom9 q gate.crossPlus73) (LF5221 q (by simpa only [q,y0] using spduo)) (ulDWide q b.n3 w4) (w6 q j5 b.n3) a20 a65 y5 y7 y8 w9 p0 j3 (ui2 q w5 pos) (uhRWide q b.n3 j6) y1 w0 y3 z6 y2 (ubz q pos) z5 y4 z3 L9
  ·exact uBqN (z:=q) (uqA q b.hz) (payR4011577000 q (by simpa only [q,y0] using prices)) (atom4822 q w4) (atom4824 q j5) (guard77x9642 q gate.cross22) (uiN q b.p16) (uej q band.cc) (ueI q band.xx) (LF6181 q (by simpa only [q,y0] using prices)) (give59 q (by simpa only [q,y0] using prices)) (ueC q b.p14) z4 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9056 q band) (BF9005 q band) J1 p4 (atom9 q gate.crossPlus73) (LF5221 q (by simpa only [q,y0] using spduo)) (ulDWide q b.n3 w4) (w6 q j5 b.n3) a20 a65 y5 y7 y8 y9 w9 p0 j3 (ui3 q w5 neg) (uhRWide q b.n3 j6) y1 w0 y3 z6 y2 z5 y4 z3 L9
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqO (z:=q) (payR4011577000 q (by simpa only [q,y0] using prices)) y5 y7 (uej q band.cc) z4 z5 (ueI q band.xx) z3 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (quadPrice76 q band) S0 (ui6 q rfl) a12 a13 a65 y8 y9 z8 w9 p0 j3 (ui2 q w5 pos) (ugj q badL) y1 y3 y2 (ubz q pos) z0 y4 z1 L9 J1 p4
  ·exact uBqP (z:=q) (payR4011577000 q (by simpa only [q,y0] using prices)) (uej q band.cc) z4 (ueI q band.xx) (quadPrice76 q band) (fourGrid78 q band) (atom140972 q gate.crossRear9) (ug9 q b.p12) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) z3 S0 (ui6 q rfl) a12 a13 a65 y8 y9 z8 H5 w9 p0 j3 (ui3 q w5 neg) (ugj q badL) y1 y3 y2 z0 h7 y4 z1 L9 J1 p4
theorem uCYh {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 64 d->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 64 d C S74->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 64 d C->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have D1:=(band.cut64x73 rfl).2
 have L4:=band.triple64x73 rfl
 have w5:=rebate.1.1
 norm_num at w5
 have L1:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a65:=atom65 q L4
 have y5:=udf q b.p15
 have w8:=ue8 q r.r3
 have y7:=udr q b.p10
 have J6:=ug9 q b.p12
 have w3:=ud8 q r.r0
 have w7:=uen q r.r4
 have y8:=ueo q b.p11
 have y9:=ueR q b.p17
 have w2:=ueE q r.r6
 have Q2:=uk5 q r.r7
 have w9:=ume q cut
 have p0:=uph q mn
 have j3:=usm q D1
 have z9:=uej q band.cc
 have y1:=udW q r.dn
 have h3:=ujr q L1
 have z4:=uf5 q r.tn
 have H8:=ugu q r.ht
 have y3:=udy q r.un
 have H6:=ujs q r.ixn
 have H2:=ufd q r.ha
 have z6:=ueb q band.cap
 have H3:=ufe q r.sn
 have y2:=udX q b.p9
 have z0:=udY q b.p16
 have z5:=ud3 q b.p8
 have y6:=ueI q band.xx
 have j9:=ug5 q rfl
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z1:=udt q b.n3
 have L9:=uAwq q duo
 have X0:=uCKA q duo
 have S5:=uAfw q duo
 have p4:=uwx q prices
 have Q3:=uyj q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtx (z:=q) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (payR4018585000 q prices) (give59 q prices) (atom11 q gate.crossFour73) (ueC q b.p14) (uCFM q band) (BF8022 q band) a10 a19 a65 y5 w8 w3 w7 w2 w9 p0 (ui2 q w5 pos) (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) H8 y3 H2 z6 H3 y2 z0 y4 z3 z1 p4
  ·exact uAty (z:=q) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (payR4018585000 q prices) (give59 q prices) (atom11 q gate.crossFour73) (ueC q b.p14) (uCFM q band) (BF8022 q band) a10 a19 a65 y5 w8 w3 w7 w2 w9 p0 (ui3 q w5 neg) (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) H8 y3 H2 z6 H3 y2 z0 y4 z3 z1 p4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBx2 (z:=q) a19 a65 y5 y7 y8 y9 w9 p0 (ui2 q w5 pos) (ugb q bad) y1 z4 y3 z6 y2 z5 z3 z1 p4
  ·exact uAtw (z:=q) a19 a65 y5 y7 y8 y9 w2 w9 p0 (ui3 q w5 neg) (ugb q bad) y1 h3 z4 H6 z6 y2 z0 j9 z3 z1 p4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBx3 (z:=q) (ugu q r.ht) (payR3016306000 q prices) (payR3020519000 q prices) (payR35000200000 q prices) (payR4011577000 q prices) a19 (unh q r.bn) (ui6 q ht) (boost77x241048 q prices) (octPrice77 q band) z9 y6 (ueC q b.p14) (quadPrice76 q band) z1 (give59 q prices) (uAxf q prices) (uCFM q band) (BF8022 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (LF6081 q J75 jf75 jp75))) y4 w8 w3 w7 w2 (uiY q bound) H6 H2 H3 z0 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) y1 h3 z4 y3 z6 y2 z5 j9 z3 L9 X0 S5 p4 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBx4 (z:=q) (payR3016306000 q prices) (payR3020519000 q prices) (payR35000100003 q duo) (payR35000200000 q prices) (payR4011577000 q prices) (boost77x241048 q prices) (octPrice77 q band) a19 (unh q r.bn) (BF9015 q band) (BF9016 q band) (ueC q b.p14) z1 (uAxf q prices) (quadPrice76 q band) (give59 q prices) (ui6 q ht) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6080 q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (LF6081 q J75 jf75 jp75))) (uiy q b.r0) y4 w8 w3 w7 w2 (uiY q bound) H2 H3 a65 y5 y7 J6 y8 y9 Q2 w9 p0 j3 (ui3 q w5 neg) z9 y1 h3 z4 y3 H6 z6 y2 z0 y6 j9 z3 L9 X0 S5 p4 Q3 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z7
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have D1:=(band.cut64x73 rfl).2
   have L4:=band.triple64x73 rfl
   have w5:=rebate.1.1
   norm_num at w5
   have a17:=atom17 q z7
   have a65:=atom65 q L4
   have y5:=udf q b.p15
   have w8:=ue8 q r.r3
   have y7:=udr q b.p10
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have w9:=ume q cut
   have p0:=uph q mn
   have j3:=usm q D1
   have j8:=uft q boost0
   have L5:=uiY q bound
   have L6:=uid q gm
   have H9:=ug3 q jn
   have K8:=umJ q ln
   have y2:=udX q b.p9
   have z0:=udY q b.p16
   have z5:=ud3 q b.p8
   have y4:=udh q b.n0
   have z3:=ueh q b.n1
   have z1:=udt q b.n3
   have S5:=uAfw q duo
   have p4:=uwx q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBx5 (z:=q) (payR3020519000 q prices) (payR35000200000 q prices) (payR35000200027 q prices) (atom791719 q z7) (atom4818 q bad8) (atom180567 q z7) (boost77x241141 q prices) (stairPrice77 q band) w2 z0 (ueC q b.p14) (atom4817 q z7) (atom4819 q bad9) (atom4821 q bad11) (BF9005 q band) (BF9015 q band) (ug9 q b.p12) (atom19 q gate.short41b) (uej q band.cc) (ueI q band.xx) (atom35 q fit.volume) (ujf q b.p13) (uiN q b.p16) (u3s q boostT) (BF9002 q geo.tr.1) w7 (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (atom0 q bad5) (uAwo q duo) (uge q lm) (atom11 q gate.crossFour73) (udW q r.dn) (uCKA q duo) (atom1 q bad1) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF5128j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF5128j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (LF5129j q J75 jf75 jp75))) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a65 y5 w8 y7 w3 w9 p0 j3 (ui2 q w5 pos) j8 L5 L6 H9 K8 y2 (ubz q pos) z5 y4 z3 z1 S5 p4
   ·exact uBx6 (z:=q) (atom11 q gate.crossFour73) (udy q r.un) (payR3020519000 q prices) (payR35000100003 q duo) (payR35000200000 q prices) (payR35000200004 q prices) (payR35000200027 q prices) (atom791719 q z7) (atom4818 q bad8) (atom180567 q z7) (boost77x241141 q prices) (ueC q b.p14) (atom4817 q z7) (atom4819 q bad9) (atom4821 q bad11) (BF9005 q band) (BF9015 q band) (BF9016 q band) (uej q band.cc) (udW q r.dn) (ueb q band.cap) z5 (ueI q band.xx) (atom0 q bad5) (uAwo q duo) (uge q lm) (atom10 q gate.crossFour68) (atom35 q fit.volume) (u3s q boostT) (atom1 q bad1) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF5128j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF5128j q T75 (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (LF5129j q J75 jf75 jp75))) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a65 y5 w8 y7 w3 w7 w2 w9 p0 j3 (ui3 q w5 neg) j8 L5 L6 H9 K8 y2 z0 y4 z3 z1 S5 p4
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have D1:=(band.cut64x73 rfl).2
   have L4:=band.triple64x73 rfl
   have w5:=rebate.1.1
   norm_num at w5
   have a10:=atom10 q gate.crossFour68
   have a65:=atom65 q L4
   have y5:=udf q b.p15
   have y7:=udr q b.p10
   have w3:=ud8 q r.r0
   have y8:=ueo q b.p11
   have y9:=ueR q b.p17
   have w2:=ueE q r.r6
   have w9:=ume q cut
   have p0:=uph q mn
   have j3:=usm q D1
   have y1:=udW q r.dn
   have H8:=ugu q r.ht
   have y3:=udy q r.un
   have H6:=ujs q r.ixn
   have H9:=ug3 q jn
   have z6:=ueb q band.cap
   have y2:=udX q b.p9
   have z0:=udY q b.p16
   have z5:=ud3 q b.p8
   have y4:=udh q b.n0
   have z1:=udt q b.n3
   have L0:=uAwo q duo
   have S5:=uAfw q duo
   have p4:=uwx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBx7 (z:=q) (atom19 q gate.short41b) (payR3016306000 q prices) (payR35000100003 q duo) (payR35000200000 q prices) (payR35000200004 q prices) (uej q band.cc) (ueI q band.xx) (ueC q b.p14) (uCFM q band) (BF8022 q band) (quadPrice76 q band) a10 a65 y5 y7 w3 y8 y9 w9 p0 j3 (ui2 q w5 pos) (ugM q bad) y1 H8 y3 H9 z6 y2 z5 y4 z1 L0 S5 p4
   ·exact uBx8 (z:=q) (payR3016306000 q prices) (ud3 q b.p8) (payR35000200000 q prices) (payR35000200004 q prices) (atom8 q gate.cross15) (atom17 q z7) (ue8 q r.r3) w3 (uen q r.r4) (uiy q b.r0) (uft q boost0) (uej q band.cc) (ulq q jt) (uiE q gn) (ufd q r.ha) (uge q lm) (ufe q r.sn) (ueI q band.xx) (ueC q b.p14) (uCFM q band) (BF8022 q band) (quadPrice76 q band) a10 a65 y5 y7 y8 y9 w2 w9 p0 j3 (ui3 q w5 neg) (ugM q bad) y1 H8 y3 H6 H9 z6 y2 z0 y4 z1 L0 S5 p4
theorem uDgk {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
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
 have y5:=udf q b.p15
 have y7:=udr q b.p10
 have y8:=ueo q b.p11
 have y9:=ueR q b.p17
 have z8:=uiy q b.r0
 have H5:=uiz q b.r3
 have p1:=um4 q cut
 have p6:=unM q mn
 have y1:=udW q (le_refl 0)
 have z4:=uf5 q (le_refl 0)
 have w0:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z6:=ueb q band.cap
 have y2:=udX q b.p9
 have z0:=udY q b.p16
 have z5:=ud3 q b.p8
 have h7:=uhS q b.p13
 have y6:=ueI q band.xx
 have z2:=ueC q b.p14
 have j9:=ug5 q rfl
 have j2:=uqA q b.hz
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z1:=udt q b.n3
 have L2:=uAfk q (by simpa only [q,y0] using prices)
 have L8:=uCJR q (by simpa only [q,y0] using prices)
 have J3:=uAfl q (by simpa only [q,y0] using prices)
 have X2:=uCJX q (by simpa only [q,y0] using prices) rfl
 have J9:=uCKT q (by simpa only [q,y0] using prices)
 have J4:=uCLU q (by simpa only [q,y0] using prices)
 have D7:=uAyn q (by simpa only [q,y0] using prices)
 have j4:=uAgt q (by simpa only [q,y0] using prices)
 have D9:=uAvf q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqR (z:=q) a19 a30 y5 y7 y8 p1 p6 (ugS q bad) y1 z4 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z1 j4
  ·exact uBqS (z:=q) a19 a30 y5 y7 y8 y9 z8 p1 p6 (ugS q bad) y1 z4 y3 (ues q fee neg) y2 z0 y6 z2 y4 z1 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqT (z:=q) (ueR q b.p17) (payR3011416000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (LF5131 q (by simpa only [q,y0] using prices)) (uAgt q (by simpa only [q,y0] using prices)) a30 z3 J9 (LF6014 q (by simpa only [q,y0] using prices)) z4 D9 (atom18 q gate.short63) a20 y5 y7 y8 p1 p6 (uf9 q bad) y1 w0 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 L8 J3
  ·exact uBqU (z:=q) (payR3011416000 q (by simpa only [q,y0] using prices)) (LF5131 q (by simpa only [q,y0] using prices)) (guard77x9642 q gate.cross22) j2 (guard77x9640 q gate.nqFour76) (rate78i6x186580 q prices) (half77 q band) a30 J9 j4 (uej q band.cc) z4 z3 (LF6014 q (by simpa only [q,y0] using prices)) D9 (atom18 q gate.short63) a20 y5 y7 y8 y9 z8 p1 p6 (uf9 q bad) y1 w0 y3 (ues q fee neg) y2 z0 y6 z2 y4 L8 J3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqV (z:=q) a13 a30 (atom34 q bad) y5 y7 y8 p1 p6 y1 w0 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z1 J4 j4
  ·exact uBqW (z:=q) a13 a30 (atom34 q bad) y5 y7 y8 y9 z8 p1 p6 y1 w0 y3 (ues q fee neg) y2 z0 y6 z2 y4 z1 J4 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqX (z:=q) (payR3011416000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (LF5131 q (by simpa only [q,y0] using prices)) a9 (ug9 q b.p12) y9 (uiN q b.p16) (ujf q b.p13) j2 (BF9002 q geo.tr.1) (uCFb q band) (atom18 q gate.short63) J9 (LF6014 q (by simpa only [q,y0] using prices)) a20 a30 y5 y7 y8 p1 p6 (ugA q bad) y1 z4 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 L8 j4
  ·exact uBqY (z:=q) (payR3011416000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (ueh q b.n1) (LF5131 q (by simpa only [q,y0] using prices)) w0 (boost77x241095 q (by simpa only [q,y0] using spprices)) (uej q band.cc) (uCFb q band) (atom18 q gate.short63) J9 (LF6014 q (by simpa only [q,y0] using prices)) a20 a30 y5 y7 y8 y9 z8 p1 p6 (ugA q bad) y1 z4 y3 (ues q fee neg) y2 z0 y6 z2 y4 L8 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqZ (z:=q) (payR3011416000 q (by simpa only [q,y0] using prices)) (ug9 q b.p12) y9 (uiN q b.p16) (ujf q b.p13) (uCFt q band) (BF9002 q geo.tr.1) J4 (atom140972 q gate.crossRear9) J9 (uCFb q band) z4 (LF6014 q (by simpa only [q,y0] using prices)) (atom12 q gate.cross3) (LF5131 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) a13 y5 y7 y8 p1 p6 (ugL q bad) y1 w0 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 L2 L8 j4
  ·exact uBqa (z:=q) (payR23021330000 q (by simpa only [q,y0] using prices)) (payR3011416000 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (boost77x241095 q (by simpa only [q,y0] using spprices)) (uCFt q band) (split145014 q gate.cross145014) J4 (atom140972 q gate.crossRear9) J9 (uCFb q band) z4 (LF6014 q (by simpa only [q,y0] using prices)) (atom12 q gate.cross3) (LF5131 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) a13 y5 y7 y8 y9 z8 p1 p6 (ugL q bad) y1 w0 y3 (ues q fee neg) y2 z0 y6 z2 y4 L2 L8 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqc (z:=q) a13 a30 y5 y7 y8 p1 p6 (ugK q bad) y1 w0 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z1 J4 j4
  ·exact uBqd (z:=q) a13 a30 y5 y7 y8 y9 z8 p1 p6 (ugK q bad) y1 w0 y3 (ues q fee neg) y2 z0 y6 z2 y4 z1 J4 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqe (z:=q) (payR3011416000 q (by simpa only [q,y0] using prices)) (LF5131 q (by simpa only [q,y0] using prices)) a13 a30 y5 y7 y8 p1 p6 (ugJ q bad) y1 w0 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z1 J4 j4
  ·exact uBqf (z:=q) (uej q band.cc) (payR3011416000 q (by simpa only [q,y0] using prices)) (uCFt q band) a13 a30 y5 y7 y8 y9 z8 p1 p6 (ugJ q bad) y1 w0 y3 (ues q fee neg) y2 z0 y6 z2 y4 z1 J4 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqg (z:=q) (payR23021330000 q (by simpa only [q,y0] using prices)) (payR3011416000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (LF5131 q (by simpa only [q,y0] using prices)) (atom6800008 q gate.new6800008) (uCFt q band) a9 a19 (ug9 q b.p12) y9 (uiN q b.p16) (ujf q b.p13) j2 (uCGD q band) (BF9002 q geo.tr.1) a20 a30 y5 y7 y8 p1 p6 (ugC q bad) y1 z4 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 j4
  ·exact uBqh (z:=q) (payR23021330000 q (by simpa only [q,y0] using prices)) (payR3011416000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (LF5131 q (by simpa only [q,y0] using prices)) (half1024Top79 q band) (atom18 q gate.short63) w0 (boost77x241095 q (by simpa only [q,y0] using spprices)) a19 (uej q band.cc) j2 (LF6014 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9010 q band) a20 a30 y5 y7 y8 y9 z8 p1 p6 (ugC q bad) y1 z4 y3 (ues q fee neg) y2 z0 y6 z2 y4 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqi (z:=q) (atom11 q gate.crossFour73) (atom140972 q gate.crossRear9) (payR23021330000 q (by simpa only [q,y0] using prices)) (payR3011416000 q (by simpa only [q,y0] using prices)) z3 J4 (LF5131 q (by simpa only [q,y0] using prices)) a13 y8 y9 z8 p1 p6 (ugE q bad) y1 y3 z6 (uer q fee pos) y2 (ubz q pos) z0 y6 y4 z1 L2 L8 D7 j4
  ·exact uBqj (z:=q) (atom11 q gate.crossFour73) (payR3011416000 q (by simpa only [q,y0] using prices)) z4 z2 (LF6014 q (by simpa only [q,y0] using prices)) z3 J4 (LF5131 q (by simpa only [q,y0] using prices)) a13 y8 y9 z8 H5 p1 p6 (ugE q bad) y1 y3 z6 (ues q fee neg) y2 z0 h7 y6 y4 z1 L2 L8 D7 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuH (z:=q) (atom11 q gate.crossFour73) z4 (LF5131 q (by simpa only [q,y0] using prices)) a10 a19 y8 y9 z8 p1 p6 (ugB q bad) y1 y3 (uer q fee pos) (ubz q pos) z0 y6 j2 y4 z3 z1 L2 J9 j4
  ·exact uBuI (z:=q) (LF6014 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) z4 L8 (uej q band.cc) (LF5131 q (by simpa only [q,y0] using prices)) a10 a19 y9 H5 p1 p6 (ugB q bad) y1 y3 (ues q fee neg) z0 h7 y6 j2 y4 z3 z1 L2 J3 J9 j4
 ·by_contra! bad
  have w4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqk (z:=q) (payR23021330000 q (by simpa only [q,y0] using prices)) (payR3011416000 q (by simpa only [q,y0] using prices)) y9 j2 J9 (atom4822 q w4) (atom4824 q j5) (guard77x9640 q gate.nqFour76) (LF6014 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) z4 L8 j4 (LF5226 q (by simpa only [q,y0] using spprices)) (LF5131 q (by simpa only [q,y0] using prices)) (w6 q j5 b.n3) a20 y5 y7 y8 p1 p6 (uhRWide q b.n3 j6) y1 w0 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z3 J3
  ·exact uBql (z:=q) (payR23021330000 q (by simpa only [q,y0] using prices)) (payR3011416000 q (by simpa only [q,y0] using prices)) (uej q band.cc) j2 (atom4822 q w4) (atom4824 q j5) (LF6014 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (atom18 q gate.short63) p6 z4 L8 (LF5226 q (by simpa only [q,y0] using spprices)) (LF5131 q (by simpa only [q,y0] using prices)) (w6 q j5 b.n3) (ulDWide q b.n3 w4) a9 a20 y5 y7 y8 y9 p1 (uhRWide q b.n3 j6) y1 w0 y3 (ues q fee neg) y2 z5 y6 z2 j9 y4 z3 L2 J3 X2 J9 j4 D9
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqn (z:=q) z2 (LF6014 q (by simpa only [q,y0] using prices)) z3 J4 (LF5131 q (by simpa only [q,y0] using prices)) a13 y8 y9 p1 p6 (ugj q badL) y1 w0 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 y4 z1 L2 L8 D7 j4
  ·exact uBqo (z:=q) (atom11 q gate.crossFour73) (uf5 q (le_refl 0)) (payR3011416000 q (by simpa only [q,y0] using prices)) (atom12 q gate.cross3) z2 (LF6014 q (by simpa only [q,y0] using prices)) z3 J4 (LF5131 q (by simpa only [q,y0] using prices)) a13 y8 y9 z8 H5 p1 p6 (ugj q badL) y1 w0 y3 (ues q fee neg) y2 z0 h7 y6 y4 z1 L2 L8 J3 j4
theorem uCYs {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have L1:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have y5:=udf q b.p15
 have w8:=ue8 q r.r3
 have y7:=udr q b.p10
 have w3:=ud8 q r.r0
 have w7:=uen q r.r4
 have y8:=ueo q b.p11
 have y9:=ueR q b.p17
 have w2:=ueE q r.r6
 have p1:=um4 q cut
 have p6:=unM q mn
 have y1:=udW q r.dn
 have h3:=ujr q L1
 have z4:=uf5 q r.tn
 have H8:=ugu q r.ht
 have y3:=udy q r.un
 have H6:=ujs q r.ixn
 have H2:=ufd q r.ha
 have z6:=ueb q band.cap
 have H3:=ufe q r.sn
 have y2:=udX q b.p9
 have z0:=udY q b.p16
 have z5:=ud3 q b.p8
 have y6:=ueI q band.xx
 have z2:=ueC q b.p14
 have j9:=ug5 q rfl
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z1:=udt q b.n3
 have L2:=uAfk q prices
 have J3:=uAfl q prices
 have S6:=uAgB q prices
 have D7:=uAyn q prices
 have j4:=uAgt q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBx9 (z:=q) (payR23021330000 q prices) z1 (LF5131 q prices) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (uz4 q r.r5) w3 y9 H2 H3 (uiN q b.p16) z5 (ujf q b.p13) (guard77x9640 q gate.nqFour76) (u2A q geo.tr.1) (LF6014 q prices) (BF9010 q band) (atom11 q gate.crossFour73) a30 y5 w8 y7 w7 p1 p6 (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) y1 H8 y3 (uer q fee pos) y2 (ubz q pos) y6 z2 y4 z3 D7 j4
  ·exact uByA (z:=q) (payR23021330000 q prices) z1 (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (LF5131 q prices) (guard77x9640 q gate.nqFour76) (ugD77a q mv.dn mv.tn (w1 mv.dn bad)) (LF6014 q prices) (uej q band.cc) (BF9010 q band) (atom11 q gate.crossFour73) a30 y5 w8 w3 w7 w2 p1 p6 (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) y1 H8 y3 H2 H3 (ues q fee neg) y2 z0 y6 z2 y4 z3 D7 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByB (z:=q) a19 y5 y7 y8 y9 p1 p6 (ugb q bad) y1 h3 z4 z6 (uer q fee pos) y2 z5 y6 z2 j9 z3 z1 j4
  ·exact uByC (z:=q) a19 a30 y5 y7 y8 y9 w2 p1 (ugb q bad) y1 h3 z4 H6 z6 (ues q fee neg) y2 z0 y6 z2 j9 z3 z1 j4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByD (z:=q) (ugu q r.ht) (payR3011416000 q prices) (payR3015990000 q prices) (half77 q band) (LF6178 q prices) y9 (LF6014 q prices) (uiN q b.p16) (LF6176 q prices) (ug9 q b.p12) (ujf q b.p13) (urv q mv.roof.ldeg) (LF6179 q prices) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9010 q band) h3 j9 (uCJR q prices) (LF5130 q prices) (LF5131 q prices) w8 w7 (uiY q bound) H6 H2 H3 y4 (uCKT q prices) (BF8033 q band) a19 a30 y5 y7 y8 p1 p6 y1 z4 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 z3 z1 L2 J3 S6 j4 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uByE (z:=q) (ugu q r.ht) (payR3011416000 q prices) (payR3015990000 q prices) (payJX520202 q prices) (LF6178 q prices) h3 j9 (LF6176 q prices) (LF6014 q prices) (uiy q b.r0) (uCKT q prices) (ui6 q ht) (LF5130 q prices) (LF5131 q prices) (BF8033 q band) a19 a30 y5 y7 y8 y9 w2 p1 p6 y1 z4 y3 H6 (ues q fee neg) y2 z0 y6 z2 z3 z1 L2 J3 S6 j4 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z7
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a17:=atom17 q z7
   have y5:=udf q b.p15
   have w8:=ue8 q r.r3
   have y7:=udr q b.p10
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have p1:=um4 q cut
   have p6:=unM q mn
   have j8:=uft q boost0
   have y1:=udW q r.dn
   have L5:=uiY q bound
   have L6:=uid q gm
   have H9:=ug3 q jn
   have h6:=uge q lm
   have y2:=udX q b.p9
   have z0:=udY q b.p16
   have z5:=ud3 q b.p8
   have y6:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have z3:=ueh q b.n1
   have L2:=uAfk q prices
   have J3:=uAfl q prices
   have S6:=uAgB q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByF (z:=q) (atom180627 q z7) (payR23021330000 q prices) (payR3015990000 q prices) (atom792431 q z7) (atom4818 q bad8) (atom180567 q z7) (BF9003 q geo.tr.2) (half77 q band) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (BF9002 q geo.tr.1) (uf5 q r.tn) (atom4817 q z7) (LF5131 q prices) (atom3 q bad4) (LF6014 q prices) (LF6178 q prices) (udt q b.n3) (LF6179 q prices) w7 (atom6 q bad6) (atom7 q bad7) (uAgt q prices) (umJ q ln) (LF5132 q prices) (atom30 q fine512) (LF5133 q prices) (BF8033 q band) (atom1 q bad1) (atom2 q bad3) a17 y5 w8 y7 w3 p1 p6 j8 y1 L5 L6 H9 h6 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z3 L2 J3 S6
   ·exact uByG (z:=q) (atom180627 q z7) (payR23021330000 q prices) (payR3015990000 q prices) (ufd q r.ha) (ufe q r.sn) (atom792431 q z7) (atom180607 q z7) (uiE q gn) (payJX520200 q prices) (payJX520202 q prices) (uf5 q r.tn) (umJ q ln) (atom4817 q z7) z5 (atom3 q bad4) (LF6014 q prices) (LF6178 q prices) (LF6179 q prices) (udt q b.n3) (atom6 q bad6) (atom7 q bad7) (LF5132 q prices) (uAgt q prices) (LF5133 q prices) (LF5131 q prices) (BF8033 q band) (atom1 q bad1) (atom2 q bad3) a17 y5 w8 y7 w3 w7 w2 p1 p6 j8 y1 L5 L6 H9 h6 (ues q fee neg) y2 z0 y6 z2 y4 z3 L2 J3 S6
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=atom17 q z7
   have a19:=atom19 q gate.short41b
   have a30:=atom30 q fine512
   have y5:=udf q b.p15
   have w8:=ue8 q r.r3
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have p1:=um4 q cut
   have p6:=unM q mn
   have j8:=uft q boost0
   have y1:=udW q r.dn
   have J7:=ulq q jt
   have y3:=udy q r.un
   have L7:=uiE q gn
   have H2:=ufd q r.ha
   have h6:=uge q lm
   have H3:=ufe q r.sn
   have y2:=udX q b.p9
   have z0:=udY q b.p16
   have z5:=ud3 q b.p8
   have y6:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have z1:=udt q b.n3
   have S6:=uAgB q prices
   have j4:=uAgt q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByH (z:=q) (udr q b.p10) (ueo q b.p11) (payR23021330000 q prices) (uf5 q r.tn) (payR3015990000 q prices) (LF5131 q prices) a17 a19 a30 y5 w8 w3 w7 p1 p6 (ugM q bad) j8 y1 J7 y3 L7 h6 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z1 S6 j4
   ·exact uByI (z:=q) (udr q b.p10) (ueR q b.p17) (payR23021330000 q prices) (ujr q L1) (payR3015990000 q prices) (ud3 q b.p8) (ug5 q rfl) (LF5131 q prices) a17 a19 a30 y5 w8 w3 w7 w2 p1 p6 (ugM q bad) j8 y1 J7 y3 L7 H2 h6 H3 (ues q fee neg) y2 z0 y6 z2 y4 z1 S6 j4
theorem stp128 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have H1:=band.fine (by decide)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q H1
 have y5:=udf q b.p15
 have y7:=udr q b.p10
 have J6:=ug9 q b.p12
 have y8:=ueo q b.p11
 have y9:=ueR q b.p17
 have z8:=uiy q b.r0
 have D0:=uoP q b.r1
 have H5:=uiz q b.r3
 have j1:=umS q cut
 have h0:=uoQ q mn
 have G0:=ury q ri
 have z9:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have z4:=uf5 q (le_refl 0)
 have w0:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z6:=ueb q band.cap
 have y2:=udX q b.p9
 have z0:=udY q b.p16
 have S3:=uiN q b.p16
 have z5:=ud3 q b.p8
 have h7:=uhS q b.p13
 have y6:=ueI q band.xx
 have z2:=ueC q b.p14
 have D4:=uuE q rfl
 have j2:=uqA q b.hz
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z1:=udt q b.n3
 have h8:=give6 q (by simpa only [q,y0] using prices)
 have h9:=give9 q (by simpa only [q,y0] using prices)
 have h4:=give28 q (by simpa only [q,y0] using prices)
 have K9:=uCJq q (by simpa only [q,y0] using spprices)
 have L3:=uAwr q (by simpa only [q,y0] using prices)
 have D5:=uCJz q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have J2:=uCLS q (by simpa only [q,y0] using prices)
 have D6:=uAyl q (by simpa only [q,y0] using prices)
 have G8:=uml q geo.tr.1
 have D8:=usA q geo.tr.2
 have S1:=uAAm q band
 have K5:=uAvd q band
 have G9:=uvs q geo.tr.1
 have D3:=uCF5 q band
 have Q0:=uCF6 q band
 have Q1:=uCF7 q band
 have K6:=uCF8 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqp (z:=q) (boost77x241028 q (by simpa only [q,y0] using prices)) a19 y5 y7 y8 y9 j1 h0 (ugS q bad) y1 z4 y3 z6 (uer q fee pos) y2 z5 y6 y4 z1 h4 L3
  ·exact uBqq (z:=q) a19 y5 y7 y8 y9 z8 (ugS q bad) z9 y1 z4 y3 z6 (ues q fee neg) y2 z0 y6 z2 y4 z1 h4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqr (z:=q) y5 z5 (ujf q b.p13) z2 j2 (guard77x9642 q gate.cross22) a18 S1 (BF9020 q band) a20 y7 J6 y8 y9 z8 D0 j1 h0 (uf9 q bad) z9 y1 z4 y3 (uer q fee pos) y2 (ubz q pos) z0 S3 y6 y4 z3 h8 h9 D3 G9 D8
  ·exact uBqs (z:=q) (uCEm q band) (uAvb q band) a18 (BF9048 q band) a20 y5 y7 y8 y9 z8 j1 (uf9 q bad) z9 y1 z4 y3 (ues q fee neg) y2 z0 y6 z2 y4 z3 h8 h9 K5 S1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqt (z:=q) (atom11130 q gate.crossEven73x77) (ueR q b.p17) (atom28 q H1) (uiN q b.p16) (ueh q b.n1) (give28 q (by simpa only [q,y0] using prices)) (payR4018182000 q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (uAvQ q geo.tr.2) (usA q geo.tr.2) (uCEl q band) a13 (atom34 q bad) y5 y7 y8 j1 h0 y1 w0 y3 z6 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z1 L3 J2
  ·exact uBqu (z:=q) (atom11130 q gate.crossEven73x77) (ueh q b.n1) (payR4018182000 q (by simpa only [q,y0] using prices)) a13 (atom34 q bad) y5 y7 y8 y9 z8 j1 h0 y1 w0 y3 z6 (ues q fee neg) y2 z0 y6 z2 y4 z1 L3 J2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqv (z:=q) (uiz q b.r3) (boost77x241028 q (by simpa only [q,y0] using prices)) (ui6 q ht) (payR4018182000 q (by simpa only [q,y0] using prices)) a18 z9 (u0O q band) (BF8048 q band) (rate78i6x186280 q prices) (guard77x9642 q gate.cross22) j2 (guard77x9640 q gate.nqFour76) (uAAm q band) (BF9039 q band) a20 a28 y5 y7 J6 y8 y9 z8 D0 j1 h0 (ugA q bad) y1 z4 y3 (uer q fee pos) y2 (ubz q pos) z0 S3 y6 y4 h8 h9 h4 L3 Q0 G8 D8
  ·exact uBqw (z:=q) (boost77x241028 q (by simpa only [q,y0] using prices)) (ui6 q ht) (payR4018182000 q (by simpa only [q,y0] using prices)) a18 (uAez q band) (rate78i6x186280 q prices) (rate78i6x186342 q prices) (guard77x9642 q gate.cross22) h0 j2 (guard77x9640 q gate.nqFour76) (uCFw q band) (BF9028 q band) (BF9039 q band) (row68950 q band) a20 a28 y5 y7 y8 y9 z8 j1 (ugA q bad) z9 y1 z4 y3 (ues q fee neg) y2 z0 y6 z2 y4 h8 h9 h4 L3 Q1 S1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBqy (z:=q) (ug9 q b.p12) (uiy q b.r0) (uoP q b.r1) (uiz q b.r3) (boost77x241028 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (udY q b.p16) (uiN q b.p16) (ujf q b.p13) (payR4018182000 q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (uAvQ q geo.tr.2) (uws q geo.tr.1) (usA q geo.tr.2) (uAeq q band) (bandU791349 q band) (cut128x792839 q band) (rect79x794504 q band) (uAAm q band) (BF9039 q band) J2 (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) a12 y9 a28 h4 z9 z2 D3 (atom11 q gate.crossFour73) a13 y5 y7 y8 j1 h0 (ugL q bad) y1 z4 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 D4 y4 z3 h8 h9 D5
  ·exact uBqz (z:=q) (uoQ q mn) (boost77x241028 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (payR4018182000 q (by simpa only [q,y0] using prices)) (uAFF q band) (atom140972 q gate.crossRear9) J2 (uAvb q band) S1 a12 a28 z2 h4 D3 (atom11 q gate.crossFour73) a13 y5 y7 y8 y9 z8 j1 (ugL q bad) z9 y1 z4 y3 (ues q fee neg) y2 z0 y6 D4 y4 z3 h8 h9 D5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq0 (z:=q) z3 (boost77x241097 q (by simpa only [q,y0] using spprices)) (atom11130 q gate.crossEven73x77) a13 y5 y7 y8 j1 h0 (ugK q bad) y1 w0 y3 z6 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z1 L3 J2
  ·exact uBq1 (z:=q) z3 (boost77x241097 q (by simpa only [q,y0] using spprices)) (atom11130 q gate.crossEven73x77) a13 y5 y7 y8 y9 z8 j1 h0 (ugK q bad) y1 w0 y3 z6 (ues q fee neg) y2 z0 y6 z2 y4 z1 L3 J2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq2 (z:=q) a28 (boost77x241097 q (by simpa only [q,y0] using spprices)) y9 S3 (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) a12 a13 y5 y7 y8 j1 h0 (ugJ q bad) y1 w0 y3 z6 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z1 L3 J2
  ·exact uBq3 (z:=q) z3 h8 (boost77x241028 q (by simpa only [q,y0] using prices)) (boost77x241097 q (by simpa only [q,y0] using spprices)) a28 z9 h4 (atom11130 q gate.crossEven73x77) (BF9028 q band) a12 a13 y5 y7 y8 y9 z8 j1 h0 (ugJ q bad) y1 w0 y3 z6 (ues q fee neg) y2 z0 y6 z2 y4 z1 L3 J2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq4 (z:=q) (ujf q b.p13) (payR4018182000 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) (uAeq q band) (uAer q band) (cut128x792839 q band) (rect79x794504 q band) (boost77x241028 q (by simpa only [q,y0] using prices)) G8 (uAez q band) (uAAm q band) (bandU791354 q band) a19 (rate78i6x186342 q prices) (guard77x9642 q gate.cross22) (rate78i6x186280 q prices) j2 (guard77x9640 q gate.nqFour76) (BF9048 q band) (row68950 q band) y5 z9 a18 (BF9003 q geo.tr.2) (BF9028 q band) (BF9044 q band) (BF9039 q band) (BF9020 q band) a20 a28 y7 J6 y8 y9 z8 D0 j1 h0 (ugC q bad) y1 z4 w0 y3 (uer q fee pos) y2 (ubz q pos) z0 S3 z5 y6 y4 h8 h9 h4 L3 Q0 G9 D8
  ·exact uBq5 (z:=q) (payR4018182000 q (by simpa only [q,y0] using prices)) (uAeq q band) (bandU791339 q band) (bandU791354 q band) (cut128x792629 q band) (cut128x792829 q band) (cut128x792839 q band) (rect79x794504 q band) (span128x77 q band) (boost77x241028 q (by simpa only [q,y0] using prices)) (BF8010 q band) a19 h0 (rate78i6x186342 q prices) (guard77x9642 q gate.cross22) (rate78i6x186280 q prices) j2 (guard77x9640 q gate.nqFour76) a18 (BF9028 q band) (BF9048 q band) (BF9038 q band) (BF9044 q band) (BF9058 q band) a20 a28 y5 y7 y8 y9 z8 j1 (ugC q bad) z9 y1 z4 w0 y3 (ues q fee neg) y2 z0 y6 z2 y4 h8 h9 h4 L3 K6 S1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq6 (z:=q) (atom11130 q gate.crossEven73x77) (payR4018182000 q (by simpa only [q,y0] using prices)) a28 z6 D6 a13 y8 y9 z8 j1 h0 (ugE q bad) y1 y3 (uer q fee pos) y2 (ubz q pos) z0 y6 D4 y4 z1 h9 h4 L3 D5 J2
  ·exact uBq7 (z:=q) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (uoQ q mn) (udt q b.n3) (payR4018182000 q (by simpa only [q,y0] using prices)) z4 z6 a12 a13 a28 y9 H5 j1 (ugE q bad) z9 y1 y3 (ues q fee neg) y2 z0 h7 y6 D4 y4 h9 h4 D5 J2 D6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuJ (z:=q) a10 a19 a28 y8 y9 z8 j1 h0 (ugB q bad) y1 z4 y3 (uer q fee pos) (ubz q pos) z0 y6 j2 y4 z1 h9 h4
  ·exact uBuK (z:=q) a10 a19 a28 y9 H5 j1 (ugB q bad) G0 z9 y1 y3 (ues q fee neg) z0 h7 y6 j2 y4 z1 h9 h4 J2
 ·by_contra! bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have w4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBq9 (z:=q) z8 D0 z0 (atom4822 q w4) (guard77x9640 q gate.nqFour76) (atom9 q gate.crossPlus73) J6 S3 (ujf q b.p13) j2 h4 (atom4823 q j6) (atom4824 q j5) (u2A q geo.tr.1) z4 y9 z9 Q1 (BF9018 q band) a28 (LF5227 q (by simpa only [q,y0] using spprices)) (uhRWide q b.n3 j6) (w6 q j5 b.n3) a18 a20 y5 y7 y8 j1 h0 (ulDWide q b.n3 w4) y1 w0 y3 z6 (uer q fee pos) y2 (ubz q pos) z5 y6 y4 z3 h8 K9
  ·exact uBrA (z:=q) (atom4823 q j6) (atom4824 q j5) z4 D3 (BF9018 q band) j1 a28 (LF5227 q (by simpa only [q,y0] using spprices)) (uhRWide q b.n3 j6) (w6 q j5 b.n3) a18 a20 y5 y7 y8 y9 (ulDWide q b.n3 w4) z9 y1 w0 y3 z6 (ues q fee neg) y2 z5 y6 z2 y4 z3 h8 K9
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrB (z:=q) a28 z6 (ui6 q rfl) a13 y8 y9 z8 j1 h0 (ugj q badL) y1 y3 (uer q fee pos) y2 (ubz q pos) z0 y6 D4 y4 z1 h8 h9 h4 D5 J2
  ·exact uBrC (z:=q) z6 z2 h8 (ui6 q rfl) a13 y9 H5 j1 (umf q badR) (ugj q badL) z9 y1 y3 (ues q fee neg) y2 z0 h7 y6 D4 y4 z1 h9 h4 D5 J2 D6
theorem uCYt {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (hHeavy:0<=heavy) (w:uiR .p 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price80 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost heavy:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have H1:=band.fine (by decide)
 have L1:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a28:=atom28 q H1
 have y5:=udf q b.p15
 have w8:=ue8 q r.r3
 have y7:=udr q b.p10
 have J6:=ug9 q b.p12
 have w3:=ud8 q r.r0
 have w7:=uen q r.r4
 have y8:=ueo q b.p11
 have y9:=ueR q b.p17
 have w2:=ueE q r.r6
 have Q2:=uk5 q r.r7
 have j1:=umS q cut
 have h0:=uoQ q mn
 have z9:=uej q band.cc
 have y1:=udW q r.dn
 have h3:=ujr q L1
 have z4:=uf5 q r.tn
 have H8:=ugu q r.ht
 have y3:=udy q r.un
 have H6:=ujs q r.ixn
 have H2:=ufd q r.ha
 have z6:=ueb q band.cap
 have H3:=ufe q r.sn
 have y2:=udX q b.p9
 have z0:=udY q b.p16
 have S3:=uiN q b.p16
 have z5:=ud3 q b.p8
 have G7:=ujf q b.p13
 have y6:=ueI q band.xx
 have z2:=ueC q b.p14
 have j9:=ug5 q rfl
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z1:=udt q b.n3
 have h8:=give6 q prices
 have h9:=give9 q prices
 have h4:=give28 q prices
 have S4:=uAff q prices
 have G2:=uAxB q prices
 have G4:=uAxt q prices
 have D6:=uAyl q prices
 have S7:=uAgX q prices
 have G8:=uml q geo.tr.1
 have X3:=u0O q band
 have Q3:=uyj q geo.tr.1
 have Q5:=uAvQ q geo.tr.2
 have Q6:=uAeq q band
 have Q7:=uAvU q band
 have Q9:=uCFQ q band
 have K0:=uCFR q band
 have K1:=uCFS q band
 have K2:=uCFT q band
 have K3:=uCFU q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByJ (z:=q) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (ugD77a q mv.dn mv.tn (w1 mv.dn bad)) (u0O q band) (BF8048 q band) (uz4 q r.r5) y9 H2 H3 S3 G7 (BF9002 q geo.tr.1) (guard77x9640 q gate.nqFour76) z1 y7 z5 z9 z2 (BF9028 q band) (atom11 q gate.crossFour73) y5 w8 w3 w7 w2 j1 h0 (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) y1 H8 y3 z6 (uer q fee pos) y2 (ubz q pos) z0 y6 y4 z3 h8 h9 D6
  ·exact uByK (z:=q) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (uAFF q band) (uAvb q band) (BF9048 q band) (guard77x9640 q gate.nqFour76) y9 j1 z1 (BF9028 q band) (atom11 q gate.crossFour73) y5 w8 w3 w7 w2 (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) z9 y1 H8 y3 H2 z6 H3 (ues q fee neg) y2 z0 y6 z2 y4 z3 h8 h9 D6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByL (z:=q) a19 y5 y7 y8 y9 j1 h0 (ugb q bad) y1 z4 y3 z6 (uer q fee pos) y2 z5 y6 z3 z1 h8 h4
  ·exact uByM (z:=q) a19 y5 y7 y8 y9 w2 (ugb q bad) z9 y1 h3 H6 z6 (ues q fee neg) y2 z0 y6 z2 j9 z3 z1 h4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByN (z:=q) (uiy q b.r0) (boost77x241142 q spprices) (boost77x241325 q spprices) (payR3018855000 q prices) (udY q b.p16) (uws q geo.tr.1) (urv q r.r2) (LF6253 q prices) (LF6254 q prices) (BF9003 q geo.tr.2) (LF6229 q prices) (LF6119 q prices) (BF9044 q band) (LF5134 q prices) (LF5135 q prices) a19 a28 y5 y7 J6 y8 y9 j1 h0 z9 y1 h3 z4 y3 (uer q fee pos) y2 (ubz q pos) S3 z5 G7 y6 z2 j9 y4 z3 z1 h8 h9 h4 S4 G2 G4 S7 Q7 Q9 K0 X3 G8 Q5 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uByO (z:=q) (boost77x241142 q spprices) (boost77x241325 q spprices) (payR3018855000 q prices) (LF6120 q prices) (rate78i6x184414 q prices) (rate78i6x184432 q prices) (u0O q band) (uAet q band) (BF8010 q band) (BF8011 q band) (span128x77 q band) (row68950 q band) (LF6229 q prices) (LF6253 q prices) (LF6119 q prices) (LF6254 q prices) (uiy q b.r0) (LF5134 q prices) (LF5135 q prices) (BF8034 q band) a19 a28 y5 y7 J6 y8 y9 w2 Q2 j1 z9 y1 h3 z4 y3 H6 (ues q fee neg) y2 z0 y6 z2 j9 y4 z3 z1 h8 h9 h4 S4 G2 G4 S7 K1 K2 K3 Q6 Q3 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have z7:-345994028000+1100000*x 1+20000*(back+boost)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,workRich80 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have H1:=band.fine (by decide)
   have a17:=atom17 q z7
   have a28:=atom28 q H1
   have y5:=udf q b.p15
   have w8:=ue8 q r.r3
   have y7:=udr q b.p10
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have j1:=umS q cut
   have h0:=uoQ q mn
   have j8:=uft q boost0
   have z9:=uej q band.cc
   have y1:=udW q r.dn
   have L5:=uiY q bound
   have L6:=uid q gm
   have H9:=ug3 q jn
   have z6:=ueb q band.cap
   have h6:=uge q lm
   have y2:=udX q b.p9
   have z0:=udY q b.p16
   have z5:=ud3 q b.p8
   have y6:=ueI q band.xx
   have z2:=ueC q b.p14
   have z3:=ueh q b.n1
   have z1:=udt q b.n3
   have h8:=give6 q prices
   have h9:=give9 q prices
   have S4:=uAff q prices
   have G2:=uAxB q prices
   have G4:=uAxt q prices
   have S7:=uAgX q prices
   have X4:=uAvi q band
   have K4:=uCFV q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByP (z:=q) (payR13013173000 q rich80) (boost77x241325 q spprices) (payR3013179000 q prices) (atom5900003 q bad4) (atom5900231 q fail80) (atom791729 q z7) (atom792422 q z7) (atom792429 q z7) (atom792431 q z7) (uCEl q band) (give28 q prices) (atom180567 q z7) (rate78i6x184414 q prices) (rate78i6x184432 q prices) (rate78i6x186520 q prices) (boost77x241028 q prices) (boost77x241142 q spprices) (atom791719 q z7) (atom792419 q z7) (atom792426 q z7) (uCEr q band) (BF9039 q band) (bandU791339 q band) (uiE q gn) (rate78i8x149240 q prices) (rate78i8x149241 q prices) (atom180591 q z7) (atom180607 q z7) (uiy q b.r0) (BF9048 q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) h9 (atom4818 q bad8) (boost77x20832 q prices) (uz4 q r.r5) (uk5 q r.r7) (atom4817 q z7) (usA q geo.tr.2) (u2A q geo.tr.1) (umJ q ln) (LF6119 q prices) (LF6120 q prices) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ujf q b.p13) (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (ufd q r.ha) (ufe q r.sn) (uf5 q r.tn) z2 (LF6254 q prices) (uml q geo.tr.1) (u0O q band) (BF9044 q band) (BF9049 q band) (BF9020 q band) (udh q b.n0) (LF5134 q prices) (uCFS q band) (atom2 q bad3) (atom3 q (by dsimp only[q];linarith only[bad4,hHeavy])) (atom6 q bad6) (atom7 q bad7) a17 a28 y5 w8 y7 w3 w7 w2 j1 h0 j8 z9 y1 L5 L6 H9 z6 h6 (uer q fee pos) y2 (ubz q pos) z0 z5 y6 z3 z1 h8 S4 G2 G4 S7 K4
   ·exact uByQ (z:=q) (payR13013173000 q rich80) (payR3013179000 q prices) (payR3018855000 q prices) (ufd q r.ha) (ufe q r.sn) (atom5900003 q bad4) (atom5900231 q fail80) (atom792431 q z7) (u2A q geo.tr.1) (cut128x792629 q band) (cut128x792829 q band) (rect79x794504 q band) (atom4818 q bad8) (rate78i8x149240 q prices) (atom180567 q z7) (boost77x241028 q prices) (boost77x241142 q spprices) (boost77x241325 q spprices) (atom791719 q z7) (atom792419 q z7) (atom792426 q z7) (atom792429 q z7) (cash796612 q (pay78.1.2.1 rfl rfl neg)) (span128x77 q band) (bandU791334 q band) (bandU791339 q band) (bandU791354 q band) (shapeU791744 q band) (zero792159 q band) (uiE q gn) (atom180591 q z7) (atom180607 q z7) (rate78i6x186520 q prices) (rate78i6x184414 q prices) (rate78i6x184432 q prices) (BF9050 q band) (BF9055 q band) (give28 q prices) (boost77x20832 q prices) (uAvb q band) (uAet q band) (BF8037 q band) (BF8048 q band) (LF6119 q prices) (atom4817 q z7) (LF6120 q prices) (ueR q b.p17) (umJ q ln) (uf5 q r.tn) (u0O q band) (BF9039 q band) (udh q b.n0) (LF5134 q prices) (uAvU q band) (atom2 q bad3) (atom3 q (by dsimp only[q];linarith only[bad4,hHeavy])) (atom6 q bad6) (atom7 q bad7) a17 a28 y5 w8 y7 w3 w7 w2 j1 j8 z9 y1 L5 L6 H9 z6 h6 (ues q fee neg) y2 z0 z5 y6 z2 z3 z1 h8 h9 S4 G2 G4 S7 X4
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a17:=atom17 q z7
   have a19:=atom19 q gate.short41b
   have y5:=udf q b.p15
   have w8:=ue8 q r.r3
   have y7:=udr q b.p10
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have j1:=umS q cut
   have h0:=uoQ q mn
   have j8:=uft q boost0
   have z9:=uej q band.cc
   have y1:=udW q r.dn
   have J7:=ulq q jt
   have y3:=udy q r.un
   have L7:=uiE q gn
   have z6:=ueb q band.cap
   have h6:=uge q lm
   have y2:=udX q b.p9
   have z0:=udY q b.p16
   have z5:=ud3 q b.p8
   have y6:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have h4:=give28 q prices
   have S4:=uAff q prices
   have L3:=uAwr q prices
   have S7:=uAgX q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByR (z:=q) (atom28 q H1) (uej q band.cc) (ujr q L1) (payR3013179000 q prices) (ug5 q rfl) w8 (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (h5 q fit.range) a17 a19 y5 y7 w3 w7 w2 j1 h0 (ugM q bad) j8 y1 J7 y3 L7 z6 h6 (uer q fee pos) y2 z0 z5 y6 y4 h4 S4 L3 S7
   ·exact uByS (z:=q) (atom28 q H1) (ujr q L1) (payR3013179000 q prices) (ug5 q rfl) (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (h5 q fit.range) a17 a19 y5 w8 w3 w7 w2 (ugM q bad) j8 z9 y1 J7 y3 L7 z6 h6 (ues q fee neg) y2 z0 z5 y6 z2 y4 h4 S4 L3 S7
theorem stp16 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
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
 have y5:=udf q b.p15
 have y7:=udr q b.p10
 have J6:=ug9 q b.p12
 have y8:=ueo q b.p11
 have X1:=uwd q b.r2
 have y9:=ueR q b.p17
 have j7:=up9 q cut
 have S9:=uuD q mn
 have z8:=uiy q b.r0
 have D0:=uoP q b.r1
 have H5:=uiz q b.r3
 have K7:=give2 q (by simpa only [q,y0] using spprices)
 have z9:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have z4:=uf5 q (le_refl 0)
 have y3:=udy q (le_refl 0)
 have z6:=ueb q band.cap
 have y2:=udX q b.p9
 have z0:=udY q b.p16
 have z5:=ud3 q b.p8
 have G7:=ujf q b.p13
 have h7:=uhS q b.p13
 have y6:=ueI q band.xx
 have z2:=ueC q b.p14
 have j2:=uqA q b.hz
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z1:=udt q b.n3
 have H7:=uAfg q (by simpa only [q,y0] using prices)
 have p3:=uATr q (by simpa only [q,y0] using prices)
 have H0:=uATs q (by simpa only [q,y0] using prices)
 have j0:=uAUD q (by simpa only [q,y0] using prices)
 have Q4:=uqG q geo.tr.1
 have H4:=uyi q band
 have D2:=uCFW q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByT (z:=q) (ug9 q b.p12) (uuD q mn) (uiy q b.r0) (uoP q b.r1) (payR23011554000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (ujf q b.p13) (uqG q geo.tr.1) (joint80 q band) (BF186313 q band) D2 a8 a19 y5 y7 y8 y9 j7 (ugS q bad) z9 y1 z4 y3 z6 (uer q fee pos) y2 (ubz q pos) z5 y6 y4 z1 H7 p3 H0 j0 H4
  ·exact uByU (z:=q) (up9 q cut) (payR23017447000 q (by simpa only [q,y0] using prices)) (BF9634 q band) j2 (guard77x9640 q gate.nqFour76) (BF9053 q band) D2 a8 a19 y5 y7 y8 y9 z8 (ugS q bad) z9 y1 z4 y3 z6 (ues q fee neg) y2 z0 y6 z2 y4 z1 H7 p3 H0 j0 H4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByV (z:=q) (uiy q b.r0) (atom18 q gate.short63) (udY q b.p16) (ueC q b.p14) (uyi q band) a9 a20 y5 y7 y8 y9 j7 (uf9 q bad) z9 y1 z4 y3 z6 (uer q fee pos) y2 z5 y6 y4 z3 p3 j0
  ·exact uByW (z:=q) (atom18 q gate.short63) j2 (guard77x9642 q gate.cross22) (BF9053 q band) a9 a20 y5 y7 y8 y9 z8 (uf9 q bad) z9 y1 z4 y3 z6 (ues q fee neg) y2 z0 y6 z2 y4 z3 p3 j0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByX (z:=q) a13 (atom34 q bad) y5 y7 y8 y9 j7 z9 y1 z4 y3 z6 (uer q fee pos) y2 z5 y6 y4 z3 z1 p3 j0
  ·exact uByY (z:=q) a13 (atom34 q bad) y5 y7 y8 y9 z8 z9 y1 z4 y3 z6 (ues q fee neg) y2 z0 y6 z2 y4 z3 z1 p3 j0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByZ (z:=q) (payR23011554000 q (by simpa only [q,y0] using prices)) a8 a19 y5 y7 y8 y9 j7 (ugA q bad) z9 y1 z4 y3 z6 (uer q fee pos) y2 (ubz q pos) z5 y6 y4 z1 H7 p3 H0 j0 H4
  ·exact uBya (z:=q) j2 (guard77x9640 q gate.nqFour76) (BF9053 q band) a8 a19 y5 y7 y8 y9 z8 (ugA q bad) z9 y1 z4 y3 z6 (ues q fee neg) y2 z0 y6 z2 y4 z1 H7 p3 H0 j0 H4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByb (z:=q) a9 (atom11 q gate.crossFour73) y5 y7 y8 y9 j7 (ugL q bad) z9 y1 z4 y3 z6 (uer q fee pos) y2 z5 y6 y4 z3 p3 j0
  ·exact uByc (z:=q) a9 (atom11 q gate.crossFour73) y5 y7 y8 y9 z8 (ugL q bad) z9 y1 z4 y3 z6 (ues q fee neg) y2 z0 y6 z2 y4 z3 p3 j0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByd (z:=q) a13 y5 y7 y8 y9 j7 (ugK q bad) z9 y1 z4 y3 z6 (uer q fee pos) y2 z5 y6 y4 z3 z1 p3 j0
  ·exact uBye (z:=q) a13 y5 y7 y8 y9 z8 (ugK q bad) z9 y1 z4 y3 z6 (ues q fee neg) y2 z0 y6 z2 y4 z3 z1 p3 j0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByf (z:=q) a12 a13 y5 y7 y8 y9 j7 (ugJ q bad) z9 y1 z4 y3 z6 (uer q fee pos) y2 z5 y6 y4 z1 p3 j0
  ·exact uByg (z:=q) a12 a13 y5 y7 y8 y9 z8 (ugJ q bad) z9 y1 z4 y3 z6 (ues q fee neg) y2 z0 y6 z2 y4 z1 p3 j0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByh (z:=q) (uuD q mn) (payR23011554000 q (by simpa only [q,y0] using prices)) (payR23017447000 q (by simpa only [q,y0] using prices)) (uAUD q (by simpa only [q,y0] using prices)) (BF186313 q band) j2 (BF9634 q band) a8 a19 y5 y7 J6 y8 y9 j7 z8 D0 (ugC q bad) z9 y1 z4 y3 z6 (uer q fee pos) y2 (ubz q pos) z0 G7 y6 y4 z1 H7 p3 H0 D2 H4 Q4
  ·exact uByi (z:=q) (payR23017447000 q (by simpa only [q,y0] using prices)) (BF186313 q band) j0 (guard77x9640 q gate.nqFour76) (BF9053 q band) j2 (BF9634 q band) a8 a19 y5 y7 y8 y9 j7 z8 (ugC q bad) z9 y1 z4 y3 z6 (ues q fee neg) y2 z0 y6 z2 y4 z1 H7 p3 H0 D2 H4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByj (z:=q) (atom10 q gate.crossFour68) H0 (atom11 q gate.crossFour73) a12 y8 y9 j7 S9 z8 (ugE q bad) y1 z4 y3 z6 (uer q fee pos) y2 (ubz q pos) z0 y6 y4 H7 p3 j0
  ·exact uByk (z:=q) (atom10 q gate.crossFour68) H0 (atom11 q gate.crossFour73) a12 y8 y9 j7 z8 H5 (ugE q bad) z9 y1 z4 y3 z6 (ues q fee neg) y2 z0 h7 y6 y4 H7 p3 j0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByl (z:=q) z9 z6 y2 z5 (by change ((-320179000)+(1000*q.x1+(2600*q.x4+(1300*q.x5+(-1197)*q.x6))))<=0;dsimp only [q];linarith only [b.short39]) (by change ((-294897000000)+(1000000*q.x1+((-78860)*q.x27+(2409906*q.x4+(1204858*q.x5+(-1123419)*q.x6)))))<0;dsimp only [q];linarith only [gate.cross13]) j2 H0 (BF9053 q band) a8 a19 y5 y7 y8 y9 j7 S9 z8 (ugB q bad) y1 z4 y3 (uer q fee pos) (ubz q pos) z0 y6 y4 z1 H7 p3 j0
  ·exact uBym (z:=q) y5 y7 y9 z8 z9 z6 y2 z2 H0 (by change ((-320179000)+(1000*q.x1+(2600*q.x4+(1300*q.x5+(-1197)*q.x6))))<=0;dsimp only [q];linarith only [b.short39]) (by change ((-294897000000)+(1000000*q.x1+((-78860)*q.x27+(2409906*q.x4+(1204858*q.x5+(-1123419)*q.x6)))))<0;dsimp only [q];linarith only [gate.cross13]) (BF9053 q band) a8 a19 y8 X1 j7 S9 D0 H5 (ugB q bad) y1 z4 y3 (ues q fee neg) z0 h7 y6 j2 y4 z1 H7 p3 j0
 ·by_contra! bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have w4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have w4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByn (z:=q) (atom10 q gate.crossFour68) (atom11 q gate.crossFour73) (uAvV q band) j2 (atom4823 q j6) (guard77x9640 q gate.nqFour76) a19 H7 p3 a8 j7 H4 a9 a20 y5 y7 y8 y9 (ulDWide q b.n3 w4) (uhRWide q b.n3 j6) K7 z9 y1 z4 y3 z6 (uer q fee pos) y2 (ubz q pos) z5 y6 y4 z3 j0
  ·exact uByo (z:=q) (atom10 q gate.crossFour68) (u1h q b.cor) H0 (BF9053 q band) j2 (atom4823 q j6) (guard77x9640 q gate.nqFour76) y9 a19 H7 p3 a8 H4 a9 a20 y5 y7 y8 z8 (ulDWide q b.n3 w4) (uhRWide q b.n3 j6) K7 z9 y1 z4 y3 z6 (ues q fee neg) y2 z0 z5 y6 z2 y4 z3 j0
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByp (z:=q) a8 a13 H5 h7 z3 H0 (uAvV q band) a12 y5 y7 y8 y9 j7 S9 z8 (umf q badR) (ugj q badL) y1 z4 y3 z6 (uer q fee pos) y2 z0 y6 y4 z1 p3 j0
  ·exact uByq (z:=q) a8 a13 y5 y7 z9 z2 z3 H0 (uAvV q band) a12 y8 y9 j7 S9 z8 H5 (umf q badR) (ugj q badL) y1 z4 y3 z6 (ues q fee neg) y2 z0 h7 y6 y4 z1 p3 j0
theorem movp16 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have L1:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a43:=atom43 q fit.area
 have y5:=udf q b.p15
 have w8:=ue8 q r.r3
 have y7:=udr q b.p10
 have w3:=ud8 q r.r0
 have w7:=uen q r.r4
 have y8:=ueo q b.p11
 have y9:=ueR q b.p17
 have j7:=up9 q cut
 have S9:=uuD q mn
 have w2:=ueE q r.r6
 have S2:=unh q r.bn
 have z9:=uej q band.cc
 have y1:=udW q r.dn
 have h3:=ujr q L1
 have z4:=uf5 q r.tn
 have H8:=ugu q r.ht
 have y3:=udy q r.un
 have H6:=ujs q r.ixn
 have H2:=ufd q r.ha
 have z6:=ueb q band.cap
 have H3:=ufe q r.sn
 have y2:=udX q b.p9
 have z0:=udY q b.p16
 have z5:=ud3 q b.p8
 have y6:=ueI q band.xx
 have z2:=ueC q b.p14
 have j9:=ug5 q rfl
 have j2:=uqA q b.hz
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z1:=udt q b.n3
 have H7:=uAfg q prices
 have G1:=uAxA q prices
 have G3:=uAxF q prices
 have p3:=uATr q prices
 have H0:=uATs q prices
 have G6:=uAyb q prices
 have j0:=uAUD q prices
 have H4:=uyi q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByr (z:=q) (atom11 q gate.crossFour73) y5 w8 w3 w7 j7 w2 (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) z9 y1 H8 y3 H2 z6 H3 (uer q fee pos) y2 z0 y6 y4 z3 z1 p3 j0
  ·exact uBys (z:=q) (atom11 q gate.crossFour73) y5 w8 w3 w7 w2 (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) z9 y1 H8 y3 H2 z6 H3 (ues q fee neg) y2 z0 y6 z2 y4 z3 z1 p3 j0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByt (z:=q) z4 p3 a8 a19 y5 y7 y8 y9 j7 (ugb q bad) z9 y1 h3 y3 z6 (uer q fee pos) y2 z5 y6 j9 z3 z1 H7 j0
  ·exact uByu (z:=q) (uiy q b.r0) (u1h q b.cor) z4 p3 a8 a19 y5 y7 y8 y9 w2 (ugb q bad) z9 y1 h3 y3 H6 z6 (ues q fee neg) y2 z0 y6 z2 j9 z3 z1 H7 j0
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uByv (z:=q) (atom10 q gate.crossFour68) (boost77x241051 q prices) a11 (atom12 q gate.cross3) z3 (LF6165 q prices) a8 a19 a43 y5 y7 y8 y9 j7 S9 S2 z9 y1 h3 z4 y3 z6 (uer q fee pos) y2 (ubz q pos) z5 y6 j9 j2 z1 H7 G1 G3 p3 H0 G6 j0 H4 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uByw (z:=q) (boost77x241051 q prices) (atom10 q gate.crossFour68) (atom35 q fit.volume) (u1h q b.cor) y4 (BF186323 q band) a11 (atom12 q gate.cross3) (uiy q b.r0) z3 (LF6165 q prices) a8 a19 a43 y5 y7 y8 y9 j7 w2 S2 z9 y1 h3 z4 y3 H6 z6 (ues q fee neg) y2 z0 y6 z2 j9 j2 z1 H7 G1 G3 p3 H0 G6 j0 H4 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z7
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q z7
   have y5:=udf q b.p15
   have y7:=udr q b.p10
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have y9:=ueR q b.p17
   have j7:=up9 q cut
   have w2:=ueE q r.r6
   have S2:=unh q r.bn
   have j8:=uft q boost0
   have z9:=uej q band.cc
   have y1:=udW q r.dn
   have L5:=uiY q bound
   have L6:=uid q gm
   have y3:=udy q r.un
   have L7:=uiE q gn
   have H9:=ug3 q jn
   have z6:=ueb q band.cap
   have h6:=uge q lm
   have y2:=udX q b.p9
   have z0:=udY q b.p16
   have z5:=ud3 q b.p8
   have y6:=ueI q band.xx
   have y4:=udh q b.n0
   have z1:=udt q b.n3
   have G1:=uAxA q prices
   have G3:=uAxF q prices
   have p3:=uATr q prices
   have H0:=uATs q prices
   have G6:=uAyb q prices
   have j0:=uAUD q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByx (z:=q) (atom4 q bad2) (atom35 q fit.volume) (ugu q r.ht) y4 (ueh q b.n1) (atom4817 q z7) (atom180567 q z7) (boost77x241051 q prices) (BF9053 q band) (guard77x9642 q gate.cross22) (BF186313 q band) (atom4819 q bad9) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) (atom9 q gate.crossPlus73) (LF6165 q prices) (ueo q b.p11) y9 (atom19 q gate.short41b) z9 (ujr q L1) (ug5 q rfl) (atom8 q gate.cross15) (uAfg q prices) p3 j0 (J8 q fit.low) (uid q gm) (atom0 q bad5) (ue8 q r.r3) (uuD q (by have v75:=band.mn;norm_num at v75;exact v75)) L5 (uf5 q r.tn) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (LF5136 q prices) (LF5137 q prices) (BF8035 q band) (atom5 q bad0) a10 a17 y5 y7 w3 w7 j7 w2 S2 j8 y1 y3 L7 H9 z6 h6 (uer q fee pos) y2 (ubz q pos) z0 z5 y6 z1 G1 G3 H0 G6
   ·exact uByy (z:=q) (atom35 q fit.volume) (u1h q b.cor) (ugu q r.ht) (umJ q ln) H0 (boost77x241051 q prices) (BF9053 q band) (guard77x9642 q gate.cross22) (BF186313 q band) (atom4817 q z7) (atom4819 q bad9) (guard77x9640 q gate.nqFour76) (ueo q b.p11) (uiy q b.r0) (uqA q b.hz) (uAvV q band) (atom11 q gate.crossFour73) (atom9 q gate.crossPlus73) (LF6165 q prices) (uf5 q r.tn) (ue8 q r.r3) w7 (atom19 q gate.short41b) (ujr q L1) y3 (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (ueC q b.p14) (ug5 q rfl) (atom8 q gate.cross15) (uAfg q prices) (h5 q fit.range) S2 (ueh q b.n1) (uge q lm) (atom0 q bad5) j7 (LF5136 q prices) (LF5137 q prices) (BF8035 q band) (atom4 q bad2) (atom5 q bad0) a10 a17 y5 y7 w3 y9 w2 j8 z9 y1 L5 L6 H9 z6 (ues q fee neg) y2 z0 z5 y6 y4 z1 G1 G3 p3 G6 j0
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have L1:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q z7
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
   have y5:=udf q b.p15
   have y7:=udr q b.p10
   have w3:=ud8 q r.r0
   have y8:=ueo q b.p11
   have y9:=ueR q b.p17
   have j7:=up9 q cut
   have w2:=ueE q r.r6
   have S2:=unh q r.bn
   have j8:=uft q boost0
   have z9:=uej q band.cc
   have y1:=udW q r.dn
   have h3:=ujr q L1
   have z4:=uf5 q r.tn
   have J7:=ulq q jt
   have y3:=udy q r.un
   have L7:=uiE q gn
   have H6:=ujs q r.ixn
   have z6:=ueb q band.cap
   have h6:=uge q lm
   have y2:=udX q b.p9
   have z0:=udY q b.p16
   have z5:=ud3 q b.p8
   have y6:=ueI q band.xx
   have z2:=ueC q b.p14
   have j9:=ug5 q rfl
   have z1:=udt q b.n3
   have H7:=uAfg q prices
   have p3:=uATr q prices
   have H0:=uATs q prices
   have j0:=uAUD q prices
   have H4:=uyi q band
   have Q8:=uAvX q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uByz (z:=q) (atom9 q gate.crossPlus73) (atom10 q gate.crossFour68) (atom18 q gate.short63) (atom27 q fit.size) (atom35 q fit.volume) (udh q b.n0) (atom180567 q z7) (BF9053 q band) (BF186313 q band) (uiz q b.r3) (uhS q b.p13) (ug3 q jn) (uqA q b.hz) (uAyb q prices) (BF9634 q band) (LF6165 q prices) (guard77x9640 q gate.nqFour76) (uCFW q band) a8 a17 a19 a43 y5 y7 w3 y8 y9 j7 w2 (ugM q bad) S2 j8 z9 y1 h3 z4 J7 y3 L7 z6 h6 (uer q fee pos) y2 (ubz q pos) z0 z5 y6 j9 z1 H7 p3 H0 j0 Q8
   ·exact uBy0 (z:=q) (atom9 q gate.crossPlus73) (atom10 q gate.crossFour68) (atom20 q gate.wr72) (atom35 q fit.volume) (uiy q b.r0) (udh q b.n0) (BF9053 q band) (BF186313 q band) (uqA q b.hz) (BF9634 q band) (LF6165 q prices) (guard77x9640 q gate.nqFour76) (uCFW q band) a8 a17 a19 a43 y5 y7 w3 y8 y9 j7 w2 (ugM q bad) S2 j8 z9 y1 h3 z4 J7 y3 L7 H6 z6 h6 (ues q fee neg) y2 z0 z5 y6 z2 j9 z1 H7 p3 H0 j0 H4
theorem uDgl {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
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
 have y5:=udf q b.p15
 have y7:=udr q b.p10
 have y8:=ueo q b.p11
 have y9:=ueR q b.p17
 have z8:=uiy q b.r0
 have H5:=uiz q b.r3
 have p2:=um5 q cut
 have p7:=unN q mn
 have G0:=ury q ri
 have z9:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have z4:=uf5 q (le_refl 0)
 have w0:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have y2:=udX q b.p9
 have z0:=udY q b.p16
 have z5:=ud3 q b.p8
 have h7:=uhS q b.p13
 have y6:=ueI q band.xx
 have z2:=ueC q b.p14
 have j2:=uqA q b.hz
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z1:=udt q b.n3
 have J0:=uAw2 q (by simpa only [q,y0] using prices)
 have J5:=uCLV q (by simpa only [q,y0] using prices)
 have p5:=uAUB q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrD (z:=q) a19 a31 y5 y7 y8 p2 p7 (ugS q bad) y1 z4 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z1 p5
  ·exact uBrE (z:=q) a19 a31 y5 y7 y8 y9 z8 p2 p7 (ugS q bad) y1 z4 y3 (ues q fee neg) y2 z0 y6 z2 y4 z1 p5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrF (z:=q) (uf5 q (le_refl 0)) (uqA q b.hz) (payR4021316000 q (by simpa only [q,y0] using prices)) a20 a31 y5 y7 y8 p2 p7 (uf9 q bad) y1 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z3 J0 p5
  ·exact uBrG (z:=q) (uf5 q (le_refl 0)) (uqA q b.hz) (payR4021316000 q (by simpa only [q,y0] using prices)) a18 w0 a20 a31 y5 y7 y8 y9 z8 p2 p7 (uf9 q bad) y1 y3 (ues q fee neg) y2 z0 y6 z2 y4 z3 J0 p5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrH (z:=q) a13 a31 (atom34 q bad) y5 y7 y8 p2 p7 y1 w0 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z1 J5 p5
  ·exact uBrI (z:=q) a13 a31 (atom34 q bad) y5 y7 y8 y9 z8 p2 p7 y1 w0 y3 (ues q fee neg) y2 z0 y6 z2 y4 z1 J5 p5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrK (z:=q) (atom20 q gate.wr72) (uf5 q (le_refl 0)) (uqA q b.hz) (payR4021316000 q (by simpa only [q,y0] using prices)) a18 a31 y5 y7 y8 p2 p7 (ugA q bad) y1 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z3 J0 p5
  ·exact uBrL (z:=q) (atom20 q gate.wr72) (uf5 q (le_refl 0)) (uqA q b.hz) (payR4021316000 q (by simpa only [q,y0] using prices)) a18 a31 y5 y7 y8 y9 z8 p2 p7 (ugA q bad) y1 y3 (ues q fee neg) y2 z0 y6 z2 y4 z3 J0 p5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrM (z:=q) (atom12 q gate.cross3) (ueR q b.p17) (uf5 q (le_refl 0)) (payR4021316000 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) J5 (atom140972 q gate.crossRear9) (atom11 q gate.crossFour73) a13 a31 y5 y7 y8 p2 p7 (ugL q bad) y1 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z3 J0 p5
  ·exact uBrN (z:=q) (uf5 q (le_refl 0)) (payR4021316000 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (u2A q geo.tr.1) (uAev q geo.tr.2) J5 (atom140972 q gate.crossRear9) w0 (atom12 q gate.cross3) (atom11 q gate.crossFour73) a13 a31 y5 y7 y8 y9 z8 p2 p7 (ugL q bad) y1 y3 (ues q fee neg) y2 z0 y6 z2 y4 z3 J0 p5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrO (z:=q) a13 a31 y5 y7 y8 p2 p7 (ugK q bad) y1 w0 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z1 J5 p5
  ·exact uBrP (z:=q) a13 a31 y5 y7 y8 y9 z8 p2 p7 (ugK q bad) y1 w0 y3 (ues q fee neg) y2 z0 y6 z2 y4 z1 J5 p5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrQ (z:=q) a13 a31 y5 y7 y8 p2 p7 (ugJ q bad) y1 w0 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z1 J5 p5
  ·exact uBrR (z:=q) a13 a31 y5 y7 y8 y9 z8 p2 p7 (ugJ q bad) y1 w0 y3 (ues q fee neg) y2 z0 y6 z2 y4 z1 J5 p5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrS (z:=q) a20 a31 y5 y7 y8 p2 p7 (ugC q bad) y1 z4 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 p5
  ·exact uBrT (z:=q) a20 a31 y5 y7 y8 y9 z8 p2 p7 (ugC q bad) y1 z4 y3 (ues q fee neg) y2 z0 y6 z2 y4 p5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrV (z:=q) a13 a31 y8 y9 z8 p2 p7 (ugE q bad) G0 y1 y3 (uer q fee pos) y2 (ubz q pos) z0 y6 z2 y4 z3 J5 p5
  ·exact uBrW (z:=q) a13 a31 y8 y9 z8 H5 p2 p7 (ugE q bad) G0 y1 y3 (ues q fee neg) y2 z0 h7 y6 z2 y4 z3 J5 p5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuL (z:=q) (uf5 q (le_refl 0)) a10 a19 a31 y8 y9 z8 p2 p7 (ugB q bad) y1 y3 (uer q fee pos) (ubz q pos) z0 y6 j2 y4 z3 z1 J0 p5
  ·exact uBuM (z:=q) (ueC q b.p14) (uCLV q (by simpa only [q,y0] using prices)) a10 a19 a31 y9 H5 p2 (ugB q bad) G0 z9 y1 y3 (ues q fee neg) z0 h7 y6 j2 y4 z3 z1 J0 p5
 ·by_contra! bad
  have w4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrX (z:=q) (atom4822 q w4) (guard77x9640 q gate.nqFour76) a18 (atom4824 q j5) (LF5228 q (by simpa only [q,mul_zero,add_zero] using spprices)) (usA q geo.tr.2) (u2A q geo.tr.1) (ug9 q b.p12) y9 j2 (atom9 q gate.crossPlus73) (ujf q b.p13) (uiN q b.p16) (BF9002 q geo.tr.1) z4 p5 (BF8013 q band) a20 a31 y5 y7 y8 p2 p7 (uhRWide q b.n3 j6) y1 w0 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z3 J0
  ·exact uBrY (z:=q) (uf5 q (le_refl 0)) (atom4822 q w4) (atom4824 q j5) z9 p5 (ulDWide q b.n3 w4) (LF5228 q (by simpa only [q,y0] using spprices)) a20 a31 y5 y7 y8 y9 p2 p7 (uhRWide q b.n3 j6) y1 w0 y3 (ues q fee neg) y2 z5 y6 z2 y4 z3 J0
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrZ (z:=q) (atom11130 q gate.crossEven73x77) (ui6 q ht) a13 a31 y8 y9 p2 p7 (ugj q badL) y1 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z3 z1 J5 p5
  ·exact uBra (z:=q) w0 (atom11130 q gate.crossEven73x77) a13 a31 y9 H5 p2 p7 (umf q badR) (ugj q badL) y1 y3 (ues q fee neg) y2 z0 h7 y6 z2 y4 z3 z1 J5 p5
theorem uCYu {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have L1:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
 have y5:=udf q b.p15
 have w8:=ue8 q r.r3
 have y7:=udr q b.p10
 have w3:=ud8 q r.r0
 have w7:=uen q r.r4
 have y8:=ueo q b.p11
 have y9:=ueR q b.p17
 have w2:=ueE q r.r6
 have p2:=um5 q cut
 have p7:=unN q mn
 have y1:=udW q r.dn
 have h3:=ujr q L1
 have z4:=uf5 q r.tn
 have H8:=ugu q r.ht
 have y3:=udy q r.un
 have H6:=ujs q r.ixn
 have H2:=ufd q r.ha
 have H3:=ufe q r.sn
 have y2:=udX q b.p9
 have z0:=udY q b.p16
 have z5:=ud3 q b.p8
 have y6:=ueI q band.xx
 have z2:=ueC q b.p14
 have j9:=ug5 q rfl
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z1:=udt q b.n3
 have J0:=uAw2 q prices
 have G5:=uAx3 q prices
 have S8:=uAgh q prices
 have p5:=uAUB q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBy1 (z:=q) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (uz4 q r.r5) y9 H2 H3 (uiN q b.p16) (ujf q b.p13) (BF9002 q geo.tr.1) (atom11 q gate.crossFour73) a31 y5 w8 w3 w7 p2 p7 (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) y1 H8 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z3 z1 p5
  ·exact uBy2 (z:=q) (ugD78a q mv.dn mv.tn (w1 mv.dn bad)) (guard77x9640 q gate.nqFour76) (uej q band.cc) (BF8013 q band) (atom11 q gate.crossFour73) a31 y5 w8 w3 w7 w2 p2 p7 (ugDOld77 q mv.dn mv.tn (w1 mv.dn bad)) y1 H8 y3 H2 H3 (ues q fee neg) y2 z0 y6 z2 y4 z3 z1 p5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBy3 (z:=q) a19 a31 y5 y7 y8 y9 p2 p7 (ugb q bad) y1 h3 z4 (uer q fee pos) y2 z5 y6 z2 j9 z3 z1 p5
  ·exact uBy4 (z:=q) a19 a31 y5 y7 y8 y9 w2 p2 p7 (ugb q bad) y1 h3 z4 H6 (ues q fee neg) y2 z0 y6 z2 j9 z3 z1 p5
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBy5 (z:=q) (ug9 q b.p12) (ueR q b.p17) (ugu q r.ht) (uiN q b.p16) (ujf q b.p13) (payR4019946000 q prices) (payR4021316000 q prices) (uqG q geo.tr.1) a31 y5 y7 y8 p2 p7 y1 h3 z4 y3 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 j9 y4 z3 z1 J0 G5 S8 p5 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBy6 (z:=q) (ujr q L1) (ugu q r.ht) (ug5 q rfl) (payR4019946000 q prices) (payR4021316000 q prices) a31 y5 y7 y8 y9 w2 p2 p7 y1 z4 y3 H6 (ues q fee neg) y2 z0 y6 z2 y4 z3 z1 J0 G5 S8 p5 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z7
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have a17:=atom17 q z7
   have a31:=atom31 q fine2048
   have y5:=udf q b.p15
   have w8:=ue8 q r.r3
   have y7:=udr q b.p10
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have p2:=um5 q cut
   have p7:=unN q mn
   have j8:=uft q boost0
   have y1:=udW q r.dn
   have L5:=uiY q bound
   have L6:=uid q gm
   have H9:=ug3 q jn
   have h6:=uge q lm
   have y2:=udX q b.p9
   have z0:=udY q b.p16
   have z5:=ud3 q b.p8
   have y6:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have z3:=ueh q b.n1
   have G5:=uAx3 q prices
   have S8:=uAgh q prices
   have p5:=uAUB q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBy7 (z:=q) (payR4019946000 q prices) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (u2A q geo.tr.1) (atom6 q bad6) a17 a31 y5 w8 y7 w3 p2 p7 j8 y1 L5 L6 H9 h6 (uer q fee pos) y2 (ubz q pos) z5 y6 z2 y4 z3 G5 S8 p5
   ·exact uBy8 (z:=q) (ugu q r.ht) (payR4019946000 q prices) (payR4021316000 q prices) (atom791729 q z7) (atom792429 q z7) (atom3 q bad4) (uAw2 q prices) (boost77x241143 q spprices) (atom7 q bad7) z5 (atom180591 q z7) (atom180607 q z7) (atom6 q bad6) a17 a31 y5 w8 y7 w3 w7 w2 p2 p7 j8 y1 L5 L6 H9 h6 (ues q fee neg) y2 z0 y6 z2 y4 z3 G5 S8 p5
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have a17:=atom17 q z7
   have a19:=atom19 q gate.short41b
   have a20:=atom20 q gate.wr72
   have a31:=atom31 q fine2048
   have a43:=atom43 q fit.area
   have y5:=udf q b.p15
   have w8:=ue8 q r.r3
   have y7:=udr q b.p10
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have p2:=um5 q cut
   have p7:=unN q mn
   have j8:=uft q boost0
   have y1:=udW q r.dn
   have J7:=ulq q jt
   have y3:=udy q r.un
   have L7:=uiE q gn
   have H2:=ufd q r.ha
   have h6:=uge q lm
   have H3:=ufe q r.sn
   have y2:=udX q b.p9
   have z0:=udY q b.p16
   have y6:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have S8:=uAgh q prices
   have p5:=uAUB q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBy9 (z:=q) (ugu q r.ht) (payR4019946000 q prices) (payR4021316000 q prices) a17 a19 a31 a43 y5 w8 y7 w7 p2 p7 (ugM q bad) j8 y1 J7 y3 L7 h6 (uer q fee pos) y2 (ubz q pos) y6 z2 y4 S8 p5
   ·exact uBzA (z:=q) (atom19 q gate.short41b) (ugu q r.ht) (payR4019946000 q prices) (payR4021316000 q prices) a17 a20 a31 a43 y5 w8 w3 w7 w2 p2 p7 (ugM q bad) j8 y1 J7 y3 L7 H2 h6 H3 (ues q fee neg) y2 z0 y6 z2 y4 S8 p5
end ProximityPrize.SubmissionBinaryLower.ucl
