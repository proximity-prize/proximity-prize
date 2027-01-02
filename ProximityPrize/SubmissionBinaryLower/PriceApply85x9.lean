import ProximityPrize.SubmissionBinaryLower.Pay81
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
open jZ jZ.jY BetaKernel.Table oG.Frame
set_option maxRecDepth 16000
private theorem w1 {x t a i:ℚ} (h:0<=x) (g:1640000<139*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 2200000
private theorem h5 (q:iW) (h:q.x1+3*(q.x4+q.x5)<=348200):akG q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem J8 (q:iW) (h:q.x4+q.x5<=20272):aE8 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem w6 (q:iW) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):alM q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:jA) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem mJh {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 64 d->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 64 d C S74->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 64 d C->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have D1:=(band.cut64x73 rfl).2
 have L4:=band.triple64x73 rfl
 have w5:=aeP.1.1
 norm_num at w5
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a65:=aE6 q L4
 have y5:=TZ q b.kJ
 have y7:=TC q b.kM
 have y8:=ueo q b.p11
 have y9:=Sm q b.lG
 have z8:=VJ q b.r0
 have H5:=uiz q b.r3
 have w9:=ume q jS
 have p0:=uph q mn
 have j3:=usm q D1
 have y1:=Tq q (le_refl 0)
 have z4:=HA q (le_refl 0)
 have w0:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z6:=RL q band.cap
 have y2:=TM q b.p9
 have z0:=OS q b.lH
 have z5:=UK q b.p8
 have h7:=uhS q b.mI
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z1:=Ot q b.n3
 have L0:=ejj q (by simpa only [q,y0] using TF)
 have L9:=hLE q (by simpa only [q,y0] using TF)
 have J1:=aQP q (by simpa only [q,y0] using prices)
 have p4:=uwx q (by simpa only [q,y0] using prices)
 have S0:=fsm q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact ly0 (z:=q) (aXb q (by simpa only [q,y0] using prices)) a19 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) (ugS q jR) y1 w0 y3 z6 y2 z5 z1 L0 p4
  ·exact ly1 (z:=q) (aXb q (by simpa only [q,y0] using prices)) a19 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (ugS q jR) y1 w0 y3 z6 y2 z0 z1 L0 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact ly3 (z:=q) (Np q b.hz) (aAO q (by simpa only [q,y0] using prices)) z3 J1 z4 (Ql q b.kU) (auj q band) (avf q band) (adB q gate.short63) (aRg q (by simpa only [q,y0] using prices)) a20 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) (uf9 q jR) y1 w0 y3 z6 y2 z5 y4 L9 p4
  ·exact ly4 (z:=q) (Np q b.hz) (aAO q (by simpa only [q,y0] using prices)) z3 J1 z4 (Ql q b.kU) (auj q band) (avf q band) (adB q gate.short63) (aRg q (by simpa only [q,y0] using prices)) a20 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (uf9 q jR) y1 w0 y3 z6 y2 z0 y4 L9 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact ly5 (z:=q) a13 (ahs q jR) a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) y1 w0 y3 y2 z5 y4 z1 L0 p4 S0
  ·exact ly6 (z:=q) a13 (ahs q jR) a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) y1 w0 y3 y2 z0 y4 z1 L0 p4 S0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact ly7 (z:=q) (Sx q gate.short41b) (ui6 q ht) (aIq q (by simpa only [q,y0] using prices)) (aAO q (by simpa only [q,y0] using prices)) (QY q band.cc) (QG q band.xx) (Ql q b.kU) (Np q b.hz) (aXb q (by simpa only [q,y0] using prices)) J1 (NT q gate.nqFour76) (aIH q band) (auj q band) (aJK q band) a20 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) (ugA q jR) y1 z4 y3 z6 y2 z5 y4 L0 p4
  ·exact lz8 (z:=q) (Sx q gate.short41b) (ui6 q ht) (aIq q (by simpa only [q,y0] using prices)) (aAO q (by simpa only [q,y0] using prices)) (QY q band.cc) (QG q band.xx) (Ql q b.kU) (Np q b.hz) (aXb q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (aIH q band) (auj q band) (aJK q band) a20 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (ugA q jR) y1 z4 y3 z6 y2 z0 y4 L0 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lz9 (z:=q) (aAO q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) S0 (abq q gate.crossRear9) w0 (aRg q (by simpa only [q,y0] using prices)) J1 (aMM q band) (avH q band) a12 (uoP q b.r1) z4 z0 h7 z3 (Lc q gate.crossFour73) a13 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) (ugL q jR) y1 y3 z6 y2 z5 y4 L0 L9 p4
  ·exact lAa (z:=q) (aAO q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) S0 (abq q gate.crossRear9) w0 (Ql q b.kU) (aRg q (by simpa only [q,y0] using prices)) J1 (aMM q band) (avH q band) a12 (uoP q b.r1) z4 z5 h7 z3 (Lc q gate.crossFour73) a13 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (ugL q jR) y1 y3 z6 y2 z0 y4 L0 L9 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAb (z:=q) a13 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) (ugK q jR) y1 w0 y3 y2 z5 y4 z1 L0 p4 S0
  ·exact lAc (z:=q) a13 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (ugK q jR) y1 w0 y3 y2 z0 y4 z1 L0 p4 S0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAe (z:=q) a13 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) (ugJ q jR) y1 w0 y3 y2 z5 y4 z1 L0 p4 S0
  ·exact lAf (z:=q) a13 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (ugJ q jR) y1 w0 y3 y2 z0 y4 z1 L0 p4 S0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAg (z:=q) (aIq q (by simpa only [q,y0] using prices)) (adB q gate.short63) (QY q band.cc) (QG q band.xx) (Ql q b.kU) z1 (aXb q (by simpa only [q,y0] using prices)) (duM q (by simpa only [q,y0] using prices)) (auK q band) (aF7 q band) a19 z4 (Np q b.hz) (NT q gate.nqFour76) y9 (auj q band) (avf q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1z q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1z q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (dEM q J75 jf75 (by simpa only [q,y0] using jp75)))) a20 a65 y5 y7 y8 w9 p0 j3 (ui2 q w5 pos) (ugC q jR) y1 w0 y3 z6 y2 (EH q pos) z5 y4 L0 p4
  ·exact lAh (z:=q) (⟨z5,⟨(by rcases bcL q band with q81|q81|q81|q81|q81|q81|q81;left;exact q81;right;left;exact q81;right;right;left;exact ⟨⟨q81.1,q81.2.1⟩,⟨q81.2.2.1,q81.2.2.2⟩⟩;right;right;right;left;exact q81;right;right;right;right;left;exact q81;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;exact q81),aIH q band⟩⟩) (aIq q (by simpa only [q,y0] using prices)) (adB q gate.short63) (Ql q b.kU) z1 (aXb q (by simpa only [q,y0] using prices)) (duM q (by simpa only [q,y0] using prices)) (auK q band) (aF7 q band) a19 (QG q band.xx) (QY q band.cc) z4 (Np q b.hz) (NT q gate.nqFour76) (auj q band) (avf q band) (bm4 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1z q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1z q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (dEM q J75 jf75 (by simpa only [q,y0] using jp75)))) a20 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui3 q w5 neg) (ugC q jR) y1 w0 y3 z6 y2 z0 y4 L0 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAi (z:=q) y5 y7 z3 a12 a13 a65 y8 y9 z8 w9 p0 j3 (ui2 q w5 pos) (ugE q jR) y1 y3 y2 (EH q pos) z0 y4 z1 L9 J1 p4
  ·exact lAj (z:=q) z3 a12 a13 a65 y8 y9 z8 H5 w9 p0 j3 (ui3 q w5 neg) (ugE q jR) y1 y3 y2 z0 h7 y4 z1 L9 J1 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hIW (z:=q) a19 a65 y5 y7 y8 y9 z8 w9 p0 j3 (ui2 q w5 pos) (ugB q jR) y1 w0 y3 y2 z0 y4 z1 J1 p4
  ·exact hIX (z:=q) a19 a65 y8 y9 z8 H5 w9 p0 j3 (ui3 q w5 neg) (ugB q jR) y1 w0 y3 y2 z0 h7 y4 z1 J1 p4
 ·by_contra! jR
  have w4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAk (z:=q) (Np q b.hz) (aAO q (by simpa only [q,y0] using prices)) (amy q w4) (amz q j5) (b1E q (by simpa only [q,mul_zero,add_zero] using prices)) (ad7 q gate.cross22) (adB q gate.short63) z4 (QY q band.cc) (a9f q band) y9 J1 p4 (aeZ q gate.crossPlus73) (cwH q (by simpa only [q,y0] using spduo)) (amY q b.n3 w4) (w6 q j5 b.n3) a20 a65 y5 y7 y8 w9 p0 j3 (ui2 q w5 pos) (ajp q b.n3 j6) y1 w0 y3 z6 y2 (EH q pos) z5 y4 z3 L9
  ·exact lAl (z:=q) (Np q b.hz) (aAO q (by simpa only [q,y0] using prices)) (amy q w4) (amz q j5) (ad7 q gate.cross22) (VB q b.lH) (QY q band.cc) (QG q band.xx) (b1E q (by simpa only [q,y0] using prices)) (aRg q (by simpa only [q,y0] using prices)) (Ql q b.kU) z4 (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (ezl q band) (aIH q band) J1 p4 (aeZ q gate.crossPlus73) (cwH q (by simpa only [q,y0] using spduo)) (amY q b.n3 w4) (w6 q j5 b.n3) a20 a65 y5 y7 y8 y9 w9 p0 j3 (ui3 q w5 neg) (ajp q b.n3 j6) y1 w0 y3 z6 y2 z5 y4 z3 L9
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAm (z:=q) (aAO q (by simpa only [q,y0] using prices)) y5 y7 (QY q band.cc) z4 z5 (QG q band.xx) z3 (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (auK q band) S0 (ui6 q rfl) a12 a13 a65 y8 y9 z8 w9 p0 j3 (ui2 q w5 pos) (ugj q badL) y1 y3 y2 (EH q pos) z0 y4 z1 L9 J1 p4
  ·exact lAn (z:=q) (aAO q (by simpa only [q,y0] using prices)) (QY q band.cc) z4 (QG q band.xx) (auK q band) (bcL q band) (abq q gate.crossRear9) (Vj q b.p12) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (acQ q geo.tr.1) z3 S0 (ui6 q rfl) a12 a13 a65 y8 y9 z8 H5 w9 p0 j3 (ui3 q w5 neg) (ugj q badL) y1 y3 y2 z0 h7 y4 z1 L9 J1 p4
theorem l4d {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 {heavy:ℚ} (hHeavy:0<=heavy) (prices:(∀ d:jA,oU .g 64 d->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rich80:(∀ (d:jA) (c79:ℤ),aSr .g 64 d c79->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+c79*heavy))
 (aeP:ujI 64 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .skip db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 64 d C S74->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 64 d C->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have D1:=(band.cut64x73 rfl).2
 have L4:=band.triple64x73 rfl
 have w5:=aeP.1.1
 norm_num at w5
 have L1:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a65:=aE6 q L4
 have y5:=TZ q b.kJ
 have w8:=ue8 q r.r3
 have y7:=TC q b.kM
 have J6:=Vj q b.p12
 have w3:=ud8 q r.r0
 have w7:=uen q r.r4
 have y8:=ueo q b.p11
 have y9:=Sm q b.lG
 have w2:=ueE q r.r6
 have Q2:=uk5 q r.r7
 have w9:=ume q jS
 have p0:=uph q mn
 have j3:=usm q D1
 have z9:=QY q band.cc
 have y1:=Tq q r.dn
 have h3:=ujr q L1
 have z4:=HA q r.tn
 have H8:=ugu q r.ht
 have y3:=udy q r.un
 have H6:=ujs q r.ixn
 have H2:=ufd q r.ha
 have z6:=RL q band.cap
 have H3:=ufe q r.sn
 have y2:=TM q b.p9
 have z0:=OS q b.lH
 have z5:=UK q b.p8
 have y6:=QG q band.xx
 have j9:=ug5 q rfl
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z1:=Ot q b.n3
 have L9:=hLE q TF
 have X0:=hVI q TF
 have S5:=fsd q TF
 have p4:=uwx q prices
 have Q3:=uyj q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hJe (z:=q) (⟨⟨Np q b.hz,a8P q gate.aq6⟩,⟨proofY185 q (by dsimp only[q];linarith only[pos]),proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (w1 mv.dn jR)) (dvb q prices) (aRg q prices) (Lc q gate.crossFour73) (Ql q b.kU) (aMM q band) (avH q band) a10 a19 a65 y5 w8 w3 w7 w2 w9 p0 (ui2 q w5 pos) (ahl q mv.dn mv.tn (w1 mv.dn jR)) H8 y3 H2 z6 H3 y2 z0 y4 z3 z1 p4
  ·exact hJf (z:=q) (⟨Np q b.hz,⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (w1 mv.dn jR)) (dvb q prices) (aRg q prices) (Lc q gate.crossFour73) (Ql q b.kU) (aMM q band) (avH q band) a10 a19 a65 y5 w8 w3 w7 w2 w9 p0 (ui3 q w5 neg) (ahl q mv.dn mv.tn (w1 mv.dn jR)) H8 y3 H2 z6 H3 y2 z0 y4 z3 z1 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lG3 (z:=q) a19 a65 y5 y7 y8 y9 w9 p0 (ui2 q w5 pos) (ugb q jR) y1 z4 y3 z6 y2 z5 z3 z1 p4
  ·exact hJd (z:=q) a19 a65 y5 y7 y8 y9 w2 w9 p0 (ui3 q w5 neg) (ugb q jR) y1 h3 z4 H6 z6 y2 z0 j9 z3 z1 p4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lG4 (z:=q) (⟨⟨⟨⟨urv q r.r2,J6⟩,⟨VB q b.lH,ujf q b.mI⟩⟩,⟨⟨elZ q TF,bFb q prices⟩,⟨ca5 q prices,⟨cs8 q gate.aLp,proofY185 q (by dsimp only[q];linarith only[pos])⟩⟩⟩⟩,(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩)⟩) (ugu q r.ht) (aIq q prices) (byl q prices) (blT q prices) (aAO q prices) a19 (unh q r.bn) (ui6 q ht) (emz q prices) (aF7 q band) z9 y6 (Ql q b.kU) (auK q band) z1 (aRg q prices) (aQP q prices) (aMM q band) (avH q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1z q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1z q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (dEM q J75 jf75 jp75))) y4 w8 w3 w7 w2 (uiY q bound) H6 H2 H3 z0 a65 y5 y7 y8 y9 w9 p0 j3 (ui2 q w5 pos) y1 h3 z4 y3 z6 y2 z5 j9 z3 L9 X0 S5 p4 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lG5 (z:=q) (⟨⟨z5,⟨Np q b.hz,ca5 q prices⟩⟩,proofCredit q b.n0 ⟨ht,jR⟩⟩) (aIq q prices) (byl q prices) (elZ q TF) (blT q prices) (aAO q prices) (emz q prices) (aF7 q band) a19 (unh q r.bn) (auj q band) (avf q band) (Ql q b.kU) z1 (aQP q prices) (auK q band) (aRg q prices) (ui6 q ht) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1z q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1z q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (dEM q J75 jf75 jp75))) (VJ q b.r0) y4 w8 w3 w7 w2 (uiY q bound) H2 H3 a65 y5 y7 J6 y8 y9 Q2 w9 p0 j3 (ui3 q w5 neg) z9 y1 h3 z4 y3 H6 z6 y2 z0 y6 j9 z3 L9 X0 S5 p4 Q3 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have z7:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have D1:=(band.cut64x73 rfl).2
   have L4:=band.triple64x73 rfl
   have w5:=aeP.1.1
   norm_num at w5
   have a17:=aek q z7
   have a65:=aE6 q L4
   have y5:=TZ q b.kJ
   have w8:=ue8 q r.r3
   have y7:=TC q b.kM
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have w9:=ume q jS
   have p0:=uph q mn
   have j3:=usm q D1
   have j8:=uft q boost0
   have L5:=uiY q bound
   have L6:=uid q gm
   have H9:=ug3 q jn
   have K8:=umJ q ln
   have y2:=TM q b.p9
   have z0:=OS q b.lH
   have z5:=UK q b.p8
   have y4:=Ss q b.n0
   have z3:=O2 q b.n1
   have z1:=Ot q b.n3
   have S5:=fsd q TF
   have p4:=uwx q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lG6 (z:=q) (⟨⟨⟨proofI11900_16877_410000000_9400_2814_42500_0_0 q badC,proofK22H22X1 q jn fail80⟩,⟨proofK26H26X1 q jn fail80,⟨proofK29H29X1 q jn fail80,atm q mv.Ov.lphi⟩⟩⟩,⟨⟨uk5 q r.r7,⟨abq q gate.crossRear9,elZ q TF⟩⟩,⟨bFb q prices,⟨fBX q rich80,idR q rich80⟩⟩⟩⟩) (byl q prices) (blT q prices) (ca5 q prices) (az5 q z7) (ap8 q bad8) (anK q z7) (fDH q prices) (aJK q band) w2 z0 (Ql q b.kU) (af5 q z7) (aGa q bad9) (az7 q bad11) (aIH q band) (auj q band) (Vj q b.p12) (Sx q gate.short41b) (QY q band.cc) (QG q band.xx) (aAe q fit.volume) (ujf q b.mI) (VB q b.lH) (u3s q boostT) (acQ q geo.tr.1) w7 (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (RL q band.cap) (ufe q r.sn) (ara q bad5) (ejj q TF) (uge q lm) (Lc q gate.crossFour73) (Tq q r.dn) (hVI q TF) (aPn q bad1) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (dA1 q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (dA1 q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (fXu q J75 jf75 jp75))) (aiR q bad3) (ain q bad6) (aiI q bad7) a17 a65 y5 w8 y7 w3 w9 p0 j3 (ui2 q w5 pos) j8 L5 L6 H9 K8 y2 (EH q pos) z5 y4 z3 z1 S5 p4
   ·exact lG7 (z:=q) (⟨⟨proofI11900_16877_410000000_9400_2814_42500_0_0 q badC,proofK26H26X1 q jn fail80⟩,⟨proofK29H29X1 q jn fail80,fBX q rich80⟩⟩) (Lc q gate.crossFour73) (udy q r.un) (byl q prices) (elZ q TF) (blT q prices) (bFb q prices) (ca5 q prices) (az5 q z7) (ap8 q bad8) (anK q z7) (fDH q prices) (Ql q b.kU) (af5 q z7) (aGa q bad9) (az7 q bad11) (aIH q band) (auj q band) (avf q band) (QY q band.cc) (Tq q r.dn) (RL q band.cap) z5 (QG q band.xx) (ara q bad5) (ejj q TF) (uge q lm) (aba q gate.crossFour68) (aAe q fit.volume) (u3s q boostT) (aPn q bad1) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (dA1 q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (dA1 q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (fXu q J75 jf75 jp75))) (aiR q bad3) (ain q bad6) (aiI q bad7) a17 a65 y5 w8 y7 w3 w7 w2 w9 p0 j3 (ui3 q w5 neg) j8 L5 L6 H9 K8 y2 z0 y4 z3 z1 S5 p4
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have D1:=(band.cut64x73 rfl).2
   have L4:=band.triple64x73 rfl
   have w5:=aeP.1.1
   norm_num at w5
   have a10:=aba q gate.crossFour68
   have a65:=aE6 q L4
   have y5:=TZ q b.kJ
   have y7:=TC q b.kM
   have w3:=ud8 q r.r0
   have y8:=ueo q b.p11
   have y9:=Sm q b.lG
   have w2:=ueE q r.r6
   have w9:=ume q jS
   have p0:=uph q mn
   have j3:=usm q D1
   have y1:=Tq q r.dn
   have H8:=ugu q r.ht
   have y3:=udy q r.un
   have H6:=ujs q r.ixn
   have H9:=ug3 q jn
   have z6:=RL q band.cap
   have y2:=TM q b.p9
   have z0:=OS q b.lH
   have z5:=UK q b.p8
   have y4:=Ss q b.n0
   have z1:=Ot q b.n3
   have L0:=ejj q TF
   have S5:=fsd q TF
   have p4:=uwx q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lG8 (z:=q) (⟨⟨ueE q r.r6,HA q r.tn⟩,⟨z0,proofY64 q fit.range⟩⟩) (Sx q gate.short41b) (aIq q prices) (elZ q TF) (blT q prices) (bFb q prices) (QY q band.cc) (QG q band.xx) (Ql q b.kU) (aMM q band) (avH q band) (auK q band) a10 a65 y5 y7 w3 y8 y9 w9 p0 j3 (ui2 q w5 pos) (ugM q jR) y1 H8 y3 H9 z6 y2 z5 y4 z1 L0 S5 p4
   ·exact lG9 (z:=q) (proofY64 q fit.range) (aIq q prices) (UK q b.p8) (blT q prices) (bFb q prices) (afA q gate.cross15) (aek q z7) (ue8 q r.r3) w3 (uen q r.r4) (VJ q b.r0) (uft q boost0) (QY q band.cc) (ulq q jt) (uiE q gn) (ufd q r.ha) (uge q lm) (ufe q r.sn) (QG q band.xx) (Ql q b.kU) (aMM q band) (avH q band) (auK q band) a10 a65 y5 y7 y8 y9 w2 w9 p0 j3 (ui3 q w5 neg) (ugM q jR) y1 H8 y3 H6 H9 z6 y2 z0 y4 z1 L0 S5 p4
theorem mJ5 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a30:=amC q fine512
 have y5:=TZ q b.kJ
 have y7:=TC q b.kM
 have y8:=ueo q b.p11
 have y9:=Sm q b.lG
 have z8:=VJ q b.r0
 have H5:=uiz q b.r3
 have p1:=um4 q jS
 have p6:=unM q mn
 have y1:=Tq q (le_refl 0)
 have z4:=HA q (le_refl 0)
 have w0:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z6:=RL q band.cap
 have y2:=TM q b.p9
 have z0:=OS q b.lH
 have z5:=UK q b.p8
 have h7:=uhS q b.mI
 have y6:=QG q band.xx
 have z2:=Ql q b.kU
 have j9:=ug5 q rfl
 have j2:=Np q b.hz
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z1:=Ot q b.n3
 have L2:=fr3 q (by simpa only [q,y0] using prices)
 have L8:=hVG q (by simpa only [q,y0] using prices)
 have J3:=fr4 q (by simpa only [q,y0] using prices)
 have X2:=lTL q (by simpa only [q,y0] using prices) rfl
 have J9:=fyf q (by simpa only [q,y0] using prices)
 have J4:=lVn q (by simpa only [q,y0] using prices)
 have D7:=hNf q (by simpa only [q,y0] using prices)
 have j4:=cNj q (by simpa only [q,y0] using prices)
 have D9:=hKB q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAp (z:=q) a19 a30 y5 y7 y8 p1 p6 (ugS q jR) y1 z4 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z1 j4
  ·exact lAq (z:=q) a19 a30 y5 y7 y8 y9 z8 p1 p6 (ugS q jR) y1 z4 y3 (ues q kO neg) y2 z0 y6 z2 y4 z1 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAr (z:=q) (Sm q b.lG) (a5b q (by simpa only [q,y0] using prices)) (Np q b.hz) (aNo q (by simpa only [q,y0] using prices)) (cNj q (by simpa only [q,y0] using prices)) a30 z3 J9 (aZG q (by simpa only [q,y0] using prices)) z4 D9 (adB q gate.short63) a20 y5 y7 y8 p1 p6 (uf9 q jR) y1 w0 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 L8 J3
  ·exact lAs (z:=q) (a5b q (by simpa only [q,y0] using prices)) (aNo q (by simpa only [q,y0] using prices)) (ad7 q gate.cross22) j2 (NT q gate.nqFour76) (id6 q prices) (a2x q band) a30 J9 j4 (QY q band.cc) z4 z3 (aZG q (by simpa only [q,y0] using prices)) D9 (adB q gate.short63) a20 y5 y7 y8 y9 z8 p1 p6 (uf9 q jR) y1 w0 y3 (ues q kO neg) y2 z0 y6 z2 y4 L8 J3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAt (z:=q) a13 a30 (ahs q jR) y5 y7 y8 p1 p6 y1 w0 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z1 J4 j4
  ·exact lAu (z:=q) a13 a30 (ahs q jR) y5 y7 y8 y9 z8 p1 p6 y1 w0 y3 (ues q kO neg) y2 z0 y6 z2 y4 z1 J4 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAv (z:=q) (a5b q (by simpa only [q,y0] using prices)) (O2 q b.n1) (aNo q (by simpa only [q,y0] using prices)) a9 (Vj q b.p12) y9 (VB q b.lH) (ujf q b.mI) j2 (acQ q geo.tr.1) (aK3 q band) (adB q gate.short63) J9 (aZG q (by simpa only [q,y0] using prices)) a20 a30 y5 y7 y8 p1 p6 (ugA q jR) y1 z4 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 L8 j4
  ·exact lAw (z:=q) (a5b q (by simpa only [q,y0] using prices)) (Np q b.hz) (O2 q b.n1) (aNo q (by simpa only [q,y0] using prices)) w0 (emA q (by simpa only [q,y0] using spprices)) (QY q band.cc) (aK3 q band) (adB q gate.short63) J9 (aZG q (by simpa only [q,y0] using prices)) a20 a30 y5 y7 y8 y9 z8 p1 p6 (ugA q jR) y1 z4 y3 (ues q kO neg) y2 z0 y6 z2 y4 L8 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAx (z:=q) (a5b q (by simpa only [q,y0] using prices)) (Vj q b.p12) y9 (VB q b.lH) (ujf q b.mI) (aK4 q band) (acQ q geo.tr.1) J4 (abq q gate.crossRear9) J9 (aK3 q band) z4 (aZG q (by simpa only [q,y0] using prices)) (aar q gate.cross3) (aNo q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) a13 y5 y7 y8 p1 p6 (ugL q jR) y1 w0 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 L2 L8 j4
  ·exact lAy (z:=q) (bry q (by simpa only [q,y0] using prices)) (a5b q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (emA q (by simpa only [q,y0] using spprices)) (aK4 q band) (bhE q gate.cross145014) J4 (abq q gate.crossRear9) J9 (aK3 q band) z4 (aZG q (by simpa only [q,y0] using prices)) (aar q gate.cross3) (aNo q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) a13 y5 y7 y8 y9 z8 p1 p6 (ugL q jR) y1 w0 y3 (ues q kO neg) y2 z0 y6 z2 y4 L2 L8 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAA (z:=q) (⟨⟨Nb q gate.crossEven73x77,a5b q (by simpa only [q,y0] using prices)⟩,⟨z3,aNo q (by simpa only [q,y0] using prices)⟩⟩) a13 a30 y5 y7 y8 p1 p6 (ugK q jR) y1 w0 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z1 J4 j4
  ·exact lAB (z:=q) (⟨⟨Nb q gate.crossEven73x77,a5b q (by simpa only [q,y0] using prices)⟩,⟨z3,aNo q (by simpa only [q,y0] using prices)⟩⟩) a13 a30 y5 y7 y8 y9 z8 p1 p6 (ugK q jR) y1 w0 y3 (ues q kO neg) y2 z0 y6 z2 y4 z1 J4 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAC (z:=q) (a5b q (by simpa only [q,y0] using prices)) (aNo q (by simpa only [q,y0] using prices)) a13 a30 y5 y7 y8 p1 p6 (ugJ q jR) y1 w0 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z1 J4 j4
  ·exact lAD (z:=q) (QY q band.cc) (a5b q (by simpa only [q,y0] using prices)) (aK4 q band) a13 a30 y5 y7 y8 y9 z8 p1 p6 (ugJ q jR) y1 w0 y3 (ues q kO neg) y2 z0 y6 z2 y4 z1 J4 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAE (z:=q) (bry q (by simpa only [q,y0] using prices)) (a5b q (by simpa only [q,y0] using prices)) (Ot q b.n3) (aNo q (by simpa only [q,y0] using prices)) (fIU q gate.apT) (aK4 q band) a9 a19 (Vj q b.p12) y9 (VB q b.lH) (ujf q b.mI) j2 (bb0 q band) (acQ q geo.tr.1) a20 a30 y5 y7 y8 p1 p6 (ugC q jR) y1 z4 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 j4
  ·exact lAF (z:=q) (bry q (by simpa only [q,y0] using prices)) (a5b q (by simpa only [q,y0] using prices)) (Ot q b.n3) (aNo q (by simpa only [q,y0] using prices)) (crO q band) (adB q gate.short63) w0 (emA q (by simpa only [q,y0] using spprices)) a19 (QY q band.cc) j2 (aZG q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (ad7 q gate.cross22) (aW0 q band) a20 a30 y5 y7 y8 y9 z8 p1 p6 (ugC q jR) y1 z4 y3 (ues q kO neg) y2 z0 y6 z2 y4 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAG (z:=q) (Lc q gate.crossFour73) (abq q gate.crossRear9) (bry q (by simpa only [q,y0] using prices)) (a5b q (by simpa only [q,y0] using prices)) z3 J4 (aNo q (by simpa only [q,y0] using prices)) a13 y8 y9 z8 p1 p6 (ugE q jR) y1 y3 z6 (uer q kO pos) y2 (EH q pos) z0 y6 y4 z1 L2 L8 D7 j4
  ·exact lAH (z:=q) (Lc q gate.crossFour73) (a5b q (by simpa only [q,y0] using prices)) z4 z2 (aZG q (by simpa only [q,y0] using prices)) z3 J4 (aNo q (by simpa only [q,y0] using prices)) a13 y8 y9 z8 H5 p1 p6 (ugE q jR) y1 y3 z6 (ues q kO neg) y2 z0 h7 y6 y4 z1 L2 L8 D7 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEh (z:=q) (Lc q gate.crossFour73) z4 (aNo q (by simpa only [q,y0] using prices)) a10 a19 y8 y9 z8 p1 p6 (ugB q jR) y1 y3 (uer q kO pos) (EH q pos) z0 y6 j2 y4 z3 z1 L2 J9 j4
  ·exact lEi (z:=q) (aZG q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) z4 L8 (QY q band.cc) (aNo q (by simpa only [q,y0] using prices)) a10 a19 y9 H5 p1 p6 (ugB q jR) y1 y3 (ues q kO neg) z0 h7 y6 j2 y4 z3 z1 L2 J3 J9 j4
 ·by_contra! jR
  have w4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAI (z:=q) (bry q (by simpa only [q,y0] using prices)) (a5b q (by simpa only [q,y0] using prices)) y9 j2 J9 (amy q w4) (amz q j5) (NT q gate.nqFour76) (aZG q (by simpa only [q,y0] using prices)) (adB q gate.short63) z4 L8 j4 (f5z q (by simpa only [q,y0] using spprices)) (aNo q (by simpa only [q,y0] using prices)) (w6 q j5 b.n3) a20 y5 y7 y8 p1 p6 (ajp q b.n3 j6) y1 w0 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z3 J3
  ·exact lAJ (z:=q) (bry q (by simpa only [q,y0] using prices)) (a5b q (by simpa only [q,y0] using prices)) (QY q band.cc) j2 (amy q w4) (amz q j5) (aZG q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (adB q gate.short63) p6 z4 L8 (f5z q (by simpa only [q,y0] using spprices)) (aNo q (by simpa only [q,y0] using prices)) (w6 q j5 b.n3) (amY q b.n3 w4) a9 a20 y5 y7 y8 y9 p1 (ajp q b.n3 j6) y1 w0 y3 (ues q kO neg) y2 z5 y6 z2 j9 y4 z3 L2 J3 X2 J9 j4 D9
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAL (z:=q) z2 (aZG q (by simpa only [q,y0] using prices)) z3 J4 (aNo q (by simpa only [q,y0] using prices)) a13 y8 y9 p1 p6 (ugj q badL) y1 w0 y3 (uer q kO pos) y2 (EH q pos) z5 y6 y4 z1 L2 L8 D7 j4
  ·exact lAM (z:=q) (⟨⟨⟨Vj q b.p12,bry q (by simpa only [q,y0] using prices)⟩,⟨cbF q gate.aDA,proofY93 q band.cc⟩⟩,(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩)⟩) (Lc q gate.crossFour73) (HA q (le_refl 0)) (a5b q (by simpa only [q,y0] using prices)) (aar q gate.cross3) z2 (aZG q (by simpa only [q,y0] using prices)) z3 J4 (aNo q (by simpa only [q,y0] using prices)) a13 y8 y9 z8 H5 p1 p6 (ugj q badL) y1 w0 y3 (ues q kO neg) y2 z0 h7 y6 y4 z1 L2 L8 J3 j4
theorem l4o {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have L1:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a30:=amC q fine512
 have y5:=TZ q b.kJ
 have w8:=ue8 q r.r3
 have y7:=TC q b.kM
 have w3:=ud8 q r.r0
 have w7:=uen q r.r4
 have y8:=ueo q b.p11
 have y9:=Sm q b.lG
 have w2:=ueE q r.r6
 have p1:=um4 q jS
 have p6:=unM q mn
 have y1:=Tq q r.dn
 have h3:=ujr q L1
 have z4:=HA q r.tn
 have H8:=ugu q r.ht
 have y3:=udy q r.un
 have H6:=ujs q r.ixn
 have H2:=ufd q r.ha
 have z6:=RL q band.cap
 have H3:=ufe q r.sn
 have y2:=TM q b.p9
 have z0:=OS q b.lH
 have z5:=UK q b.p8
 have y6:=QG q band.xx
 have z2:=Ql q b.kU
 have j9:=ug5 q rfl
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z1:=Ot q b.n3
 have L2:=fr3 q prices
 have J3:=fr4 q prices
 have S6:=fsn q prices
 have D7:=hNf q prices
 have j4:=cNj q prices
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHa (z:=q) (⟨Vj q b.p12,⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (bry q prices) z1 (aNo q prices) (ana q mv.dn mv.tn (w1 mv.dn jR)) (uz4 q r.r5) w3 y9 H2 H3 (VB q b.lH) z5 (ujf q b.mI) (NT q gate.nqFour76) (u2A q geo.tr.1) (aZG q prices) (aW0 q band) (Lc q gate.crossFour73) a30 y5 w8 y7 w7 p1 p6 (ahl q mv.dn mv.tn (w1 mv.dn jR)) y1 H8 y3 (uer q kO pos) y2 (EH q pos) y6 z2 y4 z3 D7 j4
  ·exact lIb (z:=q) (⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩) (bry q prices) z1 (ana q mv.dn mv.tn (w1 mv.dn jR)) (aNo q prices) (NT q gate.nqFour76) (aZP q mv.dn mv.tn (w1 mv.dn jR)) (aZG q prices) (QY q band.cc) (aW0 q band) (Lc q gate.crossFour73) a30 y5 w8 w3 w7 w2 p1 p6 (ahl q mv.dn mv.tn (w1 mv.dn jR)) y1 H8 y3 H2 H3 (ues q kO neg) y2 z0 y6 z2 y4 z3 D7 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIc (z:=q) a19 y5 y7 y8 y9 p1 p6 (ugb q jR) y1 h3 z4 z6 (uer q kO pos) y2 z5 y6 z2 j9 z3 z1 j4
  ·exact lId (z:=q) a19 a30 y5 y7 y8 y9 w2 p1 (ugb q jR) y1 h3 z4 H6 z6 (ues q kO neg) y2 z0 y6 z2 j9 z3 z1 j4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIe (z:=q) (ugu q r.ht) (a5b q prices) (crr q prices) (a2x q band) (dFg q prices) y9 (aZG q prices) (VB q b.lH) (f6s q prices) (Vj q b.p12) (ujf q b.mI) (urv q mv.Ov.ldeg) (ez4 q prices) (acQ q geo.tr.1) (afG q geo.tr.2) (aW0 q band) h3 j9 (hVG q prices) (f4Z q prices) (aNo q prices) w8 w7 (uiY q bound) H6 H2 H3 y4 (fyf q prices) (aS5 q band) a19 a30 y5 y7 y8 p1 p6 y1 z4 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 z3 z1 L2 J3 S6 j4 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lIf (z:=q) (ugu q r.ht) (a5b q prices) (crr q prices) (fJw q prices) (dFg q prices) h3 j9 (f6s q prices) (aZG q prices) (VJ q b.r0) (fyf q prices) (ui6 q ht) (f4Z q prices) (aNo q prices) (aS5 q band) a19 a30 y5 y7 y8 y9 w2 p1 p6 y1 z4 y3 H6 (ues q kO neg) y2 z0 y6 z2 z3 z1 L2 J3 S6 j4 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z7
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a17:=aek q z7
   have y5:=TZ q b.kJ
   have w8:=ue8 q r.r3
   have y7:=TC q b.kM
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have p1:=um4 q jS
   have p6:=unM q mn
   have j8:=uft q boost0
   have y1:=Tq q r.dn
   have L5:=uiY q bound
   have L6:=uid q gm
   have H9:=ug3 q jn
   have h6:=uge q lm
   have y2:=TM q b.p9
   have z0:=OS q b.lH
   have z5:=UK q b.p8
   have y6:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have z3:=O2 q b.n1
   have L2:=fr3 q prices
   have J3:=fr4 q prices
   have S6:=fsn q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lIg (z:=q) (az4 q z7) (bry q prices) (crr q prices) (avc q z7) (ap8 q bad8) (anK q z7) (afG q geo.tr.2) (a2x q band) (urv q r.r2) (uz4 q r.r5) (Vj q b.p12) (Sm q b.lG) (ufd q r.ha) (ufe q r.sn) (VB q b.lH) (ujf q b.mI) (acQ q geo.tr.1) (HA q r.tn) (af5 q z7) (aNo q prices) (anP q bad4) (aZG q prices) (dFg q prices) (Ot q b.n3) (ez4 q prices) w7 (ain q bad6) (aiI q bad7) (cNj q prices) (umJ q ln) (f5a q prices) (amC q fine512) (f5b q prices) (aS5 q band) (aPn q bad1) (aiR q bad3) a17 y5 w8 y7 w3 p1 p6 j8 y1 L5 L6 H9 h6 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z3 L2 J3 S6
   ·exact lIh (z:=q) (az4 q z7) (bry q prices) (crr q prices) (ufd q r.ha) (ufe q r.sn) (avc q z7) (auL q z7) (uiE q gn) (ita q prices) (fJw q prices) (HA q r.tn) (umJ q ln) (af5 q z7) z5 (anP q bad4) (aZG q prices) (dFg q prices) (ez4 q prices) (Ot q b.n3) (ain q bad6) (aiI q bad7) (f5a q prices) (cNj q prices) (f5b q prices) (aNo q prices) (aS5 q band) (aPn q bad1) (aiR q bad3) a17 y5 w8 y7 w3 w7 w2 p1 p6 j8 y1 L5 L6 H9 h6 (ues q kO neg) y2 z0 y6 z2 y4 z3 L2 J3 S6
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have a17:=aek q z7
   have a19:=Sx q gate.short41b
   have a30:=amC q fine512
   have y5:=TZ q b.kJ
   have w8:=ue8 q r.r3
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have p1:=um4 q jS
   have p6:=unM q mn
   have j8:=uft q boost0
   have y1:=Tq q r.dn
   have J7:=ulq q jt
   have y3:=udy q r.un
   have L7:=uiE q gn
   have H2:=ufd q r.ha
   have h6:=uge q lm
   have H3:=ufe q r.sn
   have y2:=TM q b.p9
   have z0:=OS q b.lH
   have z5:=UK q b.p8
   have y6:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have z1:=Ot q b.n3
   have S6:=fsn q prices
   have j4:=cNj q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lIi (z:=q) (TC q b.kM) (ueo q b.p11) (bry q prices) (HA q r.tn) (crr q prices) (aNo q prices) a17 a19 a30 y5 w8 w3 w7 p1 p6 (ugM q jR) j8 y1 J7 y3 L7 h6 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z1 S6 j4
   ·exact lIj (z:=q) (TC q b.kM) (Sm q b.lG) (bry q prices) (ujr q L1) (crr q prices) (UK q b.p8) (ug5 q rfl) (aNo q prices) a17 a19 a30 y5 w8 w3 w7 w2 p1 p6 (ugM q jR) j8 y1 J7 y3 L7 H2 h6 H3 (ues q kO neg) y2 z0 y6 z2 y4 z1 S6 j4
theorem jcL {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have H1:=band.aao (by decide)
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a28:=awn q H1
 have y5:=TZ q b.kJ
 have y7:=TC q b.kM
 have J6:=Vj q b.p12
 have y8:=ueo q b.p11
 have y9:=Sm q b.lG
 have z8:=VJ q b.r0
 have D0:=uoP q b.r1
 have H5:=uiz q b.r3
 have j1:=umS q jS
 have h0:=uoQ q mn
 have G0:=ury q ri
 have z9:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have z4:=HA q (le_refl 0)
 have w0:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z6:=RL q band.cap
 have y2:=TM q b.p9
 have z0:=OS q b.lH
 have S3:=VB q b.lH
 have z5:=UK q b.p8
 have h7:=uhS q b.mI
 have y6:=QG q band.xx
 have z2:=Ql q b.kU
 have D4:=uuE q rfl
 have j2:=Np q b.hz
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z1:=Ot q b.n3
 have h8:=eKP q (by simpa only [q,y0] using prices)
 have h9:=eKQ q (by simpa only [q,y0] using prices)
 have h4:=cxt q (by simpa only [q,y0] using prices)
 have K9:=lT0 q (by simpa only [q,y0] using spprices)
 have L3:=uAwr q (by simpa only [q,y0] using prices)
 have D5:=lT8 q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have J2:=lVl q (by simpa only [q,y0] using prices)
 have D6:=hNd q (by simpa only [q,y0] using prices)
 have G8:=uml q geo.tr.1
 have D8:=usA q geo.tr.2
 have S1:=a78 q band
 have K5:=hKA q band
 have G9:=uvs q geo.tr.1
 have D3:=lQi q band
 have Q0:=lQj q band
 have Q1:=lQk q band
 have K6:=lQl q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAN (z:=q) (bFe q (by simpa only [q,y0] using prices)) a19 y5 y7 y8 y9 j1 h0 (ugS q jR) y1 z4 y3 z6 (uer q kO pos) y2 z5 y6 y4 z1 h4 L3
  ·exact lAO (z:=q) a19 y5 y7 y8 y9 z8 (ugS q jR) z9 y1 z4 y3 z6 (ues q kO neg) y2 z0 y6 z2 y4 z1 h4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAP (z:=q) (⟨⟨uwd q b.r2,⟨a28,w0⟩⟩,⟨⟨z6,bFk q (by simpa only [q,y0] using prices)⟩,⟨fIU q gate.apT,payRN27h128P q (by simpa only [q,y0] using prices)⟩⟩⟩) y5 z5 (ujf q b.mI) z2 j2 (ad7 q gate.cross22) a18 S1 (aII q band) a20 y7 J6 y8 y9 z8 D0 j1 h0 (uf9 q jR) z9 y1 z4 y3 (uer q kO pos) y2 (EH q pos) z0 S3 y6 y4 z3 h8 h9 D3 G9 D8
  ·exact lAQ (z:=q) (⟨⟨h0,⟨a28,z6⟩⟩,⟨j2,⟨bFk q (by simpa only [q,y0] using prices),ad7 q gate.cross22⟩⟩⟩) (bxP q band) (aWq q band) a18 (bdF q band) a20 y5 y7 y8 y9 z8 j1 (uf9 q jR) z9 y1 z4 y3 (ues q kO neg) y2 z0 y6 z2 y4 z3 h8 h9 K5 S1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAR (z:=q) (Nb q gate.crossEven73x77) (Sm q b.lG) (awn q H1) (VB q b.lH) (O2 q b.n1) (cxt q (by simpa only [q,y0] using prices)) (bFk q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (bER q geo.tr.2) (usA q geo.tr.2) (a4O q band) a13 (ahs q jR) y5 y7 y8 j1 h0 y1 w0 y3 z6 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z1 L3 J2
  ·exact lAS (z:=q) (Nb q gate.crossEven73x77) (O2 q b.n1) (bFk q (by simpa only [q,y0] using prices)) a13 (ahs q jR) y5 y7 y8 y9 z8 j1 h0 y1 w0 y3 z6 (ues q kO neg) y2 z0 y6 z2 y4 z1 L3 J2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAT (z:=q) (⟨⟨a19,z5⟩,⟨cbG q gate.aBO,payRN27h128P q (by simpa only [q,y0] using prices)⟩⟩) (uiz q b.r3) (bFe q (by simpa only [q,y0] using prices)) (ui6 q ht) (bFk q (by simpa only [q,y0] using prices)) a18 z9 (u0O q band) (aAY q band) (duu q prices) (ad7 q gate.cross22) j2 (NT q gate.nqFour76) (a78 q band) (aBT q band) a20 a28 y5 y7 J6 y8 y9 z8 D0 j1 h0 (ugA q jR) y1 z4 y3 (uer q kO pos) y2 (EH q pos) z0 S3 y6 y4 h8 h9 h4 L3 Q0 G8 D8
  ·exact lAU (z:=q) (⟨⟨a19,cbG q gate.aBO⟩,⟨payRN27h128P q (by simpa only [q,y0] using prices),proofY264 q (by dsimp only[q];linarith only[pay78.1.2.1 rfl rfl neg])⟩⟩) (bFe q (by simpa only [q,y0] using prices)) (ui6 q ht) (bFk q (by simpa only [q,y0] using prices)) a18 (blB q band) (duu q prices) (ema q prices) (ad7 q gate.cross22) h0 j2 (NT q gate.nqFour76) (hVw q band) (aRe q band) (aBT q band) (bhY q band) a20 a28 y5 y7 y8 y9 z8 j1 (ugA q jR) z9 y1 z4 y3 (ues q kO neg) y2 z0 y6 z2 y4 h8 h9 h4 L3 Q1 S1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAW (z:=q) (Vj q b.p12) (VJ q b.r0) (uoP q b.r1) (uiz q b.r3) (bFe q (by simpa only [q,y0] using prices)) (RL q band.cap) (OS q b.lH) (VB q b.lH) (ujf q b.mI) (bFk q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (bER q geo.tr.2) (uws q geo.tr.1) (usA q geo.tr.2) (bWz q band) (byB q band) (bYs q band) (bN9 q band) (a78 q band) (aBT q band) J2 (abq q gate.crossRear9) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) a12 y9 a28 h4 z9 z2 D3 (Lc q gate.crossFour73) a13 y5 y7 y8 j1 h0 (ugL q jR) y1 z4 y3 (uer q kO pos) y2 (EH q pos) z5 y6 D4 y4 z3 h8 h9 D5
  ·exact lAX (z:=q) (uoQ q mn) (bFe q (by simpa only [q,y0] using prices)) (RL q band.cap) (bFk q (by simpa only [q,y0] using prices)) (bbX q band) (abq q gate.crossRear9) J2 (aWq q band) S1 a12 a28 z2 h4 D3 (Lc q gate.crossFour73) a13 y5 y7 y8 y9 z8 j1 (ugL q jR) z9 y1 z4 y3 (ues q kO neg) y2 z0 y6 D4 y4 z3 h8 h9 D5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzY (z:=q) (⟨⟨a28,⟨z9,bFk q (by simpa only [q,y0] using prices)⟩⟩,byB q band⟩) z3 (duO q (by simpa only [q,y0] using spprices)) (Nb q gate.crossEven73x77) a13 y5 y7 y8 j1 h0 (ugK q jR) y1 w0 y3 z6 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z1 L3 J2
  ·exact lzZ (z:=q) (⟨⟨⟨⟨⟨⟨J6,uwd q b.r2⟩,⟨a28,z9⟩⟩,⟨⟨HA q (le_refl 0),h7⟩,⟨bFk q (by simpa only [q,y0] using prices),proofY264 q (by dsimp only[q];linarith only[pay78.1.2.1 rfl rfl neg])⟩⟩⟩,a4O q band⟩,⟨cbH q band,byB q band⟩⟩,⟨⟨(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩),(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩,⟨(by rcases geo.degrees.first with q81|q81;left;exact proofY136 q (by have ht81:=q81;unfold lZ.aQN at ht81;dsimp only[q];linarith only[ht81]);right;exact proofY137 q (by have ht81:=q81;unfold lZ.aQO at ht81;dsimp only[q];linarith only[ht81])),(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81)⟩⟩⟩) z3 (duO q (by simpa only [q,y0] using spprices)) (Nb q gate.crossEven73x77) a13 y5 y7 y8 y9 z8 j1 h0 (ugK q jR) y1 w0 y3 z6 (ues q kO neg) y2 z0 y6 z2 y4 z1 L3 J2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lz0 (z:=q) a28 (duO q (by simpa only [q,y0] using spprices)) y9 S3 (Nb q gate.crossEven73x77) (acQ q geo.tr.1) (afG q geo.tr.2) a12 a13 y5 y7 y8 j1 h0 (ugJ q jR) y1 w0 y3 z6 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z1 L3 J2
  ·exact lz1 (z:=q) z3 h8 (bFe q (by simpa only [q,y0] using prices)) (duO q (by simpa only [q,y0] using spprices)) a28 z9 h4 (Nb q gate.crossEven73x77) (aRe q band) a12 a13 y5 y7 y8 y9 z8 j1 h0 (ugJ q jR) y1 w0 y3 z6 (ues q kO neg) y2 z0 y6 z2 y4 z1 L3 J2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lz2 (z:=q) (⟨cbG q gate.aBO,⟨payRN27h128P q (by simpa only [q,y0] using prices),proofY48 q gate.bOo⟩⟩) (ujf q b.mI) (bFk q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) (bWz q band) (cpM q band) (bYs q band) (bN9 q band) (bFe q (by simpa only [q,y0] using prices)) G8 (blB q band) (a78 q band) (bFV q band) a19 (ema q prices) (ad7 q gate.cross22) (duu q prices) j2 (NT q gate.nqFour76) (bdF q band) (bhY q band) y5 z9 a18 (afG q geo.tr.2) (aRe q band) (cwo q band) (aBT q band) (aII q band) a20 a28 y7 J6 y8 y9 z8 D0 j1 h0 (ugC q jR) y1 z4 w0 y3 (uer q kO pos) y2 (EH q pos) z0 S3 z5 y6 y4 h8 h9 h4 L3 Q0 G9 D8
  ·exact lz3 (z:=q) (⟨⟨⟨H5,⟨h7,cbG q gate.aBO⟩⟩,⟨payRN27h128P q (by simpa only [q,y0] using prices),⟨proofY264 q (by dsimp only[q];linarith only[pay78.1.2.1 rfl rfl neg]),proofY48 q gate.bOo⟩⟩⟩,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩) (bFk q (by simpa only [q,y0] using prices)) (bWz q band) (cbH q band) (bFV q band) (cO5 q band) (dvU q band) (bYs q band) (bN9 q band) (byS q band) (bFe q (by simpa only [q,y0] using prices)) (a5K q band) a19 h0 (ema q prices) (ad7 q gate.cross22) (duu q prices) j2 (NT q gate.nqFour76) a18 (aRe q band) (bdF q band) (cwn q band) (cwo q band) (ezm q band) a20 a28 y5 y7 y8 y9 z8 j1 (ugC q jR) z9 y1 z4 w0 y3 (ues q kO neg) y2 z0 y6 z2 y4 h8 h9 h4 L3 K6 S1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lz4 (z:=q) (Nb q gate.crossEven73x77) (bFk q (by simpa only [q,y0] using prices)) a28 z6 D6 a13 y8 y9 z8 j1 h0 (ugE q jR) y1 y3 (uer q kO pos) y2 (EH q pos) z0 y6 D4 y4 z1 h9 h4 L3 D5 J2
  ·exact lz5 (z:=q) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (uoQ q mn) (Ot q b.n3) (bFk q (by simpa only [q,y0] using prices)) z4 z6 a12 a13 a28 y9 H5 j1 (ugE q jR) z9 y1 y3 (ues q kO neg) y2 z0 h7 y6 D4 y4 h9 h4 D5 J2 D6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEj (z:=q) a10 a19 a28 y8 y9 z8 j1 h0 (ugB q jR) y1 z4 y3 (uer q kO pos) (EH q pos) z0 y6 j2 y4 z1 h9 h4
  ·exact lEk (z:=q) a10 a19 a28 y9 H5 j1 (ugB q jR) G0 z9 y1 y3 (ues q kO neg) z0 h7 y6 j2 y4 z1 h9 h4 J2
 ·by_contra! jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have w4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lz7 (z:=q) (⟨fIU q gate.apT,payRN27h128P q (by simpa only [q,y0] using prices)⟩) z8 D0 z0 (amy q w4) (NT q gate.nqFour76) (aeZ q gate.crossPlus73) J6 S3 (ujf q b.mI) j2 h4 (azd q j6) (amz q j5) (u2A q geo.tr.1) z4 y9 z9 Q1 (aUR q band) a28 (f5A q (by simpa only [q,y0] using spprices)) (ajp q b.n3 j6) (w6 q j5 b.n3) a18 a20 y5 y7 y8 j1 h0 (amY q b.n3 w4) y1 w0 y3 z6 (uer q kO pos) y2 (EH q pos) z5 y6 y4 z3 h8 K9
  ·exact lA8 (z:=q) (⟨⟨j2,fIU q gate.apT⟩,⟨payRN27h128P q (by simpa only [q,y0] using prices),proofY264 q (by dsimp only[q];linarith only[pay78.1.2.1 rfl rfl neg])⟩⟩) (azd q j6) (amz q j5) z4 D3 (aUR q band) j1 a28 (f5A q (by simpa only [q,y0] using spprices)) (ajp q b.n3 j6) (w6 q j5 b.n3) a18 a20 y5 y7 y8 y9 (amY q b.n3 w4) z9 y1 w0 y3 z6 (ues q kO neg) y2 z5 y6 z2 y4 z3 h8 K9
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lA9 (z:=q) (⟨z5,⟨bFk q (by simpa only [q,y0] using prices),cbF q gate.aDA⟩⟩) a28 z6 (ui6 q rfl) a13 y8 y9 z8 j1 h0 (ugj q badL) y1 y3 (uer q kO pos) y2 (EH q pos) z0 y6 D4 y4 z1 h8 h9 h4 D5 J2
  ·exact lBa (z:=q) z6 z2 h8 (ui6 q rfl) a13 y9 H5 j1 (umf q badR) (ugj q badL) z9 y1 y3 (ues q kO neg) y2 z0 h7 y6 D4 y4 z1 h9 h4 D5 J2 D6
theorem l4p {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (hHeavy:0<=heavy) (hL81:heavy<=x 5) (w:uiR .p 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have H1:=band.aao (by decide)
 have L1:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a28:=awn q H1
 have y5:=TZ q b.kJ
 have w8:=ue8 q r.r3
 have y7:=TC q b.kM
 have J6:=Vj q b.p12
 have w3:=ud8 q r.r0
 have w7:=uen q r.r4
 have y8:=ueo q b.p11
 have y9:=Sm q b.lG
 have w2:=ueE q r.r6
 have Q2:=uk5 q r.r7
 have j1:=umS q jS
 have h0:=uoQ q mn
 have z9:=QY q band.cc
 have y1:=Tq q r.dn
 have h3:=ujr q L1
 have z4:=HA q r.tn
 have H8:=ugu q r.ht
 have y3:=udy q r.un
 have H6:=ujs q r.ixn
 have H2:=ufd q r.ha
 have z6:=RL q band.cap
 have H3:=ufe q r.sn
 have y2:=TM q b.p9
 have z0:=OS q b.lH
 have S3:=VB q b.lH
 have z5:=UK q b.p8
 have G7:=ujf q b.mI
 have y6:=QG q band.xx
 have z2:=Ql q b.kU
 have j9:=ug5 q rfl
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z1:=Ot q b.n3
 have h8:=eKP q prices
 have h9:=eKQ q prices
 have h4:=cxt q prices
 have S4:=fr0 q prices
 have G2:=hLV q prices
 have G4:=hMC q prices
 have D6:=hNd q prices
 have S7:=fsH q prices
 have G8:=uml q geo.tr.1
 have X3:=u0O q band
 have Q3:=uyj q geo.tr.1
 have Q5:=bER q geo.tr.2
 have Q6:=bWz q band
 have Q7:=fxe q band
 have Q9:=lQs q band
 have K0:=lQt q band
 have K1:=hVu q band
 have K2:=lQu q band
 have K3:=lQv q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIk (z:=q) (ana q mv.dn mv.tn (w1 mv.dn jR)) (aZP q mv.dn mv.tn (w1 mv.dn jR)) (u0O q band) (aAY q band) (uz4 q r.r5) y9 H2 H3 S3 G7 (acQ q geo.tr.1) (NT q gate.nqFour76) z1 y7 z5 z9 z2 (aRe q band) (Lc q gate.crossFour73) y5 w8 w3 w7 w2 j1 h0 (ahl q mv.dn mv.tn (w1 mv.dn jR)) y1 H8 y3 z6 (uer q kO pos) y2 (EH q pos) z0 y6 y4 z3 h8 h9 D6
  ·exact lIl (z:=q) (ana q mv.dn mv.tn (w1 mv.dn jR)) (bbX q band) (aWq q band) (bdF q band) (NT q gate.nqFour76) y9 j1 z1 (aRe q band) (Lc q gate.crossFour73) y5 w8 w3 w7 w2 (ahl q mv.dn mv.tn (w1 mv.dn jR)) z9 y1 H8 y3 H2 z6 H3 (ues q kO neg) y2 z0 y6 z2 y4 z3 h8 h9 D6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIm (z:=q) a19 y5 y7 y8 y9 j1 h0 (ugb q jR) y1 z4 y3 z6 (uer q kO pos) y2 z5 y6 z3 z1 h8 h4
  ·exact lIn (z:=q) a19 y5 y7 y8 y9 w2 (ugb q jR) z9 y1 h3 H6 z6 (ues q kO neg) y2 z0 y6 z2 j9 z3 z1 h4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIo (z:=q) (VJ q b.r0) (duQ q spprices) (duV q spprices) (emY q prices) (OS q b.lH) (uws q geo.tr.1) (urv q r.r2) (f6L q prices) (eAa q prices) (afG q geo.tr.2) (f6D q prices) (dE9 q prices) (cwo q band) (dEi q prices) (f5c q prices) a19 a28 y5 y7 J6 y8 y9 j1 h0 z9 y1 h3 z4 y3 (uer q kO pos) y2 (EH q pos) S3 z5 G7 y6 z2 j9 y4 z3 z1 h8 h9 h4 S4 G2 G4 S7 Q7 Q9 K0 X3 G8 Q5 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lIp (z:=q) (⟨⟨duZ q prices,proofY264 q (by dsimp only[q];linarith only[pay78.1.2.1 rfl rfl neg])⟩,proofCredit q b.n0 ⟨ht,jR⟩⟩) (duQ q spprices) (duV q spprices) (emY q prices) (ezS q prices) (el7 q prices) (el9 q prices) (u0O q band) (b97 q band) (a5K q band) (bP0 q band) (byS q band) (bhY q band) (f6D q prices) (f6L q prices) (dE9 q prices) (eAa q prices) (VJ q b.r0) (dEi q prices) (f5c q prices) (cT4 q band) a19 a28 y5 y7 J6 y8 y9 w2 Q2 j1 z9 y1 h3 z4 y3 H6 (ues q kO neg) y2 z0 y6 z2 j9 y4 z3 z1 h8 h9 h4 S4 G2 G4 S7 K1 K2 K3 Q6 Q3 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have z7:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have H1:=band.aao (by decide)
   have a17:=aek q z7
   have a28:=awn q H1
   have y5:=TZ q b.kJ
   have w8:=ue8 q r.r3
   have y7:=TC q b.kM
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have j1:=umS q jS
   have h0:=uoQ q mn
   have j8:=uft q boost0
   have z9:=QY q band.cc
   have y1:=Tq q r.dn
   have L5:=uiY q bound
   have L6:=uid q gm
   have H9:=ug3 q jn
   have z6:=RL q band.cap
   have h6:=uge q lm
   have y2:=TM q b.p9
   have z0:=OS q b.lH
   have z5:=UK q b.p8
   have y6:=QG q band.xx
   have z2:=Ql q b.kU
   have z3:=O2 q b.n1
   have z1:=Ot q b.n3
   have h8:=eKP q prices
   have h9:=eKQ q prices
   have S4:=fr0 q prices
   have G2:=hLV q prices
   have G4:=hMC q prices
   have S7:=fsH q prices
   have X4:=hKE q band
   have K4:=lQw q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lIq (z:=q) (⟨⟨⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA⟩,⟨proofK31H31X1 q jn fail80,⟨emY q prices,cuB q bad10⟩⟩⟩,⟨⟨payRN74h128P q prices,payRN94h128P q prices⟩,⟨payTN34h128PT q rich80,⟨proofY214 q hHeavy,proofY299 q hL81⟩⟩⟩⟩,eok q band⟩) (fBF q rich80) (duV q spprices) (duZ q prices) (bcx q bad4) (bOg q fail80) (aSR q z7) (aHe q z7) (aM0 q z7) (avc q z7) (a4O q band) (cxt q prices) (anK q z7) (el7 q prices) (el9 q prices) (fB4 q prices) (bFe q prices) (duQ q spprices) (az5 q z7) (aMZ q z7) (aHf q z7) (hVp q band) (aBT q band) (cbH q band) (uiE q gn) (fB5 q prices) (id9 q prices) (am8 q z7) (auL q z7) (VJ q b.r0) (bdF q band) (acQ q geo.tr.1) (afG q geo.tr.2) h9 (ap8 q bad8) (fF1 q prices) (uz4 q r.r5) (uk5 q r.r7) (af5 q z7) (usA q geo.tr.2) (u2A q geo.tr.1) (umJ q ln) (dE9 q prices) (ezS q prices) (Vj q b.p12) (Sm q b.lG) (VB q b.lH) (ujf q b.mI) (atm q mv.Ov.lphi) (urv q mv.Ov.ldeg) (ufd q r.ha) (ufe q r.sn) (HA q r.tn) z2 (eAa q prices) (uml q geo.tr.1) (u0O q band) (cwo q band) (cT9 q band) (aII q band) (Ss q b.n0) (dEi q prices) (hVu q band) (aiR q bad3) (anP q (by dsimp only[q];linarith only[bad4,hHeavy])) (ain q bad6) (aiI q bad7) a17 a28 y5 w8 y7 w3 w7 w2 j1 h0 j8 z9 y1 L5 L6 H9 z6 h6 (uer q kO pos) y2 (EH q pos) z0 z5 y6 z3 z1 h8 S4 G2 G4 S7 K4
   ·exact lIr (z:=q) (⟨⟨⟨⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA⟩,⟨proofI11100_15751_410000000_8600_2814_42500_0_0 q badF,proofI11100_15751_410000000_9400_1629_42500_0_0 q badD⟩⟩,⟨⟨proofK26H26X1 q jn fail80,proofK29H29X1 q jn fail80⟩,⟨proofK31H31X1 q jn fail80,⟨atm q mv.Ov.lphi,h0⟩⟩⟩⟩,⟨⟨⟨VB q b.lH,ujf q b.mI⟩,⟨cPx q fail80,payRN2h128P q prices⟩⟩,⟨⟨payRN74h128P q prices,payRN94h128P q prices⟩,⟨payTN34h128PT q rich80,⟨proofY214 q hHeavy,proofY299 q hL81⟩⟩⟩⟩⟩,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩) (fBF q rich80) (duZ q prices) (emY q prices) (ufd q r.ha) (ufe q r.sn) (bcx q bad4) (bOg q fail80) (avc q z7) (u2A q geo.tr.1) (cO5 q band) (dvU q band) (bN9 q band) (ap8 q bad8) (fB5 q prices) (anK q z7) (bFe q prices) (duQ q spprices) (duV q spprices) (az5 q z7) (aMZ q z7) (aHf q z7) (aM0 q z7) (ixe q (pay78.1.2.1 rfl rfl neg)) (byS q band) (eol q band) (cbH q band) (bFV q band) (fIs q band) (ep7 q band) (uiE q gn) (am8 q z7) (auL q z7) (fB4 q prices) (el7 q prices) (el9 q prices) (bP4 q band) (cd0 q band) (cxt q prices) (fF1 q prices) (aWq q band) (b97 q band) (cdX q band) (aAY q band) (dE9 q prices) (af5 q z7) (ezS q prices) (Sm q b.lG) (umJ q ln) (HA q r.tn) (u0O q band) (aBT q band) (Ss q b.n0) (dEi q prices) (fxe q band) (aiR q bad3) (anP q (by dsimp only[q];linarith only[bad4,hHeavy])) (ain q bad6) (aiI q bad7) a17 a28 y5 w8 y7 w3 w7 w2 j1 j8 z9 y1 L5 L6 H9 z6 h6 (ues q kO neg) y2 z0 z5 y6 z2 z3 z1 h8 h9 S4 G2 G4 S7 X4
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a17:=aek q z7
   have a19:=Sx q gate.short41b
   have y5:=TZ q b.kJ
   have w8:=ue8 q r.r3
   have y7:=TC q b.kM
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have j1:=umS q jS
   have h0:=uoQ q mn
   have j8:=uft q boost0
   have z9:=QY q band.cc
   have y1:=Tq q r.dn
   have J7:=ulq q jt
   have y3:=udy q r.un
   have L7:=uiE q gn
   have z6:=RL q band.cap
   have h6:=uge q lm
   have y2:=TM q b.p9
   have z0:=OS q b.lH
   have z5:=UK q b.p8
   have y6:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have h4:=cxt q prices
   have S4:=fr0 q prices
   have L3:=uAwr q prices
   have S7:=fsH q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lIs (z:=q) (awn q H1) (QY q band.cc) (ujr q L1) (duZ q prices) (ug5 q rfl) w8 (ufd q r.ha) (ufe q r.sn) (Ot q b.n3) (h5 q fit.range) a17 a19 y5 y7 w3 w7 w2 j1 h0 (ugM q jR) j8 y1 J7 y3 L7 z6 h6 (uer q kO pos) y2 z0 z5 y6 y4 h4 S4 L3 S7
   ·exact lIt (z:=q) (awn q H1) (ujr q L1) (duZ q prices) (ug5 q rfl) (ufd q r.ha) (ufe q r.sn) (Ot q b.n3) (h5 q fit.range) a17 a19 y5 w8 w3 w7 w2 (ugM q jR) j8 z9 y1 J7 y3 L7 z6 h6 (ues q kO neg) y2 z0 z5 y6 z2 y4 h4 S4 L3 S7
theorem jUO {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have y5:=TZ q b.kJ
 have y7:=TC q b.kM
 have J6:=Vj q b.p12
 have y8:=ueo q b.p11
 have X1:=uwd q b.r2
 have y9:=Sm q b.lG
 have j7:=up9 q jS
 have S9:=uuD q mn
 have z8:=VJ q b.r0
 have D0:=uoP q b.r1
 have H5:=uiz q b.r3
 have K7:=jmA q (by simpa only [q,y0] using spprices)
 have z9:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have z4:=HA q (le_refl 0)
 have y3:=udy q (le_refl 0)
 have z6:=RL q band.cap
 have y2:=TM q b.p9
 have z0:=OS q b.lH
 have z5:=UK q b.p8
 have G7:=ujf q b.mI
 have h7:=uhS q b.mI
 have y6:=QG q band.xx
 have z2:=Ql q b.kU
 have j2:=Np q b.hz
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z1:=Ot q b.n3
 have H7:=dsg q (by simpa only [q,y0] using prices)
 have p3:=ee1 q (by simpa only [q,y0] using prices)
 have H0:=ee2 q (by simpa only [q,y0] using prices)
 have j0:=drX q (by simpa only [q,y0] using prices)
 have Q4:=uqG q geo.tr.1
 have H4:=uyi q band
 have D2:=aYQ q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIu (z:=q) (⟨⟨elW q (by simpa only [q,y0] using prices),⟨proofY19 q b.tight42,proofY48 q gate.bOo⟩⟩,alh q band⟩) (Vj q b.p12) (uuD q mn) (VJ q b.r0) (uoP q b.r1) (elV q (by simpa only [q,y0] using prices)) (OS q b.lH) (ujf q b.mI) (uqG q geo.tr.1) (dDg q band) (aLv q band) D2 a8 a19 y5 y7 y8 y9 j7 (ugS q jR) z9 y1 z4 y3 z6 (uer q kO pos) y2 (EH q pos) z5 y6 y4 z1 H7 p3 H0 j0 H4
  ·exact lIv (z:=q) (up9 q jS) (elW q (by simpa only [q,y0] using prices)) (aIJ q band) j2 (NT q gate.nqFour76) (alh q band) D2 a8 a19 y5 y7 y8 y9 z8 (ugS q jR) z9 y1 z4 y3 z6 (ues q kO neg) y2 z0 y6 z2 y4 z1 H7 p3 H0 j0 H4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIw (z:=q) (⟨fIU q gate.apT,proofY185 q (by dsimp only[q];linarith only[pos])⟩) (VJ q b.r0) (adB q gate.short63) (OS q b.lH) (Ql q b.kU) (uyi q band) a9 a20 y5 y7 y8 y9 j7 (uf9 q jR) z9 y1 z4 y3 z6 (uer q kO pos) y2 z5 y6 y4 z3 p3 j0
  ·exact lIx (z:=q) (adB q gate.short63) j2 (ad7 q gate.cross22) (alh q band) a9 a20 y5 y7 y8 y9 z8 (uf9 q jR) z9 y1 z4 y3 z6 (ues q kO neg) y2 z0 y6 z2 y4 z3 p3 j0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIy (z:=q) a13 (ahs q jR) y5 y7 y8 y9 j7 z9 y1 z4 y3 z6 (uer q kO pos) y2 z5 y6 y4 z3 z1 p3 j0
  ·exact lIz (z:=q) a13 (ahs q jR) y5 y7 y8 y9 z8 z9 y1 z4 y3 z6 (ues q kO neg) y2 z0 y6 z2 y4 z3 z1 p3 j0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIA (z:=q) (⟨⟨elW q (by simpa only [q,y0] using prices),⟨proofY19 q b.tight42,proofY48 q gate.bOo⟩⟩,⟨aLv q band,alh q band⟩⟩) (elV q (by simpa only [q,y0] using prices)) a8 a19 y5 y7 y8 y9 j7 (ugA q jR) z9 y1 z4 y3 z6 (uer q kO pos) y2 (EH q pos) z5 y6 y4 z1 H7 p3 H0 j0 H4
  ·exact lIB (z:=q) (⟨elW q (by simpa only [q,y0] using prices),aLv q band⟩) j2 (NT q gate.nqFour76) (alh q band) a8 a19 y5 y7 y8 y9 z8 (ugA q jR) z9 y1 z4 y3 z6 (ues q kO neg) y2 z0 y6 z2 y4 z1 H7 p3 H0 j0 H4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIC (z:=q) (⟨⟨⟨⟨z8,abq q gate.crossRear9⟩,⟨a19,⟨elV q (by simpa only [q,y0] using prices),z0⟩⟩⟩,⟨⟨cs8 q gate.aLp,ee2 q (by simpa only [q,y0] using prices)⟩,⟨ad7 q gate.cross22,⟨proofY185 q (by dsimp only[q];linarith only[pos]),proofY19 q b.tight42⟩⟩⟩⟩,alh q band⟩) a9 (Lc q gate.crossFour73) y5 y7 y8 y9 j7 (ugL q jR) z9 y1 z4 y3 z6 (uer q kO pos) y2 z5 y6 y4 z3 p3 j0
  ·exact lID (z:=q) (⟨⟨⟨abq q gate.crossRear9,⟨a19,elV q (by simpa only [q,y0] using prices)⟩⟩,⟨⟨cs8 q gate.aLp,ee2 q (by simpa only [q,y0] using prices)⟩,⟨ad7 q gate.cross22,proofY19 q b.tight42⟩⟩⟩,alh q band⟩) a9 (Lc q gate.crossFour73) y5 y7 y8 y9 z8 (ugL q jR) z9 y1 z4 y3 z6 (ues q kO neg) y2 z0 y6 z2 y4 z3 p3 j0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIE (z:=q) a13 y5 y7 y8 y9 j7 (ugK q jR) z9 y1 z4 y3 z6 (uer q kO pos) y2 z5 y6 y4 z3 z1 p3 j0
  ·exact lIF (z:=q) a13 y5 y7 y8 y9 z8 (ugK q jR) z9 y1 z4 y3 z6 (ues q kO neg) y2 z0 y6 z2 y4 z3 z1 p3 j0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIG (z:=q) a12 a13 y5 y7 y8 y9 j7 (ugJ q jR) z9 y1 z4 y3 z6 (uer q kO pos) y2 z5 y6 y4 z1 p3 j0
  ·exact lIH (z:=q) a12 a13 y5 y7 y8 y9 z8 (ugJ q jR) z9 y1 z4 y3 z6 (ues q kO neg) y2 z0 y6 z2 y4 z1 p3 j0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lII (z:=q) (⟨⟨⟨VB q b.lH,⟨z5,payRN14h16P q (by simpa only [q,y0] using prices)⟩⟩,⟨proofY105 q (by first|rfl|norm_num[q]),⟨proofY19 q b.tight42,proofY48 q gate.bOo⟩⟩⟩,alh q band⟩) (uuD q mn) (elV q (by simpa only [q,y0] using prices)) (elW q (by simpa only [q,y0] using prices)) (drX q (by simpa only [q,y0] using prices)) (aLv q band) j2 (aIJ q band) a8 a19 y5 y7 J6 y8 y9 j7 z8 D0 (ugC q jR) z9 y1 z4 y3 z6 (uer q kO pos) y2 (EH q pos) z0 G7 y6 y4 z1 H7 p3 H0 D2 H4 Q4
  ·exact lIJ (z:=q) (⟨payRN14h16P q (by simpa only [q,y0] using prices),⟨proofY105 q (by first|rfl|norm_num[q]),proofY48 q gate.bOo⟩⟩) (elW q (by simpa only [q,y0] using prices)) (aLv q band) j0 (NT q gate.nqFour76) (alh q band) j2 (aIJ q band) a8 a19 y5 y7 y8 y9 j7 z8 (ugC q jR) z9 y1 z4 y3 z6 (ues q kO neg) y2 z0 y6 z2 y4 z1 H7 p3 H0 D2 H4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIK (z:=q) (aba q gate.crossFour68) H0 (Lc q gate.crossFour73) a12 y8 y9 j7 S9 z8 (ugE q jR) y1 z4 y3 z6 (uer q kO pos) y2 (EH q pos) z0 y6 y4 H7 p3 j0
  ·exact lIL (z:=q) (aba q gate.crossFour68) H0 (Lc q gate.crossFour73) a12 y8 y9 j7 z8 H5 (ugE q jR) z9 y1 z4 y3 z6 (ues q kO neg) y2 z0 h7 y6 y4 H7 p3 j0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIM (z:=q) z9 z6 y2 z5 (by change ((-320796000)+(1000*q.x1+(2600*q.x4+(1300*q.x5+(-1197)*q.x6))))<=0;dsimp only [q];linarith only [b.short39]) (by change ((-295460000000)+(1000000*q.x1+((-78860)*q.x27+(2409906*q.x4+(1204858*q.x5+(-1123419)*q.x6)))))<0;dsimp only [q];linarith only [gate.cross13]) j2 H0 (alh q band) a8 a19 y5 y7 y8 y9 j7 S9 z8 (ugB q jR) y1 z4 y3 (uer q kO pos) (EH q pos) z0 y6 y4 z1 H7 p3 j0
  ·exact lIN (z:=q) y5 y7 y9 z8 z9 z6 y2 z2 H0 (by change ((-320796000)+(1000*q.x1+(2600*q.x4+(1300*q.x5+(-1197)*q.x6))))<=0;dsimp only [q];linarith only [b.short39]) (by change ((-295460000000)+(1000000*q.x1+((-78860)*q.x27+(2409906*q.x4+(1204858*q.x5+(-1123419)*q.x6)))))<0;dsimp only [q];linarith only [gate.cross13]) (alh q band) a8 a19 y8 X1 j7 S9 D0 H5 (ugB q jR) y1 z4 y3 (ues q kO neg) z0 h7 y6 j2 y4 z1 H7 p3 j0
 ·by_contra! jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have w4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have w4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIO (z:=q) (⟨⟨⟨elV q (by simpa only [q,y0] using prices),⟨elW q (by simpa only [q,y0] using prices),fIU q gate.apT⟩⟩,⟨⟨ee2 q (by simpa only [q,y0] using prices),proofY19 q b.tight42⟩,⟨proofY48 q gate.bOo,proofY52 q gate.aM3⟩⟩⟩,⟨b0e q band,alh q band⟩⟩) (aba q gate.crossFour68) (Lc q gate.crossFour73) (aSq q band) j2 (azd q j6) (NT q gate.nqFour76) a19 H7 p3 a8 j7 H4 a9 a20 y5 y7 y8 y9 (amY q b.n3 w4) (ajp q b.n3 j6) K7 z9 y1 z4 y3 z6 (uer q kO pos) y2 (EH q pos) z5 y6 y4 z3 j0
  ·exact lIP (z:=q) (⟨fIU q gate.apT,⟨cbG q gate.aBO,payRN24h16P q (by simpa only [q,y0] using prices)⟩⟩) (aba q gate.crossFour68) (u1h q b.cor) H0 (alh q band) j2 (azd q j6) (NT q gate.nqFour76) y9 a19 H7 p3 a8 H4 a9 a20 y5 y7 y8 z8 (amY q b.n3 w4) (ajp q b.n3 j6) K7 z9 y1 z4 y3 z6 (ues q kO neg) y2 z0 z5 y6 z2 y4 z3 j0
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIQ (z:=q) a8 a13 H5 h7 z3 H0 (aSq q band) a12 y5 y7 y8 y9 j7 S9 z8 (umf q badR) (ugj q badL) y1 z4 y3 z6 (uer q kO pos) y2 z0 y6 y4 z1 p3 j0
  ·exact lIR (z:=q) a8 a13 y5 y7 z9 z2 z3 H0 (aSq q band) a12 y8 y9 j7 S9 z8 H5 (umf q badR) (ugj q badL) y1 z4 y3 z6 (ues q kO neg) y2 z0 h7 y6 y4 z1 p3 j0
theorem i9Y {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have L1:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=afA q gate.cross15
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a43:=aAf q fit.aoy
 have y5:=TZ q b.kJ
 have w8:=ue8 q r.r3
 have y7:=TC q b.kM
 have w3:=ud8 q r.r0
 have w7:=uen q r.r4
 have y8:=ueo q b.p11
 have y9:=Sm q b.lG
 have j7:=up9 q jS
 have S9:=uuD q mn
 have w2:=ueE q r.r6
 have S2:=unh q r.bn
 have z9:=QY q band.cc
 have y1:=Tq q r.dn
 have h3:=ujr q L1
 have z4:=HA q r.tn
 have H8:=ugu q r.ht
 have y3:=udy q r.un
 have H6:=ujs q r.ixn
 have H2:=ufd q r.ha
 have z6:=RL q band.cap
 have H3:=ufe q r.sn
 have y2:=TM q b.p9
 have z0:=OS q b.lH
 have z5:=UK q b.p8
 have y6:=QG q band.xx
 have z2:=Ql q b.kU
 have j9:=ug5 q rfl
 have j2:=Np q b.hz
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z1:=Ot q b.n3
 have H7:=dsg q prices
 have G1:=hLU q prices
 have G3:=hLZ q prices
 have p3:=ee1 q prices
 have H0:=ee2 q prices
 have G6:=fxv q prices
 have j0:=drX q prices
 have H4:=uyi q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIS (z:=q) (Lc q gate.crossFour73) y5 w8 w3 w7 j7 w2 (ahl q mv.dn mv.tn (w1 mv.dn jR)) z9 y1 H8 y3 H2 z6 H3 (uer q kO pos) y2 z0 y6 y4 z3 z1 p3 j0
  ·exact lIT (z:=q) (Lc q gate.crossFour73) y5 w8 w3 w7 w2 (ahl q mv.dn mv.tn (w1 mv.dn jR)) z9 y1 H8 y3 H2 z6 H3 (ues q kO neg) y2 z0 y6 z2 y4 z3 z1 p3 j0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIU (z:=q) z4 p3 a8 a19 y5 y7 y8 y9 j7 (ugb q jR) z9 y1 h3 y3 z6 (uer q kO pos) y2 z5 y6 j9 z3 z1 H7 j0
  ·exact lIV (z:=q) (VJ q b.r0) (u1h q b.cor) z4 p3 a8 a19 y5 y7 y8 y9 w2 (ugb q jR) z9 y1 h3 y3 H6 z6 (ues q kO neg) y2 z0 y6 z2 j9 z3 z1 H7 j0
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lIW (z:=q) (⟨⟨⟨y4,⟨irj q gate.bhL,irk q gate.bOo⟩⟩,⟨⟨cbG q gate.aBO,irl q gate.a2c⟩,⟨ad7 q gate.cross22,proofY66 q fit.volume⟩⟩⟩,⟨aLv q band,b0e q band⟩⟩) (aba q gate.crossFour68) (duN q prices) a11 (aar q gate.cross3) z3 (cwT q prices) a8 a19 a43 y5 y7 y8 y9 j7 S9 S2 z9 y1 h3 z4 y3 z6 (uer q kO pos) y2 (EH q pos) z5 y6 j9 j2 z1 H7 G1 G3 p3 H0 G6 j0 H4 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lIX (z:=q) (⟨⟨irk q gate.bOo,cbG q gate.aBO⟩,aLv q band⟩) (duN q prices) (aba q gate.crossFour68) (aAe q fit.volume) (u1h q b.cor) y4 (b0e q band) a11 (aar q gate.cross3) (VJ q b.r0) z3 (cwT q prices) a8 a19 a43 y5 y7 y8 y9 j7 w2 S2 z9 y1 h3 z4 y3 H6 z6 (ues q kO neg) y2 z0 y6 z2 j9 j2 z1 H7 G1 G3 p3 H0 G6 j0 H4 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z7
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a10:=aba q gate.crossFour68
   have a17:=aek q z7
   have y5:=TZ q b.kJ
   have y7:=TC q b.kM
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have y9:=Sm q b.lG
   have j7:=up9 q jS
   have w2:=ueE q r.r6
   have S2:=unh q r.bn
   have j8:=uft q boost0
   have z9:=QY q band.cc
   have y1:=Tq q r.dn
   have L5:=uiY q bound
   have L6:=uid q gm
   have y3:=udy q r.un
   have L7:=uiE q gn
   have H9:=ug3 q jn
   have z6:=RL q band.cap
   have h6:=uge q lm
   have y2:=TM q b.p9
   have z0:=OS q b.lH
   have z5:=UK q b.p8
   have y6:=QG q band.xx
   have y4:=Ss q b.n0
   have z1:=Ot q b.n3
   have G1:=hLU q prices
   have G3:=hLZ q prices
   have p3:=ee1 q prices
   have H0:=ee2 q prices
   have G6:=fxv q prices
   have j0:=drX q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lIY (z:=q) (⟨fIV q gate.aM3,payRN2h16P q prices⟩) (aPo q bad2) (aAe q fit.volume) (ugu q r.ht) y4 (O2 q b.n1) (af5 q z7) (anK q z7) (duN q prices) (alh q band) (ad7 q gate.cross22) (aLv q band) (aGa q bad9) (NT q gate.nqFour76) (Lc q gate.crossFour73) (aeZ q gate.crossPlus73) (cwT q prices) (ueo q b.p11) y9 (Sx q gate.short41b) z9 (ujr q L1) (ug5 q rfl) (afA q gate.cross15) (dsg q prices) p3 j0 (J8 q fit.low) (uid q gm) (ara q bad5) (ue8 q r.r3) (uuD q (by have v75:=band.mn;norm_num at v75;exact v75)) L5 (HA q r.tn) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (f5d q prices) (f5e q prices) (cdW q band) (aLU q bad0) a10 a17 y5 y7 w3 w7 j7 w2 S2 j8 y1 y3 L7 H9 z6 h6 (uer q kO pos) y2 (EH q pos) z0 z5 y6 z1 G1 G3 H0 G6
   ·exact lIZ (z:=q) (⟨fIV q gate.aM3,payRN2h16P q prices⟩) (aAe q fit.volume) (u1h q b.cor) (ugu q r.ht) (umJ q ln) H0 (duN q prices) (alh q band) (ad7 q gate.cross22) (aLv q band) (af5 q z7) (aGa q bad9) (NT q gate.nqFour76) (ueo q b.p11) (VJ q b.r0) (Np q b.hz) (aSq q band) (Lc q gate.crossFour73) (aeZ q gate.crossPlus73) (cwT q prices) (HA q r.tn) (ue8 q r.r3) w7 (Sx q gate.short41b) (ujr q L1) y3 (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (Ql q b.kU) (ug5 q rfl) (afA q gate.cross15) (dsg q prices) (h5 q fit.range) S2 (O2 q b.n1) (uge q lm) (ara q bad5) j7 (f5d q prices) (f5e q prices) (cdW q band) (aPo q bad2) (aLU q bad0) a10 a17 y5 y7 w3 y9 w2 j8 z9 y1 L5 L6 H9 z6 (ues q kO neg) y2 z0 z5 y6 y4 z1 G1 G3 p3 G6 j0
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have L1:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a8:=afA q gate.cross15
   have a17:=aek q z7
   have a19:=Sx q gate.short41b
   have a43:=aAf q fit.aoy
   have y5:=TZ q b.kJ
   have y7:=TC q b.kM
   have w3:=ud8 q r.r0
   have y8:=ueo q b.p11
   have y9:=Sm q b.lG
   have j7:=up9 q jS
   have w2:=ueE q r.r6
   have S2:=unh q r.bn
   have j8:=uft q boost0
   have z9:=QY q band.cc
   have y1:=Tq q r.dn
   have h3:=ujr q L1
   have z4:=HA q r.tn
   have J7:=ulq q jt
   have y3:=udy q r.un
   have L7:=uiE q gn
   have H6:=ujs q r.ixn
   have z6:=RL q band.cap
   have h6:=uge q lm
   have y2:=TM q b.p9
   have z0:=OS q b.lH
   have z5:=UK q b.p8
   have y6:=QG q band.xx
   have z2:=Ql q b.kU
   have j9:=ug5 q rfl
   have z1:=Ot q b.n3
   have H7:=dsg q prices
   have p3:=ee1 q prices
   have H0:=ee2 q prices
   have j0:=drX q prices
   have H4:=uyi q band
   have Q8:=hKx q band
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lI0 (z:=q) (aeZ q gate.crossPlus73) (aba q gate.crossFour68) (adB q gate.short63) (btx q fit.size) (aAe q fit.volume) (Ss q b.n0) (anK q z7) (alh q band) (aLv q band) (uiz q b.r3) (uhS q b.mI) (ug3 q jn) (Np q b.hz) (fxv q prices) (aIJ q band) (cwT q prices) (NT q gate.nqFour76) (aYQ q band) a8 a17 a19 a43 y5 y7 w3 y8 y9 j7 w2 (ugM q jR) S2 j8 z9 y1 h3 z4 J7 y3 L7 z6 h6 (uer q kO pos) y2 (EH q pos) z0 z5 y6 j9 z1 H7 p3 H0 j0 Q8
   ·exact lH1 (z:=q) (aeZ q gate.crossPlus73) (aba q gate.crossFour68) (ajC q gate.wr72) (aAe q fit.volume) (VJ q b.r0) (Ss q b.n0) (alh q band) (aLv q band) (Np q b.hz) (aIJ q band) (cwT q prices) (NT q gate.nqFour76) (aYQ q band) a8 a17 a19 a43 y5 y7 w3 y8 y9 j7 w2 (ugM q jR) S2 j8 z9 y1 h3 z4 J7 y3 L7 H6 z6 h6 (ues q kO neg) y2 z0 z5 y6 z2 j9 z1 H7 p3 H0 j0 H4
theorem mJ6 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine2048:=band.fine2048 (by decide)
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a31:=aA1 q fine2048
 have y5:=TZ q b.kJ
 have y7:=TC q b.kM
 have y8:=ueo q b.p11
 have y9:=Sm q b.lG
 have z8:=VJ q b.r0
 have H5:=uiz q b.r3
 have p2:=um5 q jS
 have p7:=unN q mn
 have G0:=ury q ri
 have z9:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have z4:=HA q (le_refl 0)
 have w0:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have y2:=TM q b.p9
 have z0:=OS q b.lH
 have z5:=UK q b.p8
 have h7:=uhS q b.mI
 have y6:=QG q band.xx
 have z2:=Ql q b.kU
 have j2:=Np q b.hz
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z1:=Ot q b.n3
 have J0:=fxi q (by simpa only [q,y0] using prices)
 have J5:=hVN q (by simpa only [q,y0] using prices)
 have p5:=ee8 q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBb (z:=q) a19 a31 y5 y7 y8 p2 p7 (ugS q jR) y1 z4 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z1 p5
  ·exact lBc (z:=q) a19 a31 y5 y7 y8 y9 z8 p2 p7 (ugS q jR) y1 z4 y3 (ues q kO neg) y2 z0 y6 z2 y4 z1 p5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBd (z:=q) (HA q (le_refl 0)) (Np q b.hz) (byp q (by simpa only [q,y0] using prices)) a20 a31 y5 y7 y8 p2 p7 (uf9 q jR) y1 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z3 J0 p5
  ·exact lBe (z:=q) (HA q (le_refl 0)) (Np q b.hz) (byp q (by simpa only [q,y0] using prices)) a18 w0 a20 a31 y5 y7 y8 y9 z8 p2 p7 (uf9 q jR) y1 y3 (ues q kO neg) y2 z0 y6 z2 y4 z3 J0 p5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBf (z:=q) a13 a31 (ahs q jR) y5 y7 y8 p2 p7 y1 w0 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z1 J5 p5
  ·exact lBg (z:=q) a13 a31 (ahs q jR) y5 y7 y8 y9 z8 p2 p7 y1 w0 y3 (ues q kO neg) y2 z0 y6 z2 y4 z1 J5 p5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBi (z:=q) (ajC q gate.wr72) (HA q (le_refl 0)) (Np q b.hz) (byp q (by simpa only [q,y0] using prices)) a18 a31 y5 y7 y8 p2 p7 (ugA q jR) y1 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z3 J0 p5
  ·exact lBj (z:=q) (ajC q gate.wr72) (HA q (le_refl 0)) (Np q b.hz) (byp q (by simpa only [q,y0] using prices)) a18 a31 y5 y7 y8 y9 z8 p2 p7 (ugA q jR) y1 y3 (ues q kO neg) y2 z0 y6 z2 y4 z3 J0 p5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBk (z:=q) (aar q gate.cross3) (Sm q b.lG) (HA q (le_refl 0)) (byp q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) J5 (abq q gate.crossRear9) (Lc q gate.crossFour73) a13 a31 y5 y7 y8 p2 p7 (ugL q jR) y1 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z3 J0 p5
  ·exact lBl (z:=q) (HA q (le_refl 0)) (byp q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (u2A q geo.tr.1) (bxK q geo.tr.2) J5 (abq q gate.crossRear9) w0 (aar q gate.cross3) (Lc q gate.crossFour73) a13 a31 y5 y7 y8 y9 z8 p2 p7 (ugL q jR) y1 y3 (ues q kO neg) y2 z0 y6 z2 y4 z3 J0 p5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBm (z:=q) a13 a31 y5 y7 y8 p2 p7 (ugK q jR) y1 w0 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z1 J5 p5
  ·exact lBn (z:=q) a13 a31 y5 y7 y8 y9 z8 p2 p7 (ugK q jR) y1 w0 y3 (ues q kO neg) y2 z0 y6 z2 y4 z1 J5 p5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBo (z:=q) a13 a31 y5 y7 y8 p2 p7 (ugJ q jR) y1 w0 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z1 J5 p5
  ·exact lBp (z:=q) a13 a31 y5 y7 y8 y9 z8 p2 p7 (ugJ q jR) y1 w0 y3 (ues q kO neg) y2 z0 y6 z2 y4 z1 J5 p5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBq (z:=q) (⟨⟨⟨⟨Vj q b.p12,y9⟩,⟨a19,VB q b.lH⟩⟩,⟨⟨ujf q b.mI,j2⟩,⟨byp q (by simpa only [q,y0] using prices),fIU q gate.apT⟩⟩⟩,(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩)⟩) a20 a31 y5 y7 y8 p2 p7 (ugC q jR) y1 z4 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 p5
  ·exact lBr (z:=q) (⟨⟨⟨⟨⟨H5,a19⟩,⟨z9,w0⟩⟩,⟨⟨h7,j2⟩,⟨z1,⟨byp q (by simpa only [q,y0] using prices),payVX81P q (by simpa only [q,y0] using prices)⟩⟩⟩⟩,bib q band⟩,⟨(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩),⟨(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩),(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81)⟩⟩⟩) a20 a31 y5 y7 y8 y9 z8 p2 p7 (ugC q jR) y1 z4 y3 (ues q kO neg) y2 z0 y6 z2 y4 p5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBt (z:=q) a13 a31 y8 y9 z8 p2 p7 (ugE q jR) G0 y1 y3 (uer q kO pos) y2 (EH q pos) z0 y6 z2 y4 z3 J5 p5
  ·exact lBu (z:=q) a13 a31 y8 y9 z8 H5 p2 p7 (ugE q jR) G0 y1 y3 (ues q kO neg) y2 z0 h7 y6 z2 y4 z3 J5 p5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEl (z:=q) (HA q (le_refl 0)) a10 a19 a31 y8 y9 z8 p2 p7 (ugB q jR) y1 y3 (uer q kO pos) (EH q pos) z0 y6 j2 y4 z3 z1 J0 p5
  ·exact lEm (z:=q) (Ql q b.kU) (hVN q (by simpa only [q,y0] using prices)) a10 a19 a31 y9 H5 p2 (ugB q jR) G0 z9 y1 y3 (ues q kO neg) z0 h7 y6 j2 y4 z3 z1 J0 p5
 ·by_contra! jR
  have w4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBv (z:=q) (amy q w4) (NT q gate.nqFour76) a18 (amz q j5) (f5B q (by simpa only [q,mul_zero,add_zero] using spprices)) (usA q geo.tr.2) (u2A q geo.tr.1) (Vj q b.p12) y9 j2 (aeZ q gate.crossPlus73) (ujf q b.mI) (VB q b.lH) (acQ q geo.tr.1) z4 p5 (bib q band) a20 a31 y5 y7 y8 p2 p7 (ajp q b.n3 j6) y1 w0 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z3 J0
  ·exact lBw (z:=q) (HA q (le_refl 0)) (amy q w4) (amz q j5) z9 p5 (amY q b.n3 w4) (f5B q (by simpa only [q,y0] using spprices)) a20 a31 y5 y7 y8 y9 p2 p7 (ajp q b.n3 j6) y1 w0 y3 (ues q kO neg) y2 z5 y6 z2 y4 z3 J0
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBx (z:=q) (Nb q gate.crossEven73x77) (ui6 q ht) a13 a31 y8 y9 p2 p7 (ugj q badL) y1 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z3 z1 J5 p5
  ·exact lBy (z:=q) w0 (Nb q gate.crossEven73x77) a13 a31 y9 H5 p2 p7 (umf q badR) (ugj q badL) y1 y3 (ues q kO neg) y2 z0 h7 y6 z2 y4 z3 z1 J5 p5
theorem l4q {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine2048:=band.fine2048 (by decide)
 have L1:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a31:=aA1 q fine2048
 have y5:=TZ q b.kJ
 have w8:=ue8 q r.r3
 have y7:=TC q b.kM
 have w3:=ud8 q r.r0
 have w7:=uen q r.r4
 have y8:=ueo q b.p11
 have y9:=Sm q b.lG
 have w2:=ueE q r.r6
 have p2:=um5 q jS
 have p7:=unN q mn
 have y1:=Tq q r.dn
 have h3:=ujr q L1
 have z4:=HA q r.tn
 have H8:=ugu q r.ht
 have y3:=udy q r.un
 have H6:=ujs q r.ixn
 have H2:=ufd q r.ha
 have H3:=ufe q r.sn
 have y2:=TM q b.p9
 have z0:=OS q b.lH
 have z5:=UK q b.p8
 have y6:=QG q band.xx
 have z2:=Ql q b.kU
 have j9:=ug5 q rfl
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z1:=Ot q b.n3
 have J0:=fxi q prices
 have G5:=hLN q prices
 have S8:=fsO q prices
 have p5:=ee8 q prices
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lH2 (z:=q) (ana q mv.dn mv.tn (w1 mv.dn jR)) (uz4 q r.r5) y9 H2 H3 (VB q b.lH) (ujf q b.mI) (acQ q geo.tr.1) (Lc q gate.crossFour73) a31 y5 w8 w3 w7 p2 p7 (ahl q mv.dn mv.tn (w1 mv.dn jR)) y1 H8 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z3 z1 p5
  ·exact lH3 (z:=q) (⟨Np q b.hz,⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (w1 mv.dn jR)) (NT q gate.nqFour76) (QY q band.cc) (bib q band) (Lc q gate.crossFour73) a31 y5 w8 w3 w7 w2 p2 p7 (ahl q mv.dn mv.tn (w1 mv.dn jR)) y1 H8 y3 H2 H3 (ues q kO neg) y2 z0 y6 z2 y4 z3 z1 p5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lH4 (z:=q) a19 a31 y5 y7 y8 y9 p2 p7 (ugb q jR) y1 h3 z4 (uer q kO pos) y2 z5 y6 z2 j9 z3 z1 p5
  ·exact lH5 (z:=q) a19 a31 y5 y7 y8 y9 w2 p2 p7 (ugb q jR) y1 h3 z4 H6 (ues q kO neg) y2 z0 y6 z2 j9 z3 z1 p5
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lH6 (z:=q) (Vj q b.p12) (Sm q b.lG) (ugu q r.ht) (VB q b.lH) (ujf q b.mI) (crA q prices) (byp q prices) (uqG q geo.tr.1) a31 y5 y7 y8 p2 p7 y1 h3 z4 y3 (uer q kO pos) y2 (EH q pos) z5 y6 z2 j9 y4 z3 z1 J0 G5 S8 p5 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lH7 (z:=q) (ujr q L1) (ugu q r.ht) (ug5 q rfl) (crA q prices) (byp q prices) a31 y5 y7 y8 y9 w2 p2 p7 y1 z4 y3 H6 (ues q kO neg) y2 z0 y6 z2 y4 z3 z1 J0 G5 S8 p5 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z7
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine2048:=band.fine2048 (by decide)
   have a17:=aek q z7
   have a31:=aA1 q fine2048
   have y5:=TZ q b.kJ
   have w8:=ue8 q r.r3
   have y7:=TC q b.kM
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have p2:=um5 q jS
   have p7:=unN q mn
   have j8:=uft q boost0
   have y1:=Tq q r.dn
   have L5:=uiY q bound
   have L6:=uid q gm
   have H9:=ug3 q jn
   have h6:=uge q lm
   have y2:=TM q b.p9
   have z0:=OS q b.lH
   have z5:=UK q b.p8
   have y6:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have z3:=O2 q b.n1
   have G5:=hLN q prices
   have S8:=fsO q prices
   have p5:=ee8 q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lH8 (z:=q) (⟨⟨az4 q z7,anP q bad4⟩,⟨ugu q r.ht,⟨byp q prices,avc q z7⟩⟩⟩) (crA q prices) (urv q r.r2) (uz4 q r.r5) (Vj q b.p12) (Sm q b.lG) (ufd q r.ha) (ufe q r.sn) (VB q b.lH) (ujf q b.mI) (u2A q geo.tr.1) (ain q bad6) a17 a31 y5 w8 y7 w3 p2 p7 j8 y1 L5 L6 H9 h6 (uer q kO pos) y2 (EH q pos) z5 y6 z2 y4 z3 G5 S8 p5
   ·exact lH9 (z:=q) (⟨⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,proofK31H31X0 q jn z7⟩,⟨ufd q r.ha,⟨umJ q ln,ufe q r.sn⟩⟩⟩) (ugu q r.ht) (crA q prices) (byp q prices) (aSR q z7) (aM0 q z7) (anP q bad4) (fxi q prices) (igi q spprices) (aiI q bad7) z5 (am8 q z7) (auL q z7) (ain q bad6) a17 a31 y5 w8 y7 w3 w7 w2 p2 p7 j8 y1 L5 L6 H9 h6 (ues q kO neg) y2 z0 y6 z2 y4 z3 G5 S8 p5
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine2048:=band.fine2048 (by decide)
   have a17:=aek q z7
   have a19:=Sx q gate.short41b
   have a20:=ajC q gate.wr72
   have a31:=aA1 q fine2048
   have a43:=aAf q fit.aoy
   have y5:=TZ q b.kJ
   have w8:=ue8 q r.r3
   have y7:=TC q b.kM
   have w3:=ud8 q r.r0
   have w7:=uen q r.r4
   have w2:=ueE q r.r6
   have p2:=um5 q jS
   have p7:=unN q mn
   have j8:=uft q boost0
   have y1:=Tq q r.dn
   have J7:=ulq q jt
   have y3:=udy q r.un
   have L7:=uiE q gn
   have H2:=ufd q r.ha
   have h6:=uge q lm
   have H3:=ufe q r.sn
   have y2:=TM q b.p9
   have z0:=OS q b.lH
   have y6:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have S8:=fsO q prices
   have p5:=ee8 q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lIa (z:=q) (ugu q r.ht) (crA q prices) (byp q prices) a17 a19 a31 a43 y5 w8 y7 w7 p2 p7 (ugM q jR) j8 y1 J7 y3 L7 h6 (uer q kO pos) y2 (EH q pos) y6 z2 y4 S8 p5
   ·exact lJb (z:=q) (Sx q gate.short41b) (ugu q r.ht) (crA q prices) (byp q prices) a17 a20 a31 a43 y5 w8 w3 w7 w2 p2 p7 (ugM q jR) j8 y1 J7 y3 L7 H2 h6 H3 (ues q kO neg) y2 z0 y6 z2 y4 S8 p5
end ProximityPrize.SubmissionBinaryLower.ucl
