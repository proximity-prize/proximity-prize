import ProximityPrize.SubmissionBinaryLower.Pay81
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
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
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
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
open jZ jZ.jY BetaKernel.Table oG.Frame
set_option maxRecDepth 16000
private theorem j2 {x t a i:ℚ} (h:0<=x) (g:1640000<139*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 2200000
private theorem j1 (q:iW) (h:q.x1+3*(q.x4+q.x5)<=348200):akG q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem H6 (q:iW) (h:q.x4+q.x5<=20272):aE8 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem p1 (q:iW) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):alM q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:jA) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem mI7 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 256 d->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 256 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 256 d C S74->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 256 d C->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine256:=band.fine256 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have p6:=aeP.1.2
 norm_num at p6
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a29:=aAd q fine256
 have y6:=TZ q b.kJ
 have y8:=TC q b.kM
 have j7:=Vj q b.p12
 have z2:=ueo q b.p11
 have y9:=Sm q b.lG
 have w2:=VJ q b.r0
 have L2:=uiz q b.r3
 have w4:=um2 q jS
 have w5:=upi q mn
 have S5:=ury q ri
 have w8:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have w3:=HA q (le_refl 0)
 have w1:=ui6 q ht
 have y7:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j5:=VB q b.lH
 have z5:=UK q b.p8
 have L5:=ujf q b.mI
 have L1:=uhS q b.mI
 have z7:=QG q band.xx
 have w6:=Ql q b.kU
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z4:=Ot q b.n3
 have h0:=aUX q (by simpa only [q,y0] using prices)
 have h3:=a2w q (by simpa only [q,y0] using prices)
 have C6:=f9B q (by simpa only [q,y0] using prices)
 have C9:=i8U q (by simpa only [q,y0] using spduo)
 have H9:=cM7 q (by simpa only [q,y0] using prices)
 have J5:=aCp q (by simpa only [q,y0] using prices)
 have J8:=eev q (by simpa only [q,y0] using prices)
 have p4:=bre q (by simpa only [q,y0] using prices)
 have J4:=uqG q geo.tr.1
 have H3:=aYN q band
 have H7:=uvs q geo.tr.1
 have h9:=u0M q geo.tr.2
 have H0:=frt q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwA (z:=q) (aSC q (by simpa only [q,y0] using prices)) (ui6 q ht) a19 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (ugS q jR) y3 y7 z1 y2 z5 z7 y4 z4 C6 J5
  ·exact lwB (z:=q) (aSC q (by simpa only [q,y0] using prices)) (ui6 q ht) a19 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugS q jR) y3 y7 z1 y2 z3 z7 y4 z4 C6 J5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwD (z:=q) (⟨uwd q b.r2,ad7 q gate.cross22⟩) (uoP q b.r1) (uiz q b.r3) (aSC q (by simpa only [q,y0] using prices)) (a8w q (by simpa only [q,y0] using prices)) (avF q (by simpa only [q,y0] using prices)) (OS q b.lH) j7 w2 L5 (Np q b.hz) (NT q gate.nqFour76) (aRf q band) a18 h9 H0 (afG q geo.tr.2) a20 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (uf9 q jR) w8 y3 w3 y7 y2 (EH q pos) j5 z5 z7 w6 y4 w0 h0 h3 J8 p4 H0 H3 H7 h9
  ·exact lwE (z:=q) (aSC q (by simpa only [q,y0] using prices)) (a8w q (by simpa only [q,y0] using prices)) (avF q (by simpa only [q,y0] using prices)) (bsc q band) (ad7 q gate.cross22) (Np q b.hz) (NT q gate.nqFour76) a18 L1 L2 J4 (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (afG q geo.tr.2) (aRf q band) (cwp q band) (bic q band) a20 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (uf9 q jR) w8 y3 w3 y7 y2 z3 z7 y4 w0 h0 h3 J8 p4 H0 H3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwF (z:=q) (⟨avF q (by simpa only [q,y0] using prices),bre q (by simpa only [q,y0] using prices)⟩) w0 (aZg q (by simpa only [q,y0] using prices)) a29 w8 (bic q band) (Nb q gate.crossEven73x77) (acQ q geo.tr.1) (afG q geo.tr.2) (ced q (by simpa only [q,y0] using TF)) (ezQ q (by simpa only [q,y0] using TF)) (aar q gate.cross3) y9 w3 j5 J4 h9 (asv q gate.crossEven75) a13 (ahs q jR) y6 y8 z2 w4 w5 (ujL q y1 pos) y3 w1 y7 z1 y2 (EH q pos) z5 z7 w6 y4 z4 H9 J5
  ·exact lwG (z:=q) (⟨avF q (by simpa only [q,y0] using prices),bre q (by simpa only [q,y0] using prices)⟩) a29 (Nb q gate.crossEven73x77) (aZg q (by simpa only [q,y0] using prices)) w8 w0 (aYP q band) (aar q gate.cross3) (ced q (by simpa only [q,y0] using TF)) a13 (ahs q jR) y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) y3 w1 y7 z1 y2 z3 z7 w6 y4 z4 H9 J5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwH (z:=q) (uoP q b.r1) (a8w q (by simpa only [q,y0] using prices)) (ui6 q ht) (avF q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) j7 L5 (aSC q (by simpa only [q,y0] using prices)) h9 (ad7 q gate.cross22) w2 z3 (Np q b.hz) (NT q gate.nqFour76) (aRf q band) y9 w8 j5 h0 h3 J8 (aNp q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) (aYP q band) H3 a18 a20 a29 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugA q jR) y3 w3 y7 z1 y2 (EH q pos) z5 z7 y4 J5 p4
  ·exact lwI (z:=q) (ui6 q ht) (avF q (by simpa only [q,y0] using prices)) (aSC q (by simpa only [q,y0] using prices)) (a8w q (by simpa only [q,y0] using prices)) (ad7 q gate.cross22) (Np q b.hz) (NT q gate.nqFour76) (aRf q band) (aNp q (by simpa only [q,y0] using prices)) (aYP q band) a18 w8 h3 w6 h0 H3 a20 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugA q jR) y3 w3 y7 z1 y2 z3 z7 y4 J5 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwJ (z:=q) (aSC q (by simpa only [q,y0] using prices)) (cOi q (by simpa only [q,y0] using TF)) (avF q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) w8 w1 (EH q pos) j5 (ca8 q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) (bic q band) (bhE q gate.cross145014) H9 (cwN q (by simpa only [q,y0] using TF)) (abq q gate.crossRear9) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (aar q gate.cross3) w3 h3 h0 H0 (Lc q gate.crossFour73) a13 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (ugL q jR) y3 y7 z1 y2 z5 z7 y4 w0 J8 p4
  ·exact lwK (z:=q) (aSC q (by simpa only [q,y0] using prices)) (cOi q (by simpa only [q,y0] using TF)) (avF q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) w1 (ca8 q (by simpa only [q,y0] using prices)) H9 (cwN q (by simpa only [q,y0] using TF)) (abq q gate.crossRear9) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (aar q gate.cross3) w3 h3 h0 H0 (Lc q gate.crossFour73) a13 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugL q jR) y3 y7 z1 y2 z3 z7 y4 w0 J8 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwL (z:=q) (Vj q b.p12) (VJ q b.r0) (uoP q b.r1) (ca8 q (by simpa only [q,y0] using prices)) (avF q (by simpa only [q,y0] using prices)) (OS q b.lH) (ujf q b.mI) h0 (aZg q (by simpa only [q,y0] using prices)) (aJA q band) a29 w3 h3 p4 (Nb q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (bWA q band) (aYP q band) j5 w0 (ced q (by simpa only [q,y0] using TF)) (cwN q (by simpa only [q,y0] using TF)) (aar q gate.cross3) y9 w8 (aNp q (by simpa only [q,y0] using prices)) J4 H3 H7 h9 (asv q gate.crossEven75) a13 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugK q jR) y3 w1 y7 z1 y2 (EH q pos) z5 z7 w6 y4 z4 H9 J5
  ·exact lwM (z:=q) (ca8 q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (avF q (by simpa only [q,y0] using prices)) (aZg q (by simpa only [q,y0] using prices)) (aZw q gate.crossEven75x77) j7 L5 (Nb q gate.crossEven73x77) w8 (cwN q (by simpa only [q,y0] using TF)) h0 (aNp q (by simpa only [q,y0] using prices)) h3 a29 L1 (ced q (by simpa only [q,y0] using TF)) w0 (f6h q (by simpa only [q,y0] using TF)) j5 (aar q gate.cross3) (dEL q (by simpa only [q,y0] using TF)) J4 H3 H7 H0 (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (by have h76:=aeP.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (2560+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (2560+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (asv q gate.crossEven75) a13 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugK q jR) y3 w1 y7 z1 y2 z3 z7 w6 y4 z4 H9 J5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwO (z:=q) (⟨⟨VJ q b.r0,avF q (by simpa only [q,y0] using prices)⟩,⟨z3,bre q (by simpa only [q,y0] using prices)⟩⟩) w0 (aZg q (by simpa only [q,y0] using prices)) (aRf q band) (bic q band) (acQ q geo.tr.1) (afG q geo.tr.2) w3 (cwN q (by simpa only [q,y0] using TF)) (afG q geo.tr.2) j7 y9 j5 L5 (Nb q gate.crossEven73x77) (u2A q geo.tr.1) (aar q gate.cross3) w8 (ezQ q (by simpa only [q,y0] using TF)) (aNp q (by simpa only [q,y0] using prices)) a29 (ced q (by simpa only [q,y0] using TF)) H3 a13 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugJ q jR) y3 w1 y7 z1 y2 (EH q pos) z5 z7 w6 y4 z4 H9 J5
  ·exact lwP (z:=q) (⟨avF q (by simpa only [q,y0] using prices),bre q (by simpa only [q,y0] using prices)⟩) w0 h3 (f6h q (by simpa only [q,y0] using TF)) (aZg q (by simpa only [q,y0] using prices)) (fGm q (by simpa only [q,mul_zero,add_zero] using TF)) j7 j5 h0 (cwN q (by simpa only [q,y0] using TF)) (Nb q gate.crossEven73x77) (aUj q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (aYP q band) (blA q geo.tr.1) (aar q gate.cross3) w3 w8 (ezQ q (by simpa only [q,y0] using TF)) (aNp q (by simpa only [q,y0] using prices)) L1 (ced q (by simpa only [q,y0] using TF)) a29 J4 H3 H7 (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (asv q gate.crossEven75) a13 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugJ q jR) y3 w1 y7 z1 y2 z3 z7 w6 y4 z4 H9 J5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwQ (z:=q) (⟨⟨cOi q (by simpa only [q,y0] using TF),fIU q gate.apT⟩,⟨cbG q gate.aBO,⟨payVZ8123 q (by simpa only [q,y0] using prices),proofY48 q gate.bOo⟩⟩⟩) (a8w q (by simpa only [q,y0] using prices)) (QY q band.cc) (avF q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) (bsc q band) a18 y6 w1 (aSC q (by simpa only [q,y0] using prices)) a19 w2 (uoP q b.r1) (ad7 q gate.cross22) (aRf q band) (Np q b.hz) h0 h3 p4 (aNp q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (a9g q band) (acQ q geo.tr.1) y8 a29 w6 H3 H7 h9 H0 a20 j7 z2 y9 w4 w5 (ujL q y1 pos) (ugC q jR) y3 w3 y7 z1 y2 (EH q pos) j5 z5 L5 z7 y4 J5 J4
  ·exact lwR (z:=q) (⟨fIU q gate.apT,⟨cbG q gate.aBO,payVZ8123 q (by simpa only [q,y0] using prices)⟩⟩) (Sx q gate.short41b) (cOi q (by simpa only [q,y0] using TF)) (avF q (by simpa only [q,y0] using prices)) (Ot q b.n3) a18 w1 (aSC q (by simpa only [q,y0] using prices)) (a8w q (by simpa only [q,y0] using prices)) (ad7 q gate.cross22) (Np q b.hz) h3 (NT q gate.nqFour76) (aRf q band) h0 (aNp q (by simpa only [q,y0] using prices)) (dEL q (by simpa only [q,y0] using TF)) z5 (by have h76:=aeP.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (2560+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (2560+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) a20 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugC q jR) w8 y3 w3 y7 y2 z3 z7 w6 y4 J5 H0 H3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwS (z:=q) a13 a29 z2 y9 w2 w4 w5 (ujL q y1 pos) (ugE q jR) S5 y3 y7 z1 y2 (EH q pos) z3 z7 y4 z4 H9 p4
  ·exact lwT (z:=q) a13 a29 z2 y9 w2 L2 w4 w5 (ujM q y1 neg) (ugE q jR) S5 y3 y7 z1 y2 z3 L1 z7 y4 z4 H9 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDX (z:=q) (HA q (le_refl 0)) a19 a29 y6 y8 z2 y9 w2 w4 w5 (ujL q y1 pos) (ugB q jR) y3 y7 y2 z3 z7 y4 w0 z4 J8 p4
  ·exact lDY (z:=q) (HA q (le_refl 0)) a19 a29 z2 y9 w2 L2 w4 w5 (ujM q y1 neg) (ugB q jR) y3 y7 y2 z3 L1 z7 y4 w0 z4 J8 p4
 ·by_contra! jR
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwU (z:=q) (Sx q gate.short41b) (avF q (by simpa only [q,y0] using prices)) (Np q b.hz) a20 y9 J8 (amy q j0) (amz q h6) (ad7 q gate.cross22) a29 (aeZ q gate.crossPlus73) p4 (cwD q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) a18 y6 y8 z2 w4 w5 (edI q p6 pos) (ujL q y1 pos) (amY q b.n3 j0) y3 w3 y7 z1 y2 (EH q pos) z5 z7 w6 y4 w0 h3 C9
  ·exact lwV (z:=q) (Sx q gate.short41b) (avF q (by simpa only [q,y0] using prices)) (Np q b.hz) J8 (amy q j0) (amz q h6) (NT q gate.nqFour76) (ad7 q gate.cross22) w8 h0 (aYP q band) H3 a29 (aeZ q gate.crossPlus73) p4 (cwD q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) a18 y6 y8 z2 y9 w4 w5 (edK q p6 neg) (ujM q y1 neg) (amY q b.n3 j0) y3 w3 y7 z1 y2 z5 z7 w6 y4 w0 h3 C9
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lvW (z:=q) (abq q gate.crossRear9) (HA q (le_refl 0)) (avF q (by simpa only [q,y0] using prices)) (bgL q (by simpa only [q,y0] using prices)) (ced q (by simpa only [q,y0] using TF)) a13 a29 z2 y9 w2 w4 w5 (ujL q y1 pos) (ugj q badL) y3 y7 z1 y2 (EH q pos) z3 z7 y4 w0 z4 H9 p4
  ·exact lvX (z:=q) (Lc q gate.crossFour73) (ury q ri) (HA q (le_refl 0)) (avF q (by simpa only [q,y0] using prices)) w1 (bgL q (by simpa only [q,y0] using prices)) a13 a29 z2 y9 w2 L2 w4 w5 (ujM q y1 neg) (ugj q badL) y3 y7 z1 y2 z3 L1 z7 y4 w0 z4 H9 p4
theorem l33 {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 {heavy:ℚ} (hHeavy:0<=heavy) (prices:(∀ d:jA,oU .g 256 d->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rich80:(∀ (d:jA) (c79:ℤ),aSr .g 256 d c79->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+c79*heavy))
 (aeP:ujI 256 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .psi db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 256 d C S74->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 256 d C->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine256:=band.fine256 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have p6:=aeP.1.2
 norm_num at p6
 have L7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a29:=aAd q fine256
 have Q1:=urv q r.r2
 have y6:=TZ q b.kJ
 have j3:=ue8 q r.r3
 have y8:=TC q b.kM
 have j7:=Vj q b.p12
 have p5:=ud8 q r.r0
 have p7:=uen q r.r4
 have z2:=ueo q b.p11
 have y9:=Sm q b.lG
 have p2:=ueE q r.r6
 have Q3:=uk5 q r.r7
 have w4:=um2 q jS
 have w5:=upi q mn
 have S5:=ury q ri
 have w8:=QY q band.cc
 have y3:=Tq q r.dn
 have L9:=ujr q L7
 have w3:=HA q r.tn
 have H4:=ugu q r.ht
 have y7:=udy q r.un
 have S3:=ujs q r.ixn
 have j8:=ufd q r.ha
 have z1:=RL q band.cap
 have j9:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j5:=VB q b.lH
 have z5:=UK q b.p8
 have L5:=ujf q b.mI
 have L1:=uhS q b.mI
 have z7:=QG q band.xx
 have w6:=Ql q b.kU
 have w9:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z4:=Ot q b.n3
 have h0:=aUX q prices
 have h3:=a2w q prices
 have Q8:=hLl q TF
 have M7:=lTs q TF
 have J5:=aCp q prices
 have N6:=lU3 q TF
 have J8:=eev q prices
 have G5:=fsM q TF
 have K3:=hMJ q TF
 have F4:=lU5 q TF
 have p4:=bre q prices
 have K4:=ejr q prices
 have X1:=aUj q geo.tr.2
 have J4:=uqG q geo.tr.1
 have D5:=u2A q geo.tr.1
 have S7:=bWA q band
 have X5:=hVr q geo.tr.2
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hI3 (z:=q) (⟨⟨⟨uz4 q r.r5,⟨Np q b.hz,fIV q gate.aM3⟩⟩,⟨irl q gate.a2c,⟨proofY441 q jR,proofY93 q band.cc⟩⟩⟩,bsc q band⟩) (Vj q b.p12) (Sm q b.lG) (duk q prices) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (ujr q L7) (VB q b.lH) (UK q b.p8) (ujf q b.mI) (ug5 q rfl) (a8P q gate.aq6) (uqG q geo.tr.1) w3 (aPf q (j2 mv.dn jR)) (Lc q gate.crossFour73) h3 (bgL q prices) h0 S7 a10 a19 a29 y6 j3 p7 w4 w5 (ujL q y1 pos) (ahl q mv.dn mv.tn (j2 mv.dn jR)) H4 y7 j8 z1 j9 y2 (EH q pos) z7 y4 w0 z4 p4
  ·exact hI4 (z:=q) (⟨⟨⟨Np q b.hz,irl q gate.a2c⟩,⟨proofY441 q jR,proofY93 q band.cc⟩⟩,bsc q band⟩) (duk q prices) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (ujr q L7) (ug5 q rfl) (a8P q gate.aq6) (bFU q gate.aF6) (cPq q band) w3 (aPf q (j2 mv.dn jR)) (Lc q gate.crossFour73) h3 (bgL q prices) h0 S7 a10 a19 a29 y6 j3 p5 p7 p2 w4 w5 (ujM q y1 neg) (ahl q mv.dn mv.tn (j2 mv.dn jR)) H4 y7 j8 z1 j9 y2 z3 z7 y4 w0 z4 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hI5 (z:=q) a19 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (ugb q jR) y3 w3 y7 z1 y2 z5 z7 w0 z4 p4
  ·exact hI6 (z:=q) a19 a29 y6 y8 z2 y9 p2 w4 w5 (ujM q y1 neg) (ugb q jR) y3 L9 w3 S3 z1 y2 z3 z7 w9 w0 z4 p4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lGG (z:=q) (aSC q prices) (a8w q prices) (a8y q prices) (RL q band.cap) (fBV q TF) (cOl q prices) (dun q TF) (cq4 q TF) (fGm q TF) (duP q prices) (duU q prices) (aJA q band) (cpV q band) (bsc q band) (emt q TF) (duK q TF) (uwd q b.r2) (dEL q TF) (ezR q TF) (dEv q TF) D5 (afG q geo.tr.2) (cdZ q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(dEP q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(dEQ q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dER q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(dES q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(dET q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dEU q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl (dEV q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr ⟨⟨(dEW q J75 jf75 jp75),(dEX q J75 jf75 jp75)⟩,⟨(dEY q J75 jf75 jp75),(dEZ q J75 jf75 jp75)⟩⟩))) w8 (f5r q TF) (u3s q boostT) (bgL q prices) (VJ q b.r0) z3 (uoP q b.r1) w6 D5 (aNn q geo.tr.2) (dD5 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(dA2 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dA3 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(dA4 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(dA5 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dA6 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(dA7 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(dA8 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(dA9 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr (dBa q J75 jf75 jp75)))) a19 a29 Q1 y6 y8 j7 z2 y9 w4 w5 (edI q p6 pos) (ujL q y1 pos) S5 y3 L9 w3 y7 y2 (EH q pos) j5 z5 L5 z7 w9 y4 w0 z4 h0 h3 Q8 M7 J5 N6 J8 G5 K3 F4 p4 K4 S7 J4 X5 (utf q b.n0 ⟨ht,jR⟩)
  ·exact lGH (z:=q) (aSC q prices) (a8w q prices) (a8y q prices) (RL q band.cap) (fBV q TF) (cOl q prices) (dun q TF) (cq4 q TF) N6 (duK q TF) (duP q prices) (duU q prices) (eoZ q jR.1) (hVs q band) (bAe q mv.Ov.sh) (a9g q band) (cwp q band) (bic q band) (ezR q TF) (cdZ q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(dEP q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(dEQ q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dER q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(dES q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(dET q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dEU q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl (dEV q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr ⟨⟨(dEW q J75 jf75 jp75),(dEX q J75 jf75 jp75)⟩,⟨(dEY q J75 jf75 jp75),(dEZ q J75 jf75 jp75)⟩⟩))) (uwd q b.r2) (VJ q b.r0) (u3s q boostT) z5 (uiz q b.r3) (bgL q prices) (uoP q b.r1) L5 (dEv q TF) (dD5 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(dA2 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dA3 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(dA4 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(dA5 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dA6 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(dA7 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(dA8 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(dA9 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr (dBa q J75 jf75 jp75)))) a19 a29 y6 y8 j7 z2 y9 p2 Q3 w4 w5 (edK q p6 neg) (ujM q y1 neg) w8 y3 L9 w3 y7 S3 y2 z3 j5 L1 z7 w6 w9 y4 w0 z4 h0 h3 Q8 M7 J5 J8 G5 K3 p4 K4 S7 D5 X1 (utf q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have y5:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine256:=band.fine256 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have p6:=aeP.1.2
   norm_num at p6
   have a17:=aek q y5
   have a29:=aAd q fine256
   have Q1:=urv q r.r2
   have y6:=TZ q b.kJ
   have j3:=ue8 q r.r3
   have y8:=TC q b.kM
   have K8:=uz4 q r.r5
   have j7:=Vj q b.p12
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have y9:=Sm q b.lG
   have p2:=ueE q r.r6
   have w4:=um2 q jS
   have w5:=upi q mn
   have h4:=uft q boost0
   have y3:=Tq q r.dn
   have H8:=uiY q bound
   have J0:=uiE q gn
   have j8:=ufd q r.ha
   have H5:=ug3 q jn
   have h5:=uge q lm
   have j9:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have j5:=VB q b.lH
   have z5:=UK q b.p8
   have L5:=ujf q b.mI
   have z7:=QG q band.xx
   have y4:=Ss q b.n0
   have z4:=Ot q b.n3
   have h3:=a2w q prices
   have Q8:=hLl q TF
   have M4:=lTW q TF
   have G5:=fsM q TF
   have K3:=hMJ q TF
   have p4:=bre q prices
   have K4:=ejr q prices
   have J4:=uqG q geo.tr.1
   have S7:=bWA q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGI (z:=q) (⟨⟨⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,proofK31H31X1 q jn fail80⟩⟩,⟨idT q rich80,⟨bcx q bad4,proofY214 q hHeavy⟩⟩⟩,crk q band⟩,⟨bFf q band,⟨fEm q band,ihJ q band⟩⟩⟩) (a8y q prices) (cOl q prices) (dun q TF) (cq4 q TF) (avc q y5) (bsc q band) (auL q y5) (fGr q TF) (duP q prices) (duU q prices) (am8 q y5) (az4 q y5) (QY q band.cc) (ezR q TF) (a9g q band) (bic q band) (emt q TF) (acQ q geo.tr.1) (O2 q b.n1) (duK q TF) (aiR q bad3) (atm q r.r1) p5 p2 (uk5 q r.r7) (HA q r.tn) z3 (ap8 q bad8) (az7 q bad11) (aNp q prices) (dEL q TF) (u3s q boostT) (umJ q ln) (af5 q y5) (afG q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(dEP q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(dEQ q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dER q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(dES q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(dET q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dEU q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl (dEV q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr ⟨⟨(dEW q J75 jf75 jp75),(dEX q J75 jf75 jp75)⟩,⟨(dEY q J75 jf75 jp75),(dEZ q J75 jf75 jp75)⟩⟩))) (uid q gm) (ain q bad6) (aCp q prices) (aiI q bad7) (f5r q TF) (dEv q TF) (aUX q prices) (aNn q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(dA2 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dA3 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(dA4 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(dA5 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dA6 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(dA7 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(dA8 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(dA9 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr (dBa q J75 jf75 jp75)))) (anP q (by dsimp only[q];linarith only[bad4,hHeavy])) a17 a29 Q1 y6 j3 y8 K8 j7 p7 y9 w4 w5 (edI q p6 pos) (ujL q y1 pos) h4 y3 H8 J0 j8 H5 h5 j9 y2 (EH q pos) j5 z5 L5 z7 y4 z4 h3 Q8 M4 G5 K3 p4 K4 S7 J4
   ·exact lGJ (z:=q) (⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA⟩,⟨proofK31H31X1 q jn fail80,proofY214 q hHeavy⟩⟩) (a8y q prices) (cOl q prices) (dun q TF) (cq4 q TF) (idT q rich80) (bcx q bad4) (bOg q fail80) (avc q y5) (duP q prices) (duU q prices) (a9g q band) (bic q band) (bsc q band) (fGr q TF) (ilM q TF) (auL q y5) (az4 q y5) (umJ q ln) (emt q TF) (duK q TF) (u3s q boostT) (af5 q y5) (HA q r.tn) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(dEP q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(dEQ q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dER q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩,⟨(dES q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(dET q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dEU q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl (dEV q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr ⟨⟨(dEW q J75 jf75 jp75),(dEX q J75 jf75 jp75)⟩,⟨(dEY q J75 jf75 jp75),(dEZ q J75 jf75 jp75)⟩⟩))) y8 (QY q band.cc) z5 (aCp q prices) (uid q gm) (ain q bad6) (aiI q bad7) (Ql q b.kU) (O2 q b.n1) (dEv q TF) (aUX q prices) (dD5 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(dA2 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dA3 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(dA4 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(dA5 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dA6 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(dA7 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(dA8 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(dA9 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr (dBa q J75 jf75 jp75)))) (anP q (by dsimp only[q];linarith only[bad4,hHeavy])) a17 a29 y6 j3 p5 p7 p2 w4 w5 (edK q p6 neg) (ujM q y1 neg) h4 y3 H8 J0 j8 H5 h5 j9 y2 z3 z7 y4 z4 h3 Q8 M4 G5 K3 p4 K4 S7
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine256:=band.fine256 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have p6:=aeP.1.2
   norm_num at p6
   have a17:=aek q y5
   have a19:=Sx q gate.short41b
   have a29:=aAd q fine256
   have y6:=TZ q b.kJ
   have j3:=ue8 q r.r3
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have p2:=ueE q r.r6
   have w4:=um2 q jS
   have w5:=upi q mn
   have S0:=unh q r.bn
   have h4:=uft q boost0
   have y3:=Tq q r.dn
   have S9:=ulq q jt
   have y7:=udy q r.un
   have J0:=uiE q gn
   have j8:=ufd q r.ha
   have z1:=RL q band.cap
   have h5:=uge q lm
   have j9:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z5:=UK q b.p8
   have z7:=QG q band.xx
   have y4:=Ss q b.n0
   have z4:=Ot q b.n3
   have J5:=aCp q prices
   have G5:=fsM q TF
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGK (z:=q) (TC q b.kM) (aSC q prices) (cOi q TF) (aZg q prices) (ugu q r.ht) (a8y q prices) (cq4 q TF) a17 a19 a29 y6 j3 p5 p7 w4 w5 (edI q p6 pos) (ujL q y1 pos) (ugM q jR) S0 h4 y3 S9 y7 J0 z1 h5 y2 z5 z7 y4 z4 J5 G5
   ·exact lGL (z:=q) (aba q gate.crossFour68) (cOi q TF) (a8w q prices) (ugu q r.ht) (a8y q prices) (cq4 q TF) a17 a19 a29 y6 j3 p5 p7 p2 w4 w5 (edK q p6 neg) (ujM q y1 neg) (ugM q jR) h4 y3 S9 y7 J0 j8 z1 h5 j9 y2 z3 z7 y4 z4 J5 G5
theorem mI8 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 256 d->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 256 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 256 d C S74->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 256 d C->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine256:=band.fine256 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a29:=aAd q fine256
 have y6:=TZ q b.kJ
 have y8:=TC q b.kM
 have j7:=Vj q b.p12
 have z2:=ueo q b.p11
 have y9:=Sm q b.lG
 have w2:=VJ q b.r0
 have L2:=uiz q b.r3
 have w4:=um2 q jS
 have w5:=upi q mn
 have w8:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have w3:=HA q (le_refl 0)
 have w1:=ui6 q ht
 have y7:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j5:=VB q b.lH
 have z5:=UK q b.p8
 have L5:=ujf q b.mI
 have L1:=uhS q b.mI
 have z7:=QG q band.xx
 have w6:=Ql q b.kU
 have w9:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z4:=Ot q b.n3
 have h0:=aUX q (by simpa only [q,y0] using prices)
 have h3:=a2w q (by simpa only [q,y0] using prices)
 have S4:=i8P q (by simpa only [q,y0] using TF) rfl
 have J1:=hLq q (by simpa only [q,y0] using TF)
 have H9:=cM7 q (by simpa only [q,y0] using prices)
 have J8:=eev q (by simpa only [q,y0] using prices)
 have p4:=bre q (by simpa only [q,y0] using prices)
 have H3:=aYN q band
 have H7:=uvs q geo.tr.1
 have h9:=u0M q geo.tr.2
 have H0:=frt q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lvZ (z:=q) w3 y4 (aCp q (by simpa only [q,y0] using prices)) a19 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (ugS q jR) y3 w1 y7 z1 y2 z5 z7 z4 J1 p4
  ·exact lv0 (z:=q) w3 y4 (aCp q (by simpa only [q,y0] using prices)) a19 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugS q jR) y3 w1 y7 z1 y2 z3 z7 z4 J1 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lv1 (z:=q) j7 L5 (ad7 q gate.cross22) (eng q (by simpa only [q,y0] using TF)) (ijm q (by simpa only [q,y0] using TF)) (u2A q geo.tr.1) w2 z3 (aCp q (by simpa only [q,y0] using prices)) a18 z1 h9 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a9 a20 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (uf9 q jR) w8 y3 w3 w1 y7 y2 (EH q pos) j5 z5 z7 w6 w9 y4 w0 h0 h3 S4 J8 p4 H0 H3 H7 h9
  ·exact lv2 (z:=q) (Np q b.hz) (NT q gate.nqFour76) (fFU q (by simpa only [q,mul_zero,add_zero] using TF)) (eng q (by simpa only [q,mul_zero,add_zero] using TF)) (aCp q (by simpa only [q,y0] using prices)) z5 w6 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a9 a20 a29 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (uf9 q jR) w8 y3 w3 w1 y7 y2 z3 z7 w9 y4 w0 h0 h3 S4 p4 H0 H3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lv3 (z:=q) (⟨avF q (by simpa only [q,y0] using prices),bre q (by simpa only [q,y0] using prices)⟩) w2 z3 w0 (aZg q (by simpa only [q,y0] using prices)) a29 (aNp q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (aar q gate.cross3) j5 y9 w3 H7 h9 H0 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) z1 (aCp q (by simpa only [q,y0] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 (ahs q jR) y6 y8 z2 w4 w5 (ujL q y1 pos) y3 w1 y7 y2 (EH q pos) z5 z7 w6 y4 z4 h0 J1 H9
  ·exact lv4 (z:=q) (⟨avF q (by simpa only [q,y0] using prices),bre q (by simpa only [q,y0] using prices)⟩) w0 (aZg q (by simpa only [q,y0] using prices)) (aRf q band) (cwp q band) (bic q band) z5 (aNp q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (aar q gate.cross3) w3 w8 a29 H0 (asv q gate.crossEven75) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) z1 (aCp q (by simpa only [q,y0] using prices)) a13 (ahs q jR) y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) y3 w1 y7 y2 z3 z7 w6 y4 z4 h0 J1 H9
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lv5 (z:=q) (uoP q b.r1) (a8w q (by simpa only [q,y0] using prices)) (ui6 q ht) (avF q (by simpa only [q,y0] using prices)) j7 L5 (aSC q (by simpa only [q,y0] using prices)) h9 (ad7 q gate.cross22) w2 z3 (Np q b.hz) (NT q gate.nqFour76) (aRf q band) a20 y9 w8 j5 h0 h3 J8 (aNp q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) (aYP q band) H3 a29 (aCp q (by simpa only [q,y0] using prices)) a9 a18 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugA q jR) y3 w3 y7 z1 y2 (EH q pos) z5 z7 w9 y4 S4 J1 p4
  ·exact lw7 (z:=q) w1 (aSC q (by simpa only [q,y0] using prices)) (aJA q band) a20 w8 z5 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a29 (aCp q (by simpa only [q,y0] using prices)) a9 a18 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugA q jR) y3 w3 y7 z1 y2 z3 z7 w9 y4 S4 J1 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lw8 (z:=q) (avF q (by simpa only [q,y0] using prices)) (Ql q b.kU) (O2 q b.n1) a29 (aCp q (by simpa only [q,y0] using prices)) w8 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (aar q gate.cross3) p4 (bHN q (by simpa only [q,y0] using TF)) (Lc q gate.crossFour73) a13 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (ugL q jR) y3 w3 y7 z1 y2 z5 z7 w9 y4 h3 S4 J1
  ·exact lw9 (z:=q) (avF q (by simpa only [q,y0] using prices)) (O2 q b.n1) a29 w8 (aCp q (by simpa only [q,y0] using prices)) z5 w6 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (aar q gate.cross3) p4 (bHN q (by simpa only [q,y0] using TF)) (Lc q gate.crossFour73) a13 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugL q jR) y3 w3 y7 z1 y2 z3 z7 w9 y4 h3 S4 J1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxb (z:=q) (⟨ca8 q (by simpa only [q,y0] using prices),avF q (by simpa only [q,y0] using prices)⟩) w2 z3 w0 (aZg q (by simpa only [q,y0] using prices)) h9 j7 j5 L5 (acQ q geo.tr.1) (aNp q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) z1 (aCp q (by simpa only [q,y0] using prices)) w3 y9 a29 w8 H3 H0 (asv q gate.crossEven75) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (aar q gate.cross3) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugK q jR) y3 w1 y7 y2 (EH q pos) z5 z7 w6 y4 z4 h0 J1 H9
  ·exact lxc (z:=q) (ca8 q (by simpa only [q,mul_zero,add_zero] using prices)) (avF q (by simpa only [q,y0] using prices)) w0 (aZw q gate.crossEven75x77) (aZg q (by simpa only [q,mul_zero,add_zero] using prices)) (aNp q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) z1 (aCp q (by simpa only [q,y0] using prices)) w8 w3 a29 z5 H3 H0 (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (asv q gate.crossEven75) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (aar q gate.cross3) a13 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugK q jR) y3 w1 y7 y2 z3 z7 w6 y4 z4 h0 J1 H9
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxd (z:=q) (⟨⟨VJ q b.r0,avF q (by simpa only [q,y0] using prices)⟩,⟨z3,⟨w0,bre q (by simpa only [q,y0] using prices)⟩⟩⟩) (aZg q (by simpa only [q,y0] using prices)) (is7 q (by simpa only [q,y0] using prices)) j7 L5 (Nb q gate.crossEven73x77) (acQ q geo.tr.1) y9 j5 (aNp q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) w3 a29 H0 (asv q gate.crossEven75) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (aar q gate.cross3) z1 (aCp q (by simpa only [q,y0] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugJ q jR) y3 w1 y7 y2 (EH q pos) z5 z7 w6 y4 z4 h0 J1 H9
  ·exact lxe (z:=q) (⟨avF q (by simpa only [q,y0] using prices),bre q (by simpa only [q,y0] using prices)⟩) w8 w0 (eng q (by simpa only [q,mul_zero,add_zero] using TF)) (aZg q (by simpa only [q,y0] using prices)) (fB6 q (by simpa only [q,mul_zero,add_zero] using TF)) (aNp q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) w3 z5 a29 H0 (asv q gate.crossEven75) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (aar q gate.cross3) z1 (aCp q (by simpa only [q,y0] using prices)) a13 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugJ q jR) y3 w1 y7 y2 z3 z7 w6 y4 z4 h0 J1 H9
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxf (z:=q) (⟨⟨bXk q (by simpa only [q,y0] using TF),cbG q gate.aBO⟩,⟨payVZ8123 q (by simpa only [q,y0] using prices),proofY48 q gate.bOo⟩⟩) (uoP q b.r1) (a8w q (by simpa only [q,y0] using prices)) (QY q band.cc) (avF q (by simpa only [q,y0] using prices)) (bsc q band) a9 a18 (aSC q (by simpa only [q,y0] using prices)) j7 L5 (u2A q geo.tr.1) a19 (ad7 q gate.cross22) (Np q b.hz) h0 (aNp q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) j5 y9 a29 H7 h9 H0 w3 (aCp q (by simpa only [q,y0] using prices)) a20 y6 y8 z2 w4 w5 (ujL q y1 pos) (ugC q jR) y3 w1 y7 z1 y2 (EH q pos) z5 z7 y4 h3 J1 p4
  ·exact lxg (z:=q) (⟨cbG q gate.aBO,payVZ8123 q (by simpa only [q,y0] using prices)⟩) (a8w q (by simpa only [q,y0] using prices)) (avF q (by simpa only [q,y0] using prices)) (bXk q (by simpa only [q,y0] using TF)) (bFf q band) (bsc q band) a18 (aSC q (by simpa only [q,y0] using prices)) (ad7 q gate.cross22) (cwp q band) (uwd q b.r2) L5 (Np q b.hz) (NT q gate.nqFour76) (aRf q band) w8 (aNp q (by simpa only [q,y0] using prices)) a29 a19 z5 z4 h0 L1 j5 j7 (uoP q b.r1) H3 H7 h9 H0 (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (bic q band) w3 (aCp q (by simpa only [q,y0] using prices)) a20 y6 y8 z2 y9 w2 w4 w5 (ujM q y1 neg) (ugC q jR) y3 w1 y7 z1 y2 z3 z7 y4 h3 J1 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxh (z:=q) (Nb q gate.crossEven73x77) (avF q (by simpa only [q,y0] using prices)) (O2 q b.n1) (bXk q (by simpa only [q,y0] using TF)) H9 (bgL q (by simpa only [q,y0] using prices)) (aCp q (by simpa only [q,y0] using prices)) (bHN q (by simpa only [q,y0] using TF)) a13 a29 z2 y9 w2 w4 w5 (ujL q y1 pos) (ugE q jR) y3 y7 z1 y2 (EH q pos) z3 z7 w9 y4 z4 S4 J1 p4
  ·exact lxi (z:=q) (Lc q gate.crossFour73) (HA q (le_refl 0)) (avF q (by simpa only [q,y0] using prices)) (O2 q b.n1) H9 (bgL q (by simpa only [q,y0] using prices)) (aCp q (by simpa only [q,y0] using prices)) (bHN q (by simpa only [q,y0] using TF)) a13 a29 z2 y9 w2 L2 w4 w5 (ujM q y1 neg) (ugE q jR) y3 y7 z1 y2 z3 L1 z7 w9 y4 z4 S4 J1 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDZ (z:=q) (Np q b.hz) (O2 q b.n1) (bXk q (by simpa only [q,y0] using TF)) y6 y8 J8 (aCp q (by simpa only [q,y0] using prices)) (bgL q (by simpa only [q,y0] using prices)) (bHN q (by simpa only [q,y0] using TF)) a10 a19 a29 z2 y9 w2 w4 w5 (ujL q y1 pos) (ugB q jR) y3 w3 y7 y2 (EH q pos) z3 z7 w9 y4 z4 S4 p4
  ·exact lC0 (z:=q) (O2 q b.n1) (bXk q (by simpa only [q,y0] using TF)) (Np q b.hz) (aCp q (by simpa only [q,y0] using prices)) (bgL q (by simpa only [q,y0] using prices)) (bHN q (by simpa only [q,y0] using TF)) a10 a19 a29 z2 y9 w2 L2 w4 w5 (ujM q y1 neg) (ugB q jR) y3 w3 y7 y2 z3 L1 z7 w9 y4 z4 S4 p4
 ·by_contra! jR
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxj (z:=q) (Sx q gate.short41b) (avF q (by simpa only [q,y0] using prices)) (bXk q (by simpa only [q,y0] using TF)) y6 (uoP q b.r1) z3 (Np q b.hz) (amy q j0) (amz q h6) (NT q gate.nqFour76) (fFU q (by simpa only [q,mul_zero,add_zero] using TF)) w2 (amY q b.n3 j0) (cwD q (by simpa only [q,y0] using spduo)) a29 p4 (bHN q (by simpa only [q,y0] using TF)) (p1 q h6 b.n3) a9 a18 a20 y8 j7 z2 y9 w4 w5 (ujL q y1 pos) (ajp q b.n3 L6) w8 y3 w3 w1 y7 z1 y2 (EH q pos) j5 z5 L5 z7 w6 w9 y4 w0 h0 h3 S4 J8 H0 H3 H7 h9
  ·exact lxk (z:=q) (amy q j0) (amz q h6) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 (by simpa only [q,y0] using jp75)),(bdK q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (amY q b.n3 j0) (cwD q (by simpa only [q,y0] using spduo)) a18 a29 p4 (bHN q (by simpa only [q,y0] using TF)) a9 a20 y6 y8 z2 y9 w4 w5 (ujM q y1 neg) (ajp q b.n3 L6) w8 y3 w3 w1 y7 y2 z5 z7 w6 w9 y4 w0 h0 h3 S4 H0 H3
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxm (z:=q) H9 (ui6 q rfl) (aCp q (by simpa only [q,y0] using prices)) a13 a29 z2 y9 w2 w4 w5 (ujL q y1 pos) (ugj q badL) y3 y7 z1 y2 (EH q pos) z3 z7 w9 y4 z4 S4 J1 p4
  ·exact lxn (z:=q) (Lc q gate.crossFour73) (HA q (le_refl 0)) (avF q (by simpa only [q,y0] using prices)) (O2 q b.n1) (bgL q (by simpa only [q,y0] using prices)) (ui6 q rfl) (bHN q (by simpa only [q,y0] using TF)) a13 a29 z2 y9 w2 L2 w4 w5 (ujM q y1 neg) (ugj q badL) y3 y7 z1 y2 z3 L1 z7 w9 y4 z4 S4 H9 p4
theorem l34 {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 {heavy:ℚ} (hHeavy:0<=heavy) (prices:(∀ d:jA,oU .g 256 d->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rich80:(∀ (d:jA) (c79:ℤ),aSr .g 256 d c79->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+c79*heavy))
 (aeP:ujI 256 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 256 .skip db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 256 d C S74->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 256 d C->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine256:=band.fine256 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have L7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a29:=aAd q fine256
 have y6:=TZ q b.kJ
 have j3:=ue8 q r.r3
 have y8:=TC q b.kM
 have j7:=Vj q b.p12
 have p5:=ud8 q r.r0
 have p7:=uen q r.r4
 have z2:=ueo q b.p11
 have y9:=Sm q b.lG
 have p2:=ueE q r.r6
 have Q3:=uk5 q r.r7
 have w4:=um2 q jS
 have w5:=upi q mn
 have y3:=Tq q r.dn
 have L9:=ujr q L7
 have w3:=HA q r.tn
 have H4:=ugu q r.ht
 have y7:=udy q r.un
 have S3:=ujs q r.ixn
 have j8:=ufd q r.ha
 have z1:=RL q band.cap
 have j9:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j5:=VB q b.lH
 have z5:=UK q b.p8
 have z7:=QG q band.xx
 have w9:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z4:=Ot q b.n3
 have h0:=aUX q prices
 have h3:=a2w q prices
 have C7:=bHN q TF
 have Q7:=hLi q TF
 have G2:=frw q TF
 have H9:=cM7 q prices
 have G3:=fsp q TF
 have p4:=bre q prices
 have X1:=aUj q geo.tr.2
 have X3:=cpC q geo.tr.1
 have X6:=hVs q band
 have X7:=lQn q
 have X8:=aYP q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hI3 (z:=q) (⟨⟨⟨uz4 q r.r5,⟨Np q b.hz,fIV q gate.aM3⟩⟩,⟨irl q gate.a2c,⟨proofY441 q jR,proofY93 q band.cc⟩⟩⟩,bsc q band⟩) (Vj q b.p12) (Sm q b.lG) (duk q prices) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (ujr q L7) (VB q b.lH) (UK q b.p8) (ujf q b.mI) (ug5 q rfl) (a8P q gate.aq6) (uqG q geo.tr.1) w3 (aPf q (j2 mv.dn jR)) (Lc q gate.crossFour73) h3 (bgL q prices) h0 (bWA q band) a10 a19 a29 y6 j3 p7 w4 w5 (ujL q y1 pos) (ahl q mv.dn mv.tn (j2 mv.dn jR)) H4 y7 j8 z1 j9 y2 (EH q pos) z7 y4 w0 z4 p4
  ·exact hI4 (z:=q) (⟨⟨⟨Np q b.hz,irl q gate.a2c⟩,⟨proofY441 q jR,proofY93 q band.cc⟩⟩,bsc q band⟩) (duk q prices) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (ujr q L7) (ug5 q rfl) (a8P q gate.aq6) (bFU q gate.aF6) (cPq q band) w3 (aPf q (j2 mv.dn jR)) (Lc q gate.crossFour73) h3 (bgL q prices) h0 (bWA q band) a10 a19 a29 y6 j3 p5 p7 p2 w4 w5 (ujM q y1 neg) (ahl q mv.dn mv.tn (j2 mv.dn jR)) H4 y7 j8 z1 j9 y2 z3 z7 y4 w0 z4 p4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hI5 (z:=q) a19 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) (ugb q jR) y3 w3 y7 z1 y2 z5 z7 w0 z4 p4
  ·exact hI6 (z:=q) a19 a29 y6 y8 z2 y9 p2 w4 w5 (ujM q y1 neg) (ugb q jR) y3 L9 w3 S3 z1 y2 z3 z7 w9 w0 z4 p4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lGM (z:=q) (⟨⟨⟨j7,uoP q b.r1⟩,⟨j5,ujf q b.mI⟩⟩,(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩)⟩) (avF q prices) (a8y q prices) (el3 q TF) (bXk q TF) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 jp75),(bdK q J75 jf75 jp75)⟩)) (by change (193329+(-1)*q.x27)<=0;dsimp only [q];linarith only [fit.den]) (QY q band.cc) (u3s q boostT) (VJ q b.r0) z1 z3 (Ql q b.kU) (by change (232783872+((-208)*q.x10+((-228)*q.x14+((-253)*q.x15+((-380)*q.x17+(132*q.x18+((-6)*q.x19+((-1040)*q.x4+((-1040)*q.x5+1040*q.x6)))))))))<=0;dsimp only [q];have r75:=ri;unfold ufj kH nJ jH at r75;linarith only [r75]) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b0I q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b0I q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (dA0 q J75 jf75 jp75))) a19 a29 y6 y8 z2 y9 w4 w5 (ujL q y1 pos) y3 L9 w3 y7 y2 (EH q pos) z5 z7 w9 y4 w0 z4 h0 h3 C7 Q7 G2 H9 G3 p4 X6 X7 (utf q b.n0 ⟨ht,jR⟩)
  ·exact lGN (z:=q) (a8y q prices) (ajC q gate.wr72) (ejr q prices) (uwd q b.r2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (aGg q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr ⟨(bdJ q J75 jf75 jp75),(bdK q J75 jf75 jp75)⟩)) z5 (Ql q b.kU) (by change (193329+(-1)*q.x27)<=0;dsimp only [q];linarith only [fit.den]) (u3s q boostT) (QY q band.cc) (VJ q b.r0) z1 (btx q fit.size) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b0I q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b0I q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (dA0 q J75 jf75 jp75))) a19 a29 y6 y8 j7 z2 y9 p2 Q3 w4 w5 (ujM q y1 neg) y3 L9 w3 y7 S3 y2 z3 j5 z7 w9 y4 w0 z4 h0 h3 C7 Q7 G2 H9 G3 p4 X8 X3 X1 (utf q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have y5:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have a17:=aek q y5
   have y6:=TZ q b.kJ
   have y8:=TC q b.kM
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have y9:=Sm q b.lG
   have p2:=ueE q r.r6
   have w4:=um2 q jS
   have w5:=upi q mn
   have h4:=uft q boost0
   have y3:=Tq q r.dn
   have H8:=uiY q bound
   have L3:=uid q gm
   have H5:=ug3 q jn
   have S1:=umJ q ln
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z5:=UK q b.p8
   have z7:=QG q band.xx
   have y4:=Ss q b.n0
   have w0:=O2 q b.n1
   have z4:=Ot q b.n3
   have h0:=aUX q prices
   have Q7:=hLi q TF
   have G2:=frw q TF
   have G3:=fsp q TF
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGO (z:=q) (⟨⟨urv q r.r2,uz4 q r.r5⟩,⟨y9,aMZ q y5⟩⟩) (Lc q gate.crossFour73) (am8 q y5) (auL q y5) (a8y q prices) (udy q r.un) (ufd q r.ha) (ufe q r.sn) (cOl q prices) (bXk q TF) (az5 q y5) (aHf q y5) (ara q bad5) (az7 q bad11) (fB6 q TF) (anK q y5) (aJA q band) (aYN q band) (af5 q y5) (ap8 q bad8) (aba q gate.crossFour68) (Vj q b.p12) p2 (VJ q b.r0) (uk5 q r.r7) (u3s q boostT) (QY q band.cc) (ugu q r.ht) z3 (VB q b.lH) (ujf q b.mI) (u2A q geo.tr.1) (aAd q fine256) (RL q band.cap) (aCp q prices) (uge q lm) (aiR q bad3) (ue8 q r.r3) (Ql q b.kU) (aPn q bad1) (aiI q bad7) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b0I q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b0I q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (dA0 q J75 jf75 jp75))) (anP q (by dsimp only[q];linarith only[hHeavy,bad4])) a17 y6 y8 p5 p7 w4 w5 (ujL q y1 pos) h4 y3 H8 L3 H5 S1 y2 (EH q pos) z5 z7 y4 w0 z4 h0 Q7 G2 G3
   ·exact lGP (z:=q) (⟨proofI11900_16877_410000000_9400_2814_42500_0_0 q badC,⟨proofK29H29X1 q jn fail80,idT q rich80⟩⟩) (am8 q y5) (auL q y5) (avF q prices) (a8y q prices) (Ql q b.kU) (el3 q TF) (az5 q y5) (aSR q y5) (aHe q y5) (aHf q y5) (aM0 q y5) (ara q bad5) (az7 q bad11) (anK q y5) (aJA q band) (aYN q band) (af5 q y5) (ap8 q bad8) (HA q r.tn) (uiE q gn) (ue8 q r.r3) p7 (aAd q fine256) (RL q band.cap) (QY q band.cc) (aCp q prices) (uge q lm) (aiR q bad3) (ain q bad6) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b0I q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b0I q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (dA0 q J75 jf75 jp75))) (anP q (by dsimp only[q];linarith only[hHeavy,bad4])) a17 y6 y8 p5 y9 p2 w4 w5 (ujM q y1 neg) h4 y3 H8 L3 H5 S1 y2 z3 z5 z7 y4 w0 z4 h0 Q7 G2 G3
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have a10:=aba q gate.crossFour68
   have y6:=TZ q b.kJ
   have y8:=TC q b.kM
   have p5:=ud8 q r.r0
   have z2:=ueo q b.p11
   have y9:=Sm q b.lG
   have p2:=ueE q r.r6
   have w4:=um2 q jS
   have w5:=upi q mn
   have y3:=Tq q r.dn
   have H4:=ugu q r.ht
   have y7:=udy q r.un
   have S3:=ujs q r.ixn
   have H5:=ug3 q jn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z5:=UK q b.p8
   have z7:=QG q band.xx
   have y4:=Ss q b.n0
   have z4:=Ot q b.n3
   have h3:=a2w q prices
   have J1:=hLq q TF
   have G2:=frw q TF
   have G3:=fsp q TF
   have p4:=bre q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGQ (z:=q) (a8y q prices) (Ql q b.kU) (el3 q TF) (bXk q TF) (aUX q prices) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (aAd q fine256) (ujr q L7) (ufd q r.ha) (RL q band.cap) (ufe q r.sn) (ug5 q rfl) (j1 q fit.range) (aCp q prices) (ulq q jt) (uge q lm) (uiE q gn) (aek q y5) a10 y6 y8 p5 z2 y9 w4 w5 (ujL q y1 pos) (ugM q jR) y3 H4 y7 H5 y2 z5 z7 y4 z4 h3 J1 G2 G3 p4
   ·exact lGR (z:=q) (a8y q prices) (Ql q b.kU) (aUX q prices) (ue8 q r.r3) p5 (uen q r.r4) (uft q boost0) (aAd q fine256) (ujr q L7) (ufd q r.ha) (RL q band.cap) (ufe q r.sn) (ug5 q rfl) (j1 q fit.range) (aCp q prices) (ulq q jt) (uge q lm) (uiE q gn) (aek q y5) a10 y6 y8 z2 y9 p2 w4 w5 (ujM q y1 neg) (ugM q jR) y3 H4 y7 S3 H5 y2 z3 z7 y4 z4 h3 J1 G2 G3 p4
theorem mI9 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 32 d->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 32 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 32 d C S74->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 32 d C->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have H2:=(band.cut32x73 rfl).2
 have y1:=aeP.1.1
 norm_num at y1
 have p6:=aeP.1.2
 norm_num at p6
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have y6:=TZ q b.kJ
 have y8:=TC q b.kM
 have j7:=Vj q b.p12
 have z2:=ueo q b.p11
 have D6:=uwd q b.r2
 have y9:=Sm q b.lG
 have w2:=VJ q b.r0
 have z6:=umC q jS
 have z8:=uon q mn
 have L2:=uiz q b.r3
 have z9:=upJ q H2
 have h7:=edC q p6
 have D7:=u1h q b.cor
 have w8:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have w1:=ui6 q ht
 have y7:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j5:=VB q b.lH
 have z5:=UK q b.p8
 have L1:=uhS q b.mI
 have z7:=QG q band.xx
 have w6:=Ql q b.kU
 have w9:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z4:=Ot q b.n3
 have j4:=bQx q (by simpa only [q,y0] using prices)
 have H1:=bQy q (by simpa only [q,y0] using prices)
 have D4:=fyb q (by simpa only [q,y0] using TF) rfl
 have M6:=lT4 q (by simpa only [q,y0] using spduo)
 have J2:=fry q (by simpa only [q,y0] using TF)
 have w7:=bxI q (by simpa only [q,y0] using prices)
 have p0:=uyt q (by simpa only [q,y0] using prices)
 have h8:=ee6 q (by simpa only [q,y0] using TF)
 have S2:=uws q geo.tr.1
 have J6:=usA q geo.tr.2
 have j6:=u7N q band
 have Q0:=frs q band
 have H7:=uvs q geo.tr.1
 have h9:=u0M q geo.tr.2
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxo (z:=q) (amj q (by simpa only [q,y0] using prices)) y9 z9 z4 h8 (ali q (by simpa only [q,y0] using prices)) (HA q le_rfl) (aJW q band) a8 a19 y6 y8 z2 z6 z8 h7 (uim q y1 pos) (ugS q jR) y3 w1 y7 z1 y2 (EH q pos) z5 y4 j4 H1 J2
  ·exact lxp (z:=q) (uon q mn) (amj q (by simpa only [q,y0] using prices)) y9 z7 z4 h8 (ali q (by simpa only [q,y0] using prices)) (HA q le_rfl) (aJW q band) a8 a19 y6 y8 z2 w2 z6 h7 (uin q y1 neg) (ugS q jR) w8 y3 w1 y7 z1 y2 z3 z5 y4 j4 H1 J2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxq (z:=q) (⟨adB q gate.short63,⟨HA q (le_refl 0),amj q (by simpa only [q,y0] using prices)⟩⟩) a9 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 z9 h7 (uim q y1 pos) (uf9 q jR) y3 w1 y7 z1 y2 (EH q pos) z3 j5 z5 w6 y4 w0 j4 w7 h8 Q0 S2 h9
  ·exact lxr (z:=q) (⟨adB q gate.short63,⟨HA q (le_refl 0),amj q (by simpa only [q,y0] using prices)⟩⟩) a9 a20 y6 y8 z2 y9 w2 z6 z8 z9 h7 (uin q y1 neg) (uf9 q jR) y3 w1 y7 z1 y2 z3 z5 z7 w6 y4 w0 j4 w7 h8 Q0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxs (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (RL q band.cap) J2 h8 (ali q (by simpa only [q,y0] using prices)) a12 (ahs q jR) y6 y8 z2 y9 z6 z8 z9 h7 (uim q y1 pos) D7 y3 w1 y7 y2 z5 w9 y4 z4 D4 p0
  ·exact lxt (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (RL q band.cap) J2 h8 (ali q (by simpa only [q,y0] using prices)) a12 (ahs q jR) y6 y8 z2 y9 w2 z6 z8 z9 h7 (uin q y1 neg) D7 y3 w1 y7 y2 z3 w9 y4 z4 D4 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxu (z:=q) (eoj q gate.aJN) (amj q (by simpa only [q,y0] using prices)) (aQU q band) (Np q b.hz) H1 (ad7 q gate.cross22) z1 j4 h8 y9 z4 (ali q (by simpa only [q,y0] using prices)) (HA q le_rfl) a8 J2 (aJW q band) a9 a19 a20 y6 y8 z2 z6 z8 z9 h7 (uim q y1 pos) (ugA q jR) y3 w1 y7 y2 (EH q pos) z5 w9 y4 D4 w7
  ·exact lxv (z:=q) (VJ q b.r0) (uon q mn) (amj q (by simpa only [q,y0] using prices)) (OS q b.lH) (uwt q band) z1 j4 h8 z4 (ali q (by simpa only [q,y0] using prices)) (HA q le_rfl) a8 J2 (aJW q band) a9 a19 a20 y6 y8 z2 y9 z6 h7 (uin q y1 neg) (ugA q jR) w8 y3 w1 y7 y2 z5 z7 w9 y4 D4 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxy (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) p0 (abq q gate.crossRear9) j4 (aPb q (by simpa only [q,y0] using prices)) (cag q band) a12 (HA q le_rfl) w6 Q0 (Lc q gate.crossFour73) a13 y6 y8 z2 y9 z6 z8 z9 h7 (uim q y1 pos) (ugL q jR) y3 w1 y7 z1 y2 z5 y4 w0 w7 h8
  ·exact lxz (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) p0 (abq q gate.crossRear9) j4 (aPb q (by simpa only [q,y0] using prices)) (cag q band) a12 (HA q le_rfl) z8 z9 w6 w2 z3 Q0 (Lc q gate.crossFour73) a13 y6 y8 z2 y9 z6 h7 (uin q y1 neg) (ugL q jR) w8 y3 w1 y7 z1 y2 z5 z7 y4 w0 w7 h8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxA (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) z1 J2 h8 (ali q (by simpa only [q,y0] using prices)) a12 y6 y8 z2 y9 z6 z8 z9 h7 (uim q y1 pos) (ugK q jR) D7 y3 w1 y7 y2 z5 w9 y4 z4 D4 p0
  ·exact lxB (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) z1 J2 h8 (ali q (by simpa only [q,y0] using prices)) a12 y6 y8 z2 y9 w2 z6 z8 z9 h7 (uin q y1 neg) (ugK q jR) D7 y3 w1 y7 y2 z3 w9 y4 z4 D4 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxC (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (RL q band.cap) J2 h8 (ali q (by simpa only [q,y0] using prices)) a12 y6 y8 z2 y9 z6 z8 z9 h7 (uim q y1 pos) (ugJ q jR) y3 w1 y7 y2 z5 w9 y4 z4 D4 w7 p0
  ·exact lxD (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (RL q band.cap) z8 J2 h8 (ali q (by simpa only [q,y0] using prices)) a12 y6 y8 z2 y9 w2 z6 z9 h7 (uin q y1 neg) (ugJ q jR) y3 w1 y7 y2 z3 z7 w9 y4 z4 D4 w7 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxE (z:=q) (amj q (by simpa only [q,y0] using prices)) y6 z2 z5 J2 (ali q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (ad7 q gate.cross22) a8 a9 a10 a19 y8 y9 z6 z8 z9 h7 (uim q y1 pos) (ugC q jR) y3 w1 y7 z1 y2 (EH q pos) j5 y4 z4 j4 H1 w7 h8 j6 H7 J6
  ·exact lxF (z:=q) w8 z5 z7 (Np q b.hz) (ali q (by simpa only [q,y0] using prices)) a8 a9 a10 a19 y6 y8 z2 y9 w2 z6 z8 z9 h7 (uin q y1 neg) (ugC q jR) y3 w1 y7 z1 y2 z3 y4 z4 j4 H1 w7 h8 j6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxG (z:=q) (abq q gate.crossRear9) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) z1 J2 h8 (ali q (by simpa only [q,y0] using prices)) a12 a13 z2 y9 w2 z6 z8 z9 h7 (uim q y1 pos) (ugE q jR) y3 w1 y7 y2 (EH q pos) z3 w9 y4 D4 w7 p0
  ·exact lxH (z:=q) y9 z1 w0 h8 (ali q (by simpa only [q,y0] using prices)) a12 a13 z2 w2 z6 z8 L2 z9 h7 (uin q y1 neg) (ugE q jR) y3 w1 y7 y2 z3 L1 w9 y4 z4 D4 w7 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lC1 (z:=q) (aba q gate.crossFour68) (uiz q b.r3) (bN7 q (by simpa only [q,y0] using prices)) (uhS q b.mI) (Np q b.hz) (ali q (by simpa only [q,y0] using prices)) a19 y6 y8 z2 y9 w2 z6 z8 z9 h7 (uim q y1 pos) (ugB q jR) y3 w1 y7 y2 z3 y4 z4 J2 w7 h8
  ·exact lC2 (z:=q) (aba q gate.crossFour68) (bN7 q (by simpa only [q,y0] using prices)) (Np q b.hz) (ali q (by simpa only [q,y0] using prices)) a19 z2 y9 w2 z6 z8 L2 z9 h7 (uin q y1 neg) (ugB q jR) y3 w1 y7 y2 z3 L1 y4 z4 J2 w7 h8
 ·by_contra! jR
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxJ (z:=q) (⟨amj q (by simpa only [q,y0] using prices),⟨fIU q gate.apT,payRN8h32G q (by simpa only [q,y0] using prices)⟩⟩) (Np q b.hz) w7 (NT q gate.nqFour76) (aQU q band) (adB q gate.short63) w8 (amy q j0) (amz q h6) (ad7 q gate.cross22) y9 z9 (HA q le_rfl) (cwE q (by simpa only [q,y0] using spduo)) (cwF q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) z7 h8 (ali q (by simpa only [q,y0] using prices)) j6 a9 a20 y6 y8 z2 z6 z8 h7 (uim q y1 pos) (amY q b.n3 j0) (ajp q b.n3 L6) y3 w1 y7 z1 y2 (EH q pos) z5 y4 w0 j4 M6
  ·exact lxK (z:=q) (⟨fIU q gate.apT,payRN8h32G q (by simpa only [q,y0] using prices)⟩) (Sx q gate.short41b) (amj q (by simpa only [q,y0] using prices)) (Np q b.hz) (NT q gate.nqFour76) (aQU q band) (adB q gate.short63) w7 (amy q j0) (amz q h6) (ad7 q gate.cross22) w8 z7 (HA q le_rfl) (cwE q (by simpa only [q,y0] using spduo)) (cwF q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) w6 h8 (ali q (by simpa only [q,y0] using prices)) j6 a9 a20 y6 y8 z2 y9 z6 z8 h7 (uin q y1 neg) (amY q b.n3 j0) (ajp q b.n3 L6) y3 w1 y7 z1 y2 z5 y4 w0 j4 M6
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp5 (z:=q) (⟨byo q (by simpa only [q,y0] using prices),dw2 q gate.blH⟩) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (cbp q (by simpa only [q,y0] using prices)) (bXr q (by simpa only [q,y0] using prices)) (crf q (by simpa only [q,y0] using prices)) (aDJ q band) (aIz q band) (aQU q band) (Nb q gate.crossEven73x77) (NT q gate.nqFour76) (abq q gate.crossRear9) j7 L2 w8 (HA q (le_refl 0)) j5 z7 (u4b q (by simpa only [q,y0] using prices)) (aPa q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) (aPb q (by simpa only [q,y0] using prices)) J6 (u2A q geo.tr.1) (brg q band) (aNn q geo.tr.2) (bdE q band) (bAd q band) (bP1 q band) (aAZ q band) (aPc q (by simpa only [q,y0] using prices)) z2 w2 z1 z3 w0 (u2E q (by simpa only [q,y0] using prices)) z4 z5 H1 (bAG q (by simpa only [q,y0] using prices)) (bia q band) a12 a13 y6 y8 y9 z6 z8 z9 (uim q y1 pos) (umf q badR) (ugj q badL) y3 w1 y7 y2 (EH q pos) y4 w7 p0
  ·exact fp6 (z:=q) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) y6 (bXr q (by simpa only [q,y0] using prices)) (crf q (by simpa only [q,y0] using prices)) S2 (aIz q band) (dxl q gate.cross145030) (bN7 q (by simpa only [q,mul_zero,add_zero] using prices)) (cbp q (by simpa only [q,mul_zero,add_zero] using prices)) y8 j5 (aPb q (by simpa only [q,y0] using prices)) (afG q geo.tr.2) j7 (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (acQ q geo.tr.1) w8 (HA q (le_refl 0)) z7 w6 H1 (u4b q (by simpa only [q,y0] using prices)) (aPa q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) (brg q band) (bdE q band) (bAd q band) (bP1 q band) (aAZ q band) (aPc q (by simpa only [q,y0] using prices)) y9 z1 w0 (u2E q (by simpa only [q,y0] using prices)) (bAG q (by simpa only [q,y0] using prices)) (bQa q (by simpa only [q,y0] using prices)) (bia q band) a12 a13 z2 w2 z6 z8 L2 z9 (uin q y1 neg) (umf q badR) (ugj q badL) y3 w1 y7 y2 z3 L1 y4 z4 w7 p0
theorem l35 {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 32 d->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 32 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 32 d C S74->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 32 d C->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have K5:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have H2:=(band.cut32x73 rfl).2
 have y1:=aeP.1.1
 norm_num at y1
 have p6:=aeP.1.2
 norm_num at p6
 have L7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a27:=btx q fit.size
 have a35:=aAe q fit.volume
 have y6:=TZ q b.kJ
 have j3:=ue8 q r.r3
 have y8:=TC q b.kM
 have p5:=ud8 q r.r0
 have p7:=uen q r.r4
 have z2:=ueo q b.p11
 have y9:=Sm q b.lG
 have p2:=ueE q r.r6
 have z6:=umC q jS
 have z8:=uon q mn
 have z9:=upJ q H2
 have h7:=edC q p6
 have D7:=u1h q b.cor
 have S0:=unh q r.bn
 have w8:=QY q band.cc
 have y3:=Tq q r.dn
 have L9:=ujr q L7
 have w3:=HA q r.tn
 have H4:=ugu q r.ht
 have y7:=udy q r.un
 have j8:=ufd q r.ha
 have z1:=RL q band.cap
 have j9:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have z5:=UK q b.p8
 have z7:=QG q band.xx
 have w6:=Ql q b.kU
 have w9:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z4:=Ot q b.n3
 have j4:=bQx q prices
 have Q4:=f9H q TF
 have Q5:=f9K q TF
 have H1:=bQy q prices
 have M2:=lTz q TF
 have K0:=ejk q TF
 have J2:=fry q TF
 have w7:=bxI q prices
 have p0:=uyt q prices
 have K1:=hM4 q TF
 have h8:=ee6 q TF
 have L0:=u4b q prices
 have J7:=bgH q prices
 have G6:=fsU q TF
 have J9:=uwt q band
 have G7:=u4R q K5
 have G8:=u4S q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqk (z:=q) (bNV q prices) (aZP q mv.dn mv.tn (j2 mv.dn jR)) (bFs q prices) (aPc q prices) (NT q gate.nqFour76) (afA q gate.cross15) (aPb q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (QY q band.cc) (QG q band.xx) (u4S q band) (Lc q gate.crossFour73) z9 (u2E q prices) (cws q prices) (aPa q prices) (ali q prices) y8 y3 (bQa q prices) J9 a10 a19 a35 y6 j3 p5 p7 p2 z6 z8 (uim q y1 pos) (ahl q mv.dn mv.tn (j2 mv.dn jR)) H4 y7 j8 z1 j9 y2 z3 y4 w0 z4 L0
  ·exact fql (z:=q) (bNV q prices) (aZP q mv.dn mv.tn (j2 mv.dn jR)) (bFs q prices) (aPc q prices) (NT q gate.nqFour76) (afA q gate.cross15) (aPb q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (QY q band.cc) (QG q band.xx) (u4S q band) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (Lc q gate.crossFour73) z9 (u2E q prices) (cws q prices) (aPa q prices) (ali q prices) y3 (bQa q prices) J9 a10 a19 a35 y6 j3 p5 p7 p2 z6 z8 (uin q y1 neg) (ahl q mv.dn mv.tn (j2 mv.dn jR)) H4 y7 j8 z1 j9 y2 z3 y4 w0 z4 L0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lGS (z:=q) a19 y6 y8 z2 y9 z6 z8 z9 h7 (uim q y1 pos) (ugb q jR) D7 y3 y7 z1 y2 z5 w0 z4 w7 h8
  ·exact lGT (z:=q) a19 y6 y8 z2 y9 z6 h7 (uin q y1 neg) (ugb q jR) D7 w8 y3 y7 z1 y2 z5 z7 w0 z4 w7 h8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lGU (z:=q) (u1h q b.cor) (bNY q prices) (bNZ q prices) (amj q prices) (aWA q prices) (cOO q TF) (du6 q TF) (bym q prices) (byo q prices) (ali q prices) (aPb q prices) (dFm q TF) (enj q TF) (dvP q TF) a10 (Lc q gate.crossFour73) a19 a27 y6 y8 z2 y9 z6 z8 z9 h7 (uim q y1 pos) S0 w8 y3 L9 w3 y7 z1 y2 (EH q pos) z5 z7 w6 w9 y4 w0 z4 j4 Q4 Q5 H1 M2 K0 J2 w7 p0 K1 h8 J7 G6 J9 G7 G8 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lGV (z:=q) (uon q mn) (uoP q b.r1) (upJ q H2) (byx q prices) (ujr q L7) (bNY q prices) (amj q prices) (aWA q prices) (cOO q TF) (du6 q TF) (OS q b.lH) (uhS q b.mI) (ug5 q rfl) (bym q prices) (byo q prices) (ali q prices) (dFm q TF) (dvP q TF) a10 (Lc q gate.crossFour73) a19 a27 y6 y8 z2 y9 z6 h7 (uin q y1 neg) S0 w8 y3 w3 y7 z1 y2 z5 z7 w6 y4 w0 z4 j4 Q4 Q5 H1 M2 K0 J2 w7 p0 K1 h8 J7 G6 J9 G7 G8 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm y5
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have H2:=(band.cut32x73 rfl).2
   have y1:=aeP.1.1
   norm_num at y1
   have p6:=aeP.1.2
   norm_num at p6
   have L7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a9:=aeZ q gate.crossPlus73
   have a11:=Lc q gate.crossFour73
   have a17:=aek q y5
   have a46:=bHF q fit.high
   have y6:=TZ q b.kJ
   have j3:=ue8 q r.r3
   have y8:=TC q b.kM
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have p2:=ueE q r.r6
   have z6:=umC q jS
   have z9:=upJ q H2
   have h7:=edC q p6
   have h4:=uft q boost0
   have w8:=QY q band.cc
   have y3:=Tq q r.dn
   have H8:=uiY q bound
   have L3:=uid q gm
   have L9:=ujr q L7
   have w3:=HA q r.tn
   have H4:=ugu q r.ht
   have y7:=udy q r.un
   have H5:=ug3 q jn
   have z1:=RL q band.cap
   have h5:=uge q lm
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z5:=UK q b.p8
   have z7:=QG q band.xx
   have w9:=ug5 q rfl
   have y4:=Ss q b.n0
   have w0:=O2 q b.n1
   have z4:=Ot q b.n3
   have Q4:=f9H q TF
   have Q5:=f9K q TF
   have K0:=ejk q TF
   have F0:=lU1 q TF
   have K1:=hM4 q TF
   have h8:=ee6 q TF
   have J7:=bgH q prices
   have G6:=fsU q TF
   have J9:=uwt q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGW (z:=q) (anK q y5) (auL q y5) (bNZ q prices) (cOO q TF) (du6 q TF) (ali q prices) (a5e q prices) (az5 q y5) (a2a q y5) (aMZ q y5) (aHe q y5) (aHf q y5) (anP q bad4) (am8 q y5) (afG q geo.tr.2) (aDJ q band) (aIz q band) (ain q bad6) (uz4 q r.r5) (aGa q bad9) (az7 q bad11) (enj q TF) (dvP q TF) (uk5 q r.r7) (af5 q y5) (usA q geo.tr.2) (u2A q geo.tr.1) (aAZ q band) (by change (23068672+((-12)*q.x10+((-44)*q.x14+((-27)*q.x15+((-60)*q.x17+(16*q.x18+((-22)*q.x19+((-120)*q.x4+((-112)*q.x5+52*q.x6)))))))))<=0;dsimp only [q];unfold afU at le;linarith only [le]) (dFm q TF) (Ql q b.kU) (Vj q b.p12) (uoP q b.r1) (ujf q b.mI) (VB q b.lH) (umJ q ln) (aPo q bad2) (Sm q b.lG) p2 z3 (atm q mv.Ov.lphi) (urv q mv.Ov.ldeg) (ufd q r.ha) (ufe q r.sn) (aba q gate.crossFour68) (acQ q geo.tr.1) (bP2 q band) (cT7 q band) (aJW q band) (aRd q band) (uon q (by have v75:=band.mn;norm_num at v75;exact v75)) (dEd q TF) (Sx q gate.short41b) (bAc q band) (cwh q band) (ara q bad5) (aiR q bad3) (aLU q bad0) a9 (Lc q gate.crossFour73) a17 a46 y6 j3 y8 p5 p7 z6 z9 h7 (uim q y1 pos) h4 w8 y3 H8 L3 w3 H4 y7 H5 z1 h5 y2 (EH q pos) z5 z7 y4 w0 z4 Q4 Q5 K0 F0 K1 h8 J7 G6 J9
   ·exact lGX (z:=q) (bNZ q prices) (cOO q TF) (du6 q TF) (ali q prices) (a5e q prices) (az5 q y5) (a2a q y5) (aMZ q y5) (aHe q y5) (anK q y5) (am8 q y5) (igq q TF) (bsr q band) (aDJ q band) z9 (af5 q y5) (az7 q bad11) (enj q TF) (dvP q TF) (iju q TF) (eoA q band) (umJ q ln) (dFm q TF) (aPo q bad2) (Ql q b.kU) (bm6 q band) (aJW q band) (aRd q band) z4 (aiR q bad3) (dEd q TF) (cwh q band) (ara q bad5) (aLU q bad0) (ain q bad6) a9 (Lc q gate.crossFour73) a17 a46 y6 j3 y8 p5 p7 p2 z6 h7 (uin q y1 neg) h4 w8 y3 H8 L3 L9 w3 H4 y7 H5 z1 h5 y2 z3 z5 z7 w9 y4 w0 Q4 Q5 K0 K1 h8 J7 G6 J9
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have H2:=(band.cut32x73 rfl).2
   have y1:=aeP.1.1
   norm_num at y1
   have p6:=aeP.1.2
   norm_num at p6
   have a8:=afA q gate.cross15
   have a17:=aek q y5
   have a19:=Sx q gate.short41b
   have a43:=aAf q fit.aoy
   have y6:=TZ q b.kJ
   have j3:=ue8 q r.r3
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have p2:=ueE q r.r6
   have z6:=umC q jS
   have z8:=uon q mn
   have z9:=upJ q H2
   have h7:=edC q p6
   have h4:=uft q boost0
   have w8:=QY q band.cc
   have y3:=Tq q r.dn
   have S9:=ulq q jt
   have H4:=ugu q r.ht
   have y7:=udy q r.un
   have J0:=uiE q gn
   have j8:=ufd q r.ha
   have h5:=uge q lm
   have j9:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z5:=UK q b.p8
   have z7:=QG q band.xx
   have M3:=lTG q TF
   have J2:=fry q TF
   have h8:=ee6 q TF
   have G6:=fsU q TF
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGY (z:=q) (amj q prices) (a5d q prices) (aWA q prices) (a5e q prices) (aar q gate.cross3) w8 j8 (RL q band.cap) j9 z7 (Ot q b.n3) (H6 q fit.low) (dEd q TF) (uwt q band) (Lc q gate.crossFour73) (TC q b.kM) p2 z3 (ug5 q rfl) (Ss q b.n0) (ejk q TF) (j1 q fit.range) (fyb q TF rfl) (ali q prices) (ug3 q jn) a8 a17 a19 a43 y6 j3 p5 p7 z6 z8 z9 h7 (uim q y1 pos) (ugM q jR) h4 y3 S9 H4 y7 J0 h5 y2 (EH q pos) z5 M3 J2 h8 G6
   ·exact lGZ (z:=q) (uon q mn) (upJ q H2) (ujr q L7) (amj q prices) (a5d q prices) (aWA q prices) (cOO q TF) (bQx q prices) (a5e q prices) (aar q gate.cross3) (RL q band.cap) (Ot q b.n3) (H6 q fit.low) (dEd q TF) (aba q gate.crossFour68) (uwt q band) (Lc q gate.crossFour73) (TC q b.kM) z5 (ug5 q rfl) (Ss q b.n0) (ejk q TF) (j1 q fit.range) (fyb q TF rfl) (ali q prices) (ug3 q jn) a8 a17 a19 a43 y6 j3 p5 p7 p2 z6 h7 (uin q y1 neg) (ugM q jR) h4 w8 y3 S9 H4 y7 J0 j8 h5 j9 y2 z3 z7 M3 J2 h8 G6
theorem mJa {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 32 d->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 32 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 32 d C S74->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 32 d C->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have H2:=(band.cut32x73 rfl).2
 have y1:=aeP.1.1
 norm_num at y1
 have p6:=aeP.1.2
 norm_num at p6
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have y6:=TZ q b.kJ
 have y8:=TC q b.kM
 have j7:=Vj q b.p12
 have z2:=ueo q b.p11
 have D6:=uwd q b.r2
 have y9:=Sm q b.lG
 have w2:=VJ q b.r0
 have z6:=umC q jS
 have z8:=uon q mn
 have K6:=uoP q b.r1
 have L2:=uiz q b.r3
 have z9:=upJ q H2
 have C4:=fnc q b.s
 have y3:=Tq q (le_refl 0)
 have w1:=ui6 q ht
 have y7:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j5:=VB q b.lH
 have z5:=UK q b.p8
 have L1:=uhS q b.mI
 have w6:=Ql q b.kU
 have D8:=uuE q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z4:=Ot q b.n3
 have j4:=bQx q (by simpa only [q,y0] using prices)
 have J3:=bAG q (by simpa only [q,y0] using prices)
 have H1:=bQy q (by simpa only [q,y0] using prices)
 have Q6:=i8N q (by simpa only [q,y0] using TF) rfl (by norm_num [q])
 have C8:=i8R q (by simpa only [q,y0] using spduo)
 have L4:=eeZ q (by simpa only [q,y0] using TF)
 have w7:=bxI q (by simpa only [q,y0] using prices)
 have p0:=uyt q (by simpa only [q,y0] using prices)
 have p3:=u2E q (by simpa only [q,y0] using prices)
 have S2:=uws q geo.tr.1
 have J6:=usA q geo.tr.2
 have X4:=hKw q
 have j6:=u7N q band
 have H7:=uvs q geo.tr.1
 have h9:=u0M q geo.tr.2
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxL (z:=q) (amj q (by simpa only [q,y0] using prices)) (bXo q (by simpa only [q,mul_zero,add_zero] using TF)) (Np q b.hz) (NT q gate.nqFour76) j5 p3 (aPa q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) (aPc q (by simpa only [q,mul_zero,add_zero] using prices)) (ad7 q gate.cross22) J6 (u2A q geo.tr.1) (cag q band) z4 y9 z9 w7 j6 a8 a19 y6 y8 z2 z6 z8 (uim q y1 pos) (ugS q jR) y3 w1 y7 z1 y2 (EH q pos) z5 y4 j4 H1 L4
  ·exact lxM (z:=q) (amj q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) (bXo q (by simpa only [q,mul_zero,add_zero] using TF)) (aQU q band) (QY q band.cc) (QG q band.xx) (Np q b.hz) p3 (aPa q (by simpa only [q,y0] using prices)) (fx6 q band) (cag q band) (bia q band) z4 z9 w7 j6 a8 a19 y6 y8 z2 y9 w2 z6 z8 (uin q y1 neg) (ugS q jR) y3 w1 y7 z1 y2 z3 y4 j4 H1 L4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxN (z:=q) (uoP q b.r1) (adB q gate.short63) (amj q (by simpa only [q,y0] using prices)) (aPb q (by simpa only [q,y0] using prices)) (bm6 q band) a9 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 z9 (uim q y1 pos) (uf9 q jR) y3 w1 y7 z1 y2 (EH q pos) z3 j5 z5 y4 w0 j4 J3 w7 j6 S2 h9
  ·exact lxO (z:=q) (adB q gate.short63) (amj q (by simpa only [q,y0] using prices)) (aPb q (by simpa only [q,y0] using prices)) (bm6 q band) a9 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 K6 z9 (uin q y1 neg) (uf9 q jR) y3 w1 y7 z1 y2 z3 y4 w0 j4 J3 w7 j6 X4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxP (z:=q) (Nb q gate.crossEven73x77) (Sm q b.lG) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (RL q band.cap) a12 (ahs q jR) y6 y8 z2 z6 z8 z9 (uim q y1 pos) y3 w1 y7 y2 (EH q pos) z5 y4 z4 L4 w7 p0
  ·exact lxQ (z:=q) (Nb q gate.crossEven73x77) (Sm q b.lG) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (RL q band.cap) a12 (ahs q jR) y6 y8 z2 w2 z6 z8 z9 (uin q y1 neg) y3 w1 y7 y2 z3 z5 y4 z4 L4 w7 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxS (z:=q) (uoP q b.r1) (amj q (by simpa only [q,y0] using prices)) (UK q b.p8) (Ot q b.n3) (bQy q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) a8 a9 a18 a19 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 z9 (uim q y1 pos) (ugA q jR) y3 w1 y7 z1 y2 (EH q pos) z3 j5 y4 w0 j4 L4 w7 p3 j6 S2 J6
  ·exact lxT (z:=q) (amj q (by simpa only [q,y0] using prices)) (Ot q b.n3) (bQy q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) a8 a9 a18 a19 a20 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugA q jR) y3 w1 y7 z1 y2 z3 y4 w0 j4 L4 w7 p3 j6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxU (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (byo q (by simpa only [q,y0] using prices)) (aQU q band) (aPc q (by simpa only [q,mul_zero,add_zero] using prices)) (NT q gate.nqFour76) (abq q gate.crossRear9) (bXo q (by simpa only [q,mul_zero,add_zero] using TF)) L4 (QY q band.cc) (QG q band.xx) (cT8 q band) a12 (HA q le_rfl) (aPb q (by simpa only [q,y0] using prices)) H1 p0 y9 w0 w7 (cUn q (by simpa only [q,y0] using TF)) j6 (bPZ q band) (Lc q gate.crossFour73) y6 y8 z2 z6 z8 z9 (u3q q p6 pos) (uim q y1 pos) (ugL q jR) y3 w1 y7 z1 y2 (EH q pos) z5 D8 y4 j4 J3 Q6 p3
  ·exact lxV (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (byo q (by simpa only [q,y0] using prices)) (aQU q band) (bXo q (by simpa only [q,mul_zero,add_zero] using TF)) (aPc q (by simpa only [q,mul_zero,add_zero] using prices)) (abq q gate.crossRear9) L4 (cT8 q band) a12 (HA q le_rfl) (QY q band.cc) (QG q band.xx) (aPb q (by simpa only [q,y0] using prices)) H1 (cUn q (by simpa only [q,y0] using TF)) a13 p0 w0 w7 j6 (bPZ q band) (Lc q gate.crossFour73) y6 y8 z2 y9 w2 z6 z8 z9 (u6H q p6 neg) (uin q y1 neg) (ugL q jR) y3 w1 y7 z1 y2 z3 D8 y4 j4 J3 Q6 p3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxW (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (Ot q b.n3) z1 (cUn q (by simpa only [q,y0] using TF)) a12 y6 y8 z2 y9 z6 z8 z9 (u3q q p6 pos) (uim q y1 pos) (ugK q jR) y3 w1 y7 y2 z5 w6 D8 y4 Q6 L4 p0 p3
  ·exact lxX (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (Ot q b.n3) z1 (cUn q (by simpa only [q,y0] using TF)) a12 y6 y8 z2 y9 w2 z6 z8 z9 (u6H q p6 neg) (uin q y1 neg) (ugK q jR) y3 w1 y7 y2 z3 w6 D8 y4 Q6 L4 p0 p3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwW (z:=q) (Nb q gate.crossEven73x77) (Sm q b.lG) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (RL q band.cap) a12 y6 y8 z2 z6 z8 z9 (uim q y1 pos) (ugJ q jR) y3 w1 y7 y2 (EH q pos) z5 y4 z4 L4 w7 p0
  ·exact lwX (z:=q) (Nb q gate.crossEven73x77) (Sm q b.lG) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (RL q band.cap) a12 y6 y8 z2 w2 z6 z8 z9 (uin q y1 neg) (ugJ q jR) y3 w1 y7 y2 z3 z5 y4 z4 L4 w7 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwY (z:=q) (TZ q b.kJ) (Vj q b.p12) (ueo q b.p11) (uwd q b.r2) (VJ q b.r0) (uoP q b.r1) (amj q (by simpa only [q,y0] using prices)) (OS q b.lH) (UK q b.p8) (Np q b.hz) (aPa q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) a8 a9 a19 y8 y9 z6 z8 z9 (uim q y1 pos) (ugC q jR) y3 w1 y7 z1 y2 (EH q pos) j5 y4 z4 j4 H1 L4 w7 p3 j6 H7 J6
  ·exact lwZ (z:=q) (amj q (by simpa only [q,y0] using prices)) (Np q b.hz) (aPa q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) a8 a9 a19 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugC q jR) y3 w1 y7 z1 y2 z3 y4 z4 j4 H1 L4 w7 p3 j6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lw2 (z:=q) w0 (btm q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) a12 a13 z2 y9 w2 z6 z8 z9 (u3q q p6 pos) (uim q y1 pos) (ugE q jR) y3 w1 y7 y2 (EH q pos) z3 D8 y4 Q6 w7 p0 p3
  ·exact lw3 (z:=q) a12 a13 z2 w2 z6 z8 L2 z9 (uin q y1 neg) (ugE q jR) y3 w1 y7 z1 y2 z3 L1 y4 z4 w7 p0 p3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lC3 (z:=q) (uiz q b.r3) (bN7 q (by simpa only [q,y0] using prices)) (byx q (by simpa only [q,y0] using prices)) (uhS q b.mI) (Np q b.hz) (ali q (by simpa only [q,y0] using prices)) a19 y6 y8 z2 y9 w2 z6 z8 z9 (uim q y1 pos) (ugB q jR) y3 w1 y7 y2 z3 y4 z4 L4 w7
  ·exact lC4 (z:=q) (bN7 q (by simpa only [q,y0] using prices)) (byx q (by simpa only [q,y0] using prices)) (Np q b.hz) (ali q (by simpa only [q,y0] using prices)) a19 z2 y9 w2 z6 z8 L2 z9 (uin q y1 neg) (ugB q jR) y3 w1 y7 y2 z3 L1 y4 z4 L4 w7
 ·by_contra! jR
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lw4 (z:=q) (⟨⟨Np q b.hz,fIU q gate.apT⟩,⟨payRN8h32G q (by simpa only [q,y0] using prices),proofY185 q (by dsimp only[q];linarith only[pos])⟩⟩) (amj q (by simpa only [q,y0] using prices)) (amy q j0) a8 p3 (ali q (by simpa only [q,y0] using prices)) w6 (QY q band.cc) (QG q band.xx) (aRd q band) z9 z1 a9 (HA q le_rfl) (cwE q (by simpa only [q,y0] using spduo)) (cwF q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) J3 H1 (ajp q b.n3 L6) j4 w7 j6 a19 a20 y6 y8 z2 y9 z6 z8 (uim q y1 pos) C4 (amY q b.n3 j0) y3 w1 y7 y2 z5 y4 w0 C8
  ·exact lw5 (z:=q) (⟨fIU q gate.apT,payRN8h32G q (by simpa only [q,y0] using prices)⟩) (amj q (by simpa only [q,y0] using prices)) (Np q b.hz) (NT q gate.nqFour76) (amy q j0) a8 p3 (ali q (by simpa only [q,y0] using prices)) w6 (aRd q band) y9 z1 a9 (HA q le_rfl) (QY q band.cc) (QG q band.xx) (cwE q (by simpa only [q,y0] using spduo)) (cwF q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) z9 J3 H1 (ajp q b.n3 L6) j4 w7 j6 a19 a20 y6 y8 z2 w2 z6 z8 (uin q y1 neg) C4 (amY q b.n3 j0) y3 w1 y7 y2 z3 z5 y4 w0 C8
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp5 (z:=q) (⟨byo q (by simpa only [q,y0] using prices),dw2 q gate.blH⟩) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (cbp q (by simpa only [q,y0] using prices)) (bXr q (by simpa only [q,y0] using prices)) (crf q (by simpa only [q,y0] using prices)) (aDJ q band) (aIz q band) (aQU q band) (Nb q gate.crossEven73x77) (NT q gate.nqFour76) (abq q gate.crossRear9) j7 L2 (QY q band.cc) (HA q (le_refl 0)) j5 (QG q band.xx) (u4b q (by simpa only [q,y0] using prices)) (aPa q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) (aPb q (by simpa only [q,y0] using prices)) J6 (u2A q geo.tr.1) (brg q band) (aNn q geo.tr.2) (bdE q band) (bAd q band) (bP1 q band) (aAZ q band) (aPc q (by simpa only [q,y0] using prices)) z2 w2 z1 z3 w0 (u2E q (by simpa only [q,y0] using prices)) z4 z5 H1 (bAG q (by simpa only [q,y0] using prices)) (bia q band) a12 a13 y6 y8 y9 z6 z8 z9 (uim q y1 pos) (umf q badR) (ugj q badL) y3 w1 y7 y2 (EH q pos) y4 w7 p0
  ·exact fp6 (z:=q) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) y6 (bXr q (by simpa only [q,y0] using prices)) (crf q (by simpa only [q,y0] using prices)) S2 (aIz q band) (dxl q gate.cross145030) (bN7 q (by simpa only [q,mul_zero,add_zero] using prices)) (cbp q (by simpa only [q,mul_zero,add_zero] using prices)) y8 j5 (aPb q (by simpa only [q,y0] using prices)) (afG q geo.tr.2) j7 (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (acQ q geo.tr.1) (QY q band.cc) (HA q (le_refl 0)) (QG q band.xx) w6 H1 (u4b q (by simpa only [q,y0] using prices)) (aPa q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) (brg q band) (bdE q band) (bAd q band) (bP1 q band) (aAZ q band) (aPc q (by simpa only [q,y0] using prices)) y9 z1 w0 (u2E q (by simpa only [q,y0] using prices)) (bAG q (by simpa only [q,y0] using prices)) (bQa q (by simpa only [q,y0] using prices)) (bia q band) a12 a13 z2 w2 z6 z8 L2 z9 (uin q y1 neg) (umf q badR) (ugj q badL) y3 w1 y7 y2 z3 L1 y4 z4 w7 p0
theorem l36 {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr) (cut326:dAZ ((x 18-x 19)/2) (x 15-2*x 19) joint cr)
 {heavy:ℚ} (hHeavy:0<=heavy) (hL81:heavy<=x 5) (prices:(∀ d:jA,oU .g 32 d->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rich80:(∀ (d:jA) (c79:ℤ),aSr .g 32 d c79->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+c79*heavy))
 (aeP:ujI 32 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .psi db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 32 d C S74->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 32 d C->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have K5:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have H2:=(band.cut32x73 rfl).2
 have y1:=aeP.1.1
 norm_num at y1
 have p6:=aeP.1.2
 norm_num at p6
 have L7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a35:=aAe q fit.volume
 have y6:=TZ q b.kJ
 have j3:=ue8 q r.r3
 have y8:=TC q b.kM
 have j7:=Vj q b.p12
 have p5:=ud8 q r.r0
 have p7:=uen q r.r4
 have z2:=ueo q b.p11
 have y9:=Sm q b.lG
 have p2:=ueE q r.r6
 have z6:=umC q jS
 have z8:=uon q mn
 have z9:=upJ q H2
 have S5:=ury q ri
 have S0:=unh q r.bn
 have w8:=QY q band.cc
 have y3:=Tq q r.dn
 have L9:=ujr q L7
 have w3:=HA q r.tn
 have H4:=ugu q r.ht
 have y7:=udy q r.un
 have S3:=ujs q r.ixn
 have j8:=ufd q r.ha
 have z1:=RL q band.cap
 have j9:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j5:=VB q b.lH
 have z5:=UK q b.p8
 have L5:=ujf q b.mI
 have z7:=QG q band.xx
 have w6:=Ql q b.kU
 have w9:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z4:=Ot q b.n3
 have j4:=bQx q prices
 have J3:=bAG q prices
 have G0:=eBW q TF
 have w7:=bxI q prices
 have p0:=uyt q prices
 have D0:=drV q TF
 have L0:=u4b q prices
 have J7:=bgH q prices
 have p3:=u2E q prices
 have D1:=cM4 q TF
 have D2:=cM5 q TF
 have F5:=uml q geo.tr.1
 have J9:=uwt q band
 have G7:=u4R q K5
 have G8:=u4S q band
 have X9:=fx6 q band
 have C0:=brg q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqk (z:=q) (bNV q prices) (aZP q mv.dn mv.tn (j2 mv.dn jR)) (bFs q prices) (aPc q prices) (NT q gate.nqFour76) (afA q gate.cross15) (aPb q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (QY q band.cc) (QG q band.xx) (u4S q band) (Lc q gate.crossFour73) z9 (u2E q prices) (cws q prices) (aPa q prices) (ali q prices) y8 y3 (bQa q prices) J9 a10 a19 a35 y6 j3 p5 p7 p2 z6 z8 (uim q y1 pos) (ahl q mv.dn mv.tn (j2 mv.dn jR)) H4 y7 j8 z1 j9 y2 z3 y4 w0 z4 L0
  ·exact fql (z:=q) (bNV q prices) (aZP q mv.dn mv.tn (j2 mv.dn jR)) (bFs q prices) (aPc q prices) (NT q gate.nqFour76) (afA q gate.cross15) (aPb q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (QY q band.cc) (QG q band.xx) (u4S q band) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (Lc q gate.crossFour73) z9 (u2E q prices) (cws q prices) (aPa q prices) (ali q prices) y3 (bQa q prices) J9 a10 a19 a35 y6 j3 p5 p7 p2 z6 z8 (uin q y1 neg) (ahl q mv.dn mv.tn (j2 mv.dn jR)) H4 y7 j8 z1 j9 y2 z3 y4 w0 z4 L0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lG0 (z:=q) (⟨⟨byx q prices,⟨H4,y7⟩⟩,⟨Np q b.hz,⟨byo q prices,eoj q gate.aJN⟩⟩⟩) a8 a19 y6 y8 z2 y9 z6 z8 z9 (uim q y1 pos) (ugb q jR) y3 L9 w3 z1 y2 z5 w6 w9 w0 z4 p3
  ·exact hI7 (z:=q) (⟨⟨VJ q b.r0,⟨byx q prices,H4⟩⟩,⟨⟨y7,Np q b.hz⟩,⟨byo q prices,eoj q gate.aJN⟩⟩⟩) a8 a19 y6 y8 z2 y9 p2 z6 z8 z9 (uin q y1 neg) (ugb q jR) y3 L9 w3 S3 z1 y2 z3 w6 w9 w0 z4 p3
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lF1 (z:=q) (bNZ q prices) (amj q prices) (a5d q prices) (aWA q prices) (bym q prices) (byo q prices) (dus q TF) (ali q prices) (cwt q TF) (bFs q prices) (byx q prices) (aDJ q band) (aIz q band) (bXo q TF) (urv q r.r2) (NT q gate.nqFour76) (uwd q b.r2) (VJ q b.r0) (uoP q b.r1) z3 (Np q b.hz) (usA q geo.tr.2) (u2A q geo.tr.1) (bia q band) a8 (Lc q gate.crossFour73) a19 y6 y8 j7 z2 y9 z6 z8 z9 (u3q q p6 pos) (uim q y1 pos) S5 S0 w8 y3 L9 w3 y7 z1 y2 (EH q pos) j5 z5 L5 z7 w6 w9 y4 w0 z4 j4 J3 G0 w7 p0 D0 L0 J7 p3 D1 D2 J9 X9 G7 G8 C0 F5 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lF2 (z:=q) (⟨⟨⟨⟨uiz q b.r3,⟨aWA q prices,uhS q b.mI⟩⟩,⟨fBY q rich80,⟨dus q TF,proofY299 q hL81⟩⟩⟩,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩,⟨(by rcases cut326.2 with q81|⟨a81,b81|b81|b81⟩|q81|q81|q81|q81|q81;left;exact proofY372 q q81;right;left;exact ⟨proofY373 q a81,proofY374 q b81⟩;right;right;left;exact ⟨proofY373 q a81,proofY375 q b81⟩;right;right;right;left;exact ⟨proofY373 q a81,proofY376 q b81⟩;right;right;right;right;left;exact proofY377 q q81;right;right;right;right;right;left;exact proofY378 q q81;right;right;right;right;right;right;left;exact proofY379 q q81;right;right;right;right;right;right;right;left;exact ⟨proofY380 q q81.1,proofY381 q q81.2⟩;right;right;right;right;right;right;right;right;exact ⟨proofY382 q q81.1,proofY383 q q81.2⟩),proofCredit q b.n0 ⟨ht,jR⟩⟩⟩) (bNZ q prices) (amj q prices) (a5d q prices) (bym q prices) (byo q prices) (bXo q TF) (bFs q prices) (aDJ q band) (bsr q band) (byx q prices) (aJW q band) (ui6 q ht) H4 (Np q b.hz) (ali q prices) (cwt q TF) (aPc q prices) (NT q gate.nqFour76) (ad7 q gate.cross22) (VJ q b.r0) (bQb q TF) (aRd q band) a8 a9 (Lc q gate.crossFour73) a19 y6 y8 z2 y9 p2 z6 z8 z9 (u6H q p6 neg) (uin q y1 neg) S0 w8 y3 L9 w3 y7 S3 z1 y2 z3 z7 w6 w9 y4 w0 z4 j4 J3 G0 w7 p0 D0 L0 J7 p3 D1 D2 J9 G7 G8 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have y5:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·obtain⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,extra81,c64,c128,c32⟩:=js
    norm_num at cashmin
    have F7:JB+2*64<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl + 2*cashmin
    let q:iW:=⟨JB,back,lI,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have jS:=band.cutAll73 (by decide)
    norm_num at jS
    have H2:=(band.cut32x73 rfl).2
    have y1:=aeP.1.1
    norm_num at y1
    have p6:=aeP.1.2
    norm_num at p6
    have a17:=aek q y5
    have a27:=btx q fit.size
    have a46:=bHF q fit.high
    have y6:=TZ q b.kJ
    have j3:=ue8 q r.r3
    have y8:=TC q b.kM
    have p5:=ud8 q r.r0
    have p7:=uen q r.r4
    have p2:=ueE q r.r6
    have z6:=umC q jS
    have z8:=uon q mn
    have C3:=lh6 q F7
    have z9:=upJ q H2
    have h4:=uft q boost0
    have S8:=u3s q boostT
    have w8:=QY q band.cc
    have y3:=Tq q r.dn
    have H8:=uiY q bound
    have L3:=uid q gm
    have w3:=HA q r.tn
    have J0:=uiE q gn
    have j8:=ufd q r.ha
    have H5:=ug3 q jn
    have z1:=RL q band.cap
    have S1:=umJ q ln
    have h5:=uge q lm
    have j9:=ufe q r.sn
    have y2:=TM q b.p9
    have z3:=OS q b.lH
    have z5:=UK q b.p8
    have z7:=QG q band.xx
    have w6:=Ql q b.kU
    have y4:=Ss q b.n0
    have w0:=O2 q b.n1
    have z4:=Ot q b.n3
    have M8:=lUD q jetPay
    have N0:=lUH q jetPay
    have D0:=drV q TF
    have J7:=bgH q prices
    have p3:=u2E q prices
    have D1:=cM4 q TF
    have D2:=cM5 q TF
    have L8:=cpn q band
    have D9:=cNq q band
    have G9:=fxf q band
    by_contra! jR
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact lF7 (z:=q) (⟨⟨⟨⟨proofI11100_15751_410000000_9400_1629_42500_0_0 q badD,proofI11700_16596_410000000_10950_222_42500_0_0 q badE⟩,⟨proofK26H26X1 q jn fail80,⟨fBY q rich80,idU q rich80⟩⟩⟩,cdQ q band⟩,⟨(by rcases band.r81x1024x159 rfl with q81|q81|q81|q81;left;exact proofY277 q q81;right;left;exact proofY278 q q81;right;right;left;exact proofY279 q q81;right;right;right;exact proofY280 q q81),(by rcases band.r81x1024x199 rfl with q81|q81|q81|q81;left;exact proofY281 q q81;right;left;exact proofY282 q q81;right;right;left;exact proofY283 q q81;right;right;right;exact proofY284 q q81)⟩⟩) (amB q gate.crossEven73) (bNY q prices) (bNZ q prices) (a5d q prices) (aWA q prices) (du3 q TF) (fBQ q jetPay) (fBR q jetPay) (el5 q rich80) (bym q prices) (byo q prices) (fB2 q jetPay) (dus q TF) (bcx q bad4) (cPx q fail80) (cs8 q gate.aLp) (a5e q prices) (az5 q y5) (bhF q y5) (a2a q y5) (aMZ q y5) (NT q gate.nqFour76) (enK q band) (cuB q bad10) (az7 q bad11) (fDv q jetPay) (anK q y5) (am8 q y5) (aDJ q band) (aIz q band) (urv q r.r2) (atm q r.r1) (uz4 q r.r5) (uk5 q r.r7) J0 (ujf q b.mI) (fFZ q jetPay) (fF0 q jetPay) (fDj q jetPay) (fDm q jetPay) (fDp q jetPay) (fDq q jetPay) (u2A q geo.tr.1) (aAZ q band) (bsr q band) (af5 q y5) (ap8 q bad8) (Vj q b.p12) (uoP q b.r1) w6 (aGa q bad9) (bQb q TF) (bxI q prices) (uml q geo.tr.1) (acQ q geo.tr.1) (afG q geo.tr.2) (cT7 q band) (bP5 q band) (aRd q band) (umJ q ln) (ain q bad6) (f4N q jetPay) (f4O q jetPay) (cwt q TF) (VB q b.lH) (Sm q b.lG) j8 j9 (bdD q geo.tr.1) (aNn q geo.tr.2) (bia q band) (bAd q band) (ara q bad5) (aPn q bad1) (aiR q bad3) (aiI q bad7) a17 a27 a46 y6 j3 y8 p5 p7 p2 z6 z8 C3 z9 (u3q q p6 pos) (uim q y1 pos) h4 S8 w8 y3 H8 L3 w3 H5 z1 h5 y2 (EH q pos) z3 z5 z7 y4 w0 z4 M8 N0 D0 J7 p3 D1 D2 L8 D9
    ·exact lF8 (z:=q) (⟨⟨⟨⟨⟨⟨⟨proofI11100_15751_410000000_9400_1629_42500_0_0 q badD,proofI11700_16596_410000000_10950_222_42500_0_0 q badE⟩,⟨proofI11900_16877_410000000_9400_2814_42500_0_0 q badC,proofK19H19X1 q jn fail80⟩⟩,⟨⟨proofK22H22X1 q jn fail80,proofK26H26X1 q jn fail80⟩,⟨uiz q b.r3,az5 q y5⟩⟩⟩,⟨⟨⟨aHe q y5,u4b q prices⟩,⟨payTN8h32GT q rich80,proofY214 q hHeavy⟩⟩,⟨⟨proofY271 q (by have h81:=g0;norm_num at h81;rw[max_eq_left (le_of_lt neg)] at h81;dsimp only[q];linarith only[h81]),proofY272 q (by have h81:=m0 rfl;norm_num at h81;rw[max_eq_left (le_of_lt neg)] at h81;dsimp only[q];linarith only[h81])⟩,⟨proofY273 q (by dsimp only[q];linarith only[je rfl]),proofY299 q hL81⟩⟩⟩⟩,(by rcases band.v84 cash (c32 rfl) with q81|q81|q81|q81|q81|q81|q81|q81|q81;left;exact proofY360 q q81;right;left;exact proofY361 q q81;right;right;left;exact proofY362 q q81;right;right;right;left;exact ⟨proofY363 q q81.1,proofY364 q q81.2⟩;right;right;right;right;left;exact proofY365 q q81;right;right;right;right;right;left;exact ⟨proofY366 q q81.1,⟨proofY367 q q81.1,proofY368 q q81.2⟩⟩;right;right;right;right;right;right;left;exact proofY369 q q81;right;right;right;right;right;right;right;left;exact ⟨proofY366 q q81.1,⟨proofY367 q q81.1,proofY370 q q81.2⟩⟩;right;right;right;right;right;right;right;right;exact proofY371 q q81)⟩,⟨iqf q band,cdQ q band⟩⟩,⟨⟨(by rcases mv.Ov.sh with q81|q81;left;exact proofY160 q q81;right;exact proofY161 q q81),(by rcases cut326.2 with q81|⟨a81,b81|b81|b81⟩|q81|q81|q81|q81|q81;left;exact proofY372 q q81;right;left;exact ⟨proofY373 q a81,proofY374 q b81⟩;right;right;left;exact ⟨proofY373 q a81,proofY375 q b81⟩;right;right;right;left;exact ⟨proofY373 q a81,proofY376 q b81⟩;right;right;right;right;left;exact proofY377 q q81;right;right;right;right;right;left;exact proofY378 q q81;right;right;right;right;right;right;left;exact proofY379 q q81;right;right;right;right;right;right;right;left;exact ⟨proofY380 q q81.1,proofY381 q q81.2⟩;right;right;right;right;right;right;right;right;exact ⟨proofY382 q q81.1,proofY383 q q81.2⟩)⟩,⟨(by rcases band.r81x1024x199 rfl with q81|q81|q81|q81;left;exact proofY281 q q81;right;left;exact proofY282 q q81;right;right;left;exact proofY283 q q81;right;right;right;exact proofY284 q q81),(by rcases band.r83s192 rfl with q81|q81|q81|q81;left;exact proofY308 q q81;right;left;exact proofY309 q q81;right;right;left;exact proofY310 q q81;right;right;right;exact proofY311 q q81)⟩⟩⟩) (uwd q b.r2) (fDq q jetPay) (bNZ q prices) (aWA q prices) (du3 q TF) (uhS q b.mI) (fBQ q jetPay) (fBR q jetPay) (el5 q rich80) (fBY q rich80) (bym q prices) (byo q prices) (fB2 q jetPay) (dus q TF) (idU q rich80) (bcx q bad4) (cPx q fail80) (a5e q prices) (i45 q band cash (c32 rfl) (je rfl) g0 (m0 rfl) neg) (aLU q bad0) (bNh q r.hb) (ueo q b.p11) (VJ q b.r0) (ujs q r.ixn) (anK q y5) (bNV q prices) (fDG q prices) (bhF q y5) (a2a q y5) (aMZ q y5) (aIz q band) (cto q gate.cross145002) (izr q cut326.1) (enK q band) (fF7 q cash (c32 rfl) (je rfl) g0 (m0 rfl) neg) (ijA q cash (c32 rfl) (je rfl) g0 (m0 rfl) neg) (atm q r.r1) (uz4 q r.r5) (Sm q b.lG) z8 (uk5 q r.r7) z9 (ugu q r.ht) (VB q b.lH) (Np q b.hz) (bAG q prices) (bxI q prices) (aGa q bad9) (aPc q prices) (fFZ q jetPay) (fF0 q jetPay) (fDj q jetPay) (fDm q jetPay) (fDp q jetPay) (ifT q jetPay) (fDv q jetPay) (aUj q geo.tr.2) (aAZ q band) (aDJ q band) (bsr q band) (i44 q cash (c32 rfl) (je rfl) g0 (m0 rfl) neg) (dxl q gate.cross145030) (af5 q y5) (ap8 q bad8) (cuB q bad10) (az7 q bad11) (bQb q TF) (acQ q geo.tr.1) (cT7 q band) (aRd q band) (ain q bad6) (f4N q jetPay) (f4O q jetPay) (cwt q TF) D2 (i13 q jetPay) (bia q band) (bP1 q band) (bdE q band) (ara q bad5) (aPn q bad1) (aiR q bad3) (aiI q bad7) a17 a27 a46 y6 j3 y8 p5 p7 p2 z6 C3 (u6H q p6 neg) (uin q y1 neg) h4 S8 w8 y3 H8 L3 w3 J0 j8 H5 z1 S1 h5 j9 y2 z3 z5 z7 w6 y4 w0 z4 M8 N0 D0 J7 p3 D1 L8 D9 G9
   | d =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,extra81,c64,c128,c32⟩:=js
    norm_num at cashmin
    have X2:JB+64<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl + cashmin
    let q:iW:=⟨JB,back,lI,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have jS:=band.cutAll73 (by decide)
    norm_num at jS
    have H2:=(band.cut32x73 rfl).2
    have y1:=aeP.1.1
    norm_num at y1
    have p6:=aeP.1.2
    norm_num at p6
    have a9:=aeZ q gate.crossPlus73
    have a17:=aek q y5
    have a19:=Sx q gate.short41b
    have a20:=ajC q gate.wr72
    have a46:=bHF q fit.high
    have y6:=TZ q b.kJ
    have j3:=ue8 q r.r3
    have y8:=TC q b.kM
    have p5:=ud8 q r.r0
    have p7:=uen q r.r4
    have p2:=ueE q r.r6
    have Q2:=hEQ q X2
    have z6:=umC q jS
    have z8:=uon q mn
    have z9:=upJ q H2
    have h4:=uft q boost0
    have S8:=u3s q boostT
    have w8:=QY q band.cc
    have y3:=Tq q r.dn
    have H8:=uiY q bound
    have L3:=uid q gm
    have w3:=HA q r.tn
    have H4:=ugu q r.ht
    have y7:=udy q r.un
    have J0:=uiE q gn
    have j8:=ufd q r.ha
    have H5:=ug3 q jn
    have z1:=RL q band.cap
    have S1:=umJ q ln
    have h5:=uge q lm
    have j9:=ufe q r.sn
    have y2:=TM q b.p9
    have z3:=OS q b.lH
    have z5:=UK q b.p8
    have z7:=QG q band.xx
    have y4:=Ss q b.n0
    have z4:=Ot q b.n3
    have G0:=eBW q TF
    have L4:=eeZ q TF
    have N4:=lUW q jetPay
    have F1:=lUa q jetPay
    have N5:=lUb q jetPay
    have p0:=uyt q prices
    have J7:=bgH q prices
    have p3:=u2E q prices
    have D1:=cM4 q TF
    have D2:=cM5 q TF
    have L8:=cpn q band
    by_contra! jR
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact lF5 (z:=q) (⟨⟨⟨el5 q rich80,cuB q bad10⟩,⟨bcx q bad4,cPx q fail80⟩⟩,aAZ q band⟩) (fDO q jetPay) (bNZ q prices) (du3 q TF) (bym q prices) (byo q prices) (a5e q prices) (az5 q y5) (aMZ q y5) (drV q TF) (O2 q b.n1) (aGa q bad9) (bXo q TF) (anK q y5) (aDJ q band) (aIz q band) (af5 q y5) (ap8 q bad8) (az7 q bad11) a9 (atm q r.r1) (uk5 q r.r7) w3 z7 (bxI q prices) (aPa q prices) (fXI q jetPay) (usA q geo.tr.2) (u2A q geo.tr.1) S8 (fXJ q jetPay) (Ql q b.kU) w8 (afG q geo.tr.2) (aJW q band) (bP5 q band) (aRd q band) (f4J q jetPay) (f4K q jetPay) (Lc q gate.crossFour73) (VB q b.lH) (Sm q b.lG) (umJ q ln) (f4L q jetPay) (f4M q jetPay) (bQb q TF) (cwt q TF) (btm q prices) (Vj q b.p12) (ujf q b.mI) (urv q mv.Ov.ldeg) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))<=0;dsimp only [q];linarith only [mv.Ov.lq]) (uml q geo.tr.1) (brg q band) (bdD q geo.tr.1) (aNn q geo.tr.2) (bPZ q band) (ara q bad5) (aiR q bad3) (ain q bad6) (aiI q bad7) a17 a19 a20 y6 j3 y8 p5 p7 p2 Q2 z6 z8 z9 (u3q q p6 pos) (uim q y1 pos) h4 y3 H8 L3 y7 J0 j8 H5 z1 h5 j9 y2 (EH q pos) z3 z5 y4 z4 G0 L4 N4 F1 N5 p0 J7 p3 D1 D2 L8
    ·exact lF6 (z:=q) (⟨⟨⟨⟨⟨⟨proofI11100_15751_410000000_8600_2814_42500_0_0 q badF,proofI11100_15751_410000000_9400_1629_42500_0_0 q badD⟩,⟨proofI11700_16596_410000000_10950_222_42500_0_0 q badE,⟨proofI11900_16877_410000000_9400_2814_42500_0_0 q badC,proofI12500_17722_410000000_10800_1629_42500_0_0 q badH⟩⟩⟩,⟨⟨proofI12500_17722_410000000_9500_3555_42500_0_0 q badG,⟨proofK16H16X1 q jn fail80,proofK19H19X1 q jn fail80⟩⟩,⟨proofK22H22X1 q jn fail80,⟨proofK26H26X1 q jn fail80,proofK29H29X1 q jn fail80⟩⟩⟩⟩,⟨⟨⟨uiz q b.r3,uhS q b.mI⟩,⟨byo q prices,⟨idU q rich80,cuB q bad10⟩⟩⟩,⟨⟨aSR q y5,⟨proofY214 q hHeavy,proofY270 q (by dsimp only[q];linarith only[jd rfl])⟩⟩,⟨proofY271 q (by have h81:=g0;norm_num at h81;rw[max_eq_left (le_of_lt neg)] at h81;dsimp only[q];linarith only[h81]),⟨proofY272 q (by have h81:=m0 rfl;norm_num at h81;rw[max_eq_left (le_of_lt neg)] at h81;dsimp only[q];linarith only[h81]),proofY299 q hL81⟩⟩⟩⟩⟩,⟨(by rcases band.v84 cash (c32 rfl) with q81|q81|q81|q81|q81|q81|q81|q81|q81;left;exact proofY360 q q81;right;left;exact proofY361 q q81;right;right;left;exact proofY362 q q81;right;right;right;left;exact ⟨proofY363 q q81.1,proofY364 q q81.2⟩;right;right;right;right;left;exact proofY365 q q81;right;right;right;right;right;left;exact ⟨proofY366 q q81.1,⟨proofY367 q q81.1,proofY368 q q81.2⟩⟩;right;right;right;right;right;right;left;exact proofY369 q q81;right;right;right;right;right;right;right;left;exact ⟨proofY366 q q81.1,⟨proofY367 q q81.1,proofY370 q q81.2⟩⟩;right;right;right;right;right;right;right;right;exact proofY371 q q81),aAZ q band⟩⟩,⟨(by rcases gate.cross145030 with q81|q81;left;exact proofY172 q q81;right;exact proofY173 q q81),⟨(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩),(by rcases cut326.2 with q81|⟨a81,b81|b81|b81⟩|q81|q81|q81|q81|q81;left;exact proofY372 q q81;right;left;exact ⟨proofY373 q a81,proofY374 q b81⟩;right;right;left;exact ⟨proofY373 q a81,proofY375 q b81⟩;right;right;right;left;exact ⟨proofY373 q a81,proofY376 q b81⟩;right;right;right;right;left;exact proofY377 q q81;right;right;right;right;right;left;exact proofY378 q q81;right;right;right;right;right;right;left;exact proofY379 q q81;right;right;right;right;right;right;right;left;exact ⟨proofY380 q q81.1,proofY381 q q81.2⟩;right;right;right;right;right;right;right;right;exact ⟨proofY382 q q81.1,proofY383 q q81.2⟩)⟩⟩⟩) (Lc q gate.crossFour73) (bNY q prices) (bNZ q prices) (aWA q prices) (du3 q TF) (iih q jetPay) (el5 q rich80) (fBY q rich80) (bym q prices) (bcx q bad4) (cPx q fail80) (a5e q prices) (az5 q y5) (a2a q y5) (fDO q jetPay) (fF7 q cash (c32 rfl) (by dsimp only [q];linarith only [jd rfl,band.zn,cashlo]) g0 (m0 rfl) neg) (aPo q bad2) (O2 q b.n1) p3 (af5 q y5) (ap8 q bad8) (aGa q bad9) (az7 q bad11) (aPc q prices) (anK q y5) (am8 q y5) (aDJ q band) (bsr q band) (fXI q jetPay) (fXJ q jetPay) (ain q bad6) (f4J q jetPay) (f4K q jetPay) (Sm q b.lG) (Ql q b.kU) (bQb q TF) (btm q prices) (ali q prices) (f4L q jetPay) (f4M q jetPay) (bPZ q band) (bdE q band) (ara q bad5) (aPn q bad1) (aiR q bad3) (aLU q bad0) (aiI q bad7) a9 a17 a46 y6 j3 y8 p5 p7 p2 Q2 z6 (u6H q p6 neg) (uin q y1 neg) h4 S8 w8 y3 H8 L3 w3 H4 J0 j8 H5 z1 S1 h5 j9 y2 z3 z5 z7 y4 z4 G0 N4 N5 J7 D1 D2 L8
   | z =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,extra81,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:iW:=⟨JB,back,lI,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have jS:=band.cutAll73 (by decide)
    norm_num at jS
    have H2:=(band.cut32x73 rfl).2
    have y1:=aeP.1.1
    norm_num at y1
    have p6:=aeP.1.2
    norm_num at p6
    have a17:=aek q y5
    have a19:=Sx q gate.short41b
    have a20:=ajC q gate.wr72
    have a27:=btx q fit.size
    have a46:=bHF q fit.high
    have y6:=TZ q b.kJ
    have j3:=ue8 q r.r3
    have y8:=TC q b.kM
    have p5:=ud8 q r.r0
    have p7:=uen q r.r4
    have p2:=ueE q r.r6
    have z6:=umC q jS
    have z8:=uon q mn
    have z9:=upJ q H2
    have h4:=uft q boost0
    have w8:=QY q band.cc
    have y3:=Tq q r.dn
    have H8:=uiY q bound
    have L3:=uid q gm
    have w3:=HA q r.tn
    have y7:=udy q r.un
    have H5:=ug3 q jn
    have z1:=RL q band.cap
    have S1:=umJ q ln
    have h5:=uge q lm
    have y2:=TM q b.p9
    have z3:=OS q b.lH
    have z5:=UK q b.p8
    have z7:=QG q band.xx
    have w6:=Ql q b.kU
    have y4:=Ss q b.n0
    have w0:=O2 q b.n1
    have z4:=Ot q b.n3
    have G0:=eBW q TF
    have L4:=eeZ q TF
    have N2:=lUT q jetPay
    have p0:=uyt q prices
    have D0:=drV q TF
    have L0:=u4b q prices
    have J7:=bgH q prices
    have p3:=u2E q prices
    have D1:=cM4 q TF
    have D2:=cM5 q TF
    have L8:=cpn q band
    have D9:=cNq q band
    by_contra! jR
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact lF9 (z:=q) (aba q gate.crossFour68) (Lc q gate.crossFour73) (am8 q y5) (auL q y5) (az4 q y5) (bNV q prices) (bNY q prices) (amj q prices) (aWA q prices) (byo q prices) (fEU q jetPay) (dus q TF) (aPc q prices) (a5e q prices) (aSR q y5) (bhF q y5) (aHf q y5) (aM0 q y5) (avc q y5) (atm q r.r1) (uk5 q r.r7) (ugu q r.ht) (cUn q TF) (bXo q TF) (anK q y5) (afG q geo.tr.2) (aQU q band) w6 (bxI q prices) (ali q prices) (bQb q TF) (adB q gate.short63) (aGa q bad9) (aAZ q band) (acQ q geo.tr.1) (af5 q y5) (ap8 q bad8) (az7 q bad11) (NT q gate.nqFour76) (urv q r.r2) (uz4 q r.r5) (Vj q b.p12) (Sm q b.lG) (u3s q boostT) (ufd q r.ha) (ufe q r.sn) (VB q b.lH) (ujf q b.mI) (u2A q geo.tr.1) (cT7 q band) (uiE q gn) jf75 (i14 q jetPay) (f4R q jetPay) (btm q prices) (ara q bad5) (aiR q bad3) (aiI q bad7) a17 a19 a20 a27 a46 y6 j3 y8 p5 p7 p2 z6 z8 z9 (u3q q p6 pos) (uim q y1 pos) h4 w8 y3 H8 L3 y7 H5 z1 S1 h5 y2 (EH q pos) z3 z5 z7 y4 w0 z4 G0 L4 N2 p0 D0 L0 J7 p3 D1 D2 L8 D9
    ·exact lGa (z:=q) (am8 q y5) (auL q y5) (a5d q prices) (aWA q prices) (fEU q jetPay) (cwt q TF) (a5e q prices) (a2a q y5) (aHf q y5) (u4b q prices) (aDJ q band) (aIz q band) (anK q y5) (fDG q prices) (aQU q band) (bxI q prices) (ali q prices) (bQb q TF) (af5 q y5) (ap8 q bad8) (aGa q bad9) (az7 q bad11) (NT q gate.nqFour76) (amB q gate.crossEven73) jf75 (f4R q jetPay) (ara q bad5) (aiR q bad3) (aPo q bad2) (aLU q bad0) (ain q bad6) (aiI q bad7) a17 a27 a46 y6 j3 y8 p5 p7 p2 z6 (u6H q p6 neg) (uin q y1 neg) h4 w8 y3 H8 L3 w3 H5 z1 S1 h5 y2 z3 z5 z7 w6 y4 w0 z4 G0 N2 D0 J7 p3 D1 D2 L8 D9
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have p6:=aeP.1.2
   norm_num at p6
   have a8:=afA q gate.cross15
   have a17:=aek q y5
   have a19:=Sx q gate.short41b
   have y6:=TZ q b.kJ
   have N7:=bNh q r.hb
   have j3:=ue8 q r.r3
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have p2:=ueE q r.r6
   have z6:=umC q jS
   have z8:=uon q mn
   have S0:=unh q r.bn
   have h4:=uft q boost0
   have y3:=Tq q r.dn
   have S9:=ulq q jt
   have y7:=udy q r.un
   have J0:=uiE q gn
   have S3:=ujs q r.ixn
   have j8:=ufd q r.ha
   have z1:=RL q band.cap
   have h5:=uge q lm
   have j9:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have j4:=bQx q prices
   have M1:=lTn q TF
   have L4:=eeZ q TF
   have D0:=drV q TF
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lF3 (z:=q) (amj q prices) (a5d q prices) (aWA q prices) (a5e q prices) p5 p2 z3 (QY q band.cc) y2 (cM5 q TF) (ali q prices) (bQb q TF) (cM4 q TF) (uwt q band) j3 (HA q r.tn) (Ss q b.n0) (j1 q fit.range) (ug3 q jn) a8 a17 a19 y6 N7 p7 z6 z8 (u3q q p6 pos) (uim q y1 pos) (ugM q jR) S0 h4 y3 S9 y7 J0 S3 j8 z1 h5 j9 (EH q pos) j4 M1 L4 D0
   ·exact lF4 (z:=q) (ujr q L7) (amj q prices) (a5d q prices) (aWA q prices) (ug5 q rfl) (a5e q prices) (Lc q gate.crossFour73) (QY q band.cc) (Ql q b.kU) (cM5 q TF) (ali q prices) (bQb q TF) (cM4 q TF) (bQy q prices) (aba q gate.crossFour68) (bgH q prices) (uwt q band) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (HA q r.tn) (Ss q b.n0) (j1 q fit.range) (ug3 q jn) a8 a17 a19 y6 j3 p5 p7 p2 z6 z8 (u6H q p6 neg) (uin q y1 neg) (ugM q jR) S0 h4 y3 S9 y7 J0 j8 z1 h5 j9 y2 z3 j4 M1 L4 D0
theorem mJb {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 32 d->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 32 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 32 d C S74->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 32 d C->0<=d.total 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have H2:=(band.cut32x73 rfl).2
 have y1:=aeP.1.1
 norm_num at y1
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have y6:=TZ q b.kJ
 have y8:=TC q b.kM
 have j7:=Vj q b.p12
 have z2:=ueo q b.p11
 have D6:=uwd q b.r2
 have y9:=Sm q b.lG
 have w2:=VJ q b.r0
 have z6:=umC q jS
 have z8:=uon q mn
 have K6:=uoP q b.r1
 have L2:=uiz q b.r3
 have z9:=upJ q H2
 have y3:=Tq q (le_refl 0)
 have w1:=ui6 q ht
 have y7:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j5:=VB q b.lH
 have z5:=UK q b.p8
 have L1:=uhS q b.mI
 have w6:=Ql q b.kU
 have D8:=uuE q rfl
 have w9:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z4:=Ot q b.n3
 have j4:=bQx q (by simpa only [q,y0] using prices)
 have J3:=bAG q (by simpa only [q,y0] using prices)
 have H1:=bQy q (by simpa only [q,y0] using prices)
 have M5:=lT2 q (by simpa only [q,y0] using spduo) rfl
 have K9:=lTu q (by simpa only [q,y0] using TF) rfl (by norm_num [q])
 have S6:=lUj q (by simpa only [q,y0] using TF) rfl
 have w7:=bxI q (by simpa only [q,y0] using prices)
 have p0:=uyt q (by simpa only [q,y0] using prices)
 have L0:=u4b q (by simpa only [q,y0] using prices)
 have p3:=u2E q (by simpa only [q,y0] using prices)
 have F6:=uww q geo.tr.2
 have S2:=uws q geo.tr.1
 have J6:=usA q geo.tr.2
 have D5:=u2A q geo.tr.1
 have C2:=blA q geo.tr.1
 have j6:=u7N q band
 have H7:=uvs q geo.tr.1
 have h9:=u0M q geo.tr.2
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lw6 (z:=q) (amj q (by simpa only [q,y0] using prices)) (byx q (by simpa only [q,y0] using prices)) (aQU q band) (Np q b.hz) (aPa q (by simpa only [q,y0] using prices)) (bWD q (by simpa only [q,y0] using TF)) y9 z4 w7 (aJW q band) a8 a19 y6 y8 z2 z6 z8 z9 (uim q y1 pos) (ugS q jR) y3 w1 y7 z1 y2 (EH q pos) z5 w9 y4 j4 H1 S6
  ·exact lx8 (z:=q) (amj q (by simpa only [q,y0] using prices)) (byx q (by simpa only [q,y0] using prices)) (aQU q band) (QY q band.cc) (QG q band.xx) (Np q b.hz) (aPa q (by simpa only [q,y0] using prices)) (bWD q (by simpa only [q,y0] using TF)) z4 w7 (aJW q band) a8 a19 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugS q jR) y3 w1 y7 z1 y2 z3 w9 y4 j4 H1 S6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lx9 (z:=q) (amj q (by simpa only [q,y0] using prices)) K6 a18 (Np q b.hz) (HA q le_rfl) (QG q band.xx) (QY q band.cc) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(bm9 q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(bHr q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(bm9 q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(bHr q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | z=>exact(Or.inr ⟨(cea q J75 jf75 (by simpa only [q,y0] using jp75)),(ceb q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a9 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 z9 (uim q y1 pos) (uf9 q jR) y3 w1 y7 z1 y2 (EH q pos) z3 j5 z5 y4 w0 j4 J3 w7 j6 S2 h9
  ·exact lya (z:=q) (amj q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) a18 z5 w6 (Np q b.hz) (HA q le_rfl) (QY q band.cc) (QG q band.xx) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(bm9 q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(bHr q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(bm9 q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(bHr q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | z=>exact(Or.inr ⟨(cea q J75 jf75 (by simpa only [q,y0] using jp75)),(ceb q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a9 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 K6 z9 (uin q y1 neg) (uf9 q jR) y3 w1 y7 z1 y2 z3 j5 y4 w0 j4 J3 w7 C2 j6 D5 F6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyb (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (RL q band.cap) a12 (ahs q jR) y6 y8 z2 y9 z6 z8 z9 (uim q y1 pos) y3 w1 y7 y2 z5 w6 w9 y4 z4 S6 p0 p3
  ·exact lyc (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (RL q band.cap) a12 (ahs q jR) y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) y3 w1 y7 y2 z3 w6 w9 y4 z4 S6 p0 p3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lye (z:=q) (uoP q b.r1) (amj q (by simpa only [q,y0] using prices)) (UK q b.p8) a8 a9 a18 a19 a20 y6 y8 j7 z2 D6 y9 w2 z6 z8 z9 (uim q y1 pos) (ugA q jR) y3 w1 y7 z1 y2 (EH q pos) z3 j5 y4 w0 z4 j4 w7 p3 j6 S2 J6
  ·exact lyf (z:=q) (amj q (by simpa only [q,y0] using prices)) a8 a9 a18 a19 a20 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugA q jR) y3 w1 y7 z1 y2 z3 y4 w0 z4 j4 w7 p3 j6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyg (z:=q) (⟨amj q (by simpa only [q,y0] using prices),⟨byo q (by simpa only [q,y0] using prices),cbF q gate.aDA⟩⟩) (aPc q (by simpa only [q,mul_zero,add_zero] using prices)) (abq q gate.crossRear9) w2 z3 (bWD q (by simpa only [q,y0] using TF)) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(bm9 q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(bHr q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(bm9 q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(bHr q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | z=>exact(Or.inr ⟨(cea q J75 jf75 (by simpa only [q,y0] using jp75)),(ceb q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a12 y9 (HA q le_rfl) (aPb q (by simpa only [q,y0] using prices)) (QY q band.cc) (QG q band.xx) j4 H1 a13 w0 p0 j6 (dD4 q band) (Lc q gate.crossFour73) y6 y8 z2 z6 z8 z9 (uim q y1 pos) (ugL q jR) y3 w1 y7 z1 y2 (EH q pos) z5 D8 y4 J3 K9 w7 p3
  ·exact lyh (z:=q) (⟨amj q (by simpa only [q,y0] using prices),⟨byo q (by simpa only [q,y0] using prices),cbF q gate.aDA⟩⟩) (aPc q (by simpa only [q,mul_zero,add_zero] using prices)) (abq q gate.crossRear9) z5 w6 (bWD q (by simpa only [q,y0] using TF)) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(bm9 q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(bHr q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(bm9 q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(bHr q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | z=>exact(Or.inr ⟨(cea q J75 jf75 (by simpa only [q,y0] using jp75)),(ceb q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a12 (HA q le_rfl) (QY q band.cc) (QG q band.xx) (aPb q (by simpa only [q,y0] using prices)) j4 H1 a13 w0 p0 j6 (dD4 q band) (Lc q gate.crossFour73) y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugL q jR) y3 w1 y7 z1 y2 z3 D8 y4 J3 K9 w7 p3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyi (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (Ot q b.n3) a12 y6 y8 z2 y9 z6 z8 z9 (uim q y1 pos) (ugK q jR) y3 w1 y7 z1 y2 z5 w6 w9 y4 S6 p0 p3
  ·exact lyj (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (Ot q b.n3) a12 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugK q jR) y3 w1 y7 z1 y2 z3 w6 w9 y4 S6 p0 p3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyk (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (RL q band.cap) a12 y6 y8 z2 y9 z6 z8 z9 (uim q y1 pos) (ugJ q jR) y3 w1 y7 y2 z5 w6 w9 y4 z4 S6 p0 p3
  ·exact lyl (z:=q) (Nb q gate.crossEven73x77) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (RL q band.cap) a12 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugJ q jR) y3 w1 y7 y2 z3 w6 w9 y4 z4 S6 p0 p3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lym (z:=q) (amj q (by simpa only [q,y0] using prices)) y6 z2 z5 (bWD q (by simpa only [q,y0] using TF)) (ali q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (ad7 q gate.cross22) a8 a9 a19 y8 y9 z6 z8 z9 (uim q y1 pos) (ugC q jR) y3 w1 y7 z1 y2 (EH q pos) j5 w9 y4 z4 j4 H1 S6 w7 p3 j6 H7 J6
  ·exact lyn (z:=q) (amj q (by simpa only [q,y0] using prices)) (Np q b.hz) (aPa q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) a8 a9 a19 y6 y8 z2 y9 w2 z6 z8 z9 (uin q y1 neg) (ugC q jR) y3 w1 y7 z1 y2 z3 w9 y4 z4 j4 H1 S6 w7 p3 j6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyp (z:=q) a12 a13 z2 y9 w2 z6 z8 z9 (uim q y1 pos) (ugE q jR) y3 w1 y7 z1 y2 (EH q pos) z3 y4 w7 p0 p3
  ·exact lyq (z:=q) y9 w0 (btm q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) a12 a13 z2 w2 z6 z8 L2 z9 (uin q y1 neg) (ugE q jR) y3 w1 y7 y2 z3 L1 D8 y4 z4 K9 w7 p0 p3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lC6 (z:=q) (uiz q b.r3) (bN7 q (by simpa only [q,y0] using prices)) (byx q (by simpa only [q,y0] using prices)) (uhS q b.mI) (Np q b.hz) (ali q (by simpa only [q,y0] using prices)) a8 a19 y6 y8 z2 y9 w2 z6 z8 z9 (uim q y1 pos) (ugB q jR) y3 w1 y7 y2 z3 w9 y4 z4 S6 w7 L0
  ·exact lC7 (z:=q) (bN7 q (by simpa only [q,y0] using prices)) (byx q (by simpa only [q,y0] using prices)) (Np q b.hz) (ali q (by simpa only [q,y0] using prices)) a8 a19 z2 y9 w2 z6 z8 L2 z9 (uin q y1 neg) (ugB q jR) y3 w1 y7 y2 z3 L1 w9 y4 z4 S6 w7 L0
 ·by_contra! jR
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have h6:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have L6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyr (z:=q) (⟨fIU q gate.apT,payRN8h32G q (by simpa only [q,y0] using prices)⟩) (Sx q gate.short41b) (amj q (by simpa only [q,y0] using prices)) (Np q b.hz) (NT q gate.nqFour76) (aDJ q band) a18 (amy q j0) (amz q h6) (ad7 q gate.cross22) a8 p3 (ali q (by simpa only [q,y0] using prices)) w6 (QY q band.cc) (QG q band.xx) (aRd q band) y9 (HA q le_rfl) (cwE q (by simpa only [q,y0] using spduo)) (cwF q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) J3 H1 w7 j6 a9 a20 y6 y8 z2 z6 z8 z9 (uim q y1 pos) (amY q b.n3 j0) (ajp q b.n3 L6) y3 w1 y7 z1 y2 (EH q pos) z5 w9 y4 w0 j4 M5
  ·exact lys (z:=q) (⟨fIU q gate.apT,payRN8h32G q (by simpa only [q,y0] using prices)⟩) (Sx q gate.short41b) (amj q (by simpa only [q,y0] using prices)) (Np q b.hz) (NT q gate.nqFour76) (amy q j0) a8 p3 (ali q (by simpa only [q,y0] using prices)) w6 (aRd q band) (HA q le_rfl) (QY q band.cc) (QG q band.xx) (cwE q (by simpa only [q,y0] using spduo)) (cwF q (by simpa only [q,y0] using spduo)) (p1 q h6 b.n3) J3 H1 w7 j6 a9 a20 y6 y8 z2 y9 z6 z8 z9 (uin q y1 neg) (amY q b.n3 j0) (ajp q b.n3 L6) y3 w1 y7 z1 y2 z5 w9 y4 w0 j4 M5
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp5 (z:=q) (⟨byo q (by simpa only [q,y0] using prices),dw2 q gate.blH⟩) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) (cbp q (by simpa only [q,y0] using prices)) (bXr q (by simpa only [q,y0] using prices)) (crf q (by simpa only [q,y0] using prices)) (aDJ q band) (aIz q band) (aQU q band) (Nb q gate.crossEven73x77) (NT q gate.nqFour76) (abq q gate.crossRear9) j7 L2 (QY q band.cc) (HA q (le_refl 0)) j5 (QG q band.xx) L0 (aPa q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) (aPb q (by simpa only [q,y0] using prices)) J6 D5 (brg q band) (aNn q geo.tr.2) (bdE q band) (bAd q band) (bP1 q band) (aAZ q band) (aPc q (by simpa only [q,y0] using prices)) z2 w2 z1 z3 w0 (u2E q (by simpa only [q,y0] using prices)) z4 z5 H1 (bAG q (by simpa only [q,y0] using prices)) (bia q band) a12 a13 y6 y8 y9 z6 z8 z9 (uim q y1 pos) (umf q badR) (ugj q badL) y3 w1 y7 y2 (EH q pos) y4 w7 p0
  ·exact fp6 (z:=q) (aHc q (by simpa only [q,y0] using prices)) (amj q (by simpa only [q,y0] using prices)) y6 (bXr q (by simpa only [q,y0] using prices)) (crf q (by simpa only [q,y0] using prices)) S2 (aIz q band) (dxl q gate.cross145030) (bN7 q (by simpa only [q,mul_zero,add_zero] using prices)) (cbp q (by simpa only [q,mul_zero,add_zero] using prices)) y8 j5 (aPb q (by simpa only [q,y0] using prices)) (afG q geo.tr.2) j7 (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (acQ q geo.tr.1) (QY q band.cc) (HA q (le_refl 0)) (QG q band.xx) w6 H1 L0 (aPa q (by simpa only [q,y0] using prices)) (ali q (by simpa only [q,y0] using prices)) (brg q band) (bdE q band) (bAd q band) (bP1 q band) (aAZ q band) (aPc q (by simpa only [q,y0] using prices)) y9 z1 w0 (u2E q (by simpa only [q,y0] using prices)) (bAG q (by simpa only [q,y0] using prices)) (bQa q (by simpa only [q,y0] using prices)) (bia q band) a12 a13 z2 w2 z6 z8 L2 z9 (uin q y1 neg) (umf q badR) (ugj q badL) y3 w1 y7 y2 z3 L1 y4 z4 w7 p0
theorem l37 {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 32 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr) (cut326:dAZ ((x 18-x 19)/2) (x 15-2*x 19) joint cr)
 (prices:(∀ d:jA,oU .g 32 d->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 32 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 32 .skip db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 32 d C S74->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 32 d C->0<=d.total 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have K5:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have H2:=(band.cut32x73 rfl).2
 have y1:=aeP.1.1
 norm_num at y1
 have L7:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=afA q gate.cross15
 have a10:=aba q gate.crossFour68
 have a12:=aar q gate.cross3
 have a19:=Sx q gate.short41b
 have a35:=aAe q fit.volume
 have y6:=TZ q b.kJ
 have j3:=ue8 q r.r3
 have y8:=TC q b.kM
 have p5:=ud8 q r.r0
 have p7:=uen q r.r4
 have z2:=ueo q b.p11
 have y9:=Sm q b.lG
 have p2:=ueE q r.r6
 have z6:=umC q jS
 have z8:=uon q mn
 have z9:=upJ q H2
 have S5:=ury q ri
 have S0:=unh q r.bn
 have w8:=QY q band.cc
 have y3:=Tq q r.dn
 have L9:=ujr q L7
 have w3:=HA q r.tn
 have H4:=ugu q r.ht
 have y7:=udy q r.un
 have S3:=ujs q r.ixn
 have j8:=ufd q r.ha
 have z1:=RL q band.cap
 have j9:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have z5:=UK q b.p8
 have z7:=QG q band.xx
 have w6:=Ql q b.kU
 have w9:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z4:=Ot q b.n3
 have j4:=bQx q prices
 have J3:=bAG q prices
 have G1:=cVr q TF
 have Q9:=hLz q TF
 have N9:=lTt q TF
 have K7:=bWD q TF
 have w7:=bxI q prices
 have p0:=uyt q prices
 have G4:=cpN q TF
 have L0:=u4b q prices
 have K2:=dsS q TF
 have p3:=u2E q prices
 have X0:=fxr q TF
 have D3:=cM8 q TF
 have J9:=uwt q band
 have G7:=u4R q K5
 have G8:=u4S q band
 have C1:=lQo q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqk (z:=q) (bNV q prices) (aZP q mv.dn mv.tn (j2 mv.dn jR)) (bFs q prices) (aPc q prices) (NT q gate.nqFour76) (afA q gate.cross15) (aPb q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (QY q band.cc) (QG q band.xx) (u4S q band) (Lc q gate.crossFour73) z9 (u2E q prices) (cws q prices) (aPa q prices) (ali q prices) y8 y3 (bQa q prices) J9 a10 a19 a35 y6 j3 p5 p7 p2 z6 z8 (uim q y1 pos) (ahl q mv.dn mv.tn (j2 mv.dn jR)) H4 y7 j8 z1 j9 y2 z3 y4 w0 z4 L0
  ·exact fql (z:=q) (bNV q prices) (aZP q mv.dn mv.tn (j2 mv.dn jR)) (bFs q prices) (aPc q prices) (NT q gate.nqFour76) (afA q gate.cross15) (aPb q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (QY q band.cc) (QG q band.xx) (u4S q band) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (Lc q gate.crossFour73) z9 (u2E q prices) (cws q prices) (aPa q prices) (ali q prices) y3 (bQa q prices) J9 a10 a19 a35 y6 j3 p5 p7 p2 z6 z8 (uin q y1 neg) (ahl q mv.dn mv.tn (j2 mv.dn jR)) H4 y7 j8 z1 j9 y2 z3 y4 w0 z4 L0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHb (z:=q) (⟨⟨byx q prices,H4⟩,⟨Np q b.hz,⟨byo q prices,eoj q gate.aJN⟩⟩⟩) a8 a19 y6 y8 z2 y9 z6 z8 z9 (uim q y1 pos) (ugb q jR) y3 w3 y7 z1 y2 z5 w6 w0 z4 p3
  ·exact hI7 (z:=q) (⟨⟨VJ q b.r0,⟨byx q prices,H4⟩⟩,⟨⟨y7,Np q b.hz⟩,⟨byo q prices,eoj q gate.aJN⟩⟩⟩) a8 a19 y6 y8 z2 y9 p2 z6 z8 z9 (uin q y1 neg) (ugb q jR) y3 L9 w3 S3 z1 y2 z3 w6 w9 w0 z4 p3
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHc (z:=q) (⟨⟨⟨urv q r.r2,bNZ q prices⟩,⟨cs8 q gate.aLp,⟨proofY185 q (by dsimp only[q];linarith only[pos]),proofY45 q gate.aDA⟩⟩⟩,⟨cdQ q band,proofCredit q b.n0 ⟨ht,jR⟩⟩⟩) (bXr q prices) (amj q prices) (a5d q prices) (aWA q prices) (bym q prices) (byo q prices) (bgH q prices) (bFs q prices) (cbp q prices) (byx q prices) (bAc q band) (afG q geo.tr.2) (aIz q band) (abq q gate.crossRear9) (aRd q band) (Vj q b.p12) (uwd q b.r2) (VJ q b.r0) (uoP q b.r1) z3 (VB q b.lH) (ujf q b.mI) (acQ q geo.tr.1) (ali q prices) (aPc q prices) (NT q gate.nqFour76) (ad7 q gate.cross22) (aAZ q band) (aQU q band) L9 w9 (Np q b.hz) (aJW q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(bm9 q Pr (by dsimp only [q];linarith only[tc75]) tp75),(bHr q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(bm9 q Pr (by dsimp only [q];linarith only[tc75]) tp75),(bHr q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z=>exact(Or.inr ⟨(cea q J75 jf75 jp75),(ceb q J75 jf75 jp75)⟩)) a8 a10 a12 a19 y6 y8 z2 y9 z6 z8 z9 (uim q y1 pos) S5 S0 w8 y3 w3 y7 z1 y2 z5 z7 w6 y4 w0 z4 j4 J3 G1 Q9 N9 K7 w7 p0 G4 L0 K2 p3 X0 D3 J9 G7 G8 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lHd (z:=q) (⟨⟨byo q prices,cs8 q gate.aLp⟩,⟨cdQ q band,proofCredit q b.n0 ⟨ht,jR⟩⟩⟩) (bXr q prices) (amj q prices) (aWA q prices) (bym q prices) (bQy q prices) (bFs q prices) (byx q prices) (aIz q band) (Np q b.hz) (ali q prices) (aPc q prices) (ad7 q gate.cross22) (VJ q b.r0) (bgH q prices) (aRd q band) a8 a10 a12 a19 y6 y8 z2 y9 p2 z6 z8 z9 (uin q y1 neg) S0 w8 y3 L9 w3 y7 S3 z1 y2 z3 z7 w6 w9 y4 w0 z4 j4 J3 G1 Q9 K7 w7 p0 G4 L0 K2 p3 D3 J9 C1 G7 G8 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm y5
  constructor
  ·obtain⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,extra81,c64,c128,c32⟩:=js
    norm_num at cashmin
    obtain⟨aln,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl
    let q:iW:=⟨JB,back,lI,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,aln,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have jS:=band.cutAll73 (by decide)
    norm_num at jS
    have H2:=(band.cut32x73 rfl).2
    have y1:=aeP.1.1
    norm_num at y1
    have a11:=Lc q gate.crossFour73
    have a12:=aar q gate.cross3
    have a13:=amB q gate.crossEven73
    have a17:=aek q y5
    have y6:=TZ q b.kJ
    have j3:=ue8 q r.r3
    have y8:=TC q b.kM
    have p5:=ud8 q r.r0
    have p7:=uen q r.r4
    have z2:=ueo q b.p11
    have y9:=Sm q b.lG
    have p2:=ueE q r.r6
    have z6:=umC q jS
    have z8:=uon q mn
    have z9:=upJ q H2
    have h4:=uft q boost0
    have y3:=Tq q r.dn
    have H8:=uiY q bound
    have L3:=uid q gm
    have y7:=udy q r.un
    have H5:=ug3 q jn
    have z1:=RL q band.cap
    have S1:=umJ q ln
    have h5:=uge q lm
    have C5:=lh8 q trialCap
    have y2:=TM q b.p9
    have z3:=OS q b.lH
    have z5:=UK q b.p8
    have y4:=Ss q b.n0
    have z4:=Ot q b.n3
    have G1:=cVr q TF
    have M0:=lS7 q trialPay
    have p0:=uyt q prices
    have G4:=cpN q TF
    have L0:=u4b q prices
    have p3:=u2E q prices
    have D3:=cM8 q TF
    have L8:=cpn q band
    by_contra! jR
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact lHi (z:=q) (⟨⟨⟨⟨⟨aPn q bad1,⟨am8 q y5,bNY q prices⟩⟩,⟨aWA q prices,⟨bym q prices,byo q prices⟩⟩⟩,⟨⟨irj q gate.bhL,⟨fIV q gate.aM3,az5 q y5⟩⟩,⟨bhF q y5,⟨a2a q y5,aMZ q y5⟩⟩⟩⟩,enK q band⟩,⟨aDJ q band,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩⟩) (a5d q prices) (aLU q bad0) (aba q gate.crossFour68) (urv q r.r2) (atm q r.r1) (uz4 q r.r5) (Vj q b.p12) (VJ q b.r0) (uk5 q r.r7) (QY q band.cc) (ufd q r.ha) (ufe q r.sn) (VB q b.lH) (ujf q b.mI) (QG q band.xx) (ap8 q bad8) (anK q y5) (acQ q geo.tr.1) (aAZ q band) (aIz q band) (aJW q band) (af5 q y5) (aGa q bad9) (az7 q bad11) (ain q bad6) (ugu q r.ht) (by obtain⟨aln,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact bm9 q aln (by dsimp only [q];linarith only[trialCap]) trialPay) (bm6 q band) j3 H8 y4 G4 D3 (umJ q ln) (by obtain⟨aln,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact dEh q aln (by dsimp only [q];linarith only[trialCap]) trialPay) y9 p2 z3 (btm q prices) (ali q prices) (ara q bad5) (aPo q bad2) (bgH q prices) (uwt q band) (aiR q bad3) (aiI q bad7) a12 a13 a17 y6 y8 p5 p7 z6 z8 z9 (uim q y1 pos) h4 y3 L3 y7 H5 z1 h5 C5 y2 (EH q pos) z5 z4 G1 M0 p0
    ·exact lHj (z:=q) (⟨⟨⟨⟨⟨⟨⟨proofI11700_16596_410000000_10950_222_42500_0_0 q badE,proofI11900_16877_410000000_9400_2814_42500_0_0 q badC⟩,⟨proofI12500_17722_410000000_10800_1629_42500_0_0 q badH,proofI12500_17722_410000000_9500_3555_42500_0_0 q badG⟩⟩,⟨⟨proofK11H11X0 q jn y5,proofK16H16X0 q jn y5⟩,⟨proofK19H19X0 q jn y5,⟨proofK22H22X0 q jn y5,aPn q bad1⟩⟩⟩⟩,⟨⟨⟨uiz q b.r3,ufd q r.ha⟩,⟨ufe q r.sn,⟨uhS q b.mI,Ql q b.kU⟩⟩⟩,⟨⟨bym q prices,byo q prices⟩,⟨irj q gate.bhL,⟨cbG q gate.aBO,fIV q gate.aM3⟩⟩⟩⟩⟩,eoA q band⟩,⟨enK q band,(by rcases gate.cross145002 with q81|q81;left;exact proofY166 q q81;right;exact proofY167 q q81)⟩⟩,⟨⟨(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩),(by rcases cut326.2 with q81|⟨a81,b81|b81|b81⟩|q81|q81|q81|q81|q81;left;exact proofY372 q q81;right;left;exact ⟨proofY373 q a81,proofY374 q b81⟩;right;right;left;exact ⟨proofY373 q a81,proofY375 q b81⟩;right;right;right;left;exact ⟨proofY373 q a81,proofY376 q b81⟩;right;right;right;right;left;exact proofY377 q q81;right;right;right;right;right;left;exact proofY378 q q81;right;right;right;right;right;right;left;exact proofY379 q q81;right;right;right;right;right;right;right;left;exact ⟨proofY380 q q81.1,proofY381 q q81.2⟩;right;right;right;right;right;right;right;right;exact ⟨proofY382 q q81.1,proofY383 q q81.2⟩)⟩,⟨(by rcases band.r81x1024x159 rfl with q81|q81|q81|q81;left;exact proofY277 q q81;right;left;exact proofY278 q q81;right;right;left;exact proofY279 q q81;right;right;right;exact proofY280 q q81),(by rcases band.r81x2048x159 rfl with q81|q81|q81|q81;left;exact proofY285 q q81;right;left;exact proofY286 q q81;right;right;left;exact proofY287 q q81;right;right;right;exact proofY288 q q81)⟩⟩⟩) (bNY q prices) (a5d q prices) (aWA q prices) (a5e q prices) (az5 q y5) (aba q gate.crossFour68) (aGa q bad9) (anK q y5) (am8 q y5) (aDJ q band) (aIz q band) (O2 q b.n1) (ap8 q bad8) (az7 q bad11) (aJW q band) (bm6 q band) (aAZ q band) (af5 q y5) (ugu q r.ht) (ali q prices) (by obtain⟨aln,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact bm9 q aln (by dsimp only [q];linarith only[trialCap]) trialPay) (QY q band.cc) (QG q band.xx) (bgH q prices) (by obtain⟨aln,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact dEh q aln (by dsimp only [q];linarith only[trialCap]) trialPay) (ara q bad5) (aiR q bad3) (aPo q bad2) (aLU q bad0) (ain q bad6) (aiI q bad7) (Lc q gate.crossFour73) a12 a13 a17 y6 j3 y8 p5 p7 z2 y9 p2 z6 z8 z9 (uin q y1 neg) h4 y3 H8 L3 y7 H5 z1 S1 h5 C5 y2 z3 z5 y4 z4 G1 M0 p0 G4 L0 p3 D3 L8
   | d =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,extra81,c64,c128,c32⟩:=js
    norm_num at cashmin
    have X2:JB+64<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl + cashmin
    let q:iW:=⟨JB,back,lI,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have jS:=band.cutAll73 (by decide)
    norm_num at jS
    have H2:=(band.cut32x73 rfl).2
    have y1:=aeP.1.1
    norm_num at y1
    have a9:=aeZ q gate.crossPlus73
    have a12:=aar q gate.cross3
    have a17:=aek q y5
    have Q1:=urv q r.r2
    have y6:=TZ q b.kJ
    have j3:=ue8 q r.r3
    have y8:=TC q b.kM
    have K8:=uz4 q r.r5
    have j7:=Vj q b.p12
    have p5:=ud8 q r.r0
    have p7:=uen q r.r4
    have y9:=Sm q b.lG
    have p2:=ueE q r.r6
    have Q2:=hEQ q X2
    have z6:=umC q jS
    have z8:=uon q mn
    have Q3:=uk5 q r.r7
    have z9:=upJ q H2
    have N8:=hET q le
    have S5:=ury q ri
    have h4:=uft q boost0
    have S8:=u3s q boostT
    have y3:=Tq q r.dn
    have H8:=uiY q bound
    have L3:=uid q gm
    have H4:=ugu q r.ht
    have j8:=ufd q r.ha
    have H5:=ug3 q jn
    have z1:=RL q band.cap
    have S1:=umJ q ln
    have h5:=uge q lm
    have j9:=ufe q r.sn
    have y2:=TM q b.p9
    have z3:=OS q b.lH
    have j5:=VB q b.lH
    have z5:=UK q b.p8
    have L5:=ujf q b.mI
    have y4:=Ss q b.n0
    have w0:=O2 q b.n1
    have z4:=Ot q b.n3
    have M9:=lUE q jetPay
    have N1:=lUJ q jetPay
    have p0:=uyt q prices
    have G4:=cpN q TF
    have L0:=u4b q prices
    have K2:=dsS q TF
    have X0:=fxr q TF
    have D3:=cM8 q TF
    have J4:=uqG q geo.tr.1
    have L8:=cpn q band
    have G9:=fxf q band
    by_contra! jR
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact lHg (z:=q) (⟨⟨⟨⟨⟨bNY q prices,aWA q prices⟩,⟨bym q prices,byo q prices⟩⟩,⟨⟨irj q gate.bhL,fIV q gate.aM3⟩,⟨bhF q y5,a2a q y5⟩⟩⟩,enK q band⟩,⟨aDJ q band,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩⟩) (a5d q prices) (az5 q y5) (aMZ q y5) (aLU q bad0) (aba q gate.crossFour68) (atm q r.r1) (VJ q b.r0) (HA q r.tn) (udy q r.un) (ap8 q bad8) (aGa q bad9) (anK q y5) (am8 q y5) (aAZ q band) (aIz q band) (af5 q y5) (az7 q bad11) (aJW q band) H4 (by obtain⟨aln,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact bm9 q aln (by dsimp only [q];linarith only[trialCap]) trialPay) (bm6 q band) (by obtain⟨aln,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact dEh q aln (by dsimp only [q];linarith only[trialCap]) trialPay) (btm q prices) (ali q prices) (aPo q bad2) (bgH q prices) (QY q band.cc) (QG q band.xx) (ara q bad5) (aPn q bad1) (aiR q bad3) (ain q bad6) (aiI q bad7) a9 a12 a17 Q1 y6 j3 y8 K8 j7 p5 p7 y9 p2 Q2 z6 z8 Q3 z9 (uim q y1 pos) N8 S5 h4 S8 y3 H8 L3 j8 H5 z1 S1 h5 j9 y2 (EH q pos) z3 j5 z5 L5 y4 w0 z4 M9 N1 p0 G4 L0 K2 X0 D3 L8 G9 J4
    ·exact lHh (z:=q) (⟨⟨⟨⟨⟨⟨proofI11900_16877_410000000_9400_2814_42500_0_0 q badC,proofI12500_17722_410000000_10800_1629_42500_0_0 q badH⟩,⟨proofI12500_17722_410000000_9500_3555_42500_0_0 q badG,proofK11H11X0 q jn y5⟩⟩,⟨⟨proofK16H16X0 q jn y5,proofK19H19X0 q jn y5⟩,⟨proofK22H22X0 q jn y5,uiz q b.r3⟩⟩⟩,⟨⟨⟨uhS q b.mI,Ql q b.kU⟩,⟨byo q prices,cs8 q gate.aLp⟩⟩,⟨⟨irj q gate.bhL,cbG q gate.aBO⟩,⟨fIV q gate.aM3,a5e q prices⟩⟩⟩⟩,⟨eoA q band,(by rcases gate.cross145002 with q81|q81;left;exact proofY166 q q81;right;exact proofY167 q q81)⟩⟩,⟨⟨(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩),(by rcases cut326.2 with q81|⟨a81,b81|b81|b81⟩|q81|q81|q81|q81|q81;left;exact proofY372 q q81;right;left;exact ⟨proofY373 q a81,proofY374 q b81⟩;right;right;left;exact ⟨proofY373 q a81,proofY375 q b81⟩;right;right;right;left;exact ⟨proofY373 q a81,proofY376 q b81⟩;right;right;right;right;left;exact proofY377 q q81;right;right;right;right;right;left;exact proofY378 q q81;right;right;right;right;right;right;left;exact proofY379 q q81;right;right;right;right;right;right;right;left;exact ⟨proofY380 q q81.1,proofY381 q q81.2⟩;right;right;right;right;right;right;right;right;exact ⟨proofY382 q q81.1,proofY383 q q81.2⟩)⟩,⟨(by rcases band.r81x1024x159 rfl with q81|q81|q81|q81;left;exact proofY277 q q81;right;left;exact proofY278 q q81;right;right;left;exact proofY279 q q81;right;right;right;exact proofY280 q q81),(by rcases band.r81x2048x159 rfl with q81|q81|q81|q81;left;exact proofY285 q q81;right;left;exact proofY286 q q81;right;right;left;exact proofY287 q q81;right;right;right;exact proofY288 q q81)⟩⟩⟩) (Lc q gate.crossFour73) (bNY q prices) (a5d q prices) (aWA q prices) (udy q r.un) (bym q prices) (aLU q bad0) (aba q gate.crossFour68) (aGa q bad9) (anK q y5) (am8 q y5) (enz q TF) (bNV q prices) (az5 q y5) (aMZ q y5) (aDJ q band) (aIz q band) (enK q band) (ap8 q bad8) (az7 q bad11) (aJW q band) (bm6 q band) (aAZ q band) (af5 q y5) (aPa q prices) y9 (QY q band.cc) z5 (QG q band.xx) (btm q prices) (ali q prices) (aPo q bad2) (by obtain⟨aln,trialCap,trialPay⟩:=trialOK (by intro h;cases h) rfl;exact dEh q aln (by dsimp only [q];linarith only[trialCap]) trialPay) (bgH q prices) (ara q bad5) (aiR q bad3) (ain q bad6) (aiI q bad7) a12 a17 y6 j3 y8 p5 p7 p2 Q2 z6 z8 z9 (uin q y1 neg) h4 S8 y3 H8 L3 H4 j8 H5 z1 S1 h5 j9 y2 z3 y4 w0 z4 M9 N1 G4 L0 K2 D3 L8 G9
   | z =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,extra81,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:iW:=⟨JB,back,lI,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have jS:=band.cutAll73 (by decide)
    norm_num at jS
    have y1:=aeP.1.1
    norm_num at y1
    have a17:=aek q y5
    have y6:=TZ q b.kJ
    have j3:=ue8 q r.r3
    have y8:=TC q b.kM
    have p5:=ud8 q r.r0
    have p7:=uen q r.r4
    have z6:=umC q jS
    have D7:=u1h q b.cor
    have S5:=ury q ri
    have h4:=uft q boost0
    have S8:=u3s q boostT
    have w8:=QY q band.cc
    have y3:=Tq q r.dn
    have H8:=uiY q bound
    have L3:=uid q gm
    have j8:=ufd q r.ha
    have H5:=ug3 q jn
    have S1:=umJ q ln
    have h5:=uge q lm
    have j9:=ufe q r.sn
    have y2:=TM q b.p9
    have z5:=UK q b.p8
    have z7:=QG q band.xx
    have y4:=Ss q b.n0
    have G1:=cVr q TF
    have K7:=bWD q TF
    have N3:=lUV q jetPay
    have F2:=lU7 q jetPay
    have F3:=lVo q jetPay
    have p0:=uyt q prices
    have L0:=u4b q prices
    have p3:=u2E q prices
    by_contra! jR
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact lHk (z:=q) (⟨⟨⟨⟨urv q r.r2,uz4 q r.r5⟩,⟨bNZ q prices,⟨aPo q bad2,bym q prices⟩⟩⟩,⟨⟨irj q gate.bhL,az5 q y5⟩,⟨a2a q y5,⟨NT q gate.nqFour76,proofY185 q (by dsimp only[q];linarith only[pos])⟩⟩⟩⟩,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩) (bNY q prices) (a5d q prices) (aWA q prices) (cea q JB jf75 jetPay) (a5e q prices) (bhF q y5) (aIz q band) (aba q gate.crossFour68) (af5 q y5) (ap8 q bad8) (aGa q bad9) (az7 q bad11) (anK q y5) (am8 q y5) (aAZ q band) (aDJ q band) (u2A q geo.tr.1) (ugu q r.ht) (ceb q JB jf75 jetPay) (Sm q b.lG) (VJ q b.r0) (uqG q geo.tr.1) y8 (aar q gate.cross3) p5 (uon q (by have v75:=band.mn;norm_num at v75;exact v75)) (upJ q H2) h4 y3 (udy q r.un) (RL q band.cap) z5 (O2 q b.n1) (Ot q b.n3) (aiR q bad3) (cpN q TF) (fxr q TF) (cM8 q TF) (ueo q b.p11) (aPb q (by simpa only [q,add_zero,mul_zero,zero_add] using prices)) (umJ q ln) (Sx q gate.short41b) (btm q prices) (ali q prices) (uiE q gn) (f4S q JB jf75 jetPay) (Lc q gate.crossFour73) (dsS q TF) (aPn q bad1) (Vj q b.p12) (uk5 q r.r7) (VB q b.lH) (ujf q b.mI) (atm q mv.Ov.lphi) (bgH q prices) (ueE q r.r6) (OS q b.lH) (uwt q band) (uqG q geo.tr.1) (bPZ q band) (ara q bad5) (ain q bad6) (aiI q bad7) a17 y6 j3 p7 z6 (uim q y1 pos) D7 S5 S8 w8 H8 L3 j8 H5 h5 j9 y2 z7 y4 G1 K7 N3 p0 p3
    ·exact lHl (z:=q) (⟨⟨⟨⟨⟨⟨⟨proofI11900_16877_410000000_9400_2814_42500_0_0 q badC,proofI12500_17722_410000000_10800_1629_42500_0_0 q badH⟩,⟨proofI12500_17722_410000000_9500_3555_42500_0_0 q badG,proofK11H11X0 q jn y5⟩⟩,⟨⟨proofK16H16X0 q jn y5,proofK19H19X0 q jn y5⟩,⟨atm q mv.Ov.lphi,⟨uz4 q r.r5,Sm q b.lG⟩⟩⟩⟩,⟨⟨⟨uk5 q r.r7,uiz q b.r3⟩,⟨j8,j9⟩⟩,⟨⟨uhS q b.mI,bym q prices⟩,⟨cs8 q gate.aLp,⟨irj q gate.bhL,proofY45 q gate.aDA⟩⟩⟩⟩⟩,enK q band⟩,⟨(by rcases gate.cross145024 with q81|q81;left;exact proofY168 q q81;right;exact proofY169 q q81),(by rcases gate.cross145030 with q81|q81;left;exact proofY172 q q81;right;exact proofY173 q q81)⟩⟩,⟨⟨(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩),(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩,⟨(by rcases cut326.2 with q81|⟨a81,b81|b81|b81⟩|q81|q81|q81|q81|q81;left;exact proofY372 q q81;right;left;exact ⟨proofY373 q a81,proofY374 q b81⟩;right;right;left;exact ⟨proofY373 q a81,proofY375 q b81⟩;right;right;right;left;exact ⟨proofY373 q a81,proofY376 q b81⟩;right;right;right;right;left;exact proofY377 q q81;right;right;right;right;right;left;exact proofY378 q q81;right;right;right;right;right;right;left;exact proofY379 q q81;right;right;right;right;right;right;right;left;exact ⟨proofY380 q q81.1,proofY381 q q81.2⟩;right;right;right;right;right;right;right;right;exact ⟨proofY382 q q81.1,proofY383 q q81.2⟩),(by rcases band.r81x2048x159 rfl with q81|q81|q81|q81;left;exact proofY285 q q81;right;left;exact proofY286 q q81;right;right;left;exact proofY287 q q81;right;right;right;exact proofY288 q q81)⟩⟩⟩) (abq q gate.crossRear9) (bNY q prices) (a5d q prices) (aWA q prices) (udy q r.un) (Ql q b.kU) (cea q JB jf75 jetPay) (ceb q JB jf75 jetPay) (a5e q prices) (aIz q band) (bsr q band) (aba q gate.crossFour68) (Lc q gate.crossFour73) (anK q y5) (am8 q y5) (aDJ q band) (O2 q b.n1) (ap8 q bad8) (bm6 q band) (aAZ q band) (ugu q r.ht) (af5 q y5) (aGa q bad9) (az7 q bad11) (aPa q prices) (ad7 q gate.cross22) j3 (ueE q r.r6) (uon q (by have v75:=band.mn;norm_num at v75;exact v75)) (upJ q H2) (RL q band.cap) (OS q b.lH) (Ot q b.n3) (cpN q TF) (cM8 q TF) (uge q lm) (aiI q bad7) S8 (btm q prices) (ali q prices) (ara q bad5) (f4S q JB jf75 jetPay) (bgH q prices) (aiR q bad3) (uwt q band) (ain q bad6) a17 y6 y8 p5 p7 z6 (uin q y1 neg) h4 w8 y3 H8 L3 H5 S1 y2 (u6I q neg) z5 z7 y4 G1 N3 F2 F3 p0 L0 p3
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have H2:=(band.cut32x73 rfl).2
   have y1:=aeP.1.1
   norm_num at y1
   have a8:=afA q gate.cross15
   have a9:=aeZ q gate.crossPlus73
   have a17:=aek q y5
   have a19:=Sx q gate.short41b
   have y6:=TZ q b.kJ
   have j3:=ue8 q r.r3
   have p5:=ud8 q r.r0
   have p7:=uen q r.r4
   have p2:=ueE q r.r6
   have z6:=umC q jS
   have z8:=uon q mn
   have z9:=upJ q H2
   have S0:=unh q r.bn
   have h4:=uft q boost0
   have y3:=Tq q r.dn
   have w3:=HA q r.tn
   have S9:=ulq q jt
   have y7:=udy q r.un
   have J0:=uiE q gn
   have j8:=ufd q r.ha
   have z1:=RL q band.cap
   have h5:=uge q lm
   have j9:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z5:=UK q b.p8
   have Q9:=hLz q TF
   have D3:=cM8 q TF
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lHe (z:=q) (amj q prices) (a5d q prices) (aWA q prices) (a5e q prices) (Vj q b.p12) (enz q TF) (urv q r.r2) (uz4 q r.r5) (Sm q b.lG) (VB q b.lH) (ujf q b.mI) (aPb q prices) (am8 q y5) (acQ q geo.tr.1) (aAZ q band) (QY q band.cc) (QG q band.xx) (Ql q b.kU) (NT q gate.nqFour76) (bdE q band) (Ot q b.n3) (ali q prices) (aPa q prices) (aar q gate.cross3) p2 j8 j9 z3 (Ss q b.n0) (bWD q TF) (cpN q TF) (u2E q prices) (j1 q fit.range) (Lc q gate.crossFour73) (cVr q TF) (H6 q fit.low) (dsS q TF) (btm q prices) (uwt q band) a8 a9 a17 a19 y6 j3 p5 p7 z6 z8 z9 (uim q y1 pos) (ugM q jR) S0 h4 y3 w3 S9 y7 J0 z1 h5 y2 (EH q pos) z5 Q9 D3
   ·exact lHf (z:=q) (ujr q L7) (amj q prices) (a5d q prices) (aWA q prices) (ug5 q rfl) (a5e q prices) (enz q TF) (uk5 q r.r7) (ug3 q jn) (Ql q b.kU) (bQx q prices) (af5 q y5) (aPb q prices) (aPc q prices) (NT q gate.nqFour76) (aUj q geo.tr.2) (blA q geo.tr.1) (bdE q band) (aAZ q band) (aDJ q band) (bxI q prices) (aPa q prices) (VB q b.lH) (Sm q b.lG) (uhS q b.mI) (QY q band.cc) (ujf q b.mI) (QG q band.xx) (atm q mv.Ov.lphi) (uz4 q r.r5) (bQy q prices) (fxf q band) (bHn q (by rcases geo.degrees.first with e|e;left;unfold lZ.aQN at e;linarith only[e];right;unfold lZ.aQO at e;linarith only[e])) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (aar q gate.cross3) (Ss q b.n0) (bWD q TF) (cpN q TF) (u2E q prices) (j1 q fit.range) (aba q gate.crossFour68) (Ot q b.n3) (dsS q TF) (btm q prices) (ali q prices) (Lc q gate.crossFour73) (cVr q TF) (H6 q fit.low) (uwt q band) a8 a9 a17 a19 y6 j3 p5 p7 p2 z6 z8 z9 (uin q y1 neg) (ugM q jR) S0 h4 y3 w3 S9 y7 J0 j8 z1 h5 j9 y2 z3 Q9 D3
end ProximityPrize.SubmissionBinaryLower.ucl
