import ProximityPrize.SubmissionBinaryLower.Pay81
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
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
private theorem p1 {x t a i:ℚ} (h:0<=x) (g:1640000<139*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 2200000
private theorem p4 (q:iW) (h:q.x1+3*(q.x4+q.x5)<=348200):akG q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem j1 (q:iW) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):alM q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:jA) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem mIX {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 128 d->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 128 d C S74->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 128 d C->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have w3:=band.aao (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have w1:=aeP.1.2
 norm_num at w1
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a28:=awn q w3
 have y5:=TZ q b.kJ
 have z0:=TC q b.kM
 have p7:=Vj q b.p12
 have y9:=ueo q b.p11
 have S1:=uwd q b.r2
 have y8:=Sm q b.lG
 have w4:=VJ q b.r0
 have L6:=uoP q b.r1
 have L3:=uiz q b.r3
 have z7:=umS q jS
 have z9:=uoQ q mn
 have j3:=edG q w1
 have z4:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have z8:=HA q (le_refl 0)
 have w6:=ui6 q ht
 have y6:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have p5:=VB q b.lH
 have z5:=UK q b.p8
 have H8:=ujf q b.mI
 have L8:=uhS q b.mI
 have y7:=QG q band.xx
 have w2:=Ql q b.kU
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z6:=Ot q b.n3
 have h9:=eBL q (by simpa only [q,y0] using TF)
 have H4:=eBM q (by simpa only [q,y0] using TF)
 have D7:=eBS q (by simpa only [q,y0] using prices)
 have V0:=lUi q (by simpa only [q,y0] using spduo)
 have j5:=frA q (by simpa only [q,y0] using prices)
 have J1:=cLw q (by simpa only [q,y0] using prices)
 have L2:=eiL q (by simpa only [q,y0] using TF)
 have M4:=cM6 q geo.tr.2
 have w9:=uqG q geo.tr.1
 have H2:=usA q geo.tr.2
 have S2:=hKC q band
 have C8:=lQQ q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9N (z:=q) (HA q (le_refl 0)) (a5c q (by simpa only [q,y0] using TF)) a19 a28 y5 z0 y9 y8 z7 z9 j3 (ui4 q y1 pos) (ugS q jR) y3 y6 z1 y2 z5 y7 y4 z6 D7 L2
  ·exact k9O (z:=q) (uoQ q mn) (HA q (le_refl 0)) (a5c q (by simpa only [q,y0] using TF)) a19 a28 y5 z0 y9 y8 z7 j3 (ui5 q y1 neg) (ugS q jR) z4 y3 y6 z1 y2 z5 y7 y4 z6 D7 L2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9P (z:=q) (⟨⟨a28,Np q b.hz⟩,⟨ax9 q (by simpa only [q,y0] using prices),ad7 q gate.cross22⟩⟩) a18 (aWq q band) a20 y5 z0 p7 y9 S1 y8 w4 L6 z7 z9 j3 (ui4 q y1 pos) (uf9 q jR) y3 z8 y6 y2 (EH q pos) z3 p5 y7 y4 w0 h9 H4 S2 w9 H2
  ·exact k9Q (z:=q) (⟨Np q b.hz,⟨ax9 q (by simpa only [q,y0] using prices),ad7 q gate.cross22⟩⟩) (aWq q band) a18 z5 (bP4 q band) a20 y5 z0 p7 y9 S1 y8 w4 L6 z7 z9 j3 (ui5 q y1 neg) (uf9 q jR) z4 y3 z8 y6 y2 z3 H8 y7 w2 y4 w0 h9 H4 S2 C8 M4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9R (z:=q) (⟨a1N q (by simpa only [q,y0] using prices),⟨ax9 q (by simpa only [q,y0] using prices),cPJ q (by simpa only [q,y0] using prices)⟩⟩) (a5c q (by simpa only [q,y0] using TF)) w0 (byb q (by simpa only [q,y0] using prices)) z4 (aBT q band) (acQ q geo.tr.1) w4 z3 (cwA q (by simpa only [q,mul_zero,add_zero] using TF)) (Nb q gate.crossEven73x77) (aar q gate.cross3) y8 z8 L2 p5 a28 w9 H2 (aRe q band) (asv q gate.crossEven75) a13 (ahs q jR) y5 z0 y9 z7 z9 j3 (ui4 q y1 pos) y3 w6 y6 z1 y2 (EH q pos) z5 y7 w2 y4 z6 h9 j5
  ·exact k9S (z:=q) (⟨⟨a1N q (by simpa only [q,y0] using prices),HA q (le_refl 0)⟩,⟨ax9 q (by simpa only [q,y0] using prices),cPJ q (by simpa only [q,y0] using prices)⟩⟩) (a5c q (by simpa only [q,y0] using TF)) (byb q (by simpa only [q,y0] using prices)) (aBT q band) (bdF q band) w0 (cwA q (by simpa only [q,mul_zero,add_zero] using TF)) (Nb q gate.crossEven73x77) (aar q gate.cross3) p7 S1 a28 D7 L2 L8 (f6M q (by simpa only [q,y0] using TF)) p5 z4 L3 L6 M4 w9 H2 S2 C8 (bHn q (by rcases geo.degrees.first with e|e;left;unfold lZ.aQN at e;linarith only[e];right;unfold lZ.aQO at e;linarith only[e])) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (aRe q band) (aBT q band) (asv q gate.crossEven75) a13 (ahs q jR) y5 z0 y9 y8 w4 z7 z9 j3 (ui5 q y1 neg) y3 w6 y6 z1 y2 z3 y7 w2 y4 z6 h9 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9T (z:=q) (aHa q (by simpa only [q,y0] using prices)) (a5c q (by simpa only [q,y0] using TF)) (O2 q b.n1) (ax9 q (by simpa only [q,y0] using prices)) w2 w4 L6 z3 (Np q b.hz) (dEO q (by simpa only [q,y0] using TF)) (NT q gate.nqFour76) (aRe q band) (afG q geo.tr.2) p7 p5 H8 (u2A q geo.tr.1) z4 y8 a20 a28 (aII q band) a18 y5 z0 y9 z7 z9 j3 (ui4 q y1 pos) (ugA q jR) y3 z8 y6 z1 y2 (EH q pos) z5 y7 y4 h9 H4 L2
  ·exact k9U (z:=q) (VJ q b.r0) (uoQ q mn) (aHa q (by simpa only [q,y0] using prices)) (a5c q (by simpa only [q,y0] using TF)) (OS q b.lH) (O2 q b.n1) (ax9 q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) (Np q b.hz) (dEO q (by simpa only [q,y0] using TF)) (a4O q band) a20 a28 w2 (aII q band) a18 y5 z0 y9 y8 z7 j3 (ui5 q y1 neg) (ugA q jR) z4 y3 z8 y6 z1 y2 z5 y7 y4 h9 H4 L2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9V (z:=q) (awn q w3) (a5c q (by simpa only [q,y0] using TF)) (ax9 q (by simpa only [q,y0] using prices)) (bxO q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (fx4 q band) (bES q band) (bWz q band) (a78 q band) (byB q band) (bhE q gate.cross145014) j5 (abq q gate.crossRear9) (aar q gate.cross3) z4 w2 S2 (Lc q gate.crossFour73) a13 y5 z0 y9 y8 z7 z9 j3 (ui4 q y1 pos) (ugL q jR) y3 z8 y6 z1 y2 z5 y7 y4 w0 h9 H4
  ·exact k9W (z:=q) (⟨⟨⟨w4,aHa q (by simpa only [q,y0] using prices)⟩,⟨a28,z3⟩⟩,⟨⟨ax9 q (by simpa only [q,y0] using prices),cs8 q gate.aLp⟩,⟨cbF q gate.aDA,bxO q (by simpa only [q,y0] using prices)⟩⟩⟩) (Nb q gate.crossEven73x77) (uoQ q mn) (bES q band) (bWz q band) (byB q band) (bYs q band) (bN9 q band) (a78 q band) j5 (abq q gate.crossRear9) (aar q gate.cross3) w2 S2 (Lc q gate.crossFour73) a13 y5 z0 y9 y8 z7 j3 (ui5 q y1 neg) (ugL q jR) z4 y3 z8 y6 z1 y2 z5 y7 y4 w0 h9 H4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9X (z:=q) (a5c q (by simpa only [q,y0] using TF)) (ax9 q (by simpa only [q,y0] using prices)) p7 L6 (byb q (by simpa only [q,y0] using prices)) (a1N q (by simpa only [q,y0] using prices)) w9 (aZw q gate.crossEven75x77) z4 p5 w0 (Nb q gate.crossEven73x77) H2 (u2A q geo.tr.1) (bxP q band) (cac q band) L2 y8 w4 z8 z3 a28 (aRe q band) (asv q gate.crossEven75) (aar q gate.cross3) (cwA q (by simpa only [q,y0] using TF)) a13 y5 z0 y9 z7 z9 j3 (ui4 q y1 pos) (ugK q jR) y3 w6 y6 z1 y2 (EH q pos) z5 y7 w2 y4 z6 h9 j5
  ·exact k9Y (z:=q) (a5c q (by simpa only [q,y0] using TF)) (ax9 q (by simpa only [q,y0] using prices)) L6 p5 z5 H4 (byb q (by simpa only [q,y0] using prices)) (a1N q (by simpa only [q,y0] using prices)) (a8c q band) (blB q band) M4 (aZw q gate.crossEven75x77) p7 S1 L3 H8 L8 (bES q band) (hVl q band) (hVv q band) (acQ q geo.tr.1) (afG q geo.tr.2) (Nb q gate.crossEven73x77) L2 z8 w0 z4 a28 (aRe q band) (asv q gate.crossEven75) (aar q gate.cross3) (cwA q (by simpa only [q,y0] using TF)) a13 y5 z0 y9 y8 w4 z7 z9 j3 (ui5 q y1 neg) (ugK q jR) y3 w6 y6 z1 y2 z3 y7 w2 y4 z6 h9 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9Z (z:=q) (a1N q (by simpa only [q,y0] using prices)) (a5c q (by simpa only [q,y0] using TF)) (ax9 q (by simpa only [q,y0] using prices)) w4 z4 z3 (byb q (by simpa only [q,y0] using prices)) (a8c q band) p5 (cwA q (by simpa only [q,mul_zero,add_zero] using TF)) (f6M q (by simpa only [q,mul_zero,add_zero] using TF)) (Nb q gate.crossEven73x77) H2 (u2A q geo.tr.1) (bxP q band) (aar q gate.cross3) y8 z8 a28 w2 S2 (asv q gate.crossEven75) a13 y5 z0 y9 z7 z9 j3 (ui4 q y1 pos) (ugJ q jR) y3 w6 y6 z1 y2 (EH q pos) z5 y7 y4 z6 h9 j5 L2
  ·exact k90 (z:=q) (a1N q (by simpa only [q,y0] using prices)) (a5c q (by simpa only [q,y0] using TF)) (ax9 q (by simpa only [q,y0] using prices)) (eok q band) (byb q (by simpa only [q,y0] using prices)) w0 (aRe q band) (bhY q band) (aBT q band) (bdF q band) (cwA q (by simpa only [q,mul_zero,add_zero] using TF)) (Nb q gate.crossEven73x77) (a4O q band) (aar q gate.cross3) z4 z8 z5 a28 w2 S2 (asv q gate.crossEven75) a13 y5 z0 y9 y8 w4 z7 z9 j3 (ui5 q y1 neg) (ugJ q jR) y3 w6 y6 z1 y2 z3 y7 y4 z6 h9 j5 L2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k91 (z:=q) (⟨⟨Ql q b.kU,ad7 q gate.cross22⟩,cpM q band⟩) (Sx q gate.short41b) (aHa q (by simpa only [q,y0] using prices)) (a5c q (by simpa only [q,y0] using TF)) (ax9 q (by simpa only [q,y0] using prices)) p7 p5 H8 (Np q b.hz) w9 (a78 q band) (aAY q band) y8 (aeZ q gate.crossPlus73) h9 (dEO q (by simpa only [q,y0] using TF)) z4 a28 (aRe q band) a20 y5 z0 y9 z7 z9 j3 (ui4 q y1 pos) (ugC q jR) y3 z8 y6 z1 y2 (EH q pos) z5 y7 y4 L2
  ·exact k92 (z:=q) (⟨ad7 q gate.cross22,cpM q band⟩) (uoQ q mn) (Sx q gate.short41b) (aHa q (by simpa only [q,y0] using prices)) (a5c q (by simpa only [q,y0] using TF)) (Np q b.hz) (ax9 q (by simpa only [q,y0] using prices)) (bbX q band) (a78 q band) (a5K q band) (aAY q band) (aeZ q gate.crossPlus73) h9 (dEO q (by simpa only [q,y0] using TF)) w2 a28 (aRe q band) a20 y5 z0 y9 y8 z7 j3 (ui5 q y1 neg) (ugC q jR) z4 y3 z8 y6 z1 y2 z5 y7 y4 L2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k93 (z:=q) (Nb q gate.crossEven73x77) (a1N q (by simpa only [q,y0] using prices)) (awn q w3) (O2 q b.n1) (ax9 q (by simpa only [q,y0] using prices)) (bxO q (by simpa only [q,y0] using prices)) a13 y9 y8 w4 z7 z9 j3 (ui4 q y1 pos) (ugE q jR) y3 y6 z1 y2 (EH q pos) z3 y7 y4 z6 H4 j5 J1 L2
  ·exact k94 (z:=q) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (a1N q (by simpa only [q,y0] using prices)) (awn q w3) (O2 q b.n1) (ax9 q (by simpa only [q,y0] using prices)) a13 y9 y8 w4 L3 z7 z9 j3 (ui5 q y1 neg) (ugE q jR) y3 y6 z1 y2 z3 L8 y7 y4 z6 H4 j5 J1 L2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDH (z:=q) a19 y5 z0 y9 y8 w4 z7 z9 j3 (ui4 q y1 pos) (ugB q jR) y3 z8 y6 y2 z3 y7 y4 w0 z6 H4
  ·exact lDI (z:=q) a19 y9 y8 w4 L3 z7 z9 j3 (ui5 q y1 neg) (ugB q jR) y3 z8 y6 y2 z3 L8 y7 y4 w0 z6 H4
 ·by_contra! jR
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k95 (z:=q) (amy q j0) (azd q j8) (amz q H1) p7 p5 H8 w9 y8 a28 z8 H4 (cwB q (by simpa only [q,y0] using spduo)) (j1 q H1 b.n3) a18 a20 y5 z0 y9 z7 z9 j3 (ui4 q y1 pos) (amY q b.n3 j0) y3 w6 y6 z1 y2 (EH q pos) z5 y7 y4 w0 h9 V0
  ·exact k96 (z:=q) (Np q b.hz) L2 (NT q gate.nqFour76) (amy q j0) (azd q j8) (amz q H1) z4 (aII q band) a28 z8 H4 (cwB q (by simpa only [q,y0] using spduo)) (j1 q H1 b.n3) a18 a20 y5 z0 y9 y8 z7 z9 j3 (ui5 q y1 neg) (amY q b.n3 j0) y3 w6 y6 z1 y2 z5 y7 y4 w0 h9 V0
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k97 (z:=q) w0 (ui6 q rfl) a13 y9 y8 w4 z7 z9 j3 (ui4 q y1 pos) (ugj q badL) y3 y6 z1 y2 (EH q pos) z3 y7 y4 z6 h9 H4 j5 J1
  ·exact k98 (z:=q) (⟨ax9 q (by simpa only [q,y0] using prices),cbF q gate.aDA⟩) w0 (ui6 q rfl) a13 y9 y8 w4 L3 z7 z9 j3 (ui5 q y1 neg) (ugj q badL) y3 y6 z1 y2 z3 L8 y7 y4 z6 h9 H4 j5 J1
theorem l3T {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 128 d->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 128 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 128 d C S74->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 128 d C->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have w3:=band.aao (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have w1:=aeP.1.2
 norm_num at w1
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a28:=awn q w3
 have y5:=TZ q b.kJ
 have p6:=ue8 q r.r3
 have z0:=TC q b.kM
 have p7:=Vj q b.p12
 have p0:=ud8 q r.r0
 have p2:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w8:=ueE q r.r6
 have z7:=umS q jS
 have z9:=uoQ q mn
 have j3:=edG q w1
 have z4:=QY q band.cc
 have y3:=Tq q r.dn
 have J0:=ujr q S0
 have z8:=HA q r.tn
 have J4:=ugu q r.ht
 have y6:=udy q r.un
 have h0:=ufd q r.ha
 have z1:=RL q band.cap
 have h3:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have p5:=VB q b.lH
 have z5:=UK q b.p8
 have H8:=ujf q b.mI
 have y7:=QG q band.xx
 have w2:=Ql q b.kU
 have w7:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z6:=Ot q b.n3
 have h9:=eBL q TF
 have H4:=eBM q TF
 have G5:=frY q TF
 have M2:=hLI q TF
 have K9:=hLK q TF
 have D8:=frx q TF
 have X9:=hMD q TF
 have X3:=fxp q TF
 have J1:=cLw q prices
 have M3:=hNi q TF
 have L2:=eiL q TF
 have G1:=fsQ q TF
 have X7:=bbX q band
 have G2:=u0O q band
 have E0:=fxg q band
 have E1:=hKG q band
 have w9:=uqG q geo.tr.1
 have G8:=a4O q band
 have M5:=bxP q band
 have M6:=lP3 q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFa (z:=q) (⟨⟨Np q b.hz,a8P q gate.aq6⟩,⟨irl q gate.a2c,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (p1 mv.dn jR)) w9 (aAY q band) z0 (uz4 q r.r5) p7 y8 y3 p5 z5 H8 (acQ q geo.tr.1) (aUR q band) p0 w8 z3 (NT q gate.nqFour76) (Lc q gate.crossFour73) w0 z6 (bdS q prices) a28 z4 w2 (a8b q prices) G8 a10 a19 y5 p6 p2 z7 z9 j3 (ui4 q y1 pos) (ahl q mv.dn mv.tn (p1 mv.dn jR)) J4 y6 h0 z1 h3 y2 (EH q pos) y7 y4 h9 H4 J1 L2
  ·exact lFb (z:=q) (⟨Np q b.hz,⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (p1 mv.dn jR)) (a8b q prices) (bbX q band) (u0O q band) (a5K q band) (aAY q band) y3 (aWq q band) (a78 q band) (Lc q gate.crossFour73) w0 z6 (bdS q prices) a28 z4 w2 G8 a10 a19 y5 p6 p0 p2 w8 z7 z9 j3 (ui5 q y1 neg) (ahl q mv.dn mv.tn (p1 mv.dn jR)) J4 y6 h0 z1 h3 y2 z3 y7 y4 h9 H4 J1 L2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFc (z:=q) a19 y5 z0 y9 y8 z7 z9 j3 (ui4 q y1 pos) (ugb q jR) y3 J0 z1 y2 z5 y7 w7 w0 z6 h9 H4
  ·exact lFd (z:=q) a19 y5 z0 y9 y8 z7 j3 (ui5 q y1 neg) (ugb q jR) z4 y3 z8 y6 z1 y2 z5 y7 w0 z6 h9 H4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFe (z:=q) (⟨uwd q b.r2,⟨Np q b.hz,bFj q prices⟩⟩) (ugu q r.ht) (du5 q TF) (OS q b.lH) (aZf q prices) (urv q mv.Ov.ldeg) (dFj q TF) (dFk q TF) (uoP q b.r1) w9 (VJ q b.r0) w9 a19 a28 y5 z0 p7 y9 y8 z7 z9 j3 (ui4 q y1 pos) z4 y3 J0 z8 y6 z1 y2 (EH q pos) p5 z5 H8 y7 w2 w7 y4 w0 z6 h9 H4 G5 M2 K9 D8 X9 X3 M3 L2 G1 G8 M5 X7 G2 w9 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lFf (z:=q) (ugu q r.ht) (du5 q TF) (aZf q prices) (bFj q prices) p7 (VJ q b.r0) z9 z3 p5 H8 w9 (a78 q band) L2 (b9S q prices) z6 (dFj q TF) (f6I q TF) (dFk q TF) (aBT q band) (aII q band) J0 w7 G8 a19 a28 y5 z0 y9 y8 z7 j3 (ui5 q y1 neg) z4 y3 z8 y6 z1 y2 z5 y7 w2 y4 w0 h9 H4 G5 K9 D8 X3 G1 E0 E1 M6 G2 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have w3:=band.aao (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have w1:=aeP.1.2
   norm_num at w1
   have a17:=aek q z2
   have a28:=awn q w3
   have y5:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have z0:=TC q b.kM
   have p7:=Vj q b.p12
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have y9:=ueo q b.p11
   have y8:=Sm q b.lG
   have w8:=ueE q r.r6
   have D2:=uk5 q r.r7
   have z7:=umS q jS
   have z9:=uoQ q mn
   have j3:=edG q w1
   have h6:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have J3:=uiY q bound
   have L7:=uid q gm
   have H7:=uiE q gn
   have L1:=ug3 q jn
   have S9:=umJ q ln
   have h5:=uge q lm
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have p5:=VB q b.lH
   have z5:=UK q b.p8
   have H8:=ujf q b.mI
   have y7:=QG q band.xx
   have w2:=Ql q b.kU
   have y4:=Ss q b.n0
   have w0:=O2 q b.n1
   have z6:=Ot q b.n3
   have h9:=eBL q TF
   have H4:=eBM q TF
   have G5:=frY q TF
   have M2:=hLI q TF
   have K9:=hLK q TF
   have I0:=lUf q TF
   have D8:=frx q TF
   have X9:=hMD q TF
   have X3:=fxp q TF
   have M3:=hNi q TF
   have G1:=fsQ q TF
   have w9:=uqG q geo.tr.1
   have M7:=lP4 q band
   have C3:=lP5 q band
   have M8:=lP6 q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lFg (z:=q) (az4 q z2) (ugu q r.ht) (a5c q TF) (du5 q TF) (aSR q z2) (aHe q z2) (aHf q z2) (aM0 q z2) (avc q z2) (anK q z2) (am8 q z2) (auL q z2) (fDB q TF) (acQ q geo.tr.1) (eox q prices) (aUR q band) (aII q band) (aBT q band) (cd0 q band) (bHo q band) (afG q geo.tr.2) (aBT q band) (HA q r.tn) (aiR q bad3) (atm q r.r1) (af5 q z2) (dFj q TF) (dFk q TF) (urv q mv.Ov.ldeg) (u0O q band) (afG q geo.tr.2) (cwn q band) (cT9 q band) (f4y q band) (aII q band) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))<=0;dsimp only [q];linarith only [mv.Ov.lq]) (ufd q r.ha) (ufe q r.sn) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) w9 (anP q bad4) (ain q bad6) (aiI q bad7) a17 a28 y5 p6 z0 p7 p0 p2 y9 y8 w8 D2 z7 z9 j3 (ui4 q y1 pos) h6 z4 y3 J3 L7 H7 L1 S9 h5 y2 (EH q pos) z3 p5 z5 H8 y7 w2 y4 w0 z6 h9 H4 M2 K9 I0 D8 X9 X3 M3 G1 M7 C3 w9
   ·exact lFh (z:=q) (⟨⟨⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,proofI11100_15751_410000000_8600_2814_42500_0_0 q badF⟩,⟨uz4 q r.r5,cbc q prices⟩⟩,byS q band⟩) (az4 q z2) (ugu q r.ht) (a5c q TF) (du5 q TF) (aZf q prices) (aSR q z2) (aM0 q z2) (avc q z2) (atm q r.r1) p7 D2 z9 (ufd q r.ha) (ufe q r.sn) p5 H8 (b9S q prices) (anK q z2) (fDB q TF) (eox q prices) (az5 q z2) (aHe q z2) (aHf q z2) (a8c q band) (blB q band) w9 (bhY q band) (bhE q gate.cross145014) (ap8 q bad8) (am8 q z2) (auL q z2) (aiR q bad3) (eiL q TF) (ain q bad6) (dFj q TF) (dFk q TF) (f6I q TF) (af5 q z2) (HA q r.tn) (aiI q bad7) (uiE q gn) (u0O q band) (aBT q band) (bHo q band) (cd0 q band) (aII q band) z6 w8 z3 a28 (fxg q band) (bxP q band) C3 (cT5 q band) (anP q bad4) a17 y5 p6 z0 p0 p2 z7 j3 (ui5 q y1 neg) h6 z4 y3 J3 L7 L1 S9 h5 y2 (u6I q neg) z5 y7 w2 y4 w0 h9 H4 G5 K9 I0 D8 X9 X3 G1 M8
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have w1:=aeP.1.2
   norm_num at w1
   have a17:=aek q z2
   have a19:=Sx q gate.short41b
   have y5:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have w8:=ueE q r.r6
   have z7:=umS q jS
   have j3:=edG q w1
   have h6:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have S4:=ulq q jt
   have y6:=udy q r.un
   have H7:=uiE q gn
   have h0:=ufd q r.ha
   have z1:=RL q band.cap
   have h5:=uge q lm
   have h3:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have y7:=QG q band.xx
   have y4:=Ss q b.n0
   have G5:=frY q TF
   have D8:=frx q TF
   have L2:=eiL q TF
   have G1:=fsQ q TF
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lFi (z:=q) (uoQ q mn) (ugu q r.ht) (a5c q TF) (aZf q prices) (cPJ q prices) (awn q w3) z4 (ujr q S0) (ug5 q rfl) (Ot q b.n3) (fxp q TF) (p4 q fit.range) a17 a19 y5 p6 p0 p2 w8 z7 j3 (ui4 q y1 pos) (ugM q jR) h6 y3 S4 y6 H7 h0 z1 h5 h3 y2 (EH q pos) z3 y7 y4 G5 D8 L2 G1
   ·exact lFj (z:=q) (aba q gate.crossFour68) (uoQ q mn) (ugu q r.ht) (a5c q TF) (aZf q prices) (awn q w3) (HA q r.tn) (Ot q b.n3) (p4 q fit.range) a17 a19 y5 p6 p0 p2 w8 z7 j3 (ui5 q y1 neg) (ugM q jR) h6 z4 y3 S4 y6 H7 h0 z1 h5 h3 y2 z3 y7 y4 G5 D8 L2 G1
theorem mIY {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 128 d->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 128 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 128 d C S74->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 128 d C->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have w3:=band.aao (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have w1:=aeP.1.2
 norm_num at w1
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a28:=awn q w3
 have y5:=TZ q b.kJ
 have z0:=TC q b.kM
 have p7:=Vj q b.p12
 have y9:=ueo q b.p11
 have S1:=uwd q b.r2
 have y8:=Sm q b.lG
 have w4:=VJ q b.r0
 have L6:=uoP q b.r1
 have L3:=uiz q b.r3
 have z7:=umS q jS
 have z9:=uoQ q mn
 have z4:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have z8:=HA q (le_refl 0)
 have w6:=ui6 q ht
 have y6:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have p5:=VB q b.lH
 have z5:=UK q b.p8
 have L8:=uhS q b.mI
 have y7:=QG q band.xx
 have w2:=Ql q b.kU
 have j4:=uuE q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z6:=Ot q b.n3
 have h7:=bQw q (by simpa only [q,y0] using TF)
 have H3:=bdS q (by simpa only [q,y0] using prices)
 have D7:=eBS q (by simpa only [q,y0] using prices)
 have S5:=dG5 q (by simpa only [q,y0] using prices)
 have D0:=i8O q (by simpa only [q,y0] using TF) rfl (by norm_num [q])
 have U8:=lT1 q (by simpa only [q,y0] using spduo)
 have j5:=frA q (by simpa only [q,y0] using prices)
 have J6:=a8b q (by simpa only [q,y0] using prices)
 have J7:=bxO q (by simpa only [q,y0] using prices)
 have Q6:=hVT q (by simpa only [q,y0] using prices)
 have G0:=cNx q (by simpa only [q,y0] using prices)
 have L9:=b98 q (by simpa only [q,y0] using prices)
 have D3:=uml q geo.tr.1
 have H2:=usA q geo.tr.2
 have D5:=cpM q band
 have H0:=a78 q band
 have Q1:=b97 q band
 have C5:=hKz q band
 have C7:=uvs q geo.tr.1
 have F6:=cac q band
 have F7:=lQR q band
 have F8:=hVw q band
 have K3:=lQS q band
 have F9:=lQT q band
 have C9:=lQU q band
 have U0:=lQd q band
 have U1:=lQe q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k99 (z:=q) (aHa q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (QG q band.xx) a19 a28 y5 z0 y9 y8 z7 z9 (ui4 q y1 pos) (ugS q jR) y3 y6 z1 y2 z5 y4 z6 h7 D7
  ·exact laa (z:=q) (aHa q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (QG q band.xx) a19 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugS q jR) y3 y6 z1 y2 z3 y4 z6 h7 D7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lac (z:=q) (L6) (uwd q b.r2) (VJ q b.r0) (aHa q (by simpa only [q,y0] using prices)) (RL q band.cap) (OS q b.lH) (ax9 q (by simpa only [q,y0] using prices)) y5 p7 y9 z5 (ujf q b.mI) w2 (Np q b.hz) (ad7 q gate.cross22) (a4O q band) (aNn q geo.tr.2) (bhY q band) a18 K3 C9 (aII q band) a20 a28 z0 y8 z7 z9 (ui4 q y1 pos) (uf9 q jR) z4 y3 z8 w6 y6 y2 (EH q pos) p5 y7 y4 w0 h7 H3 S5 J7 Q6 G0 L9 F7 F8 H0 Q1 K3 C7 H2
  ·exact lad (z:=q) (aHa q (by simpa only [q,y0] using prices)) (RL q band.cap) (ax9 q (by simpa only [q,y0] using prices)) (ad7 q gate.cross22) (Np q b.hz) (NT q gate.nqFour76) (bHo q band) (bhY q band) a18 S5 (bdF q band) (cd0 q band) (bP4 q band) (aII q band) a20 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (uf9 q jR) z4 y3 z8 w6 y6 y2 z3 y7 w2 y4 w0 H3 J7 Q6 G0 L9 F9 C9 F6 Q1 D5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lae (z:=q) (Nb q gate.crossEven73x77) (a1N q (by simpa only [q,y0] using prices)) (RL q band.cap) (ax9 q (by simpa only [q,y0] using prices)) (cwX q (by simpa only [q,y0] using TF)) (aar q gate.cross3) y8 a28 z8 (asv q gate.crossEven75) a13 (ahs q jR) y5 z0 y9 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) y3 w6 y6 y2 (EH q pos) z5 y7 w2 j4 y4 z6 h7 D0 j5
  ·exact laf (z:=q) (Nb q gate.crossEven73x77) (a1N q (by simpa only [q,y0] using prices)) (RL q band.cap) (ax9 q (by simpa only [q,y0] using prices)) z4 (cwX q (by simpa only [q,y0] using TF)) (aar q gate.cross3) a28 z8 (asv q gate.crossEven75) a13 (ahs q jR) y5 z0 y9 y8 w4 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) y3 w6 y6 y2 z3 y7 w2 j4 y4 z6 h7 D0 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lag (z:=q) (aHa q (by simpa only [q,y0] using prices)) (RL q band.cap) (ax9 q (by simpa only [q,y0] using prices)) w2 (aAY q band) (Np q b.hz) (NT q gate.nqFour76) (ad7 q gate.cross22) (aUR q band) z4 (u0O q band) (u2A q geo.tr.1) a18 a20 a28 y5 z0 p7 y9 S1 y8 w4 L6 z7 z9 (ui4 q y1 pos) (ugA q jR) y3 z8 y6 y2 (EH q pos) z3 p5 z5 y7 y4 h7 H3 S5 J7 Q6 G0 L9 C5 H0 D3 H2
  ·exact lah (z:=q) (aHa q (by simpa only [q,y0] using prices)) (RL q band.cap) (O2 q b.n1) (ax9 q (by simpa only [q,y0] using prices)) w6 (cOA q (by simpa only [q,y0] using prices)) (blB q band) (bbX q band) (aWq q band) (a5K q band) (bP0 q band) (Np q b.hz) (NT q gate.nqFour76) (ad7 q gate.cross22) (aUR q band) (aII q band) (bdF q band) (u0O q band) a18 a20 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugA q jR) z4 y3 z8 y6 y2 z3 y7 w2 y4 h7 H3 S5 J7 Q6 G0 L9 C5 H0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lai (z:=q) (uwd q b.r2) (uoP q b.r1) (bQw q (by simpa only [q,y0] using TF)) (ax9 q (by simpa only [q,y0] using prices)) p7 (ujf q b.mI) w2 D3 (a8c q band) (a5K q band) (abq q gate.crossRear9) w4 z3 p5 S5 (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (u0O q band) H2 (u2A q geo.tr.1) (aWq q band) Q1 j5 H0 (aar q gate.cross3) y8 y4 w0 G0 a13 z8 z4 a28 (cT6 q band) (Lc q gate.crossFour73) y5 z0 y9 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) (ugL q jR) y3 w6 y6 z1 y2 (EH q pos) z5 y7 j4 H3 D0 J7 Q6 L9
  ·exact laj (z:=q) (bQw q (by simpa only [q,y0] using TF)) (ax9 q (by simpa only [q,y0] using prices)) (a8b q (by simpa only [q,y0] using prices)) (a8c q band) (a5K q band) (bP0 q band) (aAY q band) (aBT q band) (byS q band) (bhY q band) (bhE q gate.cross145014) (abq q gate.crossRear9) w2 S5 (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (u0O q band) (aWq q band) Q1 j5 H0 (aar q gate.cross3) y4 w0 G0 a13 z8 z4 a28 (cT6 q band) (Lc q gate.crossFour73) y5 z0 y9 y8 w4 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) (ugL q jR) y3 w6 y6 z1 y2 z3 y7 j4 H3 D0 J7 Q6 L9
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lak (z:=q) (⟨⟨⟨p7,⟨y8,a1N q (by simpa only [q,y0] using prices)⟩⟩,⟨⟨HA q (le_refl 0),p5⟩,⟨ujf q b.mI,cPJ q (by simpa only [q,y0] using prices)⟩⟩⟩,⟨(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩),(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩⟩) (O2 q b.n1) (ax9 q (by simpa only [q,y0] using prices)) a28 z4 (aAY q band) (Nb q gate.crossEven73x77) z1 (cwX q (by simpa only [q,y0] using TF)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a13 y5 z0 y9 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) (ugK q jR) y3 w6 y6 y2 (EH q pos) z5 y7 w2 j4 y4 z6 h7 D0 j5
  ·exact lal (z:=q) (byb q (by simpa only [q,y0] using prices)) (a1N q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (ax9 q (by simpa only [q,y0] using prices)) a28 w0 H3 (a4O q band) (Nb q gate.crossEven73x77) z4 z1 (cwX q (by simpa only [q,y0] using TF)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a13 y5 z0 y9 y8 w4 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) (ugK q jR) y3 w6 y6 y2 z3 y7 w2 j4 y4 z6 h7 D0 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lan (z:=q) (Sm q b.lG) (VJ q b.r0) (a1N q (by simpa only [q,y0] using prices)) (awn q w3) (HA q (le_refl 0)) (RL q band.cap) (OS q b.lH) (ax9 q (by simpa only [q,y0] using prices)) (bES q band) (byb q (by simpa only [q,y0] using prices)) (cwX q (by simpa only [q,y0] using TF)) (Nb q gate.crossEven73x77) a13 y5 z0 y9 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) (ugJ q jR) y3 w6 y6 y2 (EH q pos) z5 y7 w2 j4 y4 z6 h7 D0 j5
  ·exact lao (z:=q) (a1N q (by simpa only [q,y0] using prices)) (awn q w3) (HA q (le_refl 0)) (RL q band.cap) (ax9 q (by simpa only [q,y0] using prices)) (bES q band) z4 (byb q (by simpa only [q,y0] using prices)) (cwX q (by simpa only [q,y0] using TF)) (Nb q gate.crossEven73x77) a13 y5 z0 y9 y8 w4 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) (ugJ q jR) y3 w6 y6 y2 z3 y7 w2 j4 y4 z6 h7 D0 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lap (z:=q) (⟨⟨⟨fIU q gate.apT,hVo q band⟩,⟨bES q band,⟨eol q band,cbH q band⟩⟩⟩,⟨⟨byB q band,bN9 q band⟩,⟨(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩),⟨(by rcases band.r83b rfl with q81|q81|q81;left;exact proofY357 q q81;right;left;exact proofY358 q q81;right;right;exact proofY359 q q81),(by rcases band.v83k1 rfl with q81|q81|q81;left;exact proofY343 q q81;right;left;exact proofY344 q q81;right;right;exact proofY345 q q81)⟩⟩⟩⟩) (Sx q gate.short41b) (aHa q (by simpa only [q,y0] using prices)) (Ot q b.n3) (ax9 q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) (ujf q b.mI) (Np q b.hz) (u0O q band) (aAY q band) z4 w2 K3 a18 a20 a28 y5 z0 p7 y9 S1 y8 w4 L6 z7 z9 (ui4 q y1 pos) (ugC q jR) y3 z8 y6 y2 (EH q pos) z3 p5 z5 y7 y4 h7 H3 J7 G0 L9 U0 H0 D3 H2
  ·exact laq (z:=q) (⟨⟨⟨⟨⟨⟨p5,L8⟩,⟨payRN88x151x0psi q (by simpa only [q,y0] using TF),proofY253 q (by have h81:=aeP.1.2;norm_num at h81;rw[max_eq_left (le_of_lt neg)] at h81;dsimp only[q];linarith only[h81])⟩⟩,bES q band⟩,⟨a4O q band,⟨ihI q band,eok q band⟩⟩⟩,⟨⟨cbH q band,⟨byB q band,fIs q band⟩⟩,⟨(by rcases ep7 q band with q81|q81|q81|q81|q81|q81;left;exact q81;right;left;exact q81;right;right;left;exact q81;right;right;right;left;exact ⟨⟨q81.1,q81.2.1⟩,⟨q81.2.2.1,q81.2.2.2⟩⟩;right;right;right;right;left;exact ⟨⟨q81.1,q81.2.1⟩,⟨q81.2.2.1,q81.2.2.2⟩⟩;right;right;right;right;right;exact ⟨⟨q81.1,q81.2.1⟩,⟨q81.2.2.1,q81.2.2.2⟩⟩),⟨cO5 q band,bYs q band⟩⟩⟩⟩,⟨⟨⟨bN9 q band,⟨a5K q band,bP0 q band⟩⟩,⟨byS q band,⟨(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩),(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩⟩⟩,⟨⟨(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81),⟨(by rcases band.r83b rfl with q81|q81|q81;left;exact proofY357 q q81;right;left;exact proofY358 q q81;right;right;exact proofY359 q q81),(by rcases band.r83p rfl with q81|q81|q81;left;exact proofY353 q q81;right;left;exact proofY354 q q81;right;right;exact ⟨proofY355 q q81.1,proofY356 q q81.2⟩)⟩⟩,⟨(by rcases band.v83k1 rfl with q81|q81|q81;left;exact proofY343 q q81;right;left;exact proofY344 q q81;right;right;exact proofY345 q q81),⟨(by rcases band.v83k3 rfl with q81|q81|q81|q81;left;exact proofY346 q q81;right;left;exact proofY347 q q81;right;right;left;exact ⟨proofY348 q q81.1,⟨proofY349 q q81.2.1,proofY350 q q81.2.2⟩⟩;right;right;right;exact ⟨proofY351 q q81.1,proofY352 q q81.2⟩),(by rcases band.v83k5 rfl with q81|q81|q81|q81;left;exact proofY336 q q81;right;left;exact proofY337 q q81;right;right;left;exact ⟨proofY338 q q81.1,⟨proofY339 q q81.2.1,proofY340 q q81.2.2⟩⟩;right;right;right;exact ⟨proofY341 q q81.1,proofY342 q q81.2⟩)⟩⟩⟩⟩⟩) (Sx q gate.short41b) (aHa q (by simpa only [q,y0] using prices)) (Np q b.hz) (Ot q b.n3) (ax9 q (by simpa only [q,y0] using prices)) (bFV q band) (cOA q (by simpa only [q,y0] using prices)) (bbX q band) (u0O q band) (aAY q band) (cQX q band) z4 w2 D5 a18 a20 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugC q jR) y3 z8 y6 y2 z3 y7 y4 h7 H3 J7 G0 L9 U1 H0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lar (z:=q) (Nb q gate.crossEven73x77) (aHa q (by simpa only [q,y0] using prices)) (ax9 q (by simpa only [q,y0] using prices)) a13 a28 y9 y8 w4 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) (ugE q jR) y3 y6 y2 (EH q pos) z3 y7 j4 y4 w0 D0 J6 J7 L9
  ·exact las (z:=q) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (a1N q (by simpa only [q,y0] using prices)) (ax9 q (by simpa only [q,y0] using prices)) a13 a28 y9 y8 w4 L3 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) (ugE q jR) y3 y6 y2 z3 L8 y7 j4 y4 w0 D0 J6 J7 L9
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDJ (z:=q) a19 a28 y5 z0 y9 y8 w4 z7 z9 (ui4 q y1 pos) (ugB q jR) y3 z8 y6 y2 z3 y7 z6 h7 H3 J6
  ·exact lDK (z:=q) a19 a28 y9 y8 w4 L3 z7 z9 (ui5 q y1 neg) (ugB q jR) y3 z8 y6 y2 z3 L8 y7 z6 h7 H3 J6
 ·by_contra! jR
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9r (z:=q) z8 (amy q j0) (azd q j8) (amz q H1) y8 p5 D3 H2 H0 z1 L9 (cwB q (by simpa only [q,y0] using spduo)) (j1 q H1 b.n3) a18 a20 a28 y5 z0 y9 z7 z9 (ui4 q y1 pos) (amY q b.n3 j0) y3 w6 y6 y2 (EH q pos) z5 y7 y4 w0 U8 J7
  ·exact k9s (z:=q) (amy q j0) (azd q j8) (amz q H1) z8 H3 z4 (bdF q band) z1 L9 (cwB q (by simpa only [q,y0] using spduo)) (j1 q H1 b.n3) a18 a20 a28 y5 z0 y9 y8 z7 z9 (ui5 q y1 neg) (amY q b.n3 j0) y3 w6 y6 y2 z5 y7 y4 w0 U8 J7
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9t (z:=q) (abq q gate.crossRear9) (aHa q (by simpa only [q,y0] using prices)) (UK q b.p8) (ax9 q (by simpa only [q,y0] using prices)) y5 z0 J7 (ui6 q rfl) a13 a28 y9 y8 w4 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) (ugj q badL) y3 y6 y2 (EH q pos) z3 y7 j4 y4 w0 D0 j5 J6 L9
  ·exact k9u (z:=q) (aHa q (by simpa only [q,y0] using prices)) (ax9 q (by simpa only [q,y0] using prices)) p7 (abq q gate.crossRear9) C7 (aar q gate.cross3) J7 (ui6 q rfl) a13 a28 y9 y8 w4 L3 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) (ugj q badL) y3 y6 y2 z3 L8 y7 j4 y4 w0 D0 j5 J6 L9
theorem l3U {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 {heavy:ℚ} (hHeavy:0<=heavy) (hL81:heavy<=x 5) (prices:(∀ d:jA,oU .g 128 d->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rich80:(∀ (d:jA) (c79:ℤ),aSr .g 128 d c79->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+c79*heavy))
 (aeP:ujI 128 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .psi db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 128 d C S74->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 128 d C->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have env:(x 15-2*x 19)<512\/512<(x 15-2*x 19)\/joint<=64:=by
  rcases lt_trichotomy (x 15-2*x 19) 512 with h|h|h
  ·exact .inl h
  ·exact .inr (.inr ((band.envelope128 rfl).1 h))
  ·exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have w3:=band.aao (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have w1:=aeP.1.2
 norm_num at w1
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a28:=awn q w3
 have K4:=urv q r.r2
 have y5:=TZ q b.kJ
 have p6:=ue8 q r.r3
 have z0:=TC q b.kM
 have p7:=Vj q b.p12
 have p0:=ud8 q r.r0
 have p2:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w8:=ueE q r.r6
 have D2:=uk5 q r.r7
 have z7:=umS q jS
 have z9:=uoQ q mn
 have M1:=ury q ri
 have z4:=QY q band.cc
 have y3:=Tq q r.dn
 have J0:=ujr q S0
 have z8:=HA q r.tn
 have J4:=ugu q r.ht
 have y6:=udy q r.un
 have S8:=ujs q r.ixn
 have h0:=ufd q r.ha
 have z1:=RL q band.cap
 have h3:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have p5:=VB q b.lH
 have z5:=UK q b.p8
 have H8:=ujf q b.mI
 have y7:=QG q band.xx
 have w2:=Ql q b.kU
 have w7:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z6:=Ot q b.n3
 have h7:=bQw q TF
 have H3:=bdS q prices
 have S5:=dG5 q prices
 have V2:=lUO q TF
 have J6:=a8b q prices
 have X4:=fxk q TF
 have G7:=fsr q TF
 have J7:=bxO q prices
 have J1:=cLw q prices
 have S7:=b9S q prices
 have D3:=uml q geo.tr.1
 have X7:=bbX q band
 have G2:=u0O q band
 have C0:=uww q geo.tr.2
 have Q7:=frr q band
 have C2:=cpC q geo.tr.1
 have Q9:=ejg q band
 have K0:=hVp q band
 have M9:=hVq q band
 have N0:=lP7 q band
 have C4:=dsZ q env
 have K1:=bWz q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFk (z:=q) (⟨⟨J0,w7⟩,(by rcases band.v83k1 rfl with q81|q81|q81;left;exact proofY343 q q81;right;left;exact proofY344 q q81;right;right;exact proofY345 q q81)⟩) (uz4 q r.r5) (Sm q b.lG) (ana q mv.dn mv.tn (p1 mv.dn jR)) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (Tq q r.dn) (HA q r.tn) (VB q b.lH) (ujf q b.mI) (Np q b.hz) (fBS q TF) (a8P q gate.aq6) (cbG q gate.aBO) (bFU q gate.aF6) (cs9 q gate.bsj) (uqG q geo.tr.1) (uws q geo.tr.1) (usA q geo.tr.2) (hVr q geo.tr.2) (uml q geo.tr.1) (u4T q geo.tr.1) (a8c q band) (a5K q band) (aUR q band) p0 w8 z3 (NT q gate.nqFour76) (Lc q gate.crossFour73) w0 z6 H3 a28 (b98 q prices) z4 w2 K0 a9 a10 a19 y5 p6 p2 z7 z9 (ui4 q y1 pos) (ahl q mv.dn mv.tn (p1 mv.dn jR)) J4 y6 h0 z1 h3 y2 (EH q pos) y7 y4 h7 J6 J1
  ·exact lFl (z:=q) (⟨cbG q gate.aBO,(by rcases band.v83k1 rfl with q81|q81|q81;left;exact proofY343 q q81;right;left;exact proofY344 q q81;right;right;exact proofY345 q q81)⟩) (ana q mv.dn mv.tn (p1 mv.dn jR)) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (Tq q r.dn) (ujr q S0) (HA q r.tn) (ug5 q rfl) (Np q b.hz) (fBS q TF) (irj q gate.bhL) (a8P q gate.aq6) (fIV q gate.aM3) (irl q gate.a2c) (bFU q gate.aF6) (cs9 q gate.bsj) (igf q prices) (a8c q band) (aWq q band) (a5K q band) (bP0 q band) (aAY q band) (byS q band) (aUR q band) (NT q gate.nqFour76) (Lc q gate.crossFour73) w0 z6 H3 a28 (b98 q prices) z4 w2 K0 a9 a10 a19 y5 p6 p0 p2 w8 z7 z9 (ui5 q y1 neg) (ahl q mv.dn mv.tn (p1 mv.dn jR)) J4 y6 h0 z1 h3 y2 z3 y7 y4 h7 J6 J1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFm (z:=q) a19 a28 y5 z0 y9 y8 z7 z9 (ui4 q y1 pos) (ugb q jR) y3 J0 z8 z1 y2 z5 w7 w0 z6 H3
  ·exact lFo (z:=q) a19 a28 y5 z0 y9 y8 w8 z7 z9 (ui5 q y1 neg) (ugb q jR) y3 J0 z8 S8 z1 y2 z3 w7 w0 z6 H3
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFp (z:=q) (aHa q prices) (crc q prices) (cbc q prices) (elY q prices) (dum q TF) (el0 q prices) (fBT q TF) (aZf q prices) (bFj q prices) (byB q band) (bN9 q band) (uwd q b.r2) (dvN q TF) (duI q TF) (cOx q TF) (cq9 q TF) (cra q TF) (crd q TF) (eoZ q jR.1) (a5K q band) (crM q TF) (fF3 q TF) (cwK q TF) C0 C2 (afG q geo.tr.2) (aBT q band) (bHo q band) (aII q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl (f6q q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d=>exact(Or.inr (Or.inl (f6a q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr (f6r q J75 jf75 jp75)))) (u3s q boostT) (uoP q b.r1) (cNx q prices) (VJ q b.r0) z3 w2 C4 (aNn q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(fXv q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(fXw q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(fXx q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(fXy q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(fXz q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(fXA q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(fXB q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(fXC q J75 jf75 jp75),(fXD q J75 jf75 jp75)⟩))) a19 a20 a28 K4 y5 z0 p7 y9 y8 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) M1 z4 y3 J0 z8 y6 z1 y2 (EH q pos) p5 z5 H8 y7 w7 y4 w0 z6 h7 H3 S5 V2 J6 X4 G7 J7 S7 Q9 K0 Q7 G2 D3 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lFq (z:=q) (⟨⟨Np q b.hz,ax9 q prices⟩,proofCredit q b.n0 ⟨ht,jR⟩⟩) (uiz q b.r3) (aHa q prices) (crc q prices) (cbc q prices) (cON q TF) (uhS q b.mI) (dum q TF) (el0 q prices) (fBT q TF) (aZf q prices) (bFj q prices) (cbH q band) (uwd q b.r2) (duI q TF) (cra q TF) (cOA q prices) (crd q TF) (iu7 q mv.bn geo.degrees.n0 geo.degrees.n1 geo.degrees.n3 jR) (cQX q band) (bFV q band) (aII q band) (bP4 q band) (cq9 q TF) (dvN q TF) (crM q TF) (fF3 q TF) (u2A q geo.tr.1) (aWq q band) (cwK q TF) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl (f6q q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d=>exact(Or.inr (Or.inl (f6a q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr (f6r q J75 jf75 jp75)))) (u3s q boostT) z5 (VJ q b.r0) (cNx q prices) (hVT q prices) D3 G2 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(fXv q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(fXw q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(fXx q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(fXy q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(fXz q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(fXA q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(fXB q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(fXC q J75 jf75 jp75),(fXD q J75 jf75 jp75)⟩))) a19 a28 y5 z0 p7 y9 y8 w8 D2 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) z4 y3 J0 z8 y6 S8 z1 y2 z3 p5 y7 w2 w7 y4 w0 z6 h7 H3 S5 V2 J6 X4 G7 J7 S7 M9 N0 C4 X7 K1 C2 C0 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have z2:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·obtain⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,extra81,c64,c128,c32⟩:=js
    norm_num at cashmin
    have Q2:=(c128 rfl).1
    have E3:JB+2*cash<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
    have G3:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have G4:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:iW:=⟨JB,back,lI,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have jS:=band.cutAll73 (by decide)
    norm_num at jS
    have w3:=band.aao (by decide)
    have y1:=aeP.1.1
    norm_num at y1
    have w1:=aeP.1.2
    norm_num at w1
    have a17:=aek q z2
    have a28:=awn q w3
    have K4:=urv q r.r2
    have y5:=TZ q b.kJ
    have p6:=ue8 q r.r3
    have M0:=uz4 q r.r5
    have p7:=Vj q b.p12
    have p0:=ud8 q r.r0
    have p2:=uen q r.r4
    have y8:=Sm q b.lG
    have w8:=ueE q r.r6
    have K5:=hES q cashmin
    have z7:=umS q jS
    have z9:=uoQ q mn
    have M1:=ury q ri
    have U6:=hEV q E3
    have h6:=uft q boost0
    have K6:=u3s q boostT
    have U7:=lh7 q cashlo
    have z4:=QY q band.cc
    have y3:=Tq q r.dn
    have J3:=uiY q bound
    have L7:=uid q gm
    have H7:=uiE q gn
    have h0:=ufd q r.ha
    have L1:=ug3 q jn
    have S9:=umJ q ln
    have h5:=uge q lm
    have h3:=ufe q r.sn
    have y2:=TM q b.p9
    have z3:=OS q b.lH
    have p5:=VB q b.lH
    have z5:=UK q b.p8
    have H8:=ujf q b.mI
    have y7:=QG q band.xx
    have w2:=Ql q b.kU
    have y4:=Ss q b.n0
    have w0:=O2 q b.n1
    have z6:=Ot q b.n3
    have h7:=bQw q TF
    have H3:=bdS q prices
    have V4:=lUS q jetPay
    have V6:=lUY q jetPay
    have V7:=lUZ q jetPay
    have V8:=lT9 q jetPay
    have X4:=fxk q TF
    have G7:=fsr q TF
    have L9:=b98 q prices
    have S7:=b9S q prices
    have w9:=uqG q geo.tr.1
    have G9:=hKu q band
    have D5:=cpM q band
    have Q0:=hKv q Q2
    have N5:=lQc q band
    have N6:=lPu q band
    have N7:=lPv q
    have N8:=lPw q Q2
    have N9:=lPx q band
    have F0:=lPy q band
    by_contra! jR
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact lFv (z:=q) (⟨⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,proofK31H31X1 q jn fail80⟩⟩,⟨cPx q fail80,⟨a8b q prices,proofY299 q hL81⟩⟩⟩,⟨(by rcases band.u81a rfl with q81|q81|q81|q81;left;exact proofY289 q q81;right;left;exact proofY290 q q81;right;right;left;exact proofY291 q q81;right;right;right;exact proofY292 q q81),(by rcases band.u81b rfl with q81|q81|q81|q81;left;exact proofY293 q q81;right;left;exact proofY294 q q81;right;right;left;exact proofY295 q q81;right;right;right;exact proofY296 q q81)⟩⟩) (aHa q prices) (cbc q prices) (fEC q jetPay) (fEH q jetPay) (fEI q jetPay) (cON q TF) (fEJ q jetPay) (elY q prices) (dum q TF) (fBN q jetPay) (dur q rich80) (fBW q rich80) (aZf q prices) (bFj q prices) (fBZ q jetPay) (fB0 q jetPay) (bcx q bad4) (bOg q fail80) (aHf q z2) (bN9 q band) w8 z3 (fDi q TF) (fDl q jetPay) (fDt q jetPay) (fGA q jetPay) (cOA q prices) (crc q prices) (crd q TF) (fDM q jetPay) (aM0 q z2) (avc q z2) (hVo q band) (bhY q band) (fEk q band) (eol q band) (cbH q band) (byB q band) (bFV q band) (bYs q band) (fGG q band) (fGq q jetPay) (fGs q jetPay) (fDh q TF) (cOx q TF) (ems q TF) (am8 q z2) (auL q z2) (az4 q z2) (uk5 q r.r7) U7 (acQ q geo.tr.1) a28 (HA q r.tn) (dvN q TF) (dvO q TF) (fFX q jetPay) (fFY q jetPay) (crM q TF) (fF4 q jetPay) (fF5 q jetPay) (cq9 q TF) (cra q TF) (usA q geo.tr.2) (u2A q geo.tr.1) (a5K q band) (cdX q band) (fXG q jetPay) (cwK q TF) (af5 q z2) (ap8 q bad8) w9 (cpC q geo.tr.1) (dsZ q env) (afG q geo.tr.2) (ezm q band) (aBT q band) (f5w q jetPay) (f5x q jetPay) (TC q b.kM) w9 (cpC q geo.tr.1) (aNn q geo.tr.2) (aAY q band) (aiR q bad3) (anP q (by dsimp only[q];linarith only[bad4,hHeavy])) (ain q bad6) (aiI q bad7) a17 K4 y5 p6 M0 p7 p0 p2 y8 K5 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) M1 U6 h6 K6 (fnd q G4 pos) (fnf q G3 pos) z4 y3 J3 L7 H7 h0 L1 S9 h5 h3 y2 (EH q pos) p5 z5 H8 y7 w2 y4 w0 z6 h7 H3 V4 V6 V7 V8 X4 G7 L9 S7 N5 N6 G9 D5 N7 w9 N8
    ·exact lFw (z:=q) (⟨⟨⟨⟨⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,proofI11100_15751_410000000_9400_1629_42500_0_0 q badD⟩⟩,⟨proofI11900_16877_410000000_9400_2814_42500_0_0 q badC,⟨proofI12500_17722_410000000_9500_3555_42500_0_0 q badG,proofK22H22X1 q jn fail80⟩⟩⟩,⟨⟨proofK29H29X1 q jn fail80,⟨proofK31H31X1 q jn fail80,cuB q bad10⟩⟩,⟨cPx q fail80,⟨proofY214 q hHeavy,proofY299 q hL81⟩⟩⟩⟩,(by rcases (c128 rfl).2.1 with q81|q81;left;exact proofY409 q q81;right;exact proofY410 q q81)⟩,⟨(by rcases (c128 rfl).2.2.1 with q81|q81|q81;left;exact proofY411 q q81;right;left;exact proofY412 q q81;right;right;exact proofY413 q q81),(by rcases (c128 rfl).2.2.2.1 with q81|q81|q81|q81;left;exact proofY414 q q81;right;left;exact proofY415 q q81;right;right;left;exact proofY416 q q81;right;right;right;exact ⟨proofY417 q q81.1,⟨proofY418 q q81.1,proofY419 q q81.2⟩⟩)⟩⟩,⟨⟨(by rcases (c128 rfl).2.2.2.2.2.1 with q81|q81|q81|q81|q81|q81|q81;left;exact proofY426 q q81;right;left;exact proofY427 q q81;right;right;left;exact proofY428 q q81;right;right;right;left;exact proofY429 q q81;right;right;right;right;left;exact proofY430 q q81;right;right;right;right;right;left;exact proofY431 q q81;right;right;right;right;right;right;exact proofY432 q q81),(by rcases (c128 rfl).2.2.2.2.2.2 with q81|q81|q81|q81;left;exact proofY433 q q81;right;left;exact proofY434 q q81;right;right;left;exact proofY435 q q81;right;right;right;exact proofY436 q q81)⟩,⟨(by rcases band.r83s10 rfl with q81|q81|q81|q81;left;exact proofY316 q q81;right;left;exact proofY317 q q81;right;right;left;exact proofY318 q q81;right;right;right;exact proofY319 q q81),⟨(by rcases band.u81a rfl with q81|q81|q81|q81;left;exact proofY289 q q81;right;left;exact proofY290 q q81;right;right;left;exact proofY291 q q81;right;right;right;exact proofY292 q q81),(by rcases band.u81b rfl with q81|q81|q81|q81;left;exact proofY293 q q81;right;left;exact proofY294 q q81;right;right;left;exact proofY295 q q81;right;right;right;exact proofY296 q q81)⟩⟩⟩⟩) (aHa q prices) (cbc q prices) (fEC q jetPay) (fEH q jetPay) (fEI q jetPay) (cON q TF) (fEJ q jetPay) (Ql q b.kU) (elY q prices) (dum q TF) (fBN q jetPay) (dur q rich80) (fBW q rich80) (aZf q prices) (bFj q prices) (fBZ q jetPay) (fB0 q jetPay) (bcx q bad4) (bOg q fail80) (cTC q band) (fIs q band) (dvU q band) (aPn q bad1) (amB q gate.crossEven73) (bNh q r.hb) (ueo q b.p11) (uwd q b.r2) (VJ q b.r0) (uoP q b.r1) (uiz q b.r3) (udy q r.un) (ujs q r.ixn) (Np q b.hz) V4 (cOx q TF) (ems q TF) (fGq q jetPay) (fGs q jetPay) (a1N q prices) (cOA q prices) (ige q prices) (crc q prices) (igg q prices) (igh q prices) (crd q TF) (fDM q jetPay) (igu q prices) (igv q prices) (aSR q z2) (aMZ q z2) (aHe q z2) (aHf q z2) (aM0 q z2) (avc q z2) (bHo q band) (byS q band) (eok q band) (eol q band) (cbH q band) (byB q band) (bFV q band) (ep7 q band) (cO5 q band) (bYs q band) (fGG q band) (ish q (aeP.2.2 rfl) neg) (bN9 q band) (iyL q (aeP.2.1.2 rfl rfl neg)) (ilW q jetPay) (fGA q jetPay) (atm q r.r1) H8 (cq9 q TF) (cra q TF) (am8 q z2) (auL q z2) (az4 q z2) y8 p5 (uhS q b.mI) (dvN q TF) (dvO q TF) (fFX q jetPay) (fFY q jetPay) (crM q TF) (fF4 q jetPay) (fF5 q jetPay) (fDl q jetPay) (fDt q jetPay) (aUj q geo.tr.2) (u2A q geo.tr.1) (blA q geo.tr.1) (cac q band) (a5K q band) (bAe q mv.Ov.sh) (aBT q band) (af5 q z2) (ap8 q bad8) (TC q b.kM) (umJ q ln) (cwK q TF) (fXG q jetPay) (HA q r.tn) w0 z5 (f5x q jetPay) (f5w q jetPay) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) z6 (a8b q prices) (dsZ q env) G9 (aAY q band) (aiR q bad3) (anP q (by dsimp only[q];linarith only[bad4,hHeavy])) (ain q bad6) (aiI q bad7) a17 a28 y5 p6 p0 p2 w8 K5 z7 z9 (uz5 q w1 neg) (ui5 q y1 neg) U6 h6 K6 U7 (fx0 q G4 neg) (ei7 q G3 neg) z4 y3 J3 L7 H7 h0 L1 h5 h3 y2 z3 y7 y4 h7 H3 V6 V7 V8 X4 G7 L9 S7 N9 F0 Q0
   | d =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,extra81,c64,c128,c32⟩:=js
    norm_num at cashmin
    have Q2:=(c128 rfl).1
    have E2:JB+cash<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    have G3:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have G4:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:iW:=⟨JB,back,lI,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have jS:=band.cutAll73 (by decide)
    norm_num at jS
    have w3:=band.aao (by decide)
    have y1:=aeP.1.1
    norm_num at y1
    have w1:=aeP.1.2
    norm_num at w1
    have a17:=aek q z2
    have a28:=awn q w3
    have K4:=urv q r.r2
    have y5:=TZ q b.kJ
    have p6:=ue8 q r.r3
    have z0:=TC q b.kM
    have M0:=uz4 q r.r5
    have p7:=Vj q b.p12
    have p0:=ud8 q r.r0
    have p2:=uen q r.r4
    have y8:=Sm q b.lG
    have w8:=ueE q r.r6
    have D2:=uk5 q r.r7
    have K5:=hES q cashmin
    have z7:=umS q jS
    have z9:=uoQ q mn
    have U5:=hEU q E2
    have K6:=u3s q boostT
    have z4:=QY q band.cc
    have y3:=Tq q r.dn
    have J3:=uiY q bound
    have L7:=uid q gm
    have H7:=uiE q gn
    have h0:=ufd q r.ha
    have L1:=ug3 q jn
    have S9:=umJ q ln
    have h5:=uge q lm
    have h3:=ufe q r.sn
    have y2:=TM q b.p9
    have z3:=OS q b.lH
    have p5:=VB q b.lH
    have z5:=UK q b.p8
    have H8:=ujf q b.mI
    have y7:=QG q band.xx
    have w2:=Ql q b.kU
    have z6:=Ot q b.n3
    have h7:=bQw q TF
    have V3:=lUP q jetPay
    have I6:=lUR q jetPay
    have V9:=lUd q jetPay
    have J6:=a8b q prices
    have S7:=b9S q prices
    have w9:=uqG q geo.tr.1
    have N1:=lP8 q band
    have N2:=lP9 q band
    have G9:=hKu q band
    have D5:=cpM q band
    have Q0:=hKv q Q2
    have N3:=lQa q band
    have N4:=lQb q band
    by_contra! jR
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact lFt (z:=q) (⟨⟨⟨⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA⟩,⟨proofK31H31X1 q jn fail80,fF3 q TF⟩⟩,⟨⟨fBT q TF,fBW q rich80⟩,⟨eox q prices,⟨proofY214 q hHeavy,proofY299 q hL81⟩⟩⟩⟩,⟨fEk q band,eok q band⟩⟩,⟨⟨eol q band,cbH q band⟩,⟨fGG q band,bN9 q band⟩⟩⟩) (aHa q prices) (fEz q jetPay) (cbc q prices) (cON q TF) (dur q rich80) (aZf q prices) (fET q jetPay) (fEV q jetPay) (bFj q prices) (bcx q bad4) (bOg q fail80) (aHe q z2) (fFV q jetPay) (fFW q jetPay) (crc q prices) (crd q TF) (aSR q z2) (aHf q z2) (aM0 q z2) (avc q z2) (byB q band) (bFV q band) (duI q TF) (cOx q TF) (cra q TF) (az4 q z2) (fGl q jetPay) (fGo q jetPay) (am8 q z2) (auL q z2) (cq9 q TF) (acQ q geo.tr.1) (dvO q TF) (crM q TF) (usA q geo.tr.2) (u2A q geo.tr.1) (cdX q band) (uft q boost0) (fXE q jetPay) (cwK q TF) (af5 q z2) (ap8 q bad8) (fXF q jetPay) (uml q geo.tr.1) w9 (cpC q geo.tr.1) (dsZ q env) (afG q geo.tr.2) (aBT q band) (aII q band) (Ss q b.n0) (O2 q b.n1) (f5o q jetPay) (f5p q jetPay) (i2b q jetPay) (bdS q prices) (HA q r.tn) J6 (i2a q jetPay) w8 w9 (ara q bad5) (aPn q bad1) (aiR q bad3) (anP q (by dsimp only[q];linarith only[bad4,hHeavy])) (ain q bad6) (aiI q bad7) a17 a28 K4 y5 p6 z0 M0 p7 p0 p2 y8 D2 K5 z7 z9 (u1g q w1 pos) (ui4 q y1 pos) U5 K6 (fnd q G4 pos) (fnf q G3 pos) z4 y3 J3 L7 H7 h0 L1 S9 h5 h3 y2 (EH q pos) z3 p5 z5 H8 y7 w2 z6 h7 V3 I6 V9 S7 N1 N2 G9 D5 w9 Q0
    ·exact lFu (z:=q) (⟨⟨⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA⟩,⟨proofK31H31X1 q jn fail80,atm q mv.Ov.lphi⟩⟩,⟨⟨H8,fBW q rich80⟩,⟨proofY214 q hHeavy,⟨proofY267 q cashlo,proofY299 q hL81⟩⟩⟩⟩,bN9 q band⟩) (aHa q prices) (fEz q jetPay) (cbc q prices) (cON q TF) (dur q rich80) (aZf q prices) (fET q jetPay) (fEV q jetPay) (bFj q prices) (bcx q bad4) (bOg q fail80) (ueo q b.p11) D2 (fx0 q G4 neg) (ei7 q G3 neg) (ujs q r.ixn) (cuB q bad10) (anK q z2) (crc q prices) (crd q TF) (az5 q z2) (aSR q z2) (aMZ q z2) (aHe q z2) (aHf q z2) (aM0 q z2) (avc q z2) (byS q band) (cbH q band) (byB q band) (bFV q band) (ep7 q band) (cO5 q band) (dvU q band) (bYs q band) (VJ q b.r0) z5 (am8 q z2) (auL q z2) (az4 q z2) (fGl q jetPay) (fGo q jetPay) y8 (uiz q b.r3) z9 (uft q boost0) (uhS q b.mI) (fFV q jetPay) (fFW q jetPay) (dvO q TF) (crM q TF) (duI q TF) (fDh q TF) (fDi q TF) (cOx q TF) (ems q TF) (cq9 q TF) (cra q TF) (u0O q band) (aUj q geo.tr.2) Q0 (aWq q band) (a78 q band) (blA q geo.tr.1) (a5K q band) (bP0 q band) (aAY q band) (aBT q band) (bHo q band) (af5 q z2) (ap8 q bad8) (fXE q jetPay) (cwK q TF) (umJ q ln) (HA q r.tn) (fXF q jetPay) (aGa q bad9) z0 (Ss q b.n0) (O2 q b.n1) (f5o q jetPay) (f5p q jetPay) (dsZ q env) (cT5 q band) (ara q bad5) (aiR q bad3) (anP q (by dsimp only[q];linarith only[bad4,hHeavy])) (ain q bad6) (aiI q bad7) a17 a28 y5 p6 p0 p2 w8 K5 z7 (uz5 q w1 neg) (ui5 q y1 neg) U5 K6 z4 y3 J3 L7 H7 h0 L1 h5 h3 y2 z3 y7 w2 z6 h7 V3 V9 J6 S7 N3 N4
   | z =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,extra81,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:iW:=⟨JB,back,lI,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have jS:=band.cutAll73 (by decide)
    norm_num at jS
    have y1:=aeP.1.1
    norm_num at y1
    have w1:=aeP.1.2
    norm_num at w1
    have a17:=aek q z2
    have y5:=TZ q b.kJ
    have p6:=ue8 q r.r3
    have z0:=TC q b.kM
    have p0:=ud8 q r.r0
    have w8:=ueE q r.r6
    have z7:=umS q jS
    have z4:=QY q band.cc
    have y3:=Tq q r.dn
    have J3:=uiY q bound
    have L7:=uid q gm
    have L1:=ug3 q jn
    have z1:=RL q band.cap
    have S9:=umJ q ln
    have y2:=TM q b.p9
    have z3:=OS q b.lH
    have z5:=UK q b.p8
    have y7:=QG q band.xx
    have y4:=Ss q b.n0
    have w0:=O2 q b.n1
    have H3:=bdS q prices
    have V5:=lUU q jetPay
    have I7:=lVf q jetPay
    have I8:=lVj q jetPay
    have J6:=a8b q prices
    have G7:=fsr q TF
    have J1:=cLw q prices
    have L9:=b98 q prices
    by_contra! jR
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact lFx (z:=q) (aHa q prices) (uft q boost0) (Ot q b.n3) (aZf q prices) (bFj q prices) (bES q band) (uz4 q r.r5) (Vj q b.p12) (uen q r.r4) (awn q w3) y3 (VB q b.lH) (ujf q b.mI) (bQw q TF) (uge q lm) (uiE q gn) (aiI q bad7) jf75 (f5y q jetPay) w8 (ufd q r.ha) (ufe q r.sn) z3 (uqG q geo.tr.1) (ain q bad6) a17 y5 p6 z0 p0 z7 (ui4 q y1 pos) z4 J3 L7 L1 z1 S9 y2 z5 y7 y4 w0 H3 V5 I8 J6 J1 L9
    ·exact lFy (z:=q) (aHa q prices) (uft q boost0) (aZf q prices) (bFj q prices) (bES q band) (ufd q r.ha) (ufe q r.sn) (uz4 q r.r5) (Vj q b.p12) z7 (VB q b.lH) (ujf q b.mI) (bQw q TF) (uiE q gn) (uml q geo.tr.1) (uen q r.r4) (awn q w3) z1 (Ql q b.kU) (Ot q b.n3) (fxk q TF) (b9S q prices) (uge q lm) (aiR q bad3) (aiI q bad7) jf75 (f5y q jetPay) (anP q (by dsimp only[q];linarith only[bad4,hHeavy])) (ain q bad6) a17 y5 p6 z0 p0 w8 (uz5 q w1 neg) (ui5 q y1 neg) z4 y3 J3 L7 L1 S9 y2 z3 z5 y7 y4 w0 H3 V5 I7 J6 G7 L9
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have w3:=band.aao (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have a17:=aek q z2
   have a19:=Sx q gate.short41b
   have a28:=awn q w3
   have y5:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have z0:=TC q b.kM
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have w8:=ueE q r.r6
   have z7:=umS q jS
   have z9:=uoQ q mn
   have S3:=unh q r.bn
   have h6:=uft q boost0
   have y3:=Tq q r.dn
   have S4:=ulq q jt
   have y6:=udy q r.un
   have H7:=uiE q gn
   have h0:=ufd q r.ha
   have z1:=RL q band.cap
   have h5:=uge q lm
   have h3:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have y4:=Ss q b.n0
   have z6:=Ot q b.n3
   have h7:=bQw q TF
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lFr (z:=q) (byb q prices) (aHa q prices) (ugu q r.ht) (QG q band.xx) (aZf q prices) a17 a19 a28 y5 p6 z0 p0 p2 w8 z7 z9 (ui4 q y1 pos) (ugM q jR) S3 h6 y3 S4 y6 H7 z1 h5 y2 z3 y4 z6 h7
   ·exact lFs (z:=q) (aba q gate.crossFour68) (aHa q prices) (ugu q r.ht) (QG q band.xx) (aZf q prices) a17 a19 a28 y5 p6 p0 p2 w8 z7 z9 (ui5 q y1 neg) (ugM q jR) S3 h6 y3 S4 y6 H7 h0 z1 h5 h3 y2 z3 y4 z6 h7
theorem mIZ {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 128 d->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 128 d C S74->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 128 d C->0<=d.total 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have w3:=band.aao (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a28:=awn q w3
 have y5:=TZ q b.kJ
 have z0:=TC q b.kM
 have p7:=Vj q b.p12
 have y9:=ueo q b.p11
 have S1:=uwd q b.r2
 have y8:=Sm q b.lG
 have w4:=VJ q b.r0
 have L6:=uoP q b.r1
 have L3:=uiz q b.r3
 have z7:=umS q jS
 have z9:=uoQ q mn
 have z4:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have z8:=HA q (le_refl 0)
 have w6:=ui6 q ht
 have y6:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have p5:=VB q b.lH
 have z5:=UK q b.p8
 have L8:=uhS q b.mI
 have y7:=QG q band.xx
 have w2:=Ql q b.kU
 have j4:=uuE q rfl
 have w7:=ug5 q rfl
 have K7:=Np q b.hz
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z6:=Ot q b.n3
 have h8:=dG0 q (by simpa only [q,y0] using TF)
 have D7:=eBS q (by simpa only [q,y0] using prices)
 have S5:=dG5 q (by simpa only [q,y0] using prices)
 have Q3:=lSw q (by simpa only [q,y0] using TF) rfl (by norm_num [q])
 have D1:=lTM q (by simpa only [q,y0] using TF) rfl
 have S6:=cpZ q (by simpa only [q,y0] using TF) rfl
 have U9:=lT3 q (by simpa only [q,y0] using spduo) rfl
 have j9:=ee3 q (by simpa only [q,y0] using TF)
 have j5:=frA q (by simpa only [q,y0] using prices)
 have J1:=cLw q (by simpa only [q,y0] using prices)
 have w9:=uqG q geo.tr.1
 have Q8:=uws q geo.tr.1
 have H2:=usA q geo.tr.2
 have H0:=a78 q band
 have S2:=hKC q band
 have U2:=lQf q band
 have D6:=lQg q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9v (z:=q) (aHa q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (QG q band.xx) a19 a28 y5 z0 y9 y8 z7 z9 (ui4 q y1 pos) (ugS q jR) y3 y6 z1 y2 z5 y4 z6 h8 D7
  ·exact k9w (z:=q) (aHa q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (QG q band.xx) a19 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugS q jR) y3 y6 z1 y2 z3 y4 z6 h8 D7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9x (z:=q) (⟨⟨y5,⟨aHa q (by simpa only [q,y0] using prices),z1⟩⟩,⟨⟨K7,bdS q (by simpa only [q,y0] using prices)⟩,⟨ax9 q (by simpa only [q,y0] using prices),ad7 q gate.cross22⟩⟩⟩) (u0O q band) a18 z8 z5 (aUR q band) (aII q band) a9 a20 a28 z0 p7 y9 y8 w4 L6 z7 z9 (ui4 q y1 pos) (uf9 q jR) z4 y3 w6 y6 y2 (EH q pos) z3 p5 y7 w7 y4 w0 h8 S5 D1 S6 j9 S2 H0 Q8 H2
  ·exact k9y (z:=q) (⟨⟨aHa q (by simpa only [q,y0] using prices),⟨z1,K7⟩⟩,⟨bdS q (by simpa only [q,y0] using prices),⟨ax9 q (by simpa only [q,y0] using prices),ad7 q gate.cross22⟩⟩⟩) (u0O q band) (aUj q geo.tr.2) H2 (u2A q geo.tr.1) (bxP q band) a18 z8 w2 (bxO q (by simpa only [q,y0] using prices)) p5 p7 L6 L8 L3 w9 Q8 (bHn q (by rcases geo.degrees.first with e|e;left;unfold lZ.aQN at e;linarith only[e];right;unfold lZ.aQO at e;linarith only[e])) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (bdF q band) (cwn q band) (cT9 q band) (aUR q band) (aII q band) a9 a20 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (uf9 q jR) z4 y3 w6 y6 y2 z3 y7 w7 y4 w0 h8 S5 D1 S6 j9 U2 H0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9z (z:=q) (Nb q gate.crossEven73x77) (a1N q (by simpa only [q,mul_zero,add_zero] using prices)) (awn q w3) (cPJ q (by simpa only [q,y0] using prices)) (aar q gate.cross3) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(a9m q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(a9m q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | z=>exact(Or.inr ⟨(b1C q J75 jf75 (by simpa only [q,y0] using jp75)),(b1D q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a13 (ahs q jR) y5 z0 y9 z7 z9 (ui4 q y1 pos) y3 w6 y6 z1 y2 (EH q pos) z5 y7 w2 y4 z6 h8 j5
  ·exact k9A (z:=q) (Nb q gate.crossEven73x77) (a1N q (by simpa only [q,mul_zero,add_zero] using prices)) (QY q band.cc) (O2 q b.n1) (cPJ q (by simpa only [q,y0] using prices)) (aar q gate.cross3) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(a9m q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(a9m q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | z=>exact(Or.inr ⟨(b1C q J75 jf75 (by simpa only [q,y0] using jp75)),(b1D q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a13 (ahs q jR) y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) y3 w6 y6 z1 y2 z3 y7 w2 y4 z6 h8 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laH (z:=q) (⟨⟨aHa q (by simpa only [q,y0] using prices),⟨z1,K7⟩⟩,⟨bdS q (by simpa only [q,y0] using prices),⟨ax9 q (by simpa only [q,y0] using prices),ad7 q gate.cross22⟩⟩⟩) z4 w6 w0 (u0O q band) (aAY q band) a9 a18 a28 y5 z0 p7 y9 S1 y8 w4 L6 z7 z9 (ui4 q y1 pos) (ugA q jR) y3 z8 y6 y2 (EH q pos) z3 p5 z5 y7 w7 y4 h8 S5 D1 S6 j9 D6 H0 w9 H2
  ·exact laI (z:=q) (⟨aHa q (by simpa only [q,y0] using prices),ad7 q gate.cross22⟩) (ajC q gate.wr72) (Np q b.hz) (bdS q (by simpa only [q,y0] using prices)) (ax9 q (by simpa only [q,y0] using prices)) w6 w0 (blB q band) (bbX q band) (u0O q band) (aAY q band) a9 a18 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugA q jR) z4 y3 z8 y6 y2 z3 y7 w2 w7 y4 h8 S5 D1 S6 j9 D6 H0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laJ (z:=q) (aHa q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (ax9 q (by simpa only [q,y0] using prices)) L6 w9 (aAY q band) (aBT q band) j5 (abq q gate.crossRear9) p7 w4 z3 p5 (ujf q b.mI) (bdS q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (u0O q band) H2 (u2A q geo.tr.1) (aWq q band) (b97 q band) (cac q band) H0 (aar q gate.cross3) a28 w0 (bxO q (by simpa only [q,y0] using prices)) z4 w2 w7 S6 y8 D6 (Lc q gate.crossFour73) a13 y5 z0 y9 z7 z9 (ui4 q y1 pos) (ugL q jR) y3 w6 y6 y2 (EH q pos) z5 y7 j4 y4 h8 Q3 D1 j9
  ·exact laK (z:=q) (cbF q gate.aDA) (HA q (le_refl 0)) (ax9 q (by simpa only [q,y0] using prices)) (blB q band) (u0O q band) (aWq q band) (aAY q band) j5 (abq q gate.crossRear9) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (a4O q band) (cac q band) H0 (aar q gate.cross3) a28 w0 (bxO q (by simpa only [q,y0] using prices)) z4 w2 w7 S6 D6 (Lc q gate.crossFour73) a13 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugL q jR) y3 w6 y6 y2 z3 y7 j4 y4 h8 Q3 D1 j9
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laL (z:=q) (a1N q (by simpa only [q,y0] using prices)) (ax9 q (by simpa only [q,y0] using prices)) (a4O q band) w4 z4 z3 w7 w0 S6 (cNx q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (aar q gate.cross3) y8 z8 (asv q gate.crossEven75) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(a9m q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(a9m q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | z=>exact(Or.inr ⟨(b1C q J75 jf75 (by simpa only [q,y0] using jp75)),(b1D q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (f5v q (by simpa only [q,y0] using prices)) a28 j9 (cT4 q band) a13 y5 z0 y9 z7 z9 (ui4 q y1 pos) (ugK q jR) y3 w6 y6 z1 y2 (EH q pos) z5 y7 w2 y4 z6 h8 j5
  ·exact laM (z:=q) (a1N q (by simpa only [q,y0] using prices)) (O2 q b.n1) (ax9 q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (a4O q band) (aar q gate.cross3) z8 z5 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(a9m q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(a9m q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩⟩) | z=>exact(Or.inr ⟨(b1C q J75 jf75 (by simpa only [q,y0] using jp75)),(b1D q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (f5v q (by simpa only [q,y0] using prices)) a28 j9 (cT4 q band) a13 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugK q jR) y3 w6 y6 z1 y2 z3 y7 w2 y4 z6 h8 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laN (z:=q) (Vj q b.p12) (uwd q b.r2) (Sm q b.lG) (VJ q b.r0) (a1N q (by simpa only [q,mul_zero,add_zero] using prices)) (QY q band.cc) (OS q b.lH) (VB q b.lH) (ujf q b.mI) (ax9 q (by simpa only [q,y0] using prices)) (cPJ q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (bER q geo.tr.2) (usA q geo.tr.2) (bxP q band) (byB q band) a28 (a4O q band) (Nb q gate.crossEven73x77) (byb q (by simpa only [q,mul_zero,add_zero] using prices)) (aar q gate.cross3) z8 j9 (asv q gate.crossEven75) a13 y5 z0 y9 z7 z9 (ui4 q y1 pos) (ugJ q jR) y3 w6 y6 z1 y2 (EH q pos) z5 y7 w2 y4 z6 h8 j5
  ·exact laO (z:=q) (⟨⟨a1N q (by simpa only [q,y0] using prices),ax9 q (by simpa only [q,y0] using prices)⟩,bN9 q band⟩) w7 S6 (cPJ q (by simpa only [q,y0] using prices)) a28 z4 (Nb q gate.crossEven73x77) (a4O q band) (aZw q gate.crossEven75x77) (aar q gate.cross3) z8 j9 (asv q gate.crossEven75) a13 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugJ q jR) y3 w6 y6 z1 y2 z3 y7 w2 y4 z6 h8 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laP (z:=q) (⟨⟨⟨⟨aHa q (by simpa only [q,y0] using prices),ujf q b.mI⟩,⟨Ql q b.kU,fIU q gate.apT⟩⟩,bES q band⟩,⟨eol q band,⟨bN9 q band,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩⟩⟩) (Sx q gate.short41b) (Np q b.hz) (ax9 q (by simpa only [q,y0] using prices)) (byB q band) z4 (u0O q band) a9 a18 a20 a28 y5 z0 p7 y9 S1 y8 w4 L6 z7 z9 (ui4 q y1 pos) (ugC q jR) y3 z8 y6 y2 (EH q pos) z3 p5 z5 y7 w7 y4 h8 D1 S6 j9 D6 H0 w9 H2
  ·exact laQ (z:=q) (⟨⟨⟨aHa q (by simpa only [q,y0] using prices),⟨z6,fIU q gate.apT⟩⟩,⟨bFV q band,bN9 q band⟩⟩,⟨a5K q band,⟨bP0 q band,byS q band⟩⟩⟩) (Sx q gate.short41b) (Np q b.hz) (ax9 q (by simpa only [q,y0] using prices)) (bES q band) (a8c q band) (u0O q band) (aAY q band) a9 a18 a20 a28 y5 z0 y9 y8 w4 z7 z9 (ui5 q y1 neg) (ugC q jR) z4 y3 z8 y6 y2 z3 y7 w2 w7 y4 h8 D1 S6 j9 D6 H0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laR (z:=q) z1 w7 S6 j5 (a8b q (by simpa only [q,y0] using prices)) a13 a28 y9 y8 w4 z7 z9 (ui4 q y1 pos) (ugE q jR) y3 y6 y2 (EH q pos) z3 y7 j4 y4 z6 Q3 D1 j9 J1
  ·exact laS (z:=q) y9 w4 z1 w7 S6 (a8b q (by simpa only [q,y0] using prices)) a13 a28 y8 L3 z7 z9 (ui5 q y1 neg) (ugE q jR) y3 y6 y2 z3 L8 y7 j4 y4 z6 Q3 D1 j9 j5 J1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDM (z:=q) y5 z0 z8 y2 (a8b q (by simpa only [q,y0] using prices)) a10 a19 a28 y9 y8 w4 z7 z9 (ui4 q y1 pos) (ugB q jR) y3 y6 (EH q pos) z3 y7 w7 K7 y4 w0 z6 D1 j9
  ·exact lDN (z:=q) z8 y2 (a8b q (by simpa only [q,y0] using prices)) a10 a19 a28 y9 y8 w4 L3 z7 z9 (ui5 q y1 neg) (ugB q jR) y3 y6 z3 L8 y7 w7 K7 y4 w0 z6 D1 j9
 ·by_contra! jR
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laT (z:=q) z8 (amy q j0) (azd q j8) (amz q H1) p7 p5 (ujf q b.mI) y8 w9 H0 a18 a28 j9 (bxO q (by simpa only [q,y0] using prices)) (cwB q (by simpa only [q,y0] using spduo)) (j1 q H1 b.n3) a9 a20 y5 z0 y9 z7 z9 (ui4 q y1 pos) (amY q b.n3 j0) (ajp q b.n3 j8) y3 w6 y6 z1 y2 (EH q pos) z5 y7 w7 y4 w0 S6 U9
  ·exact laU (z:=q) (amy q j0) (azd q j8) (amz q H1) z8 h8 z4 (bdF q band) a18 a28 j9 (bxO q (by simpa only [q,y0] using prices)) (cwB q (by simpa only [q,y0] using spduo)) (j1 q H1 b.n3) a9 a20 y5 z0 y9 y8 z7 z9 (ui5 q y1 neg) (amY q b.n3 j0) (ajp q b.n3 j8) y3 w6 y6 z1 y2 z5 y7 w7 y4 w0 S6 U9
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laV (z:=q) (⟨ax9 q (by simpa only [q,y0] using prices),cbF q gate.aDA⟩) (abq q gate.crossRear9) (UK q b.p8) (bxO q (by simpa only [q,y0] using prices)) z1 a13 a28 y9 y8 w4 z7 z9 (ui4 q y1 pos) (ugj q badL) y3 w6 y6 y2 (EH q pos) z3 y7 j4 y4 w0 Q3 j9 j5
  ·exact laW (z:=q) (⟨ax9 q (by simpa only [q,y0] using prices),cbF q gate.aDA⟩) p7 y9 w4 (abq q gate.crossRear9) Q8 (aar q gate.cross3) z1 (a8b q (by simpa only [q,y0] using prices)) (bxO q (by simpa only [q,y0] using prices)) (b98 q (by simpa only [q,y0] using prices)) a13 a28 y8 L3 z7 z9 (ui5 q y1 neg) (ugj q badL) y3 w6 y6 y2 z3 L8 y7 j4 y4 w0 Q3 j9 j5 J1
theorem l3V {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 128 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 128 d->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 128 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 128 .skip db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 128 d C S74->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 128 d C->0<=d.total 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have w3:=band.aao (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a28:=awn q w3
 have y5:=TZ q b.kJ
 have p6:=ue8 q r.r3
 have z0:=TC q b.kM
 have p7:=Vj q b.p12
 have p0:=ud8 q r.r0
 have p2:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w8:=ueE q r.r6
 have D2:=uk5 q r.r7
 have z7:=umS q jS
 have z9:=uoQ q mn
 have z4:=QY q band.cc
 have y3:=Tq q r.dn
 have J0:=ujr q S0
 have z8:=HA q r.tn
 have J4:=ugu q r.ht
 have y6:=udy q r.un
 have S8:=ujs q r.ixn
 have h0:=ufd q r.ha
 have z1:=RL q band.cap
 have h3:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have p5:=VB q b.lH
 have z5:=UK q b.p8
 have H8:=ujf q b.mI
 have y7:=QG q band.xx
 have w2:=Ql q b.kU
 have w7:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z6:=Ot q b.n3
 have h8:=dG0 q TF
 have K8:=f9z q TF
 have X1:=hMb q TF
 have X2:=hMk q TF
 have j9:=ee3 q TF
 have X5:=hMZ q TF
 have J1:=cLw q prices
 have S7:=b9S q prices
 have D3:=uml q geo.tr.1
 have X7:=bbX q band
 have G2:=u0O q band
 have I9:=u4T q geo.tr.1
 have C0:=uww q geo.tr.2
 have Q7:=frr q band
 have Q9:=ejg q band
 have K1:=bWz q band
 have F1:=fxe q band
 have K2:=lPz q band
 have F2:=hVk q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFz (z:=q) (TC q b.kM) (ana q mv.dn mv.tn (p1 mv.dn jR)) (du4 q TF) h8 (a8c q band) (a5K q band) (b98 q prices) (aUR q band) p0 w8 z3 w7 (cpZ q TF rfl) (NT q gate.nqFour76) (Lc q gate.crossFour73) w0 z6 (bdS q prices) (a8b q prices) z4 w2 K2 a9 a10 a19 a28 y5 p6 p2 z7 z9 (ui4 q y1 pos) (ahl q mv.dn mv.tn (p1 mv.dn jR)) J4 y6 h0 z1 h3 y2 (EH q pos) y7 y4 j9 J1
  ·exact lFA (z:=q) (ana q mv.dn mv.tn (p1 mv.dn jR)) (du4 q TF) h8 (a8c q band) (aWq q band) (bP0 q band) (aAY q band) (byS q band) (cQX q band) (b98 q prices) (aUR q band) w7 (cpZ q TF rfl) (NT q gate.nqFour76) (Lc q gate.crossFour73) w0 z6 (bdS q prices) (a8b q prices) z4 w2 K2 a9 a10 a19 a28 y5 p6 p0 p2 w8 z7 z9 (ui5 q y1 neg) (ahl q mv.dn mv.tn (p1 mv.dn jR)) J4 y6 h0 z1 h3 y2 z3 y7 y4 j9 J1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFB (z:=q) a19 y5 z0 y9 y8 z7 z9 (ui4 q y1 pos) (ugb q jR) y3 z8 y6 z1 y2 z5 y7 w0 z6 j9
  ·exact lFC (z:=q) a19 y5 z0 y9 y8 w8 z7 z9 (ui5 q y1 neg) (ugb q jR) y3 z8 y6 S8 z1 y2 z3 y7 w0 z6 j9
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFD (z:=q) (el0 q prices) (duw q TF) (aZf q prices) (bFj q prices) y4 (Np q b.hz) (u3s q boostT) (cpZ q TF rfl) (VJ q b.r0) z3 (cNx q prices) (bdS q prices) (urv q mv.Ov.ldeg) D3 (afG q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) tp75),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) tp75),(a9m q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) tp75),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) tp75),(a9m q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z=>exact(Or.inr ⟨(b1C q J75 jf75 jp75),(b1D q J75 jf75 jp75)⟩)) a19 a28 y5 z0 p7 y9 y8 z7 z9 (ui4 q y1 pos) z4 y3 J0 z8 y6 z1 y2 (EH q pos) p5 z5 H8 y7 w7 w0 z6 h8 K8 X1 X2 j9 X5 S7 F1 K2 Q7 G2 D3 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lFE (z:=q) (⟨⟨hNh q TF,proofY187 q (by dsimp only[q];linarith only[neg])⟩,proofCredit q b.n0 ⟨ht,jR⟩⟩) (aHa q prices) (el0 q prices) (el1 q TF) (aZf q prices) (duw q TF) z5 (Np q b.hz) y4 (u3s q boostT) (cpZ q TF rfl) (dG5 q prices) (a8b q prices) (bxO q prices) (cNx q prices) p5 D3 G2 (cwn q band) (aBT q band) (aII q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) tp75),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) tp75),(a9m q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) tp75),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) tp75),(a9m q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z=>exact(Or.inr ⟨(b1C q J75 jf75 jp75),(b1D q J75 jf75 jp75)⟩)) (VJ q b.r0) (bdS q prices) (cT5 q band) a19 a28 y5 z0 p7 y9 y8 w8 D2 z7 z9 (ui5 q y1 neg) z4 y3 J0 z8 y6 S8 z1 y2 z3 y7 w2 w7 w0 z6 h8 K8 X1 X2 j9 X5 S7 Q9 F2 X7 K1 I9 C0 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have a17:=aek q z2
   have y5:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have z0:=TC q b.kM
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have w8:=ueE q r.r6
   have z7:=umS q jS
   have z9:=uoQ q mn
   have h6:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have J3:=uiY q bound
   have L7:=uid q gm
   have L1:=ug3 q jn
   have z1:=RL q band.cap
   have h5:=uge q lm
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z5:=UK q b.p8
   have y7:=QG q band.xx
   have y4:=Ss q b.n0
   have w0:=O2 q b.n1
   have h8:=dG0 q TF
   have K8:=f9z q TF
   have X1:=hMb q TF
   have X2:=hMk q TF
   have j9:=ee3 q TF
   have X5:=hMZ q TF
   have X6:=hNh q TF
   have S7:=b9S q prices
   have F3:=lPA q band
   have F4:=hVl q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lFF (z:=q) (⟨⟨ax9 q prices,proofY46 q gate.blH⟩,bN9 q band⟩) (awn q w3) (du4 q TF) (el1 q TF) (aZf q prices) (aSR q z2) (aHe q z2) (aHf q z2) (aM0 q z2) (avc q z2) (uk5 q r.r7) (HA q r.tn) (am8 q z2) (auL q z2) (az4 q z2) (ugu q r.ht) (duw q TF) (uz4 q r.r5) (u3s q boostT) (uiE q gn) (umJ q ln) (ug5 q rfl) (cpZ q TF rfl) (a8b q prices) (af5 q z2) (usA q geo.tr.2) (u2A q geo.tr.1) (bxP q band) (hVq q band) (cac q band) (aAY q band) (Ot q b.n3) (aiR q bad3) (Vj q b.p12) (Sm q b.lG) (VB q b.lH) (ujf q b.mI) h8 (atm q mv.Ov.lphi) (urv q mv.Ov.ldeg) (ufd q r.ha) (ufe q r.sn) (Np q b.hz) (aiI q bad7) w8 z3 (bdS q prices) (Ql q b.kU) (uml q geo.tr.1) (u0O q band) (acQ q geo.tr.1) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) tp75),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) tp75),(a9m q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) tp75),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) tp75),(a9m q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z=>exact(Or.inr ⟨(b1C q J75 jf75 jp75),(b1D q J75 jf75 jp75)⟩)) (bbX q band) (u0O q band) (ejg q band) (hVk q band) (cT5 q band) (anP q bad4) (ain q bad6) a17 y5 p6 z0 p0 p2 z7 z9 (ui4 q y1 pos) h6 z4 y3 J3 L7 L1 h5 y2 (EH q pos) z5 y7 y4 w0 K8 X1 X2 j9 X5 X6 S7 F3
   ·exact lFG (z:=q) (⟨⟨⟨⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,proofI11100_15751_410000000_8600_2814_42500_0_0 q badF⟩,⟨proofI11700_16596_410000000_10950_222_42500_0_0 q badE,proofK26H26X0 q jn z2⟩⟩,⟨⟨proofK29H29X0 q jn z2,proofK31H31X0 q jn z2⟩,⟨crc q prices,⟨umJ q ln,bFj q prices⟩⟩⟩⟩,cQX q band⟩) (auL q z2) (az4 q z2) (awn q w3) (cbc q prices) (du4 q TF) (el1 q TF) (aZf q prices) (ax9 q prices) (aSR q z2) (aHf q z2) (aM0 q z2) (avc q z2) (duw q TF) (anK q z2) (am8 q z2) (HA q r.tn) (eox q prices) (af5 q z2) (Ot q b.n3) (aiR q bad3) (ugu q r.ht) (ufd q r.ha) (ufe q r.sn) w0 (uiE q gn) (aiI q bad7) (Np q b.hz) (ug5 q rfl) (cpZ q TF rfl) (Ql q b.kU) (u0O q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) tp75),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) tp75),(a9m q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(a9k q Pr (by dsimp only [q];linarith only[tc75]) tp75),⟨(a9l q Pr (by dsimp only [q];linarith only[tc75]) tp75),(a9m q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩⟩) | z=>exact(Or.inr ⟨(b1C q J75 jf75 jp75),(b1D q J75 jf75 jp75)⟩)) (bdS q prices) (u0O q band) (ejg q band) (cdX q band) (anP q bad4) (ain q bad6) a17 y5 p6 z0 p0 p2 w8 z7 z9 (ui5 q y1 neg) h6 z4 y3 J3 L7 L1 z1 h5 y2 z3 z5 y7 y4 h8 K8 X1 X2 j9 X5 X6 S7 F4
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have a17:=aek q z2
   have a19:=Sx q gate.short41b
   have a43:=aAf q fit.aoy
   have y5:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have w8:=ueE q r.r6
   have z7:=umS q jS
   have z9:=uoQ q mn
   have h6:=uft q boost0
   have y3:=Tq q r.dn
   have S4:=ulq q jt
   have y6:=udy q r.un
   have H7:=uiE q gn
   have h0:=ufd q r.ha
   have z1:=RL q band.cap
   have h5:=uge q lm
   have h3:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have y7:=QG q band.xx
   have y4:=Ss q b.n0
   have h8:=dG0 q TF
   have j9:=ee3 q TF
   have X6:=hNh q TF
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lFH (z:=q) a17 a19 a43 y5 p6 p0 p2 w8 z7 z9 (ui4 q y1 pos) (ugM q jR) h6 y3 S4 y6 H7 h0 z1 h5 h3 y2 z3 y7 y4 h8 j9 X6
   ·exact lFI (z:=q) a17 a19 a43 y5 p6 p0 p2 w8 z7 z9 (ui5 q y1 neg) (ugM q jR) h6 y3 S4 y6 H7 h0 z1 h5 h3 y2 z3 y7 y4 h8 j9 X6
theorem mI0 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 16 d->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 16 d C S74->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 16 d C->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have y1:=aeP.1.1
 norm_num at y1
 have w1:=aeP.1.2
 norm_num at w1
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have y5:=TZ q b.kJ
 have z0:=TC q b.kM
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w5:=up9 q jS
 have p3:=uuD q mn
 have w4:=VJ q b.r0
 have L3:=uiz q b.r3
 have j2:=edB q w1
 have z4:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have z8:=HA q (le_refl 0)
 have w6:=ui6 q ht
 have y6:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have z5:=UK q b.p8
 have L8:=uhS q b.mI
 have y7:=QG q band.xx
 have w2:=Ql q b.kU
 have w7:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z6:=Ot q b.n3
 have J5:=lS9 q (by simpa only [q,y0] using TF)
 have J9:=ds5 q (by simpa only [q,y0] using TF) rfl
 have H5:=bNl q (by simpa only [q,y0] using TF)
 have j7:=eeu q (by simpa only [q,y0] using TF)
 have h4:=cpP q (by simpa only [q,y0] using TF)
 have J2:=aSq q band
 have U3:=lQh q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laX (z:=q) (Np q b.hz) (afA q gate.cross15) a19 y5 z0 y9 y8 w5 p3 j2 (ujJ q y1 pos) (ugS q jR) z4 y3 z8 w6 y6 z1 y2 z5 y7 y4 z6 J5 H5 j7 h4 J2
  ·exact laY (z:=q) (⟨⟨brz q (by simpa only [q,y0] using TF),proofY19 q b.tight42⟩,alh q band⟩) (Np q b.hz) (afA q gate.cross15) a19 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugS q jR) z4 y3 z8 w6 y6 z1 y2 z5 y7 w2 y4 z6 J5 H5 j7 h4 J2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laZ (z:=q) (Sx q gate.short41b) (afA q gate.cross15) (adB q gate.short63) p3 z8 J5 h4 (alh q band) (Np q b.hz) (b1v q (by simpa only [q,y0] using TF)) (ad7 q gate.cross22) a9 a20 y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) (uf9 q jR) z4 y3 w6 y6 z1 y2 z5 y7 w7 y4 w0 J9 j7
  ·exact la0 (z:=q) (Sx q gate.short41b) (afA q gate.cross15) (adB q gate.short63) z8 w2 J5 h4 (alh q band) (Np q b.hz) (b1v q (by simpa only [q,y0] using TF)) (ad7 q gate.cross22) a9 a20 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (uf9 q jR) z4 y3 w6 y6 z1 y2 z5 y7 w7 y4 w0 J9 j7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact la1 (z:=q) (brz q (by simpa only [q,y0] using TF)) (bNl q (by simpa only [q,y0] using TF)) a12 (ahs q jR) y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) z4 y3 z8 y6 z1 y2 z5 y7 w7 y4 z6 J9 j7 h4
  ·exact la2 (z:=q) (HA q (le_refl 0)) (brz q (by simpa only [q,y0] using TF)) (bNl q (by simpa only [q,y0] using TF)) a12 (ahs q jR) y5 z0 y9 y8 w5 j2 (ujK q y1 neg) z4 y3 y6 z1 y2 z5 y7 w7 y4 z6 J5 J9 j7 h4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact la3 (z:=q) (brz q (by simpa only [q,y0] using TF)) (Np q b.hz) (afA q gate.cross15) (uyi q band) a19 a20 y5 z0 y9 y8 w5 p3 j2 (ujJ q y1 pos) (ugA q jR) z4 y3 z8 w6 y6 z1 y2 z5 y7 y4 z6 J5 H5 j7 h4 U3
  ·exact la4 (z:=q) (⟨⟨brz q (by simpa only [q,y0] using TF),proofY19 q b.tight42⟩,alh q band⟩) (Np q b.hz) (afA q gate.cross15) a19 a20 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugA q jR) z4 y3 z8 w6 y6 z1 y2 z5 y7 w2 y4 z6 J5 H5 j7 h4 J2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact la5 (z:=q) (Ot q b.n3) (afA q gate.cross15) a11 a19 p3 z8 w0 J5 (b1v q (by simpa only [q,y0] using TF)) (abq q gate.crossRear9) (alh q band) (Np q b.hz) (ad7 q gate.cross22) a9 a20 y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) (ugL q jR) z4 y3 w6 y6 z1 y2 z5 y7 w7 y4 J9 j7 h4
  ·exact la6 (z:=q) (Ot q b.n3) (afA q gate.cross15) a11 a19 z8 w2 w0 J5 (b1v q (by simpa only [q,y0] using TF)) (abq q gate.crossRear9) (alh q band) (Np q b.hz) (ad7 q gate.cross22) a9 a20 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugL q jR) z4 y3 w6 y6 z1 y2 z5 y7 w7 y4 J9 j7 h4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact la7 (z:=q) (HA q (le_refl 0)) (brz q (by simpa only [q,y0] using TF)) (bNl q (by simpa only [q,y0] using TF)) a12 y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) (ugK q jR) z4 y3 y6 z1 y2 z5 y7 w7 y4 z6 J5 J9 j7 h4
  ·exact la8 (z:=q) (HA q (le_refl 0)) (brz q (by simpa only [q,y0] using TF)) (bNl q (by simpa only [q,y0] using TF)) a12 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugK q jR) z4 y3 y6 z1 y2 z5 y7 w7 y4 z6 J5 J9 j7 h4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact la9 (z:=q) (aar q gate.cross3) (brz q (by simpa only [q,y0] using TF)) (bNl q (by simpa only [q,y0] using TF)) a10 y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) (ugJ q jR) z4 y3 z8 y6 z1 y2 z5 y7 w7 y4 z6 J9 j7 h4
  ·exact lba (z:=q) (aar q gate.cross3) (brz q (by simpa only [q,y0] using TF)) (bNl q (by simpa only [q,y0] using TF)) a10 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugJ q jR) z4 y3 z8 y6 z1 y2 z5 y7 w7 y4 z6 J9 j7 h4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbb (z:=q) (Np q b.hz) (afA q gate.cross15) (aYQ q band) (dDg q band) a19 y5 z0 y9 y8 w5 p3 j2 (ujJ q y1 pos) (ugC q jR) z4 y3 z8 w6 y6 z1 y2 z5 y7 y4 z6 J5 H5 j7 h4 J2
  ·exact lbc (z:=q) (⟨⟨brz q (by simpa only [q,y0] using TF),proofY19 q b.tight42⟩,alh q band⟩) (Np q b.hz) (afA q gate.cross15) (aYQ q band) (dDg q band) a19 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugC q jR) z4 y3 z8 w6 y6 z1 y2 z5 y7 w2 y4 z6 J5 H5 j7 h4 J2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbd (z:=q) (abq q gate.crossRear9) (brz q (by simpa only [q,y0] using TF)) (b1v q (by simpa only [q,y0] using TF)) a9 (Lc q gate.crossFour73) y5 z0 y9 y8 w5 p3 w4 j2 (ujJ q y1 pos) (ugE q jR) y3 z8 y6 z1 y2 z3 y7 w7 y4 J9 j7 h4
  ·exact lbe (z:=q) (abq q gate.crossRear9) (brz q (by simpa only [q,y0] using TF)) (b1v q (by simpa only [q,y0] using TF)) a9 (Lc q gate.crossFour73) y5 z0 y9 y8 w5 p3 w4 j2 (ujK q y1 neg) (ugE q jR) y3 z8 y6 z1 y2 z3 y7 w7 y4 J9 j7 h4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDO (z:=q) (QY q band.cc) (afA q gate.cross15) (Vj q b.p12) (uwd q b.r2) w4 (uoP q b.r1) L3 z8 y2 z3 (VB q b.lH) (Np q b.hz) z6 H5 (usA q geo.tr.2) (u2A q geo.tr.1) J2 a19 y5 z0 y9 y8 w5 p3 j2 (ujJ q y1 pos) (ugB q jR) y3 w6 y6 z1 (EH q pos) z5 y7 y4 J5 j7 h4
  ·exact lDP (z:=q) (⟨⟨brz q (by simpa only [q,y0] using TF),proofY19 q b.tight42⟩,alh q band⟩) (Ql q b.kU) (afA q gate.cross15) y5 z0 z4 z8 z5 (Np q b.hz) z6 H5 J2 a19 y9 y8 w5 p3 w4 L3 j2 (ujK q y1 neg) (ugB q jR) y3 w6 y6 z1 y2 z3 L8 y7 y4 J5 j7 h4
 ·by_contra! jR
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbf (z:=q) (⟨⟨z6,⟨fIU q gate.apT,proofY19 q b.tight42⟩⟩,⟨aLv q band,b0e q band⟩⟩) (brz q (by simpa only [q,y0] using TF)) (azd q j8) (NT q gate.nqFour76) (Np q b.hz) (aYQ q band) (aIJ q band) (b1v q (by simpa only [q,y0] using TF)) y8 a19 z4 J5 h4 z8 H5 J2 a9 a20 y5 z0 y9 w5 p3 j2 (ujJ q y1 pos) (ajp q b.n3 j8) y3 w6 y6 z1 y2 (EH q pos) z5 y7 w7 y4 w0 J9 j7
  ·exact lbg (z:=q) (⟨⟨⟨⟨brz q (by simpa only [q,y0] using TF),z6⟩,⟨fIU q gate.apT,proofY19 q b.tight42⟩⟩,aLv q band⟩,⟨b0e q band,alh q band⟩⟩) (azd q j8) (NT q gate.nqFour76) (Np q b.hz) (aYQ q band) (aIJ q band) (b1v q (by simpa only [q,y0] using TF)) a19 J5 h4 w5 z8 H5 J2 a9 a20 y5 z0 y9 y8 j2 (ujK q y1 neg) (ajp q b.n3 j8) z4 y3 w6 y6 z1 y2 z5 y7 w2 w7 y4 w0 J9 j7
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbh (z:=q) (⟨⟨⟨Nb q gate.crossEven73x77,⟨a19,z4⟩⟩,⟨⟨w6,cbF q gate.aDA⟩,⟨dw2 q gate.blH,proofY19 q b.tight42⟩⟩⟩,alh q band⟩) (HA q (le_refl 0)) (NT q gate.nqFour76) a10 y5 z0 y9 y8 w5 p3 j2 (ujJ q y1 pos) (umf q badR) y3 y6 z1 y2 z5 y7 w7 y4 z6 J9 H5 j7 h4
  ·exact lbi (z:=q) (⟨⟨⟨⟨Nb q gate.crossEven73x77,a19⟩,⟨z4,w6⟩⟩,⟨⟨z5,cbF q gate.aDA⟩,⟨dw2 q gate.blH,⟨proofY19 q b.tight42,proofY49 q gate.aq6⟩⟩⟩⟩,alh q band⟩) (HA q (le_refl 0)) (NT q gate.nqFour76) a10 y5 z0 y9 y8 w5 p3 w4 j2 (ujK q y1 neg) (umf q badR) y3 y6 z1 y2 z3 y7 w7 y4 z6 J9 H5 j7 h4
theorem l3W {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 16 d->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 16 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 16 d C S74->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 16 d C->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have y1:=aeP.1.1
 norm_num at y1
 have w1:=aeP.1.2
 norm_num at w1
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a35:=aAe q fit.volume
 have a43:=aAf q fit.aoy
 have y5:=TZ q b.kJ
 have p6:=ue8 q r.r3
 have z0:=TC q b.kM
 have p0:=ud8 q r.r0
 have p2:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w5:=up9 q jS
 have w8:=ueE q r.r6
 have j2:=edB q w1
 have S3:=unh q r.bn
 have z4:=QY q band.cc
 have y3:=Tq q r.dn
 have J0:=ujr q S0
 have z8:=HA q r.tn
 have J4:=ugu q r.ht
 have y6:=udy q r.un
 have h0:=ufd q r.ha
 have z1:=RL q band.cap
 have h3:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have z5:=UK q b.p8
 have y7:=QG q band.xx
 have w7:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z6:=Ot q b.n3
 have G6:=hKW q TF
 have X0:=hKY q TF
 have H5:=bNl q TF
 have j7:=eeu q TF
 have h4:=cpP q TF
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFJ (z:=q) a9 a10 (Lc q gate.crossFour73) a35 y5 p6 p0 p2 w5 w8 j2 (ujJ q y1 pos) (ahl q mv.dn mv.tn (p1 mv.dn jR)) z4 y3 J4 y6 z1 y2 z3 y7 y4 H5 h4
  ·exact lFK (z:=q) a9 a10 a35 y5 p6 p0 p2 w5 w8 j2 (ujK q y1 neg) (ahl q mv.dn mv.tn (p1 mv.dn jR)) z4 y3 J4 y6 h0 z1 h3 y2 z3 y7 y4 H5 h4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFL (z:=q) (ujr q S0) (cpP q TF) w7 (ds5 q TF rfl) a8 a19 y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) (ugb q jR) z4 y3 y6 z1 y2 z5 y7 w0 z6 G6 H5 j7
  ·exact lFM (z:=q) (ujr q S0) (cpP q TF) w7 (ds5 q TF rfl) a8 a19 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) (ugb q jR) z4 y3 y6 z1 y2 z5 y7 w0 z6 G6 H5 j7
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFN (z:=q) (⟨⟨w0,irk q gate.bOo⟩,⟨cbG q gate.aBO,proofY130 q (by have aa:=band.mn;norm_num at aa;exact aa)⟩⟩) (Lc q gate.crossFour73) (bg8 q prices) (a9n q prices) (aYQ q band) (bHF q fit.high) (uiz q b.r3) (ui6 q ht) z3 (uhS q b.mI) h4 (btr q prices) (NT q gate.nqFour76) (alh q band) (aar q gate.cross3) (dFi q TF) a19 y6 z1 a8 (p4 q fit.range) (ds5 q TF rfl) (dEj q TF) a10 a43 y5 z0 y9 y8 w5 j2 (ujJ q y1 pos) S3 z4 y3 J0 z8 y2 z5 y7 w7 y4 G6 X0 H5 j7 (u18 q ⟨ht,jR⟩)
  ·exact lFO (z:=q) (bg8 q prices) (a9n q prices) (bHF q fit.high) (VJ q b.r0) (uiz q b.r3) (ui6 q ht) z3 (uhS q b.mI) (Ql q b.kU) w0 h4 (btr q prices) (NT q gate.nqFour76) (alh q band) (aar q gate.cross3) (dFi q TF) a19 y6 z1 a8 (p4 q fit.range) (ds5 q TF rfl) (dEj q TF) a10 a43 y5 z0 y9 y8 w5 j2 (ujK q y1 neg) S3 z4 y3 J0 z8 y2 z5 y7 w7 y4 G6 X0 H5 j7 (u18 q ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have w1:=aeP.1.2
   norm_num at w1
   have a9:=aeZ q gate.crossPlus73
   have a10:=aba q gate.crossFour68
   have a17:=aek q z2
   have y5:=TZ q b.kJ
   have U4:=bNh q r.hb
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have w5:=up9 q jS
   have p3:=uuD q mn
   have w8:=ueE q r.r6
   have j2:=edB q w1
   have h6:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have L7:=uid q gm
   have y6:=udy q r.un
   have S8:=ujs q r.ixn
   have h0:=ufd q r.ha
   have L1:=ug3 q jn
   have z1:=RL q band.cap
   have h5:=uge q lm
   have h3:=ufe q r.sn
   have z3:=OS q b.lH
   have y7:=QG q band.xx
   have y4:=Ss q b.n0
   have G6:=hKW q TF
   have X0:=hKY q TF
   have H5:=bNl q TF
   have j7:=eeu q TF
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lFP (z:=q) (⟨⟨irk q gate.bOo,cbG q gate.aBO⟩,⟨fIV q gate.aM3,⟨payRN13h16G q prices,proofY64 q fit.range⟩⟩⟩) (unh q r.bn) (bg8 q prices) (cbd q prices) (brz q TF) (bhF q z2) (O2 q b.n1) (bHv q prices) (aLv q band) (aIJ q band) (aPo q bad2) (ue8 q r.r3) (umJ q ln) (af5 q z2) (aGa q bad9) (a9n q prices) (btr q prices) (NT q gate.nqFour76) (ad7 q gate.cross22) (aYQ q band) (Lc q gate.crossFour73) (ara q bad5) (dFi q TF) (uiE q gn) (TC q b.kM) (ueo q b.p11) (Sm q b.lG) (Sx q gate.short41b) z4 (ugu q r.ht) (TM q b.p9) (UK q b.p8) (Ot q b.n3) (afA q gate.cross15) (cpP q TF) p0 w8 (ujr q S0) (HA q r.tn) z3 (ug5 q rfl) (dEj q TF) (cdY q band) (aLU q bad0) a9 a10 a17 y5 U4 p2 w5 p3 j2 (ujJ q y1 pos) h6 y3 L7 y6 S8 h0 L1 z1 h5 h3 (EH q pos) y7 y4 G6 X0 H5 j7
   ·exact lFQ (z:=q) (⟨⟨cbG q gate.aBO,fIV q gate.aM3⟩,⟨payRN13h16G q prices,proofY64 q fit.range⟩⟩) (unh q r.bn) (bg8 q prices) (cbd q prices) (brz q TF) (bhF q z2) (O2 q b.n1) (bHv q prices) (ad7 q gate.cross22) (aLv q band) (af5 q z2) (aGa q bad9) (a9n q prices) (btr q prices) (aYQ q band) (aIJ q band) (Lc q gate.crossFour73) (ara q bad5) (dFi q TF) (ue8 q r.r3) (uiE q gn) (TC q b.kM) (ueo q b.p11) (Sm q b.lG) (Sx q gate.short41b) (ugu q r.ht) (TM q b.p9) (UK q b.p8) (Ql q b.kU) (Ot q b.n3) (afA q gate.cross15) (aPo q bad2) (cpP q TF) (umJ q ln) (dEj q TF) (ujr q S0) (HA q r.tn) (ug5 q rfl) p3 (cdY q band) (aLU q bad0) a9 a10 a17 y5 U4 p0 p2 w5 w8 j2 (ujK q y1 neg) h6 z4 y3 L7 y6 S8 h0 L1 z1 h5 h3 z3 y7 y4 G6 X0 H5 j7
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have w1:=aeP.1.2
   norm_num at w1
   have a8:=afA q gate.cross15
   have a10:=aba q gate.crossFour68
   have a17:=aek q z2
   have a19:=Sx q gate.short41b
   have y5:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have z0:=TC q b.kM
   have I4:=atm q r.r1
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have y9:=ueo q b.p11
   have y8:=Sm q b.lG
   have w5:=up9 q jS
   have p3:=uuD q mn
   have w8:=ueE q r.r6
   have D2:=uk5 q r.r7
   have j2:=edB q w1
   have S3:=unh q r.bn
   have h6:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have S4:=ulq q jt
   have J4:=ugu q r.ht
   have y6:=udy q r.un
   have H7:=uiE q gn
   have z1:=RL q band.cap
   have h5:=uge q lm
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z5:=UK q b.p8
   have y7:=QG q band.xx
   have w2:=Ql q b.kU
   have y4:=Ss q b.n0
   have z6:=Ot q b.n3
   have H5:=bNl q TF
   have j7:=eeu q TF
   have h4:=cpP q TF
   have J2:=aSq q band
   have F5:=hKw q
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lFR (z:=q) (⟨ug3 q jn,proofY64 q fit.range⟩) a8 a10 a17 a19 y5 p6 z0 I4 p0 p2 y9 y8 w5 p3 w8 D2 j2 (ujJ q y1 pos) (ugM q jR) S3 h6 z4 y3 S4 J4 y6 H7 z1 h5 y2 z3 z5 y7 y4 z6 H5 j7 h4 J2 F5
   ·exact lFS (z:=q) (⟨ug3 q jn,proofY64 q fit.range⟩) a8 a10 a17 a19 y5 p6 z0 p0 p2 y9 y8 w5 w8 j2 (ujK q y1 neg) (ugM q jR) S3 h6 z4 y3 S4 J4 y6 H7 z1 h5 y2 z3 z5 y7 w2 y4 z6 H5 j7 h4 J2
theorem mI1 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 16 d->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 16 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 16 d C S74->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 16 d C->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have I3:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.Xd with e|e
  ·left
   unfold lZ.ut8 at e
   linear_combination e
  ·right
   unfold lZ.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have y1:=aeP.1.1
 norm_num at y1
 have w1:=aeP.1.2
 norm_num at w1
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have y5:=TZ q b.kJ
 have z0:=TC q b.kM
 have p7:=Vj q b.p12
 have y9:=ueo q b.p11
 have S1:=uwd q b.r2
 have y8:=Sm q b.lG
 have w5:=up9 q jS
 have p3:=uuD q mn
 have w4:=VJ q b.r0
 have L6:=uoP q b.r1
 have L3:=uiz q b.r3
 have I5:=fnc q b.s
 have z4:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have z8:=HA q (le_refl 0)
 have w6:=ui6 q ht
 have y6:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have p5:=VB q b.lH
 have z5:=UK q b.p8
 have H8:=ujf q b.mI
 have L8:=uhS q b.mI
 have y7:=QG q band.xx
 have w2:=Ql q b.kU
 have j4:=uuE q rfl
 have w7:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z6:=Ot q b.n3
 have J8:=bnt q (by simpa only [q,y0] using TF)
 have H9:=eBK q (by simpa only [q,y0] using TF)
 have j6:=dG1 q (by simpa only [q,y0] using TF)
 have L0:=eeX q (by simpa only [q,y0] using TF)
 have Q4:=hVF q (by simpa only [q,y0] using TF) rfl (by norm_num [q])
 have L4:=fye q (by simpa only [q,y0] using TF)
 have D4:=lUu q (by simpa only [q,y0] using TF) rfl (by norm_num [q])
 have Q5:=lUx q (by simpa only [q,y0] using TF) rfl
 have V1:=lUG q (by simpa only [q,y0] using spduo) rfl (by norm_num [q])
 have L5:=uAT8 q (by simpa only [q,y0] using TF)
 have I2:=uwv q I3
 have w9:=uqG q geo.tr.1
 have H6:=uyi q band
 have C1:=u2A q geo.tr.1
 have C6:=bxK q geo.tr.2
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbj (z:=q) (⟨eoj q gate.aJN,aLv q band⟩) (aLh q (by simpa only [q,y0] using TF)) (QG q band.xx) (bnt q (by simpa only [q,y0] using TF)) (aIJ q band) (alh q band) (Np q b.hz) L4 (NT q gate.nqFour76) p5 (aYQ q band) z1 a8 a10 a19 y5 z0 p7 y9 S1 y8 w5 p3 w4 L6 (urw q w1 pos) (ujJ q y1 pos) (ugS q jR) z4 y3 z8 w6 y6 y2 (EH q pos) z3 z5 H8 w7 y4 z6 j6 Q5 L5 H6 w9
  ·exact lbk (z:=q) (aLh q (by simpa only [q,y0] using TF)) (QG q band.xx) (Ql q b.kU) (bnt q (by simpa only [q,y0] using TF)) (eoj q gate.aJN) (dDg q band) (aLv q band) (aYQ q band) a8 (alh q band) z1 a10 a19 y5 z0 y9 y8 w5 p3 w4 (urx q w1 neg) (ujK q y1 neg) (ugS q jR) z4 y3 z8 w6 y6 y2 z3 w7 y4 z6 j6 L0 Q5 H6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbl (z:=q) (aUy q (by simpa only [q,y0] using TF)) (aLh q (by simpa only [q,y0] using TF)) (O2 q b.n1) (bnt q (by simpa only [q,y0] using TF)) z4 z8 L5 (bdI q (by simpa only [q,y0] using TF)) j6 H6 a9 a20 y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (uf9 q jR) y3 w6 y6 z1 y2 z5 y7 j4 y4 H9 Q4 L4
  ·exact lbm (z:=q) (aLh q (by simpa only [q,y0] using TF)) L5 (ad7 q gate.cross22) (NT q gate.nqFour76) (adB q gate.short63) J8 (alh q band) (Np q b.hz) L4 (bdI q (by simpa only [q,y0] using TF)) w5 z8 j6 H6 a9 a20 y5 z0 y9 y8 w4 (urx q w1 neg) (ujK q y1 neg) (uf9 q jR) z4 y3 w6 y6 z1 y2 z3 y7 w2 j4 y4 w0 H9 Q4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbn (z:=q) (aUy q (by simpa only [q,y0] using TF)) (aLh q (by simpa only [q,y0] using TF)) (blX q (by simpa only [q,y0] using TF)) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) z8 z1 H9 (bdI q (by simpa only [q,y0] using TF)) a12 a13 (ahs q jR) y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) y3 y6 y2 z5 y7 j4 y4 z6 J8 j6 L0 D4
  ·exact lbo (z:=q) (uuD q mn) (aUy q (by simpa only [q,y0] using TF)) (aLh q (by simpa only [q,y0] using TF)) (blX q (by simpa only [q,y0] using TF)) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) z8 z1 H9 (bdI q (by simpa only [q,y0] using TF)) a12 a13 (ahs q jR) y5 z0 y9 y8 w5 w4 (urx q w1 neg) (ujK q y1 neg) z4 y3 y6 y2 z3 y7 j4 y4 z6 J8 j6 L0 D4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbq (z:=q) (Vj q b.p12) (uwd q b.r2) (VJ q b.r0) (uoP q b.r1) (aUy q (by simpa only [q,y0] using TF)) (aLh q (by simpa only [q,y0] using TF)) (OS q b.lH) (bnt q (by simpa only [q,y0] using TF)) (uqG q geo.tr.1) (bER q geo.tr.2) (uws q geo.tr.1) (usA q geo.tr.2) (aLv q band) (ad7 q gate.cross22) (alh q band) (Np q b.hz) (aYQ q band) z6 L4 (NT q gate.nqFour76) a8 a9 a19 a20 y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ugA q jR) z4 y3 z8 w6 y6 z1 y2 (EH q pos) z5 y7 w7 y4 H9 j6 Q5 L5 H6
  ·exact lbr (z:=q) (aUy q (by simpa only [q,y0] using TF)) (aLh q (by simpa only [q,y0] using TF)) (Ql q b.kU) (Ot q b.n3) (bnt q (by simpa only [q,y0] using TF)) (aLv q band) (ad7 q gate.cross22) (Np q b.hz) (NT q gate.nqFour76) (aYQ q band) z8 (alh q band) a8 a9 a19 a20 y5 z0 y9 y8 w5 p3 w4 (urx q w1 neg) (ujK q y1 neg) (ugA q jR) z4 y3 w6 y6 z1 y2 z3 y7 w7 y4 H9 j6 L4 Q5 L5 H6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbt (z:=q) (ajC q gate.wr72) (aLh q (by simpa only [q,y0] using TF)) (afA q gate.cross15) j4 a9 Q4 a12 z8 H6 (bdI q (by simpa only [q,y0] using TF)) (Lc q gate.crossFour73) y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ugL q jR) y3 w6 y6 z1 y2 z5 y7 y4 H9 j6 L0 L4
  ·exact lbu (z:=q) (ajC q gate.wr72) (aLh q (by simpa only [q,y0] using TF)) (afA q gate.cross15) w2 j4 a9 Q4 a12 z8 H6 (bdI q (by simpa only [q,y0] using TF)) (Lc q gate.crossFour73) y5 z0 y9 y8 w5 w4 (urx q w1 neg) (ujK q y1 neg) (ugL q jR) z4 y3 w6 y6 z1 y2 z3 y7 y4 H9 j6 L0 L4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbv (z:=q) (aLh q (by simpa only [q,y0] using TF)) (blX q (by simpa only [q,y0] using TF)) (Nb q gate.crossEven73x77) (uyi q band) w0 L4 (aSq q band) z8 z1 H9 (bdI q (by simpa only [q,y0] using TF)) a12 a13 y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ugK q jR) y3 y6 y2 z5 y7 j4 y4 z6 J8 j6 L0 D4
  ·exact lbw (z:=q) (aLh q (by simpa only [q,y0] using TF)) (blX q (by simpa only [q,y0] using TF)) (Nb q gate.crossEven73x77) (uyi q band) w2 w0 L4 (aSq q band) z8 z1 H9 (bdI q (by simpa only [q,y0] using TF)) a12 a13 y5 z0 y9 y8 w5 w4 (urx q w1 neg) (ujK q y1 neg) (ugK q jR) z4 y3 y6 y2 z3 y7 j4 y4 z6 J8 j6 L0 D4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbx (z:=q) (aUy q (by simpa only [q,y0] using TF)) (aLh q (by simpa only [q,y0] using TF)) (blX q (by simpa only [q,y0] using TF)) (afA q gate.cross15) w0 L4 (Nb q gate.crossEven73x77) (uyi q band) a13 z8 a12 y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ugJ q jR) y3 y6 z1 y2 z5 y7 j4 y4 z6 J8 j6 L0 D4
  ·exact lby (z:=q) (aUy q (by simpa only [q,y0] using TF)) (aLh q (by simpa only [q,y0] using TF)) (blX q (by simpa only [q,y0] using TF)) (afA q gate.cross15) w0 L4 (Nb q gate.crossEven73x77) (uyi q band) a13 z8 w2 a12 y5 z0 y9 y8 w5 w4 (urx q w1 neg) (ujK q y1 neg) (ugJ q jR) z4 y3 y6 z1 y2 z3 y7 j4 y4 z6 J8 j6 L0 D4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lau (z:=q) (⟨aUy q (by simpa only [q,y0] using TF),⟨payVX8112 q (by simpa only [q,y0] using prices),proofY48 q gate.bOo⟩⟩) (aLh q (by simpa only [q,y0] using TF)) (QG q band.xx) (bnt q (by simpa only [q,y0] using TF)) (aLv q band) (alh q band) L4 (NT q gate.nqFour76) (Np q b.hz) (aIJ q band) z1 (cdW q band) a8 a10 a19 y5 z0 p7 y9 S1 y8 w5 p3 w4 L6 (urw q w1 pos) (ujJ q y1 pos) (ugC q jR) z4 y3 z8 w6 y6 y2 (EH q pos) z3 p5 z5 H8 w7 y4 z6 j6 Q5 L5 H6 w9
  ·exact lav (z:=q) (⟨⟨⟨aUy q (by simpa only [q,y0] using TF),payVX8112 q (by simpa only [q,y0] using prices)⟩,⟨proofY48 q gate.bOo,proofY49 q gate.aq6⟩⟩,(by rcases band.v812 rfl with q81|q81|q81;left;exact proofY442 q q81;right;left;exact proofY443 q q81;right;right;exact proofY444 q q81)⟩) (aLh q (by simpa only [q,y0] using TF)) (QG q band.xx) (Ql q b.kU) (bnt q (by simpa only [q,y0] using TF)) (aLv q band) L4 (NT q gate.nqFour76) (Np q b.hz) (aIJ q band) C6 (alh q band) z1 (cdW q band) a8 a10 a19 y5 z0 p7 y9 S1 y8 w5 p3 w4 L6 (urx q w1 neg) (ujK q y1 neg) (ugC q jR) z4 y3 z8 w6 y6 y2 z3 p5 z5 L8 w7 y4 z6 j6 L0 Q5 L5 I2 H6 C1 C6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laz (z:=q) (Lc q gate.crossFour73) (aUy q (by simpa only [q,y0] using TF)) (HA q (le_refl 0)) (aLh q (by simpa only [q,y0] using TF)) (blX q (by simpa only [q,y0] using TF)) a12 z1 j6 (bdI q (by simpa only [q,y0] using TF)) a13 y9 y8 w5 p3 w4 (urw q w1 pos) (ujJ q y1 pos) (ugE q jR) y3 w6 y6 y2 (EH q pos) z3 y7 j4 y4 H9 L0 Q4 L4 D4
  ·exact laA (z:=q) (aUy q (by simpa only [q,y0] using TF)) (aLh q (by simpa only [q,y0] using TF)) (blX q (by simpa only [q,y0] using TF)) a12 y9 w4 z8 z1 j6 (bdI q (by simpa only [q,y0] using TF)) (Lc q gate.crossFour73) a13 y8 w5 p3 L3 (urx q w1 neg) (ujK q y1 neg) (ugE q jR) y3 w6 y6 y2 z3 L8 y7 j4 y4 H9 L0 Q4 L4 D4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDQ (z:=q) (aUy q (by simpa only [q,y0] using TF)) (bNO q (by simpa only [q,y0] using TF)) (aLh q (by simpa only [q,y0] using TF)) (RL q band.cap) (UK q b.p8) (QG q band.xx) (bnt q (by simpa only [q,y0] using TF)) a10 (alh q band) (NT q gate.nqFour76) y5 z0 p7 S1 L6 L3 z8 p5 (Np q b.hz) j6 I2 (usA q geo.tr.2) C1 (aSq q band) a8 a19 y9 y8 w5 p3 w4 (urw q w1 pos) (ujJ q y1 pos) (ugB q jR) y3 w6 y6 y2 (EH q pos) z3 y4 z6 L4 L5
  ·exact lDR (z:=q) (aba q gate.crossFour68) (aUy q (by simpa only [q,y0] using TF)) (bNO q (by simpa only [q,y0] using TF)) (aLh q (by simpa only [q,y0] using TF)) (RL q band.cap) (QG q band.xx) (Ql q b.kU) (bnt q (by simpa only [q,y0] using TF)) (alh q band) (NT q gate.nqFour76) y5 z0 z4 z8 (Np q b.hz) j6 (aSq q band) a8 a19 y9 y8 w5 p3 w4 L3 (urx q w1 neg) (ujK q y1 neg) (ugB q jR) y3 w6 y6 y2 z3 L8 y4 z6 L4 L5
 ·by_contra! jR
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H1:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laB (z:=q) (⟨⟨fIU q gate.apT,payRN8h16psi q (by simpa only [q,y0] using TF)⟩,dDg q band⟩) (aUy q (by simpa only [q,y0] using TF)) (bNO q (by simpa only [q,y0] using TF)) (aLh q (by simpa only [q,y0] using TF)) a10 z6 J8 (b0e q band) a11 (ad7 q gate.cross22) (alh q band) (Np q b.hz) L4 (azd q j8) (NT q gate.nqFour76) y8 a19 z4 z8 a8 L5 (bdI q (by simpa only [q,y0] using TF)) (cdY q band) a9 a20 y5 z0 y9 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (amY q b.n3 j0) (ajp q b.n3 j8) y3 w6 y6 z1 y2 (EH q pos) z5 y7 j4 y4 w0 H9 V1
  ·exact laC (z:=q) (⟨⟨fIU q gate.apT,payRN8h16psi q (by simpa only [q,y0] using TF)⟩,dDg q band⟩) (aUy q (by simpa only [q,y0] using TF)) (bNO q (by simpa only [q,y0] using TF)) (aLh q (by simpa only [q,y0] using TF)) a10 a11 z6 J8 (b0e q band) (ad7 q gate.cross22) (Np q b.hz) (azd q j8) (NT q gate.nqFour76) (alh q band) z1 L4 a8 L5 (ez8 q (by simpa only [q,y0] using TF)) y8 z8 L0 (ajp q b.n3 j8) w5 (bdI q (by simpa only [q,y0] using TF)) (cdY q band) a9 a19 a20 y5 z0 y9 w4 (urx q w1 neg) (ujK q y1 neg) I5 (amY q b.n3 j0) z4 y3 w6 y6 y2 z3 z5 y7 w2 j4 y4 w0 H9 V1
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laD (z:=q) (⟨⟨⟨a19,aUy q (by simpa only [q,y0] using TF)⟩,⟨cbF q gate.aDA,proofY49 q gate.aq6⟩⟩,alh q band⟩) (aLh q (by simpa only [q,y0] using TF)) (blX q (by simpa only [q,y0] using TF)) (NT q gate.nqFour76) a10 y8 z1 z6 L0 L4 a13 w4 z8 z3 (f4w q band) (Lc q gate.crossFour73) a12 y5 z0 y9 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (umf q badR) y3 w6 y6 y2 (EH q pos) z5 y7 j4 y4 J8 H9 j6 D4
  ·exact laE (z:=q) (⟨⟨⟨a19,aUy q (by simpa only [q,y0] using TF)⟩,⟨z4,⟨cbF q gate.aDA,proofY49 q gate.aq6⟩⟩⟩,alh q band⟩) (aLh q (by simpa only [q,y0] using TF)) (blX q (by simpa only [q,y0] using TF)) (NT q gate.nqFour76) a10 z1 z6 L0 L4 a13 z8 (f4w q band) (Lc q gate.crossFour73) a12 y5 z0 y9 y8 w5 p3 w4 (urx q w1 neg) (ujK q y1 neg) (umf q badR) y3 w6 y6 y2 z3 y7 j4 y4 J8 H9 j6 D4
theorem l3X {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 16 d->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 16 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 16 d C S74->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 16 d C->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have y1:=aeP.1.1
 norm_num at y1
 have w1:=aeP.1.2
 norm_num at w1
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=afA q gate.cross15
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a43:=aAf q fit.aoy
 have y5:=TZ q b.kJ
 have p6:=ue8 q r.r3
 have z0:=TC q b.kM
 have p0:=ud8 q r.r0
 have p2:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w5:=up9 q jS
 have p3:=uuD q mn
 have w8:=ueE q r.r6
 have z4:=QY q band.cc
 have y3:=Tq q r.dn
 have J0:=ujr q S0
 have z8:=HA q r.tn
 have y6:=udy q r.un
 have S8:=ujs q r.ixn
 have h0:=ufd q r.ha
 have z1:=RL q band.cap
 have h3:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have z5:=UK q b.p8
 have y7:=QG q band.xx
 have w2:=Ql q b.kU
 have w7:=ug5 q rfl
 have K7:=Np q b.hz
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z6:=Ot q b.n3
 have J8:=bnt q TF
 have H9:=eBK q TF
 have j6:=dG1 q TF
 have L0:=eeX q TF
 have X8:=hLX q TF
 have I1:=lVc q TF
 have D9:=fsu q TF
 have L5:=uAT8 q TF
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFT (z:=q) (aUy q TF) (bNO q TF) (ugu q r.ht) (blX q TF) (Ot q b.n3) (ana q mv.dn mv.tn (p1 mv.dn jR)) w8 z3 (NT q gate.nqFour76) p6 z4 (uiY q bound) S8 h0 h3 (bdI q TF) (Lc q gate.crossFour73) y5 z0 p0 p2 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ahl q mv.dn mv.tn (p1 mv.dn jR)) y3 y6 z1 y2 (EH q pos) z5 y7 y4 w0 H9 j6 L0 I1
  ·exact lFU (z:=q) (aUy q TF) (bNO q TF) (ana q mv.dn mv.tn (p1 mv.dn jR)) (blX q TF) z4 (ugu q r.ht) z6 L5 (aZP q mv.dn mv.tn (p1 mv.dn jR)) (ilP q prices) (NT q gate.nqFour76) (bdI q TF) (Lc q gate.crossFour73) y5 p6 p0 p2 w5 p3 w8 (urx q w1 neg) (ujK q y1 neg) (ahl q mv.dn mv.tn (p1 mv.dn jR)) y3 y6 h0 z1 h3 y2 z3 y7 y4 w0 H9 j6 L0 I1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFV (z:=q) a8 a19 y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) (ugb q jR) y3 J0 y6 z1 y2 z5 y7 w7 w0 z6 J8 j6
  ·exact lFW (z:=q) a8 a19 y5 z0 y9 y8 w8 (urx q w1 neg) (ujK q y1 neg) (ugb q jR) z4 y3 J0 y6 S8 z1 y2 z3 y7 w2 w7 w0 z6 J8 j6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lFX (z:=q) (aUy q TF) (bNO q TF) (QY q band.cc) (bg8 q prices) (cbd q prices) (cOj q TF) (a9n q prices) (NT q gate.nqFour76) a8 a11 (btx q fit.size) (uuE q rfl) y4 w0 z6 L0 (hVF q TF rfl (by norm_num [q,ht,hu])) (fye q TF) (bdI q TF) (btr q prices) (aSq q band) (unh q r.bn) y6 z1 J8 (aeZ q gate.crossPlus73) (p4 q fit.range) a19 a43 y5 z0 y9 y8 w5 p3 (urw q w1 pos) (ujJ q y1 pos) y3 J0 z8 y2 z5 y7 w7 K7 H9 j6 X8 D9 L5 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lFY (z:=q) (aUy q TF) (bNO q TF) (bg8 q prices) (cOj q TF) (a9n q prices) w2 w0 z6 (fye q TF) (ez8 q TF) (btr q prices) (NT q gate.nqFour76) (aSq q band) w5 p3 (VJ q b.r0) (unh q r.bn) z8 (aeZ q gate.crossPlus73) L5 (p4 q fit.range) a19 a43 y5 z0 y9 y8 w8 (urx q w1 neg) (ujK q y1 neg) z4 y3 J0 y6 S8 z1 y2 z3 y7 w7 K7 J8 H9 j6 X8 D9 (u18 q ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have w1:=aeP.1.2
   norm_num at w1
   have a8:=afA q gate.cross15
   have a9:=aeZ q gate.crossPlus73
   have a10:=aba q gate.crossFour68
   have a17:=aek q z2
   have a19:=Sx q gate.short41b
   have a20:=ajC q gate.wr72
   have a46:=bHF q fit.high
   have y5:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have z0:=TC q b.kM
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have y9:=ueo q b.p11
   have w5:=up9 q jS
   have p3:=uuD q mn
   have w8:=ueE q r.r6
   have S3:=unh q r.bn
   have h6:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have J3:=uiY q bound
   have L7:=uid q gm
   have J4:=ugu q r.ht
   have y6:=udy q r.un
   have H7:=uiE q gn
   have h0:=ufd q r.ha
   have L1:=ug3 q jn
   have z1:=RL q band.cap
   have S9:=umJ q ln
   have h5:=uge q lm
   have h3:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z5:=UK q b.p8
   have y7:=QG q band.xx
   have w2:=Ql q b.kU
   have y4:=Ss q b.n0
   have w0:=O2 q b.n1
   have H9:=eBK q TF
   have j6:=dG1 q TF
   have L0:=eeX q TF
   have X8:=hLX q TF
   have D9:=fsu q TF
   have L5:=uAT8 q TF
   have H6:=uyi q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lFZ (z:=q) (⟨a8P q gate.aq6,payRN13h16G q prices⟩) (aUy q TF) (HA q r.tn) (bg8 q prices) (cbd q prices) (cOj q TF) (Ot q b.n3) (bhF q z2) (aAe q fit.volume) (Vj q b.p12) (VJ q b.r0) (uk5 q r.r7) (ujf q b.mI) (aGa q bad9) (anK q z2) (fDz q prices) (acQ q geo.tr.1) (alh q band) (ara q bad5) (Sm q b.lG) J4 (ad7 q gate.cross22) (aIJ q band) (aLv q band) (Lc q gate.crossFour73) (bHv q prices) (a9n q prices) (btr q prices) a10 p0 p2 S3 z4 y6 z1 a9 (bnt q TF) L0 (uge q lm) (uiE q gn) a19 j6 (aPo q bad2) p6 a20 H9 (p4 q fit.range) H6 (aLU q bad0) a8 a17 a46 y5 z0 y9 w5 p3 w8 (urw q w1 pos) (ujJ q y1 pos) h6 y3 J3 L7 h0 L1 S9 h3 y2 z3 z5 y7 w2 y4 w0 X8 D9 L5
   ·exact lF0 (z:=q) (⟨a8P q gate.aq6,payRN13h16G q prices⟩) (aUy q TF) (bNO q TF) (HA q r.tn) (aLh q TF) (bg8 q prices) (blX q TF) (cbd q prices) (cOj q TF) (O2 q b.n1) (Ot q b.n3) (Lc q gate.crossFour73) S9 (fDz q prices) (btr q prices) (ad7 q gate.cross22) (aIJ q band) (aLv q band) a8 (Sm q b.lG) w2 (bnt q TF) (bHv q prices) (a9n q prices) (alh q band) (ara q bad5) (aPo q bad2) (aLU q bad0) a9 a10 a17 a19 a20 y5 p6 z0 p0 p2 w5 p3 w8 (urx q w1 neg) (ujK q y1 neg) S3 h6 z4 y3 J3 L7 J4 y6 H7 L1 z1 h5 y2 z3 z5 y7 y4 H9 j6 L0 D9 L5 H6
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have w1:=aeP.1.2
   norm_num at w1
   have a8:=afA q gate.cross15
   have a9:=aeZ q gate.crossPlus73
   have a10:=aba q gate.crossFour68
   have a17:=aek q z2
   have a19:=Sx q gate.short41b
   have a43:=aAf q fit.aoy
   have y5:=TZ q b.kJ
   have z0:=TC q b.kM
   have p0:=ud8 q r.r0
   have p2:=uen q r.r4
   have y9:=ueo q b.p11
   have y8:=Sm q b.lG
   have w5:=up9 q jS
   have p3:=uuD q mn
   have w8:=ueE q r.r6
   have S3:=unh q r.bn
   have h6:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have S4:=ulq q jt
   have y6:=udy q r.un
   have H7:=uiE q gn
   have L1:=ug3 q jn
   have z1:=RL q band.cap
   have h5:=uge q lm
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z5:=UK q b.p8
   have y4:=Ss q b.n0
   have z6:=Ot q b.n3
   have j6:=dG1 q TF
   have L0:=eeX q TF
   have D9:=fsu q TF
   have L5:=uAT8 q TF
   have H6:=uyi q band
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lE0 (z:=q) (⟨⟨ue8 q r.r3,ufd q r.ha⟩,⟨ufe q r.sn,proofY64 q fit.range⟩⟩) (aUy q TF) (cOj q TF) (aAe q fit.volume) (irk q gate.bOo) (eoj q gate.aJN) (aLv q band) (ugu q r.ht) (Np q b.hz) (a9n q prices) (aIJ q band) (dEk q prices) (bHv q prices) (NT q gate.nqFour76) (aYQ q band) a8 a9 a10 a17 a19 a43 y5 z0 p0 p2 y9 y8 w5 p3 w8 (urw q w1 pos) (ujJ q y1 pos) (ugM q jR) S3 h6 z4 y3 S4 y6 H7 L1 z1 h5 y2 (EH q pos) z3 z5 y4 z6 j6 D9 L5 H6
   ·exact lE1 (z:=q) (⟨bg8 q prices,proofY64 q fit.range⟩) (aUy q TF) (ujr q S0) (aLh q TF) (Ql q b.kU) (ug5 q rfl) (aAe q fit.volume) (VJ q b.r0) (aLv q band) (ugu q r.ht) (Np q b.hz) (aIJ q band) (QG q band.xx) L5 (dEk q prices) (bHv q prices) (a9n q prices) (ez8 q TF) (NT q gate.nqFour76) (aYQ q band) (alh q band) a10 a17 a19 a43 y5 z0 p0 p2 y9 y8 w5 w8 (urx q w1 neg) (ujK q y1 neg) (ugM q jR) S3 h6 z4 y3 S4 y6 H7 L1 z1 h5 y2 z3 z5 y4 z6 j6 L0 D9 H6
end ProximityPrize.SubmissionBinaryLower.ucl
