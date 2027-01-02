import ProximityPrize.SubmissionBinaryLower.Pay81
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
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
import ProximityPrize.SubmissionBinaryLower.PriceLift85x11
import ProximityPrize.SubmissionBinaryLower.PriceLift85x5
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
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
open jZ jZ.jY BetaKernel.Table oG.Frame
set_option maxRecDepth 16000
private theorem w3 {x t a i:ℚ} (h:0<=x) (g:1640000<139*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 2200000
private theorem w4 (q:iW) (h:q.x1+3*(q.x4+q.x5)<=348200):akG q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem w5 (q:iW) (h:q.x4+q.x5<=20272):aE8 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem j9 (q:iW) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):alM q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem L9 (q:iW) (h:2*q.x1+4*(q.x4+q.x5)<3*q.x27+32500):b2V q:=by
 change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0
 linarith only[h]
private theorem y0 (d:jA) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem eDb {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have w2:=tight rfl
 norm_num at w2
 have L3:=band.aao (by decide)
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a28:=awn q L3
 have y5:=TZ q b.kJ
 have y7:=TC q b.kM
 have w8:=Vj q b.p12
 have y6:=ueo q b.p11
 have y8:=Sm q b.lG
 have z9:=VJ q b.r0
 have H6:=uoP q b.r1
 have L1:=uiz q b.r3
 have p3:=umS q jS
 have H2:=uoQ q mn
 have j2:=edH q w2
 have z2:=QY q band.cc
 have y2:=Tq q (le_refl 0)
 have z7:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z5:=RL q band.cap
 have y1:=TM q b.p9
 have z4:=OS q b.lH
 have j0:=VB q b.lH
 have y9:=UK q b.p8
 have h3:=ujf q b.mI
 have L8:=uhS q b.mI
 have z6:=QG q band.xx
 have z3:=Ql q b.kU
 have S4:=uuE q rfl
 have w1:=ug5 q rfl
 have y4:=Ss q b.n0
 have z8:=O2 q b.n1
 have z1:=Ot q b.n3
 have D4:=dG6 q (by simpa only [q,y0] using prices)
 have N4:=i8H q (by simpa only [q,y0] using prices)
 have D8:=lTj q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have Q0:=lTl q (by simpa only [q,y0] using prices) rfl
 have X7:=lSD q (by simpa only [q,y0] using prices) rfl
 have X8:=lTx q (by simpa only [q,y0] using prices) rfl
 have X0:=lTC q (by simpa only [q,y0] using prices) rfl
 have F3:=lUq q (by simpa only [q,y0] using spprices)
 have S9:=lVr q (by simpa only [q,y0] using prices)
 have X4:=hM8 q (by simpa only [q,y0] using prices)
 have H1:=fsy q (by simpa only [q,y0] using prices)
 have J0:=fsC q (by simpa only [q,y0] using prices)
 have D3:=cpU q (by simpa only [q,y0] using prices)
 have H5:=dsm q (by simpa only [q,y0] using prices)
 have L6:=fxq q (by simpa only [q,y0] using prices)
 have J2:=uml q geo.tr.1
 have C9:=uww q geo.tr.2
 have L4:=uqG q geo.tr.1
 have j8:=usA q geo.tr.2
 have G0:=aWq q band
 have J5:=a78 q band
 have Q6:=b97 q band
 have M5:=lQE q band
 have D7:=uvs q geo.tr.1
 have K0:=lQF q band
 have M6:=lQG q band
 have M7:=hVv q band
 have M8:=lQH q band
 have C5:=lQI q band
 have C6:=cac q band
 have M9:=lQJ q band
 have N0:=lQK q band
 have N1:=lQL q band
 have C7:=lQM q band
 constructor
 ·by_contra! jR
  exact k60 (z:=q) a28 (aJX q (by simpa only [q,y0] using prices)) (afA q gate.cross15) (cNv q (by simpa only [q,y0] using prices)) a10 a19 y5 y7 y6 y8 p3 j2 (ugS q jR) z2 y2 z7 y3 z5 y1 y9 w1 y4 Q0 X0 D3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k61 (z:=q) (⟨⟨⟨y5,uwd q b.r2⟩,⟨a1L q (by simpa only [q,y0] using prices),z2⟩⟩,⟨⟨HA q (le_refl 0),bN1 q (by simpa only [q,y0] using prices)⟩,⟨z5,⟨Np q b.hz,ad7 q gate.cross22⟩⟩⟩⟩) Q6 (adB q gate.short63) (aJX q (by simpa only [q,y0] using prices)) (aII q band) a20 a28 y7 w8 y6 y8 z9 H6 p3 H2 j2 (uf9 q jR) y2 z7 y3 y1 (EH q pos) z4 j0 y9 y4 z8 D4 H1 H5 L6 M5 J5 D7 j8
  ·exact k62 (z:=q) (⟨⟨z9,⟨a1L q (by simpa only [q,y0] using prices),HA q (le_refl 0)⟩⟩,⟨bN1 q (by simpa only [q,y0] using prices),⟨z5,z4⟩⟩⟩) (Np q b.hz) (ad7 q gate.cross22) (u0O q band) (bxP q band) (adB q gate.short63) (aJX q (by simpa only [q,y0] using prices)) Q6 C6 a20 a28 y5 y7 y6 y8 p3 j2 (uf9 q jR) z2 y2 z7 y3 y1 y9 z3 y4 z8 D4 H1 H5 L6 K0 J5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k63 (z:=q) (bFh q (by simpa only [q,y0] using prices)) w8 j0 h3 z3 (aJX q (by simpa only [q,y0] using prices)) J2 (aAY q band) (Nb q gate.crossEven73x77) (aar q gate.cross3) H2 a28 a13 (ahs q jR) y5 y7 y6 y8 p3 j2 y2 z7 y3 z5 y1 (EH q pos) y9 z6 S4 y4 z1 D8 S9 D3
  ·exact k64 (z:=q) (bFh q (by simpa only [q,y0] using prices)) z3 (aJX q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (a4O q band) (bxP q band) (aar q gate.cross3) a28 a13 (ahs q jR) y5 y7 y6 y8 z9 p3 j2 z2 y2 z7 y3 z5 y1 z4 z6 S4 y4 z1 D8 S9 D3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k65 (z:=q) (⟨a1L q (by simpa only [q,y0] using prices),ad7 q gate.cross22⟩) (bN1 q (by simpa only [q,y0] using prices)) h3 J2 (aAY q band) z2 (Np q b.hz) (NT q gate.nqFour76) (aUR q band) y4 (aJX q (by simpa only [q,y0] using prices)) (uwd q b.r2) (adB q gate.short63) z5 L6 (HA q le_rfl) z3 G0 (cNv q (by simpa only [q,y0] using prices)) a9 a20 a28 y5 y7 w8 y6 y8 z9 H6 p3 H2 j2 (ugA q jR) y2 z7 y3 y1 (EH q pos) z4 j0 y9 w1 Q0 X7 X8 X0 H1 J0 H5 M6 J5 D7 j8
  ·exact k66 (z:=q) (a1L q (by simpa only [q,y0] using prices)) (bN1 q (by simpa only [q,y0] using prices)) (bbX q band) (aAY q band) (ad7 q gate.cross22) (Np q b.hz) (NT q gate.nqFour76) (aUR q band) y4 (aJX q (by simpa only [q,y0] using prices)) (adB q gate.short63) z5 L6 (HA q le_rfl) (cNv q (by simpa only [q,y0] using prices)) a9 a20 a28 y5 y7 y6 y8 p3 j2 (ugA q jR) z2 y2 z7 y3 y1 y9 z3 w1 Q0 X7 X8 X0 H1 J0 H5 M7 J5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k67 (z:=q) (⟨H6,⟨HA q (le_refl 0),cs8 q gate.aLp⟩⟩) (a1L q (by simpa only [q,y0] using prices)) (bN1 q (by simpa only [q,y0] using prices)) (OS q b.lH) (cej q (by simpa only [q,y0] using prices)) J2 (u0O q band) (aAY q band) (aBT q band) z9 S9 (abq q gate.crossRear9) w8 j0 h3 (aJX q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (u2A q geo.tr.1) z8 H1 G0 (aar q gate.cross3) a13 a28 z2 z3 L6 y8 K0 (Lc q gate.crossFour73) y5 y7 y6 p3 H2 j2 (ugL q jR) y2 z7 y3 z5 y1 (EH q pos) y9 z6 S4 y4 D4 N4 D8 H5
  ·exact k68 (z:=q) (a1L q (by simpa only [q,y0] using prices)) (bN1 q (by simpa only [q,y0] using prices)) (blB q band) (u0O q band) (aAY q band) (aBT q band) (cej q (by simpa only [q,y0] using prices)) S9 (abq q gate.crossRear9) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) z8 H1 (aJX q (by simpa only [q,y0] using prices)) G0 J5 (aar q gate.cross3) a13 a28 y9 z3 L6 K0 (Lc q gate.crossFour73) y5 y7 y6 y8 z9 p3 j2 (ugL q jR) z2 y2 z7 y3 z5 y1 z4 z6 S4 y4 D4 N4 D8 H5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k69 (z:=q) (bN1 q (by simpa only [q,y0] using prices)) (bFh q (by simpa only [q,y0] using prices)) z9 z4 z8 (abq q gate.crossRear9) (duR q (by simpa only [q,y0] using spprices)) (Nb q gate.crossEven73x77) (HA q le_rfl) (cej q (by simpa only [q,y0] using prices)) (aJX q (by simpa only [q,y0] using prices)) L6 z2 (aar q gate.cross3) z1 (aRe q band) (asv q gate.crossEven75) y6 a28 y9 J0 a13 y5 y7 y8 p3 H2 j2 (ugK q jR) y2 z7 y3 z5 y1 (EH q pos) z6 z3 S4 y4 D8 S9 D3
  ·exact k7a (z:=q) (bN1 q (by simpa only [q,y0] using prices)) (bFh q (by simpa only [q,y0] using prices)) z8 (abq q gate.crossRear9) (duR q (by simpa only [q,y0] using spprices)) (aRe q band) (Nb q gate.crossEven73x77) (aar q gate.cross3) (aJX q (by simpa only [q,y0] using prices)) (HA q le_rfl) (cej q (by simpa only [q,y0] using prices)) H2 y9 L6 z1 C5 (aII q band) (asv q gate.crossEven75) a28 J0 a13 y5 y7 y6 y8 z9 p3 j2 (ugK q jR) z2 y2 z7 y3 z5 y1 z4 z6 z3 S4 y4 D8 S9 D3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7b (z:=q) (a1L q (by simpa only [q,y0] using prices)) (bFh q (by simpa only [q,y0] using prices)) w8 (uwd q b.r2) z9 H6 z2 (HA q (le_refl 0)) z4 z8 L6 (cej q (by simpa only [q,y0] using prices)) (abq q gate.crossRear9) (duR q (by simpa only [q,y0] using spprices)) (bxP q band) (aBT q band) (aZw q gate.crossEven75x77) j0 (aJX q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) j8 (u2A q geo.tr.1) (a4O q band) (asv q gate.crossEven75) (aar q gate.cross3) H2 a28 a13 y5 y7 y6 y8 p3 j2 (ugJ q jR) y2 z7 y3 z5 y1 (EH q pos) y9 z6 S4 y4 z1 D8 S9 D3
  ·exact k7c (z:=q) (a1L q (by simpa only [q,y0] using prices)) (bFh q (by simpa only [q,y0] using prices)) z8 H1 L6 (cej q (by simpa only [q,y0] using prices)) (abq q gate.crossRear9) (duR q (by simpa only [q,y0] using spprices)) (Nb q gate.crossEven73x77) H2 (HA q (le_refl 0)) y9 z3 (aJX q (by simpa only [q,y0] using prices)) (a4O q band) J5 (asv q gate.crossEven75) (aar q gate.cross3) a28 a13 y5 y7 y6 y8 z9 p3 j2 (ugJ q jR) z2 y2 z7 y3 z5 y1 z4 z6 S4 y4 z1 D8 S9 D3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7d (z:=q) (a1L q (by simpa only [q,y0] using prices)) (Ot q b.n3) (cpU q (by simpa only [q,y0] using prices)) y9 h3 (u0O q band) w8 H6 (Np q b.hz) (NT q gate.nqFour76) (aUR q band) a19 a28 (HA q le_rfl) (aJX q (by simpa only [q,y0] using prices)) z3 z5 y5 y6 z9 z4 J5 (cNv q (by simpa only [q,y0] using prices)) a9 a20 y7 y8 p3 H2 j2 (ugC q jR) z2 y2 z7 y3 y1 (EH q pos) j0 w1 y4 Q0 X7 X8 X0 H5 M8 C5 G0 C6 J5 D7 j8
  ·exact k7e (z:=q) (a1L q (by simpa only [q,y0] using prices)) (Ot q b.n3) (cpU q (by simpa only [q,y0] using prices)) (adB q gate.short63) (if4 q (by simpa only [q,y0] using prices)) (u0O q band) a19 a28 (HA q le_rfl) (aJX q (by simpa only [q,y0] using prices)) z5 (aUR q band) (cNv q (by simpa only [q,y0] using prices)) a9 a20 y5 y7 y6 y8 p3 j2 (ugC q jR) z2 y2 z7 y3 y1 y9 z3 w1 y4 Q0 X7 X8 X0 H5 M9 N0 G0 N1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7f (z:=q) (Nb q gate.crossEven73x77) (a1L q (by simpa only [q,y0] using prices)) (bN1 q (by simpa only [q,y0] using prices)) (bFh q (by simpa only [q,y0] using prices)) (dsm q (by simpa only [q,y0] using prices)) a13 a28 y6 y8 z9 p3 H2 (ugE q jR) y2 z7 y3 (ukz q kO pos) y1 (EH q pos) z4 y4 z1 S9 H1 J0
  ·exact k7g (z:=q) (Nb q gate.crossEven73x77) (a1L q (by simpa only [q,y0] using prices)) (bFh q (by simpa only [q,y0] using prices)) (RL q band.cap) (dsm q (by simpa only [q,y0] using prices)) a13 a28 y6 z9 L1 p3 H2 j2 (ugE q jR) y2 z7 y3 y1 z4 L8 y4 z1 S9 X4 H1 J0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDs (z:=q) (ui6 q rfl) a10 a19 a28 y6 y8 z9 p3 H2 (ugB q jR) y2 y3 (ukz q kO pos) y1 (EH q pos) z4 w1 y4 z1 Q0 H1 H5
  ·exact lDt (z:=q) (ui6 q rfl) a10 a19 a28 y6 y8 z9 L1 p3 H2 j2 (ugB q jR) y2 y3 y1 z4 L8 w1 y4 z1 Q0 H1 H5
 ·by_contra! jR
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7h (z:=q) (amy q w7) (amz q H3) (aJX q (by simpa only [q,y0] using prices)) z2 z3 (aUR q band) (j9 q H3 b.n3) (adB q gate.short63) a28 a20 y5 y7 w8 y6 y8 z9 H6 p3 H2 j2 (amY q b.n3 w7) y2 z7 y3 y1 (EH q pos) z4 j0 y9 y4 z8 D4 F3 H1 H5 L6 C7 J5 Q6 J2 j8
  ·exact k7i (z:=q) (⟨a1L q (by simpa only [q,y0] using prices),⟨Np q b.hz,fIU q gate.apT⟩⟩) (aJX q (by simpa only [q,y0] using prices)) (amy q w7) (amz q H3) (aUR q band) (j9 q H3 b.n3) (adB q gate.short63) a28 a20 y5 y7 w8 y6 y8 z9 H6 p3 H2 j2 (amY q b.n3 w7) z2 y2 z7 y3 y1 (u6I q neg) z4 j0 y9 h3 z3 y4 z8 D4 F3 H1 H5 L6 C7 J5 Q6 L4 C9
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7j (z:=q) (⟨dG6 q (by simpa only [q,y0] using prices),⟨cbF q gate.aDA,payRN22h128F q (by simpa only [q,y0] using prices)⟩⟩) (TC q b.kM) (QY q band.cc) (bN1 q (by simpa only [q,y0] using prices)) (bFh q (by simpa only [q,y0] using prices)) (RL q band.cap) (VB q b.lH) (O2 q b.n1) (aJX q (by simpa only [q,y0] using prices)) (fxq q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (bES q band) (uws q geo.tr.1) (usA q geo.tr.2) (cpM q band) (abq q gate.crossRear9) (cbn q (by simpa only [q,y0] using spprices)) (bhE q gate.cross145014) j2 y9 J0 a13 a28 y6 y8 z9 p3 H2 (ugj q badL) y2 z7 y3 (ukz q kO pos) y1 (EH q pos) z4 z6 S4 y4 D8 S9 H1 H5
  ·exact k7k (z:=q) (⟨z6,⟨cbF q gate.aDA,payRN22h128F q (by simpa only [q,y0] using prices)⟩⟩) (a1L q (by simpa only [q,y0] using prices)) (bN1 q (by simpa only [q,y0] using prices)) (bFh q (by simpa only [q,y0] using prices)) (Ot q b.n3) (cpU q (by simpa only [q,y0] using prices)) w8 y8 z2 z5 z8 L6 (aJX q (by simpa only [q,y0] using prices)) (cej q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (a78 q band) D7 (aAY q band) D4 a13 a28 y6 z9 L1 p3 H2 j2 (ugj q badL) y2 z7 y3 y1 z4 L8 y4 S9 X4 H1 J0 H5
theorem hV9 {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have w2:=tight rfl
 norm_num at w2
 have L3:=band.aao (by decide)
 have H0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a28:=awn q L3
 have F8:=urv q r.r2
 have y5:=TZ q b.kJ
 have j5:=ue8 q r.r3
 have y7:=TC q b.kM
 have w8:=Vj q b.p12
 have w6:=ud8 q r.r0
 have h0:=uen q r.r4
 have y6:=ueo q b.p11
 have y8:=Sm q b.lG
 have w9:=ueE q r.r6
 have p3:=umS q jS
 have H2:=uoQ q mn
 have j2:=edH q w2
 have z2:=QY q band.cc
 have y2:=Tq q r.dn
 have L5:=ujr q H0
 have w0:=HA q r.tn
 have h9:=ugu q r.ht
 have y3:=udy q r.un
 have H8:=ufd q r.ha
 have z5:=RL q band.cap
 have H9:=ufe q r.sn
 have y1:=TM q b.p9
 have z4:=OS q b.lH
 have j0:=VB q b.lH
 have y9:=UK q b.p8
 have h3:=ujf q b.mI
 have z6:=QG q band.xx
 have z3:=Ql q b.kU
 have w1:=ug5 q rfl
 have y4:=Ss q b.n0
 have z8:=O2 q b.n1
 have z1:=Ot q b.n3
 have D4:=dG6 q prices
 have K9:=ejh q prices
 have G5:=fr8 q prices
 have X1:=hLJ q prices
 have X4:=hM8 q prices
 have H1:=fsy q prices
 have J0:=fsC q prices
 have D3:=cpU q prices
 have H5:=dsm q prices
 have X5:=hMN q prices
 have L6:=fxq q prices
 have C4:=blB q band
 have U1:=bbX q band
 have Q3:=u0O q band
 have F7:=hVz q band
 have M0:=frr q band
 have L4:=uqG q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact i7v (z:=q) (⟨fIV q gate.aM3,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩) (urv q r.r2) (uz4 q r.r5) (Vj q b.p12) (fBH q prices) (a1L q prices) (ana q mv.dn mv.tn (w3 mv.dn jR)) (aPf q (w3 mv.dn jR)) (ujr q H0) (HA q r.tn) (UK q b.p8) (ujf q b.mI) (ug5 q rfl) (dG6 q prices) (a8P q gate.aq6) (cbG q gate.aBO) (bFU q gate.aF6) (aZP q mv.dn mv.tn (w3 mv.dn jR)) y8 j0 (fGu q prices) (cbn q spprices) L4 (afG q geo.tr.2) (aBT q band) (bhY q band) (aUR q band) (aRe q band) (Np q b.hz) D3 H5 L6 (NT q gate.nqFour76) (Lc q gate.crossFour73) (aJX q prices) (dEE q prices) J0 z2 z3 z5 w6 w9 z4 C4 Q3 a10 a19 a28 y5 j5 h0 p3 H2 j2 (ahl q mv.dn mv.tn (w3 mv.dn jR)) h9 y3 H8 H9 y1 (EH q pos) y4 z8 z1 X4 H1
  ·exact i7w (z:=q) (⟨cbG q gate.aBO,⟨fIV q gate.aM3,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (fBH q prices) (a1L q prices) (aPf q (w3 mv.dn jR)) (ujr q H0) (HA q r.tn) (ug5 q rfl) (dG6 q prices) (a8P q gate.aq6) (cbn q spprices) (bhY q band) (ana q mv.dn mv.tn (w3 mv.dn jR)) (fGu q prices) (aRe q band) (Np q b.hz) D3 H5 L6 (NT q gate.nqFour76) (Lc q gate.crossFour73) (aJX q prices) (dEE q prices) J0 z3 z5 C4 Q3 a10 a19 a28 y5 j5 w6 h0 w9 p3 j2 (ahl q mv.dn mv.tn (w3 mv.dn jR)) z2 h9 y3 H8 H9 y1 z4 y4 z8 z1 X4 H1
 ·by_contra! jR
  exact i7x (z:=q) a19 a28 y5 y7 y6 y8 p3 j2 (ugb q jR) z2 y2 y3 z5 y1 y9 z8 z1 H1 D3
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact i7y (z:=q) (⟨⟨enC q prices,z4⟩,proofCredit q b.n0 ⟨ht,jR⟩⟩) (a1L q prices) (du7 q prices) (cru q prices) (uoP q b.r1) (ens q prices) (cbn q spprices) (dv1 q prices) (a8c q band) (ez3 q prices) (dFc q prices) (aJX q prices) (dEE q prices) H2 (VJ q b.r0) L4 a28 F8 y5 y7 w8 y6 y8 p3 j2 z2 y2 L5 w0 y3 z5 (ukz q kO pos) y1 (EH q pos) j0 y9 h3 z6 z3 w1 y4 z8 z1 D4 K9 G5 X1 H1 J0 H5 X5 L6 F7 C4 M0 Q3 L4 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact i7z (z:=q) (proofCredit q b.n0 ⟨ht,jR⟩) (a1L q prices) (enC q prices) (du7 q prices) (cru q prices) w8 (VJ q b.r0) (uoP q b.r1) H2 z4 h3 (ens q prices) (cbn q spprices) (dv1 q prices) (a8c q band) L4 (ezW q prices) (ezX q prices) (ez3 q prices) (dFc q prices) L6 (aJX q prices) (dEE q prices) (cwn q band) (cwo q band) (cT9 q band) (cd0 q band) (bP4 q band) (ezM q prices) a28 y5 y7 y6 y8 p3 j2 z2 y2 L5 w0 y3 z5 y1 y9 z6 z3 w1 y4 z8 z1 D4 K9 G5 X1 H1 J0 H5 X5 F7 C4 U1 Q3 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have w2:=tight rfl
   norm_num at w2
   have L3:=band.aao (by decide)
   have a17:=aek q failB
   have a28:=awn q L3
   have y5:=TZ q b.kJ
   have j5:=ue8 q r.r3
   have y7:=TC q b.kM
   have w6:=ud8 q r.r0
   have h0:=uen q r.r4
   have w9:=ueE q r.r6
   have p3:=umS q jS
   have j2:=edH q w2
   have H7:=uft q boost0
   have z2:=QY q band.cc
   have y2:=Tq q r.dn
   have S2:=uiY q bound
   have S3:=uid q gm
   have G2:=uiE q gn
   have H8:=ufd q r.ha
   have h7:=ug3 q jn
   have z5:=RL q band.cap
   have D2:=uge q lm
   have H9:=ufe q r.sn
   have y1:=TM q b.p9
   have z4:=OS q b.lH
   have y9:=UK q b.p8
   have z6:=QG q band.xx
   have z3:=Ql q b.kU
   have y4:=Ss q b.n0
   have z8:=O2 q b.n1
   have z1:=Ot q b.n3
   have K9:=ejh q prices
   have G5:=fr8 q prices
   have X1:=hLJ q prices
   have H1:=fsy q prices
   have H5:=dsm q prices
   have X5:=hMN q prices
   have Q3:=u0O q band
   have M1:=hVo q band
   have M2:=fx4 q band
   have M3:=bES q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact i7A (z:=q) (⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA⟩,⟨proofK31H31X0 q jn failB,umJ q ln⟩⟩) (az4 q failB) (a1L q prices) (du7 q prices) (cru q prices) (aSR q failB) (aHf q failB) (aM0 q failB) (avc q failB) (HA q r.tn) (am8 q failB) (auL q failB) (cbn q spprices) (dv1 q prices) (enC q prices) (aBT q band) (bdF q band) (acQ q geo.tr.1) (afG q geo.tr.2) (aZw q gate.crossEven75x77) (uz4 q r.r5) (acQ q geo.tr.1) (aiR q bad3) (aiI q bad7) (af5 q failB) (urv q r.r2) (Vj q b.p12) (Sm q b.lG) (VB q b.lH) (ujf q b.mI) (aJX q prices) (dFc q prices) (ezW q prices) (atm q mv.Ov.lphi) (ezX q prices) (uoQ q mn) (uqG q geo.tr.1) (cT9 q band) (bP4 q band) (aII q band) (ain q bad6) (ezM q prices) (bbX q band) (anP q bad4) a17 a28 y5 j5 y7 w6 h0 w9 p3 j2 H7 z2 y2 S2 S3 G2 H8 h7 D2 H9 y1 (EH q pos) z4 y9 z6 z3 y4 z8 z1 K9 G5 X1 H1 X5 M1 M2 Q3
   ·exact i7B (z:=q) (⟨⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA⟩,⟨proofK31H31X0 q jn failB,⟨umJ q ln,proofY187 q (by dsimp only[q];linarith only[neg])⟩⟩⟩,(by rcases band.r83s11 rfl with q81|q81|q81|q81;left;exact proofY320 q q81;right;left;exact proofY321 q q81;right;right;left;exact proofY322 q q81;right;right;right;exact proofY323 q q81)⟩) (atm q mv.Ov.lphi) (uz4 q r.r5) (az4 q failB) (a1L q prices) (du7 q prices) (cru q prices) (ujf q b.mI) (ez3 q prices) (avc q failB) (HA q r.tn) (anK q failB) (am8 q failB) (auL q failB) (enC q prices) (if5 q prices) (aSR q failB) (aHe q failB) (aHf q failB) (aM0 q failB) (aWq q band) (byS q band) (ens q prices) (cbn q spprices) (dv1 q prices) (VB q b.lH) (uhS q b.mI) (bhY q band) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (aBT q band) (bHo q band) (aiR q bad3) (af5 q failB) (aJX q prices) (dFc q prices) (ezW q prices) (Sm q b.lG) (uoQ q mn) (aiI q bad7) (ezX q prices) (hVz q band) (afG q geo.tr.2) (cwn q band) (bP4 q band) (aII q band) (ain q bad6) (ezM q prices) Q3 (anP q bad4) a17 a28 y5 j5 y7 w6 h0 w9 p3 j2 H7 z2 y2 S2 S3 G2 H8 h7 z5 D2 H9 y1 z4 y9 z6 z3 y4 z8 z1 K9 G5 X1 H1 H5 X5 M3
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have w2:=tight rfl
   norm_num at w2
   have a10:=aba q gate.crossFour68
   have y5:=TZ q b.kJ
   have y7:=TC q b.kM
   have w6:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y8:=Sm q b.lG
   have w9:=ueE q r.r6
   have p3:=umS q jS
   have H2:=uoQ q mn
   have j2:=edH q w2
   have z2:=QY q band.cc
   have y2:=Tq q r.dn
   have h9:=ugu q r.ht
   have y3:=udy q r.un
   have h7:=ug3 q jn
   have y1:=TM q b.p9
   have z4:=OS q b.lH
   have y9:=UK q b.p8
   have y4:=Ss q b.n0
   have z1:=Ot q b.n3
   have N5:=lTm q prices
   have N7:=lTv q prices
   have N9:=cNv q prices
   have G5:=fr8 q prices
   have J0:=fsC q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact i7C (z:=q) (a1L q prices) (cru q prices) (ue8 q r.r3) (awn q L3) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (uge q lm) (uiE q gn) (aek q failB) (aJX q prices) (aar q gate.cross3) (uen q r.r4) z2 (RL q band.cap) (ejh q prices) (cpU q prices) (w5 q fit.low) (w4 q fit.range) a10 y5 y7 w6 y6 p3 H2 j2 (ugM q jR) y2 h9 y3 h7 y1 (EH q pos) y9 y4 z1 N5 N7 N9 G5 J0
   ·exact i7D (z:=q) (a1L q prices) (cru q prices) (ue8 q r.r3) (awn q L3) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (uge q lm) (uiE q gn) (aek q failB) (aJX q prices) (aar q gate.cross3) (uen q r.r4) (RL q band.cap) (ejh q prices) (cpU q prices) (w5 q fit.low) (w4 q fit.range) a10 y5 y7 w6 y8 w9 p3 j2 (ugM q jR) z2 y2 h9 y3 h7 y1 z4 y9 y4 z1 N5 N7 N9 G5 J0
theorem jUK {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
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
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have y5:=TZ q b.kJ
 have y7:=TC q b.kM
 have w8:=Vj q b.p12
 have y6:=ueo q b.p11
 have y8:=Sm q b.lG
 have j1:=up9 q jS
 have G1:=uuD q mn
 have z9:=VJ q b.r0
 have H6:=uoP q b.r1
 have L1:=uiz q b.r3
 have N3:=jmz q (by simpa only [q,y0] using spprices)
 have J6:=cY1 q (by simpa only [q,y0] using prices)
 have z2:=QY q band.cc
 have y2:=Tq q (le_refl 0)
 have w0:=HA q (le_refl 0)
 have z7:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z5:=RL q band.cap
 have y1:=TM q b.p9
 have z4:=OS q b.lH
 have y9:=UK q b.p8
 have h3:=ujf q b.mI
 have L8:=uhS q b.mI
 have z6:=QG q band.xx
 have z3:=Ql q b.kU
 have y4:=Ss q b.n0
 have z8:=O2 q b.n1
 have z1:=Ot q b.n3
 have C1:=lTU q (by simpa only [q,y0] using prices)
 have j4:=ee4 q (by simpa only [q,y0] using prices)
 have p6:=ee5 q (by simpa only [q,y0] using prices)
 have L0:=ejm q (by simpa only [q,y0] using prices)
 have L4:=uqG q geo.tr.1
 have J3:=uyi q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact i7E (z:=q) (Np q b.hz) (NT q gate.nqFour76) (ad7 q gate.cross22) (alh q band) a8 a19 y5 y7 w8 y6 y8 j1 z9 H6 (ugS q jR) J6 z2 y2 w0 y3 z5 (ukz q kO pos) y1 (EH q pos) z4 y9 h3 z6 y4 z1 j4 p6 L0 J3 L4
  ·exact i7F (z:=q) (NT q gate.nqFour76) (ad7 q gate.cross22) y9 (Np q b.hz) (alh q band) a8 a19 y5 y7 w8 y6 y8 j1 z9 H6 (ugS q jR) J6 z2 y2 w0 y3 z5 (urz q kO neg) y1 z4 h3 z6 z3 y4 z1 j4 p6 L0 J3 L4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact i7G (z:=q) (⟨⟨⟨ca3 q (by simpa only [q,y0] using prices),⟨cq2 q (by simpa only [q,y0] using prices),cY1 q (by simpa only [q,y0] using prices)⟩⟩,⟨ad7 q gate.cross22,⟨proofY189 q (by dsimp only[q];linarith only[tight rfl]),proofY19 q b.tight42⟩⟩⟩,b0e q band⟩) (adB q gate.short63) j1 G1 z9 w0 z4 (VB q b.lH) p6 (usA q geo.tr.2) (u2A q geo.tr.1) (aSq q band) a20 y5 y7 y6 y8 (uf9 q jR) z2 y2 z7 y3 z5 (ukz q kO pos) y1 (EH q pos) y9 z6 y4 z8 C1 j4
  ·exact i7H (z:=q) (alh q band) w0 y9 p6 (by have w2:=tight rfl;norm_num at w2;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [w2]) j1 (adB q gate.short63) J3 a20 y5 y7 y6 y8 z9 (uf9 q jR) z2 y2 z7 y3 z5 (urz q kO neg) y1 z4 z6 z3 y4 z8 C1 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact i7I (z:=q) a12 (ahs q jR) y5 y7 y6 y8 j1 z2 y2 w0 y3 z5 (ukz q kO pos) y1 y9 y4 z1 j4 p6 L0
  ·exact i7J (z:=q) a12 (ahs q jR) y5 y7 y6 y8 z2 y2 w0 y3 z5 (urz q kO neg) y1 y9 z3 y4 z1 j4 p6 L0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact i7K (z:=q) w8 z9 H6 z4 h3 (Np q b.hz) (NT q gate.nqFour76) (ad7 q gate.cross22) (alh q band) (acQ q geo.tr.1) a8 a19 y5 y7 y6 y8 j1 (ugA q jR) J6 z2 y2 w0 y3 z5 (ukz q kO pos) y1 (EH q pos) y9 z6 y4 z1 j4 p6 L0 J3
  ·exact i7L (z:=q) (NT q gate.nqFour76) (ad7 q gate.cross22) y9 (Np q b.hz) (alh q band) a8 a19 y5 y7 w8 y6 y8 j1 z9 H6 (ugA q jR) J6 z2 y2 w0 y3 z5 (urz q kO neg) y1 z4 h3 z6 z3 y4 z1 j4 p6 L0 J3 L4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact i7M (z:=q) a8 a19 J6 (abq q gate.crossRear9) (alh q band) (Np q b.hz) (ad7 q gate.cross22) a12 a20 z3 z8 (aSq q band) a9 (Lc q gate.crossFour73) y5 y7 y6 y8 j1 (ugL q jR) z2 y2 w0 y3 z5 (ukz q kO pos) y1 y9 z6 y4 C1 j4 p6
  ·exact i7N (z:=q) a8 a12 a20 j1 z8 (aSq q band) (alh q band) a9 (Lc q gate.crossFour73) y5 y7 y6 y8 (ugL q jR) z2 y2 w0 y3 z5 (urz q kO neg) y1 y9 z6 z3 y4 C1 j4 p6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact i7O (z:=q) a12 y5 y7 y6 y8 j1 (ugK q jR) z2 y2 w0 y3 z5 (ukz q kO pos) y1 y9 y4 z1 j4 p6 L0
  ·exact i7P (z:=q) a12 y5 y7 y6 y8 (ugK q jR) z2 y2 w0 y3 z5 (urz q kO neg) y1 y9 z3 y4 z1 j4 p6 L0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lu6 (z:=q) a12 y5 y7 y6 y8 j1 (ugJ q jR) z2 y2 w0 y3 z5 (ukz q kO pos) y1 y9 y4 z1 j4 p6 L0
  ·exact lvb (z:=q) a12 y5 y7 y6 y8 (ugJ q jR) z2 y2 w0 y3 z5 (urz q kO neg) y1 y9 z3 y4 z1 j4 p6 L0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwg (z:=q) (⟨⟨cq2 q (by simpa only [q,y0] using prices),⟨proofY189 q (by dsimp only[q];linarith only[tight rfl]),proofY48 q gate.bOo⟩⟩,aLv q band⟩) (ca3 q (by simpa only [q,y0] using prices)) (Np q b.hz) (NT q gate.nqFour76) (ad7 q gate.cross22) (alh q band) a8 a19 y5 y7 w8 y6 y8 j1 z9 H6 (ugC q jR) J6 z2 y2 w0 y3 z5 (ukz q kO pos) y1 (EH q pos) z4 y9 h3 z6 y4 z1 j4 p6 J3 L4
  ·exact lwr (z:=q) (⟨⟨cq2 q (by simpa only [q,y0] using prices),⟨proofY189 q (by dsimp only[q];linarith only[tight rfl]),proofY48 q gate.bOo⟩⟩,aLv q band⟩) (ca3 q (by simpa only [q,y0] using prices)) (aYQ q band) (NT q gate.nqFour76) (ad7 q gate.cross22) y9 (Np q b.hz) (alh q band) a8 a19 y5 y7 w8 y6 y8 j1 z9 H6 (ugC q jR) J6 z2 y2 w0 y3 z5 (urz q kO neg) y1 z4 h3 z6 z3 y4 z1 j4 p6 J3 L4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwC (z:=q) a9 (Lc q gate.crossFour73) y5 y7 y6 y8 j1 G1 z9 (ugE q jR) J6 y2 w0 y3 z5 (ukz q kO pos) y1 z4 z6 y4 j4 p6
  ·exact lwN (z:=q) a9 (Lc q gate.crossFour73) y5 y7 y6 y8 j1 G1 z9 (ugE q jR) J6 y2 w0 y3 z5 (urz q kO neg) y1 z4 z6 y4 j4 p6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lvY (z:=q) (NT q gate.nqFour76) (ad7 q gate.cross22) (alh q band) w8 (uwd q b.r2) H6 L1 y1 (VB q b.lH) (Np q b.hz) z1 (usA q geo.tr.2) (u2A q geo.tr.1) (aSq q band) a8 a19 y5 y7 y6 y8 j1 G1 z9 (ugB q jR) J6 y2 w0 y3 z5 (ukz q kO pos) (EH q pos) z4 z6 y4 j4 p6
  ·exact lxa (z:=q) (Np q b.hz) (NT q gate.nqFour76) (ad7 q gate.cross22) (alh q band) y5 y7 z2 y1 z1 L0 (aSq q band) a8 a19 y6 y8 j1 G1 z9 H6 L1 (ugB q jR) J6 y2 w0 y3 z5 (urz q kO neg) z4 L8 z6 y4 j4 p6
 ·by_contra! jR
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxl (z:=q) (⟨fIU q gate.apT,dDg q band⟩) (aba q gate.crossFour68) (Vj q b.p12) (uwd q b.r2) (VJ q b.r0) (uoP q b.r1) (ca3 q (by simpa only [q,y0] using prices)) (cq2 q (by simpa only [q,y0] using prices)) (OS q b.lH) (ujf q b.mI) (Ot q b.n3) (uqG q geo.tr.1) (bER q geo.tr.2) (uws q geo.tr.1) (usA q geo.tr.2) (fDx q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (alh q band) (Np q b.hz) (azd q h4) (ad7 q gate.cross22) (f6F q (by simpa only [q,y0] using prices)) (ajp q b.n3 h4) y8 J6 z2 w0 a8 z8 (by have w2:=tight rfl;norm_num at w2;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [w2]) (cdY q band) a9 a19 a20 y5 y7 y6 j1 G1 (amY q b.n3 w7) N3 y2 z7 y3 z5 (ukz q kO pos) y1 (EH q pos) y9 z6 y4 j4 p6
  ·exact lxw (z:=q) (⟨⟨⟨G1,⟨ca3 q (by simpa only [q,y0] using prices),fIU q gate.apT⟩⟩,⟨cbG q gate.aBO,⟨proofY187 q (by dsimp only[q];linarith only[neg]),proofY49 q gate.aq6⟩⟩⟩,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩) (cq2 q (by simpa only [q,y0] using prices)) (fDx q (by simpa only [q,y0] using prices)) (aba q gate.crossFour68) a11 z1 (b0e q band) (NT q gate.nqFour76) (Np q b.hz) (azd q h4) (alh q band) (aIJ q band) (f6F q (by simpa only [q,y0] using prices)) (ajp q b.n3 h4) y8 J6 w0 z3 a8 (by have w2:=tight rfl;norm_num at w2;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [w2]) z8 (cdY q band) a9 a19 a20 y5 y7 y6 j1 z9 (amY q b.n3 w7) N3 z2 y2 z7 y3 z5 (urz q kO neg) y1 z4 y9 z6 y4 j4 p6
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxI (z:=q) a8 a9 a19 J6 z2 y9 z6 z8 (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (alh q band) (NT q gate.nqFour76) (Lc q gate.crossFour73) y5 y7 y6 y8 j1 G1 z9 (umf q badR) y2 w0 y3 z5 (ukz q kO pos) y1 z4 y4 z1 j4 p6 L0
  ·exact lxR (z:=q) a9 a19 G1 J6 y9 z6 z3 z8 (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (alh q band) (NT q gate.nqFour76) (Lc q gate.crossFour73) y5 y7 y6 y8 j1 z9 (umf q badR) z2 y2 w0 y3 z5 (urz q kO neg) y1 z4 y4 z1 j4 p6 L0
theorem i9V {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have H0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a35:=aAe q fit.volume
 have a43:=aAf q fit.aoy
 have y5:=TZ q b.kJ
 have j5:=ue8 q r.r3
 have y7:=TC q b.kM
 have w6:=ud8 q r.r0
 have h0:=uen q r.r4
 have y6:=ueo q b.p11
 have y8:=Sm q b.lG
 have j1:=up9 q jS
 have w9:=ueE q r.r6
 have F9:=u1h q b.cor
 have z2:=QY q band.cc
 have y2:=Tq q r.dn
 have L5:=ujr q H0
 have w0:=HA q r.tn
 have h9:=ugu q r.ht
 have y3:=udy q r.un
 have U0:=ujs q r.ixn
 have H8:=ufd q r.ha
 have z5:=RL q band.cap
 have H9:=ufe q r.sn
 have y1:=TM q b.p9
 have z4:=OS q b.lH
 have y9:=UK q b.p8
 have z3:=Ql q b.kU
 have w1:=ug5 q rfl
 have y4:=Ss q b.n0
 have z1:=Ot q b.n3
 have j4:=ee4 q prices
 have p6:=ee5 q prices
 have L0:=ejm q prices
 have G8:=fsx q prices
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lw0 (z:=q) a10 a43 y5 j5 w6 h0 j1 w9 (ahl q mv.dn mv.tn (w3 mv.dn jR)) z2 y2 h9 y3 H8 z5 H9 (ukz q kO pos) y1 z4 y4 z1 p6 L0
  ·exact lyd (z:=q) a10 a43 y5 j5 w6 h0 j1 w9 (ahl q mv.dn mv.tn (w3 mv.dn jR)) z2 y2 h9 y3 H8 z5 H9 (urz q kO neg) y1 z4 y4 z1 p6 L0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyo (z:=q) a19 a35 a43 y5 y7 y6 y8 j1 (ugb q jR) z2 y2 L5 w0 z5 (ukz q kO pos) y1 y9 w1 z1 L0
  ·exact lyv (z:=q) a19 a35 a43 y5 y7 y6 y8 (ugb q jR) F9 z2 y2 L5 w0 z5 (urz q kO neg) y1 y9 w1 z1 L0
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyC (z:=q) (cq2 q prices) (ujr q H0) (ug5 q rfl) (aLv q band) z3 (O2 q b.n1) p6 (dFd q prices) (alh q band) (aIJ q band) a19 a43 y5 y7 y6 y8 j1 z2 y2 w0 y3 z5 (ukz q kO pos) y1 y9 z1 j4 L0 G8 (u18 q ⟨ht,jR⟩)
  ·exact lyN (z:=q) (proofY189 q (by dsimp only[q];linarith only[tight rfl])) (cq2 q prices) (ujr q H0) (ug5 q rfl) (aLv q band) j1 (VJ q b.r0) y9 (O2 q b.n1) j4 (dFd q prices) (alh q band) (aIJ q band) a19 a43 y5 y7 y6 y8 w9 z2 y2 w0 y3 U0 z5 (urz q kO neg) y1 z4 z3 z1 p6 L0 G8 (u18 q ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a9:=aeZ q gate.crossPlus73
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have a46:=bHF q fit.high
   have y5:=TZ q b.kJ
   have j5:=ue8 q r.r3
   have y7:=TC q b.kM
   have w6:=ud8 q r.r0
   have h0:=uen q r.r4
   have j1:=up9 q jS
   have w9:=ueE q r.r6
   have H7:=uft q boost0
   have z2:=QY q band.cc
   have y2:=Tq q r.dn
   have S2:=uiY q bound
   have S3:=uid q gm
   have h9:=ugu q r.ht
   have h7:=ug3 q jn
   have z5:=RL q band.cap
   have y1:=TM q b.p9
   have z4:=OS q b.lH
   have y9:=UK q b.p8
   have z3:=Ql q b.kU
   have y4:=Ss q b.n0
   have z1:=Ot q b.n3
   have j4:=ee4 q prices
   have p6:=ee5 q prices
   have G8:=fsx q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lxY (z:=q) (⟨⟨⟨h9,umJ q ln⟩,⟨uge q lm,⟨af5 q failB,fIV q gate.aM3⟩⟩⟩,⟨⟨bhF q failB,payRN2h16F q prices⟩,⟨payRN7h16F q prices,⟨proofY185 q (by dsimp only[q];linarith only[pos]),proofY50 q gate.apT⟩⟩⟩⟩) (ca3 q prices) (cq2 q prices) (O2 q b.n1) (aAe q fit.volume) (aiR q bad3) (aLv q band) (aIJ q band) (ueo q b.p11) (afA q gate.cross15) (cY1 q prices) (QG q band.xx) (dFd q prices) (alh q band) j5 (ujr q H0) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) z3 (ug5 q rfl) p6 (w5 q fit.low) (by have w2:=tight rfl;norm_num at w2;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [w2]) (aba q gate.crossFour68) (Sm q b.lG) (HA q r.tn) a9 (ejm q prices) (f5W q prices) (cdW q band) (ara q bad5) (aPo q bad2) (aLU q bad0) a17 a19 y5 y7 w6 h0 j1 w9 H7 z2 y2 S2 S3 h7 z5 (ukz q kO pos) y1 z4 y9 y4 z1 j4 G8
   ·exact ly9 (z:=q) (⟨⟨⟨umJ q ln,uge q lm⟩,⟨af5 q failB,fIV q gate.aM3⟩⟩,⟨⟨bhF q failB,payRN2h16F q prices⟩,⟨payRN7h16F q prices,proofY50 q gate.apT⟩⟩⟩) (ca3 q prices) (cq2 q prices) (O2 q b.n1) (aAe q fit.volume) (aiR q bad3) (aLv q band) (aIJ q band) (Np q b.hz) (alh q band) j1 (ejm q prices) (dFd q prices) (ueo q b.p11) (Sm q b.lG) a19 (ujr q H0) (udy q r.un) (ug5 q rfl) z1 (afA q gate.cross15) (cY1 q prices) (w5 q fit.low) (QG q band.xx) (by have w2:=tight rfl;norm_num at w2;change (192+(q.sr+((-6)*q.x15+((-12)*q.x18+24*q.x19))))<=0;dsimp only [q];linarith only [w2]) h0 j4 (aba q gate.crossFour68) (HA q r.tn) (f5W q prices) (cdW q band) (cdY q band) (ara q bad5) (aPo q bad2) (aLU q bad0) a9 a17 a46 y5 j5 y7 w6 w9 H7 z2 y2 S2 S3 h9 h7 z5 (urz q kO neg) y1 z4 y9 z3 y4 p6 G8
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have H0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have a35:=aAe q fit.volume
   have a43:=aAf q fit.aoy
   have y5:=TZ q b.kJ
   have y7:=TC q b.kM
   have w6:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y8:=Sm q b.lG
   have j1:=up9 q jS
   have w9:=ueE q r.r6
   have K2:=unh q r.bn
   have H7:=uft q boost0
   have z2:=QY q band.cc
   have y2:=Tq q r.dn
   have L5:=ujr q H0
   have w0:=HA q r.tn
   have K3:=ulq q jt
   have y3:=udy q r.un
   have G2:=uiE q gn
   have h7:=ug3 q jn
   have z5:=RL q band.cap
   have D2:=uge q lm
   have y1:=TM q b.p9
   have z4:=OS q b.lH
   have y9:=UK q b.p8
   have z3:=Ql q b.kU
   have w1:=ug5 q rfl
   have z1:=Ot q b.n3
   have j4:=ee4 q prices
   have p6:=ee5 q prices
   have G8:=fsx q prices
   have J3:=uyi q band
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lzk (z:=q) (ca3 q prices) (Ss q b.n0) a43 (cY1 q prices) (QG q band.xx) (Np q b.hz) (NT q gate.nqFour76) (alh q band) a17 a19 a35 y5 y7 w6 y6 y8 j1 w9 (ugM q jR) K2 H7 z2 y2 L5 w0 K3 y3 G2 h7 z5 D2 (ukz q kO pos) y1 (EH q pos) z4 y9 w1 z1 j4 p6 G8 J3
   ·exact lzv (z:=q) (ca3 q prices) (Ss q b.n0) (aAe q fit.volume) (afA q gate.cross15) (cY1 q prices) (QG q band.xx) (Np q b.hz) (alh q band) a17 a19 a43 y5 y7 w6 y6 y8 j1 w9 (ugM q jR) K2 H7 z2 y2 L5 w0 K3 y3 G2 h7 z5 D2 (urz q kO neg) y1 z4 y9 z3 w1 z1 j4 p6 G8 J3
theorem mIT {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have w2:=tight rfl
 norm_num at w2
 have fine2048:=band.fine2048 (by decide)
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a31:=aA1 q fine2048
 have y5:=TZ q b.kJ
 have y7:=TC q b.kM
 have y6:=ueo q b.p11
 have y8:=Sm q b.lG
 have z9:=VJ q b.r0
 have L1:=uiz q b.r3
 have p0:=um5 q jS
 have p1:=unN q mn
 have p2:=ec9 q w2
 have y2:=Tq q (le_refl 0)
 have z7:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have y1:=TM q b.p9
 have z4:=OS q b.lH
 have y9:=UK q b.p8
 have L8:=uhS q b.mI
 have z6:=QG q band.xx
 have z3:=Ql q b.kU
 have w1:=ug5 q rfl
 have y4:=Ss q b.n0
 have z8:=O2 q b.n1
 have z1:=Ot q b.n3
 have Q7:=ds2 q (by simpa only [q,y0] using prices) rfl
 have D5:=hVP q (by simpa only [q,y0] using prices)
 have L2:=cM3 q (by simpa only [q,y0] using prices)
 have p7:=eew q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7l (z:=q) (⟨⟨HA q (le_refl 0),a31⟩,⟨Np q b.hz,eoj q gate.aJN⟩⟩) (cO8 q (by simpa only [q,y0] using prices)) (bNP q (by simpa only [q,y0] using prices)) (hVP q (by simpa only [q,y0] using prices)) (Vj q b.p12) y8 (VB q b.lH) (ujf q b.mI) (u2A q geo.tr.1) a8 a19 y5 y7 y6 p0 p1 (ugS q jR) p2 y2 z7 y3 y1 (EH q pos) y9 z6 z3 w1 z1 Q7 L2 p7
  ·exact k7m (z:=q) (cO8 q (by simpa only [q,y0] using prices)) (bNP q (by simpa only [q,y0] using prices)) (aA1 q fine2048) (QY q band.cc) (HA q (le_refl 0)) (ez5 q (by simpa only [q,y0] using prices)) (cwi q band) (bib q band) a8 a19 y5 y7 y6 y8 p0 p1 (ugS q jR) p2 y2 z7 y3 y1 y9 z6 z3 w1 z1 Q7 L2 p7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7n (z:=q) a20 a31 y5 y7 y6 p0 p1 (uf9 q jR) p2 y2 z7 y3 y1 (EH q pos) y9 z3 y4 z8 p7
  ·exact k6o (z:=q) a20 a31 y5 y7 y6 y8 p0 p1 (uf9 q jR) p2 y2 z7 y3 y1 y9 z3 y4 z8 p7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6p (z:=q) a13 a31 (ahs q jR) y5 y7 y6 p0 p1 p2 y2 z7 y3 y1 (EH q pos) y9 z3 y4 z1 D5 p7
  ·exact k6q (z:=q) a13 a31 (ahs q jR) y5 y7 y6 y8 z9 p0 p1 p2 y2 z7 y3 y1 z4 z3 y4 z1 D5 p7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6r (z:=q) (bNP q (by simpa only [q,y0] using prices)) (afA q gate.cross15) a9 a19 a31 y5 y7 y6 p0 p1 (ugA q jR) p2 y2 z7 y3 y1 (EH q pos) y9 z6 z3 w1 Q7 L2 p7
  ·exact k6s (z:=q) (bNP q (by simpa only [q,y0] using prices)) (afA q gate.cross15) a9 a19 a31 y5 y7 y6 y8 p0 p1 (ugA q jR) p2 y2 z7 y3 y1 y9 z6 z3 w1 Q7 L2 p7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6t (z:=q) (⟨⟨bNP q (by simpa only [q,y0] using prices),HA q (le_refl 0)⟩,⟨dw2 q gate.blH,hVP q (by simpa only [q,y0] using prices)⟩⟩) (Lc q gate.crossFour73) a13 a31 y5 y7 y6 p0 p1 p2 (ugL q jR) y2 z7 y3 y1 (EH q pos) y9 z3 y4 z8 p7
  ·exact k6u (z:=q) (⟨⟨bNP q (by simpa only [q,y0] using prices),HA q (le_refl 0)⟩,⟨dw2 q gate.blH,hVP q (by simpa only [q,y0] using prices)⟩⟩) (Lc q gate.crossFour73) a13 a31 y5 y7 y6 y8 p0 p1 p2 (ugL q jR) y2 z7 y3 y1 y9 z3 y4 z8 p7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6v (z:=q) a13 a31 y5 y7 y6 p0 p1 p2 (ugK q jR) y2 z7 y3 y1 (EH q pos) y9 z3 y4 z1 D5 p7
  ·exact k6w (z:=q) (⟨Nb q gate.crossEven73x77,bNP q (by simpa only [q,y0] using prices)⟩) a13 a31 y5 y7 y6 y8 z9 p0 p1 p2 (ugK q jR) y2 z7 y3 y1 z4 z3 y4 z1 D5 p7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6x (z:=q) (⟨Nb q gate.crossEven73x77,bNP q (by simpa only [q,y0] using prices)⟩) a13 a31 y5 y7 y6 p0 p1 p2 (ugJ q jR) y2 z7 y3 y1 (EH q pos) y9 z3 y4 z1 D5 p7
  ·exact k7y (z:=q) (bNP q (by simpa only [q,y0] using prices)) (dw2 q gate.blH) a13 a31 y5 y7 y6 y8 z9 p0 p1 p2 (ugJ q jR) y2 z7 y3 y1 z4 z3 y4 z1 D5 p7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7z (z:=q) (Vj q b.p12) (Sm q b.lG) (bNP q (by simpa only [q,y0] using prices)) (VB q b.lH) (ujf q b.mI) (Ot q b.n3) (cM3 q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) a8 (HA q le_rfl) (ez5 q (by simpa only [q,y0] using prices)) (bm5 q band) a9 a19 a31 y5 y7 y6 p0 p1 p2 (ugC q jR) y2 z7 y3 y1 (EH q pos) y9 z6 z3 w1 y4 Q7 p7
  ·exact k7A (z:=q) (VJ q b.r0) (bNP q (by simpa only [q,y0] using prices)) (OS q b.lH) (VB q b.lH) (Ot q b.n3) (cM3 q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (bxK q geo.tr.2) (HA q le_rfl) (ez5 q (by simpa only [q,y0] using prices)) (QY q band.cc) (bm5 q band) a9 a19 a31 y5 y7 y6 y8 p0 p1 p2 (ugC q jR) y2 z7 y3 y1 y9 z6 z3 w1 y4 Q7 p7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7B (z:=q) a13 a31 y6 y8 z9 p0 p1 p2 (ugE q jR) y2 z7 y3 y1 (EH q pos) z4 y4 z8 D5 L2 p7
  ·exact k7C (z:=q) a13 a31 y6 z9 L1 p0 p1 p2 (ugE q jR) y2 z7 y3 y1 z4 L8 y4 z8 z1 D5 L2 p7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDu (z:=q) a19 a31 y6 y8 z9 p0 p1 p2 (ugB q jR) y2 z7 y3 y1 (EH q pos) z4 y4 z8 z1 p7
  ·exact lDv (z:=q) a19 a31 y6 y8 z9 L1 p0 p1 p2 (ugB q jR) y2 z7 y3 y1 z4 L8 y4 z8 z1 p7
 ·by_contra! jR
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7D (z:=q) (adB q gate.short63) (azd q h4) (usA q geo.tr.2) (Vj q b.p12) (ujf q b.mI) (VB q b.lH) y8 (acQ q geo.tr.1) a20 a31 y5 y7 y6 p0 p1 p2 (ajp q b.n3 h4) y2 z7 y3 y1 (EH q pos) y9 z3 y4 z8 p7
  ·exact k7E (z:=q) (bNP q (by simpa only [q,y0] using prices)) (azd q h4) (i2I q (by simpa only [q,y0] using prices)) (adB q gate.short63) (QY q band.cc) (bib q band) a20 a31 y5 y7 y6 y8 p0 p1 p2 (ajp q b.n3 h4) y2 z7 y3 y1 y9 z3 y4 z8 p7
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7F (z:=q) a13 a31 y6 y8 p0 p1 p2 (ugj q badL) y2 z7 y3 y1 (EH q pos) y9 z3 y4 z8 D5 p7
  ·exact k7G (z:=q) a13 a31 y6 z9 L1 p0 p1 p2 (ugj q badL) y2 z7 y3 y1 z4 L8 z3 y4 z8 z1 D5 p7
theorem l3N {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have w2:=tight rfl
 norm_num at w2
 have fine2048:=band.fine2048 (by decide)
 have H0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a31:=aA1 q fine2048
 have y5:=TZ q b.kJ
 have j5:=ue8 q r.r3
 have y7:=TC q b.kM
 have w8:=Vj q b.p12
 have w6:=ud8 q r.r0
 have h0:=uen q r.r4
 have y6:=ueo q b.p11
 have y8:=Sm q b.lG
 have w9:=ueE q r.r6
 have p0:=um5 q jS
 have p1:=unN q mn
 have p2:=ec9 q w2
 have y2:=Tq q r.dn
 have L5:=ujr q H0
 have w0:=HA q r.tn
 have h9:=ugu q r.ht
 have y3:=udy q r.un
 have H8:=ufd q r.ha
 have H9:=ufe q r.sn
 have y1:=TM q b.p9
 have z4:=OS q b.lH
 have j0:=VB q b.lH
 have y9:=UK q b.p8
 have h3:=ujf q b.mI
 have z3:=Ql q b.kU
 have w1:=ug5 q rfl
 have y4:=Ss q b.n0
 have z8:=O2 q b.n1
 have z1:=Ot q b.n3
 have L2:=cM3 q prices
 have p7:=eew q prices
 have G9:=fsT q prices
 have J2:=uml q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzG (z:=q) (ana q mv.dn mv.tn (w3 mv.dn jR)) (cO8 q prices) (bNP q prices) (afG q geo.tr.2) (bm5 q band) (uz4 q r.r5) w8 y9 (QG q band.xx) (f5G q prices) (NT q gate.nqFour76) (Lc q gate.crossFour73) y8 a19 j0 h3 (urv q mv.Ov.ldeg) J2 a10 a31 y5 j5 h0 p0 p1 p2 (ahl q mv.dn mv.tn (w3 mv.dn jR)) h9 y3 H8 H9 y1 (EH q pos) z3 y4 z8 z1 L2 p7
  ·exact lzR (z:=q) (⟨⟨bNP q prices,Np q b.hz⟩,⟨fIV q gate.aM3,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (w3 mv.dn jR)) (cO8 q prices) (NT q gate.nqFour76) a19 (QG q band.xx) (f5G q prices) (Lc q gate.crossFour73) (QY q band.cc) (bib q band) a10 a31 y5 j5 w6 h0 w9 p0 p1 p2 (ahl q mv.dn mv.tn (w3 mv.dn jR)) h9 y3 H8 H9 y1 z4 z3 y4 z8 z1 L2 p7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact ly2 (z:=q) a19 a31 y5 y7 y6 p0 p1 (ugb q jR) p2 y2 L5 w0 y1 (EH q pos) y9 z3 w1 z8 z1 L2
  ·exact lAd (z:=q) a19 a31 y5 y7 y6 y8 p0 p1 (ugb q jR) p2 y2 w0 y3 y1 y9 z3 z8 z1 L2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAo (z:=q) a19 a31 y5 y7 w8 y6 y8 p0 p1 p2 y2 L5 w0 y3 y1 (EH q pos) j0 y9 h3 z3 w1 z8 z1 L2 p7 G9 J2 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lAz (z:=q) a19 a31 y5 y7 y6 y8 p0 p1 p2 y2 L5 w0 y3 y1 y9 z3 w1 z8 z1 L2 p7 G9 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have w2:=tight rfl
   norm_num at w2
   have fine2048:=band.fine2048 (by decide)
   have a17:=aek q failB
   have a31:=aA1 q fine2048
   have y5:=TZ q b.kJ
   have j5:=ue8 q r.r3
   have y7:=TC q b.kM
   have w6:=ud8 q r.r0
   have h0:=uen q r.r4
   have w9:=ueE q r.r6
   have p0:=um5 q jS
   have p1:=unN q mn
   have p2:=ec9 q w2
   have H7:=uft q boost0
   have S2:=uiY q bound
   have S3:=uid q gm
   have h7:=ug3 q jn
   have K4:=umJ q ln
   have y1:=TM q b.p9
   have z4:=OS q b.lH
   have y9:=UK q b.p8
   have z3:=Ql q b.kU
   have y4:=Ss q b.n0
   have z1:=Ot q b.n3
   have L2:=cM3 q prices
   have p7:=eew q prices
   have G9:=fsT q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lAK (z:=q) (urv q mv.Ov.ldeg) (uz4 q r.r5) (Vj q b.p12) (Sm q b.lG) (anK q failB) (ufd q r.ha) (ufe q r.sn) (VB q b.lH) (UK q b.p8) (ujf q b.mI) (QG q band.xx) (ug5 q rfl) (ds2 q prices rfl) (az5 q failB) (a2a q failB) (NT q gate.nqFour76) (uqG q geo.tr.1) (ara q bad5) (uge q lm) (af5 q failB) (aiR q bad3) (ain q bad6) a17 a31 y5 j5 y7 h0 p0 p1 p2 H7 S2 S3 h7 K4 y1 (EH q pos) z3 y4 z1 L2 p7 G9
   ·exact lAV (z:=q) (⟨⟨h0,bNP q prices⟩,⟨Tq q r.dn,HA q r.tn⟩⟩) (anK q failB) (cO8 q prices) (QG q band.xx) (ug5 q rfl) (ds2 q prices rfl) (a2a q failB) (NT q gate.nqFour76) (ara q bad5) (uge q lm) (af5 q failB) (aiR q bad3) (ain q bad6) a17 a31 y5 j5 y7 w6 w9 p0 p1 p2 H7 S2 S3 h7 K4 y1 z4 y9 z3 y4 z1 L2 p7 G9
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have w2:=tight rfl
   norm_num at w2
   have a10:=aba q gate.crossFour68
   have y5:=TZ q b.kJ
   have y7:=TC q b.kM
   have w6:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y8:=Sm q b.lG
   have w9:=ueE q r.r6
   have p0:=um5 q jS
   have p1:=unN q mn
   have p2:=ec9 q w2
   have y2:=Tq q r.dn
   have h9:=ugu q r.ht
   have y3:=udy q r.un
   have h7:=ug3 q jn
   have y1:=TM q b.p9
   have z4:=OS q b.lH
   have y9:=UK q b.p8
   have z6:=QG q band.xx
   have z3:=Ql q b.kU
   have y4:=Ss q b.n0
   have z1:=Ot q b.n3
   have F1:=lTq q prices
   have L2:=cM3 q prices
   have p7:=eew q prices
   have G9:=fsT q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lz6 (z:=q) (uen q r.r4) (uft q boost0) (ug5 q rfl) (w4 q fit.range) (ds2 q prices rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (uge q lm) (uiE q gn) (aek q failB) a10 y5 y7 w6 y6 p0 p1 p2 (ugM q jR) y2 h9 y3 h7 y1 (EH q pos) y9 z6 z3 y4 z1 F1 L2 p7 G9
   ·exact lBh (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ug5 q rfl) (w4 q fit.range) (ds2 q prices rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (uge q lm) (uiE q gn) (aek q failB) a10 y5 y7 w6 y8 w9 p0 p1 p2 (ugM q jR) y2 h9 y3 h7 y1 z4 y9 z6 z3 y4 z1 F1 L2 p7 G9
theorem jcJ {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have w2:=tight rfl
 norm_num at w2
 have fine256:=band.fine256 (by decide)
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a29:=aAd q fine256
 have y5:=TZ q b.kJ
 have y7:=TC q b.kM
 have w8:=Vj q b.p12
 have y6:=ueo q b.p11
 have y8:=Sm q b.lG
 have z9:=VJ q b.r0
 have L1:=uiz q b.r3
 have p5:=um2 q jS
 have h6:=upi q mn
 have j3:=edL q w2
 have z2:=QY q band.cc
 have y2:=Tq q (le_refl 0)
 have z7:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z5:=RL q band.cap
 have y1:=TM q b.p9
 have z4:=OS q b.lH
 have j0:=VB q b.lH
 have y9:=UK q b.p8
 have h3:=ujf q b.mI
 have L8:=uhS q b.mI
 have z6:=QG q band.xx
 have z3:=Ql q b.kU
 have w1:=ug5 q rfl
 have y4:=Ss q b.n0
 have z8:=O2 q b.n1
 have z1:=Ot q b.n3
 have D9:=lTy q (by simpa only [q,y0] using prices) rfl
 have S5:=lTA q (by simpa only [q,y0] using prices) rfl
 have Q1:=lTR q (by simpa only [q,y0] using prices) rfl
 have C0:=lTS q (by simpa only [q,y0] using prices) rfl
 have Q8:=lVp q (by simpa only [q,y0] using prices)
 have S6:=dsQ q (by simpa only [q,y0] using prices)
 have G7:=fsw q (by simpa only [q,y0] using prices)
 have J9:=fsA q (by simpa only [q,y0] using prices)
 have S0:=dsT q (by simpa only [q,y0] using prices)
 have J1:=cNs q (by simpa only [q,y0] using prices)
 have C9:=uww q geo.tr.2
 have J4:=uws q geo.tr.1
 have j8:=usA q geo.tr.2
 have Q5:=u2A q geo.tr.1
 have D0:=aYN q band
 have D7:=uvs q geo.tr.1
 have S7:=lQN q band
 have N2:=u0M q geo.tr.2
 constructor
 ·by_contra! jR
  exact k7H (z:=q) (upi q mn) (aQV q (by simpa only [q,y0] using prices)) (Ql q b.kU) (Np q b.hz) (dsQ q (by simpa only [q,y0] using prices)) y4 (afA q gate.cross15) (bAl q (by simpa only [q,y0] using prices)) a10 a19 a29 y5 y7 y6 y8 p5 j3 (ugS q jR) z2 y2 z7 y3 z5 y1 y9 w1 z1 D9 J1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7I (z:=q) (ad7 q gate.cross22) (TZ q b.kJ) (Vj q b.p12) (uoP q b.r1) (a8x q (by simpa only [q,y0] using prices)) (aQV q (by simpa only [q,y0] using prices)) (RL q band.cap) (Np q b.hz) (brC q (by simpa only [q,y0] using prices)) (adB q gate.short63) (HA q le_rfl) (bAl q (by simpa only [q,y0] using prices)) (bdL q (by simpa only [q,y0] using prices)) z3 (bna q (by simpa only [q,y0] using prices)) a29 (bET q (by simpa only [q,y0] using prices)) Q8 a9 a20 y7 y6 y8 z9 p5 h6 j3 (uf9 q jR) z2 y2 z7 y3 y1 (EH q pos) z4 j0 z6 w1 y4 z8 D9 S5 Q1 C0 J9 S7 D0 J4 j8
  ·exact k7J (z:=q) (a8x q (by simpa only [q,y0] using prices)) (aQV q (by simpa only [q,y0] using prices)) (RL q band.cap) (brC q (by simpa only [q,y0] using prices)) (igm q (by simpa only [q,y0] using spprices)) (ad7 q gate.cross22) (Np q b.hz) (NT q gate.nqFour76) (HA q le_rfl) (bAl q (by simpa only [q,y0] using prices)) (adB q gate.short63) (bdL q (by simpa only [q,y0] using prices)) (bna q (by simpa only [q,y0] using prices)) a29 (bET q (by simpa only [q,y0] using prices)) Q8 a9 a20 y5 y7 w8 y6 y8 z9 p5 h6 j3 (uf9 q jR) z2 y2 z7 y3 y1 (u6I q neg) z4 j0 y9 h3 z6 z3 w1 y4 z8 D9 S5 Q1 C0 J9 S7 D0 Q5 C9
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7K (z:=q) (⟨⟨z9,⟨emD q (by simpa only [q,y0] using spprices),HA q (le_refl 0)⟩⟩,⟨z4,⟨z8,brC q (by simpa only [q,y0] using prices)⟩⟩⟩) (aJA q band) z3 (Nb q gate.crossEven73x77) (a9g q band) (aar q gate.cross3) y8 j0 z6 (a9j q (by simpa only [q,y0] using prices)) j8 Q5 a13 a29 (ahs q jR) y5 y7 y6 p5 h6 j3 y2 z7 y3 z5 y1 (EH q pos) y9 y4 z1 S6 J1
  ·exact k7L (z:=q) (⟨emD q (by simpa only [q,y0] using spprices),HA q (le_refl 0)⟩) (O2 q b.n1) (brC q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (aJA q band) (aar q gate.cross3) h6 z6 z3 (a9j q (by simpa only [q,y0] using prices)) (aYP q band) a13 a29 (ahs q jR) y5 y7 y6 y8 z9 p5 j3 z2 y2 z7 y3 z5 y1 z4 y4 z1 S6 J1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7M (z:=q) (VJ q b.r0) (uoP q b.r1) (ajC q gate.wr72) (a8x q (by simpa only [q,y0] using prices)) (aQV q (by simpa only [q,y0] using prices)) (OS q b.lH) (Np q b.hz) (brC q (by simpa only [q,y0] using prices)) a11 (fEl q band) (fEn q band) j8 (aYP q band) w8 y8 (adB q gate.short63) a29 z2 j0 h3 (HA q le_rfl) (bna q (by simpa only [q,y0] using prices)) (bAl q (by simpa only [q,y0] using prices)) (a9j q (by simpa only [q,y0] using prices)) (bdL q (by simpa only [q,y0] using prices)) J4 D0 Q8 (ds3 q (by simpa only [q,y0] using prices)) (bET q (by simpa only [q,y0] using prices)) (cpY q (by simpa only [q,y0] using prices)) a9 y5 y7 y6 p5 h6 j3 (ugA q jR) y2 z7 y3 z5 y1 (EH q pos) y9 z6 w1 y4 D9 S5 J9 S0
  ·exact k7N (z:=q) (a8x q (by simpa only [q,y0] using prices)) (aQV q (by simpa only [q,y0] using prices)) (Np q b.hz) (brC q (by simpa only [q,y0] using prices)) (adB q gate.short63) (emC q (by simpa only [q,y0] using spprices)) (bFf q band) (bsc q band) (a9j q (by simpa only [q,y0] using prices)) (bAl q (by simpa only [q,y0] using prices)) (bdL q (by simpa only [q,y0] using prices)) (HA q le_rfl) (bna q (by simpa only [q,y0] using prices)) h6 y4 S0 (ds3 q (by simpa only [q,y0] using prices)) z3 (cpY q (by simpa only [q,y0] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a20 a29 (bET q (by simpa only [q,y0] using prices)) S7 a9 y5 y7 y6 y8 p5 j3 (ugA q jR) z2 y2 z7 y3 z5 y1 y9 z6 w1 D9 S5 Q1 Q8 J9
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7O (z:=q) (⟨uwd q b.r2,cs8 q gate.aLp⟩) (VJ q b.r0) (uoP q b.r1) (a8x q (by simpa only [q,y0] using prices)) (aQV q (by simpa only [q,y0] using prices)) (OS q b.lH) (brC q (by simpa only [q,y0] using prices)) w8 z2 z7 j0 h3 (emC q (by simpa only [q,y0] using spprices)) J4 j8 (a9g q band) (bic q band) (crk q band) (fEm q band) (NT q gate.nqFour76) (abq q gate.crossRear9) S6 (bdL q (by simpa only [q,y0] using prices)) (a9j q (by simpa only [q,y0] using prices)) (bna q (by simpa only [q,y0] using prices)) (aar q gate.cross3) (cpY q (by simpa only [q,y0] using prices)) (HA q le_rfl) z3 y8 a29 (bET q (by simpa only [q,y0] using prices)) S7 (Lc q gate.crossFour73) a13 y5 y7 y6 p5 h6 j3 (ugL q jR) y2 y3 z5 y1 (EH q pos) y9 z6 w1 y4 S5 Q1 Q8 S0
  ·exact k7P (z:=q) (VJ q b.r0) (a8x q (by simpa only [q,y0] using prices)) (aQV q (by simpa only [q,y0] using prices)) (OS q b.lH) (brC q (by simpa only [q,y0] using prices)) (crk q band) z7 (emC q (by simpa only [q,y0] using spprices)) (NT q gate.nqFour76) (abq q gate.crossRear9) (a9j q (by simpa only [q,y0] using prices)) (bdL q (by simpa only [q,y0] using prices)) (bna q (by simpa only [q,y0] using prices)) (aar q gate.cross3) (cpY q (by simpa only [q,y0] using prices)) (HA q le_rfl) z3 h6 a29 (bET q (by simpa only [q,y0] using prices)) S7 (Lc q gate.crossFour73) a13 y5 y7 y6 y8 p5 j3 (ugL q jR) z2 y2 y3 z5 y1 y9 z6 w1 y4 S5 Q1 Q8 S0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7Q (z:=q) (⟨⟨z2,brC q (by simpa only [q,y0] using prices)⟩,bsc q band⟩) z8 (emD q (by simpa only [q,y0] using spprices)) (aJA q band) y8 j0 z3 (Nb q gate.crossEven73x77) j8 Q5 D0 (aar q gate.cross3) z6 (HA q le_rfl) (a9j q (by simpa only [q,y0] using prices)) z1 (asv q gate.crossEven75) a13 a29 y5 y7 y6 p5 h6 j3 (ugK q jR) y2 z7 y3 z5 y1 (EH q pos) y9 y4 S6 S0 J1
  ·exact k7R (z:=q) (⟨brC q (by simpa only [q,y0] using prices),bsc q band⟩) z8 (emD q (by simpa only [q,y0] using spprices)) h6 (Nb q gate.crossEven73x77) (aYP q band) (aZw q gate.crossEven75x77) (aar q gate.cross3) z6 z3 (HA q le_rfl) (a9j q (by simpa only [q,y0] using prices)) z1 (asv q gate.crossEven75) a13 a29 y5 y7 y6 y8 z9 p5 j3 (ugK q jR) z2 y2 z7 y3 z5 y1 z4 y4 S6 S0 J1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7S (z:=q) (⟨⟨z9,emD q (by simpa only [q,y0] using spprices)⟩,⟨HA q (le_refl 0),⟨z4,z8⟩⟩⟩) (a8x q (by simpa only [q,y0] using prices)) (aQV q (by simpa only [q,y0] using prices)) (brC q (by simpa only [q,y0] using prices)) z2 (Nb q gate.crossEven73x77) (aJA q band) y8 j0 z3 j8 Q5 D0 (aar q gate.cross3) z6 (a9j q (by simpa only [q,y0] using prices)) a13 a29 y5 y7 y6 p5 h6 j3 (ugJ q jR) y2 z7 y3 z5 y1 (EH q pos) y9 y4 z1 S6 J1
  ·exact k7T (z:=q) (HA q (le_refl 0)) z8 (Nb q gate.crossEven73x77) (emD q (by simpa only [q,y0] using spprices)) h6 (aYP q band) (aar q gate.cross3) z6 z3 (a9j q (by simpa only [q,y0] using prices)) a13 a29 y5 y7 y6 y8 z9 p5 j3 (ugJ q jR) z2 y2 z7 y3 z5 y1 z4 y4 z1 S6 J1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7U (z:=q) (a8x q (by simpa only [q,y0] using prices)) (VJ q b.r0) (uoP q b.r1) (aQV q (by simpa only [q,y0] using prices)) (OS q b.lH) (Ot q b.n3) w8 j0 h3 J4 y8 a20 (HA q le_rfl) (bAl q (by simpa only [q,y0] using prices)) (aRf q band) a9 a19 a29 y5 y7 y6 p5 h6 j3 (ugC q jR) y2 z7 y3 y1 (EH q pos) y9 w1 y4 D9 S0 J1
  ·exact k7V (z:=q) (a8x q (by simpa only [q,y0] using prices)) (aQV q (by simpa only [q,y0] using prices)) (Ot q b.n3) (bFf q band) (bsc q band) a20 (HA q le_rfl) (bAl q (by simpa only [q,y0] using prices)) z3 h6 S7 a9 a19 a29 y5 y7 y6 y8 p5 j3 (ugC q jR) z2 y2 z7 y3 y1 y9 w1 y4 D9 S0 J1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7W (z:=q) (Nb q gate.crossEven73x77) (cq0 q (by simpa only [q,y0] using prices)) (aQV q (by simpa only [q,y0] using prices)) (O2 q b.n1) (brC q (by simpa only [q,y0] using prices)) a13 a29 y6 y8 z9 p5 h6 (ugE q jR) y2 z7 y3 (ukz q kO pos) y1 (EH q pos) z4 z6 w1 y4 z1 S5 S6 S0
  ·exact k7X (z:=q) (Nb q gate.crossEven73x77) (cq0 q (by simpa only [q,y0] using prices)) (aQV q (by simpa only [q,y0] using prices)) (RL q band.cap) (O2 q b.n1) (a9j q (by simpa only [q,y0] using prices)) a13 a29 y6 z9 L1 p5 h6 j3 (ugE q jR) y2 z7 y3 y1 z4 L8 z6 w1 y4 z1 S5 S6 G7 S0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDw (z:=q) (aQV q (by simpa only [q,y0] using prices)) (Np q b.hz) (O2 q b.n1) (dsQ q (by simpa only [q,y0] using prices)) a10 a19 a29 y6 y8 z9 p5 h6 (ugB q jR) y2 z7 y3 (ukz q kO pos) y1 (EH q pos) z4 z6 w1 y4 z1 S5 J1
  ·exact lDx (z:=q) (aQV q (by simpa only [q,y0] using prices)) (Np q b.hz) (O2 q b.n1) (dsQ q (by simpa only [q,y0] using prices)) a10 a19 a29 y6 y8 z9 L1 p5 h6 j3 (ugB q jR) y2 z7 y3 y1 z4 L8 z6 w1 y4 z1 S5 J1
 ·by_contra! jR
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7Y (z:=q) (aQV q (by simpa only [q,y0] using prices)) (amy q w7) (amz q H3) (ad7 q gate.cross22) (HA q le_rfl) (bdL q (by simpa only [q,y0] using prices)) (bna q (by simpa only [q,y0] using prices)) (amY q b.n3 w7) (adB q gate.short63) (ds3 q (by simpa only [q,y0] using prices)) (cpY q (by simpa only [q,y0] using prices)) (f5q q (by simpa only [q,y0] using spprices)) y5 (uoP q b.r1) a29 (bET q (by simpa only [q,y0] using prices)) (j9 q H3 b.n3) z9 z4 a9 a20 y7 w8 y6 y8 p5 h6 j3 (ajp q b.n3 h4) z2 y2 z7 y3 z5 y1 (EH q pos) j0 y9 h3 z6 w1 y4 z8 D9 S5 Q1 C0 J9 S7 D0 D7 N2
  ·exact k7Z (z:=q) (aQV q (by simpa only [q,y0] using prices)) (Np q b.hz) (amy q w7) (amz q H3) (NT q gate.nqFour76) (HA q le_rfl) (bdL q (by simpa only [q,y0] using prices)) (bna q (by simpa only [q,y0] using prices)) (amY q b.n3 w7) (ds3 q (by simpa only [q,y0] using prices)) (cpY q (by simpa only [q,y0] using prices)) (f5q q (by simpa only [q,y0] using spprices)) h6 (adB q gate.short63) a29 (bET q (by simpa only [q,y0] using prices)) (j9 q H3 b.n3) a9 a20 y5 y7 y6 y8 p5 j3 (ajp q b.n3 h4) z2 y2 z7 y3 y1 y9 z6 z3 w1 y4 z8 D9 S5 Q1 C0 J9 S7 D0
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k70 (z:=q) (Nb q gate.crossEven73x77) (aQV q (by simpa only [q,y0] using prices)) (O2 q b.n1) (brC q (by simpa only [q,y0] using prices)) a13 a29 y6 y8 z9 p5 h6 j3 (ugj q badL) y2 z7 y3 y1 (EH q pos) z4 z6 w1 y4 S5 S6 S0 J1
  ·exact k71 (z:=q) (⟨⟨⟨⟨y7,w8⟩,⟨uwd q b.r2,y8⟩⟩,⟨⟨emD q (by simpa only [q,y0] using spprices),duT q (by simpa only [q,y0] using spprices)⟩,⟨brC q (by simpa only [q,y0] using prices),cbF q gate.aDA⟩⟩⟩,⟨(by rcases geo.degrees.first with q81|q81;left;exact proofY136 q (by have ht81:=q81;unfold lZ.aQN at ht81;dsimp only[q];linarith only[ht81]);right;exact proofY137 q (by have ht81:=q81;unfold lZ.aQO at ht81;dsimp only[q];linarith only[ht81])),(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81)⟩⟩) (Nb q gate.crossEven73x77) (aQV q (by simpa only [q,y0] using prices)) (RL q band.cap) (bdL q (by simpa only [q,y0] using prices)) (a9j q (by simpa only [q,y0] using prices)) a13 a29 y6 z9 L1 p5 h6 j3 (ugj q badL) y2 z7 y3 y1 z4 L8 z6 w1 y4 z1 S5 S6 G7 S0
theorem l3O {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have w2:=tight rfl
 norm_num at w2
 have fine256:=band.fine256 (by decide)
 have H0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a29:=aAd q fine256
 have y5:=TZ q b.kJ
 have j5:=ue8 q r.r3
 have y7:=TC q b.kM
 have w6:=ud8 q r.r0
 have h0:=uen q r.r4
 have y6:=ueo q b.p11
 have y8:=Sm q b.lG
 have w9:=ueE q r.r6
 have p5:=um2 q jS
 have h6:=upi q mn
 have j3:=edL q w2
 have z2:=QY q band.cc
 have y2:=Tq q r.dn
 have L5:=ujr q H0
 have w0:=HA q r.tn
 have h9:=ugu q r.ht
 have y3:=udy q r.un
 have H8:=ufd q r.ha
 have z5:=RL q band.cap
 have H9:=ufe q r.sn
 have y1:=TM q b.p9
 have z4:=OS q b.lH
 have j0:=VB q b.lH
 have y9:=UK q b.p8
 have z6:=QG q band.xx
 have z3:=Ql q b.kU
 have w1:=ug5 q rfl
 have y4:=Ss q b.n0
 have z8:=O2 q b.n1
 have z1:=Ot q b.n3
 have G4:=frZ q prices
 have X9:=bET q prices
 have F0:=cpY q prices
 have X2:=hMi q prices
 have S6:=dsQ q prices
 have G7:=fsw q prices
 have J9:=fsA q prices
 have J1:=cNs q prices
 have J2:=uml q geo.tr.1
 have F6:=dse q band
 have Q9:=cpV q band
 have M4:=bER q geo.tr.2
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBs (z:=q) (⟨⟨⟨z2,aQV q prices⟩,⟨fIV q gate.aM3,proofY441 q jR⟩⟩,bsc q band⟩) (fBI q prices) (cq0 q prices) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (ujr q H0) (HA q r.tn) (a8x q prices) (ug5 q rfl) (Np q b.hz) (a8P q gate.aq6) (urv q r.r2) z6 X9 (fDE q spprices) (duT q spprices) J2 (aPf q (w3 mv.dn jR)) (uz4 q r.r5) (Vj q b.p12) y8 j0 y9 (ujf q b.mI) (acQ q geo.tr.1) (NT q gate.nqFour76) (Lc q gate.crossFour73) (bAl q prices) (bdL q prices) (bna q prices) Q9 a10 a19 a29 y5 j5 h0 p5 h6 j3 (ahl q mv.dn mv.tn (w3 mv.dn jR)) h9 y3 H8 H9 y1 (EH q pos) y4 z8 z1 G7 J9
  ·exact lBD (z:=q) (⟨⟨⟨aQV q prices,Np q b.hz⟩,⟨fIV q gate.aM3,proofY441 q jR⟩⟩,bsc q band⟩) (upi q mn) (fBI q prices) (cq0 q prices) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (ujr q H0) (HA q r.tn) (a8x q prices) (ug5 q rfl) (a8P q gate.aq6) (cbG q gate.aBO) (bWA q band) (aYN q band) (crk q band) (bFf q band) (fEm q band) (cPq q band) z6 X9 (fDE q spprices) (duT q spprices) (aPf q (w3 mv.dn jR)) (NT q gate.nqFour76) (Lc q gate.crossFour73) (bAl q prices) (bdL q prices) (bna q prices) z3 F6 a10 a19 a29 y5 j5 w6 h0 w9 p5 j3 (ahl q mv.dn mv.tn (w3 mv.dn jR)) z2 h9 y3 H8 H9 y1 z4 y4 z8 z1 G7 J9
 ·by_contra! jR
  exact lBO (z:=q) (cq0 q prices) (HA q r.tn) (aQV q prices) a19 a29 y5 y7 y6 y8 p5 j3 (ugb q jR) z2 y2 y3 z5 y1 y9 z8 z1 J9 J1
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lAZ (z:=q) (cq0 q prices) (duT q spprices) (a8x q prices) (crm q prices) (aQV q prices) (brC q prices) (Np q b.hz) (dEF q prices) (dEG q prices) (cwL q prices) (bdL q prices) y4 (f6b q prices) z1 (dEw q prices) (dEx q prices) a19 a29 y5 y7 y6 y8 p5 h6 j3 z2 y2 L5 w0 y3 y1 (EH q pos) j0 y9 z6 z3 w1 z8 G4 X9 F0 X2 S6 J9 J1 Q9 J2 M4 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lCa (z:=q) (cq0 q prices) (duT q spprices) (a8x q prices) (crm q prices) (aQV q prices) (brC q prices) (Np q b.hz) (dsT q prices) (dEF q prices) (dEG q prices) (cwL q prices) (bdL q prices) y4 (bna q prices) h6 (f6b q prices) Q9 z1 (dEw q prices) (dEx q prices) a19 a29 y5 y7 y6 y8 p5 j3 z2 y2 L5 w0 y3 y1 y9 z6 z3 w1 z8 G4 X9 F0 X2 S6 J9 J1 F6 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have w2:=tight rfl
   norm_num at w2
   have a17:=aek q failB
   have y5:=TZ q b.kJ
   have j5:=ue8 q r.r3
   have y7:=TC q b.kM
   have w6:=ud8 q r.r0
   have w9:=ueE q r.r6
   have p5:=um2 q jS
   have j3:=edL q w2
   have H7:=uft q boost0
   have z2:=QY q band.cc
   have S2:=uiY q bound
   have S3:=uid q gm
   have h7:=ug3 q jn
   have K4:=umJ q ln
   have y1:=TM q b.p9
   have z4:=OS q b.lH
   have y9:=UK q b.p8
   have z3:=Ql q b.kU
   have y4:=Ss q b.n0
   have z8:=O2 q b.n1
   have z1:=Ot q b.n3
   have G4:=frZ q prices
   have X2:=hMi q prices
   have G7:=fsw q prices
   have J9:=fsA q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lCm (z:=q) (⟨⟨⟨⟨urv q r.r2,uz4 q r.r5⟩,⟨Vj q b.p12,Sm q b.lG⟩⟩,⟨⟨cq0 q prices,VB q b.lH⟩,⟨ujf q b.mI,⟨avc q failB,proofY131 q (by have aa:=band.mn;norm_num at aa;exact aa)⟩⟩⟩⟩,(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩)⟩) (auL q failB) (a8x q prices) (crm q prices) (ufd q r.ha) (ufe q r.sn) (dEF q prices) (aHe q failB) (aHf q failB) (bdL q prices) (anK q failB) (am8 q failB) (fGk q prices) (is6 q prices) (aiR q bad3) (Np q b.hz) (af5 q failB) (ap8 q bad8) (dEG q prices) (bna q prices) (HA q r.tn) (QG q band.xx) (bET q prices) (cwL q prices) (a9j q prices) (uen q r.r4) (Tq q r.dn) (ain q bad6) (aiI q bad7) (dsT q prices) (cNs q prices) (uge q lm) (uiE q gn) (dEw q prices) (aAd q fine256) (dEx q prices) (dse q band) (anP q bad4) a17 y5 j5 y7 w6 p5 j3 H7 z2 S2 S3 h7 K4 y1 (EH q pos) y9 z3 y4 z8 z1 G4 X2 G7 J9
   ·exact lCy (z:=q) (⟨cq0 q prices,⟨avc q failB,proofY187 q (by dsimp only[q];linarith only[neg])⟩⟩) (auL q failB) (a8x q prices) (crm q prices) (ufd q r.ha) (ufe q r.sn) (dEF q prices) (bdL q prices) (aHe q failB) (aHf q failB) (anK q failB) (am8 q failB) (fGk q prices) (aiR q bad3) (Np q b.hz) (af5 q failB) (ap8 q bad8) (dEG q prices) (bna q prices) (HA q r.tn) (QG q band.xx) (bET q prices) (cwL q prices) (a9j q prices) (uen q r.r4) (Tq q r.dn) (ain q bad6) (aiI q bad7) (dsT q prices) (cNs q prices) (uge q lm) (uiE q gn) (dEw q prices) (aAd q fine256) (dEx q prices) (dse q band) (anP q bad4) a17 y5 j5 y7 w6 w9 p5 j3 H7 z2 S2 S3 h7 K4 y1 z4 y9 z3 y4 z8 z1 G4 X2 G7 J9
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have w2:=tight rfl
   norm_num at w2
   have a10:=aba q gate.crossFour68
   have y5:=TZ q b.kJ
   have y7:=TC q b.kM
   have w6:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y8:=Sm q b.lG
   have w9:=ueE q r.r6
   have p5:=um2 q jS
   have j3:=edL q w2
   have z2:=QY q band.cc
   have y2:=Tq q r.dn
   have h9:=ugu q r.ht
   have y3:=udy q r.un
   have h7:=ug3 q jn
   have z5:=RL q band.cap
   have y1:=TM q b.p9
   have z4:=OS q b.lH
   have y9:=UK q b.p8
   have z3:=Ql q b.kU
   have y4:=Ss q b.n0
   have z1:=Ot q b.n3
   have G4:=frZ q prices
   have N8:=ds3 q prices
   have S0:=dsT q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lCJ (z:=q) (ueE q r.r6) (ujr q H0) (a8x q prices) (crm q prices) (aQV q prices) (OS q b.lH) (ug5 q rfl) (uen q r.r4) (aAd q fine256) (QG q band.xx) (cNs q prices) (w5 q fit.low) (w4 q fit.range) (cwL q prices) (a9j q prices) (bAl q prices) a10 y5 y7 w6 y6 p5 j3 (ugM q jR) z2 y2 h9 y3 h7 z5 y1 (EH q pos) y9 z3 y4 z1 G4 N8 S0
   ·exact lCU (z:=q) (ujr q H0) (a8x q prices) (crm q prices) (aQV q prices) (ug5 q rfl) (uen q r.r4) (aAd q fine256) (QG q band.xx) (cNs q prices) (w5 q fit.low) (w4 q fit.range) (cwL q prices) (a9j q prices) (bAl q prices) a10 y5 y7 w6 y8 w9 p5 j3 (ugM q jR) z2 y2 h9 y3 h7 z5 y1 z4 y9 z3 y4 z1 G4 N8 S0
theorem jUL {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have X6:=(band.cut32x73 rfl).2
 have w2:=tight rfl
 norm_num at w2
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have y5:=TZ q b.kJ
 have y7:=TC q b.kM
 have w8:=Vj q b.p12
 have y6:=ueo q b.p11
 have K1:=uwd q b.r2
 have y8:=Sm q b.lG
 have z9:=VJ q b.r0
 have h8:=umC q jS
 have S1:=uon q mn
 have H6:=uoP q b.r1
 have L1:=uiz q b.r3
 have L7:=upJ q X6
 have p4:=edD q w2
 have z2:=QY q band.cc
 have y2:=Tq q (le_refl 0)
 have w0:=HA q (le_refl 0)
 have z7:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z5:=RL q band.cap
 have y1:=TM q b.p9
 have z4:=OS q b.lH
 have j0:=VB q b.lH
 have y9:=UK q b.p8
 have h3:=ujf q b.mI
 have L8:=uhS q b.mI
 have z6:=QG q band.xx
 have z3:=Ql q b.kU
 have S4:=uuE q rfl
 have w1:=ug5 q rfl
 have G3:=Np q b.hz
 have y4:=Ss q b.n0
 have z8:=O2 q b.n1
 have z1:=Ot q b.n3
 have j7:=cY2 q (by simpa only [q,y0] using prices)
 have H4:=eBQ q (by simpa only [q,y0] using prices)
 have S8:=cVp q (by simpa only [q,y0] using prices)
 have J7:=f9E q (by simpa only [q,y0] using prices)
 have N6:=lSy q (by simpa only [q,y0] using spprices) rfl
 have C2:=lUl q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have G6:=lVd q (by simpa only [q,y0] using prices) rfl
 have J8:=hMG q (by simpa only [q,y0] using prices)
 have C3:=hM7 q (by simpa only [q,y0] using prices)
 have h5:=eet q (by simpa only [q,y0] using prices)
 have j6:=dsk q (by simpa only [q,y0] using prices)
 have J2:=uml q geo.tr.1
 have J4:=uws q geo.tr.1
 have j8:=usA q geo.tr.2
 have D1:=eeP q band
 have D6:=u7N q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k72 (z:=q) z1 j6 y8 z2 w0 z6 y4 j7 h5 (aJW q band) a8 a10 a19 y5 y7 y6 h8 S1 L7 p4 (ugS q jR) y2 z7 y3 z5 y1 (EH q pos) y9 w1 H4 S8 G6
  ·exact k73 (z:=q) z1 j6 w0 y4 j7 h5 (aJW q band) a8 a10 a19 y5 y7 y6 y8 p4 (ugS q jR) z2 y2 z7 y3 z5 y1 y9 z6 z3 w1 H4 S8 G6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k74 (z:=q) a9 a18 a20 y5 y7 w8 y6 K1 y8 z9 h8 S1 H6 L7 p4 (uf9 q jR) z2 y2 w0 z7 y3 z5 (ukz q kO pos) y1 (EH q pos) z4 j0 z6 y4 z8 j7 J7 h5 j6 D6 J2 j8
  ·exact k75 (z:=q) a9 a18 a20 y5 y7 w8 y6 y8 z9 h8 S1 L7 p4 (uf9 q jR) z2 y2 w0 z7 y3 z5 y1 z4 h3 z6 z3 y4 z8 j7 J7 h5 j6 D6 J2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k77 (z:=q) a12 (ahs q jR) y5 y7 y6 y8 z9 p4 z2 y2 z7 y3 z5 (ukz q kO pos) y1 z4 y4 z1 J8 h5 j6
  ·exact k79 (z:=q) a12 j7 j6 a13 (ahs q jR) y5 y7 y6 y8 z9 p4 z2 y2 z7 y3 z5 y1 z4 z6 z3 w1 y4 z1 H4 G6 J8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8a (z:=q) (HA q (le_refl 0)) (brB q (by simpa only [q,y0] using prices)) S8 (enB q (by simpa only [q,y0] using prices)) (aQU q band) a8 a9 a19 a20 y5 y7 w8 y6 K1 y8 z9 h8 S1 H6 L7 p4 (ugA q jR) z2 y2 z7 y3 z5 (ukz q kO pos) y1 (EH q pos) z4 j0 z6 w1 y4 z8 z1 j7 H4 J7 G6 h5 j6 D1 J4 j8
  ·exact k8b (z:=q) (proofY48 q gate.bOo) (HA q (le_refl 0)) (brB q (by simpa only [q,y0] using prices)) S8 (aQU q band) a8 a9 a19 a20 y5 y7 y6 y8 p4 (ugA q jR) z2 y2 z7 y3 z5 y1 y9 z6 z3 w1 y4 z8 z1 j7 H4 J7 G6 h5 j6 D1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8c (z:=q) (brB q (by simpa only [q,y0] using prices)) H4 (abq q gate.crossRear9) (bP2 q band) S1 L7 (ui6 q rfl) (bAi q (by simpa only [q,y0] using prices)) J8 a12 z2 w0 z6 j7 D1 (Lc q gate.crossFour73) a13 y5 y7 y6 y8 h8 p4 (ugL q jR) y2 y3 z5 y1 (EH q pos) y9 y4 z8 J7 h5 j6
  ·exact k8d (z:=q) (⟨⟨Nb q gate.crossEven73x77,crv q (by simpa only [q,y0] using prices)⟩,⟨cOP q (by simpa only [q,y0] using prices),⟨brB q (by simpa only [q,y0] using prices),dw2 q gate.blH⟩⟩⟩) (cNq q band) (aDJ q band) H4 (abq q gate.crossRear9) z9 z4 h5 (bAi q (by simpa only [q,y0] using prices)) J7 J8 (ui6 q rfl) a12 D1 (bPZ q band) (Lc q gate.crossFour73) a13 y5 y7 y6 y8 p4 (ugL q jR) z2 y2 w0 y3 z5 y1 y9 z6 z3 y4 z8 j7 j6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8e (z:=q) (bAi q (by simpa only [q,y0] using prices)) a12 a13 y5 y7 y6 y8 z9 p4 (ugK q jR) z2 y2 z7 y3 z5 (ukz q kO pos) y1 z4 z6 S4 y4 C2 J8 j6
  ·exact k8f (z:=q) a12 a13 y5 y7 y6 y8 z9 p4 (ugK q jR) z2 y2 z7 y3 z5 y1 z4 z6 z3 y4 j7 H4 J8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8g (z:=q) (⟨⟨⟨h8,⟨crv q (by simpa only [q,y0] using prices),z6⟩⟩,⟨brB q (by simpa only [q,y0] using prices),⟨bAi q (by simpa only [q,y0] using prices),proofY185 q (by dsimp only[q];linarith only[pos])⟩⟩⟩,aQU q band⟩) (Nb q gate.crossEven73x77) (cVp q (by simpa only [q,y0] using prices)) H4 a12 y5 y7 y6 y8 z9 p4 (ugJ q jR) z2 y2 z7 y3 z5 (ukz q kO pos) y1 z4 y4 z1 J8 h5 j6
  ·exact k8h (z:=q) (⟨⟨crv q (by simpa only [q,y0] using prices),⟨brB q (by simpa only [q,y0] using prices),bAi q (by simpa only [q,y0] using prices)⟩⟩,aQU q band⟩) (Nb q gate.crossEven73x77) y8 j7 j6 a12 y5 y7 y6 z9 p4 (ugJ q jR) z2 y2 z7 y3 z5 y1 z4 y9 z6 z3 w1 y4 z1 H4 G6 J8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8i (z:=q) (brB q (by simpa only [q,y0] using prices)) a20 (fDw q (by simpa only [q,y0] using prices)) (is5 q (by simpa only [q,y0] using prices)) (ad7 q gate.cross22) (aJW q band) G3 (NT q gate.nqFour76) a8 a9 a10 a19 y5 y7 w8 y6 K1 y8 z9 h8 S1 H6 L7 p4 (ugC q jR) z2 y2 w0 z7 y3 z5 (ukz q kO pos) y1 (EH q pos) z4 j0 z6 w1 y4 z1 j7 H4 S8 J7 G6 h5 j6 D1 J4 j8
  ·exact k8j (z:=q) (brB q (by simpa only [q,y0] using prices)) (fDw q (by simpa only [q,y0] using prices)) (enB q (by simpa only [q,mul_zero,add_zero] using prices)) G3 (NT q gate.nqFour76) (aQU q band) a8 a9 a10 a19 y5 y7 y6 y8 p4 (ugC q jR) z2 y2 w0 z7 y3 z5 y1 y9 z6 z3 w1 y4 z1 j7 H4 S8 J7 G6 h5 j6 D1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8k (z:=q) (ui6 q rfl) (bAi q (by simpa only [q,y0] using prices)) a13 y6 y8 z9 h8 S1 L7 (ugE q jR) y2 y3 z5 (ukz q kO pos) y1 (EH q pos) z4 S4 y4 z8 j7 C2 J8 j6
  ·exact k8l (z:=q) (Nb q gate.crossEven73x77) (ui6 q ht) (cOP q (by simpa only [q,y0] using prices)) (fEP q (by simpa only [q,y0] using prices)) y6 z9 z8 z1 (bAi q (by simpa only [q,y0] using prices)) a12 a13 h8 L1 p4 (ugE q jR) z2 y2 y3 z5 y1 z4 L8 z6 S4 y4 j7 H4 C2 J8 C3 j6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDy (z:=q) a19 y6 y8 z9 h8 S1 L7 (ugB q jR) y2 w0 y3 (ukz q kO pos) y1 (EH q pos) z4 y4 z8 z1 j7
  ·exact lDz (z:=q) a10 a19 y6 y8 z9 h8 L1 L7 p4 (ugB q jR) y2 w0 y3 z4 L8 z6 G3 y4 z8 z1 j7
 ·by_contra! jR
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have H3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8m (z:=q) (⟨brB q (by simpa only [q,y0] using prices),fIU q gate.apT⟩) a18 G3 (NT q gate.nqFour76) (ad7 q gate.cross22) (aQU q band) z2 y9 (amy q w7) (amz q H3) H6 (dFl q (by simpa only [q,y0] using prices)) j7 (f5s q (by simpa only [q,y0] using spprices)) w0 a9 a19 a20 y5 y7 w8 y6 K1 y8 z9 h8 S1 L7 p4 (amY q b.n3 w7) (ajp q b.n3 h4) y2 z7 y3 z5 y1 (EH q pos) z4 j0 z6 w1 y4 z8 J7 N6 h5 j6 D6 J4 j8
  ·exact k8n (z:=q) (⟨brB q (by simpa only [q,y0] using prices),⟨fIU q gate.apT,payRN30h32F q (by simpa only [q,y0] using prices)⟩⟩) (aDJ q band) G3 (azd q h4) (NT q gate.nqFour76) (ad7 q gate.cross22) a18 (amy q w7) (amz q H3) H4 (dFl q (by simpa only [q,y0] using prices)) (bP5 q band) j7 (f5s q (by simpa only [q,y0] using spprices)) w0 a9 a19 a20 y5 y7 w8 y6 y8 z9 h8 S1 L7 p4 (amY q b.n3 w7) (ajp q b.n3 h4) z2 y2 z7 y3 z5 y1 z4 y9 h3 z6 z3 w1 y4 z8 J7 N6 h5 j6 D6 J2
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8o (z:=q) (⟨⟨⟨fEP q (by simpa only [q,y0] using prices),brB q (by simpa only [q,y0] using prices)⟩,⟨cbF q gate.aDA,payRN11h32F q (by simpa only [q,y0] using prices)⟩⟩,⟨cdQ q band,(by rcases band.v813 rfl with q81|q81|q81|q81|q81|q81|q81;left;exact proofY445 q q81;right;left;exact proofY446 q q81;right;right;left;exact proofY447 q q81;right;right;right;left;exact proofY448 q q81;right;right;right;right;left;exact proofY449 q q81;right;right;right;right;right;left;exact ⟨proofY450 q q81.1,proofY451 q q81.2⟩;right;right;right;right;right;right;exact ⟨proofY452 q q81.1,⟨proofY453 q q81.1,proofY454 q q81.2⟩⟩)⟩⟩) (crv q (by simpa only [q,y0] using prices)) (cOP q (by simpa only [q,y0] using prices)) y5 (aIz q band) (cq5 q (by simpa only [q,mul_zero,add_zero] using prices)) (NT q gate.nqFour76) (abq q gate.crossRear9) (cto q gate.cross145002) (emr q (by simpa only [q,mul_zero,add_zero] using prices)) (umf q badR) S8 h5 (Nb q gate.crossEven73x77) (u2A q geo.tr.1) (brg q band) (blA q geo.tr.1) H4 y7 z2 j0 z6 z3 w8 L1 h3 J7 J2 J4 j8 D6 (afG q geo.tr.2) (aJW q band) (f4z q band) (bP5 q band) (aRd q band) (aAZ q band) w0 z1 (bAi q (by simpa only [q,y0] using prices)) y9 a12 D1 a13 y6 y8 z9 h8 S1 L7 p4 (ugj q badL) y2 z7 y3 z5 y1 (EH q pos) z4 y4 z8 j7 J8 j6
  ·exact k8p (z:=q) (⟨⟨⟨dw2 q gate.blH,payRN11h32F q (by simpa only [q,y0] using prices)⟩,(by rcases gate.cross145024 with q81|q81;left;exact proofY168 q q81;right;exact proofY169 q q81)⟩,⟨(by rcases band.v813 rfl with q81|q81|q81|q81|q81|q81|q81;left;exact proofY445 q q81;right;left;exact proofY446 q q81;right;right;left;exact proofY447 q q81;right;right;right;left;exact proofY448 q q81;right;right;right;right;left;exact proofY449 q q81;right;right;right;right;right;left;exact ⟨proofY450 q q81.1,proofY451 q q81.2⟩;right;right;right;right;right;right;exact ⟨proofY452 q q81.1,⟨proofY453 q q81.1,proofY454 q q81.2⟩⟩),(by rcases band.r81x1024x199 rfl with q81|q81|q81|q81;left;exact proofY281 q q81;right;left;exact proofY282 q q81;right;right;left;exact proofY283 q q81;right;right;right;exact proofY284 q q81)⟩⟩) (crv q (by simpa only [q,y0] using prices)) (cOP q (by simpa only [q,y0] using prices)) (fEP q (by simpa only [q,y0] using prices)) (brB q (by simpa only [q,y0] using prices)) (cbF q gate.aDA) (cdQ q band) y5 (cq5 q (by simpa only [q,y0] using prices)) (enB q (by simpa only [q,y0] using prices)) (ign q (by simpa only [q,y0] using spprices)) (aDJ q band) (aIz q band) (bsr q band) (aQU q band) (iqf q band) (NT q gate.nqFour76) (cto q gate.cross145002) z7 y9 J8 h5 (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (emr q (by simpa only [q,mul_zero,add_zero] using prices)) (u2A q geo.tr.1) (brg q band) (blA q geo.tr.1) y7 j0 z3 H4 (dFl q (by simpa only [q,y0] using prices)) w8 K1 S8 J7 J2 J4 j8 (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (aJW q band) (f4z q band) (bP5 q band) (aRd q band) (aAZ q band) z1 (bAi q (by simpa only [q,y0] using prices)) y8 a12 S1 L7 D6 a13 y6 z9 h8 L1 p4 (umf q badR) (ugj q badL) z2 y2 w0 y3 z5 y1 z4 L8 z6 S4 y4 z8 j7 C2 j6
theorem i9W {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (hHeavy:0<=heavy) (w:uiR .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have U2:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have X6:=(band.cut32x73 rfl).2
 have w2:=tight rfl
 norm_num at w2
 have H0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a27:=btx q fit.size
 have y5:=TZ q b.kJ
 have j5:=ue8 q r.r3
 have y7:=TC q b.kM
 have w6:=ud8 q r.r0
 have h0:=uen q r.r4
 have y6:=ueo q b.p11
 have y8:=Sm q b.lG
 have w9:=ueE q r.r6
 have h8:=umC q jS
 have L7:=upJ q X6
 have p4:=edD q w2
 have K2:=unh q r.bn
 have z2:=QY q band.cc
 have y2:=Tq q r.dn
 have L5:=ujr q H0
 have w0:=HA q r.tn
 have h9:=ugu q r.ht
 have y3:=udy q r.un
 have H8:=ufd q r.ha
 have z5:=RL q band.cap
 have H9:=ufe q r.sn
 have y1:=TM q b.p9
 have z4:=OS q b.lH
 have y9:=UK q b.p8
 have z6:=QG q band.xx
 have z3:=Ql q b.kU
 have w1:=ug5 q rfl
 have G3:=Np q b.hz
 have y4:=Ss q b.n0
 have z8:=O2 q b.n1
 have z1:=Ot q b.n3
 have j7:=cY2 q prices
 have H4:=eBQ q prices
 have S8:=cVp q prices
 have J7:=f9E q prices
 have K5:=f9F q prices
 have K6:=f9J q prices
 have K7:=f9P q prices
 have K8:=hLo q prices
 have Q2:=fr9 q prices
 have F2:=lUk q prices
 have X3:=hMl q prices
 have F4:=lVe q prices
 have J8:=hMG q prices
 have C3:=hM7 q prices
 have h5:=eet q prices
 have j6:=dsk q prices
 have Q4:=uwt q band
 have F5:=u4R q U2
 have C8:=u4S q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lB3 (z:=q) (cq5 q prices) (ana q mv.dn mv.tn (w3 mv.dn jR)) (crv q prices) (cOP q prices) (aDJ q band) (Vj q b.p12) (uk5 q r.r7) (afG q geo.tr.2) (bm6 q band) (cT8 q band) (aAZ q band) (uz4 q r.r5) y8 (VB q b.lH) (ujf q b.mI) (NT q gate.nqFour76) (u2A q geo.tr.1) (uon q (by have hv:=band.mn;norm_num at hv;exact hv)) p4 (afA q gate.cross15) h5 j6 a11 z2 y2 z6 (f6G q prices) Q4 a10 a19 y5 j5 w6 h0 w9 h8 L7 (ahl q mv.dn mv.tn (w3 mv.dn jR)) h9 y3 H8 z5 H9 (ukz q kO pos) y1 (EH q pos) z4 y4 z8 z1 j7 C3
  ·exact lDg (z:=q) (cq5 q prices) (ana q mv.dn mv.tn (w3 mv.dn jR)) (crv q prices) (cOP q prices) (aDJ q band) C8 (cag q band) z3 (afA q gate.cross15) h5 j6 a11 y2 (f6G q prices) Q4 a10 a19 y5 j5 w6 h0 w9 h8 p4 (ahl q mv.dn mv.tn (w3 mv.dn jR)) z2 h9 y3 H8 z5 H9 y1 z4 z6 y4 z8 z1 j7 C3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDr (z:=q) a19 y5 y7 y6 y8 p4 (ugb q jR) z2 y2 y3 z5 (ukz q kO pos) y1 y9 z3 z8 z1 S8 j6
  ·exact lDC (z:=q) a19 y5 y7 y6 y8 p4 (ugb q jR) z2 y2 w0 y3 z5 y1 y9 z6 z3 z8 z1 j7 j6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDL (z:=q) (cOI q prices) (cOJ q prices) (crv q prices) (brB q prices) (ui6 q ht) (bAi q prices) (emr q prices) (cq5 q prices) (dv7 q prices) (dvR q prices) (dE7 q prices) (cwO q prices) (dE8 q prices) a10 (Lc q gate.crossFour73) a19 a27 y5 y7 y6 y8 h8 p4 K2 z2 y2 L5 w0 y3 z5 (ukz q kO pos) y1 (EH q pos) y9 z6 z3 w1 G3 y4 z8 z1 j7 H4 S8 J7 K5 K6 K7 K8 Q2 F2 X3 F4 J8 h5 j6 Q4 F5 C8 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lDU (z:=q) (⟨eoj q gate.aJN,proofCredit q b.n0 ⟨ht,jR⟩⟩) (cOI q prices) (cOJ q prices) (crv q prices) (brB q prices) (bAi q prices) (cq5 q prices) (dv7 q prices) (dvR q prices) (dE7 q prices) (cwO q prices) (dE8 q prices) a10 (Lc q gate.crossFour73) a19 a27 y5 y7 y6 y8 h8 p4 K2 z2 y2 L5 w0 y3 z5 y1 y9 z6 z3 w1 G3 y4 z8 z1 j7 H4 S8 J7 K5 K6 K7 K8 Q2 F2 X3 F4 J8 h5 j6 Q4 F5 C8 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have failB:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have w2:=tight rfl
   norm_num at w2
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have y5:=TZ q b.kJ
   have j5:=ue8 q r.r3
   have y7:=TC q b.kM
   have w6:=ud8 q r.r0
   have h0:=uen q r.r4
   have w9:=ueE q r.r6
   have h8:=umC q jS
   have p4:=edD q w2
   have H7:=uft q boost0
   have z2:=QY q band.cc
   have y2:=Tq q r.dn
   have S2:=uiY q bound
   have S3:=uid q gm
   have h7:=ug3 q jn
   have z5:=RL q band.cap
   have D2:=uge q lm
   have y1:=TM q b.p9
   have z4:=OS q b.lH
   have y9:=UK q b.p8
   have z6:=QG q band.xx
   have z3:=Ql q b.kU
   have y4:=Ss q b.n0
   have z8:=O2 q b.n1
   have z1:=Ot q b.n3
   have j7:=cY2 q prices
   have K5:=f9F q prices
   have K6:=f9J q prices
   have K8:=hLo q prices
   have Q2:=fr9 q prices
   have X3:=hMl q prices
   have h5:=eet q prices
   have j6:=dsk q prices
   have Q4:=uwt q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lC5 (z:=q) (⟨⟨cOP q prices,⟨ain q bad6,aHe q failB⟩⟩,aIz q band⟩) (ujr q H0) (HA q r.tn) (cOI q prices) (cOJ q prices) (udy q r.un) (ug5 q rfl) (brB q prices) (az5 q failB) (bhF q failB) (a2a q failB) (aMZ q failB) (aba q gate.crossFour68) (anK q failB) (fGy q prices) (dv7 q prices) (u4S q band) (acQ q geo.tr.1) (dvR q prices) (aPn q bad1) (urv q r.r2) (uz4 q r.r5) (Vj q b.p12) (Sm q b.lG) (VJ q b.r0) (uk5 q r.r7) (ugu q r.ht) (ufd q r.ha) (ufe q r.sn) (VB q b.lH) (ujf q b.mI) (af5 q failB) (aGa q bad9) (az7 q bad11) (dFl q prices) (NT q gate.nqFour76) (ad7 q gate.cross22) (u2A q geo.tr.1) (aNn q geo.tr.2) (aAZ q band) (aar q gate.cross3) (dE7 q prices) (cwO q prices) (dE8 q prices) (Lc q gate.crossFour73) (dEy q prices) (bAi q prices) z3 (umJ q ln) (bAc q band) (bdE q band) (ara q bad5) (aiR q bad3) (aPo q bad2) (aLU q bad0) (aiI q bad7) a17 a19 y5 j5 y7 w6 h0 w9 h8 p4 H7 z2 y2 S2 S3 h7 z5 D2 y1 (EH q pos) z4 y9 z6 y4 z8 z1 j7 K5 K6 K8 Q2 X3 h5 j6 Q4
   ·exact lEg (z:=q) (⟨⟨⟨⟨proofI11900_16877_410000000_9400_2814_42500_0_0 q badC,proofI12500_17722_410000000_9500_3555_42500_0_0 q badG⟩,⟨proofK16H16X1 q jn fail80,proofK19H19X1 q jn fail80⟩⟩,⟨⟨proofK22H22X1 q jn fail80,cuB q bad10⟩,⟨payTN1h32FT q rich80,⟨payTN4h32FT q rich80,proofY297 q hHeavy⟩⟩⟩⟩,iqf q band⟩) (ujr q H0) (HA q r.tn) (cOI q prices) (cOJ q prices) (udy q r.un) (ug5 q rfl) (brB q prices) (az5 q failB) (bhF q failB) (a2a q failB) (aMZ q failB) (aba q gate.crossFour68) (ugu q r.ht) (anK q failB) (iga q spprices) (u4S q band) (aDJ q band) (aIz q band) (fGy q prices) (dv7 q prices) (aPn q bad1) (af5 q failB) (az7 q bad11) (dvR q prices) (bia q band) (aAZ q band) (aar q gate.cross3) (dE7 q prices) (cwO q prices) (dE8 q prices) (Lc q gate.crossFour73) (dEy q prices) (bAi q prices) (umJ q ln) (bAc q band) (bdE q band) (ara q bad5) (aiR q bad3) (aPo q bad2) (aLU q bad0) (aiI q bad7) a17 a19 y5 j5 y7 w6 h0 w9 h8 p4 H7 z2 y2 S2 S3 h7 z5 D2 y1 z4 y9 z6 z3 y4 z8 z1 j7 K5 K6 K8 Q2 X3 h5 j6 Q4
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have X6:=(band.cut32x73 rfl).2
   have w2:=tight rfl
   norm_num at w2
   have a8:=afA q gate.cross15
   have a9:=aeZ q gate.crossPlus73
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have a43:=aAf q fit.aoy
   have y5:=TZ q b.kJ
   have j5:=ue8 q r.r3
   have w6:=ud8 q r.r0
   have h0:=uen q r.r4
   have w9:=ueE q r.r6
   have h8:=umC q jS
   have S1:=uon q mn
   have L7:=upJ q X6
   have p4:=edD q w2
   have H7:=uft q boost0
   have z2:=QY q band.cc
   have y2:=Tq q r.dn
   have K3:=ulq q jt
   have y3:=udy q r.un
   have G2:=uiE q gn
   have H8:=ufd q r.ha
   have z5:=RL q band.cap
   have D2:=uge q lm
   have H9:=ufe q r.sn
   have y1:=TM q b.p9
   have z4:=OS q b.lH
   have z6:=QG q band.xx
   have z3:=Ql q b.kU
   have H4:=eBQ q prices
   have K7:=f9P q prices
   have Q2:=fr9 q prices
   have h5:=eet q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lEp (z:=q) (cOI q prices) (cVp q prices) (brB q prices) (cwO q prices) (HA q r.tn) (TC q b.kM) (aar q gate.cross3) w6 (Sm q b.lG) w9 z2 (ujr q H0) z4 (UK q b.p8) (ug5 q rfl) (Ss q b.n0) (Ot q b.n3) (L9 q fit.width) (dEy q prices) (unh q r.bn) z6 (cY2 q prices) (dsk q prices) (w5 q fit.low) (w4 q fit.range) (uwt q band) a8 a9 a17 a19 a43 y5 j5 h0 h8 S1 L7 p4 (ugM q jR) H7 y2 K3 y3 G2 H8 z5 D2 H9 y1 (EH q pos) H4 K7 h5
   ·exact lEw (z:=q) (cOJ q prices) (cVp q prices) (brB q prices) (cwO q prices) (HA q r.tn) (TC q b.kM) (aar q gate.cross3) (Sm q b.lG) (ujr q H0) z5 (UK q b.p8) (ug5 q rfl) (Ss q b.n0) (Ot q b.n3) (L9 q fit.width) (dEy q prices) (unh q r.bn) (cY2 q prices) (w4 q fit.range) h8 (dsk q prices) (w5 q fit.low) (uwt q band) a8 a9 a17 a19 a43 y5 j5 w6 h0 w9 p4 (ugM q jR) H7 z2 y2 K3 y3 G2 H8 D2 H9 y1 z4 z6 z3 H4 K7 Q2 h5
end ProximityPrize.SubmissionBinaryLower.ucl
