import ProximityPrize.SubmissionBinaryLower.Pay81
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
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
private theorem w1 {x t a i:ℚ} (h:0<=x) (g:1640000<139*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 2200000
private theorem h4 (q:iW) (h:q.x1+3*(q.x4+q.x5)<=348200):akG q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem w4 (q:iW) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):alM q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:jA) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem jcK {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have h3:=tight rfl
 norm_num at h3
 have fine512:=band.fine512 (by decide)
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a30:=amC q fine512
 have y5:=TZ q b.kJ
 have y9:=TC q b.kM
 have H0:=Vj q b.p12
 have y6:=ueo q b.p11
 have y7:=Sm q b.lG
 have w2:=VJ q b.r0
 have H1:=uiz q b.r3
 have p0:=um3 q jS
 have j1:=un3 q mn
 have p6:=edM q h3
 have w5:=QY q band.cc
 have y2:=Tq q (le_refl 0)
 have z9:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w0:=RL q band.cap
 have y1:=TM q b.p9
 have z7:=OS q b.lH
 have j3:=VB q b.lH
 have z5:=UK q b.p8
 have L4:=ujf q b.mI
 have H3:=uhS q b.mI
 have y8:=QG q band.xx
 have z0:=Ql q b.kU
 have y3:=Ss q b.n0
 have z8:=O2 q b.n1
 have z2:=Ot q b.n3
 have L5:=dsP q (by simpa only [q,y0] using prices)
 have H9:=hLt q (by simpa only [q,y0] using prices)
 have L8:=lVs q (by simpa only [q,y0] using prices)
 have D6:=hM9 q (by simpa only [q,y0] using prices)
 have L6:=fsD q (by simpa only [q,y0] using prices)
 have j5:=ejo q (by simpa only [q,y0] using prices)
 have D8:=uww q geo.tr.2
 have J5:=uws q geo.tr.1
 have L9:=usA q geo.tr.2
 have J6:=u2A q geo.tr.1
 have G7:=blA q geo.tr.1
 have G8:=uvs q geo.tr.1
 have G9:=u0M q geo.tr.2
 have L1:=lQO q band
 have Q0:=lQP q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7o (z:=q) (VJ q b.r0) (aUz q (by simpa only [q,y0] using prices)) (OS q b.lH) (Ss q b.n0) (bFo q (by simpa only [q,mul_zero,add_zero] using prices)) J5 y7 (HA q (le_refl 0)) j3 L9 J6 (brh q band) a30 y8 (afA q gate.cross15) (cwJ q (by simpa only [q,y0] using prices)) a19 y5 y9 y6 p0 j1 p6 (ugS q jR) y2 z9 y4 y1 (EH q pos) z5 z0 z2 L5 L6 j5
  ·exact k7p (z:=q) (aUz q (by simpa only [q,y0] using prices)) (RL q band.cap) (duS q (by simpa only [q,y0] using spprices)) w5 (HA q (le_refl 0)) (ad7 q gate.cross22) (bFn q (by simpa only [q,mul_zero,add_zero] using prices)) (bFo q (by simpa only [q,mul_zero,add_zero] using prices)) (brh q band) a30 y8 (afA q gate.cross15) (cwJ q (by simpa only [q,y0] using prices)) a19 y5 y9 y6 y7 p0 j1 p6 (ugS q jR) y2 z9 y4 y1 z5 z0 z2 L5 L6 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7q (z:=q) (TZ q b.kJ) (blR q (by simpa only [q,y0] using prices)) (ueo q b.p11) (VJ q b.r0) (adB q gate.short63) (aUz q (by simpa only [q,y0] using prices)) (OS q b.lH) (aeZ q gate.crossPlus73) (HA q (le_refl 0)) (Np q b.hz) (bAk q (by simpa only [q,y0] using prices)) a20 a30 y9 y7 p0 j1 p6 (uf9 q jR) y2 z9 y4 y1 (EH q pos) j3 y8 y3 z8 H9 j5 L1 G8 L9
  ·exact k7r (z:=q) (blR q (by simpa only [q,y0] using prices)) (aUz q (by simpa only [q,y0] using prices)) (Np q b.hz) a18 (HA q le_rfl) (bAk q (by simpa only [q,y0] using prices)) a20 a30 y5 y9 H0 y6 y7 w2 p0 j1 p6 (uf9 q jR) w5 y2 z9 y4 y1 z7 j3 z5 L4 y8 z0 y3 z8 H9 j5 G7 L1 J6 D8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7s (z:=q) (blR q (by simpa only [q,y0] using prices)) (O2 q b.n1) a30 y8 (bFn q (by simpa only [q,mul_zero,add_zero] using prices)) (bFo q (by simpa only [q,mul_zero,add_zero] using prices)) (aK2 q band) (Nb q gate.crossEven73x77) (afG q geo.tr.2) (aar q gate.cross3) H0 y7 j3 L4 J6 a13 (ahs q jR) y5 y9 y6 p0 j1 p6 y2 z9 y4 w0 y1 (EH q pos) z5 z0 y3 z2 L5 L8
  ·exact k7t (z:=q) (blR q (by simpa only [q,y0] using prices)) (O2 q b.n1) y8 (Nb q gate.crossEven73x77) (bFn q (by simpa only [q,mul_zero,add_zero] using prices)) (bFo q (by simpa only [q,mul_zero,add_zero] using prices)) (aK2 q band) (aar q gate.cross3) a30 w5 (brh q band) a13 (ahs q jR) y5 y9 y6 y7 w2 p0 j1 p6 y2 z9 y4 w0 y1 z7 z0 y3 z2 L5 L8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7u (z:=q) (blR q (by simpa only [q,y0] using prices)) (aUz q (by simpa only [q,y0] using prices)) (QY q band.cc) (emQ q band) y8 (NT q gate.nqFour76) (bFn q (by simpa only [q,mul_zero,add_zero] using prices)) (bFo q (by simpa only [q,mul_zero,add_zero] using prices)) (aW1 q band) (Np q b.hz) (bAk q (by simpa only [q,y0] using prices)) (cwJ q (by simpa only [q,y0] using prices)) (ad7 q gate.cross22) L9 (brh q band) H0 j3 L4 y7 J6 a20 a30 y5 y9 y6 p0 j1 p6 (ugA q jR) y2 z9 y4 w0 y1 (EH q pos) z5 L5 L6 j5
  ·exact k7v (z:=q) (blR q (by simpa only [q,y0] using prices)) (aUz q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) a18 y3 (bFo q (by simpa only [q,mul_zero,add_zero] using prices)) (duS q (by simpa only [q,y0] using spprices)) (btl q band) y8 (Np q b.hz) (cwJ q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (bFn q (by simpa only [q,mul_zero,add_zero] using prices)) j1 (bAk q (by simpa only [q,y0] using prices)) w5 L1 a20 a30 y5 y9 y6 y7 p0 p6 (ugA q jR) y2 z9 y4 w0 y1 z5 z0 L5 L6 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k7w (z:=q) (blR q (by simpa only [q,y0] using prices)) (Vj q b.p12) (Sm q b.lG) (VJ q b.r0) (aUz q (by simpa only [q,y0] using prices)) (OS q b.lH) (VB q b.lH) (ujf q b.mI) (Ql q b.kU) (dsP q (by simpa only [q,y0] using prices)) (cs8 q gate.aLp) (cbF q gate.aDA) (uqG q geo.tr.1) L8 (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (HA q (le_refl 0)) (bAk q (by simpa only [q,y0] using prices)) w5 L1 (aar q gate.cross3) z8 (Lc q gate.crossFour73) a13 a30 y5 y9 y6 p0 j1 p6 (ugL q jR) y2 z9 y4 w0 y1 (EH q pos) z5 y8 y3 H9 j5
  ·exact k7x (z:=q) (blR q (by simpa only [q,y0] using prices)) (VJ q b.r0) (aUz q (by simpa only [q,y0] using prices)) (OS q b.lH) (dsP q (by simpa only [q,y0] using prices)) (cs8 q gate.aLp) (cbF q gate.aDA) (u2A q geo.tr.1) (cpX q band) (bxK q geo.tr.2) L8 (Nb q gate.crossEven73x77) (abq q gate.crossRear9) j1 (HA q (le_refl 0)) (bAk q (by simpa only [q,y0] using prices)) w5 L1 (aar q gate.cross3) z8 (Lc q gate.crossFour73) a13 a30 y5 y9 y6 y7 p0 p6 (ugL q jR) y2 z9 y4 w0 y1 z5 y8 z0 y3 H9 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8A (z:=q) (emE q (by simpa only [q,y0] using spprices)) (blR q (by simpa only [q,y0] using prices)) (O2 q b.n1) a30 y8 (bFn q (by simpa only [q,mul_zero,add_zero] using prices)) (bFo q (by simpa only [q,mul_zero,add_zero] using prices)) (aK2 q band) (Nb q gate.crossEven73x77) (aar q gate.cross3) j3 y7 J5 L9 a13 y5 y9 y6 p0 j1 p6 (ugK q jR) y2 z9 y4 w0 y1 (EH q pos) z5 z0 y3 z2 L5 L8
  ·exact k8B (z:=q) (⟨⟨blR q (by simpa only [q,y0] using prices),payRN1h512F q (by simpa only [q,y0] using prices)⟩,btl q band⟩) z8 (emE q (by simpa only [q,y0] using spprices)) (Nb q gate.crossEven73x77) (aar q gate.cross3) j5 w5 a30 L1 a13 y5 y9 y6 y7 w2 p0 j1 p6 (ugK q jR) y2 z9 y4 w0 y1 z7 z0 y3 z2 L5 L8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8C (z:=q) (⟨⟨blR q (by simpa only [q,y0] using prices),⟨aUz q (by simpa only [q,y0] using prices),w5⟩⟩,bOh q band⟩) y7 w2 z7 z8 (emE q (by simpa only [q,y0] using spprices)) a30 y8 (bFn q (by simpa only [q,mul_zero,add_zero] using prices)) (bFo q (by simpa only [q,mul_zero,add_zero] using prices)) (aW1 q band) (Nb q gate.crossEven73x77) (aar q gate.cross3) a13 y5 y9 y6 p0 j1 p6 (ugJ q jR) y2 z9 y4 w0 y1 (EH q pos) z5 z0 y3 z2 L5 L8
  ·exact k8D (z:=q) (⟨blR q (by simpa only [q,y0] using prices),aUz q (by simpa only [q,y0] using prices)⟩) z8 (emE q (by simpa only [q,y0] using spprices)) (Nb q gate.crossEven73x77) (bFn q (by simpa only [q,mul_zero,add_zero] using prices)) a30 w5 z5 j5 (brh q band) (cwl q gate.crossEven75) (aar q gate.cross3) a13 y5 y9 y6 y7 w2 p0 j1 p6 (ugJ q jR) y2 z9 y4 w0 y1 z7 z0 y3 z2 L5 L8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8E (z:=q) (aUz q (by simpa only [q,y0] using prices)) (QY q band.cc) (Ot q b.n3) a19 H0 y7 j3 L4 (bFo q (by simpa only [q,mul_zero,add_zero] using prices)) (duS q (by simpa only [q,y0] using spprices)) J5 L9 (ad7 q gate.cross22) (Np q b.hz) (NT q gate.nqFour76) (bFn q (by simpa only [q,mul_zero,add_zero] using prices)) y8 (aeZ q gate.crossPlus73) (HA q le_rfl) (cwJ q (by simpa only [q,y0] using prices)) a30 L1 a20 y5 y9 y6 p0 j1 p6 (ugC q jR) y2 z9 y4 w0 y1 (EH q pos) z5 z0 y3 L5 j5
  ·exact k8F (z:=q) (aUz q (by simpa only [q,y0] using prices)) (Ot q b.n3) (cpX q band) (bOh q band) a19 (bFn q (by simpa only [q,mul_zero,add_zero] using prices)) (duS q (by simpa only [q,y0] using spprices)) (ad7 q gate.cross22) (Np q b.hz) (NT q gate.nqFour76) (bFo q (by simpa only [q,mul_zero,add_zero] using prices)) y8 (aeZ q gate.crossPlus73) (HA q le_rfl) (cwJ q (by simpa only [q,y0] using prices)) w5 a30 L1 a20 y5 y9 y6 y7 p0 j1 p6 (ugC q jR) y2 z9 y4 w0 y1 z5 z0 y3 L5 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8G (z:=q) (Nb q gate.crossEven73x77) (blR q (by simpa only [q,y0] using prices)) (aUz q (by simpa only [q,y0] using prices)) (Ot q b.n3) (cef q (by simpa only [q,y0] using prices)) z8 a13 a30 y6 y7 w2 p0 j1 (ugE q jR) y2 z9 y4 (ukz q kO pos) y1 (EH q pos) z7 y8 y3 H9 L8 L6 j5
  ·exact k8H (z:=q) (Nb q gate.crossEven73x77) (blR q (by simpa only [q,y0] using prices)) (RL q band.cap) (dsP q (by simpa only [q,y0] using prices)) (cef q (by simpa only [q,y0] using prices)) z8 j5 a13 a30 y6 w2 H1 p0 j1 p6 (ugE q jR) y2 z9 y4 y1 z7 H3 y8 y3 z2 H9 L8 D6 L6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDA (z:=q) z8 a19 a30 y6 y7 w2 p0 j1 (ugB q jR) y2 z9 y4 (ukz q kO pos) y1 (EH q pos) z7 y8 y3 z2 H9 j5
  ·exact lDB (z:=q) z8 a19 a30 y6 y7 w2 H1 p0 j1 p6 (ugB q jR) y2 z9 y4 y1 z7 H3 y8 y3 z2 H9 j5
 ·by_contra! jR
  have w6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8I (z:=q) y5 y6 w2 z7 (amy q w6) (amz q p3) (f5t q (by simpa only [q,y0] using spprices)) (w4 q p3 b.n3) a18 a20 a30 y9 y7 p0 j1 p6 (ajp q b.n3 h5) y2 z9 y4 w0 y1 (EH q pos) j3 y8 z0 y3 z8 H9 j5 L1 J5 G9
  ·exact k8J (z:=q) (blR q (by simpa only [q,y0] using prices)) (aUz q (by simpa only [q,y0] using prices)) (Np q b.hz) (amy q w6) (amz q p3) (bAk q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) a18 (w4 q p3 b.n3) (f5t q (by simpa only [q,y0] using spprices)) (amY q b.n3 w6) a20 a30 y5 y9 y6 y7 p0 p6 (ajp q b.n3 h5) w5 y2 z9 y4 y1 z5 y8 z0 y3 z8 H9 j5 Q0
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8K (z:=q) y5 y9 z8 a13 a30 y6 y7 w2 p0 j1 p6 (ugj q badL) y2 z9 y4 w0 y1 (EH q pos) z7 y8 y3 H9 L8 j5
  ·exact k8L (z:=q) (Nb q gate.crossEven73x77) (blR q (by simpa only [q,y0] using prices)) (aUz q (by simpa only [q,y0] using prices)) (Ot q b.n3) (cef q (by simpa only [q,y0] using prices)) z8 a13 a30 y6 w2 H1 p0 j1 p6 (ugj q badL) y2 z9 y4 w0 y1 z7 H3 y8 y3 H9 L8 D6 j5
theorem l3P {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have h3:=tight rfl
 norm_num at h3
 have fine512:=band.fine512 (by decide)
 have S5:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a30:=amC q fine512
 have y5:=TZ q b.kJ
 have Q1:=bNh q r.hb
 have y9:=TC q b.kM
 have H0:=Vj q b.p12
 have w8:=uen q r.r4
 have y6:=ueo q b.p11
 have y7:=Sm q b.lG
 have w9:=ueE q r.r6
 have p0:=um3 q jS
 have j1:=un3 q mn
 have p6:=edM q h3
 have w5:=QY q band.cc
 have y2:=Tq q r.dn
 have J8:=ujr q S5
 have w3:=HA q r.tn
 have H2:=ugu q r.ht
 have y4:=udy q r.un
 have p7:=ufd q r.ha
 have w0:=RL q band.cap
 have j0:=ufe q r.sn
 have y1:=TM q b.p9
 have z7:=OS q b.lH
 have j3:=VB q b.lH
 have z5:=UK q b.p8
 have L4:=ujf q b.mI
 have y8:=QG q band.xx
 have z0:=Ql q b.kU
 have j9:=ug5 q rfl
 have y3:=Ss q b.n0
 have z8:=O2 q b.n1
 have z2:=Ot q b.n3
 have H9:=hLt q prices
 have D3:=hMg q prices
 have S4:=frB q prices
 have D6:=hM9 q prices
 have L6:=fsD q prices
 have j5:=ejo q prices
 have J3:=uml q geo.tr.1
 have Q7:=cpT q band
 have G5:=cpW q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEx (z:=q) (⟨⟨fIV q gate.aM3,irl q gate.a2c⟩,⟨proofY197 q (by dsimp only[q];linarith only[jR,mv.dn]),proofY441 q jR⟩⟩) (ana q mv.dn mv.tn (w1 mv.dn jR)) (aPf q (w1 mv.dn jR)) (aUz q prices) (fBM q prices) (ujr q S5) (HA q r.tn) (ug5 q rfl) (cbG q gate.aBO) (aZP q mv.dn mv.tn (w1 mv.dn jR)) (uz4 q r.r5) H0 w5 z5 (fDF q spprices) (acQ q geo.tr.1) (afG q geo.tr.2) (aW1 q band) w0 (Np q b.hz) j5 (NT q gate.nqFour76) (bAk q prices) (cef q prices) (usA q geo.tr.2) (u2A q geo.tr.1) (brh q band) (Lc q gate.crossFour73) (ue8 q r.r3) y7 j3 L4 (urv q mv.Ov.ldeg) J3 a10 a19 a30 y5 Q1 w8 p0 j1 p6 (ahl q mv.dn mv.tn (w1 mv.dn jR)) H2 y4 p7 j0 y1 (EH q pos) y3 z8 z2 D6 L6
  ·exact lEy (z:=q) (⟨irl q gate.a2c,proofY441 q jR⟩) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (aUz q prices) (fBM q prices) (ujr q S5) (ug5 q rfl) (a8P q gate.aq6) (cs9 q gate.bsj) (aPf q (w1 mv.dn jR)) (fDF q spprices) (igb q spprices) (btl q band) w3 j5 (ana q mv.dn mv.tn (w1 mv.dn jR)) (aW1 q band) (Np q b.hz) (bAk q prices) (NT q gate.nqFour76) (ue8 q r.r3) (ud8 q r.r0) z0 (cef q prices) j1 (uhS q b.mI) y7 J3 Q7 (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) a10 a19 a30 y5 Q1 w8 y6 w9 p0 p6 (ahl q mv.dn mv.tn (w1 mv.dn jR)) w5 H2 y4 p7 j0 y1 z7 y3 z8 z2 D6 L6
 ·by_contra! jR
  exact lEz (z:=q) (aUz q prices) a19 a30 y5 y9 y6 y7 p0 p6 (ugb q jR) y2 w3 y4 w0 y1 z5 z0 z8 z2 L6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEA (z:=q) (cOg q prices) (aUz q prices) (ejC q prices) (dFa q prices) a19 a30 y5 y9 H0 y6 y7 p0 p6 w5 y2 J8 w3 y4 y1 (EH q pos) j3 z5 L4 y8 z0 j9 y3 z8 z2 H9 D3 S4 L6 j5 G5 J3 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lEB (z:=q) (cOg q prices) (aUz q prices) (unh q r.bn) (ejC q prices) (dFa q prices) (btl q band) a19 a30 y5 y9 y6 y7 p0 p6 w5 y2 J8 w3 y4 y1 z5 y8 z0 j9 y3 z8 z2 H9 D3 S4 L6 j5 Q7 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have h3:=tight rfl
   norm_num at h3
   have fine512:=band.fine512 (by decide)
   have a17:=aek q failB
   have a30:=amC q fine512
   have y5:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have y9:=TC q b.kM
   have p4:=ud8 q r.r0
   have w9:=ueE q r.r6
   have p0:=um3 q jS
   have p6:=edM q h3
   have j2:=uft q boost0
   have L2:=uiY q bound
   have J1:=uid q gm
   have H7:=ug3 q jn
   have w0:=RL q band.cap
   have D0:=umJ q ln
   have y1:=TM q b.p9
   have z7:=OS q b.lH
   have z5:=UK q b.p8
   have y8:=QG q band.xx
   have z0:=Ql q b.kU
   have y3:=Ss q b.n0
   have z8:=O2 q b.n1
   have D9:=f9R q prices
   have D3:=hMg q prices
   have S4:=frB q prices
   have Q5:=ejC q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lEC (z:=q) (cOg q prices) (aUz q prices) (cef q prices) (avc q failB) (anK q failB) (fGz q prices) (acQ q geo.tr.1) (f6k q prices) (aW1 q band) (afG q geo.tr.2) (uz4 q r.r5) (HA q r.tn) (af5 q failB) (ap8 q bad8) (Vj q b.p12) (Sm q b.lG) (VB q b.lH) (ujf q b.mI) (bAk q prices) (atm q mv.Ov.lphi) (urv q mv.Ov.ldeg) (Ot q b.n3) (anP q bad4) (dFa q prices) (uml q geo.tr.1) (uen q r.r4) (un3 q (by have v75:=band.mn;norm_num at v75;exact v75)) (Tq q r.dn) (ufd q r.ha) (ufe q r.sn) (ejo q prices) (uge q lm) (uiE q gn) (aiR q bad3) (QY q band.cc) (aiI q bad7) (cpT q band) (ain q bad6) a17 a30 y5 w7 y9 p4 p0 p6 j2 L2 J1 H7 w0 D0 y1 (EH q pos) z5 y8 z0 y3 z8 D9 D3 S4 Q5
   ·exact lED (z:=q) (atm q mv.Ov.lphi) (cOg q prices) (uz4 q r.r5) (aUz q prices) (VB q b.lH) (ujf q b.mI) (cef q prices) (avc q failB) (uqG q geo.tr.1) (u2A q geo.tr.1) (cpX q band) (bxK q geo.tr.2) (bOh q band) (anK q failB) (am8 q failB) (az5 q failB) (aMZ q failB) (aHe q failB) (emQ q band) (ihK q band) (fGz q prices) (bP3 q band) (HA q r.tn) (af5 q failB) (ap8 q bad8) (un3 q mn) (Ot q b.n3) (f6k q prices) (bAk q prices) (anP q bad4) (dFa q prices) (cpW q band) (uen q r.r4) (Tq q r.dn) (ufd q r.ha) (ufe q r.sn) (ejo q prices) (uge q lm) (uiE q gn) (aiR q bad3) (QY q band.cc) (aiI q bad7) (cpT q band) (ain q bad6) a17 a30 y5 w7 y9 p4 w9 p0 p6 j2 L2 J1 H7 w0 D0 y1 z7 z5 y8 z0 y3 z8 D9 D3 S4 Q5
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have h3:=tight rfl
   norm_num at h3
   have a10:=aba q gate.crossFour68
   have y5:=TZ q b.kJ
   have y9:=TC q b.kM
   have p4:=ud8 q r.r0
   have y7:=Sm q b.lG
   have w9:=ueE q r.r6
   have p0:=um3 q jS
   have j1:=un3 q mn
   have p6:=edM q h3
   have y2:=Tq q r.dn
   have H2:=ugu q r.ht
   have y4:=udy q r.un
   have H7:=ug3 q jn
   have y1:=TM q b.p9
   have z7:=OS q b.lH
   have z5:=UK q b.p8
   have y8:=QG q band.xx
   have z0:=Ql q b.kU
   have y3:=Ss q b.n0
   have z2:=Ot q b.n3
   have D9:=f9R q prices
   have L5:=dsP q prices
   have S4:=frB q prices
   have L6:=fsD q prices
   by_contra! jR
   exact lEE (z:=q) (ue8 q r.r3) (cOg q prices) (aUz q prices) (amC q fine512) (ufd q r.ha) (RL q band.cap) (ufe q r.sn) (uen q r.r4) (uft q boost0) (ejC q prices) (h4 q fit.range) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (uge q lm) (uiE q gn) (aek q failB) a10 y5 y9 p4 y7 w9 p0 j1 p6 (ugM q jR) y2 H2 y4 H7 y1 z7 z5 y8 z0 y3 z2 D9 L5 S4 L6
theorem jUM {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have J4:=(band.cut64x73 rfl).2
 have h3:=tight rfl
 norm_num at h3
 have L0:=band.triple64x73 rfl
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a65:=aE6 q L0
 have y5:=TZ q b.kJ
 have y9:=TC q b.kM
 have y6:=ueo q b.p11
 have y7:=Sm q b.lG
 have w2:=VJ q b.r0
 have H1:=uiz q b.r3
 have p2:=ume q jS
 have h7:=uph q mn
 have J0:=usm q J4
 have p5:=edF q h3
 have w5:=QY q band.cc
 have y2:=Tq q (le_refl 0)
 have z9:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w0:=RL q band.cap
 have y1:=TM q b.p9
 have z7:=OS q b.lH
 have z5:=UK q b.p8
 have H3:=uhS q b.mI
 have y8:=QG q band.xx
 have j9:=ug5 q rfl
 have y3:=Ss q b.n0
 have z8:=O2 q b.n1
 have z2:=Ot q b.n3
 have S0:=hLh q (by simpa only [q,y0] using prices)
 have S1:=fya q (by simpa only [q,y0] using prices) rfl
 have j7:=ejl q (by simpa only [q,y0] using prices)
 have J7:=lVu q (by simpa only [q,y0] using prices)
 have H4:=hVS q (by simpa only [q,y0] using prices)
 have j4:=cNr q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  exact k8M (z:=q) (aba q gate.crossFour68) (a5f q (by simpa only [q,mul_zero,add_zero] using prices)) (bXi q (by simpa only [q,y0] using prices)) (a5a q (by simpa only [q,mul_zero,add_zero] using prices)) (QG q band.xx) a19 a65 y5 y9 y6 y7 p2 p5 (ugS q jR) w5 y2 z9 y4 w0 y1 z5 z2 S0 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8N (z:=q) (aUA q (by simpa only [q,y0] using prices)) (Np q b.hz) (O2 q b.n1) a20 w5 y8 h7 (Ql q b.kU) H4 (auj q band) (avf q band) a9 a65 y5 y9 y6 y7 p2 J0 p5 (uf9 q jR) y2 z9 y4 w0 y1 (EH q pos) z5 j9 y3 S1 j7 j4
  ·exact k8O (z:=q) (aUA q (by simpa only [q,y0] using prices)) (Np q b.hz) (O2 q b.n1) h7 J0 (Ql q b.kU) H4 a20 (auj q band) (avf q band) (bm4 q band) a9 a65 y5 y9 y6 y7 p2 p5 (uf9 q jR) w5 y2 z9 y4 w0 y1 z5 y8 j9 y3 S1 j7 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8P (z:=q) (a5a q (by simpa only [q,y0] using prices)) w2 z7 S0 (byw q (by simpa only [q,y0] using prices)) w5 (VB q b.lH) (Ql q b.kU) j7 j4 (b1x q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (aNn q geo.tr.2) (avH q band) (auK q band) a12 h7 a13 (ahs q jR) a65 y5 y9 y6 y7 p2 p5 y2 z9 y4 w0 y1 (EH q pos) z5 y3 z2 J7 H4
  ·exact k8Q (z:=q) (a5a q (by simpa only [q,y0] using prices)) S0 (Nb q gate.crossEven73x77) (byw q (by simpa only [q,y0] using prices)) h7 z5 (Ql q b.kU) j7 j4 (b1x q (by simpa only [q,y0] using prices)) (aMM q band) (avH q band) (cwl q gate.crossEven75) a12 a13 (ahs q jR) a65 y5 y9 y6 y7 w2 p2 p5 w5 y2 z9 y4 w0 y1 z7 y3 z2 J7 H4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8R (z:=q) (bXi q (by simpa only [q,y0] using prices)) (aUA q (by simpa only [q,y0] using prices)) (duv q (by simpa only [q,y0] using prices)) (a5a q (by simpa only [q,y0] using prices)) (Vj q b.p12) (ujf q b.mI) (NT q gate.nqFour76) (acQ q geo.tr.1) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) a19 w2 h7 w5 z7 (VB q b.lH) y8 (Ql q b.kU) (Np q b.hz) y3 (ad7 q gate.cross22) (usA q geo.tr.2) (u2A q geo.tr.1) (aNn q geo.tr.2) (avH q band) (auK q band) (aF7 q band) a9 a20 a65 y5 y9 y6 y7 p2 J0 p5 (ugA q jR) y2 z9 y4 w0 y1 (EH q pos) z5 j9 S1 H4 j4
  ·exact k8S (z:=q) (Sx q gate.short41b) (bXi q (by simpa only [q,y0] using prices)) (aUA q (by simpa only [q,y0] using prices)) (a5a q (by simpa only [q,y0] using prices)) (afA q gate.cross15) h7 J0 (Ql q b.kU) (Np q b.hz) y3 (aMM q band) (avH q band) a9 a20 a65 y5 y9 y6 y7 p2 p5 (ugA q jR) w5 y2 z9 y4 w0 y1 z5 y8 j9 S1 H4 j4
 ·by_contra! jR
  exact k8T (z:=q) (a5f q (by simpa only [q,y0] using prices)) (aUA q (by simpa only [q,y0] using prices)) (QG q band.xx) (byw q (by simpa only [q,y0] using prices)) (igo q (by simpa only [q,y0] using spprices)) (duv q (by simpa only [q,mul_zero,add_zero] using prices)) (b1x q (by simpa only [q,y0] using prices)) (abq q gate.crossRear9) a12 J7 (ui6 q rfl) (Ql q b.kU) z8 (auj q band) (avf q band) (Lc q gate.crossFour73) a13 a65 y5 y9 y6 y7 p2 p5 (ugL q jR) w5 y2 y4 w0 y1 z5 y3 j7 H4 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8U (z:=q) (byw q (by simpa only [q,mul_zero,add_zero] using prices)) (a5a q (by simpa only [q,mul_zero,add_zero] using prices)) (aUA q (by simpa only [q,y0] using prices)) w2 z7 (abq q gate.crossRear9) (itb q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a12 w5 j7 j4 h7 (b1x q (by simpa only [q,y0] using prices)) (Ql q b.kU) (auj q band) (avf q band) (asv q gate.crossEven75) a13 a65 y5 y9 y6 y7 p2 p5 (ugK q jR) y2 z9 y4 w0 y1 (EH q pos) z5 y3 z2 J7 H4
  ·exact k8V (z:=q) (a5a q (by simpa only [q,mul_zero,add_zero] using prices)) (aUA q (by simpa only [q,y0] using prices)) (byw q (by simpa only [q,mul_zero,add_zero] using prices)) (Nb q gate.crossEven73x77) a12 z5 j7 j4 (b1x q (by simpa only [q,y0] using prices)) (Ql q b.kU) h7 (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (auj q band) (avf q band) (asv q gate.crossEven75) a13 a65 y5 y9 y6 y7 w2 p2 p5 (ugK q jR) w5 y2 z9 y4 w0 y1 z7 y3 z2 J7 H4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8W (z:=q) (Nb q gate.crossEven73x77) (byw q (by simpa only [q,mul_zero,add_zero] using prices)) (a5a q (by simpa only [q,mul_zero,add_zero] using prices)) w2 z7 (iAu q (by simpa only [q,y0] using prices)) a12 (b1x q (by simpa only [q,y0] using prices)) w5 j7 j4 (auj q band) (avf q band) (asv q gate.crossEven75) a13 a65 y5 y9 y6 y7 p2 p5 (ugJ q jR) y2 z9 y4 w0 y1 (EH q pos) z5 y3 z2 J7 H4
  ·exact k8X (z:=q) (⟨a5a q (by simpa only [q,y0] using prices),dw2 q gate.blH⟩) (Ql q b.kU) (byw q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (ca6 q (by simpa only [q,mul_zero,add_zero] using prices)) a12 (b1x q (by simpa only [q,y0] using prices)) z5 j7 j4 (auj q band) (avf q band) (asv q gate.crossEven75) a13 a65 y5 y9 y6 y7 w2 p2 p5 (ugJ q jR) w5 y2 z9 y4 w0 y1 z7 y3 z2 J7 H4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8Y (z:=q) (aba q gate.crossFour68) (a5f q (by simpa only [q,y0] using prices)) (bXi q (by simpa only [q,y0] using prices)) (aUA q (by simpa only [q,y0] using prices)) (Np q b.hz) (Ot q b.n3) a9 J0 y8 j9 S1 j7 (a5a q (by simpa only [q,y0] using prices)) (auK q band) (aF7 q band) y7 w5 y3 (Ql q b.kU) (auj q band) (avf q band) a19 a20 a65 y5 y9 y6 p2 h7 p5 (ugC q jR) y2 z9 y4 w0 y1 (EH q pos) z5 H4 j4
  ·exact k8Z (z:=q) (aba q gate.crossFour68) (VJ q b.r0) (bXi q (by simpa only [q,y0] using prices)) (aUA q (by simpa only [q,y0] using prices)) (OS q b.lH) (Np q b.hz) (Ot q b.n3) (u2A q geo.tr.1) (epL q band) (aJK q band) a9 y8 j9 S1 j7 (a5a q (by simpa only [q,y0] using prices)) (igx q (by simpa only [q,y0] using spprices)) (auK q band) (aF7 q band) y3 (Ql q b.kU) (auj q band) (avf q band) a19 a20 a65 y5 y9 y6 y7 p2 p5 (ugC q jR) w5 y2 z9 y4 w0 y1 z5 H4 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k80 (z:=q) (Nb q gate.crossEven73x77) (a5f q (by simpa only [q,mul_zero,add_zero] using prices)) (usm q J4) (byw q (by simpa only [q,mul_zero,add_zero] using prices)) (aUA q (by simpa only [q,y0] using prices)) (O2 q b.n1) a12 a13 a65 y6 y7 w2 p2 h7 (ugE q jR) y2 y4 (ukz q kO pos) y1 (EH q pos) z7 y3 z2 j7 H4 j4
  ·exact k82 (z:=q) (Nb q gate.crossEven73x77) (a5f q (by simpa only [q,mul_zero,add_zero] using prices)) (usm q J4) (byw q (by simpa only [q,mul_zero,add_zero] using prices)) (aUA q (by simpa only [q,y0] using prices)) (O2 q b.n1) a12 a13 a65 y6 y7 w2 H1 p2 h7 p5 (ugE q jR) y2 y4 y1 z7 H3 y3 z2 j7 H4 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDD (z:=q) (ca6 q (by simpa only [q,mul_zero,add_zero] using prices)) (usm q J4) (a5a q (by simpa only [q,mul_zero,add_zero] using prices)) (HA q (le_refl 0)) y8 (a5f q (by simpa only [q,mul_zero,add_zero] using prices)) a12 y7 w2 z7 (Np q b.hz) y3 S0 w5 (a9f q band) a19 a65 y5 y9 y6 p2 h7 p5 (ugB q jR) y2 z9 y4 y1 (EH q pos) z5 z2 j7 H4 j4
  ·exact lDE (z:=q) (ca6 q (by simpa only [q,y0] using prices)) (usm q J4) (a5a q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) y8 (a5f q (by simpa only [q,y0] using prices)) (aba q gate.crossFour68) H1 H3 (Np q b.hz) y3 S0 w5 (a9f q band) a19 a65 y5 y9 y6 y7 w2 p2 h7 p5 (ugB q jR) y2 z9 y4 y1 z7 z2 j7 H4 j4
 ·by_contra! jR
  have w6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k83 (z:=q) (⟨⟨⟨Vj q b.p12,VB q b.lH⟩,⟨ujf q b.mI,⟨y8,fIU q gate.apT⟩⟩⟩,⟨aIH q band,(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩)⟩⟩) (a5f q (by simpa only [q,mul_zero,add_zero] using prices)) (Sx q gate.short41b) (aUA q (by simpa only [q,y0] using prices)) (Np q b.hz) (amy q w6) (amz q p3) (amY q b.n3 w6) y7 w5 (w4 q p3 b.n3) (HA q le_rfl) (f5u q (by simpa only [q,y0] using spprices)) a9 a20 a65 y5 y9 y6 p2 h7 J0 p5 (ajp q b.n3 h5) y2 z9 y4 y1 (EH q pos) z5 j9 y3 z8 S1 j7
  ·exact k84 (z:=q) (⟨fIU q gate.apT,payVX810 q (by simpa only [q,y0] using prices)⟩) (a5f q (by simpa only [q,mul_zero,add_zero] using prices)) (Sx q gate.short41b) (aUA q (by simpa only [q,y0] using prices)) (Np q b.hz) (amy q w6) (amz q p3) (amY q b.n3 w6) (Ql q b.kU) (w4 q p3 b.n3) (HA q le_rfl) (f5u q (by simpa only [q,y0] using spprices)) a9 a20 a65 y5 y9 y6 y7 p2 p5 (ajp q b.n3 h5) w5 y2 z9 y4 y1 z5 y8 j9 y3 z8 S1 j7
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k85 (z:=q) (usm q J4) (byw q (by simpa only [q,mul_zero,add_zero] using prices)) (a5a q (by simpa only [q,mul_zero,add_zero] using prices)) (aUA q (by simpa only [q,y0] using prices)) y5 y9 (HA q (le_refl 0)) y8 z8 (a5f q (by simpa only [q,mul_zero,add_zero] using prices)) (abq q gate.crossRear9) (umf q badR) w5 j4 (b1x q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (auK q band) a12 z5 a13 a65 y6 y7 w2 p2 h7 p5 (ugj q badL) y2 z9 y4 y1 (EH q pos) z7 y3 z2 j7 J7 H4
  ·exact k86 (z:=q) (⟨⟨⟨⟨y9,⟨Vj q b.p12,VB q b.lH⟩⟩,⟨cbF q gate.aDA,⟨dw2 q gate.blH,payRN6h64F q (by simpa only [q,y0] using prices)⟩⟩⟩,⟨(by rcases bcL q band with q81|q81|q81|q81|q81|q81|q81;left;exact q81;right;left;exact q81;right;right;left;exact ⟨⟨q81.1,q81.2.1⟩,⟨q81.2.2.1,q81.2.2.2⟩⟩;right;right;right;left;exact q81;right;right;right;right;left;exact q81;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;exact q81),(by rcases gate.cross145000 with q81|q81;left;exact proofY170 q q81;right;exact proofY171 q q81)⟩⟩,⟨⟨(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩),(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩,⟨(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81),(by rcases (pay78.2.2.2 rfl rfl).2 with q81|q81|q81|q81;left;exact proofY401 q q81;right;left;exact proofY402 q q81;right;right;left;exact proofY403 q q81;right;right;right;exact proofY404 q q81)⟩⟩⟩) (byw q (by simpa only [q,mul_zero,add_zero] using prices)) (aUA q (by simpa only [q,y0] using prices)) (O2 q b.n1) a11 J0 (HA q (le_refl 0)) j4 (abq q gate.crossRear9) (auK q band) y8 (a5f q (by simpa only [q,mul_zero,add_zero] using prices)) w5 (Nb q gate.crossEven73x77) (aIH q band) a12 a13 a65 y6 y7 w2 H1 p2 h7 p5 (ugj q badL) y2 z9 y4 y1 z7 H3 y3 z2 j7 J7 H4
theorem i9X {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (hHeavy:0<=heavy) (w:uiR .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have J4:=(band.cut64x73 rfl).2
 have h3:=tight rfl
 norm_num at h3
 have L0:=band.triple64x73 rfl
 have S5:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=afA q gate.cross15
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a65:=aE6 q L0
 have y5:=TZ q b.kJ
 have w7:=ue8 q r.r3
 have y9:=TC q b.kM
 have p4:=ud8 q r.r0
 have w8:=uen q r.r4
 have y6:=ueo q b.p11
 have y7:=Sm q b.lG
 have w9:=ueE q r.r6
 have p2:=ume q jS
 have h7:=uph q mn
 have J0:=usm q J4
 have p5:=edF q h3
 have w5:=QY q band.cc
 have y2:=Tq q r.dn
 have J8:=ujr q S5
 have w3:=HA q r.tn
 have H2:=ugu q r.ht
 have y4:=udy q r.un
 have p7:=ufd q r.ha
 have w0:=RL q band.cap
 have j0:=ufe q r.sn
 have y1:=TM q b.p9
 have z7:=OS q b.lH
 have z5:=UK q b.p8
 have y8:=QG q band.xx
 have z0:=Ql q b.kU
 have j9:=ug5 q rfl
 have y3:=Ss q b.n0
 have z8:=O2 q b.n1
 have z2:=Ot q b.n3
 have D1:=hLk q prices
 have Q2:=lTp q prices
 have j7:=ejl q prices
 have G4:=lVk q prices
 have j4:=cNr q prices
 have D7:=hNj q prices
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEF (z:=q) (irl q gate.a2c) (TC q b.kM) (bXi q prices) (ana q mv.dn mv.tn (w1 mv.dn jR)) (aUA q prices) (ca6 q prices) (fDy q prices) (aF7 q band) (Lc q gate.crossFour73) (uz4 q r.r5) p4 y7 w9 y2 z7 (VB q b.lH) (ujf q b.mI) (a5f q prices) (acQ q geo.tr.1) (afG q geo.tr.2) (auj q band) (avf q band) w5 w0 y8 z0 j9 (fya q prices rfl) j7 (NT q gate.nqFour76) (auK q band) (dEC q prices) a19 (f5H q prices) a10 a65 y5 w7 w8 p2 h7 J0 p5 (ahl q mv.dn mv.tn (w1 mv.dn jR)) H2 y4 p7 j0 y1 (EH q pos) y3 z8 z2 Q2 G4 j4
  ·exact lEG (z:=q) (⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩) (a5f q prices) (bXi q prices) (Tq q r.dn) (aUA q prices) (ca6 q prices) (fDy q prices) (avH q band) (aJK q band) (aF7 q band) (ana q mv.dn mv.tn (w1 mv.dn jR)) (Lc q gate.crossFour73) (avf q band) w0 j9 (fya q prices rfl) j7 (NT q gate.nqFour76) (auK q band) (dEC q prices) a19 z0 (f5H q prices) a10 a65 y5 w7 p4 w8 w9 p2 p5 (ahl q mv.dn mv.tn (w1 mv.dn jR)) w5 H2 y4 p7 j0 y1 z7 y8 y3 z8 z2 Q2 G4 j4
 ·by_contra! jR
  exact lEH (z:=q) w0 z0 a8 a19 a65 y5 y9 y6 y7 p2 p5 (ugb q jR) w5 y2 w3 y4 y1 z5 y8 z8 z2 G4 j4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEI (z:=q) (a5f q prices) (Sx q gate.short41b) (a5a q prices) (ugu q r.ht) (aUA q prices) (crx q prices) (cry q prices) (cwI q prices) (duv q prices) (ca6 q prices) (emd q prices) (auK q band) (dEC q prices) (f5X q prices) (bm4 q band) (ezj q band) (ds6 q prices) (f5I q prices) a65 y5 y9 y6 y7 p2 p5 w5 y2 J8 w3 y4 w0 (ukz q kO pos) y1 (EH q pos) z5 y8 j9 z8 z2 D1 j7 j4 D7 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lEJ (z:=q) (a5f q prices) (Sx q gate.short41b) (a5a q prices) (ugu q r.ht) (aUA q prices) (crx q prices) (cry q prices) (cwI q prices) (duv q prices) (ca6 q prices) (emd q prices) (auK q band) (dEC q prices) (f5X q prices) (bm4 q band) (ezj q band) p2 (ds6 q prices) (f5I q prices) a65 y5 y9 y6 y7 p5 w5 y2 J8 w3 y4 w0 y1 z5 y8 z0 j9 z8 z2 D1 j7 j4 D7 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have failB:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have h3:=tight rfl
   norm_num at h3
   have L0:=band.triple64x73 rfl
   have a17:=aek q failB
   have a65:=aE6 q L0
   have y5:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have y9:=TC q b.kM
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have w9:=ueE q r.r6
   have p2:=ume q jS
   have p5:=edF q h3
   have j2:=uft q boost0
   have w5:=QY q band.cc
   have y2:=Tq q r.dn
   have L2:=uiY q bound
   have J1:=uid q gm
   have p7:=ufd q r.ha
   have H7:=ug3 q jn
   have h8:=uge q lm
   have j0:=ufe q r.sn
   have y1:=TM q b.p9
   have z7:=OS q b.lH
   have y8:=QG q band.xx
   have z0:=Ql q b.kU
   have y3:=Ss q b.n0
   have z2:=Ot q b.n3
   have D1:=hLk q prices
   have D7:=hNj q prices
   have Q6:=ds6 q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lEK (z:=q) (a5f q prices) (am8 q failB) (auL q failB) (ugu q r.ht) (aUA q prices) (crx q prices) (cry q prices) (az5 q failB) (aMZ q failB) (aHe q failB) (aHf q failB) (anK q failB) (auK q band) (aIH q band) (af5 q failB) (ap8 q bad8) (az7 q bad11) (uph q mn) p7 j0 (VB q b.lH) (f6K q prices) z0 (ara q bad5) (aPn q bad1) (ejl q prices) (uiE q gn) (O2 q b.n1) p4 w9 (HA q r.tn) z7 (anP q (by dsimp only[q];linarith only[hHeavy,bad4])) (Sm q b.lG) (acQ q geo.tr.1) (afG q geo.tr.2) (bm4 q band) (a9f q band) (ain q bad6) (cNr q prices) (cwI q prices) (aiR q bad3) (aiI q bad7) a17 a65 y5 w7 y9 w8 p2 p5 j2 w5 y2 L2 J1 H7 h8 y1 (EH q pos) y8 y3 z2 D1 D7 Q6
   ·exact lEL (z:=q) (⟨⟨⟨⟨⟨proofI11100_15751_410000000_9400_1629_42500_0_0 q badD,proofI11700_16596_410000000_10950_222_42500_0_0 q badE⟩,⟨proofI11900_16877_410000000_9400_2814_42500_0_0 q badC,⟨proofK22H22X1 q jn fail80,proofK26H26X1 q jn fail80⟩⟩⟩,⟨⟨Sm q b.lG,uiE q gn⟩,⟨payTN2h64FT q rich80,⟨proofY187 q (by dsimp only[q];linarith only[neg]),proofY297 q hHeavy⟩⟩⟩⟩,⟨(by rcases bcL q band with q81|q81|q81|q81|q81|q81|q81;left;exact q81;right;left;exact q81;right;right;left;exact ⟨⟨q81.1,q81.2.1⟩,⟨q81.2.2.1,q81.2.2.2⟩⟩;right;right;right;left;exact q81;right;right;right;right;left;exact q81;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;exact q81),aJK q band⟩⟩,⟨⟨(by rcases aF7 q band with q81|q81|q81|q81|q81|q81|q81|q81|q81|q81|q81;left;exact q81;right;left;exact q81;right;right;left;exact q81;right;right;right;left;exact ⟨⟨q81.1,q81.2.1⟩,⟨q81.2.2.1,⟨q81.2.2.2.1,q81.2.2.2.2⟩⟩⟩;right;right;right;right;left;exact q81;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;right;right;right;right;exact q81),(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩,⟨(by rcases (pay78.2.2.2 rfl rfl).1 with q81|q81|q81|q81|q81;left;exact proofY396 q q81;right;left;exact proofY397 q q81;right;right;left;exact proofY398 q q81;right;right;right;left;exact proofY399 q q81;right;right;right;right;exact proofY400 q q81),(by rcases (pay78.2.2.2 rfl rfl).2 with q81|q81|q81|q81;left;exact proofY401 q q81;right;left;exact proofY402 q q81;right;right;left;exact proofY403 q q81;right;right;right;exact proofY404 q q81)⟩⟩⟩) (bXi q prices) (ugu q r.ht) (aUA q prices) (crx q prices) (cry q prices) (az5 q failB) (aMZ q failB) (aHe q failB) (aHf q failB) (anK q failB) (igc q spprices) (igt q spprices) (TC q b.kM) (a5f q prices) (emd q prices) (am8 q failB) (ara q bad5) (aPn q bad1) (RL q band.cap) (UK q b.p8) (az7 q bad11) (f6K q prices) (auK q band) (af5 q failB) (ap8 q bad8) (HA q r.tn) (O2 q b.n1) (ejl q prices) p2 (ain q bad6) (cNr q prices) (cwI q prices) (aiR q bad3) (aiI q bad7) a17 a65 y5 w7 p4 w8 w9 p5 j2 w5 y2 L2 J1 p7 H7 h8 j0 y1 z7 y8 z0 y3 z2 D1 D7 Q6
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have J4:=(band.cut64x73 rfl).2
   have h3:=tight rfl
   norm_num at h3
   have L0:=band.triple64x73 rfl
   have a8:=afA q gate.cross15
   have a17:=aek q failB
   have a43:=aAf q fit.aoy
   have a65:=aE6 q L0
   have y5:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have w9:=ueE q r.r6
   have p2:=ume q jS
   have h7:=uph q mn
   have J0:=usm q J4
   have p5:=edF q h3
   have j2:=uft q boost0
   have w5:=QY q band.cc
   have y2:=Tq q r.dn
   have J2:=ulq q jt
   have H2:=ugu q r.ht
   have y4:=udy q r.un
   have L3:=uiE q gn
   have p7:=ufd q r.ha
   have w0:=RL q band.cap
   have h8:=uge q lm
   have j0:=ufe q r.sn
   have y1:=TM q b.p9
   have z7:=OS q b.lH
   have y8:=QG q band.xx
   have y3:=Ss q b.n0
   have S0:=hLh q prices
   have Q3:=lTr q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lEM (z:=q) (TC q b.kM) (ud8 q r.r0) (ueE q r.r6) (a5a q prices) (crx q prices) (cry q prices) (OS q b.lH) (QG q band.xx) (Ot q b.n3) w5 (cNr q prices) (ds6 q prices) (h4 q fit.range) (cwI q prices) (ug3 q jn) a8 a17 a43 a65 y5 w7 w8 p2 h7 J0 p5 (ugM q jR) j2 y2 J2 H2 y4 L3 p7 w0 h8 j0 y1 (EH q pos) y3 S0 Q3
   ·exact lEN (z:=q) (a5a q prices) (crx q prices) (cry q prices) (Ot q b.n3) (TC q b.kM) (UK q b.p8) (cNr q prices) (ds6 q prices) (h4 q fit.range) (hVS q prices) (cwI q prices) (ug3 q jn) a8 a17 a43 a65 y5 w7 p4 w8 w9 p2 p5 (ugM q jR) j2 w5 y2 J2 H2 y4 L3 p7 w0 h8 j0 y1 z7 y8 y3 S0 Q3
theorem mIU {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 1024 d->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 1024 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 1024 d C S74->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 1024 d C->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have z1:=aeP.1.1
 norm_num at z1
 have j8:=aeP.1.2
 norm_num at j8
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a30:=amC q fine512
 have y5:=TZ q b.kJ
 have y9:=TC q b.kM
 have y6:=ueo q b.p11
 have y7:=Sm q b.lG
 have w2:=VJ q b.r0
 have H1:=uiz q b.r3
 have z3:=um4 q jS
 have z4:=unM q mn
 have j6:=edN q j8
 have y2:=Tq q (le_refl 0)
 have w3:=HA q (le_refl 0)
 have z9:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w0:=RL q band.cap
 have y1:=TM q b.p9
 have z7:=OS q b.lH
 have z5:=UK q b.p8
 have H3:=uhS q b.mI
 have y8:=QG q band.xx
 have z0:=Ql q b.kU
 have y3:=Ss q b.n0
 have z8:=O2 q b.n1
 have z2:=Ot q b.n3
 have J9:=dG4 q (by simpa only [q,y0] using prices)
 have h6:=ceE q (by simpa only [q,y0] using prices)
 have h9:=eBY q (by simpa only [q,y0] using TF)
 have p1:=eiF q (by simpa only [q,y0] using prices)
 have z6:=uwz q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqm (z:=q) a19 y5 y9 y6 y7 z3 z4 (ugS q jR) (ujP q z1 pos) y2 y4 w0 y1 z5 z0 y3 z2 J9 z6
  ·exact uAdY (z:=q) a19 y5 y9 y6 y7 w2 z3 z4 (ugS q jR) (ujQ q z1 neg) y2 y4 w0 y1 z7 z0 y3 z2 J9 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k87 (z:=q) w3 (bih q (by simpa only [q,y0] using TF)) (aZF q (by simpa only [q,y0] using TF)) a20 a30 y5 y9 y6 z3 z4 j6 (uf9 q jR) (ujP q z1 pos) y2 z9 y4 y1 (EH q pos) z5 z0 y3 h9 z6
  ·exact k88 (z:=q) (⟨⟨VJ q b.r0,⟨a18,aDH q (by simpa only [q,y0] using prices)⟩⟩,⟨⟨w0,z7⟩,⟨Np q b.hz,z8⟩⟩⟩) w3 (bih q (by simpa only [q,y0] using TF)) (aZF q (by simpa only [q,y0] using TF)) a20 a30 y5 y9 y6 y7 z3 z4 j6 (uf9 q jR) (ujQ q z1 neg) y2 z9 y4 y1 z5 z0 y3 h9 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqo (z:=q) (⟨⟨Nb q gate.crossEven73x77,⟨y7,HA q (le_refl 0)⟩⟩,⟨aDH q (by simpa only [q,y0] using prices),⟨w0,z8⟩⟩⟩) a13 a30 (ahs q jR) y5 y9 y6 z3 z4 (ujP q z1 pos) y2 z9 y4 y1 (EH q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact fqp (z:=q) (⟨HA q (le_refl 0),⟨aDH q (by simpa only [q,y0] using prices),z8⟩⟩) (Nb q gate.crossEven73x77) (ejy q band) (aK4 q band) a13 a30 (ahs q jR) y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k89 (z:=q) (Sm q b.lG) (Sx q gate.short41b) (aDH q (by simpa only [q,y0] using prices)) (Np q b.hz) (bih q (by simpa only [q,y0] using TF)) (aZF q (by simpa only [q,y0] using TF)) a18 a30 y5 y9 y6 z3 z4 j6 (ugA q jR) (ujP q z1 pos) y2 w3 y4 y1 (EH q pos) z5 z0 y3 h9 z6
  ·exact k9a (z:=q) (VJ q b.r0) (Sx q gate.short41b) (aDH q (by simpa only [q,y0] using prices)) (OS q b.lH) (Np q b.hz) (bih q (by simpa only [q,y0] using TF)) (aZF q (by simpa only [q,y0] using TF)) a18 a30 y5 y9 y6 y7 z3 z4 j6 (ugA q jR) (ujQ q z1 neg) y2 w3 y4 y1 z5 z0 y3 h9 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9b (z:=q) (Sm q b.lG) (byc q (by simpa only [q,y0] using prices)) (aDH q (by simpa only [q,y0] using prices)) (RL q band.cap) y8 p1 (abq q gate.crossRear9) (aar q gate.cross3) w3 (bih q (by simpa only [q,y0] using TF)) (aZF q (by simpa only [q,y0] using TF)) (Lc q gate.crossFour73) a13 a30 y5 y9 y6 z3 z4 j6 (ujP q z1 pos) (ugL q jR) y2 z9 y4 y1 (EH q pos) z5 z0 y3 h9 z6
  ·exact k9c (z:=q) (VJ q b.r0) (byc q (by simpa only [q,y0] using prices)) (aDH q (by simpa only [q,y0] using prices)) (RL q band.cap) (OS q b.lH) y8 p1 (abq q gate.crossRear9) (aar q gate.cross3) w3 (bih q (by simpa only [q,y0] using TF)) (aZF q (by simpa only [q,y0] using TF)) (Lc q gate.crossFour73) a13 a30 y5 y9 y6 y7 z3 z4 j6 (ujQ q z1 neg) (ugL q jR) y2 z9 y4 y1 z5 z0 y3 h9 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqq (z:=q) (HA q (le_refl 0)) (aDH q (by simpa only [q,y0] using prices)) (RL q band.cap) (O2 q b.n1) (Nb q gate.crossEven73x77) (acQ q geo.tr.1) (aar q gate.cross3) (Vj q b.p12) y7 (VB q b.lH) (ujf q b.mI) (u2A q geo.tr.1) (aK3 q band) (aK4 q band) a13 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugK q jR) y2 z9 y4 y1 (EH q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact fqr (z:=q) z8 (byc q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugK q jR) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqs (z:=q) (Vj q b.p12) (Sm q b.lG) (VJ q b.r0) (HA q (le_refl 0)) (aDH q (by simpa only [q,y0] using prices)) (OS q b.lH) (VB q b.lH) (ujf q b.mI) (O2 q b.n1) (uqG q geo.tr.1) (aK4 q band) (Nb q gate.crossEven73x77) (bb0 q band) a13 a30 y5 y9 y6 z3 z4 (ugJ q jR) (ujP q z1 pos) y2 z9 y4 y1 (EH q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact fqt (z:=q) z8 (Nb q gate.crossEven73x77) (byc q (by simpa only [q,y0] using prices)) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ugJ q jR) (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9d (z:=q) (⟨⟨⟨Vj q b.p12,⟨y7,VB q b.lH⟩⟩,⟨⟨ujf q b.mI,y8⟩,⟨fIU q gate.apT,payRN1h1024G q (by simpa only [q,y0] using prices)⟩⟩⟩,⟨aK4 q band,(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩)⟩⟩) (Sx q gate.short41b) (aDH q (by simpa only [q,y0] using prices)) (Np q b.hz) a18 (bih q (by simpa only [q,y0] using TF)) (aZF q (by simpa only [q,y0] using TF)) a20 a30 y5 y9 y6 z3 z4 j6 (ujP q z1 pos) (ugC q jR) y2 w3 y4 y1 (EH q pos) z5 z0 y3 h9 z6
  ·exact k9e (z:=q) (⟨⟨z9,⟨cbG q gate.aBO,payRN1h1024G q (by simpa only [q,y0] using prices)⟩⟩,⟨aK3 q band,aK4 q band⟩⟩) (Sx q gate.short41b) (aDH q (by simpa only [q,y0] using prices)) (Np q b.hz) a18 (bih q (by simpa only [q,y0] using TF)) (aZF q (by simpa only [q,y0] using TF)) a20 a30 y5 y9 y6 y7 w2 z3 z4 j6 (ujQ q z1 neg) (ugC q jR) y2 w3 y4 y1 z7 z0 y3 h9 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9f (z:=q) y8 z8 p1 (aIl q (by simpa only [q,y0] using prices)) (aZF q (by simpa only [q,y0] using TF)) a13 a30 y6 y7 w2 z3 z4 j6 (ujP q z1 pos) (ugE q jR) y2 z9 y4 w0 y1 (EH q pos) z7 y3 z2 h9 z6
  ·exact k9g (z:=q) y8 p1 (aIl q (by simpa only [q,y0] using prices)) (bih q (by simpa only [q,y0] using TF)) (aZF q (by simpa only [q,y0] using TF)) a13 a30 y6 y7 w2 H1 z3 z4 j6 (ujQ q z1 neg) (ugE q jR) y2 z9 y4 w0 y1 z7 H3 y3 z2 h9 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hIU (z:=q) a19 a30 y5 y9 y6 y7 w2 z3 z4 (ujP q z1 pos) (ugB q jR) y2 y4 y1 z7 y3 z8 z2 h6 z6
  ·exact hIV (z:=q) a19 a30 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugB q jR) y2 y4 y1 z7 H3 y3 z8 z2 h6 z6
 ·by_contra! jR
  have w6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9h (z:=q) y7 (Np q b.hz) h6 (amy q w6) (amz q p3) (NT q gate.nqFour76) a18 w3 z0 (aIl q (by simpa only [q,y0] using prices)) (aZF q (by simpa only [q,y0] using TF)) (cwz q (by simpa only [q,y0] using spduo)) (w4 q p3 b.n3) a20 a30 y5 y9 y6 z3 z4 j6 (ujP q z1 pos) (ajp q b.n3 h5) y2 z9 y4 y1 (EH q pos) z5 y3 z8 h9 z6
  ·exact k9i (z:=q) (Np q b.hz) h6 (amy q w6) (amz q p3) (NT q gate.nqFour76) a18 w3 z0 (aIl q (by simpa only [q,y0] using prices)) (aZF q (by simpa only [q,y0] using TF)) (cwz q (by simpa only [q,y0] using spduo)) (w4 q p3 b.n3) a20 a30 y5 y9 y6 y7 z3 z4 j6 (ujQ q z1 neg) (ajp q b.n3 h5) y2 z9 y4 y1 z5 y3 z8 h9 z6
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9j (z:=q) y8 p1 (Nb q gate.crossEven73x77) y6 w3 z5 z8 (aIl q (by simpa only [q,y0] using prices)) (aZF q (by simpa only [q,y0] using TF)) a13 a30 y5 y9 y7 z3 z4 j6 (ujP q z1 pos) (ugj q badL) y2 z9 y4 y1 (EH q pos) z0 y3 z2 h9 z6
  ·exact k9k (z:=q) y8 p1 (Nb q gate.crossEven73x77) w3 z8 (aIl q (by simpa only [q,y0] using prices)) (aZF q (by simpa only [q,y0] using TF)) a13 a30 y6 y7 w2 H1 z3 z4 j6 (ujQ q z1 neg) (ugj q badL) y2 z9 y4 y1 z7 H3 z0 y3 z2 h9 z6
theorem l3Q {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 1024 d->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 1024 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 1024 d C S74->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 1024 d C->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have z1:=aeP.1.1
 norm_num at z1
 have j8:=aeP.1.2
 norm_num at j8
 have S5:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a30:=amC q fine512
 have S8:=urv q r.r2
 have y5:=TZ q b.kJ
 have w7:=ue8 q r.r3
 have y9:=TC q b.kM
 have H0:=Vj q b.p12
 have p4:=ud8 q r.r0
 have w8:=uen q r.r4
 have y6:=ueo q b.p11
 have y7:=Sm q b.lG
 have w9:=ueE q r.r6
 have z3:=um4 q jS
 have z4:=unM q mn
 have j6:=edN q j8
 have y2:=Tq q r.dn
 have J8:=ujr q S5
 have w3:=HA q r.tn
 have H2:=ugu q r.ht
 have y4:=udy q r.un
 have S3:=ujs q r.ixn
 have p7:=ufd q r.ha
 have w0:=RL q band.cap
 have j0:=ufe q r.sn
 have y1:=TM q b.p9
 have z7:=OS q b.lH
 have j3:=VB q b.lH
 have z5:=UK q b.p8
 have L4:=ujf q b.mI
 have y8:=QG q band.xx
 have z0:=Ql q b.kU
 have j9:=ug5 q rfl
 have y3:=Ss q b.n0
 have z8:=O2 q b.n1
 have z2:=Ot q b.n3
 have h9:=eBY q TF
 have S2:=fsP q TF
 have z6:=uwz q prices
 have J3:=uml q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEO (z:=q) (⟨Np q b.hz,⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (Vj q b.p12) (ana q mv.dn mv.tn (w1 mv.dn jR)) (UK q b.p8) (aZP q mv.dn mv.tn (w1 mv.dn jR)) (uz4 q r.r5) y7 j3 L4 J3 j6 (bih q TF) (aZF q TF) (NT q gate.nqFour76) (aba q gate.crossFour68) a19 p7 j0 (aIl q prices) (Lc q gate.crossFour73) a30 y5 w7 y9 w8 z3 z4 (ujP q z1 pos) (ahl q mv.dn mv.tn (w1 mv.dn jR)) y2 H2 y4 y1 (EH q pos) z0 y3 z8 z2 z6
  ·exact hIY (z:=q) (⟨⟨⟨uhS q b.mI,⟨Np q b.hz,a8P q gate.aq6⟩⟩,⟨⟨fIV q gate.aM3,irl q gate.a2c⟩,⟨proofY197 q (by dsimp only[q];linarith only[jR,mv.dn]),proofY441 q jR⟩⟩⟩,(by rcases mv.Ov.sh with q81|q81;left;exact proofY160 q q81;right;exact proofY161 q q81)⟩) (Sm q b.lG) (ana q mv.dn mv.tn (w1 mv.dn jR)) (aPf q (w1 mv.dn jR)) (cq3 q prices) (HA q r.tn) (bFU q gate.aF6) (cs9 q gate.bsj) (u2A q geo.tr.1) (cOH q band) y8 (bdN q prices) (ca9 q prices) (aK4 q band) (aS5 q band) (aK3 q band) (aba q gate.crossFour68) a19 (aIl q prices) (Lc q gate.crossFour73) a30 y5 w7 p4 w8 w9 z3 z4 (ujQ q z1 neg) (ahl q mv.dn mv.tn (w1 mv.dn jR)) y2 H2 y4 p7 j0 y1 z7 z0 y3 z8 z2 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hIZ (z:=q) a19 y5 y9 y6 y7 z3 z4 (ugb q jR) (ujP q z1 pos) y2 w3 y4 w0 y1 z5 z0 z8 z2 z6
  ·exact hI0 (z:=q) a19 y5 y9 y6 y7 w9 z3 z4 (ugb q jR) (ujQ q z1 neg) y2 w3 y4 S3 w0 y1 z7 z0 z8 z2 z6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEP (z:=q) (uoP q b.r1) y3 (aIl q prices) (b9N q prices) (bAj q prices) (bih q TF) (aZF q TF) a30 S8 y5 y9 H0 y6 y7 z3 z4 j6 (ujP q z1 pos) y2 J8 w3 y4 w0 y1 (EH q pos) j3 z5 L4 y8 z0 j9 z8 z2 h9 S2 z6 J3 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lEQ (z:=q) (QY q band.cc) (aW0 q band) (VJ q b.r0) z7 y3 (aIl q prices) (b9N q prices) J8 j9 (bih q TF) (aZF q TF) a30 y5 y9 y6 y7 z3 z4 j6 (ujQ q z1 neg) y2 w3 y4 w0 y1 z5 y8 z0 z8 z2 h9 S2 z6 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have z1:=aeP.1.1
   norm_num at z1
   have j8:=aeP.1.2
   norm_num at j8
   have a17:=aek q failB
   have a30:=amC q fine512
   have S8:=urv q r.r2
   have y5:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have y9:=TC q b.kM
   have G1:=uz4 q r.r5
   have H0:=Vj q b.p12
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have y7:=Sm q b.lG
   have w9:=ueE q r.r6
   have z3:=um4 q jS
   have z4:=unM q mn
   have j6:=edN q j8
   have j2:=uft q boost0
   have L2:=uiY q bound
   have J1:=uid q gm
   have p7:=ufd q r.ha
   have H7:=ug3 q jn
   have D0:=umJ q ln
   have j0:=ufe q r.sn
   have y1:=TM q b.p9
   have z7:=OS q b.lH
   have j3:=VB q b.lH
   have z5:=UK q b.p8
   have L4:=ujf q b.mI
   have y8:=QG q band.xx
   have z0:=Ql q b.kU
   have y3:=Ss q b.n0
   have z8:=O2 q b.n1
   have z2:=Ot q b.n3
   have h9:=eBY q TF
   have S2:=fsP q TF
   have z6:=uwz q prices
   have J3:=uml q geo.tr.1
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lER (z:=q) (avc q failB) (HA q r.tn) (uiE q gn) (af5 q failB) (Tq q r.dn) (bAj q prices) (bih q TF) (aZF q TF) (uge q lm) (anP q bad4) a17 a30 S8 w7 G1 H0 y7 z3 z4 j6 (ujP q z1 pos) j2 L2 J1 p7 H7 D0 j0 y1 (EH q pos) j3 z5 L4 y8 z0 y3 z8 z2 h9 S2 z6 J3
   ·exact lES (z:=q) (⟨avc q failB,proofY187 q (by dsimp only[q];linarith only[neg])⟩) (auL q failB) (az4 q failB) (aiI q bad7) (HA q r.tn) (uiE q gn) (af5 q failB) (bdN q prices) (aK3 q band) w7 (Tq q r.dn) (aIl q prices) (bAj q prices) (bih q TF) (aZF q TF) (uge q lm) (anP q bad4) a17 a30 y5 y9 p4 w8 w9 z3 z4 j6 (ujQ q z1 neg) j2 L2 J1 H7 D0 y1 z7 z5 y8 z0 y3 z8 z2 h9 S2 z6
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have z1:=aeP.1.1
   norm_num at z1
   have j8:=aeP.1.2
   norm_num at j8
   have a17:=aek q failB
   have a20:=ajC q gate.wr72
   have a43:=aAf q fit.aoy
   have y5:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have w9:=ueE q r.r6
   have z3:=um4 q jS
   have z4:=unM q mn
   have j6:=edN q j8
   have S9:=unh q r.bn
   have j2:=uft q boost0
   have y2:=Tq q r.dn
   have w3:=HA q r.tn
   have J2:=ulq q jt
   have y4:=udy q r.un
   have L3:=uiE q gn
   have p7:=ufd q r.ha
   have w0:=RL q band.cap
   have h8:=uge q lm
   have j0:=ufe q r.sn
   have y1:=TM q b.p9
   have z7:=OS q b.lH
   have y8:=QG q band.xx
   have z0:=Ql q b.kU
   have y3:=Ss q b.n0
   have S2:=fsP q TF
   have z6:=uwz q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lET (z:=q) a17 a20 a43 y5 w7 w8 z3 z4 j6 (ujP q z1 pos) (ugM q jR) S9 j2 y2 w3 J2 y4 L3 w0 h8 y1 y8 z0 y3 S2 z6
   ·exact lEU (z:=q) a17 a20 a43 y5 w7 p4 w8 w9 z3 z4 j6 (ujQ q z1 neg) (ugM q jR) j2 y2 J2 y4 L3 p7 w0 h8 j0 y1 z7 y8 z0 y3 S2 z6
theorem mIV {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 1024 d->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 1024 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 1024 d C S74->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 1024 d C->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have z1:=aeP.1.1
 norm_num at z1
 have j8:=aeP.1.2
 norm_num at j8
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a30:=amC q fine512
 have y5:=TZ q b.kJ
 have y9:=TC q b.kM
 have y6:=ueo q b.p11
 have y7:=Sm q b.lG
 have w2:=VJ q b.r0
 have H1:=uiz q b.r3
 have z3:=um4 q jS
 have z4:=unM q mn
 have y2:=Tq q (le_refl 0)
 have w3:=HA q (le_refl 0)
 have z9:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w0:=RL q band.cap
 have y1:=TM q b.p9
 have z7:=OS q b.lH
 have z5:=UK q b.p8
 have H3:=uhS q b.mI
 have y8:=QG q band.xx
 have z0:=Ql q b.kU
 have j9:=ug5 q rfl
 have y3:=Ss q b.n0
 have z8:=O2 q b.n1
 have z2:=Ot q b.n3
 have J9:=dG4 q (by simpa only [q,y0] using prices)
 have h6:=ceE q (by simpa only [q,y0] using prices)
 have L7:=hLp q (by simpa only [q,y0] using TF)
 have H8:=hLw q (by simpa only [q,y0] using TF)
 have G3:=lTH q (by simpa only [q,y0] using TF) rfl
 have p1:=eiF q (by simpa only [q,y0] using prices)
 have h0:=aIl q (by simpa only [q,y0] using prices)
 have z6:=uwz q (by simpa only [q,y0] using prices)
 have S7:=aK4 q band
 have G0:=hKB q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqm (z:=q) a19 y5 y9 y6 y7 z3 z4 (ugS q jR) (ujP q z1 pos) y2 y4 w0 y1 z5 z0 y3 z2 J9 z6
  ·exact uAdY (z:=q) a19 y5 y9 y6 y7 w2 z3 z4 (ugS q jR) (ujQ q z1 neg) y2 y4 w0 y1 z7 z0 y3 z2 J9 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9l (z:=q) (⟨⟨uwd q b.r2,uoP q b.r1⟩,⟨aDH q (by simpa only [q,y0] using prices),⟨z7,Np q b.hz⟩⟩⟩) h6 (usA q geo.tr.2) (aK3 q band) a18 w3 z8 (Vj q b.p12) (ujf q b.mI) (VB q b.lH) y7 S7 (acQ q geo.tr.1) a20 a30 y5 y9 y6 z3 z4 (uf9 q jR) (ujP q z1 pos) y2 z9 y4 y1 (EH q pos) z5 y8 z0 y3 H8 h0
  ·exact k9m (z:=q) (aDH q (by simpa only [q,y0] using prices)) (Np q b.hz) z6 (cei q (by simpa only [q,y0] using TF)) a18 a30 a9 a20 y5 y9 y6 y7 w2 z3 z4 (ec6 q j8 neg) (uf9 q jR) (ujQ q z1 neg) y2 w3 y4 y1 z7 y8 j9 y3 z8 h6 L7 G3 h0 S7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqo (z:=q) (⟨⟨Nb q gate.crossEven73x77,⟨y7,HA q (le_refl 0)⟩⟩,⟨aDH q (by simpa only [q,y0] using prices),⟨w0,z8⟩⟩⟩) a13 a30 (ahs q jR) y5 y9 y6 z3 z4 (ujP q z1 pos) y2 z9 y4 y1 (EH q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact fqp (z:=q) (⟨HA q (le_refl 0),⟨aDH q (by simpa only [q,y0] using prices),z8⟩⟩) (Nb q gate.crossEven73x77) (ejy q band) (aK4 q band) a13 a30 (ahs q jR) y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9n (z:=q) (Sx q gate.short41b) (aDH q (by simpa only [q,y0] using prices)) a9 (Vj q b.p12) y7 (VB q b.lH) (ujf q b.mI) (Np q b.hz) (acQ q geo.tr.1) h0 a18 a30 y5 y9 y6 z3 z4 (ugA q jR) (ujP q z1 pos) y2 w3 y4 y1 (EH q pos) z5 y8 z0 y3 H8 z6
  ·exact k9o (z:=q) (Sx q gate.short41b) (aDH q (by simpa only [q,y0] using prices)) (Np q b.hz) (cei q (by simpa only [q,y0] using TF)) (bdN q (by simpa only [q,y0] using prices)) (bb0 q band) h0 a18 a30 y5 y9 y6 y7 w2 z3 z4 (ugA q jR) (ujQ q z1 neg) y2 w3 y4 y1 z7 y8 z0 y3 H8 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9p (z:=q) (aDH q (by simpa only [q,y0] using prices)) (Vj q b.p12) y7 (VB q b.lH) (ujf q b.mI) (cei q (by simpa only [q,y0] using TF)) (bb0 q band) (acQ q geo.tr.1) p1 (abq q gate.crossRear9) h6 (bdN q (by simpa only [q,y0] using prices)) (aK3 q band) (aar q gate.cross3) w3 z8 (Lc q gate.crossFour73) a13 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugL q jR) y2 y4 y1 (EH q pos) z5 y8 z0 y3 H8 h0 z6
  ·exact k9q (z:=q) (aDH q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) a9 z9 (cei q (by simpa only [q,y0] using TF)) (byc q (by simpa only [q,y0] using prices)) p1 (abq q gate.crossRear9) h6 (bdN q (by simpa only [q,y0] using prices)) (aK3 q band) S7 (aS5 q band) (aar q gate.cross3) w3 z8 (Lc q gate.crossFour73) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugL q jR) y2 y4 y1 z7 y8 z0 y3 H8 h0 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqq (z:=q) (HA q (le_refl 0)) (aDH q (by simpa only [q,y0] using prices)) (RL q band.cap) (O2 q b.n1) (Nb q gate.crossEven73x77) (acQ q geo.tr.1) (aar q gate.cross3) (Vj q b.p12) y7 (VB q b.lH) (ujf q b.mI) (u2A q geo.tr.1) (aK3 q band) S7 a13 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugK q jR) y2 z9 y4 y1 (EH q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact fqr (z:=q) z8 (byc q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugK q jR) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqs (z:=q) (Vj q b.p12) (Sm q b.lG) (VJ q b.r0) (HA q (le_refl 0)) (aDH q (by simpa only [q,y0] using prices)) (OS q b.lH) (VB q b.lH) (ujf q b.mI) (O2 q b.n1) (uqG q geo.tr.1) (aK4 q band) (Nb q gate.crossEven73x77) (bb0 q band) a13 a30 y5 y9 y6 z3 z4 (ugJ q jR) (ujP q z1 pos) y2 z9 y4 y1 (EH q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact fqt (z:=q) z8 (Nb q gate.crossEven73x77) (byc q (by simpa only [q,y0] using prices)) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ugJ q jR) (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8q (z:=q) (⟨⟨⟨Vj q b.p12,⟨y7,VB q b.lH⟩⟩,⟨ujf q b.mI,⟨fIU q gate.apT,payRN1h1024G q (by simpa only [q,y0] using prices)⟩⟩⟩,⟨ejy q band,(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩)⟩⟩) (Sx q gate.short41b) (aDH q (by simpa only [q,y0] using prices)) (Np q b.hz) h0 a18 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugC q jR) y2 w3 y4 y1 (EH q pos) z5 y8 z0 y3 H8 z6
  ·exact k8r (z:=q) (⟨⟨⟨z9,⟨cbG q gate.aBO,payRN1h1024G q (by simpa only [q,y0] using prices)⟩⟩,ejy q band⟩,⟨aK3 q band,aK4 q band⟩⟩) (Sx q gate.short41b) (aDH q (by simpa only [q,y0] using prices)) (Np q b.hz) h0 a18 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugC q jR) y2 w3 y4 y1 z7 y8 z0 y3 H8 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8s (z:=q) w0 z8 a30 a13 y6 y7 w2 z3 z4 (ujP q z1 pos) (ugE q jR) y2 y4 y1 (EH q pos) z7 y8 y3 z2 L7 H8 p1 h0 z6
  ·exact k8t (z:=q) w0 z8 a30 a13 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugE q jR) y2 y4 y1 z7 H3 y8 y3 z2 L7 H8 p1 h0 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDF (z:=q) w3 a30 z8 a19 y5 y9 y6 y7 w2 z3 z4 (ujP q z1 pos) (ugB q jR) y2 y4 y1 z7 y8 y3 z2 h6 L7 h0 z6
  ·exact lDG (z:=q) w3 a30 z8 a19 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugB q jR) y2 y4 y1 z7 H3 y8 y3 z2 h6 L7 h0 z6
 ·by_contra! jR
  have w6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8u (z:=q) y7 (Np q b.hz) h6 (amy q w6) (amz q p3) (NT q gate.nqFour76) z0 a18 a30 (cwz q (by simpa only [q,y0] using spduo)) (w4 q p3 b.n3) H8 a9 a20 y5 y9 y6 z3 z4 (fna q j8 pos) (ujP q z1 pos) (ajp q b.n3 h5) y2 w3 z9 y4 y1 (EH q pos) z5 y8 j9 y3 z8 L7 G3 h0 G0
  ·exact k8v (z:=q) (Np q b.hz) (amy q w6) (amz q p3) (NT q gate.nqFour76) z0 a18 a30 (cwz q (by simpa only [q,y0] using spduo)) (w4 q p3 b.n3) H8 a9 a20 y5 y9 y6 y7 z3 z4 (ec6 q j8 neg) (ujQ q z1 neg) (ajp q b.n3 h5) y2 w3 z9 y4 y1 z5 y8 j9 y3 z8 h6 L7 G3 h0 G0
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8w (z:=q) z0 (ui6 q rfl) w3 a30 a13 y6 y7 z3 z4 (ujP q z1 pos) (ugj q badL) y2 y4 y1 (EH q pos) z5 y8 y3 z2 L7 H8 p1 h0 z6
  ·exact k8x (z:=q) (⟨⟨byc q (by simpa only [q,y0] using prices),aDH q (by simpa only [q,y0] using prices)⟩,⟨ceE q (by simpa only [q,y0] using prices),proofY47 q gate.bhL⟩⟩) z0 z8 (ui6 q rfl) w3 a30 a13 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugj q badL) y2 y4 y1 z7 H3 y8 y3 z2 L7 H8 p1 h0 z6
theorem l3R {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 1024 d->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 1024 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 1024 .psi db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 1024 d C S74->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 1024 d C->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have z1:=aeP.1.1
 norm_num at z1
 have j8:=aeP.1.2
 norm_num at j8
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a30:=amC q fine512
 have y5:=TZ q b.kJ
 have w7:=ue8 q r.r3
 have y9:=TC q b.kM
 have H0:=Vj q b.p12
 have p4:=ud8 q r.r0
 have w8:=uen q r.r4
 have y6:=ueo q b.p11
 have y7:=Sm q b.lG
 have w9:=ueE q r.r6
 have G2:=uk5 q r.r7
 have z3:=um4 q jS
 have z4:=unM q mn
 have Q8:=ury q ri
 have y2:=Tq q r.dn
 have w3:=HA q r.tn
 have H2:=ugu q r.ht
 have y4:=udy q r.un
 have S3:=ujs q r.ixn
 have p7:=ufd q r.ha
 have w0:=RL q band.cap
 have j0:=ufe q r.sn
 have y1:=TM q b.p9
 have z7:=OS q b.lH
 have j3:=VB q b.lH
 have z5:=UK q b.p8
 have y8:=QG q band.xx
 have z0:=Ql q b.kU
 have y3:=Ss q b.n0
 have z8:=O2 q b.n1
 have z2:=Ot q b.n3
 have h6:=ceE q prices
 have L7:=hLp q TF
 have H8:=hLw q TF
 have D2:=hL8 q TF
 have D4:=hLP q prices
 have Q4:=hVJ q TF
 have h0:=aIl q prices
 have z6:=uwz q prices
 have H6:=b9N q prices
 have D8:=uww q geo.tr.2
 have J5:=uws q geo.tr.1
 have L9:=usA q geo.tr.2
 have S6:=ejy q band
 have J6:=u2A q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEV (z:=q) (⟨fIV q gate.aM3,⟨irl q gate.a2c,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (w1 mv.dn jR)) (ca9 q prices) (cq3 q prices) (QG q band.xx) (bdN q prices) (bb0 q band) (uz4 q r.r5) y7 j3 (ujf q b.mI) (acQ q geo.tr.1) (Np q b.hz) (NT q gate.nqFour76) a10 a19 a30 y5 w7 w8 z3 z4 (ujP q z1 pos) (ahl q mv.dn mv.tn (w1 mv.dn jR)) H2 y4 p7 j0 y1 (EH q pos) z0 y3 z8 z2 h0
  ·exact lEW (z:=q) (⟨fIV q gate.aM3,proofY441 q jR⟩) (ana q mv.dn mv.tn (w1 mv.dn jR)) (aPf q (w1 mv.dn jR)) (cq3 q prices) (Np q b.hz) (ceE q prices) (cbG q gate.aBO) (uwz q prices) (aK4 q band) (crO q band) y8 (cei q TF) (ca9 q prices) (Lc q gate.crossFour73) (aK3 q band) a10 a19 a30 y5 w7 p4 w8 w9 z3 z4 (ujQ q z1 neg) (ahl q mv.dn mv.tn (w1 mv.dn jR)) H2 y4 p7 j0 y1 z7 z0 y3 z8 z2 h0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEX (z:=q) a19 y5 y9 y6 y7 z3 z4 (ugb q jR) (ujP q z1 pos) y2 w3 y4 w0 y1 z5 z0 z8 z2 h0
  ·exact lEY (z:=q) a19 y5 y9 y6 y7 w9 z3 z4 (ugb q jR) (ujQ q z1 neg) y2 w3 y4 S3 w0 y1 z7 z0 z8 z2 h0
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEZ (z:=q) (dvS q TF) H0 (VJ q b.r0) (uoP q b.r1) z7 D4 (bAj q prices) (f6C q TF) (aW0 q band) y3 (dEz q TF) h6 Q4 S6 a30 y5 y9 y6 y7 z3 z4 (fna q j8 pos) (ujP q z1 pos) Q8 y2 w3 y4 w0 y1 (EH q pos) j3 z5 y8 z0 z8 z2 L7 H8 D2 h0 z6 H6 J5 L9 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lD0 (z:=q) (byc q prices) (cq3 q prices) (dvS q TF) (a2x q band) (f6C q TF) (cei q TF) S6 (aW0 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(i2u q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(i2v q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(i2w q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(i2x q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(i2y q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(i2z q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(i2A q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (i2B q J75 jf75 jp75)))) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (dEz q TF) (VJ q b.r0) z6 (u3s q boostT) (f5J q TF) (bAj q prices) z5 (uhS q b.mI) S6 (bAe q mv.Ov.sh) (aS5 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl (iUt q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)) | d=>exact(Or.inr (Or.inl (iUu q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75))) | z=>exact(Or.inr (Or.inr (iUv q J75 jf75 jp75)))) a30 y5 y9 H0 y6 y7 w9 G2 z3 z4 (ec6 q j8 neg) (ujQ q z1 neg) y2 w3 y4 S3 w0 y1 z7 j3 y8 z0 y3 z8 z2 h6 L7 H8 D2 D4 Q4 h0 H6 S6 J6 D8 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have z1:=aeP.1.1
   norm_num at z1
   have j8:=aeP.1.2
   norm_num at j8
   have a17:=aek q failB
   have a30:=amC q fine512
   have S8:=urv q r.r2
   have y5:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have G1:=uz4 q r.r5
   have H0:=Vj q b.p12
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have y7:=Sm q b.lG
   have w9:=ueE q r.r6
   have z3:=um4 q jS
   have z4:=unM q mn
   have j2:=uft q boost0
   have y2:=Tq q r.dn
   have L2:=uiY q bound
   have L3:=uiE q gn
   have p7:=ufd q r.ha
   have H7:=ug3 q jn
   have h8:=uge q lm
   have j0:=ufe q r.sn
   have y1:=TM q b.p9
   have z7:=OS q b.lH
   have j3:=VB q b.lH
   have z5:=UK q b.p8
   have L4:=ujf q b.mI
   have y8:=QG q band.xx
   have y3:=Ss q b.n0
   have z2:=Ot q b.n3
   have D2:=hL8 q TF
   have D4:=hLP q prices
   have z6:=uwz q prices
   have H6:=b9N q prices
   have J3:=uml q geo.tr.1
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lD1 (z:=q) (az4 q failB) (ca9 q prices) (avc q failB) (aIl q prices) (bdN q prices) (dvS q TF) (Ql q b.kU) (af5 q failB) (hVJ q TF) (usA q geo.tr.2) (aW0 q band) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (bAj q prices) (dEz q TF) (uid q gm) (O2 q b.n1) (anP q bad4) a17 a30 S8 w7 G1 H0 y7 z3 z4 (fna q j8 pos) (ujP q z1 pos) j2 y2 L2 L3 p7 H7 h8 j0 y1 (EH q pos) j3 z5 L4 y8 y3 z2 D2 D4 z6 H6 J3
   ·exact lD2 (z:=q) (⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,proofI11100_15751_410000000_8600_2814_42500_0_0 q badF⟩) (ca9 q prices) (avc q failB) (aIl q prices) (auL q failB) (az4 q failB) (a2x q band) (umJ q ln) (O2 q b.n1) (cei q TF) (dvS q TF) (af5 q failB) (TC q b.kM) (f5J q TF) (bAj q prices) (uid q gm) (ain q bad6) (dEz q TF) (aS5 q band) (anP q bad4) a17 a30 y5 w7 p4 w8 w9 z3 z4 (ec6 q j8 neg) (ujQ q z1 neg) j2 y2 L2 L3 p7 H7 h8 j0 y1 z7 y8 y3 z2 D2 D4 z6 H6
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have z1:=aeP.1.1
   norm_num at z1
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have y5:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have y9:=TC q b.kM
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have w9:=ueE q r.r6
   have z3:=um4 q jS
   have z4:=unM q mn
   have S9:=unh q r.bn
   have j2:=uft q boost0
   have y2:=Tq q r.dn
   have J2:=ulq q jt
   have y4:=udy q r.un
   have L3:=uiE q gn
   have p7:=ufd q r.ha
   have w0:=RL q band.cap
   have h8:=uge q lm
   have j0:=ufe q r.sn
   have y1:=TM q b.p9
   have z7:=OS q b.lH
   have y8:=QG q band.xx
   have z0:=Ql q b.kU
   have y3:=Ss q b.n0
   have z2:=Ot q b.n3
   have z6:=uwz q prices
   have H6:=b9N q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lD3 (z:=q) a17 a19 y5 w7 y9 w8 z3 z4 (ujP q z1 pos) (ugM q jR) S9 j2 y2 J2 y4 L3 w0 h8 y1 y8 z0 y3 z2 z6 H6
   ·exact hI1 (z:=q) a17 a19 y5 w7 p4 w8 w9 z3 z4 (ujQ q z1 neg) (ugM q jR) j2 y2 J2 y4 L3 p7 w0 h8 j0 y1 z7 y8 z0 y3 z2 z6 H6
theorem mIW {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 1024 d->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 1024 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 1024 d C S74->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 1024 d C->0<=d.total 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have z1:=aeP.1.1
 norm_num at z1
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a30:=amC q fine512
 have y5:=TZ q b.kJ
 have y9:=TC q b.kM
 have y6:=ueo q b.p11
 have y7:=Sm q b.lG
 have w2:=VJ q b.r0
 have H1:=uiz q b.r3
 have z3:=um4 q jS
 have z4:=unM q mn
 have y2:=Tq q (le_refl 0)
 have w3:=HA q (le_refl 0)
 have z9:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w0:=RL q band.cap
 have y1:=TM q b.p9
 have z7:=OS q b.lH
 have z5:=UK q b.p8
 have H3:=uhS q b.mI
 have y8:=QG q band.xx
 have z0:=Ql q b.kU
 have y3:=Ss q b.n0
 have z8:=O2 q b.n1
 have z2:=Ot q b.n3
 have J9:=dG4 q (by simpa only [q,y0] using prices)
 have h6:=ceE q (by simpa only [q,y0] using prices)
 have H5:=hLy q (by simpa only [q,y0] using TF)
 have p1:=eiF q (by simpa only [q,y0] using prices)
 have z6:=uwz q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqm (z:=q) a19 y5 y9 y6 y7 z3 z4 (ugS q jR) (ujP q z1 pos) y2 y4 w0 y1 z5 z0 y3 z2 J9 z6
  ·exact uAdY (z:=q) a19 y5 y9 y6 y7 w2 z3 z4 (ugS q jR) (ujQ q z1 neg) y2 y4 w0 y1 z7 z0 y3 z2 J9 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k8y (z:=q) (uiz q b.r3) (HA q (le_refl 0)) (aDH q (by simpa only [q,y0] using prices)) (RL q band.cap) (Np q b.hz) a18 (Vj q b.p12) y7 (VB q b.lH) (ujf q b.mI) z8 (aIl q (by simpa only [q,y0] using prices)) (bdN q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (aK3 q band) (aK4 q band) a20 a30 y5 y9 y6 z3 z4 (uf9 q jR) (ujP q z1 pos) y2 z9 y4 y1 (EH q pos) z5 y8 z0 y3 H5 z6
  ·exact k8z (z:=q) (aDH q (by simpa only [q,y0] using prices)) (Np q b.hz) (NT q gate.nqFour76) (fB3 q TF) a18 w3 (bdN q (by simpa only [q,y0] using prices)) z8 (aIl q (by simpa only [q,y0] using prices)) (aW0 q band) a20 a30 y5 y9 y6 y7 w2 z3 z4 (uf9 q jR) (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 H5 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqo (z:=q) (⟨⟨Nb q gate.crossEven73x77,⟨y7,HA q (le_refl 0)⟩⟩,⟨aDH q (by simpa only [q,y0] using prices),⟨w0,z8⟩⟩⟩) a13 a30 (ahs q jR) y5 y9 y6 z3 z4 (ujP q z1 pos) y2 z9 y4 y1 (EH q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact fqp (z:=q) (⟨HA q (le_refl 0),⟨aDH q (by simpa only [q,y0] using prices),z8⟩⟩) (Nb q gate.crossEven73x77) (ejy q band) (aK4 q band) a13 a30 (ahs q jR) y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9B (z:=q) (Sx q gate.short41b) (aDH q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) (Vj q b.p12) y7 (VB q b.lH) (ujf q b.mI) (Np q b.hz) (acQ q geo.tr.1) a18 a30 y5 y9 y6 z3 z4 (ugA q jR) (ujP q z1 pos) y2 w3 y4 y1 (EH q pos) z5 y8 z0 y3 H5 z6
  ·exact k9C (z:=q) (Sx q gate.short41b) (aDH q (by simpa only [q,y0] using prices)) (Np q b.hz) (bdN q (by simpa only [q,y0] using prices)) (bb0 q band) a18 a30 y5 y9 y6 y7 w2 z3 z4 (ugA q jR) (ujQ q z1 neg) y2 w3 y4 y1 z7 y8 z0 y3 H5 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9D (z:=q) (aDH q (by simpa only [q,y0] using prices)) (dG4 q (by simpa only [q,y0] using prices)) (Vj q b.p12) y7 (VB q b.lH) (ujf q b.mI) p1 (bdN q (by simpa only [q,y0] using prices)) (bb0 q band) (acQ q geo.tr.1) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (aar q gate.cross3) (Lc q gate.crossFour73) a13 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugL q jR) y2 z9 y4 y1 (EH q pos) z5 y8 z0 y3 H5 z6
  ·exact k9E (z:=q) (aDH q (by simpa only [q,y0] using prices)) p1 (fB3 q (by simpa only [q,y0] using TF)) (bb0 q band) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (aar q gate.cross3) w3 (aIl q (by simpa only [q,y0] using prices)) (bdN q (by simpa only [q,y0] using prices)) (aK3 q band) (aK4 q band) (aS5 q band) (Lc q gate.crossFour73) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugL q jR) y2 z9 y4 y1 z7 y8 z0 y3 H5 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqq (z:=q) (HA q (le_refl 0)) (aDH q (by simpa only [q,y0] using prices)) (RL q band.cap) (O2 q b.n1) (Nb q gate.crossEven73x77) (acQ q geo.tr.1) (aar q gate.cross3) (Vj q b.p12) y7 (VB q b.lH) (ujf q b.mI) (u2A q geo.tr.1) (aK3 q band) (aK4 q band) a13 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugK q jR) y2 z9 y4 y1 (EH q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact fqr (z:=q) z8 (byc q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugK q jR) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqs (z:=q) (Vj q b.p12) (Sm q b.lG) (VJ q b.r0) (HA q (le_refl 0)) (aDH q (by simpa only [q,y0] using prices)) (OS q b.lH) (VB q b.lH) (ujf q b.mI) (O2 q b.n1) (uqG q geo.tr.1) (aK4 q band) (Nb q gate.crossEven73x77) (bb0 q band) a13 a30 y5 y9 y6 z3 z4 (ugJ q jR) (ujP q z1 pos) y2 z9 y4 y1 (EH q pos) z5 y8 z0 y3 z2 p1 z6
  ·exact fqt (z:=q) z8 (Nb q gate.crossEven73x77) (byc q (by simpa only [q,y0] using prices)) a13 a30 y5 y9 y6 y7 w2 z3 z4 (ugJ q jR) (ujQ q z1 neg) y2 z9 y4 y1 z7 y8 z0 y3 z2 p1 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9F (z:=q) (⟨⟨⟨Vj q b.p12,⟨y7,VB q b.lH⟩⟩,⟨ujf q b.mI,⟨fIU q gate.apT,payRN1h1024G q (by simpa only [q,y0] using prices)⟩⟩⟩,⟨ejy q band,(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩)⟩⟩) (Sx q gate.short41b) (aDH q (by simpa only [q,y0] using prices)) (Np q b.hz) a20 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ugC q jR) y2 w3 y4 y1 (EH q pos) z5 y8 z0 y3 H5 z6
  ·exact k9G (z:=q) (⟨⟨⟨⟨⟨Vj q b.p12,⟨z9,VB q b.lH⟩⟩,⟨⟨z5,H3⟩,⟨cbG q gate.aBO,payRN1h1024G q (by simpa only [q,y0] using prices)⟩⟩⟩,ejy q band⟩,⟨aK3 q band,aK4 q band⟩⟩,⟨⟨cOH q band,aS5 q band⟩,⟨(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩),⟨(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩),(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81)⟩⟩⟩⟩) (Sx q gate.short41b) (aDH q (by simpa only [q,y0] using prices)) (Np q b.hz) a18 a20 a30 y5 y9 y6 y7 w2 z3 z4 (ujQ q z1 neg) (ugC q jR) y2 w3 y4 y1 z7 y8 z0 y3 H5 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9H (z:=q) (abq q gate.crossRear9) (aDH q (by simpa only [q,y0] using prices)) (O2 q b.n1) (eiF q (by simpa only [q,y0] using prices)) (aIl q (by simpa only [q,y0] using prices)) a13 a30 y6 y7 w2 z3 z4 (ujP q z1 pos) (ugE q jR) y2 z9 y4 w0 y1 (EH q pos) z7 y8 y3 z2 H5 z6
  ·exact k9I (z:=q) (Lc q gate.crossFour73) (byc q (by simpa only [q,y0] using prices)) (aDH q (by simpa only [q,y0] using prices)) (O2 q b.n1) (ceE q (by simpa only [q,y0] using prices)) (aIl q (by simpa only [q,y0] using prices)) a13 a30 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugE q jR) y2 z9 y4 w0 y1 z7 H3 y8 y3 z2 H5 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hIU (z:=q) a19 a30 y5 y9 y6 y7 w2 z3 z4 (ujP q z1 pos) (ugB q jR) y2 y4 y1 z7 y3 z8 z2 h6 z6
  ·exact hIV (z:=q) a19 a30 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugB q jR) y2 y4 y1 z7 H3 y3 z8 z2 h6 z6
 ·by_contra! jR
  have w6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9J (z:=q) h6 (amy q w6) (amz q p3) (bdN q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (Vj q b.p12) (ujf q b.mI) (VB q b.lH) y7 (acQ q geo.tr.1) (amY q b.n3 w6) a18 z0 (aIl q (by simpa only [q,y0] using prices)) (cwz q (by simpa only [q,y0] using spduo)) a20 a30 y5 y9 y6 z3 z4 (ujP q z1 pos) (ajp q b.n3 h5) y2 z9 y4 y1 (EH q pos) z5 y8 y3 z8 H5 z6
  ·exact k9K (z:=q) (amy q w6) (amz q p3) h6 (amY q b.n3 w6) a18 z0 (aIl q (by simpa only [q,y0] using prices)) (cwz q (by simpa only [q,y0] using spduo)) a20 a30 y5 y9 y6 y7 z3 z4 (ujQ q z1 neg) (ajp q b.n3 h5) y2 z9 y4 y1 z5 y8 y3 z8 H5 z6
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k9L (z:=q) (abq q gate.crossRear9) (aDH q (by simpa only [q,y0] using prices)) (O2 q b.n1) (ceE q (by simpa only [q,y0] using prices)) (aIl q (by simpa only [q,y0] using prices)) a13 a30 y5 y9 y7 z3 z4 (ujP q z1 pos) (ugj q badL) y2 z9 y4 y1 (EH q pos) y8 z0 y3 z2 H5 z6
  ·exact k9M (z:=q) (⟨⟨byc q (by simpa only [q,y0] using prices),aDH q (by simpa only [q,y0] using prices)⟩,⟨ceE q (by simpa only [q,y0] using prices),⟨aIl q (by simpa only [q,y0] using prices),proofY47 q gate.bhL⟩⟩⟩) z8 p1 (Nb q gate.crossEven73x77) a13 a30 y6 y7 w2 H1 z3 z4 (ujQ q z1 neg) (ugj q badL) y2 z9 y4 y1 z7 H3 y8 z0 y3 z2 H5 z6
theorem l3S {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 1024 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 1024 d->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 1024 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 1024 .skip db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 1024 d C S74->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 1024 d C->0<=d.total 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have z1:=aeP.1.1
 norm_num at z1
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a30:=amC q fine512
 have y5:=TZ q b.kJ
 have w7:=ue8 q r.r3
 have y9:=TC q b.kM
 have H0:=Vj q b.p12
 have p4:=ud8 q r.r0
 have w8:=uen q r.r4
 have y6:=ueo q b.p11
 have y7:=Sm q b.lG
 have w9:=ueE q r.r6
 have G2:=uk5 q r.r7
 have z3:=um4 q jS
 have z4:=unM q mn
 have y2:=Tq q r.dn
 have w3:=HA q r.tn
 have H2:=ugu q r.ht
 have y4:=udy q r.un
 have S3:=ujs q r.ixn
 have p7:=ufd q r.ha
 have w0:=RL q band.cap
 have j0:=ufe q r.sn
 have y1:=TM q b.p9
 have z7:=OS q b.lH
 have j3:=VB q b.lH
 have z5:=UK q b.p8
 have y8:=QG q band.xx
 have z0:=Ql q b.kU
 have y3:=Ss q b.n0
 have z8:=O2 q b.n1
 have z2:=Ot q b.n3
 have H5:=hLy q TF
 have D5:=hMW q TF
 have z6:=uwz q prices
 have H6:=b9N q prices
 have D8:=uww q geo.tr.2
 have G6:=cpC q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lD4 (z:=q) (⟨⟨Np q b.hz,fIV q gate.aM3⟩,⟨irl q gate.a2c,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (w1 mv.dn jR)) (ca9 q prices) (cq3 q prices) (bdN q prices) (bb0 q band) (uz4 q r.r5) y7 j3 (ujf q b.mI) (acQ q geo.tr.1) y8 H5 (NT q gate.nqFour76) (aba q gate.crossFour68) a19 p7 j0 (aIl q prices) (Lc q gate.crossFour73) a30 y5 w7 p4 w8 z3 z4 (ujP q z1 pos) (ahl q mv.dn mv.tn (w1 mv.dn jR)) y2 H2 y4 y1 (EH q pos) z5 z0 y3 z8 z2 z6
  ·exact hIY (z:=q) (⟨⟨⟨uhS q b.mI,⟨Np q b.hz,a8P q gate.aq6⟩⟩,⟨⟨fIV q gate.aM3,irl q gate.a2c⟩,⟨proofY197 q (by dsimp only[q];linarith only[jR,mv.dn]),proofY441 q jR⟩⟩⟩,(by rcases mv.Ov.sh with q81|q81;left;exact proofY160 q q81;right;exact proofY161 q q81)⟩) (Sm q b.lG) (ana q mv.dn mv.tn (w1 mv.dn jR)) (aPf q (w1 mv.dn jR)) (cq3 q prices) (HA q r.tn) (bFU q gate.aF6) (cs9 q gate.bsj) (u2A q geo.tr.1) (cOH q band) y8 (bdN q prices) (ca9 q prices) (aK4 q band) (aS5 q band) (aK3 q band) (aba q gate.crossFour68) a19 (aIl q prices) (Lc q gate.crossFour73) a30 y5 w7 p4 w8 w9 z3 z4 (ujQ q z1 neg) (ahl q mv.dn mv.tn (w1 mv.dn jR)) y2 H2 y4 p7 j0 y1 z7 z0 y3 z8 z2 z6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hIZ (z:=q) a19 y5 y9 y6 y7 z3 z4 (ugb q jR) (ujP q z1 pos) y2 w3 y4 w0 y1 z5 z0 z8 z2 z6
  ·exact hI0 (z:=q) a19 y5 y9 y6 y7 w9 z3 z4 (ugb q jR) (ujQ q z1 neg) y2 w3 y4 S3 w0 y1 z7 z0 z8 z2 z6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lD5 (z:=q) (Np q b.hz) (Sx q gate.short41b) (ugu q r.ht) (aDH q prices) (bAj q prices) (aIl q prices) (urv q r.r2) H0 y7 j3 (ujf q b.mI) (acQ q geo.tr.1) y3 z2 (u3s q boostT) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1u q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1u q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (dEB q J75 jf75 jp75))) a30 y5 y9 y6 z3 z4 (ujP q z1 pos) y2 w3 y4 y1 (EH q pos) z5 y8 z0 z8 H5 D5 z6 H6 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lD6 (z:=q) (ugu q r.ht) (aDH q prices) (aIl q prices) (bAj q prices) (VJ q b.r0) y3 z2 z5 (u3s q boostT) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1u q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1u q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (dEB q J75 jf75 jp75))) a30 y5 y9 H0 y6 y7 w9 G2 z3 z4 (ujQ q z1 neg) y2 w3 y4 S3 w0 y1 z7 j3 y8 z0 z8 H5 D5 z6 H6 G6 D8 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have z1:=aeP.1.1
   norm_num at z1
   have a17:=aek q failB
   have a30:=amC q fine512
   have y5:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have y9:=TC q b.kM
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have w9:=ueE q r.r6
   have z3:=um4 q jS
   have z4:=unM q mn
   have j2:=uft q boost0
   have y2:=Tq q r.dn
   have L2:=uiY q bound
   have J1:=uid q gm
   have H7:=ug3 q jn
   have h8:=uge q lm
   have y1:=TM q b.p9
   have z7:=OS q b.lH
   have z5:=UK q b.p8
   have y8:=QG q band.xx
   have z0:=Ql q b.kU
   have y3:=Ss q b.n0
   have z2:=Ot q b.n3
   have D5:=hMW q TF
   have z6:=uwz q prices
   have H6:=b9N q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lD7 (z:=q) (⟨⟨⟨am8 q failB,ugu q r.ht⟩,⟨aDH q prices,aHe q failB⟩⟩,cOH q band⟩) (aSR q failB) (aM0 q failB) (urv q r.r2) (uz4 q r.r5) (Vj q b.p12) (Sm q b.lG) (u3s q boostT) (HA q r.tn) (uiE q gn) (ufd q r.ha) (ufe q r.sn) (VB q b.lH) (ujf q b.mI) (ap8 q bad8) (acQ q geo.tr.1) (aiI q bad7) (umJ q ln) (af5 q failB) (O2 q b.n1) (aIl q prices) (aiR q bad3) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1u q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1u q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (dEB q J75 jf75 jp75))) w8 (anP q bad4) (bAj q prices) (aS5 q band) (ain q bad6) a17 a30 y5 w7 y9 p4 z3 z4 (ujP q z1 pos) j2 y2 L2 J1 H7 h8 y1 (EH q pos) z5 y8 z0 y3 z2 D5 z6 H6
   ·exact lD8 (z:=q) (⟨⟨⟨⟨⟨uz4 q r.r5,aiR q bad3⟩,⟨uiE q gn,VB q b.lH⟩⟩,⟨⟨ujf q b.mI,ap8 q bad8⟩,⟨aMZ q failB,aHf q failB⟩⟩⟩,cOH q band⟩,⟨crO q band,(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩)⟩⟩) (am8 q failB) (aHe q failB) (HA q r.tn) (af5 q failB) (O2 q b.n1) (aIl q prices) (ufd q r.ha) (ufe q r.sn) (aiI q bad7) (QY q band.cc) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1u q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1u q Pr (by dsimp only [q];linarith only[tc75]) tp75)) | z=>exact(Or.inr (dEB q J75 jf75 jp75))) (anP q bad4) (bAj q prices) (aS5 q band) (ain q bad6) a17 a30 y5 w7 y9 p4 w8 w9 z3 z4 (ujQ q z1 neg) j2 y2 L2 J1 H7 h8 y1 z7 y8 z0 y3 z2 D5 z6 H6
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have z1:=aeP.1.1
   norm_num at z1
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have y5:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have p4:=ud8 q r.r0
   have w8:=uen q r.r4
   have w9:=ueE q r.r6
   have z3:=um4 q jS
   have z4:=unM q mn
   have S9:=unh q r.bn
   have j2:=uft q boost0
   have y2:=Tq q r.dn
   have J2:=ulq q jt
   have y4:=udy q r.un
   have L3:=uiE q gn
   have p7:=ufd q r.ha
   have w0:=RL q band.cap
   have h8:=uge q lm
   have j0:=ufe q r.sn
   have y1:=TM q b.p9
   have z7:=OS q b.lH
   have z5:=UK q b.p8
   have y8:=QG q band.xx
   have z0:=Ql q b.kU
   have y3:=Ss q b.n0
   have z2:=Ot q b.n3
   have z6:=uwz q prices
   have H6:=b9N q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lD9 (z:=q) a17 a19 y5 w7 p4 w8 z3 z4 (ujP q z1 pos) (ugM q jR) S9 j2 y2 J2 y4 L3 w0 h8 y1 z5 y8 z0 y3 z2 z6 H6
   ·exact hI1 (z:=q) a17 a19 y5 w7 p4 w8 w9 z3 z4 (ujQ q z1 neg) (ugM q jR) j2 y2 J2 y4 L3 p7 w0 h8 j0 y1 z7 y8 z0 y3 z2 z6 H6
end ProximityPrize.SubmissionBinaryLower.ucl
