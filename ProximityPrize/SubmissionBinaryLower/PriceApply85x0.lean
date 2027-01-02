import ProximityPrize.SubmissionBinaryLower.Pay81
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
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
private theorem w0 {x t a i:ℚ} (h:0<=x) (g:1640000<139*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 2200000
private theorem w4 (q:iW) (h:q.x1+3*(q.x4+q.x5)<=348200):akG q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem H6 (q:iW) (h:q.x4+q.x5<=20272):aE8 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem w5 (q:iW) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):alM q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:jA) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem mHs {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have y6:=TZ q b.kJ
 have y9:=TC q b.kM
 have y7:=ueo q b.p11
 have y8:=Sm q b.lG
 have w6:=VJ q b.r0
 have j4:=uiz q b.r3
 have p3:=um4 q jS
 have j2:=unM q mn
 have X1:=u1h q b.cor
 have z4:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have z6:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have y1:=um6 q kO
 have y2:=TM q b.p9
 have z8:=OS q b.lH
 have z1:=UK q b.p8
 have p7:=uhS q b.mI
 have z2:=Ql q b.kU
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z5:=Ot q b.n3
 have H1:=eBU q (by simpa only [q,y0] using prices)
 have j3:=eeY q (by simpa only [q,y0] using prices)
 have K4:=lTD q (by simpa only [q,y0] using prices) rfl
 have D4:=lTQ q (by simpa only [q,y0] using prices) rfl
 have L8:=hMA q (by simpa only [q,y0] using prices)
 have S5:=hVQ q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  exact lJQ (z:=q) (bFc q (by simpa only [q,y0] using prices)) (cOz q (by simpa only [q,mul_zero,add_zero] using prices)) (a9h q (by simpa only [q,y0] using prices)) (a2x q band) (afA q gate.cross15) z4 (Np q b.hz) (aK3 q band) (cwM q (by simpa only [q,y0] using prices)) (bAm q (by simpa only [q,y0] using prices)) a19 y6 y9 y7 y8 p3 j2 (ugS q jR) y3 z6 y5 y1 y2 z1 z2 z5 H1 j3 L8
 ·by_contra! jR
  exact lJR (z:=q) (bN0 q (by simpa only [q,y0] using prices)) (Np q b.hz) (adB q gate.short63) (bAm q (by simpa only [q,y0] using prices)) a20 L8 (aW0 q band) j3 (ds4 q (by simpa only [q,y0] using prices)) (a9h q (by simpa only [q,y0] using prices)) a9 y6 y9 y7 y8 p3 j2 (uf9 q jR) y3 z6 y5 y1 y2 z1 z2 w2 y4 z3 H1 K4 D4
 ·by_contra! jR
  exact lJS (z:=q) (Nb q gate.crossEven73x77) (bFc q (by simpa only [q,y0] using prices)) (unM q mn) (bN0 q (by simpa only [q,y0] using prices)) (Ql q b.kU) (O2 q b.n1) (a9h q (by simpa only [q,y0] using prices)) a12 a13 (ahs q jR) y6 y9 y7 y8 p3 z4 y3 z6 y5 y1 y2 z1 y4 z5 H1 j3 S5
 ·by_contra! jR
  exact lJT (z:=q) (bFc q prices) (NT q gate.nqFour76) z4 (Np q b.hz) (ad7 q gate.cross22) (fF2 q (by simpa only [q,y0] using prices)) (adB q gate.short63) y4 z3 (bAm q (by simpa only [q,y0] using prices)) (a9h q (by simpa only [q,y0] using prices)) (aW0 q band) (ds4 q (by simpa only [q,y0] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a9 a20 y6 y9 y7 y8 p3 j2 (ugA q jR) y3 z6 y5 y1 y2 z1 z2 w2 H1 j3 D4 L8
 ·by_contra! jR
  exact lJU (z:=q) (bN0 q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) z4 (bAm q (by simpa only [q,y0] using prices)) (aK3 q band) (a9h q (by simpa only [q,y0] using prices)) a12 (by change ((-1048576)+(1024*q.joint+((-1)*q.x18+q.x19)))<=0;dsimp only [q];linarith only [band.fine512 (by decide)]) (Lc q gate.crossFour73) a13 y6 y9 y7 y8 p3 j2 (ugL q jR) y3 z6 y5 y1 y2 z1 z2 y4 z3 H1 j3
 ·by_contra! jR
  exact lJV (z:=q) (bN0 q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) z5 (a9h q (by simpa only [q,y0] using prices)) (bAm q (by simpa only [q,y0] using prices)) (bFc q (by simpa only [q,y0] using prices)) (aK4 q band) (a2x q band) (aZw q gate.crossEven75x77) (cOH q band) (cwM q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a13 y6 y9 y7 y8 p3 (ugK q jR) z4 y3 z6 y5 y1 y2 z1 z2 y4 z3 j3 L8 S5
 ·by_contra! jR
  exact lJW (z:=q) (bN0 q (by simpa only [q,y0] using prices)) (a9h q (by simpa only [q,y0] using prices)) j2 z4 (bFc q (by simpa only [q,y0] using prices)) (cOz q (by simpa only [q,y0] using prices)) (a2x q band) (cOH q band) (Nb q gate.crossEven73x77) (bAm q (by simpa only [q,y0] using prices)) (cwM q (by simpa only [q,y0] using prices)) a12 y6 y9 y7 y8 p3 (ugJ q jR) y3 z6 y5 y1 y2 z1 z2 y4 z5 H1 j3 L8 S5
 ·by_contra! jR
  exact lJX (z:=q) (⟨⟨Np q b.hz,a9h q (by simpa only [q,y0] using prices)⟩,⟨fIU q gate.apT,payVZ8127 q (by simpa only [q,y0] using prices)⟩⟩) (adB q gate.short63) z4 (bFc q (by simpa only [q,y0] using prices)) (cOz q (by simpa only [q,y0] using prices)) (a2x q band) (bAm q (by simpa only [q,y0] using prices)) (aW0 q band) a19 a20 y6 y9 y7 y8 p3 j2 (ugC q jR) y3 z6 y5 y1 y2 z1 z2 y4 H1 j3
 ·by_contra! jR
  exact lJY (z:=q) (Nb q gate.crossEven73x77) (bFc q (by simpa only [q,y0] using prices)) (bN0 q (by simpa only [q,y0] using prices)) (Ot q b.n3) (a9h q (by simpa only [q,y0] using prices)) a13 y7 y8 w6 j4 p3 j2 X1 (ugE q jR) y3 z6 y5 y1 y2 z8 p7 y4 z3 H1 j3 S5
 ·by_contra! jR
  exact lDa (z:=q) (TZ q b.kJ) (TC q b.kM) (bFc q (by simpa only [q,y0] using prices)) (a9h q (by simpa only [q,y0] using prices)) a19 (cwM q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) z3 (ds4 q (by simpa only [q,y0] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a12 a13 y7 y8 w6 j4 p3 j2 (ugB q jR) y3 z6 y5 y1 y2 z8 p7 w2 y4 z5 H1 j3 D4
 ·by_contra! jR
  have w8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact lJZ (z:=q) (bFc q (by simpa only [q,y0] using prices)) (ajC q gate.wr72) z4 (Np q b.hz) (amy q w8) (amz q p5) (NT q gate.nqFour76) (fF2 q (by simpa only [q,mul_zero,add_zero] using prices)) (a9h q (by simpa only [q,y0] using prices)) (bAm q (by simpa only [q,y0] using prices)) (adB q gate.short63) (ds4 q (by simpa only [q,y0] using prices)) (w5 q p5 b.n3) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (i16 q (by simpa only [q,y0] using spprices)) a9 y6 y9 y7 y8 p3 j2 (ajp q b.n3 h0) y3 z6 y5 y1 y2 z1 z2 w2 y4 z3 H1 K4 D4
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact lJ0 (z:=q) (abq q gate.crossRear9) (bFc q (by simpa only [q,y0] using prices)) (bN0 q (by simpa only [q,y0] using prices)) (a9h q (by simpa only [q,y0] using prices)) a13 y7 y8 w6 j4 p3 j2 (ugj q badL) y3 z6 y5 y1 y2 z8 p7 y4 z3 z5 H1 j3 S5
theorem l3o {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a19:=Sx q gate.short41b
 have a30:=amC q fine512
 have a43:=aAf q fit.aoy
 have a46:=bHF q fit.high
 have y6:=TZ q b.kJ
 have w7:=ue8 q r.r3
 have y9:=TC q b.kM
 have w3:=ud8 q r.r0
 have w9:=uen q r.r4
 have y7:=ueo q b.p11
 have y8:=Sm q b.lG
 have p0:=ueE q r.r6
 have p3:=um4 q jS
 have j2:=unM q mn
 have y3:=Tq q r.dn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have j6:=ufd q r.ha
 have j7:=ufe q r.sn
 have y1:=um6 q kO
 have y2:=TM q b.p9
 have z8:=OS q b.lH
 have z1:=UK q b.p8
 have z7:=QG q band.xx
 have z2:=Ql q b.kU
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have H1:=eBU q prices
 have j3:=eeY q prices
 have X4:=ds4 q prices
 have Q1:=hL3 q prices
 have S3:=frv q prices
 have D5:=hMf q prices
 have L8:=hMA q prices
 have S7:=fso q prices
 constructor
 ·by_contra! jR
  exact jlY (z:=q) (⟨Np q b.hz,⟨irl q gate.a2c,proofY441 q jR⟩⟩) (dul q prices) (ana q mv.dn mv.tn (w0 mv.dn jR)) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (HA q mv.tn) (eBU q prices) (fIV q gate.aM3) (aZP q mv.dn mv.tn (w0 mv.dn jR)) (igy q spprices) (NT q gate.nqFour76) (ifS q prices) (Lc q gate.crossFour73) (Ot q b.n3) (cwM q prices) (bAm q prices) (a9h q prices) (aba q gate.crossFour68) a19 j3 (f5K q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (aS5 q band) a9 a46 y6 w7 w3 w9 p0 p3 j2 (ahl q mv.dn mv.tn (w0 mv.dn jR)) h8 y5 j6 j7 y1 y2 z8 z2 y4 z3 X4 D5
 ·by_contra! jR
  exact jlZ (z:=q) (dul q prices) (HA q mv.tn) (Ot q b.n3) (a9h q prices) a8 a19 a30 a43 y6 y9 y7 y8 p3 j2 (ugb q jR) y3 y5 y1 y2 z1 z2 z3 D5 L8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact jl0 (z:=q) (enx q prices) (Sx q gate.short41b) (dul q prices) (cOz q prices) (ugu q r.ht) (bN0 q prices) (bAm q prices) (ezP q prices) (Vj q b.p12) (VB q b.lH) (ujf q b.mI) (f6d q prices) (VJ q b.r0) z8 (cwM q prices) (acQ q geo.tr.1) y8 (Ot q b.n3) (hVQ q prices) (f5K q prices) (ui6 q ht) (HA q mv.tn) (a9h q prices) (aS5 q band) a30 y6 y9 y7 p3 j2 y3 y5 y1 y2 z1 z7 z2 y4 z3 H1 j3 Q1 S3 L8 S7 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have a17:=aek q failB
   have a30:=amC q fine512
   have y6:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have y9:=TC q b.kM
   have h7:=Vj q b.p12
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p0:=ueE q r.r6
   have p3:=um4 q jS
   have j2:=unM q mn
   have j5:=uft q boost0
   have L1:=uiY q bound
   have L2:=uid q gm
   have h9:=ug3 q jn
   have G6:=umJ q ln
   have y1:=um6 q kO
   have y2:=TM q b.p9
   have z8:=OS q b.lH
   have H7:=VB q b.lH
   have z1:=UK q b.p8
   have H0:=ujf q b.mI
   have z7:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have z5:=Ot q b.n3
   have j3:=eeY q prices
   have Q1:=hL3 q prices
   have S3:=frv q prices
   have S7:=fso q prices
   have H8:=uml q geo.tr.1
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact jl1 (z:=q) (Lc q gate.crossFour73) (az4 q failB) (dul q prices) (bN0 q prices) (avc q failB) (enx q prices) (aiR q bad3) (af5 q failB) (O2 q b.n1) (i2l q prices) (bAm q prices) (f6d q prices) (ezP q prices) (Tq q r.dn) (uge q lm) (uiE q gn) (ain q bad6) (aiI q bad7) (a9h q prices) (ufd q r.ha) (ufe q r.sn) (aS5 q band) (anP q bad4) a17 a30 y6 w7 y9 h7 w3 w9 p0 p3 j2 j5 L1 L2 h9 G6 y1 y2 z8 H7 z1 H0 z7 z2 y4 z5 j3 Q1 S3 S7 H8
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a10:=aba q gate.crossFour68
   have a43:=aAf q fit.aoy
   have y6:=TZ q b.kJ
   have y9:=TC q b.kM
   have w3:=ud8 q r.r0
   have y7:=ueo q b.p11
   have y8:=Sm q b.lG
   have p3:=um4 q jS
   have j2:=unM q mn
   have y3:=Tq q r.dn
   have h8:=ugu q r.ht
   have y5:=udy q r.un
   have h9:=ug3 q jn
   have y1:=um6 q kO
   have y2:=TM q b.p9
   have z1:=UK q b.p8
   have z7:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have j3:=eeY q prices
   have S3:=frv q prices
   have D5:=hMf q prices
   have S7:=fso q prices
   by_contra! jR
   exact jl2 (z:=q) (enx q prices) (cOz q prices) (a9h q prices) (ue8 q r.r3) (uen q r.r4) (ueE q r.r6) (uft q boost0) (OS q b.lH) (Ot q b.n3) (w4 q fit.range) (uge q lm) (uiE q gn) (aek q failB) (ezP q prices) a10 a43 y6 y9 w3 y7 y8 p3 j2 (ugM q jR) y3 h8 y5 h9 y1 y2 z1 z7 z2 y4 j3 S3 D5 S7
theorem jcv {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have j1:=band.aao (by decide)
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a28:=awn q j1
 have y6:=TZ q b.kJ
 have y9:=TC q b.kM
 have h7:=Vj q b.p12
 have y7:=ueo q b.p11
 have y8:=Sm q b.lG
 have w6:=VJ q b.r0
 have J8:=uoP q b.r1
 have j4:=uiz q b.r3
 have p1:=umS q jS
 have J0:=uoQ q mn
 have z4:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have w1:=HA q (le_refl 0)
 have z6:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z9:=RL q band.cap
 have y1:=um6 q kO
 have y2:=TM q b.p9
 have z8:=OS q b.lH
 have H7:=VB q b.lH
 have z1:=UK q b.p8
 have H0:=ujf q b.mI
 have p7:=uhS q b.mI
 have z7:=QG q band.xx
 have z2:=Ql q b.kU
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z5:=Ot q b.n3
 have j0:=cY3 q (by simpa only [q,y0] using prices)
 have H2:=eBI q (by simpa only [q,y0] using prices)
 have H4:=eBJ q (by simpa only [q,y0] using prices)
 have L4:=dG7 q (by simpa only [q,y0] using prices)
 have X5:=lUm q (by simpa only [q,y0] using spprices) rfl
 have S4:=lVw q (by simpa only [q,y0] using prices)
 have C8:=uww q geo.tr.2
 have J4:=u2A q geo.tr.1
 have D9:=lQx q band
 have Q9:=aWq q band
 have L5:=a78 q band
 have J6:=b97 q band
 have K0:=hKz q band
 have G0:=lQy q band
 have K1:=hKA q band
 constructor
 ·by_contra! jR
  exact lI1 (z:=q) a19 a28 y6 y9 y7 y8 p1 (ugS q jR) z4 y3 w1 y5 z9 y1 y2 z1 y4 z5 j0
 ·by_contra! jR
  exact lI2 (z:=q) (Np q b.hz) (cbe q (by simpa only [q,y0] using prices)) (cac q band) a18 J6 (bP4 q band) (aII q band) a20 a28 y6 y9 h7 y7 y8 w6 J8 p1 J0 (uf9 q jR) z4 y3 w1 z6 y5 y1 y2 z8 H7 z1 H0 z2 y4 z3 j0 H2 H4 L4 D9 Q9 L5 J6 J4 C8
 ·by_contra! jR
  exact lI3 (z:=q) (Nb q gate.crossEven73x77) (VJ q b.r0) (HA q (le_refl 0)) (OS q b.lH) (Ql q b.kU) (O2 q b.n1) (crz q (by simpa only [q,y0] using prices)) a13 a28 (ahs q jR) y6 y9 y7 y8 p1 z4 y3 z6 y5 z9 y1 y2 z1 y4 z5 j0 S4
 ·by_contra! jR
  exact lI4 (z:=q) (fBK q (by simpa only [q,y0] using prices)) (Np q b.hz) (cbe q (by simpa only [q,y0] using prices)) z6 z9 (emc q (by simpa only [q,y0] using prices)) (a8c q band) (aAY q band) a18 a20 a28 y6 y9 y7 y8 p1 (ugA q jR) z4 y3 w1 y5 y1 y2 z1 z2 y4 z3 j0 H2 H4 L4 K0 L5
 ·by_contra! jR
  exact lI5 (z:=q) (Vj q b.p12) (VJ q b.r0) (uoP q b.r1) (uoQ q mn) (OS q b.lH) (VB q b.lH) (crz q (by simpa only [q,y0] using prices)) (cbe q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (fx4 q band) (bES q band) (u2A q geo.tr.1) (b97 q band) (bxK q geo.tr.2) (eok q band) (byB q band) (bFV q band) (cO5 q band) (u0O q band) (aAY q band) (bhE q gate.cross145014) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) L5 (aar q gate.cross3) a28 w1 z2 z3 H4 D9 (Lc q gate.crossFour73) a13 y6 y9 y7 y8 p1 (ugL q jR) z4 y3 z6 y5 z9 y1 y2 z1 y4 j0 H2 L4
 ·by_contra! jR
  exact lI6 (z:=q) (HA q (le_refl 0)) (crz q (by simpa only [q,y0] using prices)) (cbe q (by simpa only [q,y0] using prices)) w6 z8 z2 (abq q gate.crossRear9) (fDI q (by simpa only [q,y0] using spprices)) H2 (Nb q gate.crossEven73x77) a13 a28 y6 y9 y7 y8 p1 (ugK q jR) z4 y3 z6 y5 z9 y1 y2 z1 y4 z3 j0 S4
 ·by_contra! jR
  exact lI7 (z:=q) (aar q gate.cross3) (abq q gate.crossRear9) (HA q (le_refl 0)) (Ql q b.kU) (crz q (by simpa only [q,y0] using prices)) w6 z8 H4 (emc q (by simpa only [q,y0] using prices)) (a8c q band) (u0O q band) (aAY q band) (aBT q band) (ilV q (by simpa only [q,mul_zero,add_zero] using prices)) (Nb q gate.crossEven73x77) a13 a28 y6 y9 y7 y8 p1 (ugJ q jR) z4 y3 z6 y5 z9 y1 y2 z1 y4 z5 j0 S4
 ·by_contra! jR
  exact lI8 (z:=q) (⟨⟨⟨cbG q gate.aBO,⟨payRN14h128A q (by simpa only [q,y0] using prices),proofY48 q gate.bOo⟩⟩,aWq q band⟩,⟨a5K q band,⟨bP0 q band,byS q band⟩⟩⟩) (fBK q (by simpa only [q,y0] using prices)) (Ot q b.n3) (cbe q (by simpa only [q,y0] using prices)) (bWz q band) (cpM q band) (bYs q band) (bN9 q band) z6 (igw q (by simpa only [q,y0] using spprices)) (blB q band) (aAY q band) a19 (emc q (by simpa only [q,mul_zero,add_zero] using prices)) (ad7 q gate.cross22) (ezm q band) (id5 q prices) (Np q b.hz) (NT q gate.nqFour76) (aRe q band) (aBT q band) (bdF q band) (bhY q band) H2 G0 a18 a20 a28 y6 y9 y7 y8 p1 J0 (ugC q jR) z4 y3 w1 y5 y1 y2 z1 z2 y4 z3 j0 H4 L4 G0 L5
 ·by_contra! jR
  exact lI9 (z:=q) (Nb q gate.crossEven73x77) (cOL q (by simpa only [q,y0] using prices)) (dG7 q (by simpa only [q,y0] using prices)) (crz q (by simpa only [q,y0] using prices)) (cbe q (by simpa only [q,y0] using prices)) a13 a28 y7 y8 w6 j4 p1 J0 (ugE q jR) y3 z6 y5 y1 y2 z8 p7 y4 z3 z5 j0 S4
 ·by_contra! jR
  exact lDb (z:=q) a19 a28 y6 y9 y7 y8 w6 p1 J0 (ugB q jR) y3 y5 y1 y2 z8 y4 z3 z5 j0 L4
 ·by_contra! jR
  have h0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have w8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact lJa (z:=q) (ad7 q gate.cross22) (amy q w8) (amz q p5) a28 (bP4 q band) (w5 q p5 b.n3) a18 a9 a20 y6 y9 y7 y8 p1 (amY q b.n3 w8) z4 y3 w1 z6 y5 y1 y2 z1 z7 z2 w2 y4 z3 j0 H2 H4 L4 X5 K1 L5 J6
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact k4y (z:=q) (⟨⟨⟨y9,⟨h7,uwd q b.r2⟩⟩,⟨⟨z4,cbe q (by simpa only [q,y0] using prices)⟩,⟨cbF q gate.aDA,payRN2h128A q (by simpa only [q,y0] using prices)⟩⟩⟩,⟨(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩),(by rcases geo.degrees.first with q81|q81;left;exact proofY136 q (by have ht81:=q81;unfold lZ.aQN at ht81;dsimp only[q];linarith only[ht81]);right;exact proofY137 q (by have ht81:=q81;unfold lZ.aQO at ht81;dsimp only[q];linarith only[ht81]))⟩⟩) (abq q gate.crossRear9) (cOL q (by simpa only [q,y0] using prices)) (crz q (by simpa only [q,y0] using prices)) z7 (Nb q gate.crossEven73x77) (fDI q (by simpa only [q,y0] using spprices)) (igA q (by simpa only [q,y0] using spprices)) L4 (ezH q (by simpa only [q,y0] using prices)) a13 a28 y7 y8 w6 j4 p1 J0 (ugj q badL) y3 z6 y5 y1 y2 z8 p7 y4 z3 z5 j0 S4
theorem l3p {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have j1:=band.aao (by decide)
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=aeZ q gate.crossPlus73
 have a19:=Sx q gate.short41b
 have a28:=awn q j1
 have y6:=TZ q b.kJ
 have w7:=ue8 q r.r3
 have y9:=TC q b.kM
 have h7:=Vj q b.p12
 have w3:=ud8 q r.r0
 have w9:=uen q r.r4
 have y7:=ueo q b.p11
 have y8:=Sm q b.lG
 have p0:=ueE q r.r6
 have p1:=umS q jS
 have J0:=uoQ q mn
 have z4:=QY q band.cc
 have y3:=Tq q r.dn
 have L6:=ujr q H9
 have w1:=HA q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have j6:=ufd q r.ha
 have z9:=RL q band.cap
 have j7:=ufe q r.sn
 have y1:=um6 q kO
 have y2:=TM q b.p9
 have z8:=OS q b.lH
 have H7:=VB q b.lH
 have z1:=UK q b.p8
 have H0:=ujf q b.mI
 have z7:=QG q band.xx
 have z2:=Ql q b.kU
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z5:=Ot q b.n3
 have j0:=cY3 q prices
 have H2:=eBI q prices
 have H4:=eBJ q prices
 have L4:=dG7 q prices
 have S2:=fr7 q prices
 have X8:=lUC q prices
 have Q2:=hMv q prices
 have Q6:=hMI q prices
 have H8:=uml q geo.tr.1
 have C2:=a8c q band
 have K7:=blB q band
 have C3:=bbX q band
 have D6:=u0O q band
 constructor
 ·by_contra! jR
  exact jl3 (z:=q) (⟨⟨fIV q gate.aM3,irl q gate.a2c⟩,⟨proofY197 q (by dsimp only[q];linarith only[jR,mv.dn]),proofY441 q jR⟩⟩) (Sm q b.lG) (uoQ q mn) (idL q prices) (ana q mv.dn mv.tn (w0 mv.dn jR)) (aPf q (w0 mv.dn jR)) (ujr q H9) (HA q r.tn) (cOL q prices) (ug5 q rfl) (dG7 q prices) (a8P q gate.aq6) (bFU q gate.aF6) (uqG q geo.tr.1) (aba q gate.crossFour68) (igl q spprices) (bbX q band) (aWq q band) (bP0 q band) (aBT q band) (bHo q band) (byS q band) (bhY q band) (cQX q band) (ihI q band) (fEk q band) (aUR q band) (aII q band) (aRe q band) (cd0 q band) (NT q gate.nqFour76) z2 D6 (Lc q gate.crossFour73) y3 z5 H4 (ezH q prices) a28 K7 a9 a19 y6 w7 w3 w9 p0 p1 (ahl q mv.dn mv.tn (w0 mv.dn jR)) z4 h8 y5 j6 z9 j7 y1 y2 z8 y4 z3 j0 H2 X8
 ·by_contra! jR
  exact jl4 (z:=q) (cY3 q prices) a19 a28 y6 y9 y7 y8 p1 (ugb q jR) z4 y3 L6 z9 y1 y2 z1 w2 z3 z5 H2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact jl5 (z:=q) (ugu q r.ht) (fEA q prices) (fEB q prices) (cOL q prices) (cbe q prices) (fGj q prices) (a4O q band) (acQ q geo.tr.1) (f6u q prices) (f6c q prices) (uhS q b.mI) H8 (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (cd0 q band) (aII q band) (ezI q prices) (uoP q b.r1) (VJ q b.r0) z8 (ezH q prices) (ui6 q ht) (f5L q prices) a19 a28 y6 y9 h7 y7 y8 p1 J0 z4 y3 L6 w1 y5 z9 y1 y2 H7 z1 H0 z7 z2 w2 y4 z3 z5 j0 H2 H4 L4 S2 Q2 Q6 C2 K7 C3 D6 H8 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have j1:=band.aao (by decide)
   have a17:=aek q failB
   have a28:=awn q j1
   have y6:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have y9:=TC q b.kM
   have X0:=uz4 q r.r5
   have h7:=Vj q b.p12
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p0:=ueE q r.r6
   have p1:=umS q jS
   have j5:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have L1:=uiY q bound
   have L2:=uid q gm
   have H3:=uiE q gn
   have j6:=ufd q r.ha
   have h9:=ug3 q jn
   have h3:=uge q lm
   have j7:=ufe q r.sn
   have y1:=um6 q kO
   have y2:=TM q b.p9
   have z8:=OS q b.lH
   have H7:=VB q b.lH
   have z1:=UK q b.p8
   have H0:=ujf q b.mI
   have z7:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have z3:=O2 q b.n1
   have z5:=Ot q b.n3
   have j0:=cY3 q prices
   have H2:=eBI q prices
   have H4:=eBJ q prices
   have X2:=lS5 q prices
   have S2:=fr7 q prices
   have X6:=lUw q prices
   have Q2:=hMv q prices
   have Q6:=hMI q prices
   have H8:=uml q geo.tr.1
   have D6:=u0O q band
   have C4:=lQ5 q band
   have C5:=hKE q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact jl6 (z:=q) (⟨⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA⟩,⟨proofI11100_15751_410000000_8600_2814_42500_0_0 q badF,⟨proofI11100_15751_410000000_9400_1629_42500_0_0 q badD,proofI11700_16596_410000000_10950_222_42500_0_0 q badE⟩⟩⟩,⟨⟨proofK22H22X0 q jn failB,proofK26H26X0 q jn failB⟩,⟨proofK31H31X0 q jn failB,⟨fBK q prices,umJ q ln⟩⟩⟩⟩) (auL q failB) (fEA q prices) (fEB q prices) (cOL q prices) (az5 q failB) (aHe q failB) (aHf q failB) (aM0 q failB) (avc q failB) (Sm q b.lG) (f6u q prices) (anK q failB) (am8 q failB) (if6 q prices) (igp q spprices) (a8c q band) (a5K q band) (acQ q geo.tr.1) (afG q geo.tr.2) (fGj q prices) (ilK q prices) (ilL q prices) (cQX q band) (aBT q band) (bHo q band) (aiR q bad3) (atm q r.r1) (uk5 q r.r7) (HA q r.tn) (af5 q failB) (ap8 q bad8) (f6c q prices) H8 (aII q band) (ezI q prices) (uoQ q (by have v75:=band.mn;norm_num at v75;exact v75)) (f5L q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (RL q band.cap) H8 (anP q bad4) (ain q bad6) (aiI q bad7) a17 a28 y6 w7 y9 X0 h7 w3 w9 p0 p1 j5 z4 y3 L1 L2 H3 j6 h9 h3 j7 y1 y2 z8 H7 z1 H0 z7 z2 y4 z3 z5 j0 H2 H4 X2 S2 X6 Q2 Q6 C4 C5 D6 H8
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have j1:=band.aao (by decide)
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have a28:=awn q j1
   have y6:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p0:=ueE q r.r6
   have p1:=umS q jS
   have G5:=unh q r.bn
   have j5:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have S0:=ulq q jt
   have y5:=udy q r.un
   have H3:=uiE q gn
   have j6:=ufd q r.ha
   have z9:=RL q band.cap
   have h3:=uge q lm
   have j7:=ufe q r.sn
   have y1:=um6 q kO
   have y2:=TM q b.p9
   have z8:=OS q b.lH
   have y4:=Ss q b.n0
   have j0:=cY3 q prices
   have S2:=fr7 q prices
   by_contra! jR
   exact jl7 (z:=q) (Ot q b.n3) (w4 q fit.range) (ezI q prices) a17 a19 a28 y6 w7 w3 w9 p0 p1 (ugM q jR) G5 j5 z4 y3 S0 y5 H3 j6 z9 h3 j7 y1 y2 z8 y4 j0 S2
theorem mHt {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine2048:=band.fine2048 (by decide)
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a31:=aA1 q fine2048
 have y6:=TZ q b.kJ
 have y9:=TC q b.kM
 have y7:=ueo q b.p11
 have y8:=Sm q b.lG
 have w6:=VJ q b.r0
 have j4:=uiz q b.r3
 have p4:=um5 q jS
 have j9:=unN q mn
 have z4:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have z6:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have y1:=um6 q kO
 have y2:=TM q b.p9
 have z8:=OS q b.lH
 have z1:=UK q b.p8
 have p7:=uhS q b.mI
 have z7:=QG q band.xx
 have z2:=Ql q b.kU
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z5:=Ot q b.n3
 have L7:=cVq q (by simpa only [q,y0] using prices)
 have D3:=i8L q (by simpa only [q,y0] using prices)
 have K3:=lSA q (by simpa only [q,y0] using prices) rfl
 have K5:=lVh q (by simpa only [q,y0] using prices) rfl
 have h4:=hMB q (by simpa only [q,y0] using prices)
 have S6:=hVR q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  exact k4z (z:=q) y4 z5 (HA q le_rfl) (a5N q (by simpa only [q,y0] using prices)) a8 a19 a31 y6 y9 y7 y8 p4 j9 (ugS q jR) y3 z6 y5 y1 y2 z1 z7 z2 w2 D3 K5 h4
 ·by_contra! jR
  exact k4A (z:=q) (adB q gate.short63) (Ss q b.n0) (O2 q b.n1) (a5N q (by simpa only [q,y0] using prices)) D3 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 a20 a31 y6 y9 y7 y8 p4 j9 (uf9 q jR) y3 z6 y5 y1 y2 z1 z7 z2 w2 L7 K3 h4
 ·by_contra! jR
  exact k4B (z:=q) (Nb q gate.crossEven73x77) (VJ q b.r0) (unN q mn) (aA1 q fine2048) (OS q b.lH) (cOk q (by simpa only [q,y0] using prices)) (O2 q b.n1) (cVq q (by simpa only [q,y0] using prices)) (a5N q (by simpa only [q,y0] using prices)) a12 a13 (ahs q jR) y6 y9 y7 y8 p4 z4 y3 z6 y5 y1 y2 z1 z7 y4 z5 h4 S6
 ·by_contra! jR
  exact k4C (z:=q) (adB q gate.short63) y4 z3 (HA q le_rfl) (a5N q (by simpa only [q,y0] using prices)) a20 a31 y6 y9 y7 y8 p4 j9 (ugA q jR) y3 z6 y5 y1 y2 z1 z7 z2 L7 D3 h4
 ·by_contra! jR
  exact k4D (z:=q) (⟨⟨⟨w6,⟨abq q gate.crossRear9,z4⟩⟩,⟨z8,⟨cOk q (by simpa only [q,y0] using prices),payVZ816 q (by simpa only [q,y0] using prices)⟩⟩⟩,bib q band⟩) (cs8 q gate.aLp) (cbF q gate.aDA) a12 z3 (a5N q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) a13 a31 y6 y9 y7 y8 p4 j9 (ugL q jR) y3 z6 y5 y1 y2 z1 z7 z2 y4 L7 h4
 ·by_contra! jR
  exact k4E (z:=q) (VJ q b.r0) (unN q mn) (OS q b.lH) (cOk q (by simpa only [q,y0] using prices)) (dw2 q gate.blH) a31 L7 (a5N q (by simpa only [q,y0] using prices)) a13 y6 y9 y7 y8 p4 (ugK q jR) z4 y3 z6 y5 y1 y2 z1 z7 z2 y4 z3 h4 S6
 ·by_contra! jR
  exact k4F (z:=q) (VJ q b.r0) (OS q b.lH) (cOk q (by simpa only [q,y0] using prices)) (cbF q gate.aDA) (dw2 q gate.blH) a13 a31 z5 (a5N q (by simpa only [q,y0] using prices)) a12 y6 y9 y7 y8 p4 j9 (ugJ q jR) y3 z6 y5 y1 y2 z1 z7 z2 w2 y4 L7 K5 h4 S6
 ·by_contra! jR
  exact k4G (z:=q) (⟨Np q b.hz,fIU q gate.apT⟩) (adB q gate.short63) j9 y4 z3 (HA q le_rfl) (a5N q (by simpa only [q,y0] using prices)) (bm5 q band) a31 a9 a20 y6 y9 y7 y8 p4 (ugC q jR) z4 y3 z6 y5 y1 y2 z1 z7 z2 w2 L7 D3 K3 h4
 ·by_contra! jR
  exact k4H (z:=q) (Nb q gate.crossEven73x77) (aA1 q fine2048) (cOk q (by simpa only [q,y0] using prices)) (cVq q (by simpa only [q,y0] using prices)) (a5N q (by simpa only [q,y0] using prices)) a13 y7 y8 w6 j4 p4 j9 (ugE q jR) y3 z6 y5 y1 y2 z8 p7 z7 y4 z3 z5 h4 S6
 ·by_contra! jR
  exact lDc (z:=q) (TZ q b.kJ) (TC q b.kM) (aA1 q fine2048) (cVq q (by simpa only [q,y0] using prices)) (a5N q (by simpa only [q,y0] using prices)) a19 y7 y8 w6 j4 p4 j9 (ugB q jR) y3 z6 y5 y1 y2 z8 p7 z7 y4 z3 z5 h4
 ·by_contra! jR
  have w8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact k4I (z:=q) (⟨⟨z7,payVZ8117 q (by simpa only [q,y0] using prices)⟩,⟨proofY52 q gate.aM3,proofY53 q gate.a2c⟩⟩) (azd q h0) (adB q gate.short63) (a5N q (by simpa only [q,y0] using prices)) a19 z4 (bib q band) a20 a31 y6 y9 y7 y8 p4 j9 (ajp q b.n3 h0) y3 z6 y5 y1 y2 z1 z2 y4 z3 L7
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact k4J (z:=q) (cOk q (by simpa only [q,y0] using prices)) a31 L7 (a5N q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a13 y7 y8 w6 j4 p4 j9 (ugj q badL) y3 z6 y5 y1 y2 z8 p7 z7 y4 z3 z5 h4 S6
theorem l3q {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine2048:=band.fine2048 (by decide)
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a31:=aA1 q fine2048
 have y6:=TZ q b.kJ
 have w7:=ue8 q r.r3
 have y9:=TC q b.kM
 have w3:=ud8 q r.r0
 have w9:=uen q r.r4
 have y7:=ueo q b.p11
 have y8:=Sm q b.lG
 have p0:=ueE q r.r6
 have p4:=um5 q jS
 have j9:=unN q mn
 have y3:=Tq q r.dn
 have L6:=ujr q H9
 have y5:=udy q r.un
 have j6:=ufd q r.ha
 have j7:=ufe q r.sn
 have y1:=um6 q kO
 have y2:=TM q b.p9
 have z8:=OS q b.lH
 have z1:=UK q b.p8
 have z7:=QG q band.xx
 have z2:=Ql q b.kU
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z5:=Ot q b.n3
 have X9:=lUF q prices
 have h4:=hMB q prices
 have Q3:=hLM q prices
 have S9:=fsv q prices
 have Q4:=lU2 q prices
 constructor
 ·by_contra! jR
  exact i6o (z:=q) (⟨Np q b.hz,⟨fIV q gate.aM3,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (w0 mv.dn jR)) (cVq q prices) (fDC q spprices) (QY q band.cc) y3 (bib q band) (Lc q gate.crossFour73) j9 z5 (a5N q prices) a31 (by change (4*q.dt+(q.x27+(-1)*q.x8))<=0;dsimp only [q];linarith only [mv.ht]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (i2c q prices) a9 a10 a19 y6 w7 w3 w9 p0 p4 (ahl q mv.dn mv.tn (w0 mv.dn jR)) y5 j6 j7 y1 y2 z8 z7 z2 y4 z3 X9 h4 Q4
 ·by_contra! jR
  exact i6p (z:=q) (ujr q H9) (HA q r.tn) (aA1 q fine2048) (ug5 q rfl) (a5N q prices) a19 y6 y9 y7 y8 p4 j9 (ugb q jR) y3 y5 y1 y2 z1 z7 z2 z3 z5 h4 Q4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact i6q (z:=q) (elX q prices) (Vj q b.p12) (VJ q b.r0) z8 (VB q b.lH) (ujf q b.mI) (acQ q geo.tr.1) (f5M q prices) (fxz q prices) (HA q mv.tn) (a5N q prices) (i2G q prices) (afG q geo.tr.2) (bm5 q band) a8 a19 a31 y6 y9 y7 y8 p4 j9 y3 L6 y5 y1 y2 z1 z7 z2 w2 z3 z5 h4 Q3 S9 Q4 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine2048:=band.fine2048 (by decide)
   have a17:=aek q failB
   have a27:=btx q fit.size
   have a31:=aA1 q fine2048
   have y6:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have y9:=TC q b.kM
   have w3:=ud8 q r.r0
   have p0:=ueE q r.r6
   have p4:=um5 q jS
   have j9:=unN q mn
   have j5:=uft q boost0
   have y3:=Tq q r.dn
   have L1:=uiY q bound
   have L2:=uid q gm
   have h9:=ug3 q jn
   have h3:=uge q lm
   have y1:=um6 q kO
   have y2:=TM q b.p9
   have z8:=OS q b.lH
   have z1:=UK q b.p8
   have z7:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have z3:=O2 q b.n1
   have Q3:=hLM q prices
   have S9:=fsv q prices
   have Q5:=fxz q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact i6r (z:=q) (fDC q spprices) (elX q prices) (a5N q prices) (avc q failB) (aiI q bad7) (uen q r.r4) (HA q r.tn) (Ot q b.n3) (af5 q failB) (Vj q b.p12) (ueo q b.p11) (udy q r.un) (ufd q r.ha) (ufe q r.sn) (anP q bad4) (ain q bad6) (hVR q prices) (ujf q b.mI) (VB q b.lH) (by change ((-1)*q.ix+q.sl)<=0;dsimp only [q];linarith only [mv.si]) (uiE q gn) (f5M q prices) (VJ q b.r0) (bdD q geo.tr.1) (aiR q bad3) a17 a27 a31 y6 w7 y9 w3 p0 p4 j9 j5 y3 L1 L2 h9 h3 y1 y2 z8 z1 z7 z2 y4 z3 Q3 S9 Q5
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a8:=afA q gate.cross15
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have y6:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p0:=ueE q r.r6
   have p4:=um5 q jS
   have j5:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have S0:=ulq q jt
   have y5:=udy q r.un
   have H3:=uiE q gn
   have j6:=ufd q r.ha
   have h3:=uge q lm
   have j7:=ufe q r.sn
   have y1:=um6 q kO
   have y2:=TM q b.p9
   have z8:=OS q b.lH
   have z7:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have z5:=Ot q b.n3
   have C1:=lVi q prices
   have S9:=fsv q prices
   have Q5:=fxz q prices
   by_contra! jR
   exact i6s (z:=q) (unN q mn) (HA q r.tn) (elX q prices) (a5N q prices) (aba q gate.crossFour68) (Lc q gate.crossFour73) (aA1 q fine2048) (H6 q fit.low) (w4 q fit.range) a8 a17 a19 y6 w7 w3 w9 p0 p4 (ugM q jR) j5 z4 y3 S0 y5 H3 j6 h3 j7 y1 y2 z8 z7 z2 y4 z5 C1 S9 Q5
theorem jcw {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have K9:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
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
 have fine256:=band.fine256 (by decide)
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a29:=aAd q fine256
 have y6:=TZ q b.kJ
 have y9:=TC q b.kM
 have h7:=Vj q b.p12
 have y7:=ueo q b.p11
 have y8:=Sm q b.lG
 have w6:=VJ q b.r0
 have j4:=uiz q b.r3
 have p2:=um2 q jS
 have L0:=upi q mn
 have z4:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have w1:=HA q (le_refl 0)
 have z6:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z9:=RL q band.cap
 have y1:=um6 q kO
 have y2:=TM q b.p9
 have z8:=OS q b.lH
 have H7:=VB q b.lH
 have z1:=UK q b.p8
 have H0:=ujf q b.mI
 have p7:=uhS q b.mI
 have z2:=Ql q b.kU
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z5:=Ot q b.n3
 have h6:=fxm q (by simpa only [q,y0] using prices)
 have J5:=lVx q (by simpa only [q,y0] using prices)
 have J3:=fxC q (by simpa only [q,y0] using prices)
 have K8:=uwv q K9
 have J4:=u2A q geo.tr.1
 have K2:=blA q geo.tr.1
 have G1:=lQz q band
 have G2:=aYN q band
 have G3:=bxK q geo.tr.2
 constructor
 ·by_contra! jR
  exact k4K (z:=q) (cq1 q (by simpa only [q,y0] using prices)) (bNU q (by simpa only [q,y0] using prices)) (aAd q fine256) (ui6 q ht) (RL q band.cap) a19 y6 y9 y7 y8 p2 (ugS q jR) z4 y3 w1 y5 y1 y2 z1 z2 y4 z5 J3
 ·by_contra! jR
  exact k4L (z:=q) (⟨⟨crs q (by simpa only [q,y0] using prices),Np q b.hz⟩,⟨payRN1h256A q (by simpa only [q,y0] using prices),proofY205 q (by dsimp only[q];linarith only[pay78.1.2.2 rfl rfl])⟩⟩) (adB q gate.short63) (b1I q (by simpa only [q,y0] using prices)) a20 a29 y6 y9 h7 y7 y8 w6 p2 L0 (uf9 q jR) z4 y3 w1 y5 y1 y2 z8 H7 z1 H0 p7 z2 y4 z3 h6 K8 K2 G1 G2 J4 G3
 ·by_contra! jR
  exact k4M (z:=q) (Nb q gate.crossEven73x77) (Vj q b.p12) (VJ q b.r0) (uiz q b.r3) (cq1 q (by simpa only [q,y0] using prices)) (bNU q (by simpa only [q,y0] using prices)) (aAd q fine256) (HA q (le_refl 0)) (RL q band.cap) (OS q b.lH) (cOT q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (cpV q band) (bER q geo.tr.2) (aYN q band) (bxK q geo.tr.2) (crk q band) (bFf q band) a13 (ahs q jR) y6 y9 y7 y8 p2 z4 y3 z6 y5 y1 y2 z1 z2 y4 z5 J5 J3
 ·by_contra! jR
  exact k4N (z:=q) (⟨⟨cq1 q (by simpa only [q,y0] using prices),crs q (by simpa only [q,y0] using prices)⟩,⟨Np q b.hz,ad7 q gate.cross22⟩⟩) (adB q gate.short63) z6 z2 (b1I q (by simpa only [q,y0] using prices)) (bNU q (by simpa only [q,y0] using prices)) (aJA q band) a20 a29 y6 y9 y7 y8 p2 (ugA q jR) z4 y3 w1 y5 z9 y1 y2 z1 y4 h6 J3
 ·by_contra! jR
  exact k4O (z:=q) (crs q (by simpa only [q,y0] using prices)) (bNU q (by simpa only [q,y0] using prices)) (aJA q band) J5 (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (aar q gate.cross3) L0 z2 (b1I q (by simpa only [q,y0] using prices)) (aYP q band) (Lc q gate.crossFour73) a13 a29 y6 y9 y7 y8 p2 (ugL q jR) z4 y3 w1 y5 z9 y1 y2 z1 y4 z3 h6
 ·by_contra! jR
  exact k4P (z:=q) (crs q (by simpa only [q,y0] using prices)) (cOT q (by simpa only [q,y0] using prices)) h7 w6 L0 w1 z8 H7 H0 p7 z2 z5 (b1I q (by simpa only [q,y0] using prices)) (abq q gate.crossRear9) (fDJ q (by simpa only [q,y0] using spprices)) (aJA q band) K8 J4 (aYN q band) G3 (aZw q gate.crossEven75x77) (Nb q gate.crossEven73x77) a13 a29 y6 y9 y7 y8 p2 (ugK q jR) z4 y3 z6 y5 z9 y1 y2 z1 y4 z3 h6 J5
 ·by_contra! jR
  exact k4Q (z:=q) (cq1 q (by simpa only [q,y0] using prices)) (bNU q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (crs q (by simpa only [q,y0] using prices)) (RL q band.cap) (cOT q (by simpa only [q,y0] using prices)) a29 w6 z8 z3 h6 (Nb q gate.crossEven73x77) (fDJ q (by simpa only [q,y0] using spprices)) a13 y6 y9 y7 y8 p2 (ugJ q jR) z4 y3 z6 y5 y1 y2 z1 z2 y4 z5 J5 J3
 ·by_contra! jR
  exact k4R (z:=q) (⟨⟨aba q gate.crossFour68,ad7 q gate.cross22⟩,⟨payRN1h256A q (by simpa only [q,y0] using prices),proofY205 q (by dsimp only[q];linarith only[pay78.1.2.2 rfl rfl])⟩⟩) (VJ q b.r0) (Sx q gate.short41b) (cq1 q (by simpa only [q,y0] using prices)) (OS q b.lH) (Ot q b.n3) (uqG q geo.tr.1) (adB q gate.short63) z6 z2 (bNU q (by simpa only [q,y0] using prices)) (aJA q band) (bFf q band) (bsc q band) a20 a29 y6 y9 y7 y8 p2 (ugC q jR) z4 y3 w1 y5 z9 y1 y2 z1 y4 h6 J3
 ·by_contra! jR
  exact k4S (z:=q) (Nb q gate.crossEven73x77) (cq1 q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (crs q (by simpa only [q,y0] using prices)) (cOT q (by simpa only [q,y0] using prices)) a13 a29 y7 y8 w6 j4 p2 L0 (ugE q jR) y3 z6 y5 y1 y2 z8 p7 y4 z3 z5 h6 J5
 ·by_contra! jR
  exact lDd (z:=q) a19 a29 y6 y9 y7 y8 w6 p2 L0 (ugB q jR) y3 w1 y5 y1 y2 z8 y4 z3 z5 h6
 ·by_contra! jR
  have w8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact k4T (z:=q) (Np q b.hz) (amy q w8) (amz q p5) (NT q gate.nqFour76) (b1I q (by simpa only [q,y0] using prices)) (amY q b.n3 w8) (aeZ q gate.crossPlus73) (i17 q (by simpa only [q,y0] using spprices)) (adB q gate.short63) (w5 q p5 b.n3) a20 a29 y6 y9 y7 y8 p2 L0 (ajp q b.n3 h0) z4 y3 w1 y5 y1 y2 z1 z2 y4 z3 h6 G1 G2
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact k4U (z:=q) (Nb q gate.crossEven73x77) (HA q (le_refl 0)) (crs q (by simpa only [q,y0] using prices)) (cOT q (by simpa only [q,y0] using prices)) a13 a29 y7 y8 w6 j4 p2 L0 (ugj q badL) y3 z6 y5 y1 y2 z8 p7 y4 z3 z5 h6 J5
theorem l3r {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine256:=band.fine256 (by decide)
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a29:=aAd q fine256
 have y6:=TZ q b.kJ
 have w7:=ue8 q r.r3
 have y9:=TC q b.kM
 have w3:=ud8 q r.r0
 have w9:=uen q r.r4
 have y7:=ueo q b.p11
 have y8:=Sm q b.lG
 have p0:=ueE q r.r6
 have p2:=um2 q jS
 have z4:=QY q band.cc
 have y3:=Tq q r.dn
 have L6:=ujr q H9
 have w1:=HA q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have j6:=ufd q r.ha
 have z9:=RL q band.cap
 have j7:=ufe q r.sn
 have y1:=um6 q kO
 have y2:=TM q b.p9
 have z8:=OS q b.lH
 have z1:=UK q b.p8
 have z7:=QG q band.xx
 have z2:=Ql q b.kU
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z5:=Ot q b.n3
 have G9:=f9I q prices
 have h6:=fxm q prices
 have S8:=fsq q prices
 have D1:=fsX q prices
 have D7:=aJA q band
 constructor
 ·by_contra! jR
  exact i6t (z:=q) (⟨⟨L6,⟨ug5 q rfl,Np q b.hz⟩⟩,⟨a8P q gate.aq6,⟨fIV q gate.aM3,proofY441 q jR⟩⟩⟩) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (bNU q prices) (HA q r.tn) (idN q prices) (cbG q gate.aBO) (bFU q gate.aF6) (aba q gate.crossFour68) a19 (aPf q (w0 mv.dn jR)) (igz q spprices) (fDR q spprices) (ixf q (pay78.1.2.2 rfl rfl)) (cwp q band) (bic q band) (crk q band) (bsc q band) (cPq q band) (ana q mv.dn mv.tn (w0 mv.dn jR)) (ilQ q prices) (ilR q prices) (a9g q band) (NT q gate.nqFour76) (b1I q prices) z2 D7 (Lc q gate.crossFour73) a29 y6 w7 w3 w9 p0 p2 (ahl q mv.dn mv.tn (w0 mv.dn jR)) z4 y3 h8 y5 j6 z9 j7 y1 y2 z8 y4 z3 z5 h6
 ·by_contra! jR
  exact i6u (z:=q) a19 a29 y6 y9 y7 y8 p2 (ugb q jR) z4 y3 w1 y5 z9 y1 y2 z1 z3 z5 h6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact i6v (z:=q) (Sx q gate.short41b) (ugu q r.ht) (crs q prices) (em0 q prices) (Vj q b.p12) (ujf q b.mI) (VB q b.lH) (b1I q prices) (VJ q b.r0) (upi q (by have hv:=band.mn;norm_num at hv;exact hv)) z8 (f6J q prices) (i2H q prices) (acQ q geo.tr.1) (cdZ q band) (f5N q prices) a29 y6 y9 y7 y8 p2 z4 y3 L6 w1 y5 z9 y1 y2 z1 z7 z2 w2 y4 z3 z5 G9 h6 S8 D1 D7 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a17:=aek q failB
   have y6:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have y9:=TC q b.kM
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p2:=um2 q jS
   have j5:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have L1:=uiY q bound
   have L2:=uid q gm
   have h9:=ug3 q jn
   have G6:=umJ q ln
   have h3:=uge q lm
   have y1:=um6 q kO
   have y2:=TM q b.p9
   have z1:=UK q b.p8
   have z7:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have z3:=O2 q b.n1
   have z5:=Ot q b.n3
   have G9:=f9I q prices
   have X7:=lUB q prices
   have C0:=lVa q prices
   have S8:=fsq q prices
   have D1:=fsX q prices
   have D7:=aJA q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact i6w (z:=q) (az4 q failB) (fDR q spprices) (em0 q prices) (b1I q prices) (avc q failB) (anK q failB) (am8 q failB) (bNU q prices) (igd q spprices) (cpV q band) (a9g q band) (bFf q band) (ihJ q band) (ilG q prices) (af5 q failB) (afG q geo.tr.2) (Sm q b.lG) (aUj q geo.tr.2) (aYN q band) (f6J q prices) (acQ q geo.tr.1) (Vj q b.p12) (anP q bad4) (fxm q prices) (ujf q b.mI) (VB q b.lH) (f5N q prices) (ueE q r.r6) (upi q (by have v75:=band.mn;norm_num at v75;exact v75)) (OS q b.lH) (aAd q fine256) (HA q r.tn) (i2d q prices) (fxC q prices) (ujr q H9) (udy q r.un) (ufd q r.ha) (ufe q r.sn) (ug5 q rfl) (by change ((-1)*q.ix+q.sl)<=0;dsimp only [q];linarith only [mv.si]) (urv q mv.Ov.ldeg) (bdD q geo.tr.1) (aiR q bad3) (ain q bad6) (aiI q bad7) a17 y6 w7 y9 w3 w9 p2 j5 z4 y3 L1 L2 h9 G6 h3 y1 y2 z1 z7 z2 y4 z3 z5 G9 X7 C0 S8 D1 D7
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have y6:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p0:=ueE q r.r6
   have p2:=um2 q jS
   have L0:=upi q mn
   have j5:=uft q boost0
   have y3:=Tq q r.dn
   have S0:=ulq q jt
   have y5:=udy q r.un
   have H3:=uiE q gn
   have j6:=ufd q r.ha
   have h3:=uge q lm
   have j7:=ufe q r.sn
   have y1:=um6 q kO
   have y2:=TM q b.p9
   have z8:=OS q b.lH
   have z7:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have z5:=Ot q b.n3
   have S8:=fsq q prices
   have J3:=fxC q prices
   have D1:=fsX q prices
   by_contra! jR
   exact i6x (z:=q) (TC q b.kM) (cq1 q prices) (bNU q prices) (aAd q fine256) (QY q band.cc) (em0 q prices) (RL q band.cap) a17 a19 y6 w7 w3 w9 p0 p2 L0 (ugM q jR) j5 y3 S0 y5 H3 j6 h3 j7 y1 y2 z8 z7 z2 y4 z5 S8 J3 D1
theorem jUz {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have C9:=(band.cut32x73 rfl).2
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have y6:=TZ q b.kJ
 have y9:=TC q b.kM
 have h7:=Vj q b.p12
 have y7:=ueo q b.p11
 have y8:=Sm q b.lG
 have w6:=VJ q b.r0
 have p6:=umC q jS
 have D2:=uon q mn
 have J8:=uoP q b.r1
 have j4:=uiz q b.r3
 have J9:=upJ q C9
 have z4:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have w1:=HA q (le_refl 0)
 have z6:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z9:=RL q band.cap
 have y1:=um6 q kO
 have y2:=TM q b.p9
 have z8:=OS q b.lH
 have z1:=UK q b.p8
 have H0:=ujf q b.mI
 have p7:=uhS q b.mI
 have z7:=QG q band.xx
 have z2:=Ql q b.kU
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z5:=Ot q b.n3
 have L3:=dLS q (by simpa only [q,y0] using prices)
 have G7:=i8F q (by simpa only [q,y0] using prices)
 have H5:=lTk q (by simpa only [q,y0] using prices) rfl
 have X3:=lSB q (by simpa only [q,y0] using spprices) rfl
 have S1:=hVH q (by simpa only [q,y0] using prices)
 have J2:=hKT q (by simpa only [q,y0] using prices)
 have h5:=fsb q (by simpa only [q,y0] using prices)
 have L9:=hLR q (by simpa only [q,y0] using prices)
 have j8:=fsW q (by simpa only [q,y0] using prices)
 have H8:=uml q geo.tr.1
 have Q8:=uqG q geo.tr.1
 have J7:=eeP q band
 have G4:=u7N q band
 constructor
 ·by_contra! jR
  exact k4V (z:=q) (a9i q (by simpa only [q,y0] using prices)) a8 a19 y6 y9 y7 y8 p6 (ugS q jR) z4 y3 z6 y5 z9 y1 y2 z1 z7 w2 z5 H5 h5 j8
 ·by_contra! jR
  exact k4W (z:=q) (ajC q gate.wr72) (bN2 q (by simpa only [q,y0] using prices)) (bEO q (by simpa only [q,y0] using prices)) (cwY q (by simpa only [q,y0] using prices)) (a9i q (by simpa only [q,y0] using prices)) a9 a18 y6 y9 h7 y7 y8 w6 p6 J8 (uf9 q jR) z4 y3 w1 z6 y5 z9 y1 y2 z8 z1 H0 z7 z2 w2 y4 z3 L3 H5 j8 J7 H8
 ·by_contra! jR
  exact k4X (z:=q) (aar q gate.cross3) (a9i q (by simpa only [q,y0] using prices)) a13 (ahs q jR) y6 y9 y7 y8 p6 z4 y3 z6 y5 z9 y1 y2 z1 w2 y4 z5 H5 h5 L9
 ·by_contra! jR
  exact k4Y (z:=q) (bN2 q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (bEO q (by simpa only [q,y0] using prices)) (uwt q band) z9 z2 y4 L3 w1 h5 (a9i q (by simpa only [q,y0] using prices)) a11 (aJW q band) a9 a19 a20 y6 y9 y7 y8 p6 (ugA q jR) z4 y3 z6 y5 y1 y2 z1 z7 w2 G7 H5 S1 j8
 ·by_contra! jR
  exact k4Z (z:=q) (cOQ q (by simpa only [q,y0] using prices)) (bN2 q (by simpa only [q,y0] using prices)) G7 L9 (cwY q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) h5 (a9i q (by simpa only [q,y0] using prices)) (bP2 q band) (aar q gate.cross3) w1 z2 J9 (bEO q (by simpa only [q,y0] using prices)) J7 (Lc q gate.crossFour73) a13 y6 y9 y7 y8 p6 (ugL q jR) z4 y3 z6 y5 z9 y1 y2 z1 z7 y4 z3 S1 j8
 ·by_contra! jR
  exact k40 (z:=q) (⟨⟨⟨cOQ q (by simpa only [q,y0] using prices),fES q (by simpa only [q,y0] using prices)⟩,⟨z2,⟨z3,z5⟩⟩⟩,aQU q band⟩) (Nb q gate.crossEven73x77) (bN2 q (by simpa only [q,y0] using prices)) (bEO q (by simpa only [q,y0] using prices)) (aar q gate.cross3) z7 j8 (a9i q (by simpa only [q,y0] using prices)) a13 y6 y9 y7 y8 p6 (ugK q jR) z4 y3 z6 y5 z9 y1 y2 z1 w2 y4 H5 S1 h5 L9
 ·by_contra! jR
  exact k41 (z:=q) (cOQ q (by simpa only [q,y0] using prices)) (fES q (by simpa only [q,y0] using prices)) (Ql q b.kU) (bN2 q (by simpa only [q,y0] using prices)) w1 z7 z3 (bEO q (by simpa only [q,y0] using prices)) J2 j8 (cwY q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (uwt q band) (u4S q band) (aAZ q band) (aar q gate.cross3) (a9i q (by simpa only [q,y0] using prices)) a13 y6 y9 y7 y8 p6 (ugJ q jR) z4 y3 z6 y5 z9 y1 y2 z1 w2 y4 z5 H5 h5 L9
 ·by_contra! jR
  exact k42 (z:=q) (bAc q band) (bN2 q (by simpa only [q,y0] using prices)) (bEO q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) J2 (a9i q (by simpa only [q,y0] using prices)) a9 (Lc q gate.crossFour73) a19 a20 y6 y9 y7 y8 p6 (ugC q jR) z4 y3 w1 z6 y5 z9 y1 y2 z1 z7 w2 y4 L3 G7 H5 S1 h5 j8 G4
 ·by_contra! jR
  exact k43 (z:=q) J9 z9 h5 j8 (a9i q (by simpa only [q,y0] using prices)) a13 y7 y8 w6 p6 D2 j4 (ugE q jR) y3 z6 y5 y1 y2 z8 p7 w2 y4 z3 z5 H5 L9
 ·by_contra! jR
  exact lDe (z:=q) J8 J9 w1 h5 j8 (a9i q (by simpa only [q,y0] using prices)) a10 a19 y7 y8 w6 p6 D2 j4 (ugB q jR) y3 z6 y5 y1 y2 z8 p7 w2 y4 z3 z5 H5
 ·by_contra! jR
  have h0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have w8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have w8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact k44 (z:=q) (⟨Np q b.hz,fIU q gate.apT⟩) (bN2 q (by simpa only [q,y0] using prices)) a18 (bEO q (by simpa only [q,y0] using prices)) (amy q w8) (amz q p5) (ad7 q gate.cross22) (cwY q (by simpa only [q,y0] using prices)) (i2L q (by simpa only [q,y0] using prices)) J2 (a9i q (by simpa only [q,y0] using prices)) (bP2 q band) (aJW q band) (aRd q band) (w5 q p5 b.n3) D2 a9 a20 y6 y9 h7 y7 y8 w6 p6 J8 J9 (amY q b.n3 w8) (ajp q b.n3 h0) z4 y3 w1 z6 y5 z9 y1 y2 z8 z1 H0 z7 z2 w2 y4 z3 L3 H5 X3 j8 G4 Q8
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact k45 (z:=q) (⟨⟨⟨cs8 q gate.aLp,cbF q gate.aDA⟩,iqf q band⟩,⟨cdQ q band,(by rcases bsr q band with q81|q81|q81|q81|q81|q81|q81|q81|q81;left;exact q81;right;left;exact q81;right;right;left;exact q81;right;right;right;left;exact q81;right;right;right;right;left;exact q81;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;right;left;exact ⟨⟨q81.1,q81.2.1⟩,⟨q81.2.2.1,q81.2.2.2⟩⟩;right;right;right;right;right;right;right;right;exact ⟨⟨q81.1,q81.2.1⟩,⟨q81.2.2.1,q81.2.2.2⟩⟩)⟩⟩) (cOQ q (by simpa only [q,y0] using prices)) (fES q (by simpa only [q,y0] using prices)) (bN2 q (by simpa only [q,y0] using prices)) (aDJ q band) (aIz q band) z4 w1 z2 (NT q gate.nqFour76) (abq q gate.crossRear9) (aRd q band) (bP5 q band) z7 h5 (cwY q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (a9i q (by simpa only [q,y0] using prices)) (aJW q band) z9 (aar q gate.cross3) z3 z5 (bEO q (by simpa only [q,y0] using prices)) J7 a13 y7 y8 w6 p6 D2 j4 J9 (ugj q badL) y3 z6 y5 y1 y2 z8 p7 w2 y4 H5 S1 J2 L9 j8
theorem i9R {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have M0:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have y6:=TZ q b.kJ
 have w7:=ue8 q r.r3
 have y9:=TC q b.kM
 have w3:=ud8 q r.r0
 have w9:=uen q r.r4
 have y7:=ueo q b.p11
 have y8:=Sm q b.lG
 have p0:=ueE q r.r6
 have p6:=umC q jS
 have G5:=unh q r.bn
 have z4:=QY q band.cc
 have y3:=Tq q r.dn
 have L6:=ujr q H9
 have w1:=HA q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have j6:=ufd q r.ha
 have z9:=RL q band.cap
 have j7:=ufe q r.sn
 have y1:=um6 q kO
 have y2:=TM q b.p9
 have z8:=OS q b.lH
 have z1:=UK q b.p8
 have z7:=QG q band.xx
 have z2:=Ql q b.kU
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have z3:=O2 q b.n1
 have z5:=Ot q b.n3
 have L3:=dLS q prices
 have G8:=f9G q prices
 have J1:=bEO q prices
 have J2:=hKT q prices
 have h5:=fsb q prices
 have Q0:=hK0 q prices
 have L9:=hLR q prices
 have K6:=lVC q prices
 have D0:=fsR q prices
 have Q7:=fxB q prices
 have j8:=fsW q prices
 have D8:=uwt q band
 have C6:=u4R q M0
 have C7:=u4S q band
 constructor
 ·by_contra! jR
  exact i6y (z:=q) (⟨cs8 q gate.aLp,irj q gate.bhL⟩) (ana q mv.dn mv.tn (w0 mv.dn jR)) a11 z7 L3 j8 y3 z2 (a9i q prices) D8 a10 a19 y6 w7 w3 w9 p0 p6 (ahl q mv.dn mv.tn (w0 mv.dn jR)) z4 h8 y5 j6 z9 j7 y1 y2 z8 y4 z3 z5 J1 K6
 ·by_contra! jR
  exact i6z (z:=q) w1 z2 (a9i q prices) a8 a19 y6 y9 y7 y8 (ugb q jR) z4 y3 y5 z9 y1 y2 z1 z7 z3 z5 J1 J2 K6 j8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact i6A (z:=q) (fED q prices) (em2 q prices) (em3 q prices) (cOQ q prices) (a9i q prices) (f5O q prices) (cwY q prices) (aDJ q band) a8 a9 a10 (Lc q gate.crossFour73) a19 y6 y9 y7 y8 p6 G5 z4 y3 L6 w1 y5 z9 y1 y2 z1 z7 z2 w2 y4 z3 z5 L3 G8 J1 J2 h5 Q0 L9 D0 Q7 j8 D8 C6 C7 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a9:=aeZ q gate.crossPlus73
   have a17:=aek q failB
   have y6:=TZ q b.kJ
   have w7:=ue8 q r.r3
   have y9:=TC q b.kM
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p0:=ueE q r.r6
   have p6:=umC q jS
   have j5:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have L1:=uiY q bound
   have L2:=uid q gm
   have h8:=ugu q r.ht
   have H3:=uiE q gn
   have h9:=ug3 q jn
   have z9:=RL q band.cap
   have h3:=uge q lm
   have y1:=um6 q kO
   have y2:=TM q b.p9
   have z8:=OS q b.lH
   have z1:=UK q b.p8
   have z7:=QG q band.xx
   have z2:=Ql q b.kU
   have y4:=Ss q b.n0
   have z5:=Ot q b.n3
   have G8:=f9G q prices
   have J1:=bEO q prices
   have Q0:=hK0 q prices
   have D0:=fsR q prices
   have Q7:=fxB q prices
   have j8:=fsW q prices
   have D8:=uwt q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact i6B (z:=q) (⟨⟨⟨⟨proofI11900_16877_410000000_9400_2814_42500_0_0 q badC,⟨proofI12500_17722_410000000_10800_1629_42500_0_0 q badH,proofI12500_17722_410000000_9500_3555_42500_0_0 q badG⟩⟩,⟨proofK11H11X0 q jn failB,⟨proofK16H16X0 q jn failB,proofK22H22X0 q jn failB⟩⟩⟩,⟨⟨uz4 q r.r5,⟨VB q b.lH,ujf q b.mI⟩⟩,⟨ain q bad6,⟨aiI q bad7,proofY123 q (by have aa:=band.mn;norm_num at aa;exact aa)⟩⟩⟩⟩,(by rcases (pay78.2.2.1 rfl).2 with q81|⟨a81,b81|b81|b81⟩|q81|q81|q81|q81|q81;left;exact proofY384 q q81;right;left;exact ⟨proofY385 q a81,proofY386 q b81⟩;right;right;left;exact ⟨proofY385 q a81,proofY387 q b81⟩;right;right;right;left;exact ⟨proofY385 q a81,proofY388 q b81⟩;right;right;right;right;left;exact proofY389 q q81;right;right;right;right;right;left;exact proofY390 q q81;right;right;right;right;right;right;left;exact proofY391 q q81;right;right;right;right;right;right;right;left;exact ⟨proofY392 q q81.1,proofY393 q q81.2⟩;right;right;right;right;right;right;right;right;exact ⟨proofY394 q q81.1,proofY395 q q81.2⟩)⟩) (am8 q failB) (fED q prices) (em2 q prices) (em3 q prices) (cOQ q prices) (O2 q b.n1) (dLS q prices) (bN2 q prices) (az5 q failB) (a2a q failB) (aMZ q failB) (aHe q failB) (Lc q gate.crossFour73) (Sm q b.lG) (anK q failB) (bsr q band) (atm q r.r1) (Vj q b.p12) (uk5 q r.r7) (ufd q r.ha) (ufe q r.sn) (eoA q band) (acQ q geo.tr.1) (aPn q bad1) (umJ q ln) (af5 q failB) (aGa q bad9) (az7 q bad11) (a9i q prices) (ad7 q gate.cross22) (bm6 q band) (bP5 q band) (aRd q band) (Sx q gate.short41b) (f5O q prices) (cwh q band) (ara q bad5) (aiR q bad3) (aLU q bad0) a9 a17 y6 w7 y9 w3 w9 p0 p6 j5 z4 y3 L1 L2 h8 H3 h9 z9 h3 y1 y2 z8 z1 z7 z2 y4 z5 G8 J1 Q0 D0 Q7 j8 D8
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a8:=afA q gate.cross15
   have a17:=aek q failB
   have y6:=TZ q b.kJ
   have y9:=TC q b.kM
   have w3:=ud8 q r.r0
   have y7:=ueo q b.p11
   have y8:=Sm q b.lG
   have p6:=umC q jS
   have j5:=uft q boost0
   have z4:=QY q band.cc
   have y3:=Tq q r.dn
   have h8:=ugu q r.ht
   have y5:=udy q r.un
   have H3:=uiE q gn
   have h9:=ug3 q jn
   have z9:=RL q band.cap
   have h3:=uge q lm
   have y1:=um6 q kO
   have y2:=TM q b.p9
   have z1:=UK q b.p8
   have z7:=QG q band.xx
   have y4:=Ss q b.n0
   have L3:=dLS q prices
   have J1:=bEO q prices
   have h5:=fsb q prices
   have D0:=fsR q prices
   by_contra! jR
   exact i6C (z:=q) (unh q r.bn) (em2 q prices) (em3 q prices) (ue8 q r.r3) (fxB q prices) (Lc q gate.crossFour73) (uen q r.r4) (ueE q r.r6) (OS q b.lH) (hVH q prices) (w4 q fit.range) a8 a17 y6 y9 w3 y7 y8 p6 (ugM q jR) j5 z4 y3 h8 y5 H3 h9 z9 h3 y1 y2 z1 z7 y4 L3 J1 h5 D0
end ProximityPrize.SubmissionBinaryLower.ucl
