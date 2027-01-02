import ProximityPrize.SubmissionBinaryLower.Pay81
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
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
private theorem w2 {x t a i:ℚ} (h:0<=x) (g:1640000<139*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 2200000
private theorem w0 (q:iW) (h:q.x1+3*(q.x4+q.x5)<=348200):akG q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem w4 (q:iW) (h:q.x4+q.x5<=20272):aE8 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem H8 (q:iW) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):alM q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem H9 (q:iW) (h:2*q.x1+4*(q.x4+q.x5)<3*q.x27+32500):b2V q:=by
 change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0
 linarith only[h]
private theorem y0 (d:jA) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem jcx {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have z4:=TZ q b.kJ
 have z6:=TC q b.kM
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have z7:=VJ q b.r0
 have z8:=uiz q b.r3
 have p5:=um3 q jS
 have h7:=un3 q mn
 have z0:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have j0:=HA q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have z9:=um6 q kO
 have y4:=TM q b.p9
 have y7:=OS q b.lH
 have w3:=UK q b.p8
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have y3:=Ss q b.n0
 have z5:=O2 q b.n1
 have y9:=Ot q b.n3
 have h8:=f9D q (by simpa only [q,y0] using prices)
 have J5:=hLA q (by simpa only [q,y0] using prices)
 have S0:=hLB q (by simpa only [q,y0] using prices)
 have D3:=lVy q (by simpa only [q,y0] using prices)
 have j2:=eey q (by simpa only [q,y0] using prices)
 have K1:=lQA q band
 constructor
 ·by_contra! jR
  exact k46 (z:=q) (bFa q (by simpa only [q,y0] using prices)) (RL q band.cap) a19 z4 z6 y6 y5 p5 h7 (ugS q jR) y1 j0 y2 z9 y4 w3 y8 y3 y9 h8 j2
 ·by_contra! jR
  exact k47 (z:=q) (bFa q (by simpa only [q,y0] using prices)) (RL q band.cap) (aW1 q band) a18 j0 (bm8 q (by simpa only [q,y0] using prices)) z0 a20 z4 z6 y6 y5 p5 h7 (uf9 q jR) y1 z3 y2 z9 y4 w3 y8 y3 z5 h8 J5 S0 j2 K1
 ·by_contra! jR
  exact k48 (z:=q) (Nb q gate.crossEven73x77) (VJ q b.r0) (HA q (le_refl 0)) (RL q band.cap) (OS q b.lH) (O2 q b.n1) (cOR q (by simpa only [q,y0] using prices)) (bm8 q (by simpa only [q,y0] using prices)) a13 (ahs q jR) z4 z6 y6 y5 p5 z0 y1 z3 y2 z9 y4 w3 y8 y3 y9 h8 D3 j2
 ·by_contra! jR
  exact k49 (z:=q) (ajC q gate.wr72) (bFa q (by simpa only [q,y0] using prices)) (RL q band.cap) z0 (aK2 q band) z5 (bm8 q (by simpa only [q,y0] using prices)) a18 z4 z6 y6 y5 p5 h7 (ugA q jR) y1 j0 y2 z9 y4 w3 y8 y3 h8 J5 j2
 ·by_contra! jR
  exact k5a (z:=q) (⟨⟨bFa q (by simpa only [q,y0] using prices),cOR q (by simpa only [q,y0] using prices)⟩,⟨cbF q gate.aDA,⟨dw2 q gate.blH,proofY128 q (band.fine512 (by decide))⟩⟩⟩) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) z0 (brh q band) (aar q gate.cross3) j0 z5 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (bm8 q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) a13 z4 z6 y6 y5 p5 h7 (ugL q jR) y1 z3 y2 z9 y4 w3 y8 y3 h8 J5 j2
 ·by_contra! jR
  exact k5b (z:=q) (⟨cbF q gate.aDA,dw2 q gate.blH⟩) (VJ q b.r0) (abq q gate.crossRear9) (un3 q mn) (bFa q (by simpa only [q,y0] using prices)) (RL q band.cap) (OS q b.lH) (cOR q (by simpa only [q,y0] using prices)) j0 y9 (fDA q (by simpa only [q,y0] using prices)) (igk q (by simpa only [q,y0] using spprices)) (aK2 q band) (aZw q gate.crossEven75x77) (Nb q gate.crossEven73x77) z5 (bm8 q (by simpa only [q,y0] using prices)) a13 z4 z6 y6 y5 p5 (ugK q jR) z0 y1 z3 y2 z9 y4 w3 y8 y3 h8 S0 D3 j2
 ·by_contra! jR
  exact k5c (z:=q) (VJ q b.r0) (HA q (le_refl 0)) (OS q b.lH) (cOR q (by simpa only [q,y0] using prices)) (bm8 q (by simpa only [q,y0] using prices)) z0 (RL q band.cap) (Nb q gate.crossEven73x77) (fDA q (by simpa only [q,y0] using prices)) a13 z4 z6 y6 y5 p5 h7 (ugJ q jR) y1 z3 y2 z9 y4 w3 y8 y3 y9 h8 D3 j2
 ·by_contra! jR
  exact k5d (z:=q) (Sx q gate.short41b) (ajC q gate.wr72) (bFa q (by simpa only [q,y0] using prices)) (QY q band.cc) (RL q band.cap) (Ot q b.n3) (cpW q band) z5 (bm8 q (by simpa only [q,y0] using prices)) a18 z4 z6 y6 y5 p5 h7 (ugC q jR) y1 j0 y2 z9 y4 w3 y8 y3 h8 J5 j2
 ·by_contra! jR
  exact k5e (z:=q) (Nb q gate.crossEven73x77) (HA q (le_refl 0)) (cOR q (by simpa only [q,y0] using prices)) (bm8 q (by simpa only [q,y0] using prices)) a13 y6 y5 z7 z8 p5 h7 (ugE q jR) y1 z3 y2 z9 y4 y7 z1 y3 z5 y9 h8 D3 j2
 ·by_contra! jR
  exact lDf (z:=q) j0 (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a19 z4 z6 y6 y5 z7 p5 h7 (ugB q jR) y1 y2 z9 y4 y7 y3 z5 y9 h8 S0 j2
 ·by_contra! jR
  have H2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have L2:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact k5f (z:=q) (bFa q (by simpa only [q,y0] using prices)) z0 (Np q b.hz) h8 (amy q H2) (amz q L2) (NT q gate.nqFour76) a18 j0 y8 j2 (by change ((-1048576)+(1024*q.joint+((-1)*q.x18+q.x19)))<=0;dsimp only [q];linarith only [band.fine512 (by decide)]) (by change (q.joint+((-1)*q.x15+2*q.x19))<=0;dsimp only [q];linarith only [band.cap]) (i18 q (by simpa only [q,y0] using spprices)) (H8 q L2 b.n3) a20 z4 z6 y6 y5 p5 h7 (ajp q b.n3 j6) y1 z3 y2 z9 y4 w3 y3 z5 J5 S0
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact k5g (z:=q) (Nb q gate.crossEven73x77) (HA q (le_refl 0)) (cOR q (by simpa only [q,y0] using prices)) (bm8 q (by simpa only [q,y0] using prices)) a13 y6 y5 z7 z8 p5 h7 (ugj q badL) y1 z3 y2 z9 y4 y7 z1 y3 z5 y9 h8 D3 j2
theorem l3s {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have C9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a30:=amC q fine512
 have z4:=TZ q b.kJ
 have h9:=ue8 q r.r3
 have z6:=TC q b.kM
 have w5:=ud8 q r.r0
 have w6:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have w1:=ueE q r.r6
 have p5:=um3 q jS
 have h7:=un3 q mn
 have z0:=QY q band.cc
 have y1:=Tq q r.dn
 have X3:=ujr q C9
 have j0:=HA q r.tn
 have j5:=ugu q r.ht
 have y2:=udy q r.un
 have w7:=ufd q r.ha
 have w9:=ufe q r.sn
 have z9:=um6 q kO
 have y4:=TM q b.p9
 have y7:=OS q b.lH
 have w3:=UK q b.p8
 have p2:=QG q band.xx
 have y8:=Ql q b.kU
 have j8:=ug5 q rfl
 have y3:=Ss q b.n0
 have z5:=O2 q b.n1
 have y9:=Ot q b.n3
 have h8:=f9D q prices
 have J5:=hLA q prices
 have S0:=hLB q prices
 have D4:=fsK q prices
 have Q6:=hMM q prices
 have j2:=eey q prices
 have G1:=aK2 q band
 have K0:=hKF q
 constructor
 ·by_contra! jR
  exact i6D (z:=q) (⟨⟨Np q b.hz,a8P q gate.aq6⟩,⟨irl q gate.a2c,⟨payRN0h512A q prices,proofY441 q jR⟩⟩⟩) (bFa q prices) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (HA q r.tn) (iik q prices) (bFU q gate.aF6) (aba q gate.crossFour68) a19 (aPf q (w2 mv.dn jR)) (btl q band) (ana q mv.dn mv.tn (w2 mv.dn jR)) (NT q gate.nqFour76) (bm8 q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) z0 G1 (Lc q gate.crossFour73) z4 h9 w5 w6 w1 p5 h7 (ahl q mv.dn mv.tn (w2 mv.dn jR)) y1 j5 y2 w7 w9 z9 y4 y7 y8 y3 z5 y9 h8 j2
 ·by_contra! jR
  exact i6E (z:=q) (bm8 q prices) a19 z4 z6 y6 y5 p5 h7 (ugb q jR) y1 j0 y2 z9 y4 w3 y8 z5 y9 h8 j2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact i6F (z:=q) (bFa q prices) (emV q prices) (fGw q prices) a19 (Vj q b.p12) (f6i q prices) (ujf q b.mI) (VB q b.lH) (f6j q prices) (acQ q geo.tr.1) (bP3 q band) y3 (f5P q prices) (bm8 q prices) (f5Q q prices) (VJ q b.r0) (uiY q bound) y7 a30 z4 z6 y6 y5 p5 h7 z0 y1 X3 j0 y2 z9 y4 w3 p2 y8 j8 z5 y9 h8 J5 S0 D4 Q6 j2 G1 K0 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have a17:=aek q z2
   have a30:=amC q fine512
   have z4:=TZ q b.kJ
   have h9:=ue8 q r.r3
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have w1:=ueE q r.r6
   have p5:=um3 q jS
   have h7:=un3 q mn
   have G3:=ury q ri
   have j4:=uft q boost0
   have z0:=QY q band.cc
   have y1:=Tq q r.dn
   have S6:=uiY q bound
   have L3:=uid q gm
   have H4:=ug3 q jn
   have J4:=umJ q ln
   have h0:=uge q lm
   have z9:=um6 q kO
   have y4:=TM q b.p9
   have y7:=OS q b.lH
   have w3:=UK q b.p8
   have p2:=QG q band.xx
   have y8:=Ql q b.kU
   have y3:=Ss q b.n0
   have y9:=Ot q b.n3
   have G5:=hLj q prices
   have D4:=fsK q prices
   have Q6:=hMM q prices
   have j2:=eey q prices
   have G1:=aK2 q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact i6G (z:=q) (⟨uz4 q r.r5,ihK q band⟩) (az4 q z2) (bFa q prices) (emV q prices) (avc q z2) (HA q r.tn) (anK q z2) (am8 q z2) (cpX q band) (ilS q prices) (fGw q prices) (Sm q b.lG) (afG q geo.tr.2) (af5 q z2) (f6i q prices) (i2m q prices) (f6j q prices) (acQ q geo.tr.1) (bP3 q band) (TC q b.kM) (Vj q b.p12) (O2 q b.n1) (ujf q b.mI) (VB q b.lH) (f5P q prices) (ufd q r.ha) (ufe q r.sn) (anP q bad4) (uiE q gn) (f5Q q prices) (bm8 q prices) (bdD q geo.tr.1) (aiR q bad3) (ain q bad6) (aiI q bad7) a17 a30 z4 h9 w5 w6 w1 p5 h7 G3 j4 z0 y1 S6 L3 H4 J4 h0 z9 y4 y7 w3 p2 y8 y3 y9 G5 D4 Q6 j2 G1
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have a17:=aek q z2
   have a20:=ajC q gate.wr72
   have a30:=amC q fine512
   have z4:=TZ q b.kJ
   have h9:=ue8 q r.r3
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have w1:=ueE q r.r6
   have p5:=um3 q jS
   have j4:=uft q boost0
   have y1:=Tq q r.dn
   have j0:=HA q r.tn
   have S7:=ulq q jt
   have y2:=udy q r.un
   have L4:=uiE q gn
   have w8:=RL q band.cap
   have h0:=uge q lm
   have z9:=um6 q kO
   have y4:=TM q b.p9
   have y7:=OS q b.lH
   have p2:=QG q band.xx
   have y8:=Ql q b.kU
   have y3:=Ss q b.n0
   have G5:=hLj q prices
   have D4:=fsK q prices
   have j2:=eey q prices
   by_contra! jR
   exact i6H (z:=q) (bFa q prices) (emV q prices) (un3 q (by have v75:=band.mn;norm_num at v75;exact v75)) (Sx q gate.short41b) (ufd q r.ha) (ufe q r.sn) (Ot q b.n3) (w0 q fit.range) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a17 a20 a30 z4 h9 w5 w6 w1 p5 (ugM q jR) j4 y1 j0 S7 y2 L4 w8 h0 z9 y4 y7 p2 y8 y3 G5 D4 j2
theorem jUA {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have K8:=(band.cut64x73 rfl).2
 have h5:=band.triple64x73 rfl
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a65:=aE6 q h5
 have z4:=TZ q b.kJ
 have z6:=TC q b.kM
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have z7:=VJ q b.r0
 have z8:=uiz q b.r3
 have p3:=ume q jS
 have S5:=uph q mn
 have D7:=usm q K8
 have X2:=u1h q b.cor
 have z0:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have w8:=RL q band.cap
 have z9:=um6 q kO
 have y4:=TM q b.p9
 have y7:=OS q b.lH
 have w3:=UK q b.p8
 have z1:=uhS q b.mI
 have p2:=QG q band.xx
 have y8:=Ql q b.kU
 have j8:=ug5 q rfl
 have y3:=Ss q b.n0
 have z5:=O2 q b.n1
 have y9:=Ot q b.n3
 have L5:=eBN q (by simpa only [q,y0] using prices)
 have J9:=ds1 q (by simpa only [q,y0] using prices)
 have X7:=lTo q (by simpa only [q,y0] using prices) rfl
 have J6:=hKX q (by simpa only [q,y0] using prices)
 have H1:=hMz q (by simpa only [q,y0] using prices)
 have J3:=hMS q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  exact k5h (z:=q) a19 a65 z4 z6 y6 y5 p3 (ugS q jR) z0 y1 z3 y2 w8 z9 y4 w3 y3 y9 L5
 ·by_contra! jR
  exact k5i (z:=q) (ajC q gate.wr72) (cOh q (by simpa only [q,y0] using prices)) (bX8 q (by simpa only [q,y0] using prices)) (O2 q b.n1) (bQd q (by simpa only [q,y0] using prices)) a9 a65 z4 z6 y6 y5 p3 (uf9 q jR) z0 y1 z3 y2 w8 z9 y4 w3 p2 y3 J9 J6 H1
 ·by_contra! jR
  exact k5j (z:=q) (bX8 q (by simpa only [q,y0] using prices)) z7 w8 y7 p2 y8 z5 (bQd q (by simpa only [q,y0] using prices)) (enw q (by simpa only [q,y0] using prices)) a65 (b1y q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a12 a13 (ahs q jR) z4 z6 y6 y5 p3 z0 y1 z3 y2 z9 y4 w3 y3 y9 H1 J3
 ·by_contra! jR
  exact k5k (z:=q) (aba q gate.crossFour68) (bN4 q (by simpa only [q,mul_zero,add_zero] using prices)) (crP q (by simpa only [q,mul_zero,add_zero] using prices)) (cOh q (by simpa only [q,y0] using prices)) (cbo q (by simpa only [q,mul_zero,add_zero] using prices)) (emZ q (by simpa only [q,y0] using prices)) (QG q band.xx) (ds1 q (by simpa only [q,y0] using prices)) (avH q band) (aJK q band) a19 y8 y9 H1 (bcL q band) (ad7 q gate.cross22) (Np q b.hz) (NT q gate.nqFour76) a9 a20 a65 z4 z6 y6 y5 p3 (ugA q jR) z0 y1 z3 y2 w8 z9 y4 w3 y3 L5 J6
 ·by_contra! jR
  exact k5l (z:=q) (bX8 q (by simpa only [q,y0] using prices)) (bQd q (by simpa only [q,y0] using prices)) S5 (b1y q (by simpa only [q,y0] using prices)) (auj q band) (avf q band) (bm4 q band) a12 z0 a65 L5 (Lc q gate.crossFour73) a13 z4 z6 y6 y5 p3 D7 (ugL q jR) y1 z3 y2 w8 z9 y4 w3 p2 y8 y3 J9 H1
 ·by_contra! jR
  exact k5m (z:=q) (bX8 q (by simpa only [q,y0] using prices)) (RL q band.cap) (HA q (le_refl 0)) z5 (enw q (by simpa only [q,y0] using prices)) p2 (bQd q (by simpa only [q,y0] using prices)) (bN4 q (by simpa only [q,mul_zero,add_zero] using prices)) (iea q (by simpa only [q,mul_zero,add_zero] using spprices)) (Nb q gate.crossEven73x77) z7 y7 a65 (b1y q (by simpa only [q,y0] using prices)) y9 L5 (asv q gate.crossEven75) a12 a13 z4 z6 y6 y5 p3 (ugK q jR) z0 y1 z3 y2 z9 y4 w3 y8 y3 H1 J3
 ·by_contra! jR
  exact k5n (z:=q) (cbo q (by simpa only [q,mul_zero,add_zero] using prices)) (bX8 q (by simpa only [q,y0] using prices)) z7 (HA q (le_refl 0)) y7 p2 J9 (enw q (by simpa only [q,mul_zero,add_zero] using prices)) (Nb q gate.crossEven73x77) a65 (b1y q (by simpa only [q,y0] using prices)) a12 z4 z6 y6 y5 p3 (ugJ q jR) z0 y1 z3 y2 w8 z9 y4 w3 y3 y9 L5 H1 J3
 ·by_contra! jR
  exact k4o (z:=q) (aba q gate.crossFour68) (cOh q (by simpa only [q,y0] using prices)) p2 y8 (bN4 q (by simpa only [q,mul_zero,add_zero] using prices)) (fDK q (by simpa only [q,y0] using spprices)) (fDL q (by simpa only [q,y0] using spprices)) (aIH q band) (auK q band) (aJK q band) (aF7 q band) (duY q band) a19 y9 H1 (auj q band) (avf q band) a9 a20 a65 z4 z6 y6 y5 p3 (ugC q jR) z0 y1 z3 y2 w8 z9 y4 w3 y3 L5 J6
 ·by_contra! jR
  exact k4p (z:=q) (Nb q gate.crossEven73x77) (bN4 q (by simpa only [q,mul_zero,add_zero] using prices)) (usm q K8) (bX8 q (by simpa only [q,y0] using prices)) (Ot q b.n3) (eBN q (by simpa only [q,y0] using prices)) (aE6 q h5) a13 y6 y5 z7 z8 p3 S5 X2 (ugE q jR) y1 z3 y2 z9 y4 y7 z1 y3 z5 H1 J3
 ·by_contra! jR
  exact lDh (z:=q) (cOh q (by simpa only [q,y0] using prices)) (cbo q (by simpa only [q,y0] using prices)) L5 (ad7 q gate.cross22) (bN4 q (by simpa only [q,y0] using prices)) z8 z1 (Np q b.hz) (fx9 q (by simpa only [q,y0] using prices)) (b1y q (by simpa only [q,y0] using prices)) z0 p2 (aba q gate.crossFour68) (a9f q band) a19 a65 z4 z6 y6 y5 z7 p3 S5 D7 (ugB q jR) y1 z3 y2 z9 y4 y7 y3 y9 J9 H1
 ·by_contra! jR
  have H2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have L2:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact k4q (z:=q) (⟨cOh q (by simpa only [q,y0] using prices),⟨Np q b.hz,fIU q gate.apT⟩⟩) (amy q H2) (ad7 q gate.cross22) a19 H1 (VB q b.lH) (ezU q (by simpa only [q,y0] using prices)) (bQd q (by simpa only [q,y0] using prices)) p3 S5 D7 (HA q le_rfl) (acQ q geo.tr.1) (afG q geo.tr.2) (aIH q band) (amY q b.n3 H2) y8 z5 (fx9 q (by simpa only [q,y0] using prices)) (i19 q (by simpa only [q,y0] using spprices)) a9 a20 a65 z4 z6 y6 y5 (ajp q b.n3 j6) z0 y1 z3 y2 z9 y4 w3 p2 j8 y3 L5 J9 X7 J6
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact k4r (z:=q) (⟨cbF q gate.aDA,payRN11h64A q (by simpa only [q,y0] using prices)⟩) (cbo q (by simpa only [q,mul_zero,add_zero] using prices)) (bX8 q (by simpa only [q,y0] using prices)) z4 z6 (fDK q (by simpa only [q,y0] using spprices)) (fDL q (by simpa only [q,y0] using spprices)) (auK q band) (bcL q band) (bN4 q (by simpa only [q,mul_zero,add_zero] using prices)) (abq q gate.crossRear9) (NT q gate.nqFour76) (crP q (by simpa only [q,mul_zero,add_zero] using prices)) (umf q badR) (bQd q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a12 z5 (b1y q (by simpa only [q,y0] using prices)) z0 p2 L5 (a9f q band) a13 a65 y6 y5 z7 z8 p3 S5 D7 (ugj q badL) y1 z3 y2 z9 y4 y7 z1 y3 y9 J9 H1 J3
theorem i9S {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (hHeavy:0<=heavy) (hL81:heavy<=x 5) (w:uiR .a 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have h5:=band.triple64x73 rfl
 have a8:=afA q gate.cross15
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a35:=aAe q fit.volume
 have a65:=aE6 q h5
 have z4:=TZ q b.kJ
 have h9:=ue8 q r.r3
 have z6:=TC q b.kM
 have w5:=ud8 q r.r0
 have w6:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have w1:=ueE q r.r6
 have p3:=ume q jS
 have z0:=QY q band.cc
 have y1:=Tq q r.dn
 have j5:=ugu q r.ht
 have y2:=udy q r.un
 have w7:=ufd q r.ha
 have w8:=RL q band.cap
 have w9:=ufe q r.sn
 have z9:=um6 q kO
 have y4:=TM q b.p9
 have y7:=OS q b.lH
 have w3:=UK q b.p8
 have p2:=QG q band.xx
 have y3:=Ss q b.n0
 have z5:=O2 q b.n1
 have y9:=Ot q b.n3
 have K5:=fx9 q prices
 have J6:=hKX q prices
 have Q0:=lUL q prices
 have H1:=hMz q prices
 have J3:=hMS q prices
 have Q3:=fxt q prices
 have Q5:=hMK q prices
 have Q7:=hNx q prices
 constructor
 ·by_contra! jR
  exact i6I (z:=q) (⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩) (TC q b.kM) (crP q prices) (emZ q prices) (aeZ q gate.crossPlus73) (bN4 q prices) (ezh q band) (auK q band) (aJK q band) (ana q mv.dn mv.tn (w2 mv.dn jR)) (cbo q prices) (ezU q prices) (bQd q prices) (NT q gate.nqFour76) (w0 q fit.range) (ezN q prices) (b1y q prices) (Sx q gate.short41b) y1 w3 (Ql q b.kU) y9 H1 (w4 q fit.low) (i2e q prices) a8 (avH q band) (b1n q band) a10 (Lc q gate.crossFour73) a35 a65 z4 h9 w5 w6 w1 p3 (ahl q mv.dn mv.tn (w2 mv.dn jR)) z0 j5 y2 w7 w9 z9 y4 y7 p2 y3 z5 K5 Q0
 ·by_contra! jR
  exact i6J (z:=q) (emZ q prices) (ds1 q prices) w8 (crP q prices) (cbo q prices) (bQd q prices) (ad7 q gate.cross22) (is9 q prices) j5 (Ql q b.kU) (aIH q band) (NT q gate.nqFour76) (Sx q gate.short41b) (ezU q prices) (aMM q band) (cwk q band) (cT3 q band) (avH q band) (aJK q band) a8 a65 z4 z6 y6 y5 p3 (ugb q jR) z0 y1 y2 z9 y4 w3 p2 z5 y9 J6 Q0 H1 J3
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact i6K (z:=q) (emU q prices) (fEy q prices) (HA q r.tn) (crP q prices) (auK q band) (Ql q b.kU) (f5Y q prices) (Vj q b.p12) (uoP q b.r1) y7 (ezN q prices) (f5Z q prices) (uwd q b.r2) (VJ q b.r0) (by change (384+((-3)*q.x15+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [(band.cut64x73 rfl).2]) (VB q b.lH) (by have D6:=band.mn;norm_num at D6;change (128+((-1)*q.x15+2*q.x18))<=0;dsimp only [q];linarith only [D6]) (ujf q b.mI) (uhS q b.mI) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (auj q band) (avf q band) (bm4 q band) (ezk q band) (cwm q band) J6 (ds1 q prices) a65 z4 z6 y6 y5 p3 z0 y1 y2 w8 z9 y4 w3 p2 y3 z5 y9 K5 Q0 H1 J3 Q3 Q5 Q7 (utf q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have z2:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have h5:=band.triple64x73 rfl
   have a17:=aek q z2
   have a65:=aE6 q h5
   have z4:=TZ q b.kJ
   have h9:=ue8 q r.r3
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have p3:=ume q jS
   have G3:=ury q ri
   have j4:=uft q boost0
   have z0:=QY q band.cc
   have y1:=Tq q r.dn
   have S6:=uiY q bound
   have L3:=uid q gm
   have H4:=ug3 q jn
   have h0:=uge q lm
   have z9:=um6 q kO
   have y4:=TM q b.p9
   have w3:=UK q b.p8
   have p2:=QG q band.xx
   have y3:=Ss q b.n0
   have z5:=O2 q b.n1
   have y9:=Ot q b.n3
   have Q5:=hMK q prices
   have Q7:=hNx q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact i6L (z:=q) (⟨⟨⟨proofI11100_15751_410000000_8600_2814_42500_0_0 q badF,⟨proofI11100_15751_410000000_9400_1629_42500_0_0 q badD,proofK22H22X1 q jn fail80⟩⟩,⟨proofK26H26X1 q jn fail80,⟨proofK29H29X1 q jn fail80,uz4 q r.r5⟩⟩⟩,⟨⟨cuB q bad10,⟨cPx q fail80,payRN12h64A q prices⟩⟩,⟨payRN8h64A q prices,⟨payTN3h64AT q rich80,proofY299 q hL81⟩⟩⟩⟩) (idK q rich80) (bN4 q prices) (auL q z2) (emU q prices) (fEy q prices) (bX8 q prices) (bcx q bad4) (az5 q z2) (aMZ q z2) (aHe q z2) (aHf q z2) (NT q gate.nqFour76) (aF7 q band) (anK q z2) (am8 q z2) (crP q prices) (cbo q prices) (if0 q prices) (a2a q z2) (aJK q band) (bcL q band) (RL q band.cap) (auK q band) (aIH q band) (afG q geo.tr.2) (bAe q mv.Ov.sh) (uk5 q r.r7) (HA q r.tn) (ds1 q prices) (bQd q prices) (ezN q prices) (b1y q prices) (f5Y q prices) (uhS q b.mI) (i2k q prices) (Sm q b.lG) (f5Z q prices) (af5 q z2) (ap8 q bad8) (fxt q prices) (Ql q b.kU) (uiE q gn) (aGa q bad9) (ara q bad5) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (avf q band) (bm4 q band) (ezk q band) (cwm q band) (a9f q band) (TC q b.kM) (ueE q r.r6) (OS q b.lH) (ain q bad6) (i2f q prices) (Vj q b.p12) (ujf q b.mI) (VB q b.lH) (umJ q ln) (i2g q prices) (ufd q r.ha) (ufe q r.sn) (by have D6:=band.mn;norm_num at D6;change (128+((-1)*q.x15+2*q.x18))<=0;dsimp only [q];linarith only [D6]) (by change (384+((-3)*q.x15+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [(band.cut64x73 rfl).2]) (bdD q geo.tr.1) (dD2 q band) (aiR q bad3) (aiI q bad7) a17 a65 z4 h9 w5 w6 p3 G3 j4 z0 y1 S6 L3 H4 h0 z9 y4 w3 p2 y3 z5 y9 Q5 Q7
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have h5:=band.triple64x73 rfl
   have a8:=afA q gate.cross15
   have a17:=aek q z2
   have a35:=aAe q fit.volume
   have a43:=aAf q fit.aoy
   have a65:=aE6 q h5
   have z4:=TZ q b.kJ
   have h9:=ue8 q r.r3
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have w1:=ueE q r.r6
   have p3:=ume q jS
   have j4:=uft q boost0
   have z0:=QY q band.cc
   have y1:=Tq q r.dn
   have S7:=ulq q jt
   have j5:=ugu q r.ht
   have y2:=udy q r.un
   have L4:=uiE q gn
   have w7:=ufd q r.ha
   have h0:=uge q lm
   have w9:=ufe q r.sn
   have z9:=um6 q kO
   have y4:=TM q b.p9
   have y7:=OS q b.lH
   have y3:=Ss q b.n0
   have y9:=Ot q b.n3
   have Q3:=fxt q prices
   by_contra! jR
   exact i6M (z:=q) (aba q gate.crossFour68) (TC q b.kM) (bN4 q prices) (cOh q prices) (emU q prices) (QG q band.xx) (eBN q prices) a8 a17 a35 a43 a65 z4 h9 w5 w6 w1 p3 (ugM q jR) j4 z0 y1 S7 j5 y2 L4 w7 h0 w9 z9 y4 y7 y3 y9 Q3
theorem mIL {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.bEN 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19) (x 23)) (w:upH .even 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):aei x z:=by
 obtain⟨joint,cr,band,⟨flat,OZ⟩,prices⟩:=aux.2.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have kO:aNE .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have h4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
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
 have fine512:=band.fine512 (by decide)
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a30:=amC q fine512
 have z4:=TZ q b.kJ
 have z6:=TC q b.kM
 have p0:=Vj q b.p12
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have z7:=VJ q b.r0
 have j3:=uoP q b.r1
 have z8:=uiz q b.r3
 have p6:=um4 q jS
 have j9:=unM q mn
 have K2:=eiy q le
 have z0:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have j0:=HA q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have y4:=TM q b.p9
 have y7:=OS q b.lH
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have X5:=uuE q rfl
 have j8:=ug5 q rfl
 have y3:=Ss q b.n0
 have y9:=Ot q b.n3
 have H7:=ceD q (by simpa only [q,y0] using prices)
 have K3:=i8I q (by simpa only [q,y0] using prices)
 have L6:=eBX q (by simpa only [q,y0] using prices)
 have K4:=lSC q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have J2:=lTF q (by simpa only [q,y0] using prices) rfl
 have G8:=lTI q (by simpa only [q,y0] using prices) rfl
 have h3:=fxj q (by simpa only [q,y0] using prices)
 have L9:=hNa q (by simpa only [q,y0] using prices)
 have H6:=hNl q (by simpa only [q,y0] using prices)
 have Q8:=hNz q (by simpa only [q,y0] using prices)
 have H3:=uwv q h4
 have J0:=u4T q geo.tr.1
 have D5:=uyj q geo.tr.1
 have J7:=aK3 q band
 constructor
 ·by_contra! jR
  exact k4s (z:=q) (bFr q (by simpa only [q,y0] using prices)) (Sx q gate.short41b) (bX9 q (by simpa only [q,y0] using prices)) (Ss q b.n0) L9 a8 a10 a30 y6 y5 z7 z8 p6 (ugS q jR) z0 y1 z3 y2 y4 y7 z1 j8 y9 H7 L6 J2
 ·by_contra! jR
  exact k4t (z:=q) (ajC q gate.wr72) (blY q (by simpa only [q,y0] using prices)) (bX9 q (by simpa only [q,y0] using prices)) (ceD q (by simpa only [q,y0] using prices)) (afA q gate.cross15) (bdM q (by simpa only [q,y0] using prices)) (dFn q (by simpa only [q,y0] using prices)) j0 y3 (O2 q b.n1) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (bHq q (by simpa only [q,y0] using prices)) (f5k q (by simpa only [q,y0] using prices)) a9 a30 y6 y5 z7 z8 p6 j9 (uf9 q jR) y1 z3 y2 y4 y7 z1 y8 j8 K3 L6 J2 G8
 ·by_contra! jR
  exact k4u (z:=q) (⟨⟨⟨⟨p0,⟨HA q (le_refl 0),blY q (by simpa only [q,y0] using prices)⟩⟩,⟨⟨y4,VB q b.lH⟩,⟨dw2 q gate.blH,payVZ813 q (by simpa only [q,y0] using prices)⟩⟩⟩,(by rcases gate.crossEven75x77 with q81|q81;left;exact proofY178 q q81;right;exact proofY179 q q81)⟩,⟨(by rcases geo.degrees.first with q81|q81;left;exact proofY136 q (by have ht81:=q81;unfold lZ.aQN at ht81;dsimp only[q];linarith only[ht81]);right;exact proofY137 q (by have ht81:=q81;unfold lZ.aQO at ht81;dsimp only[q];linarith only[ht81])),(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81)⟩⟩) (crq q (by simpa only [q,y0] using prices)) (bFr q (by simpa only [q,y0] using prices)) (aK4 q band) z6 z0 (Nb q gate.crossEven73x77) (acQ q geo.tr.1) (afG q geo.tr.2) (O2 q b.n1) (bdM q (by simpa only [q,y0] using prices)) J7 a13 y3 L9 (b1r q (by simpa only [q,y0] using prices)) a12 a30 (ahs q jR) y6 y5 z7 j3 z8 p6 j9 y1 z3 y2 y7 z1 y8 y9 L6 h3 H6
 ·by_contra! jR
  exact k4v (z:=q) (blY q (by simpa only [q,y0] using prices)) (O2 q b.n1) z0 (bdM q (by simpa only [q,y0] using prices)) (dFn q (by simpa only [q,y0] using prices)) (aK4 q band) a30 H7 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (bHq q (by simpa only [q,y0] using prices)) (dEr q (by simpa only [q,y0] using prices)) a9 a20 y6 y5 z7 z8 p6 j9 (ugA q jR) y1 z3 y2 y4 y7 z1 y8 j8 y3 L6 J2 H6
 ·by_contra! jR
  exact k4w (z:=q) (Nb q gate.crossEven73x77) (HA q (le_refl 0)) (blY q (by simpa only [q,y0] using prices)) (O2 q b.n1) (ceD q (by simpa only [q,y0] using prices)) z0 (aK4 q band) (a2x q band) (dFb q (by simpa only [q,y0] using prices)) (abq q gate.crossRear9) (bdM q (by simpa only [q,y0] using prices)) a12 a13 a30 y4 h3 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (bHq q (by simpa only [q,y0] using prices)) (b1r q (by simpa only [q,y0] using prices)) a9 (Lc q gate.crossFour73) y6 y5 z7 j3 z8 p6 j9 (ugL q jR) y1 z3 y2 y7 z1 y8 X5 y3 L6 K4 H6
 ·by_contra! jR
  exact k4x (z:=q) (HA q (le_refl 0)) (crq q (by simpa only [q,y0] using prices)) (blY q (by simpa only [q,y0] using prices)) z4 z6 p0 (uwd q b.r2) (u3r q ri) z0 y4 (ujf q b.mI) H6 (dFb q (by simpa only [q,y0] using prices)) (f6O q (by simpa only [q,y0] using prices)) (abq q gate.crossRear9) (bFr q (by simpa only [q,y0] using prices)) (acQ q geo.tr.1) (afG q geo.tr.2) (a2x q band) (by cases flat with | false=>right;exact(by have e:=OZ ⟨-32800000,-100400000,400000,50000000,-400000,-400000,600000000,100000000,-49600000,49600000,49600000,-99200000⟩ ⟨(by intro hh;decide),Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩;norm_num [T60.acF.total] at e;change (131072248+((-3000)*q.cr+((-500)*q.joint+((-1)*q.x10+((-2)*q.x14+((-496)*q.x15+((-248)*q.x16+((-374)*q.x17+(249*q.x18+(121*q.x19+((-248)*q.x27+((-500)*q.x4+((-336)*q.x5+(502*q.x6+248*q.x8))))))))))))))<=0;dsimp only [q];linarith only [e]) | true=>left;exact(by have e:=OZ ⟨-100000000,-100000000,25000000,25000000,0,-25000000,600000000,0,0,0,-50000000,0⟩ ⟨(by intro hh;cases hh),Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩;norm_num [T60.acF.total] at e;change (1048576+((-48)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(1*q.x18+(1*q.x19+(4*q.x27+((-8)*q.x4+8*q.x6))))))))))<=0;dsimp only [q];linarith only [e])) L9 (Nb q gate.crossEven73x77) (bdM q (by simpa only [q,y0] using prices)) (O2 q b.n1) (bHq q (by simpa only [q,y0] using prices)) (b1r q (by simpa only [q,y0] using prices)) J7 a12 a13 a30 y6 y5 z7 j3 z8 p6 j9 (ugK q jR) y1 z3 y2 y7 z1 y8 y3 y9 h3
 ·by_contra! jR
  exact k5y (z:=q) (⟨⟨⟨z6,p0⟩,⟨bX9 q (by simpa only [q,y0] using prices),⟨O2 q b.n1,payVZ813 q (by simpa only [q,y0] using prices)⟩⟩⟩,⟨(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩),(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81)⟩⟩) (HA q (le_refl 0)) (crq q (by simpa only [q,y0] using prices)) (blY q (by simpa only [q,y0] using prices)) L9 (bHq q (by simpa only [q,y0] using prices)) (aK4 q band) (a2x q band) (bFr q (by simpa only [q,mul_zero,add_zero] using prices)) (Nb q gate.crossEven73x77) (ifL q (by simpa only [q,mul_zero,add_zero] using prices)) (bdM q (by simpa only [q,y0] using prices)) j3 z0 y3 (b1r q (by simpa only [q,y0] using prices)) a12 a30 y6 y5 z7 z8 p6 j9 (ugJ q jR) y1 z3 y2 y4 y7 z1 y8 y9 L6 h3 H6
 ·by_contra! jR
  exact k5z (z:=q) (blY q (by simpa only [q,y0] using prices)) a11 j9 y8 (bdM q (by simpa only [q,y0] using prices)) (by have e:=OZ ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,Or.inl rfl⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.acF.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) a8 (dEr q (by simpa only [q,y0] using prices)) a9 a19 a30 y6 y5 z7 z8 p6 (ugC q jR) z0 y1 z3 y2 y4 y7 z1 j8 y3 H7 L6 J2
 ·by_contra! jR
  exact k5A (z:=q) (Nb q gate.crossEven73x77) (bFr q (by simpa only [q,y0] using prices)) (crq q (by simpa only [q,y0] using prices)) (blY q (by simpa only [q,y0] using prices)) (bX9 q (by simpa only [q,y0] using prices)) (O2 q b.n1) (fxj q (by simpa only [q,y0] using prices)) a12 a30 y9 (bHq q (by simpa only [q,y0] using prices)) (b1r q (by simpa only [q,y0] using prices)) K2 J0 a9 a10 a13 a19 p0 y6 y5 z7 j3 z8 p6 j9 (ugE q jR) z0 y1 j0 z3 y2 y4 y7 z1 y8 j8 y3 K4 J2 L9 H6 J7 D5
 ·by_contra! jR
  exact lDi (z:=q) (bFr q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (blY q (by simpa only [q,y0] using prices)) (bX9 q (by simpa only [q,y0] using prices)) (ceD q (by simpa only [q,y0] using prices)) (bdM q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) z7 a30 L6 a8 (dEr q (by simpa only [q,y0] using prices)) z0 a10 (Lc q gate.crossFour73) a12 a13 a19 p0 y6 y5 j3 z8 p6 j9 (ugB q jR) K2 y1 z3 y2 y4 y7 z1 y8 j8 y3 y9 J2 G8 L9 H6 Q8 H3 J0
 ·by_contra! jR
  have H2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have L2:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact k5B (z:=q) (⟨Np q b.hz,⟨payVZ8113 q (by simpa only [q,y0] using prices),proofY52 q gate.aM3⟩⟩) (Sx q gate.short41b) (blY q (by simpa only [q,y0] using prices)) (bX9 q (by simpa only [q,y0] using prices)) (azd q j6) (i2M q (by simpa only [q,y0] using prices)) (adB q gate.short63) (UK q b.p8) (bdM q (by simpa only [q,y0] using prices)) (dFn q (by simpa only [q,y0] using prices)) (f6O q (by simpa only [q,y0] using prices)) K3 (i2N q (by simpa only [q,y0] using prices)) a20 j0 a30 (f5k q (by simpa only [q,y0] using prices)) (O2 q b.n1) (dEr q (by simpa only [q,y0] using prices)) J7 a9 z4 z6 y6 y5 z7 p6 j9 (ajp q b.n3 j6) y1 z3 y2 y4 y7 y8 j8 y3 L6 J2 G8 H6
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact k5C (z:=q) (HA q (le_refl 0)) (crq q (by simpa only [q,y0] using prices)) (blY q (by simpa only [q,y0] using prices)) (bX9 q (by simpa only [q,y0] using prices)) (O2 q b.n1) p0 y6 z7 j3 p6 j9 (bHq q (by simpa only [q,y0] using prices)) (bdM q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (bFr q (by simpa only [q,y0] using prices)) J0 a13 y9 a12 a30 y5 z8 (umf q badR) (ugj q badL) z0 y1 z3 y2 y4 y7 z1 y8 j8 y3 J2 h3 L9 H6
theorem l2P {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,prices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have h4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.Xd with e|e
  ·left
   unfold lZ.ut8 at e
   linear_combination e
  ·right
   unfold lZ.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.Ov.fst with e|e
  ·left
   linear_combination e+mv.Ov.low
  ·right
   linear_combination e+3*mv.Ov.low
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have a8:=afA q gate.cross15
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a21:=dGK q fit.aUZ
 have a30:=amC q fine512
 have a35:=aAe q fit.volume
 have z4:=TZ q b.kJ
 have z6:=TC q b.kM
 have p0:=Vj q b.p12
 have w5:=ud8 q r.r0
 have w6:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have w1:=ueE q r.r6
 have p1:=uk5 q r.r7
 have p6:=um4 q jS
 have j9:=unM q mn
 have H5:=u3r q ri
 have y1:=Tq q r.dn
 have j5:=ugu q r.ht
 have y2:=udy q r.un
 have L0:=ujs q r.ixn
 have w7:=ufd q r.ha
 have w9:=ufe q r.sn
 have y4:=TM q b.p9
 have y7:=OS q b.lH
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have y3:=Ss q b.n0
 have z5:=O2 q b.n1
 have y9:=Ot q b.n3
 have H7:=ceD q prices
 have G7:=hLx q prices
 have h3:=fxj q prices
 have C0:=lU9 q prices
 have Q2:=fxs q prices
 have L9:=hNa q prices
 have H6:=hNl q prices
 have Q8:=hNz q prices
 have L1:=uwu q fst
 have H3:=uwv q h4
 have C2:=lQ6 q geo.tr.1
 constructor
 ·by_contra! jR
  exact i6N (z:=q) (uz4 q r.r5) (blY q prices) (bX9 q prices) H7 (dFb q prices) (dFn q prices) (atm q r.r1) (ana q mv.dn mv.tn (w2 mv.dn jR)) (acQ q geo.tr.1) z5 (NT q gate.nqFour76) (aZP q mv.dn mv.tn (w2 mv.dn jR)) y4 y9 (bHq q prices) (i2O q prices) (bdM q prices) (aW0 q band) a10 (Lc q gate.crossFour73) a30 w5 w6 y5 w1 p1 p6 j9 (ahl q mv.dn mv.tn (w2 mv.dn jR)) y1 j5 y2 w7 w9 y7 z1 y8 y3 L9 Q8
 ·by_contra! jR
  exact i6O (z:=q) (bFr q prices) (blY q prices) (bX9 q prices) (ceD q prices) (bdM q prices) (VJ q b.r0) (uiz q b.r3) a30 z5 (HA q mv.tn) (bHq q prices) a8 a19 y6 y5 w1 p1 p6 j9 (ugb q jR) H5 y1 j5 y2 L0 y4 y7 z1 y8 y9 G7 H6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact i6P (z:=q) (bFr q prices) (Sx q gate.short41b) (crq q prices) (fER q prices) (afA q gate.cross15) (aar q gate.cross3) (HA q r.tn) (eBX q prices) (Nb q gate.crossEven73x77) (b1r q prices) (ezJ q prices) (QY q band.cc) (f5R q prices) (bdM q prices) (VJ q b.r0) (uiz q b.r3) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (ue8 q r.r3) w6 (uft q boost0) (uiY q bound) w7 w9 (u3s q boostT) w5 (atm q r.r1) (aS5 q band) a10 a13 a21 a30 a35 z4 z6 p0 y6 y5 w1 p1 p6 j9 y1 y2 L0 y4 y7 z1 y8 y3 z5 y9 H7 h3 C0 Q2 H6 L1 H3 C2 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.Ov.fst with e|e
    ·left
     linear_combination e+mv.Ov.low
    ·right
     linear_combination e+3*mv.Ov.low
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a12:=aar q gate.cross3
   have a13:=amB q gate.crossEven73
   have a17:=aek q z2
   have h9:=ue8 q r.r3
   have z6:=TC q b.kM
   have S4:=atm q r.r1
   have p0:=Vj q b.p12
   have w5:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y5:=Sm q b.lG
   have w1:=ueE q r.r6
   have p1:=uk5 q r.r7
   have p6:=um4 q jS
   have j4:=uft q boost0
   have z0:=QY q band.cc
   have y1:=Tq q r.dn
   have S6:=uiY q bound
   have L3:=uid q gm
   have y2:=udy q r.un
   have w7:=ufd q r.ha
   have H4:=ug3 q jn
   have J4:=umJ q ln
   have w9:=ufe q r.sn
   have y4:=TM q b.p9
   have y7:=OS q b.lH
   have y8:=Ql q b.kU
   have y3:=Ss q b.n0
   have z5:=O2 q b.n1
   have y9:=Ot q b.n3
   have G4:=f9y q prices
   have C1:=lVb q prices
   have Q2:=fxs q prices
   have L1:=uwu q fst
   have C3:=bb0 q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact i6Q (z:=q) (uiz q b.r3) (blY q prices) (fER q prices) (ujs q r.ixn) (am8 q z2) (crO q band) (uwd q b.r2) (uiE q gn) (Nb q gate.crossEven73x77) (auL q z2) (fGp q prices) (uge q lm) (abq q gate.crossRear9) (fDr q prices) (a2x q band) (af5 q z2) (bdM q prices) (VJ q b.r0) (amC q fine512) (f5R q prices) (unM q (by have v75:=band.mn;norm_num at v75;exact v75)) (anP q bad4) (ezJ q prices) (b1r q prices) (aiR q bad3) (ain q bad6) (aiI q bad7) a12 a13 a17 h9 z6 S4 p0 w5 y6 y5 w1 p1 p6 j4 z0 y1 S6 L3 y2 w7 H4 J4 w9 y4 y7 y8 y3 z5 y9 G4 C1 Q2 L1 C3
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a9:=aeZ q gate.crossPlus73
   have a10:=aba q gate.crossFour68
   have a17:=aek q z2
   have a43:=aAf q fit.aoy
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have w1:=ueE q r.r6
   have p1:=uk5 q r.r7
   have p6:=um4 q jS
   have j9:=unM q mn
   have j4:=uft q boost0
   have y1:=Tq q r.dn
   have S7:=ulq q jt
   have j5:=ugu q r.ht
   have y2:=udy q r.un
   have L4:=uiE q gn
   have w7:=ufd q r.ha
   have J4:=umJ q ln
   have h0:=uge q lm
   have w9:=ufe q r.sn
   have y7:=OS q b.lH
   have z1:=uhS q b.mI
   have y8:=Ql q b.kU
   have G4:=f9y q prices
   have G7:=hLx q prices
   have X9:=lUe q prices
   by_contra! jR
   exact i6R (z:=q) (fGp q prices) (ceD q prices) (fDr q prices) (bFr q prices) (uz4 q r.r5) (af5 q z2) (NT q gate.nqFour76) (a2x q band) (aar q gate.cross3) (Ss q b.n0) (eBX q prices) (bdM q prices) (dFb q prices) (atm q r.r1) (QY q band.cc) (ujf q b.mI) (ezJ q prices) (ue8 q r.r3) (uwu q fst) (uwv q h4) (bb0 q band) (uwd q b.r2) (uiY q bound) (amC q fine512) (fxs q prices) (w4 q fit.low) (w0 q fit.range) (bHq q prices) (b1r q prices) (ug3 q jn) a9 a10 a17 a43 w5 w6 w1 p1 p6 j9 (ugM q jR) j4 y1 S7 j5 y2 L4 w7 J4 h0 w9 y7 z1 y8 G4 G7 X9
theorem mIM {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.bEN 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19) (x 23))
 (w:upH .even 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):aei x z:=by
 obtain⟨joint,cr,band,⟨flat,OZ⟩,prices⟩:=aux.2.1 (by decide)
 have more15x128 : 1048576+(-2)*cr+(-1)*(x 10)+(-2)*(x 14)+(-2)*(x 15)+(-2)*(x 17)+(1)*(x 18)+(1)*(x 19)+(4)*z+(-8)*(x 4)<=0 \/ 20461964114552+(-6778784)*cr+(-200)*joint+(-14628789)*(x 10)+(-18830072)*(x 14)+(3019214)*(x 15)+(-20593272)*(x 16)+(-31922362)*(x 17)+(29810666)*(x 18)+(-88364728)*(x 19)+(-12168771)*z+(-200000000)*(x 4)+(-68755372)*(x 5)+(101764010)*(x 6)+(12168771)*(x 8)<=0:=by
  cases flat with
  | true=>left;have e:=OZ ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ ⟨(by intro h;cases h),rfl⟩;norm_num[T60.acF.total] at e;linarith only[e]
  | false=>right;have e:=OZ ⟨-65622314,-50882005,14628789,10812863,-22619106,-9415036,3389392,100,-10098994,10296636,10296636,-12168771⟩ ⟨(by intro;decide),(by (repeat first | rw[if_pos (by decide)] | rw[if_neg (by decide)]);exact ⟨rfl,rfl,rfl⟩)⟩;norm_num[T60.acF.total] at e;linarith only[e]
 let xr:ℚ:=0
 let sr:ℚ:=0
 have kO:aNE .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have S3:aZW q:=by cases flat with | false=>right;have e:=OZ ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.acF.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true=>left;have e:=OZ ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.acF.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have ht:(0:ℚ)=0:=rfl
 have h4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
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
 have h6:=band.aao (by decide)
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a28:=awn q h6
 have z4:=TZ q b.kJ
 have z6:=TC q b.kM
 have p0:=Vj q b.p12
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have z7:=VJ q b.r0
 have j3:=uoP q b.r1
 have z8:=uiz q b.r3
 have p4:=umS q jS
 have H0:=uoQ q mn
 have H5:=u3r q ri
 have z0:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have w8:=RL q band.cap
 have y4:=TM q b.p9
 have y7:=OS q b.lH
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have D8:=Np q b.hz
 have y3:=Ss q b.n0
 have z5:=O2 q b.n1
 have y9:=Ot q b.n3
 have J1:=f9L q (by simpa only [q,y0] using prices)
 have L7:=uAwQ q (by simpa only [q,y0] using prices)
 have D9:=hVM q (by simpa only [q,y0] using prices)
 have L8:=hMF q (by simpa only [q,y0] using prices)
 have j1:=hLT q (by simpa only [q,y0] using prices)
 have G0:=lVD q (by simpa only [q,y0] using prices)
 have S2:=hNv q (by simpa only [q,y0] using prices)
 have H3:=uwv q h4
 have J0:=u4T q geo.tr.1
 have D5:=uyj q geo.tr.1
 have G2:=a78 q band
 have J8:=lQB q band
 constructor
 ·by_contra! jR
  exact k5D (z:=q) a10 a19 a28 y6 y5 z7 z8 p4 (ugS q jR) z0 y1 z3 y2 y4 y7 z1 y3 y9 J1 j1
 ·by_contra! jR
  exact k5E (z:=q) (adB q gate.short63) (HA q (le_refl 0)) (b1G q (by simpa only [q,y0] using prices)) y3 (f5l q (by simpa only [q,y0] using prices)) y8 j1 z5 (aRe q band) a9 a20 a28 y6 y5 z7 z8 p4 (uf9 q jR) z0 y1 z3 y2 w8 y4 y7 z1 J1 L7 D9
 ·by_contra! jR
  exact k5F (z:=q) (⟨ujf q b.mI,⟨cbF q gate.aDA,dw2 q gate.blH⟩⟩) (byn q (by simpa only [q,y0] using prices)) (bFl q (by simpa only [q,y0] using prices)) (dEA q (by simpa only [q,y0] using prices)) D9 (VB q b.lH) (uuE q rfl) (b1G q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (dvQ q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])) (usA q geo.tr.2) (u2A q geo.tr.1) (a4O q band) (bxP q band) (aWq q band) G2 (blA q geo.tr.1) (aAY q band) (aBT q band) (HA q le_rfl) (cUz q (by simpa only [q,y0] using prices)) (ezV q (by simpa only [q,y0] using prices)) z5 H5 z4 z6 (UK q b.p8) (f6z q (by simpa only [q,y0] using prices)) S2 (ez6 q (by simpa only [q,y0] using prices)) (asv q gate.crossEven75) S3 a12 H0 y4 (cd5 q (by simpa only [q,y0] using prices)) (dEe q (by simpa only [q,y0] using prices)) w8 (dEf q (by simpa only [q,y0] using prices)) p0 y8 J1 H3 J8 a13 a28 (ahs q jR) y6 y5 z7 j3 z8 p4 z0 y1 z3 y2 y7 z1 y3 y9 L7 L8 G0
 ·by_contra! jR
  exact k5G (z:=q) (byn q (by simpa only [q,y0] using prices)) (afA q gate.cross15) a19 a28 H0 y8 (b1G q (by simpa only [q,y0] using prices)) (a8c q band) (blB q band) a9 a20 y6 y5 z7 z8 p4 (ugA q jR) z0 y1 z3 y2 w8 y4 y7 z1 y3 J1 D9 j1
 ·by_contra! jR
  exact k5H (z:=q) (Nb q gate.crossEven73x77) (Ot q b.n3) (byn q (by simpa only [q,y0] using prices)) (bFl q (by simpa only [q,y0] using prices)) (cpM q band) a28 j3 z0 J1 (abq q gate.crossRear9) (Lc q gate.crossFour73) a12 y6 y5 z7 z8 p4 H0 (ugL q jR) y1 z3 y2 w8 y4 y7 z1 y8 y3 L7 j1
 ·by_contra! jR
  exact k5I (z:=q) (ujf q b.mI) (byn q (by simpa only [q,y0] using prices)) (bFl q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (ezV q (by simpa only [q,y0] using prices)) H5 J1 (cUz q (by simpa only [q,y0] using prices)) (asv q gate.crossEven75) S3 z6 a12 H0 (VB q b.lH) (dEe q (by simpa only [q,y0] using prices)) w8 (HA q le_rfl) (dEf q (by simpa only [q,y0] using prices)) (cd5 q (by simpa only [q,y0] using prices)) p0 (f4P q (by simpa only [q,y0] using prices)) z4 y4 (UK q b.p8) z5 y8 (uwd q b.r2) H3 J8 (bdD q geo.tr.1) (aNn q geo.tr.2) (cT4 q band) (cT6 q band) (cdX q band) a13 a28 y6 y5 z7 j3 z8 p4 (ugK q jR) z0 y1 z3 y2 y7 z1 y3 y9 L7 L8 G0
 ·by_contra! jR
  exact k5J (z:=q) (Nb q gate.crossEven73x77) (uwd q b.r2) (byn q (by simpa only [q,y0] using prices)) (bFl q (by simpa only [q,y0] using prices)) H0 (abq q gate.crossRear9) (afG q geo.tr.2) (UK q b.p8) (uuE q rfl) (dvQ q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])) z4 z6 H3 H5 y4 z5 (ez6 q (by simpa only [q,y0] using prices)) (ezV q (by simpa only [q,y0] using prices)) p0 w8 y8 J1 L7 S2 (ujf q b.mI) S3 a12 a13 a28 y6 y5 z7 j3 z8 p4 (ugJ q jR) z0 y1 z3 y2 y7 z1 y3 y9 L8 G0
 ·by_contra! jR
  have K9:eup q:=by
   have e:=OZ ⟨-100000000,-168000000,50000000,34000000,-12000000,-48000000,12000000,52000000,0,0,0,28000000⟩ ⟨by intro;decide,by exact⟨rfl,rfl⟩⟩
   dsimp only [eup,RationalRows.iV,coords,dBP,RationalRows.Ct,RationalRows.coord,q]
   norm_num [T60.acF.total] at e
   linear_combination (1/2000000:ℚ)*e
  exact k5K (z:=q) (⟨⟨⟨⟨fIU q gate.apT,payRN0h128E q (by simpa only [q,y0] using prices)⟩,⟨payRN13h128E q (by simpa only [q,y0] using prices),⟨proofY47 q gate.bhL,proofY52 q gate.aM3⟩⟩⟩,⟨aWq q band,cQX q band⟩⟩,⟨bYs q band,⟨bN9 q band,bP0 q band⟩⟩⟩) (byn q (by simpa only [q,y0] using prices)) a11 (adB q gate.short63) (HA q (le_refl 0)) y8 (b1G q (by simpa only [q,y0] using prices)) (by have e:=OZ ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (blB q band) (u0O q band) a9 a20 w8 (ad7 q gate.cross22) K9 D8 (NT q gate.nqFour76) a10 a19 a28 y6 y5 z7 z8 p4 (ugC q jR) z0 y1 z3 y2 y4 y7 z1 y3 y9 J1 j1
 ·by_contra! jR
  exact k5L (z:=q) (Nb q gate.crossEven73x77) (uoP q b.r1) (abq q gate.crossRear9) (uhS q b.mI) (Np q b.hz) (O2 q b.n1) (byn q (by simpa only [q,y0] using prices)) (bFl q (by simpa only [q,y0] using prices)) (dEA q (by simpa only [q,y0] using prices)) (b1G q (by simpa only [q,y0] using prices)) a13 a28 p0 y6 y5 z7 z8 p4 H0 (ugE q jR) H5 z0 y1 z3 y2 y4 y7 y8 y3 L8 j1 S2 D5
 ·by_contra! jR
  exact lDj (z:=q) (Nb q gate.crossEven73x77) (RL q band.cap) (bFl q (by simpa only [q,y0] using prices)) (dEA q (by simpa only [q,y0] using prices)) a10 a13 a19 a28 p0 y6 y5 z7 j3 p4 H0 (ugB q jR) z0 y1 z3 y2 y4 y7 z1 y8 D8 y3 y9 L8 j1 S2 H3 J0
 ·by_contra! jR
  have H2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have L2:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact k5M (z:=q) (fIU q gate.apT) (Np q b.hz) (byn q (by simpa only [q,y0] using prices)) w8 (ad7 q gate.cross22) (b1G q (by simpa only [q,y0] using prices)) a13 (dEf q (by simpa only [q,y0] using prices)) (VB q b.lH) z1 (azd q j6) (adB q gate.short63) j1 (i2s q (by simpa only [q,y0] using prices)) H3 J0 (acQ q geo.tr.1) (afG q geo.tr.2) (aRe q band) (bdF q band) (cwo q band) (aUR q band) S3 L7 (HA q le_rfl) (f5l q (by simpa only [q,y0] using prices)) (UK q b.p8) z0 J8 (cT6 q band) a9 a20 a28 z4 z6 y6 y5 z7 p4 H0 (ajp q b.n3 j6) y1 z3 y2 y4 y7 y8 y3 z5 D9 J8 G2
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  have X0:euq q:=by
   have e:=OZ ⟨0,-175000000,50000000,37500000,-62500000,-50000000,12500000,50000000,0,0,0,0⟩ ⟨by intro;decide,by exact⟨rfl,rfl⟩⟩
   dsimp only [euq,RationalRows.iV,coords,ewx,RationalRows.Ct,RationalRows.coord,q]
   norm_num [T60.acF.total] at e
   linear_combination (1/12500000:ℚ)*e
  exact k5N (z:=q) (⟨⟨⟨uwd q b.r2,⟨H5,z5⟩⟩,⟨byn q (by simpa only [q,y0] using prices),⟨cbF q gate.aDA,payRN13h128E q (by simpa only [q,y0] using prices)⟩⟩⟩,(by rcases more15x128 with q81|q81;left;exact proofY455 q (by dsimp only[q];linarith only[q81]);right;exact proofY456 q (by dsimp only[q];linarith only[q81]))⟩) (bFl q (by simpa only [q,y0] using prices)) (hVM q (by simpa only [q,y0] using prices)) (uwv q h4) j3 (VB q b.lH) X0 z6 (abq q gate.crossRear9) (bhE q gate.cross145014) (afG q geo.tr.2) (uuE q rfl) (Nb q gate.crossEven73x77) (dvQ q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])) a12 y6 z7 p4 H0 j1 (cd5 q (by simpa only [q,y0] using prices)) p0 J0 a13 a28 y5 z8 (umf q badR) (ugj q badL) z0 y1 z3 y2 y4 y7 z1 y8 y3 y9 L7 L8 G0
theorem l2Q {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:upy x) (le:uo1 x)
 (aux:T60.bEN 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19) (x 23))
 (w:upH .even 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,band,⟨flat,OZ⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have kO:aNE .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have S3:aZW q:=by cases flat with | false=>right;have e:=OZ ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.acF.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true=>left;have e:=OZ ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.acF.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have h4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.Xd with e|e
  ·left
   unfold lZ.ut8 at e
   linear_combination e
  ·right
   unfold lZ.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.Ov.fst with e|e
  ·left
   linear_combination e+mv.Ov.low
  ·right
   linear_combination e+3*mv.Ov.low
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have h6:=band.aao (by decide)
 have a8:=afA q gate.cross15
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a21:=dGK q fit.aUZ
 have a28:=awn q h6
 have a35:=aAe q fit.volume
 have a43:=aAf q fit.aoy
 have z4:=TZ q b.kJ
 have z6:=TC q b.kM
 have p0:=Vj q b.p12
 have w5:=ud8 q r.r0
 have w6:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have w1:=ueE q r.r6
 have p1:=uk5 q r.r7
 have p4:=umS q jS
 have H0:=uoQ q mn
 have H5:=u3r q ri
 have z0:=QY q band.cc
 have y1:=Tq q r.dn
 have j0:=HA q r.tn
 have j5:=ugu q r.ht
 have y2:=udy q r.un
 have L0:=ujs q r.ixn
 have w7:=ufd q r.ha
 have w8:=RL q band.cap
 have w9:=ufe q r.sn
 have y4:=TM q b.p9
 have y7:=OS q b.lH
 have X4:=ujf q b.mI
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have y3:=Ss q b.n0
 have z5:=O2 q b.n1
 have y9:=Ot q b.n3
 have L7:=uAwQ q prices
 have G6:=hLn q prices
 have D0:=fr1 q prices
 have G9:=hLG q prices
 have Q1:=hMx q prices
 have L8:=hMF q prices
 have S2:=hNv q prices
 have K6:=blB q band
 have Q9:=u0O q band
 have L1:=uwu q fst
 have H3:=uwv q h4
 have K7:=lQ7 q band
 have C4:=lQ8 q band
 have J0:=u4T q geo.tr.1
 have C5:=aUj q geo.tr.2
 constructor
 ·by_contra! jR
  exact i6S (z:=q) (⟨⟨b1G q prices,cs8 q gate.aLp⟩,⟨irj q gate.bhL,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (em4 q prices) (ana q mv.dn mv.tn (w2 mv.dn jR)) (NT q gate.nqFour76) y9 (ez6 q prices) (f6z q prices) (i2K q prices) (aRe q band) H0 z5 (i2h q prices) (f5S q prices) (dEA q prices) (atm q r.r1) (aeZ q gate.crossPlus73) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))<=0;dsimp only [q];linarith only [mv.Ov.lq]) (cd5 q prices) y8 (ue8 q r.r3) K6 L1 H3 K7 (cdX q band) a10 (Lc q gate.crossFour73) a28 a35 a43 w5 w6 y5 w1 p1 p4 (ahl q mv.dn mv.tn (w2 mv.dn jR)) z0 y1 j5 y2 w7 w9 y7 z1 y3 S2
 ·by_contra! jR
  exact i6T (z:=q) (aba q gate.crossFour68) (ugu q r.ht) (em4 q prices) (byn q prices) (bFl q prices) j0 y8 (cUz q prices) (b1G q prices) (a4O q band) (VJ q b.r0) (uiz q b.r3) p4 a28 z0 y1 y2 w8 z5 L8 a8 (f5S q prices) a19 a43 y6 y5 w1 p1 H0 (ugb q jR) H5 L0 y4 y7 z1 y9
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact i6U (z:=q) (j5) (Sx q gate.short41b) (em4 q prices) (byn q prices) (bFl q prices) (f9L q prices) (uuE q rfl) (cd5 q prices) (f6H q prices) (dvQ q prices rfl (by norm_num [q,ht,hu])) (fF6 q prices) (fDs q prices) (eny q prices) (fGB q prices) (cUz q prices) (b1G q prices) (NT q gate.nqFour76) (ad7 q gate.cross22) (Nb q gate.crossEven73x77) H0 (uiz q b.r3) (VJ q b.r0) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (dEe q prices) a8 a10 (Lc q gate.crossFour73) a12 a13 a21 a28 a35 z4 z6 p0 y6 y5 w1 p1 p4 H5 z0 y1 j0 y2 L0 w8 y4 y7 X4 z1 y8 y3 z5 y9 L7 G6 D0 G9 Q1 L8 L1 H3 K7 K6 C4 Q9 J0 C5 (utf q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.Ov.fst with e|e
    ·left
     linear_combination e+mv.Ov.low
    ·right
     linear_combination e+3*mv.Ov.low
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have h6:=band.aao (by decide)
   have a11:=Lc q gate.crossFour73
   have a13:=amB q gate.crossEven73
   have a17:=aek q z2
   have a21:=dGK q fit.aUZ
   have a28:=awn q h6
   have a35:=aAe q fit.volume
   have h9:=ue8 q r.r3
   have z6:=TC q b.kM
   have S4:=atm q r.r1
   have p0:=Vj q b.p12
   have w5:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y5:=Sm q b.lG
   have w1:=ueE q r.r6
   have p1:=uk5 q r.r7
   have p4:=umS q jS
   have H0:=uoQ q mn
   have j4:=uft q boost0
   have z0:=QY q band.cc
   have y1:=Tq q r.dn
   have L3:=uid q gm
   have y2:=udy q r.un
   have w7:=ufd q r.ha
   have H4:=ug3 q jn
   have J4:=umJ q ln
   have h0:=uge q lm
   have w9:=ufe q r.sn
   have y4:=TM q b.p9
   have y7:=OS q b.lH
   have z1:=uhS q b.mI
   have y8:=Ql q b.kU
   have y3:=Ss q b.n0
   have z5:=O2 q b.n1
   have y9:=Ot q b.n3
   have G6:=hLn q prices
   have D0:=fr1 q prices
   have G9:=hLG q prices
   have Q1:=hMx q prices
   have Q9:=u0O q band
   have L1:=uwu q fst
   have C6:=fxg q band
   have C7:=hKG q band
   have C8:=lQ9 q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact i6V (z:=q) (⟨⟨⟨⟨cs8 q gate.aLp,aMZ q z2⟩,⟨aHe q z2,⟨payRN15h128E q prices,proofY45 q gate.aDA⟩⟩⟩,bFV q band⟩,⟨cO5 q band,(by rcases mv.Ov.sh with q81|q81;left;exact proofY160 q q81;right;exact proofY161 q q81)⟩⟩) (auL q z2) (bFl q prices) (az5 q z2) (aSR q z2) (cUz q prices) (anK q z2) (fGB q prices) (uiE q gn) (eny q prices) (am8 q z2) (uwd q b.r2) (ap8 q bad8) (dEe q prices) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (ijo q prices) (ijs q prices) (fF6 q prices) (abq q gate.crossRear9) (fDs q prices) (b97 q band) (byS q band) (i2E q prices) (af5 q z2) (f6H q prices) (TZ q b.kJ) (aAf q fit.aoy) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (H9 q fit.width) (ugu q r.ht) (aBT q band) (f4y q band) (bHo q band) (aII q band) S3 (aar q gate.cross3) (VJ q b.r0) (uiz q b.r3) (ujs q r.ixn) (by change ((-1)*q.db+q.du)<=0;dsimp only [q];linarith only [bound]) (cd5 q prices) (i10 q prices) (anP q bad4) (ara q bad5) (dEf q prices) (f4P q prices) (aNn q geo.tr.2) (f4r q band) (a5K q band) (bP0 q band) (aiR q bad3) (aLU q bad0) (ain q bad6) (aiI q bad7) (Lc q gate.crossFour73) a13 a17 a21 a28 a35 h9 z6 S4 p0 w5 y6 y5 w1 p1 p4 H0 j4 z0 y1 L3 y2 w7 H4 J4 h0 w9 y4 y7 z1 y8 y3 z5 y9 G6 D0 G9 Q1 L1 C6 C7 C8 Q9
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a10:=aba q gate.crossFour68
   have a17:=aek q z2
   have a43:=aAf q fit.aoy
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have w1:=ueE q r.r6
   have p1:=uk5 q r.r7
   have p4:=umS q jS
   have j4:=uft q boost0
   have z0:=QY q band.cc
   have y1:=Tq q r.dn
   have j5:=ugu q r.ht
   have y2:=udy q r.un
   have L4:=uiE q gn
   have w7:=ufd q r.ha
   have H4:=ug3 q jn
   have h0:=uge q lm
   have w9:=ufe q r.sn
   have y7:=OS q b.lH
   have z1:=uhS q b.mI
   have y8:=Ql q b.kU
   have y3:=Ss q b.n0
   have y9:=Ot q b.n3
   have X6:=lTb q prices
   have D0:=fr1 q prices
   have j1:=hLT q prices
   by_contra! jR
   exact i6W (z:=q) (eny q prices) (byn q prices) (Sm q b.lG) (uiz q b.r3) (awn q h6) (RL q band.cap) (TM q b.p9) (w4 q fit.low) (w0 q fit.range) (cd5 q prices) a10 a17 a43 w5 w6 w1 p1 p4 (ugM q jR) j4 z0 y1 j5 y2 L4 w7 H4 h0 w9 y7 z1 y8 y3 y9 X6 D0 j1
theorem mIN {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.bEN 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19) (x 23)) (w:upH .even 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):aei x z:=by
 obtain⟨joint,cr,band,⟨flat,OZ⟩,prices⟩:=aux.2.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have kO:aNE .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine2048:=band.fine2048 (by decide)
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a31:=aA1 q fine2048
 have z4:=TZ q b.kJ
 have z6:=TC q b.kM
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have z7:=VJ q b.r0
 have j3:=uoP q b.r1
 have z8:=uiz q b.r3
 have p7:=um5 q jS
 have j7:=unN q mn
 have z0:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have y4:=TM q b.p9
 have y7:=OS q b.lH
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have j8:=ug5 q rfl
 have D8:=Np q b.hz
 have y3:=Ss q b.n0
 have z5:=O2 q b.n1
 have y9:=Ot q b.n3
 have H7:=i8E q (by simpa only [q,y0] using prices)
 have S8:=f9C q (by simpa only [q,y0] using prices)
 have S9:=i8Q q (by simpa only [q,y0] using prices) rfl
 have h3:=hLH q (by simpa only [q,y0] using prices)
 have S1:=ds7 q (by simpa only [q,y0] using prices)
 have j1:=hMO q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  exact k5O (z:=q) a10 a19 a31 y6 y5 z7 z8 p7 (ugS q jR) z0 y1 z3 y2 y4 y7 z1 y3 y9 H7 j1
 ·by_contra! jR
  exact k5P (z:=q) (adB q gate.short63) z5 (HA q le_rfl) (bii q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) a31 y6 y5 z7 z8 p7 j7 (uf9 q jR) y1 z3 y2 y4 y7 z1 y8 j8 y3 S9 h3 j1
 ·by_contra! jR
  exact k5Q (z:=q) (Nb q gate.crossEven73x77) (byq q (by simpa only [q,y0] using prices)) (crB q (by simpa only [q,y0] using prices)) y3 z5 (bii q (by simpa only [q,y0] using prices)) (ceh q (by simpa only [q,y0] using prices)) a13 j3 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (cUk q (by simpa only [q,y0] using prices)) a12 a31 (ahs q jR) y6 y5 z7 z8 p7 j7 y1 z3 y2 y4 y7 z1 y8 y9 S8 h3 S1
 ·by_contra! jR
  exact k5R (z:=q) (aba q gate.crossFour68) (QY q band.cc) (byq q (by simpa only [q,y0] using prices)) a20 y3 (bii q (by simpa only [q,y0] using prices)) a9 a19 a31 y6 y5 z7 z8 p7 j7 (ugA q jR) y1 z3 y2 y4 y7 z1 y8 H7 S1 j1
 ·by_contra! jR
  exact k5S (z:=q) (Nb q gate.crossEven73x77) (TC q b.kM) (uoP q b.r1) (Np q b.hz) (O2 q b.n1) (byq q (by simpa only [q,y0] using prices)) (crB q (by simpa only [q,y0] using prices)) (ds7 q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (bxK q geo.tr.2) a12 a13 y9 (HA q le_rfl) (cUk q (by simpa only [q,y0] using prices)) a9 a31 y6 y5 z7 z8 p7 j7 (ugL q jR) y1 z3 y2 y4 y7 z1 y8 j8 y3 S9 h3 j1
 ·by_contra! jR
  exact k5T (z:=q) (⟨⟨Vj q b.p12,⟨HA q (le_refl 0),y4⟩⟩,(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81)⟩) (O2 q b.n1) (byq q (by simpa only [q,y0] using prices)) (crB q (by simpa only [q,y0] using prices)) (ds7 q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (bii q (by simpa only [q,y0] using prices)) (ceh q (by simpa only [q,y0] using prices)) a12 a13 a31 y6 y5 z7 j3 z8 p7 j7 (ugK q jR) y1 z3 y2 y7 z1 y8 y3 y9 h3
 ·by_contra! jR
  exact k5U (z:=q) (byq q (by simpa only [q,y0] using prices)) (crB q (by simpa only [q,y0] using prices)) (VB q b.lH) (bii q (by simpa only [q,y0] using prices)) (acQ q geo.tr.1) (afG q geo.tr.2) (fEo q band) (fEp q band) z6 (Vj q b.p12) z5 (Nb q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (blA q geo.tr.1) (cwi q band) j3 z0 y3 (ceh q (by simpa only [q,y0] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (cUk q (by simpa only [q,y0] using prices)) a12 a31 y6 y5 z7 z8 p7 j7 (ugJ q jR) y1 z3 y2 y4 y7 z1 y8 y9 H7 h3 S1
 ·by_contra! jR
  exact k5V (z:=q) a11 (by have e:=OZ ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,Or.inl rfl⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.acF.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) a9 a20 a31 y6 y5 z7 z8 p7 j7 (ugC q jR) y1 z3 y2 y4 y7 z1 y8 j8 y3 H7 S9
 ·by_contra! jR
  exact k5W (z:=q) (aba q gate.crossFour68) (uoP q b.r1) (Np q b.hz) (byq q (by simpa only [q,y0] using prices)) (crB q (by simpa only [q,y0] using prices)) a12 (Vj q b.p12) y6 z7 z0 j1 (bii q (by simpa only [q,y0] using prices)) (ceh q (by simpa only [q,y0] using prices)) (acQ q geo.tr.1) h3 (Lc q gate.crossFour73) a31 y5 z8 p7 j7 (ugE q jR) y1 z3 y2 y4 y7 z1 y8 y3 z5 y9 S8 S1
 ·by_contra! jR
  exact lDk (z:=q) (Nb q gate.crossEven73x77) (byq q (by simpa only [q,y0] using prices)) a12 (Vj q b.p12) y6 j3 z0 j8 S9 j1 (bii q (by simpa only [q,y0] using prices)) (acQ q geo.tr.1) a10 a19 a31 y5 z8 p7 j7 (ugB q jR) y1 z3 y2 y7 z1 y8 D8 y3 z5 y9 S1
 ·by_contra! jR
  have H2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have L2:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact k5X (z:=q) (⟨⟨⟨z0,⟨D8,fIU q gate.apT⟩⟩,fEo q band⟩,⟨ihM q band,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩⟩) (byq q (by simpa only [q,y0] using prices)) (ds7 q (by simpa only [q,y0] using prices)) (azd q j6) (adB q gate.short63) (bii q (by simpa only [q,y0] using prices)) a31 (HA q le_rfl) (cUk q (by simpa only [q,y0] using prices)) (UK q b.p8) (bib q band) a9 a20 z4 z6 y6 y5 z7 p7 j7 (ajp q b.n3 j6) y1 z3 y2 y4 y7 y8 j8 y3 z5 S9
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact k5Y (z:=q) (⟨⟨HA q (le_refl 0),cbF q gate.aDA⟩,⟨dw2 q gate.blH,payVZ814 q (by simpa only [q,y0] using prices)⟩⟩) (TC q b.kM) (uoP q b.r1) (unN q mn) (VB q b.lH) (UK q b.p8) (ujf q b.mI) (O2 q b.n1) (byq q (by simpa only [q,y0] using prices)) (crB q (by simpa only [q,y0] using prices)) (bER q geo.tr.2) (bxK q geo.tr.2) (Vj q b.p12) y6 z7 S1 (bii q (by simpa only [q,y0] using prices)) (ceh q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (acQ q geo.tr.1) (fEo q band) (fEp q band) (ihM q band) a12 a13 a31 y5 z8 p7 (umf q badR) z0 y1 z3 y2 y4 y7 z1 y8 y3 y9 S8 h3
theorem l3H {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,prices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine2048:=band.fine2048 (by decide)
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a27:=btx q fit.size
 have a31:=aA1 q fine2048
 have a43:=aAf q fit.aoy
 have p0:=Vj q b.p12
 have w5:=ud8 q r.r0
 have w6:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have w1:=ueE q r.r6
 have p1:=uk5 q r.r7
 have p7:=um5 q jS
 have j7:=unN q mn
 have H5:=u3r q ri
 have y1:=Tq q r.dn
 have j5:=ugu q r.ht
 have y2:=udy q r.un
 have L0:=ujs q r.ixn
 have w7:=ufd q r.ha
 have w9:=ufe q r.sn
 have y4:=TM q b.p9
 have y7:=OS q b.lH
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have y3:=Ss q b.n0
 have y9:=Ot q b.n3
 have S8:=f9C q prices
 have h3:=hLH q prices
 have D1:=fsa q prices
 have D2:=frz q prices
 have Q4:=hNg q prices
 have K0:=hKF q
 have D5:=uyj q geo.tr.1
 constructor
 ·by_contra! jR
  exact i6X (z:=q) (ue8 q r.r3) (TC q b.kM) (VB q b.lH) (aPf q (w2 mv.dn jR)) (afG q geo.tr.2) (atm q r.r1) (QY q band.cc) y4 (bAe q mv.Ov.sh) (acQ q geo.tr.1) (bm5 q band) (NT q gate.nqFour76) (O2 q b.n1) y9 (bii q prices) a10 (Lc q gate.crossFour73) a31 a43 w5 w6 y5 w1 p1 p7 j7 (ahl q mv.dn mv.tn (w2 mv.dn jR)) y1 j5 y2 w7 w9 y7 z1 y8 y3 S8
 ·by_contra! jR
  exact i6Y (z:=q) (VJ q b.r0) (uiz q b.r3) p7 y1 y2 a31 y8 (O2 q b.n1) (HA q mv.tn) (bii q prices) a19 a43 y6 y5 w1 p1 j7 (ugb q jR) H5 L0 y4 y7 z1 y9
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact i6Z (z:=q) (Sx q gate.short41b) (ugu q r.ht) (ds7 q prices) (fIk q prices) a10 (QY q band.cc) y3 y9 (abq q gate.crossRear9) (fGv q prices) (cwi q band) (bib q band) (aar q gate.cross3) (VJ q b.r0) (uiz q b.r3) (HA q r.tn) z1 (O2 q b.n1) (ezE q prices) (bii q prices) (ceh q prices) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) a13 a27 a31 p0 y6 y5 w1 p1 p7 j7 H5 y1 y2 L0 y4 y7 y8 h3 D1 D2 Q4 D5 K0 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have h4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
    rcases geo.degrees.Xd with e|e
    ·left
     unfold lZ.ut8 at e
     linear_combination e
    ·right
     unfold lZ.umR at e
     linear_combination e
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.Ov.fst with e|e
    ·left
     linear_combination e+mv.Ov.low
    ·right
     linear_combination e+3*mv.Ov.low
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a11:=Lc q gate.crossFour73
   have a12:=aar q gate.cross3
   have a17:=aek q z2
   have z4:=TZ q b.kJ
   have X1:=bNh q r.hb
   have S4:=atm q r.r1
   have w6:=uen q r.r4
   have y6:=ueo q b.p11
   have w1:=ueE q r.r6
   have p7:=um5 q jS
   have j7:=unN q mn
   have j4:=uft q boost0
   have y1:=Tq q r.dn
   have L3:=uid q gm
   have y2:=udy q r.un
   have L0:=ujs q r.ixn
   have w7:=ufd q r.ha
   have H4:=ug3 q jn
   have h0:=uge q lm
   have w9:=ufe q r.sn
   have y4:=TM q b.p9
   have y7:=OS q b.lH
   have z1:=uhS q b.mI
   have y8:=Ql q b.kU
   have y3:=Ss q b.n0
   have D1:=fsa q prices
   have D2:=frz q prices
   have Q4:=hNg q prices
   have L1:=uwu q fst
   have H3:=uwv q h4
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact i60 (z:=q) (⟨⟨aPo q bad2,cs8 q gate.aLp⟩,⟨a2a q z2,aMZ q z2⟩⟩) (aba q gate.crossFour68) (ugu q r.ht) (byq q prices) (bhF q z2) (VJ q b.r0) (uiY q bound) (bii q prices) (ceh q prices) (az5 q z2) (fIk q prices) (fGv q prices) (abq q gate.crossRear9) (anK q z2) (cuB q bad10) (uiz q b.r3) (af5 q z2) (ap8 q bad8) (az7 q bad11) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (Ot q b.n3) (aiI q bad7) (umJ q ln) (bm5 q band) (ud8 q r.r0) (Sm q b.lG) (btx q fit.size) (aA1 q fine2048) (ezE q prices) (uiE q gn) (uk5 q r.r7) (O2 q b.n1) (Vj q b.p12) (QY q band.cc) (by change (2+(2*q.ix+((-1)*q.x1+q.x9)))<=0;dsimp only [q];linarith only [mv.Ov.lbs]) (cwi q band) (bib q band) (ara q bad5) (aiR q bad3) (Lc q gate.crossFour73) a12 a17 z4 X1 S4 w6 y6 w1 p7 j7 j4 y1 L3 y2 L0 w7 H4 h0 w9 y4 y7 z1 y8 y3 D1 D2 Q4 L1 H3
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a9:=aeZ q gate.crossPlus73
   have a17:=aek q z2
   have a43:=aAf q fit.aoy
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have w1:=ueE q r.r6
   have p1:=uk5 q r.r7
   have p7:=um5 q jS
   have j7:=unN q mn
   have j4:=uft q boost0
   have y1:=Tq q r.dn
   have j5:=ugu q r.ht
   have y2:=udy q r.un
   have L4:=uiE q gn
   have w7:=ufd q r.ha
   have H4:=ug3 q jn
   have h0:=uge q lm
   have w9:=ufe q r.sn
   have y7:=OS q b.lH
   have z1:=uhS q b.mI
   have y8:=Ql q b.kU
   have y3:=Ss q b.n0
   have D1:=fsa q prices
   have X8:=lUc q prices
   have D2:=frz q prices
   have j1:=hMO q prices
   by_contra! jR
   exact i61 (z:=q) (byq q prices) (ezE q prices) (bii q prices) (aar q gate.cross3) (uwd q b.r2) (aA1 q fine2048) (w4 q fit.low) (w0 q fit.range) (HA q mv.tn) (cUk q prices) a9 a17 a43 w5 w6 w1 p1 p7 j7 (ugM q jR) j4 y1 j5 y2 L4 w7 H4 h0 w9 y7 z1 y8 y3 D1 X8 D2 j1
end ProximityPrize.SubmissionBinaryLower.ucl
