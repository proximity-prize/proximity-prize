import ProximityPrize.SubmissionBinaryLower.Pay81
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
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
import ProximityPrize.SubmissionBinaryLower.PriceLift85x9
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
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open jZ jZ.jY BetaKernel.Table oG.Frame
set_option maxRecDepth 16000
private theorem w9 {x t a i:ℚ} (h:0<=x) (g:1640000<139*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 2200000
private theorem j4 (q:iW) (h:q.x1+3*(q.x4+q.x5)<=348200):akG q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem p0 (q:iW) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):alM q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:jA) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem mJc {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 512 d->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 512 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 512 d C S74->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 512 d C->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have w6:=aeP.1.2
 norm_num at w6
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a30:=amC q fine512
 have y6:=TZ q b.kJ
 have y9:=TC q b.kM
 have y8:=ueo q b.p11
 have y7:=Sm q b.lG
 have w4:=VJ q b.r0
 have H3:=uiz q b.r3
 have z5:=um3 q jS
 have z6:=un3 q mn
 have h0:=cM0 q w6
 have y3:=Tq q (le_refl 0)
 have z9:=HA q (le_refl 0)
 have w1:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have z7:=UK q b.p8
 have H0:=uhS q b.mI
 have z4:=QG q band.xx
 have w8:=Ql q b.kU
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z2:=Ot q b.n3
 have J9:=dG3 q (by simpa only [q,y0] using prices)
 have S0:=lTN q (by simpa only [q,y0] using TF) rfl
 have L3:=lTP q (by simpa only [q,y0] using TF)
 have p4:=cLu q (by simpa only [q,y0] using prices)
 have S2:=aYO q (by simpa only [q,y0] using prices)
 have z8:=uyu q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp7 (z:=q) a19 y6 y9 y8 y7 z5 z6 (ugS q jR) (ujN q y1 pos) y3 y5 z1 y2 z7 w8 y4 z2 J9 z8
  ·exact fp8 (z:=q) a19 y6 y9 y8 y7 w4 z5 z6 (ugS q jR) (ujO q y1 neg) y3 y5 z1 y2 z3 w8 y4 z2 J9 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyt (z:=q) (uiz q b.r3) (QY q band.cc) (awi q (by simpa only [q,y0] using prices)) (Np q b.hz) (Vj q b.p12) y7 (VB q b.lH) (ujf q b.mI) (u2A q geo.tr.1) (adB q gate.short63) z9 (aJB q (by simpa only [q,y0] using prices)) (dFf q (by simpa only [q,y0] using TF)) w0 a30 (aW1 q band) a20 y6 y9 y8 z5 z6 h0 (uf9 q jR) (ujN q y1 pos) y3 w1 y5 z1 y2 (EH q pos) z7 z4 w8 y4 L3 z8
  ·exact lyu (z:=q) (⟨awi q (by simpa only [q,y0] using prices),proofY93 q band.cc⟩) (Np q b.hz) (NT q gate.nqFour76) (bNR q TF) (adB q gate.short63) z9 (dFf q (by simpa only [q,y0] using TF)) (aJB q (by simpa only [q,y0] using prices)) w0 w4 a30 z3 (aW1 q band) a20 y6 y9 y8 y7 z5 z6 h0 (uf9 q jR) (ujO q y1 neg) y3 w1 y5 z1 y2 z7 z4 w8 y4 L3 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp9 (z:=q) a30 (bg6 q (by simpa only [q,y0] using prices)) (a1M q (by simpa only [q,y0] using prices)) y7 (VB q b.lH) (acQ q geo.tr.1) (afG q geo.tr.2) (Nb q gate.crossEven73x77) a13 (ahs q jR) y6 y9 y8 z5 z6 (ujN q y1 pos) y3 w1 y5 z1 y2 (EH q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact fqa (z:=q) a30 (QY q band.cc) (bg6 q (by simpa only [q,y0] using prices)) (a1M q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a13 (ahs q jR) y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyw (z:=q) (Sm q b.lG) (Sx q gate.short41b) (a8v q (by simpa only [q,y0] using prices)) (awi q (by simpa only [q,y0] using prices)) (bNR q (by simpa only [q,y0] using TF)) (ad7 q gate.cross22) (adB q gate.short63) a30 (Np q b.hz) (aJB q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (aW1 q band) a20 y6 y9 y8 z5 z6 h0 (ujN q y1 pos) (ugA q jR) y3 z9 y5 z1 y2 (EH q pos) z7 z4 w8 y4 L3 z8
  ·exact lyx (z:=q) (Sx q gate.short41b) (a8v q (by simpa only [q,y0] using prices)) (awi q (by simpa only [q,y0] using prices)) (bNR q (by simpa only [q,y0] using TF)) (ad7 q gate.cross22) (adB q gate.short63) a30 w4 z3 (Np q b.hz) (aJB q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (aW1 q band) a20 y6 y9 y8 y7 z5 z6 h0 (ujO q y1 neg) (ugA q jR) y3 z9 y5 z1 y2 z7 z4 w8 y4 L3 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyy (z:=q) (awi q (by simpa only [q,y0] using prices)) (bNR q (by simpa only [q,y0] using TF)) p4 (abq q gate.crossRear9) a30 z9 w0 (aJB q (by simpa only [q,y0] using prices)) (dFf q (by simpa only [q,y0] using TF)) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (brh q band) (aar q gate.cross3) (Lc q gate.crossFour73) a13 y6 y9 y8 y7 z5 z6 h0 (ujN q y1 pos) (ugL q jR) y3 w1 y5 z1 y2 z7 z4 w8 y4 L3 z8
  ·exact lyz (z:=q) (⟨cs8 q gate.aLp,cbF q gate.aDA⟩) (awi q (by simpa only [q,y0] using prices)) (bNR q (by simpa only [q,y0] using TF)) p4 (abq q gate.crossRear9) a30 w4 z9 z3 w0 (aJB q (by simpa only [q,y0] using prices)) (dFf q (by simpa only [q,y0] using TF)) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (brh q band) (aar q gate.cross3) (Lc q gate.crossFour73) a13 y6 y9 y8 y7 z5 z6 h0 (ujO q y1 neg) (ugL q jR) y3 w1 y5 z1 y2 z7 z4 w8 y4 L3 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqb (z:=q) (⟨⟨w4,⟨uoP q b.r1,cOB q (by simpa only [q,y0] using prices)⟩⟩,⟨HA q (le_refl 0),⟨awi q (by simpa only [q,y0] using prices),z3⟩⟩⟩) (Vj q b.p12) (abq q gate.crossRear9) (QY q band.cc) (ujf q b.mI) (O2 q b.n1) (aJB q (by simpa only [q,y0] using prices)) (cpW q band) (bOh q band) a30 (a1M q (by simpa only [q,y0] using prices)) y7 (VB q b.lH) (Nb q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (aZw q gate.crossEven75x77) (asv q gate.crossEven75) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugK q jR) y3 w1 y5 z1 y2 (EH q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact fqc (z:=q) (cOB q (by simpa only [q,mul_zero,add_zero] using prices)) (HA q (le_refl 0)) (awi q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (QY q band.cc) (abq q gate.crossRear9) (aK2 q band) w0 (aJB q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (a1M q (by simpa only [q,mul_zero,add_zero] using prices)) a30 (aW1 q band) (asv q gate.crossEven75) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugK q jR) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqd (z:=q) (⟨awi q (by simpa only [q,y0] using prices),w0⟩) z9 (bg6 q (by simpa only [q,y0] using prices)) (a1M q (by simpa only [q,y0] using prices)) (amC q fine512) (Sm q b.lG) (VB q b.lH) (acQ q geo.tr.1) (afG q geo.tr.2) (cpT q band) (Or.inl ⟨h0,fGt q (by simpa only [q,mul_zero,add_zero] using TF)⟩) (Nb q gate.crossEven73x77) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugJ q jR) y3 w1 y5 z1 y2 (EH q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact fqe (z:=q) (HA q (le_refl 0)) (amC q fine512) (awi q (by simpa only [q,y0] using prices)) (O2 q b.n1) (bg6 q (by simpa only [q,mul_zero,add_zero] using prices)) (Nb q gate.crossEven73x77) (aar q gate.cross3) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugJ q jR) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyA (z:=q) (Sx q gate.short41b) (a8v q (by simpa only [q,y0] using prices)) (ui6 q ht) (awi q (by simpa only [q,y0] using prices)) (Np q b.hz) (adB q gate.short63) a30 y7 (VB q b.lH) (aJB q (by simpa only [q,y0] using prices)) (bNR q (by simpa only [q,y0] using TF)) (aK2 q band) (acQ q geo.tr.1) (afG q geo.tr.2) a20 y6 y9 y8 z5 z6 h0 (ujN q y1 pos) (ugC q jR) y3 z9 y5 z1 y2 (EH q pos) z7 z4 w8 y4 L3 z8
  ·exact lyB (z:=q) (⟨cbG q gate.aBO,payRN0h512G q (by simpa only [q,y0] using prices)⟩) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) (Np q b.hz) (adB q gate.short63) a30 (QY q band.cc) w1 (bNR q (by simpa only [q,y0] using TF)) (a8v q (by simpa only [q,y0] using prices)) (aK2 q band) a20 y6 y9 y8 y7 w4 z5 z6 h0 (ujO q y1 neg) (ugC q jR) y3 z9 y5 z1 y2 z3 z4 w8 y4 L3 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyD (z:=q) a30 p4 (aJB q (by simpa only [q,y0] using prices)) a13 y8 y7 w4 z5 z6 h0 (ujN q y1 pos) (ugE q jR) y3 y5 z1 y2 (EH q pos) z3 z4 w2 y4 z2 S0 L3 S2 z8
  ·exact lyE (z:=q) a30 p4 (aJB q (by simpa only [q,y0] using prices)) a13 y8 y7 w4 H3 z5 z6 h0 (ujO q y1 neg) (ugE q jR) y3 y5 z1 y2 z3 H0 z4 w2 y4 z2 S0 L3 S2 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lC8 (z:=q) z9 a10 a19 a30 y6 y9 y8 y7 w4 z5 z6 h0 (ujN q y1 pos) (ugB q jR) y3 y5 y2 z3 z4 w2 y4 z2 S0 S2 z8
  ·exact lC9 (z:=q) z9 a10 a19 a30 y8 y7 w4 H3 z5 z6 h0 (ujO q y1 neg) (ugB q jR) y3 y5 y2 z3 H0 z4 w2 y4 z2 S0 S2 z8
 ·by_contra! jR
  have j2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyF (z:=q) (fIU q gate.apT) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) (Np q b.hz) y7 (a9v q (by simpa only [q,y0] using prices)) z8 (azd q h5) (amz q j5) z9 a30 (aJB q (by simpa only [q,y0] using prices)) (cwG q (by simpa only [q,y0] using spduo)) (amY q b.n3 j2) (p0 q j5 b.n3) a9 a20 y6 y9 y8 z5 z6 h0 (ujN q y1 pos) (ajp q b.n3 h5) y3 w1 y5 y2 (EH q pos) z7 z4 w2 y4 w0 S0 L3
  ·exact lyG (z:=q) (⟨fIU q gate.apT,payRN8h512G q (by simpa only [q,y0] using prices)⟩) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) (Np q b.hz) (a9v q (by simpa only [q,y0] using prices)) z8 (azd q h5) (amz q j5) z9 a30 (aJB q (by simpa only [q,y0] using prices)) (cwG q (by simpa only [q,y0] using spduo)) (amY q b.n3 j2) (p0 q j5 b.n3) a9 a20 y6 y9 y8 y7 z5 z6 h0 (ujO q y1 neg) (ajp q b.n3 h5) y3 w1 y5 y2 z7 z4 w2 y4 w0 S0 L3
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyH (z:=q) z1 z7 p4 (aJB q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 z5 z6 h0 (ujN q y1 pos) (ugj q badL) y3 w1 y5 y2 (EH q pos) z3 z4 w2 y4 z2 S0 L3 z8
  ·exact lyI (z:=q) (⟨⟨cOB q (by simpa only [q,y0] using prices),HA q (le_refl 0)⟩,⟨awi q (by simpa only [q,y0] using prices),cs8 q gate.aLp⟩⟩) z1 p4 S2 (aJB q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 H3 z5 z6 h0 (ujO q y1 neg) (ugj q badL) y3 w1 y5 y2 z3 H0 z4 w2 y4 z2 S0 L3 z8
theorem l38 {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 512 d->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 512 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 512 d C S74->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 512 d C->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have w6:=aeP.1.2
 norm_num at w6
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a30:=amC q fine512
 have y6:=TZ q b.kJ
 have p6:=ue8 q r.r3
 have y9:=TC q b.kM
 have H2:=Vj q b.p12
 have j0:=ud8 q r.r0
 have p7:=uen q r.r4
 have y8:=ueo q b.p11
 have y7:=Sm q b.lG
 have p5:=ueE q r.r6
 have z5:=um3 q jS
 have z6:=un3 q mn
 have h0:=cM0 q w6
 have p1:=QY q band.cc
 have y3:=Tq q r.dn
 have H4:=ujr q H9
 have z9:=HA q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have L6:=ujs q r.ixn
 have j6:=ufd q r.ha
 have z1:=RL q band.cap
 have j7:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j8:=VB q b.lH
 have z7:=UK q b.p8
 have L1:=ujf q b.mI
 have z4:=QG q band.xx
 have w8:=Ql q b.kU
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z2:=Ot q b.n3
 have X0:=lTO q TF
 have Q1:=hL7 q TF
 have S2:=aYO q prices
 have S9:=fsL q TF
 have Q3:=hNk q TF
 have D8:=hNn q TF
 have S3:=fsV q TF
 have z8:=uyu q prices
 have L0:=uml q geo.tr.1
 have D0:=cpX q band
 have J2:=cpo q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHm (z:=q) (⟨fIV q gate.aM3,⟨irl q gate.a2c,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (cM0 q w6) (fBJ q TF) (ana q mv.dn mv.tn (w9 mv.dn jR)) (HA q r.tn) (QG q band.xx) (bYa q prices) (em5 q TF) (aZP q mv.dn mv.tn (w9 mv.dn jR)) (crh q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,biX h⟩)) a11 (aJB q prices) D0 a10 a19 a30 y6 p6 p7 z5 z6 (ujN q y1 pos) (ahl q mv.dn mv.tn (w9 mv.dn jR)) h8 y5 j6 z1 j7 y2 (EH q pos) y4 w0 z2 S2
  ·exact lHn (z:=q) (⟨fIV q gate.aM3,⟨irl q gate.a2c,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (cM0 q w6) (fBJ q TF) (ana q mv.dn mv.tn (w9 mv.dn jR)) (ujr q H9) (HA q r.tn) (Ql q b.kU) (ug5 q rfl) (bYa q prices) (em5 q TF) (aZP q mv.dn mv.tn (w9 mv.dn jR)) z4 (crh q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,biX h⟩)) (Np q b.hz) (NT q gate.nqFour76) a11 (aJB q prices) p1 D0 a10 a19 a30 y6 p6 j0 p7 p5 z5 z6 (ujO q y1 neg) (ahl q mv.dn mv.tn (w9 mv.dn jR)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 S2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHo (z:=q) a19 y6 y9 y8 y7 z5 z6 (ugb q jR) (ujN q y1 pos) y3 H4 z1 y2 z7 w8 w2 w0 z2 z8
  ·exact lHp (z:=q) a19 y6 y9 y8 y7 p5 z5 z6 (ugb q jR) (ujO q y1 neg) y3 z9 y5 L6 z1 y2 z3 w8 w0 z2 z8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHq (z:=q) (a1M q prices) (awi q prices) (Np q b.hz) (bya q prices) (bxL q prices) (bNR q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using TF)) (aJB q prices) (urv q mv.Ov.ldeg) L0 (Lc q gate.crossFour73) a19 a30 y6 y9 H2 y8 y7 z5 z6 h0 (ujN q y1 pos) p1 y3 H4 z9 y5 y2 (EH q pos) j8 z7 L1 z4 w2 y4 w0 z2 X0 Q1 S9 Q3 D8 S3 z8 D0 L0 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lHr (z:=q) (awi q prices) (Np q b.hz) (bya q prices) (em5 q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using TF)) (bxL q prices) H2 (VJ q b.r0) z1 z3 L1 y4 (bNR q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using TF)) (fGt q TF) (bN8 q prices) L0 (aK2 q band) H4 w8 w2 (aJB q prices) (f6l q TF) (Lc q gate.crossFour73) a30 y6 y9 y8 y7 z5 z6 h0 (ujO q y1 neg) y3 z9 y5 y2 z7 z4 w0 z2 X0 S9 D8 S3 z8 J2 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z0
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have w6:=aeP.1.2
   norm_num at w6
   have a17:=aek q z0
   have a30:=amC q fine512
   have y6:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have y9:=TC q b.kM
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have z5:=um3 q jS
   have z6:=un3 q mn
   have h0:=cM0 q w6
   have S8:=ury q ri
   have h4:=uft q boost0
   have p1:=QY q band.cc
   have y3:=Tq q r.dn
   have h7:=uiY q bound
   have z9:=HA q r.tn
   have h9:=uiE q gn
   have h3:=ug3 q jn
   have z1:=RL q band.cap
   have j9:=uge q lm
   have y2:=TM q b.p9
   have z7:=UK q b.p8
   have z4:=QG q band.xx
   have w8:=Ql q b.kU
   have w0:=O2 q b.n1
   have z2:=Ot q b.n3
   have Q1:=hL7 q TF
   have S9:=fsL q TF
   have Q3:=hNk q TF
   have D8:=hNn q TF
   have S3:=fsV q TF
   have Q6:=lQp q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lHs (z:=q) (⟨uz4 q r.r5,⟨Sm q b.lG,proofY185 q (by dsimp only[q];linarith only[pos])⟩⟩) (urv q mv.Ov.ldeg) (az4 q z0) (ugu q r.ht) (bya q prices) (avc q z0) z1 (am8 q z0) (uk5 q r.r7) (uid q gm) (af5 q z0) (f6l q TF) (uml q geo.tr.1) (Vj q b.p12) z9 (VB q b.lH) (ujf q b.mI) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (ueE q r.r6) (ufd q r.ha) (ufe q r.sn) (OS q b.lH) (Ss q b.n0) (uml q geo.tr.1) (bdD q geo.tr.1) (anP q bad4) (ain q bad6) (aiI q bad7) a17 a30 y6 p6 y9 j0 p7 z5 z6 h0 (ujN q y1 pos) S8 h4 p1 y3 h7 h9 h3 j9 y2 z7 z4 w8 w0 z2 Q1 S9 Q3 D8 S3 Q6
   ·exact lHt (z:=q) (⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,ugu q r.ht⟩⟩,⟨⟨ufd q r.ha,umJ q ln⟩,⟨ufe q r.sn,bya q prices⟩⟩⟩) (az4 q z0) (Ss q b.n0) (avc q z0) (bxL q prices) (ain q bad6) (aiI q bad7) (am8 q z0) (uid q gm) (af5 q z0) (anP q bad4) a17 y6 p6 y9 p7 z5 z6 h0 (ujO q y1 neg) h4 y3 h7 z9 h9 h3 z1 j9 y2 (u6I q neg) z4 w8 w0 z2 D8 S3
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have w6:=aeP.1.2
   norm_num at w6
   have a17:=aek q z0
   have a20:=ajC q gate.wr72
   have a30:=amC q fine512
   have a43:=aAf q fit.aoy
   have y6:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have y9:=TC q b.kM
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have p5:=ueE q r.r6
   have z5:=um3 q jS
   have z6:=un3 q mn
   have h0:=cM0 q w6
   have G2:=unh q r.bn
   have h4:=uft q boost0
   have y3:=Tq q r.dn
   have J8:=ulq q jt
   have y5:=udy q r.un
   have h9:=uiE q gn
   have j6:=ufd q r.ha
   have z1:=RL q band.cap
   have j9:=uge q lm
   have j7:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z4:=QG q band.xx
   have w8:=Ql q b.kU
   have y4:=Ss q b.n0
   have S9:=fsL q TF
   have S3:=fsV q TF
   have z8:=uyu q prices
   have Q7:=lQq q band
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lHu (z:=q) (bg6 q prices) (Sx q gate.short41b) (Np q b.hz) (Ot q b.n3) (bxL q prices) a17 a20 a30 a43 y6 p6 y9 p7 z5 z6 h0 (ujN q y1 pos) (ugM q jR) G2 h4 y3 J8 y5 h9 j9 y2 z4 y4 S9 S3 z8 Q7
   ·exact lHv (z:=q) a17 a20 a43 y6 p6 j0 p7 p5 z5 z6 h0 (ujO q y1 neg) (ugM q jR) h4 y3 J8 y5 h9 j6 z1 j9 j7 y2 z3 z4 w8 y4 S3 z8
theorem mJd {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 512 d->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 512 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 512 d C S74->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 512 d C->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have w6:=aeP.1.2
 norm_num at w6
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a30:=amC q fine512
 have y6:=TZ q b.kJ
 have y9:=TC q b.kM
 have y8:=ueo q b.p11
 have y7:=Sm q b.lG
 have w4:=VJ q b.r0
 have H3:=uiz q b.r3
 have z5:=um3 q jS
 have z6:=un3 q mn
 have p1:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have z9:=HA q (le_refl 0)
 have w1:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j8:=VB q b.lH
 have z7:=UK q b.p8
 have H0:=uhS q b.mI
 have z4:=QG q band.xx
 have w8:=Ql q b.kU
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z2:=Ot q b.n3
 have J9:=dG3 q (by simpa only [q,y0] using prices)
 have K8:=lTf q (by simpa only [q,y0] using TF) rfl
 have H6:=lTB q (by simpa only [q,y0] using TF) rfl
 have X2:=lUp q (by simpa only [q,y0] using spduo) rfl
 have p4:=cLu q (by simpa only [q,y0] using prices)
 have p3:=aJB q (by simpa only [q,y0] using prices)
 have z8:=uyu q (by simpa only [q,y0] using prices)
 have J5:=uws q geo.tr.1
 have L5:=usA q geo.tr.2
 have L9:=fru q band
 have J6:=hKD q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp7 (z:=q) a19 y6 y9 y8 y7 z5 z6 (ugS q jR) (ujN q y1 pos) y3 y5 z1 y2 z7 w8 y4 z2 J9 z8
  ·exact fp8 (z:=q) a19 y6 y9 y8 y7 w4 z5 z6 (ugS q jR) (ujO q y1 neg) y3 y5 z1 y2 z3 w8 y4 z2 J9 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyJ (z:=q) (TZ q b.kJ) (Vj q b.p12) (VJ q b.r0) (uiz q b.r3) (awi q (by simpa only [q,y0] using prices)) (RL q band.cap) (UK q b.p8) (b1F q (by simpa only [q,y0] using TF)) (ad7 q gate.cross22) (Np q b.hz) (NT q gate.nqFour76) (cO4 q (by simpa only [q,mul_zero,add_zero] using TF)) a18 (dEK q (by simpa only [q,y0] using TF)) a9 a20 a30 y9 y7 z5 z6 (uf9 q jR) (ujN q y1 pos) y3 z9 w1 y5 y2 (EH q pos) j8 z4 w2 y4 w0 K8 H6 p3 L9 J5 L5
  ·exact lyK (z:=q) (awi q (by simpa only [q,y0] using prices)) (RL q band.cap) (Np q b.hz) (NT q gate.nqFour76) (cO4 q (by simpa only [q,mul_zero,add_zero] using TF)) a18 (dEK q (by simpa only [q,y0] using TF)) (b1F q (by simpa only [q,y0] using TF)) a9 a20 a30 y6 y9 y8 y7 w4 z5 z6 (uf9 q jR) (ujO q y1 neg) p1 y3 z9 w1 y5 y2 z3 z4 w2 y4 w0 K8 H6 p3 J6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp9 (z:=q) a30 (bg6 q (by simpa only [q,y0] using prices)) (a1M q (by simpa only [q,y0] using prices)) y7 j8 (acQ q geo.tr.1) (afG q geo.tr.2) (Nb q gate.crossEven73x77) a13 (ahs q jR) y6 y9 y8 z5 z6 (ujN q y1 pos) y3 w1 y5 z1 y2 (EH q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact fqa (z:=q) a30 p1 (bg6 q (by simpa only [q,y0] using prices)) (a1M q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a13 (ahs q jR) y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyL (z:=q) (VJ q b.r0) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) (OS q b.lH) w1 (b1F q (by simpa only [q,y0] using TF)) (a8v q (by simpa only [q,y0] using prices)) (aK2 q band) (Np q b.hz) (a9v q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (aW1 q band) y7 j8 L5 (u2A q geo.tr.1) a30 p3 a9 a18 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugA q jR) y3 z9 y5 z1 y2 (EH q pos) z7 z4 w8 w2 y4 H6 z8
  ·exact lyM (z:=q) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) w1 (cO4 q (by simpa only [q,mul_zero,add_zero] using TF)) (a8v q (by simpa only [q,y0] using prices)) p1 (Np q b.hz) (a9v q (by simpa only [q,y0] using prices)) (brh q band) a30 p3 a9 a18 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugA q jR) y3 z9 y5 z1 y2 z3 z4 w8 w2 y4 H6 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyO (z:=q) (VJ q b.r0) (uiz q b.r3) (awi q (by simpa only [q,y0] using prices)) (OS q b.lH) (NT q gate.nqFour76) w1 (a1M q (by simpa only [q,y0] using prices)) (a8v q (by simpa only [q,y0] using prices)) J5 L5 (bhE q gate.cross145014) p4 (Nb q gate.crossEven73x77) (cO4 q (by simpa only [q,mul_zero,add_zero] using TF)) (abq q gate.crossRear9) (Vj q b.p12) y7 j8 (ujf q b.mI) (dEK q (by simpa only [q,y0] using TF)) (b1F q (by simpa only [q,y0] using TF)) (u2A q geo.tr.1) p1 L9 (aar q gate.cross3) z9 a30 w0 (Lc q gate.crossFour73) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugL q jR) y3 y5 z1 y2 (EH q pos) z7 z4 w8 w2 y4 H6 p3 z8
  ·exact lyP (z:=q) (a8v q (by simpa only [q,y0] using prices)) (awi q (by simpa only [q,y0] using prices)) a9 w1 (cOB q (by simpa only [q,y0] using prices)) (bhE q gate.cross145014) p4 (cO4 q (by simpa only [q,mul_zero,add_zero] using TF)) (abq q gate.crossRear9) (dEK q (by simpa only [q,y0] using TF)) (b1F q (by simpa only [q,y0] using TF)) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) p1 L9 (aar q gate.cross3) z9 a30 w0 (Lc q gate.crossFour73) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugL q jR) y3 y5 z1 y2 z3 z4 w8 w2 y4 H6 p3 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqb (z:=q) (⟨⟨w4,⟨uoP q b.r1,cOB q (by simpa only [q,y0] using prices)⟩⟩,⟨HA q (le_refl 0),⟨awi q (by simpa only [q,y0] using prices),z3⟩⟩⟩) (Vj q b.p12) (abq q gate.crossRear9) (QY q band.cc) (ujf q b.mI) (O2 q b.n1) (aJB q (by simpa only [q,y0] using prices)) (cpW q band) (bOh q band) a30 (a1M q (by simpa only [q,y0] using prices)) y7 j8 (Nb q gate.crossEven73x77) L5 (u2A q geo.tr.1) (aZw q gate.crossEven75x77) (asv q gate.crossEven75) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugK q jR) y3 w1 y5 z1 y2 (EH q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact fqc (z:=q) (cOB q (by simpa only [q,mul_zero,add_zero] using prices)) (HA q (le_refl 0)) (awi q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) p1 (abq q gate.crossRear9) (aK2 q band) w0 p3 (Nb q gate.crossEven73x77) (a1M q (by simpa only [q,mul_zero,add_zero] using prices)) a30 (aW1 q band) (asv q gate.crossEven75) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugK q jR) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqd (z:=q) (⟨awi q (by simpa only [q,y0] using prices),w0⟩) z9 (bg6 q (by simpa only [q,y0] using prices)) (a1M q (by simpa only [q,y0] using prices)) (amC q fine512) (Sm q b.lG) (VB q b.lH) (acQ q geo.tr.1) (afG q geo.tr.2) (cpT q band) (Or.inr (Or.inl (emq q (by simpa only [q,mul_zero,add_zero] using TF)))) (Nb q gate.crossEven73x77) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugJ q jR) y3 w1 y5 z1 y2 (EH q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact fqe (z:=q) (HA q (le_refl 0)) (amC q fine512) (awi q (by simpa only [q,y0] using prices)) (O2 q b.n1) (bg6 q (by simpa only [q,mul_zero,add_zero] using prices)) (Nb q gate.crossEven73x77) (aar q gate.cross3) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugJ q jR) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyQ (z:=q) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) (Np q b.hz) a30 w1 (a9v q (by simpa only [q,y0] using prices)) (b1F q (by simpa only [q,y0] using TF)) (a8v q (by simpa only [q,y0] using prices)) (aK2 q band) p3 a9 a18 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugC q jR) y3 z9 y5 z1 y2 (EH q pos) z7 z4 w8 w2 y4 H6 z8
  ·exact lyR (z:=q) (⟨cbG q gate.aBO,payRN0h512G q (by simpa only [q,y0] using prices)⟩) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) (Np q b.hz) a30 p1 w1 (a9v q (by simpa only [q,y0] using prices)) (b1F q (by simpa only [q,y0] using TF)) (a8v q (by simpa only [q,y0] using prices)) (aK2 q band) p3 a9 a18 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugC q jR) y3 z9 y5 z1 y2 z3 z4 w8 w2 y4 H6 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyS (z:=q) p4 (aYO q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 z5 z6 (ujN q y1 pos) (ugE q jR) y3 y5 z1 y2 (EH q pos) z3 z4 w2 y4 z2 H6 p3 z8
  ·exact lyT (z:=q) p4 (aYO q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 H3 z5 z6 (ujO q y1 neg) (ugE q jR) y3 y5 z1 y2 z3 H0 z4 w2 y4 z2 H6 p3 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEa (z:=q) z9 (aYO q (by simpa only [q,y0] using prices)) a10 a19 a30 y6 y9 y8 y7 w4 z5 z6 (ujN q y1 pos) (ugB q jR) y3 y5 y2 z3 z4 w2 y4 w0 z2 H6 z8
  ·exact lEb (z:=q) z9 (aYO q (by simpa only [q,y0] using prices)) a10 a19 a30 y8 y7 w4 H3 z5 z6 (ujO q y1 neg) (ugB q jR) y3 y5 y2 z3 H0 z4 w2 y4 w0 z2 H6 z8
 ·by_contra! jR
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyU (z:=q) (fIU q gate.apT) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) (Np q b.hz) y7 (a9v q (by simpa only [q,y0] using prices)) z8 (azd q h5) (amz q j5) a20 z9 a30 (cwG q (by simpa only [q,y0] using spduo)) (p0 q j5 b.n3) a9 a18 y6 y9 y8 z5 z6 (fm8 q w6 pos) (ujN q y1 pos) (amY q b.n3 j2) y3 w1 y5 y2 (EH q pos) z7 z4 w8 w2 y4 w0 H6 X2 p3
  ·exact lyV (z:=q) (⟨fIU q gate.apT,payRN8h512G q (by simpa only [q,y0] using prices)⟩) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) (Np q b.hz) (a9v q (by simpa only [q,y0] using prices)) z8 (azd q h5) (amz q j5) a20 z9 a30 (cwG q (by simpa only [q,y0] using spduo)) (p0 q j5 b.n3) a9 a18 y6 y9 y8 y7 z5 z6 (fm9 q w6 neg) (ujO q y1 neg) (amY q b.n3 j2) y3 w1 y5 y2 z7 z4 w8 w2 y4 w0 H6 X2 p3
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyW (z:=q) z7 p4 (ui6 q rfl) a13 a30 y8 y7 w4 z5 z6 (ujN q y1 pos) (ugj q badL) y3 y5 z1 y2 (EH q pos) z3 z4 w2 y4 z2 H6 p3 z8
  ·exact lyX (z:=q) (⟨⟨cOB q (by simpa only [q,y0] using prices),HA q (le_refl 0)⟩,⟨awi q (by simpa only [q,y0] using prices),cs8 q gate.aLp⟩⟩) p4 (ui6 q rfl) (aYO q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 H3 z5 z6 (ujO q y1 neg) (ugj q badL) y3 y5 z1 y2 z3 H0 z4 w2 y4 z2 H6 p3 z8
theorem l39 {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 512 d->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 512 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .psi db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 512 d C S74->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 512 d C->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have w6:=aeP.1.2
 norm_num at w6
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a27:=btx q fit.size
 have a30:=amC q fine512
 have J7:=urv q r.r2
 have y6:=TZ q b.kJ
 have p6:=ue8 q r.r3
 have y9:=TC q b.kM
 have H2:=Vj q b.p12
 have j0:=ud8 q r.r0
 have p7:=uen q r.r4
 have y8:=ueo q b.p11
 have y7:=Sm q b.lG
 have p5:=ueE q r.r6
 have Q0:=uk5 q r.r7
 have z5:=um3 q jS
 have z6:=un3 q mn
 have S8:=ury q ri
 have p1:=QY q band.cc
 have y3:=Tq q r.dn
 have H4:=ujr q H9
 have z9:=HA q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have L6:=ujs q r.ixn
 have j6:=ufd q r.ha
 have z1:=RL q band.cap
 have j7:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j8:=VB q b.lH
 have z7:=UK q b.p8
 have L1:=ujf q b.mI
 have z4:=QG q band.xx
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z2:=Ot q b.n3
 have D4:=a9v q prices
 have D5:=hLr q TF
 have p4:=cLu q prices
 have p3:=aJB q prices
 have C6:=lVq q TF
 have C7:=lVB q TF
 have D7:=hM5 q TF
 have D9:=hMH q TF
 have z8:=uyu q prices
 have S4:=bxL q prices
 have L0:=uml q geo.tr.1
 have G1:=aK2 q band
 have Q4:=aUj q geo.tr.2
 have Q8:=brh q band
 have Q9:=hKy q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hI8 (z:=q) (⟨⟨⟨fBL q prices,Np q b.hz⟩,⟨proofY197 q (by dsimp only[q];linarith only[jR,mv.dn]),proofY441 q jR⟩⟩,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩) (urv q r.r2) (Sm q b.lG) (ana q mv.dn mv.tn (w9 mv.dn jR)) (aPf q (w9 mv.dn jR)) (ujr q H9) (HA q r.tn) (VB q b.lH) (ujf q b.mI) (QG q band.xx) (ug5 q rfl) (bYa q prices) (a8P q gate.aq6) (uqG q geo.tr.1) (crh q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,biX h⟩)) a11 (aYO q prices) G1 a10 a19 a30 y6 p6 p7 z5 z6 (ujN q y1 pos) (ahl q mv.dn mv.tn (w9 mv.dn jR)) h8 y5 j6 z1 j7 y2 (EH q pos) y4 w0 z2 p3
  ·exact hI9 (z:=q) (proofY441 q jR) (fBL q prices) (ana q mv.dn mv.tn (w9 mv.dn jR)) (aPf q (w9 mv.dn jR)) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (ujr q H9) (HA q r.tn) (ug5 q rfl) (bYa q prices) (a8P q gate.aq6) (uyu q prices) (bOh q band) z4 (crh q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,biX h⟩)) (Np q b.hz) (NT q gate.nqFour76) a11 p1 (aYO q prices) G1 a10 a19 a30 y6 p6 j0 p7 p5 z5 z6 (ujO q y1 neg) (ahl q mv.dn mv.tn (w9 mv.dn jR)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 p3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hJb (z:=q) a19 y6 y9 y8 y7 z5 z6 (ugb q jR) (ujN q y1 pos) y3 z9 y5 z1 y2 z7 w0 z2 p3 z8
  ·exact hJc (z:=q) a19 y6 y9 y8 y7 p5 z5 z6 (ugb q jR) (ujO q y1 neg) y3 H4 z9 L6 z1 y2 z3 w2 w0 z2 p3 z8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHw (z:=q) (⟨⟨a1M q prices,⟨a19,unh q r.bn⟩⟩,⟨awi q prices,⟨Np q b.hz,bya q prices⟩⟩⟩) (dxR q prices) (VJ q b.r0) z3 (emq q TF) (bN8 q prices) (u3s q boostT) (aYO q prices) (afG q geo.tr.2) (bP3 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(dE0 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dE1 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(dE2 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dE3 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(dE4 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(dE5 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (dE6 q J75 jf75 jp75)))) L0 (Lc q gate.crossFour73) a30 J7 y6 y9 H2 y8 y7 z5 z6 (fm8 q w6 pos) (ujN q y1 pos) S8 p1 y3 H4 z9 y5 y2 (EH q pos) j8 z7 L1 z4 w2 y4 w0 z2 D4 D5 p4 p3 C6 C7 D7 D9 z8 S4 Q8 L0 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lHx (z:=q) (dxR q prices) (awi q prices) (RL q band.cap) (Np q b.hz) (bya q prices) (ui6 q ht) (bN8 q prices) (if1 q prices) (cpX q band) (uiz q b.r3) (uhS q b.mI) (uwd q b.r2) (bP3 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(dE0 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dE1 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(dE2 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dE3 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(dE4 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(dE5 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (dE6 q J75 jf75 jp75)))) (VJ q b.r0) (u3s q boostT) z7 (Ql q b.kU) (aYO q prices) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(fXj q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(fXk q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩) | d=>exact(Or.inr (Or.inl ⟨(fXl q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(fXm q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (fXn q J75 jf75 jp75)))) a13 a27 a30 y6 y9 H2 y8 y7 p5 Q0 z5 z6 (fm9 q w6 neg) (ujO q y1 neg) p1 y3 H4 z9 y5 L6 y2 z3 j8 z4 w2 y4 w0 z2 D4 D5 p4 p3 D7 D9 z8 S4 G1 Q9 Q4 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z0
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have w6:=aeP.1.2
   norm_num at w6
   have a13:=amB q gate.crossEven73
   have a17:=aek q z0
   have a30:=amC q fine512
   have J7:=urv q r.r2
   have y6:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have S6:=uz4 q r.r5
   have H2:=Vj q b.p12
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have y7:=Sm q b.lG
   have p5:=ueE q r.r6
   have z5:=um3 q jS
   have z6:=un3 q mn
   have h4:=uft q boost0
   have p1:=QY q band.cc
   have y3:=Tq q r.dn
   have h7:=uiY q bound
   have L4:=uid q gm
   have h9:=uiE q gn
   have j6:=ufd q r.ha
   have h3:=ug3 q jn
   have j9:=uge q lm
   have j7:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have j8:=VB q b.lH
   have z7:=UK q b.p8
   have L1:=ujf q b.mI
   have z4:=QG q band.xx
   have y4:=Ss q b.n0
   have w0:=O2 q b.n1
   have z2:=Ot q b.n3
   have D5:=hLr q TF
   have p4:=cLu q prices
   have p3:=aJB q prices
   have D7:=hM5 q TF
   have D9:=hMH q TF
   have z8:=uyu q prices
   have S4:=bxL q prices
   have G1:=aK2 q band
   have J4:=uqG q geo.tr.1
   have J2:=cpo q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lHy (z:=q) (dxR q prices) (ugu q r.ht) (bya q prices) (bYa q prices) (aSR q z0) (aM0 q z0) (avc q z0) (ain q bad6) (u3s q boostT) (umJ q ln) (auL q z0) (az4 q z0) (bN8 q prices) (HA q r.tn) (af5 q z0) (aiI q bad7) (aYO q prices) (afG q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(dE0 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dE1 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(dE2 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dE3 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(dE4 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(dE5 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (dE6 q J75 jf75 jp75)))) (f4T q TF) (anP q bad4) a13 a17 a30 J7 p6 S6 H2 p7 y7 z5 z6 (fm8 q w6 pos) (ujN q y1 pos) h4 y3 h7 L4 h9 j6 h3 j9 j7 y2 (EH q pos) j8 z7 L1 z4 y4 w0 z2 D5 p4 p3 D7 D9 z8 S4 J2 J4
   ·exact lHz (z:=q) (⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA⟩,⟨bOh q band,(by rcases mv.Ov.fst with q81|q81;left;exact proofY158 q q81;right;exact proofY159 q q81)⟩⟩) (az4 q z0) (bN8 q prices) (ugu q r.ht) (bya q prices) (bYa q prices) (avc q z0) (am8 q z0) (auL q z0) (b1F q TF) (iAt q prices) (dxR q prices) (emq q TF) (btl q band) (u3s q boostT) (umJ q ln) (af5 q z0) (aiI q bad7) (HA q r.tn) (aYO q prices) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨⟨(dE0 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dE1 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩,⟨(dE2 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(dE3 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(dE4 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(dE5 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (dE6 q J75 jf75 jp75)))) (TC q b.kM) (uid q gm) (ain q bad6) (Ql q b.kU) (f4T q TF) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(fXj q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(fXk q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩) | d=>exact(Or.inr (Or.inl ⟨(fXl q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(fXm q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (fXn q J75 jf75 jp75)))) (anP q bad4) a17 a30 y6 p6 j0 p7 p5 z5 z6 (fm9 q w6 neg) (ujO q y1 neg) h4 p1 y3 h7 h9 j6 h3 j9 j7 y2 z3 z7 z4 y4 w0 z2 D5 p4 p3 D7 D9 z8 S4 G1
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have a17:=aek q z0
   have a19:=Sx q gate.short41b
   have a30:=amC q fine512
   have y6:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have y9:=TC q b.kM
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have p5:=ueE q r.r6
   have z5:=um3 q jS
   have z6:=un3 q mn
   have C0:=hET q le
   have h4:=uft q boost0
   have y3:=Tq q r.dn
   have J8:=ulq q jt
   have y5:=udy q r.un
   have h9:=uiE q gn
   have j6:=ufd q r.ha
   have z1:=RL q band.cap
   have j9:=uge q lm
   have j7:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z4:=QG q band.xx
   have y4:=Ss q b.n0
   have z2:=Ot q b.n3
   have z8:=uyu q prices
   have S4:=bxL q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lHA (z:=q) a17 a19 a30 y6 p6 y9 p7 z5 z6 (ujN q y1 pos) C0 (ugM q jR) h4 y3 J8 y5 h9 z1 j9 y2 z4 y4 z2 z8 S4
   ·exact lHB (z:=q) a17 a19 a30 y6 p6 j0 p7 p5 z5 z6 (ujO q y1 neg) (ugM q jR) h4 y3 J8 y5 h9 j6 z1 j9 j7 y2 z3 z4 y4 z2 z8 S4
theorem mJe {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 512 d->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 512 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 512 d C S74->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 512 d C->0<=d.total 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a30:=amC q fine512
 have y6:=TZ q b.kJ
 have y9:=TC q b.kM
 have y8:=ueo q b.p11
 have y7:=Sm q b.lG
 have w4:=VJ q b.r0
 have H3:=uiz q b.r3
 have z5:=um3 q jS
 have z6:=un3 q mn
 have S8:=ury q ri
 have p1:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have z9:=HA q (le_refl 0)
 have w1:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j8:=VB q b.lH
 have z7:=UK q b.p8
 have H0:=uhS q b.mI
 have z4:=QG q band.xx
 have w8:=Ql q b.kU
 have w2:=ug5 q rfl
 have D3:=Np q b.hz
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z2:=Ot q b.n3
 have J9:=dG3 q (by simpa only [q,y0] using prices)
 have G3:=lTc q (by simpa only [q,y0] using TF) rfl
 have H7:=lTE q (by simpa only [q,y0] using TF) rfl
 have p4:=cLu q (by simpa only [q,y0] using prices)
 have p3:=aJB q (by simpa only [q,y0] using prices)
 have z8:=uyu q (by simpa only [q,y0] using prices)
 have J5:=uws q geo.tr.1
 have L5:=usA q geo.tr.2
 have K1:=uvs q geo.tr.1
 have K2:=u0M q geo.tr.2
 have L9:=fru q band
 have J6:=hKD q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp7 (z:=q) a19 y6 y9 y8 y7 z5 z6 (ugS q jR) (ujN q y1 pos) y3 y5 z1 y2 z7 w8 y4 z2 J9 z8
  ·exact fp8 (z:=q) a19 y6 y9 y8 y7 w4 z5 z6 (ugS q jR) (ujO q y1 neg) y3 y5 z1 y2 z3 w8 y4 z2 J9 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lxZ (z:=q) (TZ q b.kJ) (awi q (by simpa only [q,y0] using prices)) (RL q band.cap) (Np q b.hz) y8 w4 z3 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(btn q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(bto q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(btn q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(bto q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | z=>exact(Or.inr ⟨(cwP q J75 jf75 (by simpa only [q,y0] using jp75)),(cwQ q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) a18 w8 (ejA q (by simpa only [q,y0] using TF)) a9 a20 a30 y9 y7 z5 z6 (uf9 q jR) (ujN q y1 pos) y3 z9 w1 y5 y2 (EH q pos) j8 z4 w2 y4 w0 G3 H7 p3 z8 L9 K1 L5
  ·exact lx0 (z:=q) (awi q (by simpa only [q,y0] using prices)) (Np q b.hz) a18 (btl q band) w8 z7 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(btn q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(bto q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(btn q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75)),(bto q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))⟩) | z=>exact(Or.inr ⟨(cwP q J75 jf75 (by simpa only [q,y0] using jp75)),(cwQ q J75 jf75 (by simpa only [q,y0] using jp75))⟩)) (ejA q (by simpa only [q,y0] using TF)) a9 a20 a30 y6 y9 y8 y7 w4 z5 z6 (uf9 q jR) (ujO q y1 neg) p1 y3 z9 w1 y5 y2 z3 z4 w2 y4 w0 G3 H7 p3 z8 J6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp9 (z:=q) a30 (bg6 q (by simpa only [q,y0] using prices)) (a1M q (by simpa only [q,y0] using prices)) y7 j8 (acQ q geo.tr.1) (afG q geo.tr.2) (Nb q gate.crossEven73x77) a13 (ahs q jR) y6 y9 y8 z5 z6 (ujN q y1 pos) y3 w1 y5 z1 y2 (EH q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact fqa (z:=q) a30 p1 (bg6 q (by simpa only [q,y0] using prices)) (a1M q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a13 (ahs q jR) y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lx1 (z:=q) (⟨Vj q b.p12,uoP q b.r1⟩) (VJ q b.r0) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) (OS q b.lH) w1 (a8v q (by simpa only [q,y0] using prices)) (aK2 q band) (ad7 q gate.cross22) D3 (a9v q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (cbl q (by simpa only [q,mul_zero,add_zero] using TF)) (aW1 q band) y7 j8 L5 (u2A q geo.tr.1) a30 p3 a9 a18 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugA q jR) y3 z9 y5 z1 y2 (EH q pos) z7 z4 w8 w2 y4 H7 z8
  ·exact lx2 (z:=q) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) w1 (cbl q (by simpa only [q,mul_zero,add_zero] using TF)) (a8v q (by simpa only [q,y0] using prices)) p1 D3 (a9v q (by simpa only [q,y0] using prices)) (brh q band) a30 p3 a9 a18 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugA q jR) y3 z9 y5 z1 y2 z3 z4 w8 w2 y4 H7 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lx3 (z:=q) (uiz q b.r3) (awi q (by simpa only [q,y0] using prices)) (Vj q b.p12) y7 w1 j8 (ujf q b.mI) (a1M q (by simpa only [q,y0] using prices)) (a8v q (by simpa only [q,y0] using prices)) J5 (cbl q (by simpa only [q,mul_zero,add_zero] using TF)) (abq q gate.crossRear9) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (aar q gate.cross3) z9 w8 w0 p1 J6 (Lc q gate.crossFour73) a13 a30 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugL q jR) y3 y5 z1 y2 (EH q pos) z7 z4 w2 y4 H7 p3 z8
  ·exact lx4 (z:=q) (a8v q (by simpa only [q,y0] using prices)) (awi q (by simpa only [q,y0] using prices)) a9 w1 (cOB q (by simpa only [q,y0] using prices)) p4 (abq q gate.crossRear9) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (cbl q (by simpa only [q,y0] using TF)) (aar q gate.cross3) z9 w8 w0 p1 L9 (Lc q gate.crossFour73) a13 a30 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugL q jR) y3 y5 z1 y2 z3 z4 w2 y4 H7 p3 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqb (z:=q) (⟨⟨w4,⟨uoP q b.r1,cOB q (by simpa only [q,y0] using prices)⟩⟩,⟨HA q (le_refl 0),⟨awi q (by simpa only [q,y0] using prices),z3⟩⟩⟩) (Vj q b.p12) (abq q gate.crossRear9) (QY q band.cc) (ujf q b.mI) (O2 q b.n1) (aJB q (by simpa only [q,y0] using prices)) (cpW q band) (bOh q band) a30 (a1M q (by simpa only [q,y0] using prices)) y7 j8 (Nb q gate.crossEven73x77) L5 (u2A q geo.tr.1) (aZw q gate.crossEven75x77) (asv q gate.crossEven75) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugK q jR) y3 w1 y5 z1 y2 (EH q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact fqc (z:=q) (cOB q (by simpa only [q,mul_zero,add_zero] using prices)) (HA q (le_refl 0)) (awi q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) p1 (abq q gate.crossRear9) (aK2 q band) w0 p3 (Nb q gate.crossEven73x77) (a1M q (by simpa only [q,mul_zero,add_zero] using prices)) a30 (aW1 q band) (asv q gate.crossEven75) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugK q jR) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqd (z:=q) (⟨awi q (by simpa only [q,y0] using prices),w0⟩) z9 (bg6 q (by simpa only [q,y0] using prices)) (a1M q (by simpa only [q,y0] using prices)) (amC q fine512) (Sm q b.lG) (VB q b.lH) (acQ q geo.tr.1) (afG q geo.tr.2) (cpT q band) (Or.inr (Or.inr (ilN q (by simpa only [q,mul_zero,add_zero] using TF)))) (Nb q gate.crossEven73x77) a13 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugJ q jR) y3 w1 y5 z1 y2 (EH q pos) z7 z4 w8 y4 z2 p4 z8
  ·exact fqe (z:=q) (HA q (le_refl 0)) (amC q fine512) (awi q (by simpa only [q,y0] using prices)) (O2 q b.n1) (bg6 q (by simpa only [q,mul_zero,add_zero] using prices)) (Nb q gate.crossEven73x77) (aar q gate.cross3) a13 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugJ q jR) y3 w1 y5 z1 y2 z3 z4 w8 y4 z2 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lx5 (z:=q) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) (Np q b.hz) a30 w1 (a9v q (by simpa only [q,y0] using prices)) (cbl q (by simpa only [q,mul_zero,add_zero] using TF)) (a8v q (by simpa only [q,y0] using prices)) (aK2 q band) p3 a9 a18 y6 y9 y8 z5 z6 (ujN q y1 pos) (ugC q jR) y3 z9 y5 z1 y2 (EH q pos) z7 z4 w8 w2 y4 H7 z8
  ·exact lx6 (z:=q) (⟨cbG q gate.aBO,payRN0h512G q (by simpa only [q,y0] using prices)⟩) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) (Np q b.hz) a30 p1 w1 (a9v q (by simpa only [q,y0] using prices)) (cbl q (by simpa only [q,mul_zero,add_zero] using TF)) (a8v q (by simpa only [q,y0] using prices)) (aK2 q band) p3 a9 a18 y6 y9 y8 y7 w4 z5 z6 (ujO q y1 neg) (ugC q jR) y3 z9 y5 z1 y2 z3 z4 w8 w2 y4 H7 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lx7 (z:=q) p4 p3 (aYO q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 z5 z6 (ujN q y1 pos) (ugE q jR) S8 y3 y5 z1 y2 (EH q pos) z3 z4 w2 y4 z2 H7 z8
  ·exact ly8 (z:=q) p4 p3 (aYO q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 H3 z5 z6 (ujO q y1 neg) (ugE q jR) S8 y3 y5 z1 y2 z3 H0 z4 w2 y4 z2 H7 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEc (z:=q) y6 y9 z9 (aYO q (by simpa only [q,y0] using prices)) a10 a19 a30 y8 y7 w4 z5 z6 (ujN q y1 pos) (ugB q jR) y3 w1 y5 y2 (EH q pos) z3 z4 w2 y4 z2 H7 z8
  ·exact lEd (z:=q) z9 y2 (aYO q (by simpa only [q,y0] using prices)) a10 a19 a30 y8 y7 w4 H3 z5 z6 (ujO q y1 neg) (ugB q jR) y3 w1 y5 z3 H0 z4 w2 D3 y4 z2 H7 z8
 ·by_contra! jR
  have j2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lza (z:=q) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) D3 (NT q gate.nqFour76) (azd q h5) (amz q j5) (amY q b.n3 j2) (fyc q (by simpa only [q,y0] using TF)) (cwG q (by simpa only [q,y0] using spduo)) (p0 q j5 b.n3) (a9v q (by simpa only [q,y0] using prices)) a9 a18 a20 a30 y9 y7 z5 z6 (ujN q y1 pos) (ajp q b.n3 h5) y3 z9 w1 y5 z1 y2 (EH q pos) j8 z4 w2 y4 w0 G3 H7 p3 z8 L9 J5 K2
  ·exact lzb (z:=q) (⟨fIU q gate.apT,payRN8h512G q (by simpa only [q,y0] using prices)⟩) (Sx q gate.short41b) (awi q (by simpa only [q,y0] using prices)) D3 (NT q gate.nqFour76) (azd q h5) (amz q j5) a18 (fyc q (by simpa only [q,y0] using TF)) (p0 q j5 b.n3) (cwG q (by simpa only [q,y0] using spduo)) (amY q b.n3 j2) (ejA q (by simpa only [q,y0] using TF)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (a9v q (by simpa only [q,y0] using prices)) a9 a20 a30 y6 y9 y8 y7 z5 z6 (ujO q y1 neg) (ajp q b.n3 h5) p1 y3 z9 w1 y5 y2 z7 z4 w2 y4 w0 G3 H7 p3 z8 J6
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzc (z:=q) z7 p4 (ui6 q rfl) a13 a30 y8 y7 w4 z5 z6 (ujN q y1 pos) (ugj q badL) y3 y5 z1 y2 (EH q pos) z3 z4 w2 y4 z2 H7 p3 z8
  ·exact lzd (z:=q) (⟨⟨cOB q (by simpa only [q,y0] using prices),HA q (le_refl 0)⟩,⟨awi q (by simpa only [q,y0] using prices),cs8 q gate.aLp⟩⟩) p4 (ui6 q rfl) (aYO q (by simpa only [q,y0] using prices)) a13 a30 y8 y7 w4 H3 z5 z6 (ujO q y1 neg) (ugj q badL) y3 y5 z1 y2 z3 H0 z4 w2 y4 z2 H7 p3 z8
theorem l4a {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 512 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 512 d->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 512 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 512 .skip db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 512 d C S74->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 512 d C->0<=d.total 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a30:=amC q fine512
 have y6:=TZ q b.kJ
 have p6:=ue8 q r.r3
 have y9:=TC q b.kM
 have H2:=Vj q b.p12
 have j0:=ud8 q r.r0
 have p7:=uen q r.r4
 have y8:=ueo q b.p11
 have y7:=Sm q b.lG
 have p5:=ueE q r.r6
 have Q0:=uk5 q r.r7
 have z5:=um3 q jS
 have z6:=un3 q mn
 have p1:=QY q band.cc
 have y3:=Tq q r.dn
 have H4:=ujr q H9
 have z9:=HA q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have L6:=ujs q r.ixn
 have j6:=ufd q r.ha
 have z1:=RL q band.cap
 have j7:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j8:=VB q b.lH
 have z7:=UK q b.p8
 have L1:=ujf q b.mI
 have z4:=QG q band.xx
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z2:=Ot q b.n3
 have D4:=a9v q prices
 have K9:=fyc q TF
 have S1:=fse q TF
 have p4:=cLu q prices
 have p3:=aJB q prices
 have D6:=hMY q TF
 have z8:=uyu q prices
 have L0:=uml q geo.tr.1
 have Q4:=aUj q geo.tr.2
 have Q5:=cpC q geo.tr.1
 have J2:=cpo q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hI8 (z:=q) (⟨⟨⟨fBL q prices,Np q b.hz⟩,⟨proofY197 q (by dsimp only[q];linarith only[jR,mv.dn]),proofY441 q jR⟩⟩,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩) (urv q mv.Ov.ldeg) (Sm q b.lG) (ana q mv.dn mv.tn (w9 mv.dn jR)) (aPf q (w9 mv.dn jR)) (ujr q H9) (HA q r.tn) (VB q b.lH) (ujf q b.mI) (QG q band.xx) (ug5 q rfl) (bYa q prices) (a8P q gate.aq6) (uqG q geo.tr.1) (crh q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,biX h⟩)) (Lc q gate.crossFour73) (aYO q prices) (aK2 q band) a10 a19 a30 y6 p6 p7 z5 z6 (ujN q y1 pos) (ahl q mv.dn mv.tn (w9 mv.dn jR)) h8 y5 j6 z1 j7 y2 (EH q pos) y4 w0 z2 p3
  ·exact hI9 (z:=q) (proofY441 q jR) (fBL q prices) (ana q mv.dn mv.tn (w9 mv.dn jR)) (aPf q (w9 mv.dn jR)) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (ujr q H9) (HA q r.tn) (ug5 q rfl) (bYa q prices) (a8P q gate.aq6) (uyu q prices) (bOh q band) z4 (crh q (by intro d E hn hp hl h;simpa only [q,Int.cast_zero,zero_mul,add_zero,mul_zero] using spduo d 0 E ⟨hn,hp,hl,biX h⟩)) (Np q b.hz) (NT q gate.nqFour76) (Lc q gate.crossFour73) p1 (aYO q prices) (aK2 q band) a10 a19 a30 y6 p6 j0 p7 p5 z5 z6 (ujO q y1 neg) (ahl q mv.dn mv.tn (w9 mv.dn jR)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 p3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hJb (z:=q) a19 y6 y9 y8 y7 z5 z6 (ugb q jR) (ujN q y1 pos) y3 z9 y5 z1 y2 z7 w0 z2 p3 z8
  ·exact hJc (z:=q) a19 y6 y9 y8 y7 p5 z5 z6 (ugb q jR) (ujO q y1 neg) y3 H4 z9 L6 z1 y2 z3 w2 w0 z2 p3 z8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHC (z:=q) (awi q prices) (RL q band.cap) (Np q b.hz) (bya q prices) (urv q r.r2) (uoP q b.r1) (bN8 q prices) (cpW q band) (VJ q b.r0) (u3s q boostT) z3 z2 (bxL q prices) (afG q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(btn q Pr (by dsimp only [q];linarith only[tc75]) tp75),(bto q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(btn q Pr (by dsimp only [q];linarith only[tc75]) tp75),(bto q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z=>exact(Or.inr ⟨(cwP q J75 jf75 jp75),(cwQ q J75 jf75 jp75)⟩)) a9 a19 a30 y6 y9 H2 y8 y7 z5 z6 (ujN q y1 pos) p1 y3 H4 z9 y5 y2 (EH q pos) j8 z7 L1 z4 w2 y4 w0 D4 K9 S1 p4 p3 D6 z8 J2 L0 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lHD (z:=q) (awi q prices) (Np q b.hz) (bya q prices) (cbl q TF) (bN8 q prices) (btl q band) (bOh q band) (VJ q b.r0) (unh q r.bn) z2 z7 (bxL q prices) (u3s q boostT) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(btn q Pr (by dsimp only [q];linarith only[tc75]) tp75),(bto q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(btn q Pr (by dsimp only [q];linarith only[tc75]) tp75),(bto q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z=>exact(Or.inr ⟨(cwP q J75 jf75 jp75),(cwQ q J75 jf75 jp75)⟩)) a19 a30 y6 y9 H2 y8 y7 p5 Q0 z5 z6 (ujO q y1 neg) p1 y3 H4 z9 y5 L6 y2 z3 j8 z4 w2 y4 w0 D4 K9 S1 p4 p3 D6 z8 J2 Q5 Q4 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z0
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have a17:=aek q z0
   have a30:=amC q fine512
   have y6:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have y9:=TC q b.kM
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have p5:=ueE q r.r6
   have z5:=um3 q jS
   have z6:=un3 q mn
   have h4:=uft q boost0
   have y3:=Tq q r.dn
   have h7:=uiY q bound
   have L4:=uid q gm
   have h3:=ug3 q jn
   have z1:=RL q band.cap
   have j9:=uge q lm
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z7:=UK q b.p8
   have z4:=QG q band.xx
   have y4:=Ss q b.n0
   have z2:=Ot q b.n3
   have S1:=fse q TF
   have D6:=hMY q TF
   have z8:=uyu q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lHE (z:=q) (uk5 q r.r7) (az4 q z0) (ugu q r.ht) (awi q prices) (bya q prices) (avc q z0) (ap8 q bad8) (anK q z0) (am8 q z0) (bN8 q prices) (fJv q prices) (afG q geo.tr.2) (ihL q band) (uz4 q r.r5) (uiE q gn) (aJB q prices) (af5 q z0) (O2 q b.n1) (aiR q bad3) (bxL q prices) (HA q r.tn) (umJ q ln) (aiI q bad7) (Vj q b.p12) (Sm q b.lG) (VB q b.lH) (ujf q b.mI) (atm q mv.Ov.lphi) (urv q mv.Ov.ldeg) (ufd q r.ha) (ufe q r.sn) (uml q geo.tr.1) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(btn q Pr (by dsimp only [q];linarith only[tc75]) tp75),(bto q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(btn q Pr (by dsimp only [q];linarith only[tc75]) tp75),(bto q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z=>exact(Or.inr ⟨(cwP q J75 jf75 jp75),(cwQ q J75 jf75 jp75)⟩)) p6 (ain q bad6) (cpo q band) (anP q bad4) a17 a30 y6 y9 j0 p7 z5 z6 (ujN q y1 pos) h4 y3 h7 L4 h3 z1 j9 y2 (EH q pos) z7 z4 y4 z2 S1 D6 z8
   ·exact lHF (z:=q) (⟨awi q prices,(by rcases mv.Ov.fst with q81|q81;left;exact proofY158 q q81;right;exact proofY159 q q81)⟩) (az4 q z0) (bN8 q prices) (ugu q r.ht) (ufd q r.ha) (ufe q r.sn) (bya q prices) (avc q z0) (am8 q z0) (auL q z0) (uiE q gn) (fJv q prices) (af5 q z0) (O2 q b.n1) (aJB q prices) (bxL q prices) (QY q band.cc) (HA q r.tn) (aiR q bad3) (aiI q bad7) (bP3 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(btn q Pr (by dsimp only [q];linarith only[tc75]) tp75),(bto q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl ⟨(btn q Pr (by dsimp only [q];linarith only[tc75]) tp75),(bto q Pr (by dsimp only [q];linarith only[tc75]) tp75)⟩) | z=>exact(Or.inr ⟨(cwP q J75 jf75 jp75),(cwQ q J75 jf75 jp75)⟩)) z7 (ain q bad6) (cpo q band) (anP q bad4) a17 a30 y6 p6 y9 j0 p7 p5 z5 z6 (ujO q y1 neg) h4 y3 h7 L4 h3 z1 j9 y2 z3 z4 y4 z2 S1 D6 z8
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have a9:=aeZ q gate.crossPlus73
   have a17:=aek q z0
   have a20:=ajC q gate.wr72
   have a43:=aAf q fit.aoy
   have y6:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have y9:=TC q b.kM
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have p5:=ueE q r.r6
   have z5:=um3 q jS
   have z6:=un3 q mn
   have h4:=uft q boost0
   have y3:=Tq q r.dn
   have J8:=ulq q jt
   have y5:=udy q r.un
   have h9:=uiE q gn
   have j6:=ufd q r.ha
   have z1:=RL q band.cap
   have j9:=uge q lm
   have j7:=ufe q r.sn
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z4:=QG q band.xx
   have w8:=Ql q b.kU
   have y4:=Ss q b.n0
   have C2:=ejA q TF
   have S1:=fse q TF
   have z8:=uyu q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lHG (z:=q) (bg6 q prices) (amC q fine512) (Np q b.hz) (dG3 q prices) (HA q r.tn) j6 j7 (Ot q b.n3) (j4 q fit.range) (by change (23068672+((-12)*q.x10+((-44)*q.x14+((-27)*q.x15+((-60)*q.x17+(16*q.x18+((-22)*q.x19+((-120)*q.x4+((-112)*q.x5+52*q.x6)))))))))<=0;dsimp only [q];unfold afU at le;linarith only [le]) (bxL q prices) a9 a17 a20 a43 y6 p6 y9 p7 z5 z6 (ujN q y1 pos) (ugM q jR) h4 y3 J8 y5 h9 z1 j9 y2 z4 w8 y4 C2 S1 z8
   ·exact lHH (z:=q) (Sx q gate.short41b) (amC q fine512) (ugu q r.ht) (Ot q b.n3) (bya q prices) a17 a20 a43 y6 p6 j0 p7 p5 z5 z6 (ujO q y1 neg) (ugM q jR) h4 y3 J8 y5 h9 j6 z1 j9 j7 y2 z3 z4 w8 y4 S1 z8
theorem mJf {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 64 d->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 64 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 64 d C S74->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 64 d C->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have J1:=(band.cut64x73 rfl).2
 have j1:=band.triple64x73 rfl
 have y1:=aeP.1.1
 norm_num at y1
 have w6:=aeP.1.2
 norm_num at w6
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a65:=aE6 q j1
 have y6:=TZ q b.kJ
 have y9:=TC q b.kM
 have y8:=ueo q b.p11
 have y7:=Sm q b.lG
 have w4:=VJ q b.r0
 have H3:=uiz q b.r3
 have w3:=ume q jS
 have w5:=uph q mn
 have p2:=usm q J1
 have j3:=edE q w6
 have p1:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have z9:=HA q (le_refl 0)
 have w1:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have z7:=UK q b.p8
 have H0:=uhS q b.mI
 have z4:=QG q band.xx
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z2:=Ot q b.n3
 have H1:=cxr q (by simpa only [q,y0] using TF)
 have S7:=aXb q (by simpa only [q,y0] using prices)
 have L2:=f9Q q (by simpa only [q,y0] using TF)
 have L8:=fyd q (by simpa only [q,y0] using TF) rfl
 have w7:=uwx q (by simpa only [q,y0] using prices)
 have h6:=fsm q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lze (z:=q) p2 z9 y4 H1 (aUS q (by simpa only [q,y0] using TF)) a8 a19 a65 y6 y9 y8 y7 w3 w5 j3 (ui2 q y1 pos) (ugS q jR) y3 w1 y5 z1 y2 z7 w2 z2 L8 w7
  ·exact lzf (z:=q) p1 z9 z4 y4 H1 (aUS q (by simpa only [q,y0] using TF)) a8 a19 a65 y6 y9 y8 y7 w3 w5 j3 (ui3 q y1 neg) (ugS q jR) y3 w1 y5 z1 y2 z7 w2 z2 L8 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzg (z:=q) (aIq q (by simpa only [q,y0] using prices)) w0 (aQP q (by simpa only [q,y0] using prices)) (aUS q (by simpa only [q,y0] using TF)) (auj q band) (avf q band) w5 (adB q gate.short63) (aRg q (by simpa only [q,y0] using prices)) a20 a65 y6 y9 y8 y7 w3 p2 j3 (ui2 q y1 pos) (uf9 q jR) y3 w1 y5 z1 y2 (EH q pos) z7 y4 L2 w7
  ·exact lzh (z:=q) (aIq q (by simpa only [q,y0] using prices)) p2 w0 (aQP q (by simpa only [q,y0] using prices)) (aUS q (by simpa only [q,y0] using TF)) (auj q band) (avf q band) w4 w5 (adB q gate.short63) z3 (aRg q (by simpa only [q,y0] using prices)) a20 a65 y6 y9 y8 y7 w3 j3 (ui3 q y1 neg) (uf9 q jR) p1 y3 w1 y5 z1 y2 z7 z4 y4 L2 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzi (z:=q) H1 (aUS q (by simpa only [q,y0] using TF)) a12 (ahs q jR) a65 y6 y9 y8 y7 w3 w5 p2 j3 (ui2 q y1 pos) y3 w1 y5 y2 z7 w2 y4 z2 L8 w7 h6
  ·exact lzj (z:=q) H1 (aUS q (by simpa only [q,y0] using TF)) a12 (ahs q jR) a65 y6 y9 y8 y7 w4 w3 w5 p2 j3 (ui3 q y1 neg) y3 w1 y5 y2 z3 w2 y4 z2 L8 w7 h6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzl (z:=q) (aIq q (by simpa only [q,y0] using prices)) (O2 q b.n1) w1 (aRg q (by simpa only [q,y0] using prices)) (adB q gate.short63) (aUS q (by simpa only [q,y0] using TF)) a9 a20 a65 y6 y9 y8 y7 w3 w5 j3 (ui2 q y1 pos) (ugA q jR) y3 z9 y5 z1 y2 z7 w2 y4 L8 w7
  ·exact lzm (z:=q) (aIq q (by simpa only [q,y0] using prices)) (O2 q b.n1) w1 z7 (aRg q (by simpa only [q,y0] using prices)) (adB q gate.short63) (aUS q (by simpa only [q,y0] using TF)) a9 a20 a65 y6 y9 y8 y7 w4 w3 w5 j3 (ui3 q y1 neg) (ugA q jR) y3 z9 y5 z1 y2 z3 w2 y4 L8 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzn (z:=q) (aAO q (by simpa only [q,y0] using prices)) h6 (abq q gate.crossRear9) (aRg q (by simpa only [q,y0] using prices)) (aQP q (by simpa only [q,y0] using prices)) (aUS q (by simpa only [q,y0] using TF)) (aMM q band) (avH q band) a12 (uoP q b.r1) z3 H0 w0 (Lc q gate.crossFour73) a13 a65 y6 y9 y8 y7 w3 w5 p2 j3 (ui2 q y1 pos) (ugL q jR) y3 z9 y5 z1 y2 z7 y4 L2 w7
  ·exact lzo (z:=q) (aAO q (by simpa only [q,y0] using prices)) h6 (abq q gate.crossRear9) w4 (aRg q (by simpa only [q,y0] using prices)) (aQP q (by simpa only [q,y0] using prices)) (aUS q (by simpa only [q,y0] using TF)) (aMM q band) (avH q band) a12 (uoP q b.r1) z3 H0 w0 (Lc q gate.crossFour73) a13 a65 y6 y9 y8 y7 w3 w5 p2 j3 (ui3 q y1 neg) (ugL q jR) y3 z9 y5 z1 y2 z7 y4 L2 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzp (z:=q) a13 (aUS q (by simpa only [q,y0] using TF)) a12 a65 y6 y9 y8 y7 w3 w5 p2 j3 (ui2 q y1 pos) (ugK q jR) y3 w1 y5 z1 y2 z7 w2 y4 L8 w7 h6
  ·exact lzq (z:=q) a13 (aUS q (by simpa only [q,y0] using TF)) a12 a65 y6 y9 y8 y7 w4 w3 w5 p2 j3 (ui3 q y1 neg) (ugK q jR) y3 w1 y5 z1 y2 z3 w2 y4 L8 w7 h6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzr (z:=q) H1 (aUS q (by simpa only [q,y0] using TF)) a12 a65 y6 y9 y8 y7 w3 w5 p2 j3 (ui2 q y1 pos) (ugJ q jR) y3 w1 y5 y2 z7 w2 y4 z2 L8 w7 h6
  ·exact lzs (z:=q) H1 (aUS q (by simpa only [q,y0] using TF)) a12 a65 y6 y9 y8 y7 w4 w3 w5 p2 j3 (ui3 q y1 neg) (ugJ q jR) y3 w1 y5 y2 z3 w2 y4 z2 L8 w7 h6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzt (z:=q) (⟨⟨⟨⟨Vj q b.p12,VB q b.lH⟩,⟨ujf q b.mI,⟨Np q b.hz,proofY48 q gate.bOo⟩⟩⟩,avH q band⟩,⟨(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩),(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩⟩) (QY q band.cc) (aIq q (by simpa only [q,y0] using prices)) (RL q band.cap) (QG q band.xx) (Ql q b.kU) (Ot q b.n3) (cxr q (by simpa only [q,y0] using TF)) (bcL q band) (aF7 q band) y7 p2 z9 w7 (aQP q (by simpa only [q,y0] using prices)) (aUS q (by simpa only [q,y0] using TF)) a9 a19 a20 a65 y6 y9 y8 w3 w5 j3 (ui2 q y1 pos) (ugC q jR) y3 w1 y5 y2 (EH q pos) z7 w2 y4 S7 L8
  ·exact lzu (z:=q) (⟨⟨⟨⟨⟨Vj q b.p12,uwd q b.r2⟩,⟨VB q b.lH,H0⟩⟩,⟨⟨cbG q gate.aBO,payRN2h64aux q (by simpa only [q,y0] using TF)⟩,⟨proofY12 q b.kJ,⟨proofY263 q (by have h81:=aeP.1.2;norm_num at h81;dsimp only[q];linarith only[h81]),proofY48 q gate.bOo⟩⟩⟩⟩,⟨avH q band,aIH q band⟩⟩,⟨⟨aJK q band,(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩)⟩,⟨(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩),(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81)⟩⟩⟩) (VJ q b.r0) (uph q mn) (aIq q (by simpa only [q,y0] using prices)) (RL q band.cap) (OS q b.lH) (Ql q b.kU) (Ot q b.n3) (bcL q band) (aF7 q band) z9 z4 w7 (aQP q (by simpa only [q,y0] using prices)) (aUS q (by simpa only [q,y0] using TF)) a9 a19 a20 a65 y6 y9 y8 y7 w3 j3 (ui3 q y1 neg) (ugC q jR) p1 y3 w1 y5 y2 z7 w2 y4 S7 L8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzw (z:=q) w0 (aQP q (by simpa only [q,y0] using prices)) a12 a13 a65 y8 y7 w4 w3 w5 p2 j3 (ui2 q y1 pos) (ugE q jR) y3 y5 y2 (EH q pos) z3 y4 H1 S7 L2 w7
  ·exact lzx (z:=q) w0 (aQP q (by simpa only [q,y0] using prices)) a12 a13 a65 y8 y7 w4 H3 w3 w5 p2 j3 (ui3 q y1 neg) (ugE q jR) y3 y5 y2 z3 H0 y4 H1 S7 L2 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEe (z:=q) (ui6 q ht) (Ot q b.n3) (aQP q (by simpa only [q,y0] using prices)) a19 a65 y6 y9 y8 y7 w4 w3 w5 p2 j3 (ui2 q y1 pos) (ugB q jR) y3 z9 y5 y2 z3 y4 w0 H1 L2
  ·exact lEf (z:=q) (uiz q b.r3) (ui6 q ht) (uhS q b.mI) (Ot q b.n3) (aQP q (by simpa only [q,y0] using prices)) a19 a65 y6 y9 y8 y7 w4 w3 w5 p2 j3 (ui3 q y1 neg) (ugB q jR) y3 z9 y5 y2 z3 y4 w0 H1 L2
 ·by_contra! jR
  have j2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzy (z:=q) (aAO q (by simpa only [q,y0] using prices)) (amy q j2) (b1E q (by simpa only [q,mul_zero,add_zero] using prices)) (f6t q (by simpa only [q,mul_zero,add_zero] using TF)) (ad7 q gate.cross22) (adB q gate.short63) z9 p1 (a9f q band) y7 w7 a9 (aQP q (by simpa only [q,y0] using prices)) (cwH q (by simpa only [q,y0] using spduo)) (amY q b.n3 j2) (p0 q j5 b.n3) a19 a20 a65 y6 y9 y8 w3 w5 p2 j3 (ui2 q y1 pos) (ajp q b.n3 h5) y3 w1 y5 y2 (EH q pos) z7 y4 w0 L2
  ·exact lzz (z:=q) (aAO q (by simpa only [q,y0] using prices)) (amy q j2) (ad7 q gate.cross22) (VB q b.lH) (b1E q (by simpa only [q,y0] using prices)) z9 (f6t q (by simpa only [q,y0] using TF)) (aRg q (by simpa only [q,y0] using prices)) (Ql q b.kU) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (ezl q band) (aIH q band) w5 p2 w7 a9 (aQP q (by simpa only [q,y0] using prices)) (cwH q (by simpa only [q,y0] using spduo)) (amY q b.n3 j2) (p0 q j5 b.n3) a19 a20 a65 y6 y9 y8 y7 w3 j3 (ui3 q y1 neg) (ajp q b.n3 h5) p1 y3 w1 y5 y2 z7 z4 y4 w0 L2
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzA (z:=q) (⟨z2,⟨aAO q (by simpa only [q,y0] using prices),cbF q gate.aDA⟩⟩) p1 z4 (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (auK q band) w1 (aQP q (by simpa only [q,y0] using prices)) h6 z7 w0 a12 a13 a65 y8 y7 w4 w3 w5 p2 j3 (ui2 q y1 pos) (ugj q badL) y3 z9 y5 y2 (EH q pos) z3 y4 H1 L2 w7
  ·exact lzB (z:=q) (Lc q gate.crossFour73) (Ot q b.n3) (aAO q (by simpa only [q,y0] using prices)) p1 z4 (abq q gate.crossRear9) (auK q band) w1 (aQP q (by simpa only [q,y0] using prices)) h6 (uwd q b.r2) (uoP q b.r1) w0 a12 a13 a65 y8 y7 w4 H3 w3 w5 p2 j3 (ui3 q y1 neg) (ugj q badL) y3 z9 y5 y2 z3 H0 y4 H1 L2 w7
theorem l4b {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 64 d->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 64 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 64 d C S74->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 64 d C->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have J1:=(band.cut64x73 rfl).2
 have j1:=band.triple64x73 rfl
 have y1:=aeP.1.1
 norm_num at y1
 have w6:=aeP.1.2
 norm_num at w6
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a65:=aE6 q j1
 have y6:=TZ q b.kJ
 have p6:=ue8 q r.r3
 have y9:=TC q b.kM
 have j0:=ud8 q r.r0
 have p7:=uen q r.r4
 have y8:=ueo q b.p11
 have y7:=Sm q b.lG
 have p5:=ueE q r.r6
 have w3:=ume q jS
 have w5:=uph q mn
 have p2:=usm q J1
 have j3:=edE q w6
 have p1:=QY q band.cc
 have y3:=Tq q r.dn
 have H4:=ujr q H9
 have z9:=HA q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have L6:=ujs q r.ixn
 have j6:=ufd q r.ha
 have z1:=RL q band.cap
 have j7:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have z7:=UK q b.p8
 have z4:=QG q band.xx
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z2:=Ot q b.n3
 have H1:=cxr q TF
 have S7:=aXb q prices
 have L2:=f9Q q TF
 have Q2:=hMm q TF
 have w7:=uwx q prices
 have G0:=ejn q TF
 have S5:=fsY q TF
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHI (z:=q) (⟨aIq q prices,⟨dvb q prices,fIV q gate.aM3⟩⟩) (ana q mv.dn mv.tn (w9 mv.dn jR)) (avH q band) (aJK q band) p1 z4 (Ql q b.kU) (aIH q band) (NT q gate.nqFour76) (Lc q gate.crossFour73) a65 y6 p6 j0 p7 p5 w3 w5 p2 j3 (ui2 q y1 pos) (ahl q mv.dn mv.tn (w9 mv.dn jR)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 H1 w7
  ·exact lHJ (z:=q) (⟨aIq q prices,⟨dvb q prices,fIV q gate.aM3⟩⟩) (ana q mv.dn mv.tn (w9 mv.dn jR)) (avH q band) (aJK q band) p1 z4 (Ql q b.kU) (aIH q band) (NT q gate.nqFour76) (Lc q gate.crossFour73) a65 y6 p6 j0 p7 p5 w3 w5 p2 j3 (ui3 q y1 neg) (ahl q mv.dn mv.tn (w9 mv.dn jR)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 H1 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHK (z:=q) a19 a65 y6 y9 y8 y7 w3 w5 (ui2 q y1 pos) (ugb q jR) y3 H4 z9 z1 y2 z7 w2 w0 z2 w7
  ·exact hJd (z:=q) a19 a65 y6 y9 y8 y7 p5 w3 w5 (ui3 q y1 neg) (ugb q jR) y3 H4 z9 L6 z1 y2 z3 w2 w0 z2 w7
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHL (z:=q) (⟨uwd q b.r2,proofCredit q b.n0 ⟨ht,jR⟩⟩) (Sx q gate.short41b) (ujr q H9) (ugu q r.ht) (crp q TF) (aIq q prices) (ug5 q rfl) (Ss q b.n0) (blT q prices) (aAO q prices) (aRg q prices) (Vj q b.p12) y7 (uoP q b.r1) w5 z3 (VB q b.lH) (ujf q b.mI) (acQ q geo.tr.1) (aUS q TF) a65 y6 y9 y8 w3 p2 j3 (ui2 q y1 pos) p1 y3 z9 y5 z1 y2 z7 z4 w0 z2 H1 S7 Q2 w7 G0 S5 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lHM (z:=q) (⟨⟨VJ q b.r0,⟨aUS q TF,proofY187 q (by dsimp only[q];linarith only[neg])⟩⟩,proofCredit q b.n0 ⟨ht,jR⟩⟩) (uoP q b.r1) (uph q mn) (Sx q gate.short41b) (crp q TF) (aIq q prices) (OS q b.lH) (uhS q b.mI) (blT q prices) (aRg q prices) y4 a65 y6 y9 y8 y7 w3 j3 (ui3 q y1 neg) p1 y3 H4 z9 y5 y2 z7 z4 w2 w0 z2 H1 S7 L2 w7 G0 S5 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z0
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have j1:=band.triple64x73 rfl
   have y1:=aeP.1.1
   norm_num at y1
   have w6:=aeP.1.2
   norm_num at w6
   have a17:=aek q z0
   have a65:=aE6 q j1
   have y6:=TZ q b.kJ
   have p6:=ue8 q r.r3
   have y9:=TC q b.kM
   have j0:=ud8 q r.r0
   have p7:=uen q r.r4
   have p5:=ueE q r.r6
   have w3:=ume q jS
   have j3:=edE q w6
   have h4:=uft q boost0
   have p1:=QY q band.cc
   have y3:=Tq q r.dn
   have h7:=uiY q bound
   have L4:=uid q gm
   have z9:=HA q r.tn
   have h3:=ug3 q jn
   have j9:=uge q lm
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z7:=UK q b.p8
   have z4:=QG q band.xx
   have y4:=Ss q b.n0
   have z2:=Ot q b.n3
   have H1:=cxr q TF
   have Q2:=hMm q TF
   have G0:=ejn q TF
   have S5:=fsY q TF
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lHN (z:=q) (am8 q z0) (auL q z0) (crp q TF) (O2 q b.n1) (bFb q prices) (aSR q z0) (a2a q z0) (aHe q z0) (aHf q z0) (aM0 q z0) (Ql q b.kU) (anK q z0) (auK q band) (bcL q band) (ilJ q TF) (fDf q TF) (uz4 q r.r5) (uk5 q r.r7) (umJ q ln) (af5 q z0) (ap8 q bad8) (az7 q bad11) (uph q mn) (usm q J1) (ain q bad6) (aiI q bad7) (aUS q TF) (atm q mv.Ov.lphi) (uwx q prices) (uiE q gn) j0 p5 z3 (Sm q b.lG) (uoP q b.r1) (a9f q band) (Vj q b.p12) z9 z7 (ujf q b.mI) (VB q b.lH) (ujr q H9) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (ug5 q rfl) (bdD q geo.tr.1) (ara q bad5) (aiR q bad3) a17 a65 y6 p6 y9 p7 w3 j3 (ui2 q y1 pos) h4 p1 y3 h7 L4 h3 j9 y2 z4 y4 z2 H1 Q2 G0 S5
   ·exact lHO (z:=q) (⟨aHe q z0,⟨payRN0h64aux q TF,proofY187 q (by dsimp only[q];linarith only[neg])⟩⟩) (auL q z0) (crp q TF) (byl q prices) (O2 q b.n1) (blT q prices) (bFb q prices) (az5 q z0) (aSR q z0) (aMZ q z0) (aHf q z0) (aM0 q z0) (umJ q ln) (aQP q prices) (ap8 q bad8) (az7 q bad11) (anK q z0) (igr q TF) (uiE q gn) (aXb q prices) (uwx q prices) (af5 q z0) (fDf q TF) (bcL q band) y9 y4 (ain q bad6) (aiI q bad7) (aUS q TF) (a9f q band) (ara q bad5) (aiR q bad3) a17 a65 y6 p6 j0 p7 p5 w3 j3 (ui3 q y1 neg) h4 p1 y3 h7 L4 z9 h3 j9 y2 z3 z7 z4 z2 H1 G0 S5
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have j1:=band.triple64x73 rfl
   have y1:=aeP.1.1
   norm_num at y1
   have w6:=aeP.1.2
   norm_num at w6
   have a10:=aba q gate.crossFour68
   have a65:=aE6 q j1
   have y6:=TZ q b.kJ
   have y9:=TC q b.kM
   have j0:=ud8 q r.r0
   have y8:=ueo q b.p11
   have y7:=Sm q b.lG
   have p5:=ueE q r.r6
   have w3:=ume q jS
   have w5:=uph q mn
   have j3:=edE q w6
   have p1:=QY q band.cc
   have y3:=Tq q r.dn
   have h8:=ugu q r.ht
   have y5:=udy q r.un
   have h3:=ug3 q jn
   have z1:=RL q band.cap
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z7:=UK q b.p8
   have y4:=Ss q b.n0
   have z2:=Ot q b.n3
   have X1:=lT6 q TF
   have w7:=uwx q prices
   have S5:=fsY q TF
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lHP (z:=q) (crp q TF) (aIq q prices) (ue8 q r.r3) (usm q J1) (ufd q r.ha) (ufe q r.sn) (aXb q prices) (ejn q TF) (by change (-1)*q.back<=0;dsimp only [q];linarith only [mv.bn]) (ulq q jt) (aUS q TF) (uen q r.r4) p5 (uft q boost0) p1 z3 (QG q band.xx) (ug5 q rfl) (cxr q TF) (j4 q fit.range) (fyd q TF rfl) (uge q lm) (uiE q gn) (aek q z0) a10 a65 y6 y9 j0 y8 y7 w3 w5 j3 (ui2 q y1 pos) (ugM q jR) y3 h8 y5 h3 z1 y2 z7 y4 z2 X1 w7 S5
   ·exact lHQ (z:=q) (uph q mn) (usm q J1) (crp q TF) (aIq q prices) (ufd q r.ha) (ufe q r.sn) (aXb q prices) (ejn q TF) (by change (-1)*q.back<=0;dsimp only [q];linarith only [mv.bn]) (ulq q jt) (aUS q TF) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (QG q band.xx) (ug5 q rfl) (cxr q TF) (j4 q fit.range) (fyd q TF rfl) (uge q lm) (uiE q gn) (aek q z0) a10 a65 y6 y9 j0 y7 p5 w3 j3 (ui3 q y1 neg) (ugM q jR) p1 y3 h8 y5 h3 z1 y2 z3 z7 y4 z2 X1 w7 S5
theorem mJg {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 64 d->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 64 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 64 d C S74->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 64 d C->0<=d.total 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have J1:=(band.cut64x73 rfl).2
 have j1:=band.triple64x73 rfl
 have y1:=aeP.1.1
 norm_num at y1
 have w6:=aeP.1.2
 norm_num at w6
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a65:=aE6 q j1
 have y6:=TZ q b.kJ
 have y9:=TC q b.kM
 have y8:=ueo q b.p11
 have y7:=Sm q b.lG
 have w4:=VJ q b.r0
 have H3:=uiz q b.r3
 have w3:=ume q jS
 have w5:=uph q mn
 have p2:=usm q J1
 have K3:=u1h q b.cor
 have y3:=Tq q (le_refl 0)
 have z9:=HA q (le_refl 0)
 have w1:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have z7:=UK q b.p8
 have H0:=uhS q b.mI
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z2:=Ot q b.n3
 have H5:=aRg q (by simpa only [q,y0] using prices)
 have L7:=i8T q (by simpa only [q,y0] using TF) rfl
 have X3:=lUt q (by simpa only [q,y0] using spduo)
 have H8:=aQP q (by simpa only [q,y0] using prices)
 have w7:=uwx q (by simpa only [q,y0] using prices)
 have h6:=fsm q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzC (z:=q) (aIq q (by simpa only [q,y0] using prices)) (Ss q b.n0) (aXb q (by simpa only [q,y0] using prices)) (biu q (by simpa only [q,y0] using TF)) a8 a19 a65 y6 y9 y8 y7 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) (ugS q jR) y3 w1 y5 z1 y2 z7 w2 z2 L7 w7
  ·exact lzD (z:=q) (aIq q (by simpa only [q,y0] using prices)) (Ss q b.n0) (aXb q (by simpa only [q,y0] using prices)) (biu q (by simpa only [q,y0] using TF)) a8 a19 a65 y6 y9 y8 y7 w4 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) (ugS q jR) y3 w1 y5 z1 y2 z3 w2 z2 L7 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzE (z:=q) (Np q b.hz) (aAO q (by simpa only [q,y0] using prices)) y7 p2 (adB q gate.short63) H8 w7 z9 (Ql q b.kU) (auj q band) (avf q band) a20 a65 y6 y9 y8 w3 w5 (ui2 q y1 pos) (uf9 q jR) y3 w1 y5 z1 y2 (EH q pos) z7 y4 w0 H5
  ·exact lzF (z:=q) (Np q b.hz) (aAO q (by simpa only [q,y0] using prices)) p2 (adB q gate.short63) H8 w7 z9 (Ql q b.kU) (auj q band) (avf q band) a20 a65 y6 y9 y8 y7 w4 w3 w5 (ui3 q y1 neg) (uf9 q jR) y3 w1 y5 z1 y2 z3 y4 w0 H5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzH (z:=q) (Nb q gate.crossEven73x77) (O2 q b.n1) (aAO q (by simpa only [q,y0] using prices)) (biu q (by simpa only [q,y0] using TF)) a12 (ahs q jR) a65 y6 y9 y8 y7 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) y3 w1 y5 z1 y2 z7 w2 y4 z2 L7 h6
  ·exact lzI (z:=q) (Nb q gate.crossEven73x77) (O2 q b.n1) (aAO q (by simpa only [q,y0] using prices)) (biu q (by simpa only [q,y0] using TF)) a12 (ahs q jR) a65 y6 y9 y8 y7 w4 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) y3 w1 y5 z1 y2 z3 w2 y4 z2 L7 h6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzJ (z:=q) (ui6 q ht) (aIq q (by simpa only [q,y0] using prices)) (Np q b.hz) (aAO q (by simpa only [q,y0] using prices)) (adB q gate.short63) H5 (aJK q band) a8 a19 (aXb q (by simpa only [q,y0] using prices)) H8 (aMM q band) (avH q band) (biu q (by simpa only [q,y0] using TF)) a9 a20 a65 y6 y9 y8 y7 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) (ugA q jR) y3 z9 y5 z1 y2 z7 w2 y4 L7 w7
  ·exact lzK (z:=q) (ui6 q ht) (aIq q (by simpa only [q,y0] using prices)) (Np q b.hz) (aAO q (by simpa only [q,y0] using prices)) (adB q gate.short63) H5 (aJK q band) a8 a19 (aXb q (by simpa only [q,y0] using prices)) H8 (aMM q band) (avH q band) (biu q (by simpa only [q,y0] using TF)) a9 a20 a65 y6 y9 y8 y7 w4 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) (ugA q jR) y3 z9 y5 z1 y2 z3 w2 y4 L7 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzL (z:=q) (aAO q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (abq q gate.crossRear9) w1 (Ql q b.kU) H8 (aMM q band) (avH q band) a12 p2 z9 h6 (Lc q gate.crossFour73) a13 a65 y6 y9 y8 y7 w3 w5 (ui2 q y1 pos) (ugL q jR) y3 y5 z1 y2 z7 y4 w0 H5 w7
  ·exact lzM (z:=q) (aAO q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (abq q gate.crossRear9) w1 (Ql q b.kU) H8 (aMM q band) (avH q band) a12 p2 z9 h6 (Lc q gate.crossFour73) a13 a65 y6 y9 y8 y7 w4 w3 w5 (ui3 q y1 neg) (ugL q jR) y3 y5 z1 y2 z3 y4 w0 H5 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzN (z:=q) (Nb q gate.crossEven73x77) (O2 q b.n1) (Ot q b.n3) (aAO q (by simpa only [q,y0] using prices)) (biu q (by simpa only [q,y0] using TF)) a12 a65 y6 y9 y8 y7 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) (ugK q jR) y3 w1 y5 z1 y2 z7 w2 y4 L7 w7 h6
  ·exact lzO (z:=q) (Nb q gate.crossEven73x77) (O2 q b.n1) (Ot q b.n3) (aAO q (by simpa only [q,y0] using prices)) (biu q (by simpa only [q,y0] using TF)) a12 a65 y6 y9 y8 y7 w4 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) (ugK q jR) y3 w1 y5 z1 y2 z3 w2 y4 L7 w7 h6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzP (z:=q) (Nb q gate.crossEven73x77) (O2 q b.n1) (aAO q (by simpa only [q,y0] using prices)) (biu q (by simpa only [q,y0] using TF)) a12 a65 y6 y9 y8 y7 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) (ugJ q jR) y3 w1 y5 z1 y2 z7 w2 y4 z2 L7 h6
  ·exact lzQ (z:=q) (Nb q gate.crossEven73x77) (O2 q b.n1) (aAO q (by simpa only [q,y0] using prices)) (biu q (by simpa only [q,y0] using TF)) a12 a65 y6 y9 y8 y7 w4 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) (ugJ q jR) y3 w1 y5 z1 y2 z3 w2 y4 z2 L7 h6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzS (z:=q) (proofY48 q gate.bOo) (aIq q (by simpa only [q,y0] using prices)) (aba q gate.crossFour68) (ujf q b.mI) (auK q band) (aJK q band) (Vj q b.p12) (uwd q b.r2) w4 z3 (aF7 q band) (VB q b.lH) (ad7 q gate.cross22) (acQ q geo.tr.1) (afG q geo.tr.2) (Ql q b.kU) (Np q b.hz) (aXb q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (aIH q band) a19 z9 z2 H8 (QY q band.cc) (QG q band.xx) (auj q band) (avf q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl (f6e q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75))) | d=>exact(Or.inr (Or.inl (f6f q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75)))) | z=>exact(Or.inr (Or.inr (f6g q J75 jf75 (by simpa only [q,y0] using jp75))))) y7 (biu q (by simpa only [q,y0] using TF)) a9 a20 a65 y6 y9 y8 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) (ugC q jR) y3 w1 y5 z1 y2 (EH q pos) z7 w2 y4 L7 w7
  ·exact lzT (z:=q) (⟨⟨⟨⟨payRN1h64psi q (by simpa only [q,y0] using TF),proofY1 q b.n0⟩,⟨proofY104 q (by first|rfl|norm_num[q]),proofY105 q (by first|rfl|norm_num[q])⟩⟩,⟨⟨proofY108 q (by first|rfl|norm_num[q]),proofY12 q b.kJ⟩,⟨proofY14 q b.lH,proofY24 q b.r0⟩⟩⟩,⟨⟨⟨proofY245 q (by have h81:=aeP.1.1;norm_num at h81;rw[max_eq_left (le_of_lt neg)] at h81;dsimp only[q];linarith only[h81]),proofY28 q gate.short41b⟩,⟨proofY38 q gate.cross22,proofY48 q gate.bOo⟩⟩,⟨⟨proofY6 q b.kM,proofY7 q b.p11⟩,⟨proofY93 q band.cc,proofY94 q band.xx⟩⟩⟩⟩) (aIq q (by simpa only [q,y0] using prices)) (bcL q band) (adB q gate.short63) (duM q (by simpa only [q,y0] using prices)) (auK q band) (aJK q band) (ad7 q gate.cross22) (Ql q b.kU) (Np q b.hz) (aXb q (by simpa only [q,y0] using prices)) H5 (NT q gate.nqFour76) (aIH q band) (aF7 q band) a19 z9 (QY q band.cc) z7 z2 H8 (QG q band.xx) (auj q band) (avf q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl (f6e q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75))) | d=>exact(Or.inr (Or.inl (f6f q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75)))) | z=>exact(Or.inr (Or.inr (f6g q J75 jf75 (by simpa only [q,y0] using jp75))))) (biu q (by simpa only [q,y0] using TF)) a9 a20 a65 y6 y9 y8 y7 w4 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) (ugC q jR) y3 w1 y5 z1 y2 z3 w2 y4 L7 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzU (z:=q) a13 a65 y8 y7 w4 w3 w5 p2 (ui2 q y1 pos) K3 (ugE q jR) y3 y5 y2 (EH q pos) z3 y4 w0 z2 H8 w7
  ·exact lzV (z:=q) a13 a65 y8 y7 w4 H3 w3 w5 p2 (ui3 q y1 neg) K3 (ugE q jR) y3 y5 y2 z3 H0 y4 w0 z2 H8 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hIW (z:=q) a19 a65 y6 y9 y8 y7 w4 w3 w5 p2 (ui2 q y1 pos) (ugB q jR) y3 w1 y5 y2 z3 y4 z2 H8 w7
  ·exact hIX (z:=q) a19 a65 y8 y7 w4 H3 w3 w5 p2 (ui3 q y1 neg) (ugB q jR) y3 w1 y5 y2 z3 H0 y4 z2 H8 w7
 ·by_contra! jR
  have h5:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lzW (z:=q) (Np q b.hz) (aAO q (by simpa only [q,y0] using prices)) p2 H8 (amy q j2) (amz q j5) (b1E q (by simpa only [q,mul_zero,add_zero] using prices)) (ad7 q gate.cross22) (adB q gate.short63) (QY q band.cc) (a9f q band) y7 z9 w0 a9 (p0 q j5 b.n3) (cwH q (by simpa only [q,y0] using spduo)) a20 a65 y6 y9 y8 w3 w5 (ui2 q y1 pos) (amY q b.n3 j2) y3 w1 y5 z1 y2 (EH q pos) z7 y4 H5 X3 w7
  ·exact lzX (z:=q) (Np q b.hz) (aAO q (by simpa only [q,y0] using prices)) p2 (amy q j2) (amz q j5) (ad7 q gate.cross22) H8 (VB q b.lH) (QY q band.cc) (QG q band.xx) (b1E q (by simpa only [q,y0] using prices)) (Ql q b.kU) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (ezl q band) (aIH q band) z9 w0 a9 (p0 q j5 b.n3) (cwH q (by simpa only [q,y0] using spduo)) a20 a65 y6 y9 y8 y7 w3 w5 (ui3 q y1 neg) (amY q b.n3 j2) y3 w1 y5 z1 y2 z7 y4 H5 X3 w7
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lyY (z:=q) (aAO q (by simpa only [q,y0] using prices)) (QY q band.cc) z7 (QG q band.xx) H5 (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (auK q band) y6 y9 a12 h6 a13 a65 y8 y7 w4 w3 w5 p2 (ui2 q y1 pos) (ugj q badL) y3 w1 y5 y2 (EH q pos) z3 y4 w0 z2 H8 w7
  ·exact lyZ (z:=q) (aAO q (by simpa only [q,y0] using prices)) (QY q band.cc) (QG q band.xx) H5 (auK q band) (bcL q band) (abq q gate.crossRear9) (Vj q b.p12) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (acQ q geo.tr.1) a12 h6 a13 a65 y8 y7 w4 H3 w3 w5 p2 (ui3 q y1 neg) (ugj q badL) y3 w1 y5 y2 z3 H0 y4 w0 z2 H8 w7
theorem l4c {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 64 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 {heavy:ℚ} (hHeavy:0<=heavy) (hL81:heavy<=x 5) (prices:(∀ d:jA,oU .g 64 d->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rich80:(∀ (d:jA) (c79:ℤ),aSr .g 64 d c79->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+c79*heavy))
 (aeP:ujI 64 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 64 .psi db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 64 d C S74->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 64 d C->0<=d.total 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have j1:=band.triple64x73 rfl
 have y1:=aeP.1.1
 norm_num at y1
 have w6:=aeP.1.2
 norm_num at w6
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a65:=aE6 q j1
 have y6:=TZ q b.kJ
 have p6:=ue8 q r.r3
 have y9:=TC q b.kM
 have H2:=Vj q b.p12
 have j0:=ud8 q r.r0
 have p7:=uen q r.r4
 have y8:=ueo q b.p11
 have y7:=Sm q b.lG
 have p5:=ueE q r.r6
 have w3:=ume q jS
 have w5:=uph q mn
 have G2:=unh q r.bn
 have p1:=QY q band.cc
 have y3:=Tq q r.dn
 have H4:=ujr q H9
 have z9:=HA q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have L6:=ujs q r.ixn
 have j6:=ufd q r.ha
 have z1:=RL q band.cap
 have j7:=ufe q r.sn
 have y2:=TM q b.p9
 have z3:=OS q b.lH
 have j8:=VB q b.lH
 have z7:=UK q b.p8
 have L1:=ujf q b.mI
 have w2:=ug5 q rfl
 have y4:=Ss q b.n0
 have w0:=O2 q b.n1
 have z2:=Ot q b.n3
 have H5:=aRg q prices
 have G4:=hKV q TF
 have w7:=uwx q prices
 have J3:=drW q TF
 have L0:=uml q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hJe (z:=q) (⟨⟨Np q b.hz,a8P q gate.aq6⟩,⟨proofY185 q (by dsimp only[q];linarith only[pos]),proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (w9 mv.dn jR)) (dvb q prices) (aRg q prices) (Lc q gate.crossFour73) (Ql q b.kU) (aMM q band) (avH q band) a10 a19 a65 y6 p6 j0 p7 p5 w3 w5 (ui2 q y1 pos) (ahl q mv.dn mv.tn (w9 mv.dn jR)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 w7
  ·exact hJf (z:=q) (⟨Np q b.hz,⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (w9 mv.dn jR)) (dvb q prices) (aRg q prices) (Lc q gate.crossFour73) (Ql q b.kU) (aMM q band) (avH q band) a10 a19 a65 y6 p6 j0 p7 p5 w3 w5 (ui3 q y1 neg) (ahl q mv.dn mv.tn (w9 mv.dn jR)) h8 y5 j6 z1 j7 y2 z3 y4 w0 z2 w7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHR (z:=q) a19 a65 y6 y9 y8 y7 w3 w5 (ui2 q y1 pos) (ugb q jR) y3 y5 z1 y2 z7 w0 z2 H5 w7
  ·exact lHS (z:=q) a19 a65 y6 y9 y8 y7 p5 w3 w5 (ui3 q y1 neg) (ugb q jR) y3 y5 L6 z1 y2 z3 w0 z2 H5 w7
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lHT (z:=q) (proofCredit q b.n0 ⟨ht,jR⟩) (bXq q TF) (aIq q prices) (byl q prices) (Np q b.hz) (blT q prices) (bFb q prices) (ca5 q prices) (el4 q TF) (aAO q prices) (aJK q band) a19 (urv q r.r2) (ui6 q ht) (b1E q prices) (el6 q TF) (aF7 q band) (bcL q band) (uoP q b.r1) (Ql q b.kU) (aQP q prices) L0 (acQ q geo.tr.1) (afG q geo.tr.2) (auj q band) (avf q band) (bm4 q band) (ezk q band) (ezj q band) (cwm q band) (a9f q band) (aIH q band) (u3s q boostT) y4 H5 w7 p1 (QG q band.xx) z2 (cae q TF) (usm q (band.cut64x73 rfl).2) (uwd q b.r2) (VJ q b.r0) z3 (bdD q geo.tr.1) (aNn q geo.tr.2) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(fXo q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(fXp q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(fXq q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(fXr q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(fXs q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (fXt q J75 jf75 jp75)))) (cwj q band) (cwk q band) (dD1 q band) a20 a65 y6 y9 H2 y8 y7 w3 w5 (uxe q w6 pos) (ui2 q y1 pos) G2 y3 H4 z9 y5 z1 y2 (EH q pos) j8 z7 L1 w2 w0 G4 J3 L0 (utf q b.n0 ⟨ht,jR⟩)
  ·exact lHU (z:=q) (⟨⟨⟨a19,blT q prices⟩,⟨fBP q TF,⟨el4 q TF,aAO q prices⟩⟩⟩,proofCredit q b.n0 ⟨ht,jR⟩⟩) (byl q prices) (bFb q prices) (ca5 q prices) (bXq q TF) (el6 q TF) (afA q gate.cross15) (aeZ q gate.crossPlus73) (Np q b.hz) (aXb q prices) (auK q band) (aJK q band) (aF7 q band) (aQP q prices) H2 (uiz q b.r3) j8 (uwd q b.r2) L0 (bHn q (by rcases geo.degrees.first with e|e;left;unfold lZ.aQN at e;linarith only[e];right;unfold lZ.aQO at e;linarith only[e])) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (auj q band) (avf q band) (bm4 q band) (cwm q band) (a9f q band) (aIH q band) (VJ q b.r0) (u3s q boostT) H4 w2 y4 w7 a10 z7 (QG q band.xx) (Ql q b.kU) z2 (biu q TF) (uhS q b.mI) H5 (cae q TF) (bAe q mv.Ov.sh) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(fXo q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(fXp q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(fXq q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(fXr q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(fXs q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩)) | z=>exact(Or.inr (Or.inr (fXt q J75 jf75 jp75)))) (cwj q band) (cT3 q band) (cwk q band) (dD1 q band) a20 a65 y6 y9 y8 y7 p5 w3 w5 (uxf q w6 neg) (ui3 q y1 neg) G2 p1 y3 z9 y5 L6 z1 y2 z3 w0 G4 J3 (utf q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have z0:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·obtain⟨mode,JB,⟨jf75,js,trialOK⟩,jetPay⟩:=jw
   cases mode with
   | e =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,extra81,c64,c128,c32⟩:=js
    norm_num at cashmin
    have J0:=c64 rfl
    have C9:JB+2*cash<=8*((x 18-x 19)/2)+2*(x 15-2*x 19):=by linear_combination je rfl
    have G9:4*sr+21*cash<=21*(8*((x 18-x 19)/2)+((x 15-2*x 19)-4*((x 18-x 19)/2)))+12*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination g0
    have X9:2*mix+5*cash<=28*((x 18-x 19)/2)+5*((x 15-2*x 19)-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by linear_combination m0 rfl
    let q:iW:=⟨JB,back,lI,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have jS:=band.cutAll73 (by decide)
    norm_num at jS
    have j1:=band.triple64x73 rfl
    have y1:=aeP.1.1
    norm_num at y1
    have w6:=aeP.1.2
    norm_num at w6
    have a17:=aek q z0
    have a65:=aE6 q j1
    have J7:=urv q r.r2
    have y6:=TZ q b.kJ
    have p6:=ue8 q r.r3
    have S6:=uz4 q r.r5
    have H2:=Vj q b.p12
    have j0:=ud8 q r.r0
    have p7:=uen q r.r4
    have y7:=Sm q b.lG
    have p5:=ueE q r.r6
    have D1:=hER q cashmin
    have w3:=ume q jS
    have w5:=uph q mn
    have K5:=hEV q C9
    have h4:=uft q boost0
    have D2:=u3s q boostT
    have p1:=QY q band.cc
    have y3:=Tq q r.dn
    have h7:=uiY q bound
    have L4:=uid q gm
    have z9:=HA q r.tn
    have h9:=uiE q gn
    have j6:=ufd q r.ha
    have h3:=ug3 q jn
    have j9:=uge q lm
    have j7:=ufe q r.sn
    have y2:=TM q b.p9
    have z3:=OS q b.lH
    have j8:=VB q b.lH
    have z7:=UK q b.p8
    have L1:=ujf q b.mI
    have w8:=Ql q b.kU
    have y4:=Ss q b.n0
    have w0:=O2 q b.n1
    have z2:=Ot q b.n3
    have K7:=lTa q jetPay
    have X4:=lUy q jetPay
    have C4:=lUz q jetPay
    have G4:=hKV q TF
    have X6:=lUI q jetPay
    have C5:=lUM q jetPay
    have X7:=lUN q jetPay
    have w7:=uwx q prices
    have G5:=cae q TF
    have J3:=drW q TF
    have J4:=uqG q geo.tr.1
    have K0:=aMM q band
    have G6:=hVt q band
    have G7:=ejz q J0
    have G8:=lQr q J0
    by_contra! jR
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact lHZ (z:=q) (⟨⟨⟨proofI11100_15751_410000000_8600_2814_42500_0_0 q badF,⟨proofI11100_15751_410000000_9400_1629_42500_0_0 q badD,proofK26H26X1 q jn fail80⟩⟩,⟨proofK29H29X1 q jn fail80,⟨el6 q TF,proofY299 q hL81⟩⟩⟩,(by rcases band.v87 rfl with q81|q81|q81|q81;left;exact proofY405 q q81;right;left;exact proofY406 q q81;right;right;left;exact proofY407 q q81;right;right;right;exact proofY408 q q81)⟩) (byl q prices) (QG q band.xx) (blT q prices) (fBO q jetPay) (fBX q rich80) (fB1 q jetPay) (bcx q bad4) (cPx q fail80) (bOg q fail80) (anK q z0) (bXq q TF) (az5 q z0) (aMZ q z0) (aHe q z0) (eou q J0) (am8 q z0) (fGn q jetPay) (az7 q bad11) (atm q r.r1) p5 (uk5 q r.r7) z3 (auK q band) (aJK q band) (aF7 q band) (af5 q z0) (ap8 q bad8) (aGa q bad9) (TC q b.kM) (uml q geo.tr.1) J4 (acQ q geo.tr.1) (afG q geo.tr.2) (bm4 q band) (a9f q band) (aIH q band) (ujs q r.ixn) (unh q r.bn) (udy q r.un) (umJ q ln) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (f4Y q jetPay) (uml q geo.tr.1) J4 G7 G8 (bdD q geo.tr.1) (aNn q geo.tr.2) (avH q band) (f4s q band) (f4t q band) (dD2 q band) (i1M q gate.crossCubic) (cwj q band) (dD1 q band) (i1N q band) (f4u q (c64 rfl)) (ara q bad5) (aPn q bad1) (aiR q bad3) (anP q (by dsimp only[q];linarith only[bad4,hHeavy])) (ain q bad6) (aiI q bad7) a17 a65 J7 y6 p6 S6 H2 j0 p7 y7 D1 w3 w5 (uxe q w6 pos) (ui2 q y1 pos) K5 h4 D2 (fnd q X9 pos) (fnf q G9 pos) p1 y3 h7 L4 z9 h9 j6 h3 j9 j7 y2 (EH q pos) j8 z7 L1 w8 y4 w0 z2 K7 X4 C4 G4 X6 C5 X7 w7 G5 K0 G6 J4 G7
    ·exact lH0 (z:=q) (⟨⟨⟨⟨⟨⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA⟩,⟨proofI11100_15751_410000000_8600_2814_42500_0_0 q badF,⟨proofI11100_15751_410000000_9400_1629_42500_0_0 q badD,proofI11700_16596_410000000_10950_222_42500_0_0 q badE⟩⟩⟩,⟨⟨proofK22H22X1 q jn fail80,proofK26H26X1 q jn fail80⟩,⟨proofK29H29X1 q jn fail80,⟨proofK31H31X1 q jn fail80,L1⟩⟩⟩⟩,⟨⟨⟨aRg q prices,payRNJ81A q jetPay⟩,⟨payRNJ81B q jetPay,⟨payRNJ81C q jetPay,payRNJ81D q jetPay⟩⟩⟩,⟨⟨proofY214 q hHeavy,proofY267 q cashlo⟩,⟨proofY272 q (by have h81:=m0 rfl;norm_num at h81;rw[max_eq_left (le_of_lt neg)] at h81;dsimp only[q];linarith only[h81]),⟨proofY299 q hL81,proofY460 q ((extra81 rfl).1)⟩⟩⟩⟩⟩,(by rcases band.v87 rfl with q81|q81|q81|q81;left;exact proofY405 q q81;right;left;exact proofY406 q q81;right;right;left;exact proofY407 q q81;right;right;right;exact proofY408 q q81)⟩,⟨(by rcases (extra81 rfl).2.1 with q81|q81;left;exact proofY462 q (by dsimp only[q];linarith only[q81]);right;exact proofY463 q (by dsimp only[q];linarith only[q81])),(by rcases (extra81 rfl).2.2.2 with q81|q81|q81|q81|q81|q81;left;exact proofY466 q (by dsimp only[q];linarith only[q81]);right;left;exact proofY467 q (by dsimp only[q];linarith only[q81]);right;right;left;exact proofY468 q (by dsimp only[q];linarith only[q81]);right;right;right;left;exact proofY469 q (by dsimp only[q];linarith only[q81]);right;right;right;right;left;exact proofY470 q (by dsimp only[q];linarith only[q81]);right;right;right;right;right;exact proofY471 q (by dsimp only[q];linarith only[q81]))⟩⟩,⟨⟨(by rcases band.gap48 rfl with q81|q81|q81|q81|q81;left;exact proofY477 q (by dsimp only[q];linarith only[q81]);right;left;exact proofY478 q (by dsimp only[q];linarith only[q81]);right;right;left;exact proofY479 q (by dsimp only[q];linarith only[q81]);right;right;right;left;exact proofY480 q (by dsimp only[q];linarith only[q81]);right;right;right;right;exact proofY481 q (by dsimp only[q];linarith only[q81])),(by rcases (extra81 rfl).2.2.1 with q81|q81;left;exact proofY464 q (by dsimp only[q];linarith only[q81]);right;exact proofY465 q (by dsimp only[q];linarith only[q81]))⟩,⟨(by rcases band.lowg rfl with q81|q81|q81;left;exact proofY482 q (by dsimp only[q];linarith only[q81]);right;left;exact proofY483 q (by dsimp only[q];linarith only[q81]);right;right;exact proofY484 q (by dsimp only[q];linarith only[q81])),(by rcases band.wide64High rfl with q81|q81|q81|q81|q81;left;exact proofY472 q (by dsimp only[q];linarith only[q81]);right;left;exact proofY473 q (by dsimp only[q];linarith only[q81]);right;right;left;exact proofY474 q (by dsimp only[q];linarith only[q81]);right;right;right;left;exact proofY475 q (by dsimp only[q];linarith only[q81]);right;right;right;right;exact proofY476 q (by dsimp only[q];linarith only[q81]))⟩⟩⟩) (uiz q b.r3) (byl q prices) (blT q prices) (fBO q jetPay) (bFb q prices) (fBP q TF) (idO q jetPay) (idP q jetPay) (ca5 q prices) (fBX q rich80) (idQ q rich80) (idR q rich80) (el4 q TF) (idS q jetPay) (fB1 q jetPay) (bcx q bad4) (cPx q fail80) (bOg q fail80) J7 (bNh q r.hb) H2 (VJ q b.r0) (u1h q b.cor) (b1E q prices) (fGn q jetPay) (bXq q TF) (az5 q z0) (bhF q z0) (a2a q z0) (aMZ q z0) (aHe q z0) (aHf q z0) (bcL q band) (duY q band) (fEj q band) (epL q band) (fNS q J0) (fRq q J0) (iCN q band) (fT4 q J0) (eou q J0) (izl q J0) (fQK q J0) (fGN q J0) (anK q z0) (am8 q z0) (ilT q jetPay) (ilU q jetPay) (iCe q J0) (cuB q bad10) (az7 q bad11) (auK q band) (aJK q band) (aF7 q band) (af5 q z0) (ap8 q bad8) (aGa q bad9) y7 (uhS q b.mI) j8 (atm q mv.Ov.lphi) S6 (uml q geo.tr.1) (bHn q (by rcases geo.degrees.first with e|e;left;unfold lZ.aQN at e;linarith only[e];right;unfold lZ.aQO at e;linarith only[e])) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (cwm q band) (aIH q band) (udy q r.un) z7 (ujs q r.ixn) (umJ q ln) (unh q r.bn) w8 (bHF q fit.high) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (QG q band.xx) G5 (aQP q prices) (TC q b.kM) h4 (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (f4Y q jetPay) (i15 q jetPay) (avH q band) (b1n q band) (f4s q band) (f4t q band) (cwj q band) (cT3 q band) (cwk q band) (f4v q band) (f4u q (c64 rfl)) (ara q bad5) (aPn q bad1) (aiR q bad3) (anP q (by dsimp only[q];linarith only[bad4,hHeavy])) (ain q bad6) (aiI q bad7) a17 a65 y6 p6 j0 p7 p5 D1 w3 w5 (uxf q w6 neg) (ui3 q y1 neg) K5 D2 (ei7 q G9 neg) p1 y3 h7 L4 z9 h9 j6 h3 j9 j7 y2 z3 y4 w0 z2 K7 X4 X6 X7 w7 J3 G6 G8
   | d =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,extra81,c64,c128,c32⟩:=js
    norm_num at cashmin
    have C8:JB+cash<=4*((x 18-x 19)/2)+(x 15-2*x 19):=by linear_combination jd rfl
    let q:iW:=⟨JB,back,lI,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have mn:=band.mn
    norm_num at mn
    have jS:=band.cutAll73 (by decide)
    norm_num at jS
    have j1:=band.triple64x73 rfl
    have y1:=aeP.1.1
    norm_num at y1
    have w6:=aeP.1.2
    norm_num at w6
    have a17:=aek q z0
    have a65:=aE6 q j1
    have J7:=urv q r.r2
    have y6:=TZ q b.kJ
    have p6:=ue8 q r.r3
    have S6:=uz4 q r.r5
    have H2:=Vj q b.p12
    have j0:=ud8 q r.r0
    have p7:=uen q r.r4
    have y7:=Sm q b.lG
    have p5:=ueE q r.r6
    have D1:=hER q cashmin
    have w3:=ume q jS
    have w5:=uph q mn
    have K4:=hEU q C8
    have D2:=u3s q boostT
    have y3:=Tq q r.dn
    have h7:=uiY q bound
    have h9:=uiE q gn
    have j6:=ufd q r.ha
    have h3:=ug3 q jn
    have z1:=RL q band.cap
    have j9:=uge q lm
    have j7:=ufe q r.sn
    have y2:=TM q b.p9
    have z3:=OS q b.lH
    have j8:=VB q b.lH
    have z7:=UK q b.p8
    have L1:=ujf q b.mI
    have y4:=Ss q b.n0
    have z2:=Ot q b.n3
    have X5:=lUA q jetPay
    have L0:=uml q geo.tr.1
    by_contra! jR
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact lHX (z:=q) (⟨⟨byl q prices,fBX q rich80⟩,⟨bcx q bad4,bOg q fail80⟩⟩) (auL q z0) (fDP q jetPay) (fEK q jetPay) (fEL q jetPay) (bFb q prices) (fBU q jetPay) (el4 q TF) (az5 q z0) (aMZ q z0) (aHe q z0) (az7 q bad11) (anK q z0) (am8 q z0) (fGh q jetPay) (aba q gate.crossFour68) (atm q r.r1) (uk5 q r.r7) (unh q r.bn) (ugu q r.ht) (udy q r.un) (aQP q prices) (drW q TF) (auK q band) (aJK q band) (aF7 q band) (fXH q jetPay) (af5 q z0) (ap8 q bad8) (umJ q ln) (Ql q b.kU) (auj q band) (a9f q band) y6 j0 p5 (uoP q b.r1) (uft q boost0) y2 z3 (uwx q prices) (cae q TF) (aiR q bad3) (TC q b.kM) (ain q bad6) (f4V q jetPay) (HA q r.tn) (O2 q b.n1) (uid q gm) (f4X q jetPay) (QY q band.cc) (QG q band.xx) (f4U q jetPay) (usm q (band.cut64x73 rfl).2) (aMM q band) (ejz q (c64 rfl)) (bdD q geo.tr.1) (aNn q geo.tr.2) (avH q band) (dD2 q band) (ara q bad5) (aPn q bad1) (aiI q bad7) a17 a65 J7 p6 S6 H2 p7 y7 D1 w3 w5 (uxe q w6 pos) (ui2 q y1 pos) K4 D2 y3 h7 h9 j6 h3 z1 j9 j7 (EH q pos) j8 z7 L1 y4 z2 X5 L0
    ·exact lHY (z:=q) (⟨⟨⟨fBX q rich80,idQ q rich80⟩,⟨bcx q bad4,⟨cPx q fail80,bOg q fail80⟩⟩⟩,⟨epL q band,(by rcases iCN q band with q81|q81|q81|q81|q81|q81;left;exact q81;right;left;exact q81;right;right;left;exact q81;right;right;right;left;exact q81;right;right;right;right;left;exact q81;right;right;right;right;right;exact ⟨⟨q81.1,q81.2.1⟩,⟨q81.2.2.1,q81.2.2.2⟩⟩)⟩⟩) (uiz q b.r3) (fEK q jetPay) (byl q prices) (fEL q jetPay) (blT q prices) (bFb q prices) (fBP q TF) (ca5 q prices) (fBU q jetPay) (eou q (c64 rfl)) (fQK q (c64 rfl)) (fGN q (c64 rfl)) (aAe q fit.volume) (bNh q r.hb) (VJ q b.r0) (ury q ri) (fx0 q (by dsimp only [q];linear_combination m0 rfl) neg) (ei7 q (by dsimp only [q];linear_combination g0) neg) (udy q r.un) (ujs q r.ixn) (aRg q prices) (cuB q bad10) (az7 q bad11) (fXH q jetPay) (anK q z0) (am8 q z0) (auL q z0) (duM q prices) (emz q prices) (bXq q TF) (fDP q jetPay) (az5 q z0) (aSR q z0) (a2a q z0) (aMZ q z0) (aHe q z0) (aHf q z0) (bcL q band) (cto q gate.cross145002) (bhE q gate.cross145014) (duY q band) (isg q (aeP.2.2 rfl) neg) (fNS q (c64 rfl)) (fRq q (c64 rfl)) (fT4 q (c64 rfl)) (fGh q jetPay) (ilH q jetPay) (afA q gate.cross15) (uk5 q r.r7) (ugu q r.ht) (aQP q prices) (auK q band) (aJK q band) (aF7 q band) (af5 q z0) (ap8 q bad8) (umJ q ln) (usm q (band.cut64x73 rfl).2) y7 (uft q boost0) (cae q TF) (aMM q band) (ejz q (c64 rfl)) (acQ q geo.tr.1) (afG q geo.tr.2) (auj q band) (cwm q band) (a9f q band) (TC q b.kM) (QY q band.cc) (ain q bad6) (uwx q prices) (f4V q jetPay) (Ql q b.kU) (HA q r.tn) z7 (O2 q b.n1) (uid q gm) (aiR q bad3) (f4X q jetPay) (QG q band.xx) (f4U q jetPay) S6 H2 (atm q mv.Ov.lphi) (uhS q b.mI) L0 (aMM q band) (hVt q band) (ejz q (c64 rfl)) (bAe q mv.Ov.sh) (avH q band) (cwj q band) (cT3 q band) (cwk q band) (dD1 q band) (ezh q band) (ara q bad5) (aPn q bad1) (aiI q bad7) a17 a65 y6 p6 j0 p7 p5 D1 w3 w5 (uxf q w6 neg) (ui3 q y1 neg) K4 D2 y3 h7 h9 j6 h3 z1 j9 j7 y2 z3 y4 z2 X5
   | z =>
    obtain⟨cash,cashmin,cashlo,g0,je,jd,m0,extra81,c64,c128,c32⟩:=js
    norm_num at cashmin
    let q:iW:=⟨JB,back,lI,cash,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
    have j1:=band.triple64x73 rfl
    have y1:=aeP.1.1
    norm_num at y1
    have w6:=aeP.1.2
    norm_num at w6
    have a17:=aek q z0
    have a65:=aE6 q j1
    have y6:=TZ q b.kJ
    have p6:=ue8 q r.r3
    have y9:=TC q b.kM
    have j0:=ud8 q r.r0
    have p7:=uen q r.r4
    have p5:=ueE q r.r6
    have h4:=uft q boost0
    have p1:=QY q band.cc
    have y3:=Tq q r.dn
    have h7:=uiY q bound
    have L4:=uid q gm
    have j6:=ufd q r.ha
    have h3:=ug3 q jn
    have C1:=umJ q ln
    have j9:=uge q lm
    have j7:=ufe q r.sn
    have y2:=TM q b.p9
    have z3:=OS q b.lH
    have z4:=QG q band.xx
    have w8:=Ql q b.kU
    have y4:=Ss q b.n0
    have w0:=O2 q b.n1
    have z2:=Ot q b.n3
    have C3:=lUv q jetPay
    have X8:=lVg q jetPay
    have w7:=uwx q prices
    have G5:=cae q TF
    have J3:=drW q TF
    by_contra! jR
    obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
    rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
    ·exact lG1 (z:=q) (Vj q b.p12) (Tq q r.dn) (aIq q prices) (fEF q jetPay) (UK q b.p8) (Ot q b.n3) (uz4 q r.r5) (ume q jS) (u3s q boostT) (RL q band.cap) (VB q b.lH) (ujf q b.mI) (ara q bad5) (aPn q bad1) (f4W q jetPay) (uqG q geo.tr.1) (aiR q bad3) (ain q bad6) (aiI q bad7) a17 a65 y6 p6 p7 (uxe q w6 pos) (ui2 q y1 pos) h4 p1 h7 L4 j6 h3 j9 j7 y2 z4 w8 y4 w0 X8 w7 G5 J3
    ·exact lG2 (z:=q) (am8 q z0) (el6 q TF) (bXq q TF) (uft q boost0) (fEF q jetPay) (byl q prices) (ca5 q prices) (aHe q z0) (aiR q bad3) (u3s q boostT) (af5 q z0) (ap8 q bad8) (HA q r.tn) j6 (RL q band.cap) j7 (uge q lm) (uiE q gn) (aiI q bad7) (f4W q jetPay) (ain q bad6) a17 a65 y6 p6 y9 j0 p7 p5 (uxf q w6 neg) (ui3 q y1 neg) p1 y3 h7 L4 h3 C1 y2 z3 z4 w8 y4 w0 z2 C3 X8 w7
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have J1:=(band.cut64x73 rfl).2
   have j1:=band.triple64x73 rfl
   have y1:=aeP.1.1
   norm_num at y1
   have w6:=aeP.1.2
   norm_num at w6
   have a10:=aba q gate.crossFour68
   have a65:=aE6 q j1
   have y6:=TZ q b.kJ
   have y9:=TC q b.kM
   have j0:=ud8 q r.r0
   have y8:=ueo q b.p11
   have y7:=Sm q b.lG
   have p5:=ueE q r.r6
   have w3:=ume q jS
   have w5:=uph q mn
   have p2:=usm q J1
   have y3:=Tq q r.dn
   have h8:=ugu q r.ht
   have y5:=udy q r.un
   have h3:=ug3 q jn
   have z1:=RL q band.cap
   have y2:=TM q b.p9
   have z3:=OS q b.lH
   have z7:=UK q b.p8
   have y4:=Ss q b.n0
   have z2:=Ot q b.n3
   have K6:=biu q TF
   have w7:=uwx q prices
   have J3:=drW q TF
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lHV (z:=q) (ueE q r.r6) (bXq q TF) (aIq q prices) (OS q b.lH) (aXb q prices) (cae q TF) (unh q r.bn) (j4 q fit.range) a10 a65 y6 y9 j0 y8 y7 w3 w5 p2 (uxe q w6 pos) (ui2 q y1 pos) (ugM q jR) y3 h8 y5 h3 z1 y2 z7 y4 z2 K6 w7 J3
   ·exact lHW (z:=q) (bXq q TF) (aIq q prices) (aXb q prices) (cae q TF) (unh q r.bn) z7 (j4 q fit.range) a10 a65 y6 y9 j0 y8 y7 p5 w3 w5 p2 (uxf q w6 neg) (ui3 q y1 neg) (ugM q jR) y3 h8 y5 h3 z1 y2 z3 y4 z2 K6 w7 J3
end ProximityPrize.SubmissionBinaryLower.ucl
