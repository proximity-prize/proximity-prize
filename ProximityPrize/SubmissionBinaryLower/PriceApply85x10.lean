import ProximityPrize.SubmissionBinaryLower.Pay81
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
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
private theorem w5 {x t a i:ℚ} (h:0<=x) (g:1640000<139*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 2200000
private theorem w2 (q:iW) (h:q.x1+3*(q.x4+q.x5)<=348200):akG q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem H2 (q:iW) (h:q.x4+q.x5<=20272):aE8 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem w3 (q:iW) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):alM q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:jA) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem jcM {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine256:=band.fine256 (by decide)
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a29:=aAd q fine256
 have y6:=TZ q b.kJ
 have y7:=TC q b.kM
 have H5:=Vj q b.p12
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w0:=VJ q b.r0
 have S2:=uoP q b.r1
 have H3:=uiz q b.r3
 have p2:=um2 q jS
 have j4:=upi q mn
 have z5:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have w1:=HA q (le_refl 0)
 have z6:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have j9:=VB q b.lH
 have z8:=UK q b.p8
 have S8:=ujf q b.mI
 have H6:=uhS q b.mI
 have y4:=QG q band.xx
 have z3:=Ql q b.kU
 have w4:=ug5 q rfl
 have p4:=Np q b.hz
 have y5:=Ss q b.n0
 have z9:=O2 q b.n1
 have z4:=Ot q b.n3
 have w9:=dG2 q (by simpa only [q,y0] using prices)
 have h4:=f9N q (by simpa only [q,y0] using prices)
 have J6:=lTJ q (by simpa only [q,y0] using prices) rfl
 have H7:=fxn q (by simpa only [q,y0] using prices)
 have D3:=hMy q (by simpa only [q,y0] using prices)
 have D5:=aYN q band
 have L4:=uvs q geo.tr.1
 have L5:=u0M q geo.tr.2
 have J8:=frt q band
 have Q1:=lQm q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBz (z:=q) (blS q (by simpa only [q,y0] using prices)) (QY q band.cc) (Ss q b.n0) (aZH q (by simpa only [q,y0] using prices)) a19 y6 y7 y9 y8 p2 j4 (ugS q jR) y1 w1 y3 z1 (uer q kO pos) y2 z8 y4 z3 z4 w9 D3
  ·exact lBA (z:=q) (blS q (by simpa only [q,y0] using prices)) (Ss q b.n0) (aZH q (by simpa only [q,y0] using prices)) a19 a29 y6 y7 y9 y8 w0 (ugS q jR) z5 y1 w1 y3 z1 (ues q kO neg) y2 z2 y4 z3 z4 w9 D3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBB (z:=q) (RL q band.cap) (a1O q (by simpa only [q,y0] using prices)) w0 z2 p4 (NT q gate.nqFour76) (aRf q band) a18 L5 a9 a20 a29 y6 y7 H5 y9 y8 S2 p2 j4 (uf9 q jR) z5 y1 w1 y3 (uer q kO pos) y2 (EH q pos) j9 z8 S8 y4 z3 w4 y5 z9 w9 J6 J8 D5 L4 L5
  ·exact lBC (z:=q) (RL q band.cap) (Np q b.hz) (a1O q (by simpa only [q,y0] using prices)) a18 a9 a20 a29 y6 y7 y9 y8 w0 p2 (uf9 q jR) z5 y1 w1 z6 y3 (ues q kO neg) y2 z2 y4 z3 w4 y5 z9 w9 J6 Q1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBE (z:=q) (Nb q gate.crossEven73x77) (Sm q b.lG) (aAd q fine256) (RL q band.cap) (O2 q b.n1) (a1O q (by simpa only [q,y0] using prices)) a13 (ahs q jR) y6 y7 y9 p2 j4 y1 z6 y3 (uer q kO pos) y2 (EH q pos) z8 y4 z3 y5 z4 w9 h4 H7
  ·exact lBF (z:=q) (⟨⟨a29,z5⟩,⟨z9,a1O q (by simpa only [q,y0] using prices)⟩⟩) (Nb q gate.crossEven73x77) (RL q band.cap) (aZH q (by simpa only [q,y0] using prices)) a13 (ahs q jR) y6 y7 y9 y8 w0 p2 j4 y1 z6 y3 (ues q kO neg) y2 z2 y4 z3 y5 z4 w9 h4 H7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBG (z:=q) (Sx q gate.short41b) (blS q (by simpa only [q,y0] using prices)) (a1O q (by simpa only [q,y0] using prices)) H5 w0 S8 (aJA q band) L4 (ad7 q gate.cross22) p4 (NT q gate.nqFour76) (cdZ q band) (a9g q band) a20 y8 z5 j9 z3 (aZH q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) (aYP q band) D5 a18 a29 y6 y7 y9 p2 j4 (ugA q jR) y1 w1 y3 z1 (uer q kO pos) y2 (EH q pos) z8 y4 y5 w9 h4
  ·exact lBH (z:=q) (Sx q gate.short41b) (ajC q gate.wr72) (a1O q (by simpa only [q,y0] using prices)) (aJA q band) a9 p2 j4 p4 (aZH q (by simpa only [q,y0] using prices)) (aYP q band) a18 a29 y6 y7 y9 y8 w0 (ugA q jR) z5 y1 w1 y3 z1 (ues q kO neg) y2 z2 y4 z3 y5 w9 h4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBI (z:=q) (VJ q b.r0) (blS q (by simpa only [q,y0] using prices)) (OS q b.lH) (a1O q (by simpa only [q,y0] using prices)) (aZH q (by simpa only [q,y0] using prices)) a9 H5 z6 (EH q pos) j9 S8 (emB q (by simpa only [q,y0] using spprices)) (u2A q geo.tr.1) H7 (abq q gate.crossRear9) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) z3 J8 (aar q gate.cross3) a29 z5 z9 (Lc q gate.crossFour73) a13 y6 y7 y9 y8 p2 j4 (ugL q jR) y1 w1 y3 z1 (uer q kO pos) y2 z8 y4 w4 y5 w9 h4 J6
  ·exact lBJ (z:=q) (blS q (by simpa only [q,y0] using prices)) (a1O q (by simpa only [q,y0] using prices)) (aZH q (by simpa only [q,y0] using prices)) (aYN q band) (crk q band) (bFf q band) a9 z6 (emB q (by simpa only [q,y0] using spprices)) H7 (abq q gate.crossRear9) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) p2 J8 (aar q gate.cross3) a29 z9 (Lc q gate.crossFour73) a13 y6 y7 y9 y8 w0 (ugL q jR) z5 y1 w1 y3 z1 (ues q kO neg) y2 z2 y4 z3 w4 y5 w9 h4 J6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBK (z:=q) (VJ q b.r0) (HA q (le_refl 0)) (OS q b.lH) (O2 q b.n1) (a1O q (by simpa only [q,y0] using prices)) a29 y8 j9 (aJA q band) L4 L5 z1 (aZH q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a13 y6 y7 y9 p2 j4 (ugK q jR) y1 z6 y3 (uer q kO pos) y2 (EH q pos) z8 y4 z3 y5 z4 w9 h4 H7
  ·exact lBL (z:=q) (⟨⟨HA q (le_refl 0),proofY265 q (by dsimp only[q];linarith only[pay78.2.1 rfl rfl neg])⟩,cpV q band⟩) (aAd q fine256) (QY q band.cc) (a1O q (by simpa only [q,y0] using prices)) z9 (emB q (by simpa only [q,y0] using spprices)) (fDD q (by simpa only [q,y0] using spprices)) z1 (aZH q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a13 y6 y7 y9 y8 w0 p2 j4 (ugK q jR) y1 z6 y3 (ues q kO neg) y2 z2 y4 z3 y5 z4 w9 h4 H7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBM (z:=q) (VJ q b.r0) (HA q (le_refl 0)) (OS q b.lH) (O2 q b.n1) (a1O q (by simpa only [q,y0] using prices)) a29 y8 j9 (Nb q gate.crossEven73x77) (aJA q band) L4 L5 (aar q gate.cross3) z1 (aZH q (by simpa only [q,y0] using prices)) a13 y6 y7 y9 p2 j4 (ugJ q jR) y1 z6 y3 (uer q kO pos) y2 (EH q pos) z8 y4 z3 y5 z4 w9 h4 H7
  ·exact lBN (z:=q) (a1O q (by simpa only [q,y0] using prices)) a29 z5 z9 (Nb q gate.crossEven73x77) (fDD q (by simpa only [q,y0] using spprices)) (aar q gate.cross3) z1 (aZH q (by simpa only [q,y0] using prices)) a13 y6 y7 y9 y8 w0 p2 j4 (ugJ q jR) y1 z6 y3 (ues q kO neg) y2 z2 y4 z3 y5 z4 w9 h4 H7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBP (z:=q) (⟨⟨⟨H5,⟨S8,fIU q gate.apT⟩⟩,⟨cbG q gate.aBO,⟨payRN3h256P q (by simpa only [q,y0] using prices),payRN5h256P q (by simpa only [q,y0] using prices)⟩⟩⟩,⟨cPq q band,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩⟩) (VJ q b.r0) (Sx q gate.short41b) (blS q (by simpa only [q,y0] using prices)) (Np q b.hz) (Ot q b.n3) (a1O q (by simpa only [q,y0] using prices)) j9 L4 L5 w1 (aZH q (by simpa only [q,y0] using prices)) y8 a18 a29 Q1 a20 y6 y7 y9 p2 j4 (ugC q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z8 y4 z3 y5 w9 h4
  ·exact lBQ (z:=q) (⟨⟨⟨j4,⟨fIU q gate.apT,cbG q gate.aBO⟩⟩,⟨⟨payRN3h256P q (by simpa only [q,y0] using prices),payRN5h256P q (by simpa only [q,y0] using prices)⟩,⟨payRN88x2303x0P q (by simpa only [q,y0] using prices),proofY265 q (by dsimp only[q];linarith only[pay78.2.1 rfl rfl neg])⟩⟩⟩,cPq q band⟩) (Sx q gate.short41b) (blS q (by simpa only [q,y0] using prices)) (Np q b.hz) (Ot q b.n3) (a1O q (by simpa only [q,y0] using prices)) (bFf q band) (if8 q (by simpa only [q,y0] using spprices)) w1 (aZH q (by simpa only [q,y0] using prices)) a18 a29 J8 a20 y6 y7 y9 y8 w0 p2 (ugC q jR) z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 y5 w9 h4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBR (z:=q) (Lc q gate.crossFour73) (abq q gate.crossRear9) (a1O q (by simpa only [q,y0] using prices)) z9 h4 H7 a13 a29 y9 y8 w0 p2 j4 (ugE q jR) y1 y3 z1 (uer q kO pos) y2 (EH q pos) z2 y4 w4 y5 z4 w9 J6 D3
  ·exact lBS (z:=q) (Lc q gate.crossFour73) (Ql q b.kU) (a1O q (by simpa only [q,y0] using prices)) z5 z9 h4 H7 a13 a29 y9 y8 w0 H3 p2 j4 (ugE q jR) y1 y3 z1 (ues q kO neg) y2 z2 H6 y4 w4 y5 z4 w9 J6 D3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEn (z:=q) (blS q (by simpa only [q,y0] using prices)) a10 a19 a29 y9 y8 w0 p2 j4 (ugB q jR) y1 w1 y3 (uer q kO pos) (EH q pos) z2 y4 p4 y5 z4 w9 h4
  ·exact lEo (z:=q) (blS q (by simpa only [q,y0] using prices)) (fxn q (by simpa only [q,y0] using prices)) a10 a19 a29 y9 y8 w0 H3 p2 (ugB q jR) z5 y1 w1 y3 (ues q kO neg) z2 H6 y4 p4 y5 z4 w9 h4
 ·by_contra! jR
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p7:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBT (z:=q) (amy q w7) (amz q p7) (aZH q (by simpa only [q,y0] using prices)) (amY q b.n3 w7) (f5C q (by simpa only [q,y0] using spprices)) y6 (w3 q p7 b.n3) a9 a18 a20 a29 y7 H5 y9 y8 p2 j4 (ajp q b.n3 j8) z5 y1 w1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) j9 z8 S8 y4 z3 w4 y5 z9 w9 J6 J8 D5 L4 L5
  ·exact lBU (z:=q) p4 (NT q gate.nqFour76) (amy q w7) (amz q p7) (aZH q (by simpa only [q,y0] using prices)) (amY q b.n3 w7) (f5C q (by simpa only [q,y0] using spprices)) a18 (w3 q p7 b.n3) a9 a20 a29 y6 y7 y9 y8 p2 j4 (ajp q b.n3 j8) z5 y1 w1 z6 y3 (ues q kO neg) y2 z8 y4 z3 w4 y5 z9 w9 J6 J8 D5
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBV (z:=q) (Lc q gate.crossFour73) (abq q gate.crossRear9) (O2 q b.n1) (a1O q (by simpa only [q,y0] using prices)) h4 (ui6 q rfl) a13 a29 y9 y8 w0 p2 j4 (ugj q badL) y1 y3 z1 (uer q kO pos) y2 (EH q pos) z2 y4 w4 y5 z4 w9 J6 H7
  ·exact lBW (z:=q) (Nb q gate.crossEven73x77) (Vj q b.p12) (upi q mn) (blS q (by simpa only [q,y0] using prices)) (a1O q (by simpa only [q,y0] using prices)) (uws q geo.tr.1) a11 z3 z6 (aar q gate.cross3) z9 a13 a29 y9 y8 w0 H3 p2 (ugj q badL) z5 y1 y3 z1 (ues q kO neg) y2 z2 H6 y4 w4 y5 z4 w9 J6 H7
theorem l4r {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine256:=band.fine256 (by decide)
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a29:=aAd q fine256
 have y6:=TZ q b.kJ
 have j5:=ue8 q r.r3
 have y7:=TC q b.kM
 have p1:=ud8 q r.r0
 have p6:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w6:=ueE q r.r6
 have p2:=um2 q jS
 have j4:=upi q mn
 have z5:=QY q band.cc
 have y1:=Tq q r.dn
 have L6:=ujr q S0
 have w1:=HA q r.tn
 have h3:=ugu q r.ht
 have y3:=udy q r.un
 have J1:=ujs q r.ixn
 have J4:=ufd q r.ha
 have z1:=RL q band.cap
 have J5:=ufe q r.sn
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have z8:=UK q b.p8
 have y4:=QG q band.xx
 have z3:=Ql q b.kU
 have w4:=ug5 q rfl
 have y5:=Ss q b.n0
 have z9:=O2 q b.n1
 have z4:=Ot q b.n3
 have w9:=dG2 q prices
 have K3:=lTK q prices
 have S7:=fsg q prices
 have H7:=fxn q prices
 have K8:=fyh q prices
 have Q5:=aJA q band
 have Q7:=bWA q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lJc (z:=q) (aba q gate.crossFour68) a19 J4 J5 (aPf q (w5 mv.dn jR)) p1 w6 z2 Q5 (Lc q gate.crossFour73) a29 y6 j5 y7 p6 p2 j4 (ahl q mv.dn mv.tn (w5 mv.dn jR)) y1 h3 y3 z1 (uer q kO pos) y2 (EH q pos) y4 y5 z9 z4 w9
  ·exact lJd (z:=q) (aba q gate.crossFour68) a19 (aPf q (w5 mv.dn jR)) (iqm q (pay78.2.1 rfl rfl neg)) p2 Q5 (Lc q gate.crossFour73) a29 y6 j5 p1 p6 w6 (ahl q mv.dn mv.tn (w5 mv.dn jR)) z5 y1 h3 y3 J4 z1 J5 (ues q kO neg) y2 z2 y4 z3 y5 z9 z4 w9
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lJe (z:=q) a19 a29 y6 y7 y9 y8 p2 (ugb q jR) z5 y1 w1 y3 z1 (uer q kO pos) y2 z8 y4 z9 z4 w9
  ·exact lJf (z:=q) a19 a29 y6 y7 y9 y8 w6 (ugb q jR) z5 y1 L6 w1 J1 z1 (ues q kO neg) y2 z2 y4 z3 w4 z9 z4 w9
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lJg (z:=q) (VJ q b.r0) (ugu q r.ht) (cro q prices) (OS q b.lH) (a1O q prices) (dEn q prices) (dEJ q prices) (dv5 q prices) (enA q prices) z5 z3 (dEI q prices) (dEH q prices) (f6A q prices) (VB q b.lH) (Vj q b.p12) (ujf q b.mI) (urv q mv.Ov.ldeg) (acQ q geo.tr.1) (afG q geo.tr.2) (cwv q prices) (dEl q prices) a19 a29 y6 y7 y9 y8 p2 j4 y1 L6 w1 y3 (uer q kO pos) y2 (EH q pos) z8 y4 w4 y5 z9 z4 w9 K3 S7 H7 K8 Q7 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lJh (z:=q) (⟨Np q b.hz,⟨a1O q prices,proofY265 q (by dsimp only[q];linarith only[pay78.2.1 rfl rfl neg])⟩⟩) (cro q prices) (iii q prices) (dEn q prices) (dv5 q prices) (emF q spprices) (emG q spprices) (emH q spprices) (eoZ q jR.1) (cpV q band) j4 (ezO q prices) (dEJ q prices) (dEI q prices) (dEH q prices) (f6A q prices) (VJ q b.r0) (cwv q prices) (dEl q prices) a19 a29 y6 y7 y9 y8 w6 p2 z5 y1 L6 w1 y3 J1 (ues q kO neg) y2 z2 y4 z3 w4 y5 z9 z4 w9 K3 S7 H7 K8 Q5 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z7
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine256:=band.fine256 (by decide)
   have a17:=aek q z7
   have a29:=aAd q fine256
   have y6:=TZ q b.kJ
   have j5:=ue8 q r.r3
   have y7:=TC q b.kM
   have p1:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have p2:=um2 q jS
   have j4:=upi q mn
   have h9:=uft q boost0
   have z5:=QY q band.cc
   have y1:=Tq q r.dn
   have L9:=uiY q bound
   have J0:=uid q gm
   have H0:=ug3 q jn
   have z1:=RL q band.cap
   have L1:=uge q lm
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z8:=UK q b.p8
   have y4:=QG q band.xx
   have z3:=Ql q b.kU
   have y5:=Ss q b.n0
   have z4:=Ot q b.n3
   have w9:=dG2 q prices
   have S7:=fsg q prices
   have X0:=lVA q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lJi (z:=q) (⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,proofK26H26X0 q jn z7⟩⟩,⟨proofK29H29X0 q jn z7,⟨proofK31H31X0 q jn z7,payRN12h256P q prices⟩⟩⟩) (blS q prices) (emG q spprices) (cro q prices) (aSR q z7) (aHf q z7) (aM0 q z7) (avc q z7) w6 z5 (uiE q gn) z2 (az4 q z7) (dv5 q prices) (enA q prices) (emF q spprices) (emH q spprices) (cpV q band) (afG q geo.tr.2) (a9g q band) (bic q band) (fEl q band) (fEn q band) (aiR q bad3) (aiI q bad7) (uz4 q r.r5) (ap8 q bad8) (dEJ q prices) (ifU q prices) (ifW q prices) (anK q z7) (am8 q z7) (auL q z7) (u2A q geo.tr.1) (dEH q prices) (aZH q prices) (dEI q prices) (ezO q prices) (Vj q b.p12) (Sm q b.lG) (ujf q b.mI) (VB q b.lH) (atm q mv.Ov.lphi) (urv q mv.Ov.ldeg) (ufd q r.ha) (ufe q r.sn) (acQ q geo.tr.1) (O2 q b.n1) (ain q bad6) (fyh q prices) (umJ q ln) (dEm q prices) (HA q r.tn) (cwv q prices) j5 (dEl q prices) (dEn q prices) (aJA q band) (anP q bad4) a17 a29 y6 y7 p1 p6 p2 j4 h9 y1 L9 J0 H0 z1 L1 (uer q kO pos) y2 (EH q pos) z8 y4 y5 z4 w9 S7 X0
   ·exact lJj (z:=q) (⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,proofK26H26X0 q jn z7⟩⟩,⟨⟨proofK29H29X0 q jn z7,proofK31H31X0 q jn z7⟩,⟨payRN12h256P q prices,proofY265 q (by dsimp only[q];linarith only[pay78.2.1 rfl rfl neg])⟩⟩⟩) (cro q prices) (ufd q r.ha) (ufe q r.sn) (aSR q z7) (avc q z7) (uiE q gn) (az4 q z7) (emF q spprices) (emG q spprices) (emH q spprices) (am8 q z7) (auL q z7) (dv5 q prices) (ilO q prices) (enA q prices) (dEH q prices) (aZH q prices) (dEI q prices) (ezO q prices) (af5 q z7) (aiR q bad3) (aiI q bad7) (dEJ q prices) y7 (O2 q b.n1) (ain q bad6) (fyh q prices) (umJ q ln) (dEm q prices) (HA q r.tn) (cwv q prices) (dEl q prices) (dEn q prices) p2 (aJA q band) (anP q bad4) a17 a29 y6 j5 p1 p6 w6 h9 z5 y1 L9 J0 H0 z1 L1 (ues q kO neg) y2 z2 z8 y4 z3 y5 z4 w9 S7 X0
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a9:=aeZ q gate.crossPlus73
   have a43:=aAf q fit.aoy
   have y6:=TZ q b.kJ
   have y7:=TC q b.kM
   have p1:=ud8 q r.r0
   have y8:=Sm q b.lG
   have w6:=ueE q r.r6
   have p2:=um2 q jS
   have j4:=upi q mn
   have z5:=QY q band.cc
   have y1:=Tq q r.dn
   have h3:=ugu q r.ht
   have y3:=udy q r.un
   have H0:=ug3 q jn
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z8:=UK q b.p8
   have y4:=QG q band.xx
   have z3:=Ql q b.kU
   have y5:=Ss q b.n0
   have w9:=dG2 q prices
   have h4:=f9N q prices
   have S7:=fsg q prices
   have D3:=hMy q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lJk (z:=q) (blS q prices) (HA q r.tn) (cro q prices) (ufd q r.ha) (ufe q r.sn) (aZH q prices) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (RL q band.cap) (Ot q b.n3) (w2 q fit.range) (dEm q prices) (cwv q prices) (uge q lm) (uiE q gn) (aek q z7) a9 a43 y6 y7 p1 y8 w6 p2 j4 (ugM q jR) y1 h3 y3 H0 (uer q kO pos) y2 z2 z8 y4 z3 y5 w9 h4 S7 D3
   ·exact lJl (z:=q) (blS q prices) (ujr q S0) (cro q prices) (ug5 q rfl) (Sx q gate.short41b) (ufd q r.ha) (ufe q r.sn) (ulq q jt) (aZH q prices) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (RL q band.cap) (Ot q b.n3) (w2 q fit.range) (dEm q prices) (cwv q prices) (uge q lm) (uiE q gn) (aek q z7) a9 a43 y6 y7 p1 y8 w6 p2 (ugM q jR) z5 y1 h3 y3 H0 (ues q kO neg) y2 z2 z8 y4 z3 y5 w9 h4 S7 D3
theorem jUP {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have h8:=(band.cut32x73 rfl).2
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have y6:=TZ q b.kJ
 have y7:=TC q b.kM
 have H5:=Vj q b.p12
 have y9:=ueo q b.p11
 have Q8:=uwd q b.r2
 have y8:=Sm q b.lG
 have w0:=VJ q b.r0
 have j0:=umC q jS
 have h5:=uon q mn
 have S2:=uoP q b.r1
 have H3:=uiz q b.r3
 have j6:=upJ q h8
 have Q9:=u1h q b.cor
 have z5:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have w1:=HA q (le_refl 0)
 have z6:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have j9:=VB q b.lH
 have z8:=UK q b.p8
 have H6:=uhS q b.mI
 have y4:=QG q band.xx
 have z3:=Ql q b.kU
 have w4:=ug5 q rfl
 have p4:=Np q b.hz
 have y5:=Ss q b.n0
 have z9:=O2 q b.n1
 have z4:=Ot q b.n3
 have D1:=i8V q (by simpa only [q,y0] using prices) rfl
 have K6:=lT7 q (by simpa only [q,y0] using spprices)
 have h0:=dsh q (by simpa only [q,y0] using prices)
 have j7:=hMt q (by simpa only [q,y0] using prices)
 have H8:=hMR q (by simpa only [q,y0] using prices)
 have h7:=cpO q (by simpa only [q,y0] using prices)
 have H1:=fxy q (by simpa only [q,y0] using prices)
 have J3:=fsI q (by simpa only [q,y0] using prices)
 have Q4:=uml q geo.tr.1
 have H4:=usA q geo.tr.2
 have D6:=eeP q band
 have J7:=u7N q band
 have Q0:=frs q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBX (z:=q) h5 j6 z3 a8 a19 y6 y7 y9 y8 j0 (ugS q jR) z5 y1 z6 y3 z1 (uer q kO pos) y2 z8 y4 w4 z4 D1 h0 H1
  ·exact lAY (z:=q) a19 y6 y7 y9 y8 w0 (ugS q jR) Q9 z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 z4 h0 H1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lA0 (z:=q) (⟨⟨z5,HA q (le_refl 0)⟩,⟨bFg q (by simpa only [q,y0] using prices),⟨y4,p4⟩⟩⟩) (adB q gate.short63) (bP2 q band) a9 a20 y6 y7 H5 y9 Q8 y8 w0 j0 h5 S2 j6 (uf9 q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z2 j9 z8 w4 y5 z9 D1 j7 h7 J7 Q4 H4
  ·exact lA1 (z:=q) (⟨HA q (le_refl 0),⟨bFg q (by simpa only [q,y0] using prices),p4⟩⟩) (Lc q gate.crossFour73) (hVE q (by simpa only [q,y0] using prices)) (adB q gate.short63) (bPZ q band) a9 a20 y6 y7 y9 y8 w0 j0 (uf9 q jR) z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 w4 y5 z9 D1 j7 h7 J7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lA2 (z:=q) a13 (ahs q jR) y6 y7 y9 y8 w0 j0 j6 y1 z6 y3 z1 (uer q kO pos) y2 z2 y4 y5 z4 h0 H8 h7
  ·exact lA3 (z:=q) a13 (ahs q jR) y6 y7 y9 y8 w0 Q9 z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 y5 z4 h0 H8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lA4 (z:=q) (aQU q band) (bFg q (by simpa only [q,y0] using prices)) a8 z5 y4 (cUo q (by simpa only [q,y0] using prices)) (u4S q band) p4 (u2A q geo.tr.1) (cag q band) (bm6 q band) a9 a19 a20 y6 y7 H5 y9 Q8 y8 w0 j0 h5 S2 j6 (ugA q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z2 j9 z8 w4 y5 z9 D1 h0 j7 h7 H1 D6 Q4 H4
  ·exact lA5 (z:=q) (⟨btp q (by simpa only [q,y0] using prices),aQU q band⟩) (bFg q (by simpa only [q,y0] using prices)) j0 h5 j6 (ifY q (by simpa only [q,y0] using prices)) (cUo q (by simpa only [q,y0] using prices)) (u4S q band) p4 (ad7 q gate.cross22) (bP2 q band) a9 a19 a20 y6 y7 y9 y8 w0 (ugA q jR) z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 w4 y5 z9 D1 h0 j7 h7 H1 D6
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lA6 (z:=q) (⟨⟨w0,bFg q (by simpa only [q,y0] using prices)⟩,⟨z2,⟨cbG q gate.aBO,ad7 q gate.cross22⟩⟩⟩) (btp q (by simpa only [q,y0] using prices)) (cNq q band) H8 (abq q gate.crossRear9) (bP2 q band) a12 h5 j6 (ui6 q rfl) z5 j7 J7 (Lc q gate.crossFour73) a13 y6 y7 y9 y8 j0 (ugL q jR) y1 w1 y3 z1 (uer q kO pos) y2 (EH q pos) z8 y4 y5 z9 h7 H1
  ·exact lA7 (z:=q) (⟨⟨bFg q (by simpa only [q,y0] using prices),cbG q gate.aBO⟩,⟨ad7 q gate.cross22,proofY47 q gate.bhL⟩⟩) (btp q (by simpa only [q,y0] using prices)) (cNq q band) H8 (abq q gate.crossRear9) (bP2 q band) a12 j0 h7 (ui6 q rfl) J7 (Lc q gate.crossFour73) a13 y6 y7 y9 y8 w0 (ugL q jR) z5 y1 w1 y3 z1 (ues q kO neg) y2 z2 y4 z3 y5 z9 j7 H1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lB8 (z:=q) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (bFg q (by simpa only [q,y0] using prices)) (a5P q (by simpa only [q,y0] using prices)) a13 y6 y7 y9 y8 w0 j0 j6 (ugK q jR) y1 z6 y3 z1 (uer q kO pos) y2 z2 y4 y5 h0 H8 h7 J3
  ·exact lB9 (z:=q) (Nb q gate.crossEven73x77) (bFg q (by simpa only [q,y0] using prices)) (a5P q (by simpa only [q,y0] using prices)) (cpO q (by simpa only [q,y0] using prices)) a13 y6 y7 y9 y8 w0 (ugK q jR) z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 y5 h0 j7 H8 J3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCb (z:=q) (⟨⟨⟨z5,⟨bFg q (by simpa only [q,y0] using prices),cOK q (by simpa only [q,y0] using prices)⟩⟩,⟨⟨btp q (by simpa only [q,y0] using prices),cbF q gate.aDA⟩,⟨dw2 q gate.blH,proofY185 q (by dsimp only[q];linarith only[pos])⟩⟩⟩,aQU q band⟩) a13 y6 y7 y9 y8 w0 j0 j6 (ugJ q jR) y1 z6 y3 z1 (uer q kO pos) y2 z2 y4 y5 z4 h0 H8 h7
  ·exact lCc (z:=q) (⟨⟨⟨bFg q (by simpa only [q,y0] using prices),⟨cOK q (by simpa only [q,y0] using prices),btp q (by simpa only [q,y0] using prices)⟩⟩,⟨cbF q gate.aDA,⟨dw2 q gate.blH,cpO q (by simpa only [q,y0] using prices)⟩⟩⟩,aQU q band⟩) a13 y6 y7 y9 y8 w0 (ugJ q jR) z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 y5 z4 h0 j7 H8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCd (z:=q) (bFg q (by simpa only [q,y0] using prices)) (Ql q b.kU) (cNq q band) (bAc q band) (acQ q geo.tr.1) z5 y4 (aAZ q band) p4 (NT q gate.nqFour76) a8 a19 y6 y7 H5 y9 y8 w0 j0 h5 S2 j6 (ugC q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z2 j9 z8 w4 y5 z4 D1 h0 j7 h7 H1 Q0 Q4 H4
  ·exact lCf (z:=q) (⟨j0,⟨btp q (by simpa only [q,y0] using prices),a5P q (by simpa only [q,y0] using prices)⟩⟩) (u4S q band) (ad7 q gate.cross22) (acQ q geo.tr.1) (bm6 q band) (aAZ q band) p4 (NT q gate.nqFour76) a8 a19 y6 y7 y9 y8 w0 (ugC q jR) z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 w4 y5 z4 D1 h0 j7 h7 H1 Q0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCg (z:=q) (abq q gate.crossRear9) (bFg q (by simpa only [q,y0] using prices)) (cOK q (by simpa only [q,y0] using prices)) (O2 q b.n1) (a5P q (by simpa only [q,y0] using prices)) (cpO q (by simpa only [q,y0] using prices)) (fxy q (by simpa only [q,y0] using prices)) a13 y9 y8 w0 j0 h5 j6 (ugE q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z2 y5 h0 j7 H8 J3
  ·exact lCh (z:=q) a12 a13 y8 H3 (ugE q jR) z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 H6 y4 z3 y5 z9 j7 H8 H1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEq (z:=q) a10 a19 y9 y8 w0 j0 h5 j6 (ugB q jR) y1 z6 y3 z1 (uer q kO pos) (EH q pos) z2 p4 y5 z4 h0 j7
  ·exact lEr (z:=q) a10 a19 y9 y8 j0 S2 H3 (ugB q jR) z5 y1 z6 y3 z1 (ues q kO neg) z2 H6 y4 p4 y5 z4 h0 j7
 ·by_contra! jR
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p7:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p7:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCi (z:=q) (⟨⟨j6,cbG q gate.aBO⟩,⟨cpO q (by simpa only [q,y0] using prices),⟨payVX811 q (by simpa only [q,y0] using spprices),proofY185 q (by dsimp only[q];linarith only[pos])⟩⟩⟩) (aDJ q band) (amy q w7) (azd q j8) (amz q p7) (NT q gate.nqFour76) a8 a9 p4 (a5P q (by simpa only [q,y0] using prices)) j0 w1 z1 z9 (f5D q (by simpa only [q,y0] using spprices)) (w3 q p7 b.n3) a19 z4 D6 a20 y6 y7 y9 y8 h5 (amY q b.n3 w7) (ajp q b.n3 j8) z5 y1 z6 y3 (uer q kO pos) y2 z8 y4 z3 y5 K6 j7
  ·exact lCj (z:=q) (⟨⟨fIU q gate.apT,cbG q gate.aBO⟩,⟨cpO q (by simpa only [q,y0] using prices),payVX811 q (by simpa only [q,y0] using spprices)⟩⟩) (umC q jS) (brg q band) (aDJ q band) p4 (amy q w7) (azd q j8) (amz q p7) (a5P q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (f6n q (by simpa only [q,y0] using prices)) y8 w1 z1 (f5D q (by simpa only [q,y0] using spprices)) (w3 q p7 b.n3) a19 z4 D6 a20 y6 y7 y9 w0 (amY q b.n3 w7) (ajp q b.n3 j8) z5 y1 z6 y3 (ues q kO neg) y2 z2 z8 y4 z3 y5 z9 K6 j7
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCk (z:=q) (⟨cOC q (by simpa only [q,y0] using spprices),cbF q gate.aDA⟩) (bFg q (by simpa only [q,y0] using prices)) (cOK q (by simpa only [q,y0] using prices)) (a5P q (by simpa only [q,y0] using prices)) (dsh q (by simpa only [q,y0] using prices)) (fGx q (by simpa only [q,y0] using prices)) H5 H3 z5 y4 z3 (btp q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (abq q gate.crossRear9) (aRd q band) (aAZ q band) (bP5 q band) (umf q badR) w1 j9 (Nb q gate.crossEven73x77) H4 (u2A q geo.tr.1) (brg q band) (aNn q geo.tr.2) (bAd q band) (aQU q band) y6 y7 (cwR q (by simpa only [q,y0] using prices)) h7 H1 z8 z9 z4 J7 a12 a13 y9 y8 w0 j0 h5 j6 (ugj q badL) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z2 y5 j7 H8 J3
  ·exact lCl (z:=q) (⟨cbF q gate.aDA,payRN10h32P q (by simpa only [q,y0] using prices)⟩) (bFg q (by simpa only [q,y0] using prices)) (cOK q (by simpa only [q,y0] using prices)) (dsh q (by simpa only [q,y0] using prices)) y6 (f6n q (by simpa only [q,y0] using prices)) (cOC q (by simpa only [q,y0] using spprices)) (fGx q (by simpa only [q,mul_zero,add_zero] using prices)) (eoA q band) z8 (a5P q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (abq q gate.crossRear9) (aRd q band) (aAZ q band) (bP5 q band) y7 H5 w1 j9 (btp q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (aUj q geo.tr.2) H4 (u2A q geo.tr.1) (brg q band) (bAd q band) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (aQU q band) (cwR q (by simpa only [q,y0] using prices)) z9 h7 H1 j0 y9 w0 h5 j6 z4 J7 a12 a13 y8 H3 (umf q badR) (ugj q badL) z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 H6 y4 z3 y5 j7 H8 J3
theorem i9Z {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (hHeavy:0<=heavy) (hL81:heavy<=x 5) (w:uiR .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have X7:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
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
 have h8:=(band.cut32x73 rfl).2
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=afA q gate.cross15
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a35:=aAe q fit.volume
 have y6:=TZ q b.kJ
 have j5:=ue8 q r.r3
 have y7:=TC q b.kM
 have H5:=Vj q b.p12
 have p1:=ud8 q r.r0
 have p6:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w6:=ueE q r.r6
 have j0:=umC q jS
 have h5:=uon q mn
 have G6:=uk5 q r.r7
 have j6:=upJ q h8
 have K0:=unh q r.bn
 have z5:=QY q band.cc
 have y1:=Tq q r.dn
 have L6:=ujr q S0
 have w1:=HA q r.tn
 have h3:=ugu q r.ht
 have y3:=udy q r.un
 have J1:=ujs q r.ixn
 have J4:=ufd q r.ha
 have z1:=RL q band.cap
 have J5:=ufe q r.sn
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have z8:=UK q b.p8
 have y4:=QG q band.xx
 have z3:=Ql q b.kU
 have w4:=ug5 q rfl
 have y5:=Ss q b.n0
 have z9:=O2 q b.n1
 have z4:=Ot q b.n3
 have D0:=eBV q prices
 have Q3:=hVE q prices
 have S4:=fr2 q prices
 have h0:=dsh q prices
 have G2:=hMo q prices
 have j7:=hMt q prices
 have H8:=hMR q prices
 have K9:=lVv q prices
 have G4:=hM2 q prices
 have h7:=cpO q prices
 have H1:=fxy q prices
 have J3:=fsI q prices
 have G5:=hNw q prices
 have D4:=uwt q band
 have X2:=u4R q X7
 have X3:=u4S q band
 have X4:=cM6 q geo.tr.2
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lJm (z:=q) (ana q mv.dn mv.tn (w5 mv.dn jR)) (cOK q prices) z9 (cwR q prices) (btp q prices) (a5P q prices) a10 z5 (cUo q prices) H1 D4 (bP2 q band) (Lc q gate.crossFour73) y6 j5 p1 p6 w6 j0 j6 (ahl q mv.dn mv.tn (w5 mv.dn jR)) y1 h3 y3 J4 z1 J5 (uer q kO pos) y2 z2 y4 z3 y5 z4 K9 J3
  ·exact lJn (z:=q) (ana q mv.dn mv.tn (w5 mv.dn jR)) (cOK q prices) (atm q r.r1) (uz4 q r.r5) (usA q geo.tr.2) (u2A q geo.tr.1) (cag q band) y8 j0 h5 j6 z9 (uhS q b.mI) (btp q prices) a10 (cwR q prices) (a5P q prices) (cUo q prices) G6 D4 X4 (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (bm6 q band) (Lc q gate.crossFour73) a35 y6 j5 p1 p6 w6 (ahl q mv.dn mv.tn (w5 mv.dn jR)) z5 y1 h3 y3 J4 z1 J5 (ues q kO neg) y2 z2 y4 z3 y5 z4 K9 J3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lJo (z:=q) (VJ q b.r0) (umC q jS) (upJ q h8) (cOC q spprices) (ugu q r.ht) (bFg q prices) (udy q r.un) (OS q b.lH) (Np q b.hz) (btp q prices) (a5P q prices) (cpn q band) (cUo q prices) a8 a19 y6 y7 y9 y8 (ugb q jR) z5 y1 L6 w1 z1 (uer q kO pos) y2 (EH q pos) z8 y4 w4 z9 z4 Q3 H1
  ·exact lJp (z:=q) (VJ q b.r0) (cOC q spprices) (ujr q S0) (ugu q r.ht) (bFg q prices) (ug5 q rfl) (Np q b.hz) (btp q prices) (a5P q prices) (afA q gate.cross15) (cpn q band) a19 y6 y7 y9 y8 w6 (ugb q jR) z5 y1 w1 y3 J1 z1 (ues q kO neg) y2 z2 y4 z3 z9 z4 j7 H1
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lJq (z:=q) (cOC q spprices) (crg q spprices) (fEO q prices) (Np q b.hz) (btp q prices) (a5P q prices) (ui6 q ht) (cq8 q prices) (emx q prices) a10 a19 y6 y7 y9 y8 j0 h5 j6 K0 z5 y1 L6 w1 y3 z1 (uer q kO pos) y2 (EH q pos) z8 y4 z3 w4 y5 z9 z4 D0 Q3 S4 h0 G2 j7 H8 G4 h7 H1 G5 D4 X2 X3 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lJr (z:=q) (cOC q spprices) (crg q spprices) (fEO q prices) (VJ q b.r0) (ui6 q ht) (Np q b.hz) (btp q prices) (a5P q prices) (NT q gate.nqFour76) (cq8 q prices) (emw q prices) (bdE q band) a8 a10 a19 y6 y7 H5 y9 y8 w6 j0 G6 j6 K0 z5 y1 L6 w1 y3 J1 z1 (ues q kO neg) y2 z2 y4 z3 w4 y5 z9 z4 D0 Q3 S4 h0 G2 j7 H8 G4 h7 H1 G5 D4 X2 X3 X4 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have z7:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have h8:=(band.cut32x73 rfl).2
   have a9:=aeZ q gate.crossPlus73
   have a10:=aba q gate.crossFour68
   have a17:=aek q z7
   have a43:=aAf q fit.aoy
   have y6:=TZ q b.kJ
   have j5:=ue8 q r.r3
   have y7:=TC q b.kM
   have p1:=ud8 q r.r0
   have p6:=uen q r.r4
   have y8:=Sm q b.lG
   have w6:=ueE q r.r6
   have j0:=umC q jS
   have h5:=uon q mn
   have j6:=upJ q h8
   have h9:=uft q boost0
   have z5:=QY q band.cc
   have y1:=Tq q r.dn
   have L9:=uiY q bound
   have J0:=uid q gm
   have h3:=ugu q r.ht
   have y3:=udy q r.un
   have H0:=ug3 q jn
   have z1:=RL q band.cap
   have L1:=uge q lm
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z8:=UK q b.p8
   have y4:=QG q band.xx
   have z3:=Ql q b.kU
   have y5:=Ss q b.n0
   have z4:=Ot q b.n3
   have D0:=eBV q prices
   have S4:=fr2 q prices
   have G2:=hMo q prices
   have G4:=hM2 q prices
   have G5:=hNw q prices
   have D4:=uwt q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lJs (z:=q) (crg q spprices) (dva q prices) (a5P q prices) (umJ q ln) (cq8 q prices) (emw q prices) (emx q prices) (aIz q band) (uz4 q r.r5) (uk5 q r.r7) (af5 q z7) (aGa q bad9) (az7 q bad11) (f6N q prices) (NT q gate.nqFour76) (ijr q prices) (anK q z7) (u4S q band) (usA q geo.tr.2) (u2A q geo.tr.1) (aAZ q band) (aDJ q band) (bsr q band) z3 j5 (Vj q b.p12) (ujf q b.mI) (VB q b.lH) (atm q mv.Ov.lphi) (urv q mv.Ov.ldeg) (ufd q r.ha) (ufe q r.sn) (ueo q b.p11) (aar q gate.cross3) (unh q r.bn) (acQ q geo.tr.1) (aJW q band) (aRd q band) (Lc q gate.crossFour73) (f5f q prices) (Sx q gate.short41b) (ujr q S0) (ug5 q rfl) (cpO q prices) (dEo q prices) (f5g q prices) (bAc q band) (cwh q band) (ara q bad5) (aPn q bad1) (aiR q bad3) (aPo q bad2) (aLU q bad0) a9 a10 a17 a43 y6 y7 p1 p6 y8 w6 j0 h5 j6 h9 z5 y1 L9 J0 h3 y3 H0 z1 L1 (uer q kO pos) y2 (EH q pos) z2 z8 y4 y5 z4 D0 S4 G2 G4 G5 D4
   ·exact lJt (z:=q) (⟨⟨⟨⟨⟨⟨proofI11900_16877_410000000_9400_2814_42500_0_0 q badC,proofI12500_17722_410000000_10800_1629_42500_0_0 q badH⟩,⟨proofI12500_17722_410000000_9500_3555_42500_0_0 q badG,proofK11H11X1 q jn fail80⟩⟩,⟨⟨proofK19H19X1 q jn fail80,proofK22H22X1 q jn fail80⟩,⟨proofK26H26X1 q jn fail80,uiz q b.r3⟩⟩⟩,⟨⟨⟨cs8 q gate.aLp,irj q gate.bhL⟩,⟨fIV q gate.aM3,bhF q z7⟩⟩,⟨⟨payRN6h32P q prices,payTN1h32PT q rich80⟩,⟨proofY297 q hHeavy,proofY298 q hL81⟩⟩⟩⟩,iqf q band⟩,⟨(by rcases gate.cross145024 with q81|q81;left;exact proofY168 q q81;right;exact proofY169 q q81),(by rcases band.r83s192 rfl with q81|q81|q81|q81;left;exact proofY308 q q81;right;left;exact proofY309 q q81;right;right;left;exact proofY310 q q81;right;right;right;exact proofY311 q q81)⟩⟩) (dva q prices) (a5P q prices) (igj q spprices) (crg q spprices) (uz4 q r.r5) (umJ q ln) (az7 q bad11) (NT q gate.nqFour76) (cq8 q prices) (emw q prices) (emx q prices) (u4S q band) (aDJ q band) (bsr q band) (iOF q (pay78.1.1.1 rfl rfl) neg) (af5 q z7) j6 (f6N q prices) (Vj q b.p12) (uk5 q r.r7) (atm q mv.Ov.lphi) h5 (uiE q gn) (aGa q bad9) (VB q b.lH) (uhS q b.mI) (ufd q r.ha) (ufe q r.sn) (aar q gate.cross3) (VJ q b.r0) (cM6 q geo.tr.2) (bHn q (by rcases geo.degrees.first with e|e;left;unfold lZ.aQN at e;linarith only[e];right;unfold lZ.aQO at e;linarith only[e])) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (aJW q band) (aRd q band) (Lc q gate.crossFour73) (f5f q prices) (f5g q prices) (Sx q gate.short41b) (ujr q S0) (ug5 q rfl) (cpO q prices) (dEo q prices) (bAc q band) (cwh q band) (ara q bad5) (aPn q bad1) (aiR q bad3) (aPo q bad2) (aLU q bad0) a9 a10 a17 a43 y6 j5 y7 p1 p6 y8 w6 j0 h9 z5 y1 L9 J0 h3 y3 H0 z1 L1 (ues q kO neg) y2 z2 z8 y4 z3 y5 z4 D0 S4 G2 G4 G5 D4
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have h8:=(band.cut32x73 rfl).2
   have a8:=afA q gate.cross15
   have a17:=aek q z7
   have a19:=Sx q gate.short41b
   have y6:=TZ q b.kJ
   have y7:=TC q b.kM
   have p1:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have j0:=umC q jS
   have h5:=uon q mn
   have j6:=upJ q h8
   have h9:=uft q boost0
   have z5:=QY q band.cc
   have y1:=Tq q r.dn
   have D8:=ulq q jt
   have y3:=udy q r.un
   have S3:=uiE q gn
   have z1:=RL q band.cap
   have L1:=uge q lm
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z8:=UK q b.p8
   have y4:=QG q band.xx
   have z3:=Ql q b.kU
   have y5:=Ss q b.n0
   have D0:=eBV q prices
   have S4:=fr2 q prices
   have h0:=dsh q prices
   have h7:=cpO q prices
   have J3:=fsI q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lJu (z:=q) (crg q spprices) (QY q band.cc) (ugu q r.ht) (dva q prices) (QG q band.xx) (btp q prices) (Sm q b.lG) (cwR q prices) (a5P q prices) (NT q gate.nqFour76) (cq8 q prices) (uwt q band) (Lc q gate.crossFour73) (ue8 q r.r3) w6 (ufd q r.ha) (ufe q r.sn) z2 (w2 q fit.range) (dEo q prices) (ug3 q jn) a8 a17 a19 y6 y7 p1 p6 j0 h5 j6 (ugM q jR) h9 y1 D8 y3 S3 z1 L1 (uer q kO pos) y2 (EH q pos) z8 y5 S4 h0 h7 J3
   ·exact lJv (z:=q) (crg q spprices) (ugu q r.ht) (dva q prices) (btp q prices) (Sm q b.lG) j0 (cwR q prices) (a5P q prices) (NT q gate.nqFour76) (cq8 q prices) (uwt q band) (Lc q gate.crossFour73) (ue8 q r.r3) (ufd q r.ha) (ufe q r.sn) h7 (w2 q fit.range) (dEo q prices) (ug3 q jn) a8 a17 a19 y6 y7 p1 p6 w6 (ugM q jR) h9 z5 y1 D8 y3 S3 z1 L1 (ues q kO neg) y2 z2 z8 y4 z3 y5 D0 S4 h0 J3
theorem jcN {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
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
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a30:=amC q fine512
 have y6:=TZ q b.kJ
 have y7:=TC q b.kM
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w0:=VJ q b.r0
 have H3:=uiz q b.r3
 have w8:=um3 q jS
 have p3:=un3 q mn
 have z5:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have w1:=HA q (le_refl 0)
 have z6:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have j9:=VB q b.lH
 have z8:=UK q b.p8
 have H6:=uhS q b.mI
 have y4:=QG q band.xx
 have z3:=Ql q b.kU
 have w4:=ug5 q rfl
 have p4:=Np q b.hz
 have y5:=Ss q b.n0
 have z9:=O2 q b.n1
 have z4:=Ot q b.n3
 have G9:=lTi q (by simpa only [q,y0] using prices) rfl
 have h6:=eji q (by simpa only [q,y0] using prices)
 have D2:=lTX q (by simpa only [q,y0] using prices) rfl
 have G1:=hKU q (by simpa only [q,y0] using prices)
 have L7:=lVm q (by simpa only [q,y0] using prices)
 have J9:=hNe q (by simpa only [q,y0] using prices)
 have p0:=ee7 q (by simpa only [q,y0] using prices)
 have S1:=uws q geo.tr.1
 have H4:=usA q geo.tr.2
 have L4:=uvs q geo.tr.1
 have L5:=u0M q geo.tr.2
 have L0:=fru q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCn (z:=q) z1 z3 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a10 a19 a30 y6 y7 y9 y8 w8 p3 (ugS q jR) y1 w1 y3 (uer q kO pos) y2 z8 y4 w4 y5 z4 D2 p0
  ·exact lCo (z:=q) z1 z3 a10 a19 a30 y6 y7 y9 y8 w0 w8 p3 (ugS q jR) y1 w1 y3 (ues q kO neg) y2 z2 y4 w4 y5 z4 D2 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCp (z:=q) (Np q b.hz) (a8A q (by simpa only [q,y0] using prices)) a18 w1 z3 (a2r q (by simpa only [q,y0] using prices)) a9 a20 a30 y7 y8 w8 p3 (uf9 q jR) y1 z6 y3 (uer q kO pos) y2 (EH q pos) j9 y4 w4 y5 z9 G9 h6 p0 L0 L4 H4
  ·exact lCq (z:=q) (ad7 q gate.cross22) (Np q b.hz) (a8A q (by simpa only [q,y0] using prices)) a18 w1 z3 (a2r q (by simpa only [q,y0] using prices)) z5 a9 a20 a30 y6 y7 y9 y8 w0 w8 p3 (uf9 q jR) y1 z6 y3 (ues q kO neg) y2 z2 y4 w4 y5 z9 G9 h6 G1 p0 L0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCs (z:=q) (Nb q gate.crossEven73x77) (bcr q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (amC q fine512) (O2 q b.n1) (a8A q (by simpa only [q,y0] using prices)) a13 (ahs q jR) y6 y7 y9 w8 p3 y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z8 y4 z3 y5 z4 L7 p0
  ·exact lCt (z:=q) (Nb q gate.crossEven73x77) (bcr q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (amC q fine512) (O2 q b.n1) (a8A q (by simpa only [q,y0] using prices)) a13 (ahs q jR) y6 y7 y9 y8 w0 w8 p3 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 y5 z4 L7 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCu (z:=q) (ad7 q gate.cross22) (bcr q (by simpa only [q,y0] using prices)) (a8A q (by simpa only [q,y0] using prices)) (crb q (by simpa only [q,y0] using prices)) p4 (NT q gate.nqFour76) (aW1 q band) a20 a30 (a2r q (by simpa only [q,y0] using prices)) (brh q band) j9 y8 S1 H4 z1 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 a18 y6 y7 y9 w8 p3 (ugA q jR) y1 w1 y3 (uer q kO pos) y2 (EH q pos) z8 y4 z3 w4 y5 h6 D2 p0
  ·exact lCv (z:=q) (bcr q (by simpa only [q,y0] using prices)) (a8A q (by simpa only [q,y0] using prices)) (crb q (by simpa only [q,mul_zero,add_zero] using prices)) (ad7 q gate.cross22) p4 (NT q gate.nqFour76) a20 (a2r q (by simpa only [q,y0] using prices)) z5 a30 L0 z1 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 a18 y6 y7 y9 y8 w0 w8 p3 (ugA q jR) y1 w1 y3 (ues q kO neg) y2 z2 y4 z3 w4 y5 h6 D2 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCw (z:=q) (adB q gate.short63) (bcr q (by simpa only [q,y0] using prices)) (a8A q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) y8 j9 S1 H4 (bhE q gate.cross145014) L7 (abq q gate.crossRear9) w1 z9 (a2r q (by simpa only [q,y0] using prices)) a30 z5 L0 (aar q gate.cross3) (Lc q gate.crossFour73) a13 y6 y7 y9 w8 p3 (ugL q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z8 y4 z3 y5 h6 p0
  ·exact lCx (z:=q) (adB q gate.short63) (bcr q (by simpa only [q,y0] using prices)) (a8A q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) (if9 q (by simpa only [q,y0] using spprices)) L7 (abq q gate.crossRear9) w1 z9 (a2r q (by simpa only [q,y0] using prices)) a30 z5 L0 (aar q gate.cross3) (Lc q gate.crossFour73) a13 y6 y7 y9 y8 w0 w8 p3 (ugL q jR) y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 y5 h6 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCz (z:=q) (Nb q gate.crossEven73x77) (Sm q b.lG) (VJ q b.r0) (bcr q (by simpa only [q,y0] using prices)) (QY q band.cc) (HA q (le_refl 0)) (amC q fine512) (OS q b.lH) (VB q b.lH) (a8A q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (bER q geo.tr.2) (usA q geo.tr.2) (cpX q band) a13 y6 y7 y9 w8 p3 (ugK q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z8 y4 z3 y5 z4 L7 p0
  ·exact lCA (z:=q) (Nb q gate.crossEven73x77) (HA q (le_refl 0)) (amC q fine512) (a8A q (by simpa only [q,y0] using prices)) (aar q gate.cross3) a13 y6 y7 y9 y8 w0 w8 p3 (ugK q jR) y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 y5 z4 L7 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCB (z:=q) (Sm q b.lG) (bcr q (by simpa only [q,y0] using prices)) (QY q band.cc) (HA q (le_refl 0)) (O2 q b.n1) (a8A q (by simpa only [q,y0] using prices)) (a2r q (by simpa only [q,y0] using prices)) a30 (Nb q gate.crossEven73x77) (crb q (by simpa only [q,y0] using prices)) (aK2 q band) a13 y6 y7 y9 w8 p3 (ugJ q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z8 y4 z3 y5 z4 L7 p0
  ·exact lCC (z:=q) (bcr q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (O2 q b.n1) (a8A q (by simpa only [q,y0] using prices)) (a2r q (by simpa only [q,y0] using prices)) a30 z5 (crb q (by simpa only [q,y0] using prices)) (aK2 q band) (Nb q gate.crossEven73x77) (aar q gate.cross3) a13 y6 y7 y9 y8 w0 w8 p3 (ugJ q jR) y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 y5 z4 L7 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCD (z:=q) (⟨payVZ8115 q (by simpa only [q,y0] using prices),proofY48 q gate.bOo⟩) (bcr q (by simpa only [q,y0] using prices)) (Ot q b.n3) z6 (crb q (by simpa only [q,y0] using prices)) H4 a19 (Vj q b.p12) j9 (ujf q b.mI) (ad7 q gate.cross22) (acQ q geo.tr.1) p4 (a2r q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) z3 y8 z5 L0 a20 z1 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 a18 a30 y6 y7 y9 w8 p3 (ugC q jR) y1 w1 y3 (uer q kO pos) y2 (EH q pos) z8 y4 w4 y5 h6 D2 p0
  ·exact lCE (z:=q) (⟨payVZ8115 q (by simpa only [q,y0] using prices),proofY48 q gate.bOo⟩) (Sx q gate.short41b) (bcr q (by simpa only [q,y0] using prices)) (Ot q b.n3) (emQ q band) (ifZ q (by simpa only [q,y0] using prices)) z6 p4 (a2r q (by simpa only [q,y0] using prices)) (ad7 q gate.cross22) (crb q (by simpa only [q,mul_zero,add_zero] using prices)) z5 L0 a20 z1 z3 a9 a18 a30 y6 y7 y9 y8 w0 w8 p3 (ugC q jR) y1 w1 y3 (ues q kO neg) y2 z2 y4 w4 y5 h6 D2 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCF (z:=q) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (bcr q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (amC q fine512) (a8A q (by simpa only [q,y0] using prices)) a13 y9 y8 w0 w8 p3 (ugE q jR) y1 y3 z1 (uer q kO pos) y2 (EH q pos) z2 y4 y5 z4 h6 L7 J9 p0
  ·exact lCG (z:=q) (Lc q gate.crossFour73) (abq q gate.crossRear9) (bcr q (by simpa only [q,y0] using prices)) (amC q fine512) (a8A q (by simpa only [q,y0] using prices)) (ez9 q (by simpa only [q,mul_zero,add_zero] using prices)) a13 y9 y8 w0 H3 w8 p3 (ugE q jR) y1 y3 z1 (ues q kO neg) y2 z2 H6 y4 y5 z4 h6 L7 J9 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEs (z:=q) a10 a19 a30 y9 y8 w0 w8 p3 (ugB q jR) y1 y3 (uer q kO pos) (EH q pos) z2 y4 p4 y5 z9 z4 h6 p0
  ·exact lEt (z:=q) a10 a19 a30 y9 y8 w0 H3 w8 p3 (ugB q jR) y1 y3 (ues q kO neg) z2 H6 y4 p4 y5 z9 z4 h6 p0
 ·by_contra! jR
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p7:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCH (z:=q) y9 w0 z2 (amy q w7) (amz q p7) w1 (a2r q (by simpa only [q,y0] using prices)) (amY q b.n3 w7) z1 (f5E q (by simpa only [q,y0] using spprices)) (w3 q p7 b.n3) a9 a18 a20 a30 y7 y8 w8 p3 (ajp q b.n3 j8) y1 z6 y3 (uer q kO pos) y2 (EH q pos) j9 y4 z3 w4 y5 z9 G9 h6 D2 p0 L0 S1 L5
  ·exact lCI (z:=q) p4 (amy q w7) (amz q p7) (a2r q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) a18 (w3 q p7 b.n3) (f5E q (by simpa only [q,y0] using spprices)) (amY q b.n3 w7) a9 a20 a30 y6 y7 y9 y8 w8 p3 (ajp q b.n3 j8) z5 y1 z6 y3 (ues q kO neg) y2 z8 y4 z3 w4 y5 z9 G9 h6 G1 p0 L0
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCK (z:=q) (abq q gate.crossRear9) (bcr q (by simpa only [q,y0] using prices)) (HA q (le_refl 0)) (Ot q b.n3) (a8A q (by simpa only [q,y0] using prices)) z6 z8 a13 a30 y9 y8 w0 w8 p3 (ugj q badL) y1 y3 z1 (uer q kO pos) y2 (EH q pos) z2 y4 y5 h6 L7 J9 p0
  ·exact lCL (z:=q) (⟨⟨⟨Vj q b.p12,bcr q (by simpa only [q,y0] using prices)⟩,⟨z5,⟨HA q (le_refl 0),dw2 q gate.blH⟩⟩⟩,(by rcases geo.tr.1 with q81|q81|q81;left;exact ⟨proofY140 q q81.1,⟨proofY141 q q81.1,proofY142 q q81.2⟩⟩;right;left;exact ⟨proofY143 q q81.1,⟨proofY144 q q81.1,proofY145 q q81.2⟩⟩;right;right;exact ⟨proofY146 q q81.1,⟨proofY147 q q81.1,proofY148 q q81.2⟩⟩)⟩) (abq q gate.crossRear9) (a8A q (by simpa only [q,y0] using prices)) a11 (aar q gate.cross3) z6 z3 z4 a13 a30 y9 y8 w0 H3 w8 p3 (ugj q badL) y1 y3 z1 (ues q kO neg) y2 z2 H6 y4 y5 h6 L7 J9 p0
theorem l4s {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a30:=amC q fine512
 have X5:=urv q r.r2
 have y6:=TZ q b.kJ
 have j5:=ue8 q r.r3
 have y7:=TC q b.kM
 have H5:=Vj q b.p12
 have p1:=ud8 q r.r0
 have p6:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w6:=ueE q r.r6
 have G6:=uk5 q r.r7
 have w8:=um3 q jS
 have p3:=un3 q mn
 have z5:=QY q band.cc
 have y1:=Tq q r.dn
 have L6:=ujr q S0
 have w1:=HA q r.tn
 have h3:=ugu q r.ht
 have y3:=udy q r.un
 have J1:=ujs q r.ixn
 have J4:=ufd q r.ha
 have z1:=RL q band.cap
 have J5:=ufe q r.sn
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have j9:=VB q b.lH
 have z8:=UK q b.p8
 have S8:=ujf q b.mI
 have y4:=QG q band.xx
 have z3:=Ql q b.kU
 have w4:=ug5 q rfl
 have y5:=Ss q b.n0
 have z9:=O2 q b.n1
 have z4:=Ot q b.n3
 have D9:=f9A q prices
 have G0:=hLm q prices
 have h6:=eji q prices
 have G1:=hKU q prices
 have S6:=fsf q prices
 have G3:=hMU q prices
 have J9:=hNe q prices
 have p0:=ee7 q prices
 have X6:=uww q geo.tr.2
 have Q6:=uqG q geo.tr.1
 have S1:=uws q geo.tr.1
 have L8:=cpo q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lJw (z:=q) (⟨⟨J4,J5⟩,⟨Np q b.hz,⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩⟩) (ana q mv.dn mv.tn (w5 mv.dn jR)) (eji q prices) p1 z8 z4 (if2 q prices) (a2r q prices) (ez9 q prices) z5 a30 L8 (Lc q gate.crossFour73) y6 j5 y7 p6 w8 p3 (ahl q mv.dn mv.tn (w5 mv.dn jR)) y1 h3 y3 z1 (uer q kO pos) y2 (EH q pos) y4 z3 y5 z9 J9 p0
  ·exact lJx (z:=q) (⟨⟨Np q b.hz,z4⟩,⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (w5 mv.dn jR)) (NT q gate.nqFour76) (a2r q prices) (ez9 q prices) z5 L8 (Lc q gate.crossFour73) a30 y6 j5 p1 p6 w6 w8 (ahl q mv.dn mv.tn (w5 mv.dn jR)) y1 h3 y3 J4 z1 J5 (ues q kO neg) y2 z2 y4 z3 y5 z9 J9 p0
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lJy (z:=q) a19 y6 y7 y9 y8 w8 p3 (ugb q jR) y1 L6 w1 z1 (uer q kO pos) y2 z8 y4 z3 w4 z9 z4 p0
  ·exact lJz (z:=q) a19 a30 y6 y7 y9 y8 w6 w8 (ugb q jR) y1 L6 w1 J1 z1 (ues q kO neg) y2 z2 y4 z3 w4 z9 z4 p0
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lJA (z:=q) (uoP q b.r1) (du8 q prices) (a2r q prices) (dFh q prices) (f6v q prices) (dEp q prices) a19 a30 X5 y6 y7 H5 y9 y8 w8 p3 y1 L6 w1 y3 (uer q kO pos) y2 (EH q pos) j9 z8 S8 y4 w4 y5 z9 z4 D9 G0 h6 G1 S6 G3 J9 p0 L8 Q6 (utf q b.n0 ⟨ht,jR⟩)
  ·exact lJB (z:=q) (bcr q prices) (du8 q prices) (a2r q prices) (ez7 q prices) (dFh q prices) (f6v q prices) (VJ q b.r0) L6 w4 (dEp q prices) (f5h q prices) a19 a30 y6 y7 H5 y9 y8 w6 G6 w8 p3 z5 y1 w1 y3 J1 (ues q kO neg) y2 z2 S8 y4 z3 y5 z9 z4 D9 G0 h6 G1 S6 G3 J9 p0 L8 S1 X6 (utf q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm z7
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have a17:=aek q z7
   have a30:=amC q fine512
   have y6:=TZ q b.kJ
   have j5:=ue8 q r.r3
   have y7:=TC q b.kM
   have p1:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have w8:=um3 q jS
   have p3:=un3 q mn
   have h9:=uft q boost0
   have y1:=Tq q r.dn
   have L9:=uiY q bound
   have J0:=uid q gm
   have S3:=uiE q gn
   have H0:=ug3 q jn
   have L1:=uge q lm
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z8:=UK q b.p8
   have y4:=QG q band.xx
   have y5:=Ss q b.n0
   have z4:=Ot q b.n3
   have D9:=f9A q prices
   have G0:=hLm q prices
   have S6:=fsf q prices
   have G3:=hMU q prices
   have p0:=ee7 q prices
   have L8:=cpo q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lJC (z:=q) (bOh q band) (az4 q z7) (du8 q prices) (avc q z7) (ap8 q bad8) (anK q z7) (am8 q z7) (auL q z7) (fGi q prices) (fJu q prices) (urv q r.r2) (uz4 q r.r5) (Vj q b.p12) (Sm q b.lG) (ufd q r.ha) (ufe q r.sn) (VB q b.lH) (ujf q b.mI) (acQ q geo.tr.1) (aiR q bad3) (HA q r.tn) (umJ q ln) (af5 q z7) (a2r q prices) (dFh q prices) (f6E q prices) (ez7 q prices) (O2 q b.n1) (f5i q prices) (aiI q bad7) (dEp q prices) (anP q bad4) (ain q bad6) a17 a30 y6 j5 y7 p1 p6 w8 p3 h9 y1 L9 J0 S3 H0 L1 (uer q kO pos) y2 (EH q pos) z8 y4 y5 z4 D9 G0 S6 G3 p0 L8
   ·exact lJD (z:=q) (⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,proofK31H31X0 q jn z7⟩⟩,bOh q band⟩) (az4 q z7) (du8 q prices) (ufd q r.ha) (ufe q r.sn) (avc q z7) (ap8 q bad8) (anK q z7) (am8 q z7) (auL q z7) (fJu q prices) (ilI q prices) (fGi q prices) (aiR q bad3) (HA q r.tn) (umJ q ln) (af5 q z7) (btl q band) (a2r q prices) (dFh q prices) (QY q band.cc) (f6E q prices) (ez7 q prices) (eji q prices) (Ql q b.kU) (O2 q b.n1) (f5i q prices) (aiI q bad7) (f5h q prices) (dEp q prices) (anP q bad4) (ain q bad6) a17 a30 y6 j5 y7 p1 p6 w6 w8 p3 h9 y1 L9 J0 S3 H0 L1 (ues q kO neg) y2 z2 z8 y4 y5 z4 D9 G0 S6 G3 p0 L8
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have a10:=aba q gate.crossFour68
   have a17:=aek q z7
   have a19:=Sx q gate.short41b
   have a30:=amC q fine512
   have y6:=TZ q b.kJ
   have y7:=TC q b.kM
   have p1:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have w8:=um3 q jS
   have p3:=un3 q mn
   have h9:=uft q boost0
   have y1:=Tq q r.dn
   have D8:=ulq q jt
   have y3:=udy q r.un
   have S3:=uiE q gn
   have L1:=uge q lm
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z8:=UK q b.p8
   have y4:=QG q band.xx
   have y5:=Ss q b.n0
   have z4:=Ot q b.n3
   have K4:=lTY q prices
   have S6:=fsf q prices
   have p0:=ee7 q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lJE (z:=q) (ue8 q r.r3) (HA q r.tn) (ufd q r.ha) (RL q band.cap) (ufe q r.sn) (Ql q b.kU) (w2 q fit.range) a10 a17 a19 a30 y6 y7 p1 p6 w6 w8 p3 (ugM q jR) h9 y1 D8 y3 S3 L1 (uer q kO pos) y2 z2 z8 y4 y5 z4 K4 S6 p0
   ·exact lJF (z:=q) (ue8 q r.r3) (HA q r.tn) (ufd q r.ha) (RL q band.cap) (ufe q r.sn) (Ql q b.kU) (w2 q fit.range) a10 a17 a19 a30 y6 y7 p1 p6 w6 w8 p3 (ugM q jR) h9 y1 D8 y3 S3 L1 (ues q kO neg) y2 z2 z8 y4 y5 z4 K4 S6 p0
theorem jUQ {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have h8:=(band.cut64x73 rfl).2
 have H9:=band.triple64x73 rfl
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a65:=aE6 q H9
 have y6:=TZ q b.kJ
 have y7:=TC q b.kM
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w0:=VJ q b.r0
 have S2:=uoP q b.r1
 have H3:=uiz q b.r3
 have p5:=ume q jS
 have j2:=uph q mn
 have j1:=usm q h8
 have z5:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have z6:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z1:=RL q band.cap
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have z8:=UK q b.p8
 have H6:=uhS q b.mI
 have y4:=QG q band.xx
 have z3:=Ql q b.kU
 have w4:=ug5 q rfl
 have p4:=Np q b.hz
 have y5:=Ss q b.n0
 have z9:=O2 q b.n1
 have z4:=Ot q b.n3
 have G7:=eBR q (by simpa only [q,y0] using prices)
 have S9:=eBT q (by simpa only [q,y0] using prices)
 have Q2:=i8M q (by simpa only [q,y0] using prices)
 have G8:=lTg q (by simpa only [q,y0] using prices) rfl
 have K5:=lTZ q (by simpa only [q,y0] using prices) rfl
 have D7:=lT5 q (by simpa only [q,y0] using prices) rfl
 have L3:=hMq q (by simpa only [q,y0] using prices)
 have L2:=hVO q (by simpa only [q,y0] using prices)
 have j3:=dsj q (by simpa only [q,y0] using prices)
 have J2:=fsF q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCM (z:=q) a65 y4 y5 (bl2 q (by simpa only [q,y0] using prices)) y8 (VB q b.lH) p4 (aW3 q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) a19 y6 y7 y9 p5 j2 j1 (ugS q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z8 z3 z4 G7 L3
  ·exact lCN (z:=q) y5 (bl2 q (by simpa only [q,y0] using prices)) p5 j2 j1 p4 j3 (aW3 q (by simpa only [q,y0] using prices)) (aMM q band) (avH q band) a19 a65 y6 y7 y9 y8 w0 (ugS q jR) z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 z4 G7 L3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCO (z:=q) (⟨⟨bNQ q (by simpa only [q,y0] using prices),ca2 q (by simpa only [q,y0] using prices)⟩,⟨bg9 q (by simpa only [q,y0] using prices),fIU q gate.apT⟩⟩) y8 (adB q gate.short63) z5 y4 p4 (HA q le_rfl) (aW3 q (by simpa only [q,y0] using prices)) S9 (auj q band) (avf q band) a9 a65 y6 y7 y9 p5 j2 j1 (uf9 q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z8 w4 y5 z9 K5 D7
  ·exact lCP (z:=q) (⟨⟨bNQ q (by simpa only [q,y0] using prices),ca2 q (by simpa only [q,y0] using prices)⟩,⟨bg9 q (by simpa only [q,y0] using prices),fIU q gate.apT⟩⟩) (adB q gate.short63) p4 (HA q le_rfl) (aW3 q (by simpa only [q,y0] using prices)) S9 (auj q band) (avf q band) a9 a65 y6 y7 y9 y8 w0 (uf9 q jR) z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 w4 y5 z9 K5 D7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCQ (z:=q) (Nb q gate.crossEven73x77) (bg9 q (by simpa only [q,y0] using prices)) (O2 q b.n1) a13 (ahs q jR) y6 y7 y9 p5 j2 j1 y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z8 z3 y5 z4 L2 j3
  ·exact lCR (z:=q) (Nb q gate.crossEven73x77) (bg9 q (by simpa only [q,y0] using prices)) (O2 q b.n1) a13 (ahs q jR) y6 y7 y9 y8 w0 p5 j2 j1 y1 z6 y3 z1 (ues q kO neg) y2 z2 z3 y5 z4 L2 j3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCS (z:=q) (aba q gate.crossFour68) (ca2 q (by simpa only [q,y0] using prices)) (Vj q b.p12) (VB q b.lH) (ujf q b.mI) (bl2 q (by simpa only [q,y0] using prices)) (acQ q geo.tr.1) (aJK q band) (ad7 q gate.cross22) y5 (NT q gate.nqFour76) (bNQ q prices) y8 a19 y4 p4 z4 j3 (aW3 q (by simpa only [q,y0] using prices)) z3 (auj q band) (avf q band) a9 a20 a65 y6 y7 y9 p5 j2 j1 (ugA q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z8 w4 G8 D7 L3
  ·exact lCT (z:=q) (aba q gate.crossFour68) (ca2 q (by simpa only [q,y0] using prices)) (bg9 q (by simpa only [q,y0] using prices)) S9 (bl2 q (by simpa only [q,y0] using prices)) (aIH q band) (ad7 q gate.cross22) y5 (NT q gate.nqFour76) (bNQ q prices) a19 p4 z4 j3 (aW3 q (by simpa only [q,y0] using prices)) p5 j2 j1 (auj q band) (avf q band) a9 a20 a65 y6 y7 y9 y8 w0 (ugA q jR) z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 w4 G8 D7 L3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCV (z:=q) (bl2 q (by simpa only [q,mul_zero,add_zero] using prices)) (bg9 q (by simpa only [q,y0] using prices)) z9 L2 (bNQ q (by simpa only [q,y0] using prices)) (avH q band) (aF7 q band) z5 z3 (aIH q band) (abq q gate.crossRear9) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) y8 y4 (HA q le_rfl) (aW3 q (by simpa only [q,y0] using prices)) a12 a65 (Lc q gate.crossFour73) a13 y6 y7 y9 p5 j2 j1 (ugL q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z8 y5 S9 L3 j3
  ·exact lCW (z:=q) (ume q jS) (usm q h8) (bl2 q (by simpa only [q,mul_zero,add_zero] using prices)) (bg9 q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (abq q gate.crossRear9) z9 L2 (aMM q band) (avH q band) j3 (HA q le_rfl) (aW3 q (by simpa only [q,y0] using prices)) a12 (Lc q gate.crossFour73) a13 a65 y6 y7 y9 y8 w0 (ugL q jR) z5 y1 z6 y3 z1 (ues q kO neg) y2 z2 y4 z3 y5 S9 L3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCX (z:=q) (bg9 q (by simpa only [q,y0] using prices)) z9 (emy q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a13 y6 y7 y9 p5 j2 j1 (ugK q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z8 z3 y5 z4 L2 j3
  ·exact lCY (z:=q) (bg9 q (by simpa only [q,y0] using prices)) z9 (emy q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a13 y6 y7 y9 y8 w0 p5 j2 j1 (ugK q jR) y1 z6 y3 z1 (ues q kO neg) y2 z2 z3 y5 z4 L2 j3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lCZ (z:=q) (ueo q b.p11) (bg9 q (by simpa only [q,y0] using prices)) (UK q b.p8) (bl2 q (by simpa only [q,y0] using prices)) (emy q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (id8 q (by simpa only [q,mul_zero,add_zero] using prices)) a12 (VB q b.lH) (usA q geo.tr.2) (u2A q geo.tr.1) (cwl q gate.crossEven75) a13 y6 y7 y8 p5 j2 j1 (ugJ q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z3 y5 z4 L2 j3
  ·exact lBY (z:=q) (bl2 q (by simpa only [q,mul_zero,add_zero] using prices)) (bg9 q (by simpa only [q,y0] using prices)) a65 (Nb q gate.crossEven73x77) (is8 q (by simpa only [q,y0] using prices)) a12 z5 y4 (cwl q gate.crossEven75) a13 y6 y7 y9 y8 w0 p5 j2 j1 (ugJ q jR) y1 z6 y3 z1 (ues q kO neg) y2 z2 z3 y5 z4 L2 j3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lBZ (z:=q) (ca2 q (by simpa only [q,y0] using prices)) (Ot q b.n3) (adB q gate.short63) z5 y4 (bNQ q (by simpa only [q,y0] using prices)) (bl2 q (by simpa only [q,y0] using prices)) (auK q band) (aF7 q band) w0 (ad7 q gate.cross22) (iAv q (by simpa only [q,y0] using prices)) (Vj q b.p12) (VB q b.lH) (ujf q b.mI) G7 (NT q gate.nqFour76) (acQ q geo.tr.1) y8 a20 p4 j3 (aW3 q (by simpa only [q,y0] using prices)) L3 z3 (auj q band) (avf q band) a9 a10 a19 a65 y6 y7 y9 p5 j2 j1 (ugC q jR) y1 z6 y3 z1 (uer q kO pos) y2 (EH q pos) z8 w4 y5 G8
  ·exact lB0 (z:=q) (ca2 q (by simpa only [q,y0] using prices)) (cOD q (by simpa only [q,y0] using spprices)) (Ot q b.n3) (adB q gate.short63) (VB q b.lH) (fDN q (by simpa only [q,y0] using spprices)) (acQ q geo.tr.1) (afG q geo.tr.2) (aIH q band) (auK q band) (aF7 q band) (bl2 q (by simpa only [q,mul_zero,add_zero] using prices)) (bNQ q prices) j2 G7 (NT q gate.nqFour76) (aJK q band) p5 a20 p4 (aW3 q (by simpa only [q,y0] using prices)) L3 j1 (auj q band) (avf q band) a9 a10 a19 a65 y6 y7 y9 y8 w0 (ugC q jR) z5 y1 z6 y3 (ues q kO neg) y2 z2 y4 z3 w4 y5 G8 j3
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lB1 (z:=q) (aba q gate.crossFour68) (bNQ q prices) (Sx q gate.short41b) a9 (Lc q gate.crossFour73) a65 y9 y8 w0 p5 j2 j1 (ugE q jR) y1 z6 y3 (uer q kO pos) y2 (EH q pos) z2 y5 z9 L2 j3
  ·exact lB2 (z:=q) (aba q gate.crossFour68) (ueo q b.p11) (VJ q b.r0) (bNQ q prices) (Sx q gate.short41b) (Ot q b.n3) a9 (Lc q gate.crossFour73) a65 y8 H3 p5 (ugE q jR) z5 y1 z6 y3 (ues q kO neg) y2 z2 H6 y4 y5 z9 L2 j3 J2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lEu (z:=q) (TZ q b.kJ) (TC q b.kM) (UK q b.p8) (Np q b.hz) (eBR q (by simpa only [q,y0] using prices)) (eBT q (by simpa only [q,y0] using prices)) a10 a19 a65 y9 y8 w0 p5 j2 j1 (ugB q jR) y1 z6 y3 (uer q kO pos) y2 (EH q pos) z2 z4 Q2 L2 j3
  ·exact lEv (z:=q) (VJ q b.r0) (usm q h8) (TM q b.p9) (eBR q (by simpa only [q,y0] using prices)) (eBT q (by simpa only [q,y0] using prices)) a10 a19 a65 y9 y8 S2 H3 p5 (ugB q jR) z5 y1 z6 y3 (ues q kO neg) z2 H6 y4 p4 z4 Q2 L2 j3
 ·by_contra! jR
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have p7:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lB4 (z:=q) (⟨bg9 q (by simpa only [q,y0] using prices),fIU q gate.apT⟩) p4 (amy q w7) (aW3 q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (amY q b.n3 w7) z9 (w3 q p7 b.n3) (f5F q (by simpa only [q,y0] using spprices)) a9 a20 a65 y6 y7 y9 p5 j2 j1 (ajp q b.n3 j8) y1 z6 y3 (uer q kO pos) y2 (EH q pos) z8 w4 y5 S9 D7 j3
  ·exact lB5 (z:=q) Q2 (amy q w7) (amz q p7) (NT q gate.nqFour76) (adB q gate.short63) p4 (aW3 q (by simpa only [q,y0] using prices)) (aIH q band) z9 (f5F q (by simpa only [q,y0] using spprices)) (amY q b.n3 w7) (w3 q p7 b.n3) a9 a20 a65 y6 y7 y9 y8 (ajp q b.n3 j8) z5 y1 z6 y3 (ues q kO neg) y2 z8 y4 z3 w4 y5 S9 D7 j3
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lB6 (z:=q) (abq q gate.crossRear9) (bg9 q (by simpa only [q,y0] using prices)) (Ot q b.n3) a12 a13 a65 y9 y8 w0 p5 j2 j1 (umf q badR) (ugj q badL) y1 z6 y3 (uer q kO pos) y2 (EH q pos) z2 y5 L2 j3
  ·exact lB7 (z:=q) (Sm q b.lG) (abq q gate.crossRear9) (bg9 q (by simpa only [q,y0] using prices)) a12 a13 a65 y9 w0 H3 p5 (umf q badR) (ugj q badL) z5 y1 z6 y3 (ues q kO neg) y2 z2 H6 y4 y5 z4 L2 j3
theorem i90 {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (hHeavy:0<=heavy) (hL81:heavy<=x 5) (w:uiR .p 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have h8:=(band.cut64x73 rfl).2
 have H9:=band.triple64x73 rfl
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a65:=aE6 q H9
 have y6:=TZ q b.kJ
 have j5:=ue8 q r.r3
 have y7:=TC q b.kM
 have p1:=ud8 q r.r0
 have p6:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=Sm q b.lG
 have w6:=ueE q r.r6
 have p5:=ume q jS
 have j2:=uph q mn
 have j1:=usm q h8
 have z5:=QY q band.cc
 have y1:=Tq q r.dn
 have w1:=HA q r.tn
 have h3:=ugu q r.ht
 have y3:=udy q r.un
 have J1:=ujs q r.ixn
 have J4:=ufd q r.ha
 have z1:=RL q band.cap
 have J5:=ufe q r.sn
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have z8:=UK q b.p8
 have y4:=QG q band.xx
 have z3:=Ql q b.kU
 have y5:=Ss q b.n0
 have z9:=O2 q b.n1
 have S5:=fsc q prices
 have K7:=lUK q prices
 have L3:=hMq q prices
 have j3:=dsj q prices
 have J2:=fsF q prices
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lJG (z:=q) (⟨Np q b.hz,⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (w5 mv.dn jR)) (Ot q b.n3) (uz4 q r.r5) y8 (ujf q b.mI) (VB q b.lH) (acQ q geo.tr.1) (afG q geo.tr.2) (auj q band) (avf q band) y7 z5 z8 y4 z3 (aW3 q prices) (NT q gate.nqFour76) (auK q band) J4 J5 (cww q prices) a9 (Lc q gate.crossFour73) a65 y6 j5 p1 p6 w6 p5 j2 j1 (ahl q mv.dn mv.tn (w5 mv.dn jR)) y1 h3 y3 z1 (uer q kO pos) y2 (EH q pos) z2 y5 z9 J2
  ·exact lJH (z:=q) (⟨Np q b.hz,⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (Sm q b.lG) (ana q mv.dn mv.tn (w5 mv.dn jR)) j1 (Ot q b.n3) (aW3 q prices) (aMM q band) (avH q band) z3 (cww q prices) a9 (Lc q gate.crossFour73) a65 y6 j5 p1 p6 w6 p5 (ahl q mv.dn mv.tn (w5 mv.dn jR)) z5 y1 h3 y3 J4 z1 J5 (ues q kO neg) y2 z2 y4 y5 z9 J2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lJI (z:=q) (bl2 q prices) (ugu q r.ht) z5 y4 (Np q b.hz) (aW3 q prices) (Ot q b.n3) (f5j q prices) a19 a65 y6 y7 y9 y8 p5 j2 j1 (ugb q jR) y1 w1 y3 z1 (uer q kO pos) y2 z8 z9 L3 J2
  ·exact lJJ (z:=q) (bl2 q prices) (ugu q r.ht) z3 (Np q b.hz) (aW3 q prices) (VJ q b.r0) (Ot q b.n3) (f5j q prices) a19 a65 y6 y7 y9 y8 w6 p5 (ugb q jR) z5 y1 w1 y3 J1 z1 (ues q kO neg) y2 z2 y4 z9 L3 J2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lJK (z:=q) (⟨⟨bl2 q prices,cOM q prices⟩,proofCredit q b.n0 ⟨ht,jR⟩⟩) (duL q prices) (QY q band.cc) (fEN q prices) (Vj q b.p12) (uoP q b.r1) (VB q b.lH) (bNQ q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using prices)) (acQ q geo.tr.1) (afG q geo.tr.2) (aJK q band) (Ot q b.n3) (Np q b.hz) (aW3 q prices) (auj q band) (avf q band) J2 (cwx q prices) j2 w1 (cww q prices) (dEq q prices) a65 y6 y7 y9 y8 p5 j1 y1 y3 z1 (uer q kO pos) y2 (EH q pos) z8 y4 y5 z9 S5 K7 L3 j3 (utf q b.n0 ⟨ht,jR⟩)
  ·exact lJL (z:=q) (⟨bl2 q prices,proofCredit q b.n0 ⟨ht,jR⟩⟩) (ume q jS) (duL q prices) (bNQ q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using prices)) (ca2 q prices) (bg9 q prices) (cOM q prices) (emX q prices) (fEN q prices) (Ot q b.n3) (fyi q prices) (hVO q prices) (Np q b.hz) (aW3 q prices) (auj q band) (avf q band) (VJ q b.r0) J2 (cwx q prices) w1 (cww q prices) (dEq q prices) a65 y6 y7 y9 y8 w6 z5 y1 y3 J1 z1 (ues q kO neg) y2 z2 y4 z3 y5 z9 S5 K7 L3 j3 (utf q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have z7:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have h8:=(band.cut64x73 rfl).2
   have H9:=band.triple64x73 rfl
   have a17:=aek q z7
   have a65:=aE6 q H9
   have y6:=TZ q b.kJ
   have j5:=ue8 q r.r3
   have y7:=TC q b.kM
   have p1:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have p5:=ume q jS
   have j2:=uph q mn
   have j1:=usm q h8
   have h9:=uft q boost0
   have z5:=QY q band.cc
   have L9:=uiY q bound
   have J0:=uid q gm
   have H0:=ug3 q jn
   have z1:=RL q band.cap
   have K1:=umJ q ln
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z8:=UK q b.p8
   have y4:=QG q band.xx
   have z3:=Ql q b.kU
   have z4:=Ot q b.n3
   have S5:=fsc q prices
   have j3:=dsj q prices
   have J2:=fsF q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lJM (z:=q) (cPx q fail80) (Lc q gate.crossFour73) (fBG q rich80) (ca2 q prices) (cOD q spprices) (fDS q spprices) (bg9 q prices) (cOM q prices) (emX q prices) (bcx q bad4) (az5 q z7) (aHe q z7) (duL q prices) (anK q z7) (am8 q z7) (bl2 q prices) (urv q r.r2) (uz4 q r.r5) (Vj q b.p12) (Sm q b.lG) (ufd q r.ha) (ufe q r.sn) (VB q b.lH) (ujf q b.mI) (aJK q band) (aF7 q band) (acQ q geo.tr.1) z5 (ugu q r.ht) y4 z3 (ap8 q bad8) (az7 q bad11) (aW3 q prices) (auK q band) (af5 q z7) w6 z2 p6 (Tq q r.dn) (Ss q b.n0) (O2 q b.n1) (uge q lm) (dEq q prices) (cwx q prices) (cww q prices) (avH q band) (b1n q band) (aiR q bad3) (ain q bad6) (aiI q bad7) a17 a65 y6 j5 y7 p1 p5 j2 j1 h9 L9 J0 H0 z1 K1 (uer q kO pos) y2 (EH q pos) z8 z4 S5 j3 J2
   ·exact lJN (z:=q) (⟨⟨⟨proofI10500_14906_410000000_9000_1333_42500_1100_0 q badB,proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA⟩,⟨proofI11100_15751_410000000_9400_1629_42500_0_0 q badD,proofK31H31X1 q jn fail80⟩⟩,⟨⟨cPx q fail80,bhF q z7⟩,⟨a2a q z7,⟨payRN92h64P q prices,proofY299 q hL81⟩⟩⟩⟩) (Lc q gate.crossFour73) (fBG q rich80) (ca2 q prices) (bg9 q prices) (cOM q prices) (emX q prices) (bcx q bad4) (bNh q r.hb) (ueo q b.p11) (VJ q b.r0) (unh q r.bn) (fDN q spprices) (cOD q spprices) (igs q spprices) (fDS q spprices) (az5 q z7) (aHe q z7) (ixg q (pay78.1.1.2 rfl rfl neg)) (aJK q band) (duY q band) (fEj q band) (epL q band) (ixh q (pay78.1.1.2 rfl rfl neg)) (ixi q (pay78.1.1.2 rfl rfl neg)) (iGK q band) (ixj q (pay78.1.1.2 rfl rfl neg)) (ugu q r.ht) (Np q b.hz) (fyi q prices) (ap8 q bad8) (az7 q bad11) (aW3 q prices) (ifV q prices) (duL q prices) (anK q z7) (am8 q z7) (aIH q band) (aF7 q band) (bcL q band) (af5 q z7) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (Ss q b.n0) (O2 q b.n1) (dEq q prices) (cwx q prices) (uge q lm) y7 (Tq q r.dn) (cww q prices) (avH q band) (b1n q band) (aiR q bad3) (ain q bad6) (aiI q bad7) a17 a65 y6 j5 p1 p6 w6 h9 z5 L9 J0 H0 z1 K1 (ues q kO neg) y2 z2 z8 y4 z3 z4 S5 j3 J2
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have h8:=(band.cut64x73 rfl).2
   have H9:=band.triple64x73 rfl
   have a10:=aba q gate.crossFour68
   have a65:=aE6 q H9
   have y6:=TZ q b.kJ
   have y7:=TC q b.kM
   have p1:=ud8 q r.r0
   have y9:=ueo q b.p11
   have y8:=Sm q b.lG
   have w6:=ueE q r.r6
   have p5:=ume q jS
   have j2:=uph q mn
   have j1:=usm q h8
   have y1:=Tq q r.dn
   have h3:=ugu q r.ht
   have y3:=udy q r.un
   have H0:=ug3 q jn
   have z1:=RL q band.cap
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z8:=UK q b.p8
   have y5:=Ss q b.n0
   have z4:=Ot q b.n3
   have K2:=lTh q prices
   have S5:=fsc q prices
   have X1:=fyi q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lJO (z:=q) (cOD q spprices) (cOM q prices) (QG q band.xx) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (dsj q prices) (H2 q fit.low) (w2 q fit.range) (cwx q prices) (ulq q jt) (uge q lm) (uiE q gn) (aek q z7) a10 a65 y6 y7 p1 y8 w6 p5 j2 j1 (ugM q jR) y1 h3 y3 H0 z1 (uer q kO pos) y2 z2 z8 y5 z4 K2 S5 X1
   ·exact lJP (z:=q) (cOD q spprices) (QY q band.cc) (cOM q prices) (UK q b.p8) (QG q band.xx) (Ql q b.kU) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (dsj q prices) (H2 q fit.low) (w2 q fit.range) (cwx q prices) (uge q lm) (uiE q gn) (aek q z7) a10 a65 y6 y7 p1 y9 y8 w6 p5 j2 j1 (ugM q jR) y1 h3 y3 H0 z1 (ues q kO neg) y2 z2 y5 z4 K2 S5 X1
end ProximityPrize.SubmissionBinaryLower.ucl
