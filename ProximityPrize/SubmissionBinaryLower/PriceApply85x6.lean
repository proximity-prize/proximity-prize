import ProximityPrize.SubmissionBinaryLower.Pay81
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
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
private theorem w1 (q:iW) (h:q.x1+3*(q.x4+q.x5)<=348200):akG q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem L4 (q:iW) (h:q.x4+q.x5<=20272):aE8 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem w4 (q:iW) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):alM q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:jA) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem mI2 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 16 d->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 16 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 16 d C S74->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 16 d C->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have y1:=aeP.1.1
 norm_num at y1
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have y6:=TZ q b.kJ
 have y8:=TC q b.kM
 have H3:=Vj q b.p12
 have y7:=ueo q b.p11
 have J3:=uwd q b.r2
 have z0:=Sm q b.lG
 have w8:=up9 q jS
 have p7:=uuD q mn
 have z9:=VJ q b.r0
 have L8:=uoP q b.r1
 have h5:=uiz q b.r3
 have Q7:=fnc q b.s
 have w5:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have w0:=HA q (le_refl 0)
 have w2:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w3:=RL q band.cap
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have z6:=UK q b.p8
 have h8:=uhS q b.mI
 have y9:=QG q band.xx
 have H2:=uuE q rfl
 have j5:=ug5 q rfl
 have y5:=Ss q b.n0
 have z7:=O2 q b.n1
 have z1:=Ot q b.n3
 have p0:=dLT q (by simpa only [q,y0] using TF)
 have p1:=dGZ q (by simpa only [q,y0] using TF)
 have H1:=lUo q (by simpa only [q,y0] using TF) rfl (by norm_num [q])
 have Q0:=lUg q (by simpa only [q,y0] using spduo)
 have J6:=lUh q (by simpa only [q,y0] using TF) rfl
 have L5:=lU8 q (by simpa only [q,y0] using TF) rfl (by norm_num [q])
 have h7:=eiK q (by simpa only [q,y0] using TF)
 have J2:=uml q geo.tr.1
 have G2:=uqG q geo.tr.1
 have j7:=uyi q band
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact laF (z:=q) (bXj q (by simpa only [q,y0] using TF)) (alh q band) (aIJ q band) w0 (aUl q (by simpa only [q,y0] using TF)) w5 (Np q b.hz) z9 z2 (dD6 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1w q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1w q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (dED q J75 jf75 (by simpa only [q,y0] using jp75)))) a8 a19 y6 y8 y7 z0 w8 p7 (ujJ q y1 pos) (ugS q jR) y3 w2 y4 w3 y2 z6 y9 j5 y5 z1 p0 p1 H1 J6 h7 j7
  ·exact laG (z:=q) (bXj q (by simpa only [q,y0] using TF)) (ad7 q gate.cross22) (alh q band) (aIJ q band) w0 (aUl q (by simpa only [q,y0] using TF)) w5 (Np q b.hz) H3 L8 J3 h5 J2 (bHn q (by rcases geo.degrees.first with e|e;left;unfold lZ.aQN at e;linarith only[e];right;unfold lZ.aQO at e;linarith only[e])) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (dD6 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1w q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1w q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (dED q J75 jf75 (by simpa only [q,y0] using jp75)))) a8 a19 y6 y8 y7 z0 w8 p7 z9 (ujK q y1 neg) (ugS q jR) y3 w2 y4 w3 y2 z2 y9 j5 y5 z1 p0 p1 H1 J6 h7 j7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbI (z:=q) (bE9 q (by simpa only [q,y0] using TF)) (a8z q (by simpa only [q,y0] using TF)) H3 J3 L8 H2 H1 (aUj q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (alh q band) z6 (aUl q (by simpa only [q,y0] using TF)) (ui6 q rfl) (adB q gate.short63) w5 j7 a9 a20 y6 y8 y7 z0 w8 p7 z9 (ujJ q y1 pos) (uf9 q jR) y3 w0 y4 w3 y2 z2 y9 y5 z7 p0 p1
  ·exact lbJ (z:=q) (a8z q (by simpa only [q,y0] using TF)) H2 H1 (alh q band) p7 (aUl q (by simpa only [q,y0] using TF)) (ui6 q rfl) (adB q gate.short63) j7 a9 a20 y6 y8 y7 z0 w8 z9 (ujK q y1 neg) (uf9 q jR) w5 y3 w0 y4 w3 y2 z2 y9 y5 z7 p0 p1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbK (z:=q) (QY q band.cc) (a8z q (by simpa only [q,y0] using TF)) (aUl q (by simpa only [q,y0] using TF)) w2 H1 (aSq q band) a12 w0 (asv q gate.crossEven75) p1 a13 (ahs q jR) y6 y8 y7 z0 w8 p7 z9 (ujJ q y1 pos) y3 y4 w3 y2 z2 y9 H2 y5 z7 z1 p0 L5 h7
  ·exact lbL (z:=q) (a8z q (by simpa only [q,y0] using TF)) (aUl q (by simpa only [q,y0] using TF)) w2 H1 (aSq q band) a12 w5 w0 (asv q gate.crossEven75) p1 a13 (ahs q jR) y6 y8 y7 z0 w8 p7 z9 (ujK q y1 neg) y3 y4 w3 y2 z2 y9 H2 y5 z7 z1 p0 L5 h7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbM (z:=q) (bXj q (by simpa only [q,y0] using TF)) a20 H3 L8 w0 (Np q b.hz) z1 (aUl q (by simpa only [q,y0] using TF)) (aUj q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (alh q band) a8 a19 y6 y8 y7 z0 w8 p7 z9 (ujJ q y1 pos) (ugA q jR) w5 y3 w2 y4 w3 y2 z2 z6 y9 H2 y5 p0 p1 H1 h7 j7
  ·exact lbN (z:=q) (aba q gate.crossFour68) (bXj q (by simpa only [q,y0] using TF)) (a8z q (by simpa only [q,y0] using TF)) w0 z1 (aUl q (by simpa only [q,y0] using TF)) (ejB q (by simpa only [q,y0] using TF)) (ad7 q gate.cross22) (alh q band) a8 a19 y6 y8 H3 y7 J3 z0 w8 p7 z9 L8 (ujK q y1 neg) (ugA q jR) w5 y3 w2 y4 w3 y2 z2 y9 H2 y5 p0 p1 H1 h7 j7 G2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbO (z:=q) (⟨abq q gate.crossRear9,proofY47 q gate.bhL⟩) (amB q gate.crossEven73) (QY q band.cc) (a8z q (by simpa only [q,y0] using TF)) a9 (Lc q gate.crossFour73) y6 y8 y7 z0 w8 p7 z9 (ujJ q y1 pos) (ugL q jR) y3 w0 y4 w3 y2 z2 y9 y5 z7 p0 p1
  ·exact lbP (z:=q) (⟨abq q gate.crossRear9,proofY47 q gate.bhL⟩) (amB q gate.crossEven73) (a8z q (by simpa only [q,y0] using TF)) a9 (Lc q gate.crossFour73) y6 y8 y7 z0 w8 z9 (ujK q y1 neg) (ugL q jR) w5 y3 w0 y4 w3 y2 z2 y9 y5 z7 p0 p1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbQ (z:=q) (QY q band.cc) (a8z q (by simpa only [q,y0] using TF)) (aUl q (by simpa only [q,y0] using TF)) (Nb q gate.crossEven73x77) (alh q band) w2 H1 (aSq q band) a12 (asv q gate.crossEven75) w0 p1 a13 y6 y8 y7 z0 w8 p7 z9 (ujJ q y1 pos) (ugK q jR) y3 y4 w3 y2 z2 y9 H2 y5 z7 z1 p0 L5 h7
  ·exact lbR (z:=q) (a8z q (by simpa only [q,y0] using TF)) (aUl q (by simpa only [q,y0] using TF)) (Nb q gate.crossEven73x77) (alh q band) w2 H1 (aSq q band) a12 (asv q gate.crossEven75) w5 w0 p1 a13 y6 y8 y7 z0 w8 p7 z9 (ujK q y1 neg) (ugK q jR) y3 y4 w3 y2 z2 y9 H2 y5 z7 z1 p0 L5 h7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbS (z:=q) (QY q band.cc) (a8z q (by simpa only [q,y0] using TF)) (aUl q (by simpa only [q,y0] using TF)) w2 z7 H1 (aSq q band) w0 p1 a12 a13 y6 y8 y7 z0 w8 p7 z9 (ujJ q y1 pos) (ugJ q jR) y3 y4 w3 y2 z2 y9 H2 y5 z1 p0 L5 h7
  ·exact lbT (z:=q) (a8z q (by simpa only [q,y0] using TF)) (aUl q (by simpa only [q,y0] using TF)) w2 z7 H1 (aSq q band) w5 w0 p1 a12 a13 y6 y8 y7 z0 w8 p7 z9 (ujK q y1 neg) (ugJ q jR) y3 y4 w3 y2 z2 y9 H2 y5 z1 p0 L5 h7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbU (z:=q) (⟨payVX812 q (by simpa only [q,y0] using prices),(by rcases band.v812 rfl with q81|q81|q81;left;exact proofY442 q q81;right;left;exact proofY443 q q81;right;right;exact proofY444 q q81)⟩) (bXj q (by simpa only [q,y0] using TF)) (duq q (by simpa only [q,y0] using TF)) (aba q gate.crossFour68) (aLv q band) (b0e q band) w5 (Np q b.hz) (aUj q geo.tr.2) (usA q geo.tr.2) (aYQ q band) (blA q geo.tr.1) (aNn q geo.tr.2) (alh q band) (aIJ q band) w0 (aUl q (by simpa only [q,y0] using TF)) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1w q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1w q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (dED q J75 jf75 (by simpa only [q,y0] using jp75)))) a8 a19 y6 y8 H3 y7 J3 z0 w8 p7 z9 L8 h5 (ujJ q y1 pos) (ugC q jR) y3 w2 y4 w3 y2 z2 z6 y9 j5 y5 z1 p0 p1 H1 J6 h7 j7 J2
  ·exact lbV (z:=q) (⟨⟨h5,payVX812 q (by simpa only [q,y0] using prices)⟩,(by rcases band.v812 rfl with q81|q81|q81;left;exact proofY442 q q81;right;left;exact proofY443 q q81;right;right;exact proofY444 q q81)⟩) (bE9 q (by simpa only [q,y0] using TF)) (bXj q (by simpa only [q,y0] using TF)) (duq q (by simpa only [q,y0] using TF)) (a8z q (by simpa only [q,y0] using TF)) (aba q gate.crossFour68) H2 (aLv q band) (b0e q band) H3 J3 L8 w5 (Np q b.hz) (aUj q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (aYQ q band) (aNn q geo.tr.2) (alh q band) (aIJ q band) w0 (aUl q (by simpa only [q,y0] using TF)) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1w q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1w q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (dED q J75 jf75 (by simpa only [q,y0] using jp75)))) a8 a19 y6 y8 y7 z0 w8 p7 z9 (ujK q y1 neg) (ugC q jR) y3 w2 y4 w3 y2 z2 y9 j5 y5 z1 p0 p1 H1 J6 h7 j7
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbW (z:=q) z1 p1 h7 (aUl q (by simpa only [q,y0] using TF)) a12 a13 y7 z0 w8 p7 z9 (ujJ q y1 pos) (ugE q jR) y3 w0 y4 w3 y2 (EH q pos) z2 y9 H2 y5 p0 H1 L5
  ·exact lbX (z:=q) y7 p7 z9 z1 h7 (aUl q (by simpa only [q,y0] using TF)) a12 a13 z0 w8 h5 (ujK q y1 neg) (ugE q jR) w5 y3 w0 y4 w3 y2 z2 h8 y9 H2 y5 p0 p1 H1 L5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDS (z:=q) (aba q gate.crossFour68) (bE9 q (by simpa only [q,y0] using TF)) (QY q band.cc) (a8z q (by simpa only [q,y0] using TF)) H3 J3 h5 w0 (VB q b.lH) H2 (Np q b.hz) z1 p1 h7 (usA q geo.tr.2) (u2A q geo.tr.1) (aNn q geo.tr.2) (alh q band) z9 y2 z2 (aUl q (by simpa only [q,y0] using TF)) (ejB q (by simpa only [q,y0] using TF)) a8 a19 y6 y8 y7 z0 w8 p7 (ujJ q y1 pos) (ugB q jR) y3 w2 y4 w3 (EH q pos) z6 y9 j5 y5 p0 H1 J6
  ·exact lDT (z:=q) (aba q gate.crossFour68) (bE9 q (by simpa only [q,y0] using TF)) (a8z q (by simpa only [q,y0] using TF)) y6 y8 w5 w0 y2 (Np q b.hz) z1 p1 (aUl q (by simpa only [q,y0] using TF)) h7 (alh q band) H2 (ejB q (by simpa only [q,y0] using TF)) a8 a19 y7 z0 w8 p7 z9 L8 h5 (ujK q y1 neg) (ugB q jR) y3 w2 y4 w3 z2 h8 y9 j5 y5 p0 H1 J6
 ·by_contra! jR
  have h3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lbY (z:=q) (⟨⟨Np q b.hz,fIU q gate.apT⟩,dDg q band⟩) (bE9 q (by simpa only [q,y0] using TF)) (a8z q (by simpa only [q,y0] using TF)) (aba q gate.crossFour68) z1 (b0e q band) H3 J3 z9 L8 z2 (VB q b.lH) H2 H1 (azd q h3) (NT q gate.nqFour76) (ad7 q gate.cross22) (usA q geo.tr.2) (u2A q geo.tr.1) (aNn q geo.tr.2) (alh q band) z0 a19 a8 (ui6 q rfl) (aUl q (by simpa only [q,y0] using TF)) (ajp q b.n3 h3) (Lc q gate.crossFour73) w5 j7 a9 a20 y6 y8 y7 w8 p7 (ujJ q y1 pos) (amY q b.n3 j6) y3 w0 y4 w3 y2 (EH q pos) z6 y9 y5 z7 p0 p1 Q0
  ·exact lbZ (z:=q) (fIU q gate.apT) (bE9 q (by simpa only [q,y0] using TF)) (a8z q (by simpa only [q,y0] using TF)) (eiK q (by simpa only [q,y0] using TF)) (aba q gate.crossFour68) z1 (b0e q band) (azd q h3) (NT q gate.nqFour76) a9 (Np q b.hz) (aYQ q band) (alh q band) (aIJ q band) w8 a19 H2 p1 H1 a8 (ui6 q rfl) (ajp q b.n3 h3) (Lc q gate.crossFour73) z6 j7 a20 y6 y8 y7 z0 p7 z9 (ujK q y1 neg) Q7 (amY q b.n3 j6) w5 y3 w0 y4 w3 y2 z2 y9 y5 z7 p0 Q0
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lb0 (z:=q) (aba q gate.crossFour68) y6 y8 z9 z2 z1 (ui6 q rfl) (aUl q (by simpa only [q,y0] using TF)) z7 a13 j7 a12 y7 z0 w8 p7 (ujJ q y1 pos) (umf q badR) (ugj q badL) y3 w0 y4 w3 y2 (EH q pos) z6 y9 H2 y5 p0 p1 L5
  ·exact lb1 (z:=q) (aba q gate.crossFour68) y6 y8 z1 (ui6 q rfl) (aUl q (by simpa only [q,y0] using TF)) w5 z7 a13 h7 j7 a12 y7 z0 w8 p7 z9 h5 (ujK q y1 neg) (umf q badR) (ugj q badL) y3 w0 y4 w3 y2 z2 h8 y9 H2 y5 p0 p1 L5
theorem l3Y {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 16 d->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 16 d C S74->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 16 d C->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have L6:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=afA q gate.cross15
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a43:=aAf q fit.aoy
 have y6:=TZ q b.kJ
 have y8:=TC q b.kM
 have H3:=Vj q b.p12
 have w7:=ud8 q r.r0
 have p6:=uen q r.r4
 have y7:=ueo q b.p11
 have z0:=Sm q b.lG
 have w8:=up9 q jS
 have p7:=uuD q mn
 have w6:=ueE q r.r6
 have Q6:=uk5 q r.r7
 have w5:=QY q band.cc
 have y3:=Tq q r.dn
 have L0:=ujr q L6
 have w0:=HA q r.tn
 have h4:=ugu q r.ht
 have y4:=udy q r.un
 have H5:=ujs q r.ixn
 have h9:=ufd q r.ha
 have w3:=RL q band.cap
 have H0:=ufe q r.sn
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have z6:=UK q b.p8
 have y9:=QG q band.xx
 have j5:=ug5 q rfl
 have y5:=Ss q b.n0
 have z7:=O2 q b.n1
 have z1:=Ot q b.n3
 have p0:=dLT q TF
 have p1:=dGZ q TF
 have G9:=aUl q TF
 have S2:=hKZ q TF
 have Q1:=ejB q TF
 have h7:=eiK q TF
 have Q9:=uyj q geo.tr.1
 have G4:=lPB q geo.tr.2
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lE2 (z:=q) (aeZ q gate.crossPlus73) (aAe q fit.volume) y6 y8 y7 w5 h9 H0 (alh q band) (Lc q gate.crossFour73) w7 p6 z0 w8 p7 w6 (ujJ q y1 pos) (ahl q mv.dn mv.tn (j2 mv.dn jR)) y3 h4 y4 w3 y2 z2 z6 y9 y5 z7 z1 p0 p1
  ·exact lE3 (z:=q) (aeZ q gate.crossPlus73) (aAe q fit.volume) y6 y8 z6 (alh q band) (Lc q gate.crossFour73) w7 p6 z0 w8 w6 (ujK q y1 neg) (ahl q mv.dn mv.tn (j2 mv.dn jR)) w5 y3 h4 y4 h9 w3 H0 y2 z2 y9 y5 z7 z1 p0 p1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lE4 (z:=q) a8 a19 y6 y8 z0 w8 p7 (ujJ q y1 pos) (ugb q jR) y3 w0 y4 w3 y2 (EH q pos) y9 z7 z1 p0 p1
  ·exact lE5 (z:=q) a8 a19 y6 y8 y7 z0 w8 w6 (ujK q y1 neg) (ugb q jR) w5 y3 L0 y4 H5 w3 y2 z2 y9 j5 z7 z1 p0 p1
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lE6 (z:=q) (bE9 q TF) (bg8 q prices) (a9n q prices) a19 (unh q r.bn) (ui6 q ht) y4 p0 p1 (btr q prices) (NT q gate.nqFour76) (alh q band) a43 y6 y8 y7 z0 w8 p7 (ujJ q y1 pos) y3 L0 w0 w3 y2 z6 y9 j5 y5 z1 G9 S2 Q1 h7 (u18 q ⟨ht,jR⟩)
  ·exact lE7 (z:=q) (bE9 q TF) (ujr q L6) (bg8 q prices) (ug5 q rfl) (a9n q prices) a19 (VJ q b.r0) (unh q r.bn) (ui6 q ht) p0 p1 (btr q prices) (NT q gate.nqFour76) (alh q band) a43 y6 y8 H3 y7 z0 w8 p7 w6 Q6 (ujK q y1 neg) y3 w0 y4 H5 w3 y2 z2 y9 y5 z1 G9 S2 Q1 h7 Q9 G4 (u18 q ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have a8:=afA q gate.cross15
   have a10:=aba q gate.crossFour68
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have y6:=TZ q b.kJ
   have j8:=ue8 q r.r3
   have y8:=TC q b.kM
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have y7:=ueo q b.p11
   have z0:=Sm q b.lG
   have w8:=up9 q jS
   have p7:=uuD q mn
   have w6:=ueE q r.r6
   have J9:=unh q r.bn
   have j9:=uft q boost0
   have y3:=Tq q r.dn
   have L3:=uid q gm
   have y4:=udy q r.un
   have H4:=uiE q gn
   have H5:=ujs q r.ixn
   have H6:=ug3 q jn
   have w3:=RL q band.cap
   have h0:=uge q lm
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z6:=UK q b.p8
   have y9:=QG q band.xx
   have y5:=Ss q b.n0
   have z1:=Ot q b.n3
   have p0:=dLT q TF
   have p1:=dGZ q TF
   have S1:=f9x q TF
   have S2:=hKZ q TF
   have S3:=hLY q TF
   have j7:=uyi q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lE8 (z:=q) (⟨a8P q gate.aq6,payRN13h16G q prices⟩) (bE9 q TF) (ugu q r.ht) (bg8 q prices) (cbd q prices) (O2 q b.n1) (aLv q band) (NT q gate.nqFour76) (ad7 q gate.cross22) (alh q band) (aIJ q band) (w1 q fit.range) (uiE q gn) (aar q gate.cross3) (ara q bad5) (bHv q prices) (btr q prices) (HA q r.tn) (a9n q prices) (by change ((-1)*q.db+q.du)<=0;dsimp only [q];linarith only [bound]) (aGa q bad9) H5 (umJ q ln) (dD6 q band) (aPo q bad2) (dEk q prices) (aLU q bad0) a8 a10 a17 a19 y6 j8 y8 w7 p6 y7 z0 w8 p7 w6 (ujJ q y1 pos) J9 j9 y3 L3 y4 H6 w3 h0 y2 z2 z6 y9 y5 z1 p0 p1 S1 S2 S3 j7
   ·exact lE9 (z:=q) (⟨a8P q gate.aq6,payRN13h16G q prices⟩) (bE9 q TF) (bg8 q prices) (cbd q prices) (O2 q b.n1) (aLv q band) (NT q gate.nqFour76) (ad7 q gate.cross22) (alh q band) (aIJ q band) (VJ q b.r0) (w1 q fit.range) (aar q gate.cross3) (ara q bad5) (bHv q prices) (btr q prices) (HA q r.tn) (a9n q prices) (by change ((-1)*q.db+q.du)<=0;dsimp only [q];linarith only [bound]) (aGa q bad9) j8 (umJ q ln) (dD6 q band) (aPo q bad2) (dEk q prices) (aLU q bad0) a8 a10 a17 a19 y6 y8 w7 p6 y7 z0 w8 p7 w6 (ujK q y1 neg) J9 j9 y3 L3 y4 H4 H5 H6 w3 h0 y2 z2 z6 y9 y5 z1 p0 p1 S1 S2 S3 j7
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have a8:=afA q gate.cross15
   have a10:=aba q gate.crossFour68
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have a43:=aAf q fit.aoy
   have y6:=TZ q b.kJ
   have Q5:=bNh q r.hb
   have y8:=TC q b.kM
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have y7:=ueo q b.p11
   have z0:=Sm q b.lG
   have w8:=up9 q jS
   have p7:=uuD q mn
   have w6:=ueE q r.r6
   have J9:=unh q r.bn
   have j9:=uft q boost0
   have y3:=Tq q r.dn
   have S0:=ulq q jt
   have h4:=ugu q r.ht
   have y4:=udy q r.un
   have H4:=uiE q gn
   have H5:=ujs q r.ixn
   have h9:=ufd q r.ha
   have S8:=umJ q ln
   have h0:=uge q lm
   have H0:=ufe q r.sn
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z6:=UK q b.p8
   have y9:=QG q band.xx
   have y5:=Ss q b.n0
   have z1:=Ot q b.n3
   have p0:=dLT q TF
   have p1:=dGZ q TF
   have S1:=f9x q TF
   have S3:=hLY q TF
   have h7:=eiK q TF
   have j7:=uyi q band
   have G5:=hKx q band
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGb (z:=q) (bXj q TF) (bg8 q prices) (duq q TF) (a9n q prices) (NT q gate.nqFour76) (ue8 q r.r3) (bHv q prices) (RL q band.cap) (w1 q fit.range) (ug3 q jn) a10 a17 a19 a43 y6 y8 w7 p6 y7 z0 w8 p7 w6 (ujJ q y1 pos) (ugM q jR) J9 j9 y3 S0 y4 H4 h9 S8 h0 H0 y2 (EH q pos) z2 z6 y9 y5 z1 p0 p1 S1 S3 h7 j7
   ·exact lGc (z:=q) (bXj q TF) (bg8 q prices) (duq q TF) (NT q gate.nqFour76) (QY q band.cc) (a9n q prices) (ue8 q r.r3) (bHv q prices) j7 (RL q band.cap) z6 (w1 q fit.range) (ug3 q jn) a8 a10 a17 a19 y6 Q5 y8 w7 p6 y7 z0 w8 p7 w6 (ujK q y1 neg) (ugM q jR) J9 j9 y3 S0 h4 y4 H4 H5 h9 S8 h0 H0 y2 z2 y9 y5 z1 p0 p1 S1 S3 h7 G5
theorem mI3 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 2048 d->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 2048 d C S74->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 2048 d C->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine2048:=band.fine2048 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have p5:=aeP.1.2
 norm_num at p5
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a31:=aA1 q fine2048
 have y6:=TZ q b.kJ
 have y8:=TC q b.kM
 have y7:=ueo q b.p11
 have z0:=Sm q b.lG
 have z9:=VJ q b.r0
 have h5:=uiz q b.r3
 have z4:=um5 q jS
 have z5:=unN q mn
 have H9:=ec8 q p5
 have y3:=Tq q (le_refl 0)
 have w0:=HA q (le_refl 0)
 have w2:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have z6:=UK q b.p8
 have h8:=uhS q b.mI
 have y9:=QG q band.xx
 have z3:=Ql q b.kU
 have j5:=ug5 q rfl
 have y5:=Ss q b.n0
 have z7:=O2 q b.n1
 have z1:=Ot q b.n3
 have j1:=cxu q (by simpa only [q,y0] using prices)
 have D0:=hVD q (by simpa only [q,y0] using TF) rfl
 have p4:=cNh q (by simpa only [q,y0] using prices)
 have p2:=cLv q (by simpa only [q,y0] using prices)
 have z8:=uwy q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lb2 (z:=q) y5 (b1B q (by simpa only [q,y0] using TF)) a8 a19 a31 y6 y8 y7 z4 z5 (ugS q jR) H9 (ujR q y1 pos) y3 w0 y4 y2 (EH q pos) z6 y9 z3 j5 z1 D0 z8
  ·exact lb3 (z:=q) z6 y5 (b1B q (by simpa only [q,y0] using TF)) a8 a19 a31 y6 y8 y7 z0 z9 z4 z5 (ugS q jR) H9 (ujS q y1 neg) y3 w0 y4 y2 z2 y9 z3 j5 z1 D0 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqu (z:=q) a20 a31 y6 y8 y7 z4 z5 (uf9 q jR) (ujR q y1 pos) y3 y4 y2 (EH q pos) z6 z3 y5 z7 j1 z8
  ·exact fqv (z:=q) a20 a31 y6 y8 y7 z0 z9 z4 z5 (uf9 q jR) (ujS q y1 neg) y3 y4 y2 z2 z3 y5 z7 j1 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqw (z:=q) a13 a31 (ahs q jR) y6 y8 y7 z4 z5 (ujR q y1 pos) y3 w2 y4 y2 (EH q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact fqx (z:=q) a13 a31 (ahs q jR) y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqy (z:=q) a20 a31 y6 y8 y7 z4 z5 (ugA q jR) (ujR q y1 pos) y3 w0 y4 y2 (EH q pos) z6 z3 y5 j1 z8
  ·exact fqz (z:=q) a18 a20 a31 y6 y8 y7 z0 z9 z4 z5 (ugA q jR) (ujS q y1 neg) y3 w0 y4 y2 z2 z3 y5 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqA (z:=q) (⟨Nb q gate.crossEven73x77,⟨ui6 q ht,aUB q (by simpa only [q,y0] using prices)⟩⟩) (abq q gate.crossRear9) (QG q band.xx) (cNh q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) a13 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugL q jR) y3 y4 y2 (EH q pos) z6 z3 y5 z7 j1 z8
  ·exact fqB (z:=q) (⟨Nb q gate.crossEven73x77,aUB q (by simpa only [q,y0] using prices)⟩) (ui6 q ht) y9 p4 (abq q gate.crossRear9) (Lc q gate.crossFour73) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugL q jR) y3 y4 y2 z2 z3 y5 z7 j1 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqC (z:=q) a13 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugK q jR) y3 w2 y4 y2 (EH q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact fqD (z:=q) (⟨Nb q gate.crossEven73x77,aUB q (by simpa only [q,y0] using prices)⟩) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugK q jR) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqE (z:=q) (⟨Nb q gate.crossEven73x77,aUB q (by simpa only [q,y0] using prices)⟩) a13 a31 y6 y8 y7 z4 z5 (ugJ q jR) (ujR q y1 pos) y3 w2 y4 y2 (EH q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact fqF (z:=q) (aUB q (by simpa only [q,y0] using prices)) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ugJ q jR) (ujS q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lb4 (z:=q) a19 a20 w0 (b1B q (by simpa only [q,y0] using TF)) a9 a10 a31 y6 y8 y7 z4 z5 H9 (ujR q y1 pos) (ugC q jR) y3 w2 y4 y2 (EH q pos) z6 y9 z3 j5 y5 D0 z8
  ·exact lb5 (z:=q) a19 a20 w0 (b1B q (by simpa only [q,y0] using TF)) a9 a10 a31 y6 y8 y7 z0 z4 z5 H9 (ujS q y1 neg) (ugC q jR) y3 w2 y4 y2 z6 y9 z3 j5 y5 D0 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hIS (z:=q) a13 a31 y7 z0 z9 z4 z5 (ujR q y1 pos) (ugE q jR) y3 y4 y2 (EH q pos) z2 y9 z3 y5 z7 p4 p2 z8
  ·exact hIT (z:=q) a13 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugE q jR) y3 y4 y2 z2 h8 y9 z3 y5 z7 p4 p2 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqf (z:=q) a19 a31 y6 y8 y7 z0 z9 z4 z5 (ujR q y1 pos) (ugB q jR) y3 y4 y2 z2 y5 z1 j1 p2 z8
  ·exact fqg (z:=q) a19 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugB q jR) y3 y4 y2 z2 h8 y5 z1 j1 p2 z8
 ·by_contra! jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp1 (z:=q) (amy q j6) (amz q j3) (w4 q j3 b.n3) a18 (cwC q (by simpa only [q,y0] using spduo)) a20 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ajp q b.n3 h3) y3 y4 y2 (EH q pos) z6 z3 y5 z7 j1 z8
  ·exact uAdD (z:=q) (Np q b.hz) (amy q j6) (amz q j3) (NT q gate.nqFour76) (w4 q j3 b.n3) a18 (cwC q (by simpa only [q,y0] using spduo)) a20 a31 y6 y8 y7 z0 z4 z5 (ujS q y1 neg) (ajp q b.n3 h3) y3 y4 y2 z6 z3 y5 z7 j1 z8
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp3 (z:=q) (⟨Nb q gate.crossEven73x77,⟨ui6 q ht,aUB q (by simpa only [q,y0] using prices)⟩⟩) a13 a31 y7 z0 z4 z5 (ujR q y1 pos) (ugj q badL) y3 y4 y2 (EH q pos) z6 y9 z3 y5 z7 p4 p2 z8
  ·exact fp4 (z:=q) (ui6 q ht) a13 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugj q badL) y3 y4 y2 z2 h8 y9 z3 y5 z7 p4 p2 z8
theorem l3Z {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 2048 d->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 2048 d C S74->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 2048 d C->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine2048:=band.fine2048 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have p5:=aeP.1.2
 norm_num at p5
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a31:=aA1 q fine2048
 have y6:=TZ q b.kJ
 have j8:=ue8 q r.r3
 have y8:=TC q b.kM
 have w7:=ud8 q r.r0
 have p6:=uen q r.r4
 have y7:=ueo q b.p11
 have z0:=Sm q b.lG
 have w6:=ueE q r.r6
 have z4:=um5 q jS
 have z5:=unN q mn
 have H9:=ec8 q p5
 have y3:=Tq q r.dn
 have w0:=HA q r.tn
 have h4:=ugu q r.ht
 have y4:=udy q r.un
 have H5:=ujs q r.ixn
 have h9:=ufd q r.ha
 have H0:=ufe q r.sn
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have L9:=VB q b.lH
 have z6:=UK q b.p8
 have y9:=QG q band.xx
 have z3:=Ql q b.kU
 have y5:=Ss q b.n0
 have z7:=O2 q b.n1
 have z1:=Ot q b.n3
 have j1:=cxu q prices
 have S6:=hM6 q TF
 have p2:=cLv q prices
 have z8:=uwy q prices
 have J1:=b99 q prices
 have G1:=fxA q prices
 have J2:=uml q geo.tr.1
 have G3:=usA q geo.tr.2
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqh (z:=q) a10 a19 a31 y6 j8 p6 z4 z5 (ujR q y1 pos) (ahl q mv.dn mv.tn (j2 mv.dn jR)) h4 y4 h9 H0 y2 (EH q pos) z3 y5 z7 z1 p2
  ·exact fqi (z:=q) a10 a19 a31 y6 j8 w7 p6 w6 z4 z5 (ujS q y1 neg) (ahl q mv.dn mv.tn (j2 mv.dn jR)) h4 y4 h9 H0 y2 z2 z3 y5 z7 z1 p2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqj (z:=q) (⟨bXp q prices,⟨y9,eoj q gate.aJN⟩⟩) (aba q gate.crossFour68) (Vj q b.p12) (Sm q b.lG) (ugu q r.ht) (VB q b.lH) (ujf q b.mI) (uqG q geo.tr.1) a19 a31 y6 y8 y7 z4 z5 (ugb q jR) (ujR q y1 pos) y3 w0 y4 y2 (EH q pos) z6 z3 z7 z1 p2
  ·exact hI2 (z:=q) (afA q gate.cross15) (VJ q b.r0) h4 y9 (bXp q prices) a19 a31 y6 y8 y7 z0 w6 z4 z5 (ugb q jR) (ujS q y1 neg) y3 w0 y4 H5 y2 z2 z3 z7 z1 p2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lGd (z:=q) (⟨fOt q prices,b1B q TF⟩) (bXp q prices) (Ot q b.n3) a31 y8 y7 z0 z4 z5 H9 (ujR q y1 pos) y3 w0 y4 y2 (EH q pos) L9 z6 y9 z3 y5 z7 j1 S6 z8 J1 G1 J2 G3 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lGe (z:=q) (fOt q prices) z1 (b1B q TF) a31 y6 y8 y7 z0 z4 z5 H9 (ujS q y1 neg) y3 w0 y4 y2 z6 y9 z3 y5 z7 j1 S6 z8 J1 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine2048:=band.fine2048 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have p5:=aeP.1.2
   norm_num at p5
   have a17:=aek q failB
   have a31:=aA1 q fine2048
   have y6:=TZ q b.kJ
   have j8:=ue8 q r.r3
   have y8:=TC q b.kM
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have z4:=um5 q jS
   have z5:=unN q mn
   have H9:=ec8 q p5
   have j9:=uft q boost0
   have y3:=Tq q r.dn
   have L2:=uiY q bound
   have H4:=uiE q gn
   have H6:=ug3 q jn
   have h0:=uge q lm
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z6:=UK q b.p8
   have y9:=QG q band.xx
   have z3:=Ql q b.kU
   have y5:=Ss q b.n0
   have z7:=O2 q b.n1
   have z1:=Ot q b.n3
   have S6:=hM6 q TF
   have z8:=uwy q prices
   have J1:=b99 q prices
   have G1:=fxA q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGf (z:=q) (⟨urv q r.r2,⟨uz4 q r.r5,proofY185 q (by dsimp only[q];linarith only[pos])⟩⟩) (az4 q failB) (avc q failB) (fOt q prices) (af5 q failB) (b1B q TF) (anP q bad4) (ejD q prices) (uid q gm) (HA q r.tn) (bm5 q band) y8 (Vj q b.p12) (VB q b.lH) y5 z7 (ujf q b.mI) (ain q bad6) (Sm q b.lG) w6 (ufd q r.ha) (ufe q r.sn) z2 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (uml q geo.tr.1) (aiR q bad3) (aiI q bad7) a17 a31 y6 j8 w7 p6 z4 z5 H9 (ujR q y1 pos) j9 y3 L2 H4 H6 h0 y2 z6 y9 z3 z1 S6 z8 J1 G1
   ·exact lGg (z:=q) (⟨⟨⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,⟨proofI11100_15751_410000000_8600_2814_42500_0_0 q badF,proofK29H29X0 q jn failB⟩⟩,⟨⟨proofK31H31X0 q jn failB,umJ q ln⟩,⟨aSR q failB,payRN1h2048aux q TF⟩⟩⟩,fEo q band⟩) z6 (auL q failB) (fOt q prices) (HA q r.tn) (am8 q failB) (af5 q failB) (b1B q TF) (uiE q gn) (ufd q r.ha) (ufe q r.sn) z1 (anP q bad4) (ejD q prices) (uid q gm) (bm5 q band) (ain q bad6) (aiI q bad7) a17 a31 y6 j8 y8 w7 p6 w6 z4 z5 H9 (ujS q y1 neg) j9 y3 L2 H6 h0 y2 z2 y9 z3 y5 z7 S6 z8 J1
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine2048:=band.fine2048 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have p5:=aeP.1.2
   norm_num at p5
   have a10:=aba q gate.crossFour68
   have a17:=aek q failB
   have a31:=aA1 q fine2048
   have y6:=TZ q b.kJ
   have y8:=TC q b.kM
   have w7:=ud8 q r.r0
   have y7:=ueo q b.p11
   have z0:=Sm q b.lG
   have w6:=ueE q r.r6
   have z4:=um5 q jS
   have z5:=unN q mn
   have H9:=ec8 q p5
   have j9:=uft q boost0
   have y3:=Tq q r.dn
   have h4:=ugu q r.ht
   have y4:=udy q r.un
   have H4:=uiE q gn
   have h0:=uge q lm
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z6:=UK q b.p8
   have y9:=QG q band.xx
   have z3:=Ql q b.kU
   have y5:=Ss q b.n0
   have z1:=Ot q b.n3
   have G8:=lSz q TF
   have z8:=uwy q prices
   have J1:=b99 q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGh (z:=q) (bXp q prices) (aUB q prices) (HA q r.tn) (b1B q TF) (ue8 q r.r3) (uen q r.r4) (ufd q r.ha) (ufe q r.sn) (fxA q prices) (L4 q fit.low) (w1 q fit.range) (by change (q.x20+(q.x27+(-1)*q.x8))<=0;dsimp only [q];ring_nf<;>norm_num) (hVD q TF rfl) (ulq q jt) a10 a17 a31 y6 y8 w7 y7 z4 z5 H9 (ujR q y1 pos) (ugM q jR) j9 y3 h4 y4 H4 h0 y2 (EH q pos) z6 y9 z3 y5 z1 G8 z8 J1
   ·exact lGi (z:=q) (ue8 q r.r3) (uen q r.r4) (HA q r.tn) (ufd q r.ha) (ufe q r.sn) (w1 q fit.range) (ulq q jt) a10 a17 a31 y6 y8 w7 z0 w6 z4 z5 H9 (ujS q y1 neg) (ugM q jR) j9 y3 h4 y4 H4 h0 y2 z2 z6 y9 z3 y5 z1 G8 z8 J1
theorem mI4 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 2048 d->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 2048 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 2048 d C S74->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 2048 d C->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine2048:=band.fine2048 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a31:=aA1 q fine2048
 have y6:=TZ q b.kJ
 have y8:=TC q b.kM
 have y7:=ueo q b.p11
 have z0:=Sm q b.lG
 have z9:=VJ q b.r0
 have h5:=uiz q b.r3
 have z4:=um5 q jS
 have z5:=unN q mn
 have y3:=Tq q (le_refl 0)
 have w0:=HA q (le_refl 0)
 have w2:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have z6:=UK q b.p8
 have h8:=uhS q b.mI
 have y9:=QG q band.xx
 have z3:=Ql q b.kU
 have j5:=ug5 q rfl
 have y5:=Ss q b.n0
 have z7:=O2 q b.n1
 have z1:=Ot q b.n3
 have j1:=cxu q (by simpa only [q,y0] using prices)
 have S9:=fx8 q (by simpa only [q,y0] using TF) rfl
 have p4:=cNh q (by simpa only [q,y0] using prices)
 have p2:=cLv q (by simpa only [q,y0] using prices)
 have z8:=uwy q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lu7 (z:=q) (aba q gate.crossFour68) (ui6 q ht) (QG q band.xx) (Ss q b.n0) (aUB q (by simpa only [q,y0] using prices)) (by have h76:=aeP.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (20480+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (20480+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(cUp q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75)),⟨(cUq q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75)),(cUr q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75))⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(cUs q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75)),⟨(cUt q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75)),(cUu q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75))⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(cUv q J75 jf75 (by simpa only [q,y0] using jp75)),⟨(cUw q J75 jf75 (by simpa only [q,y0] using jp75)),(cUx q J75 jf75 (by simpa only [q,y0] using jp75))⟩⟩))) a8 a19 a31 y6 y8 y7 z4 z5 (ugS q jR) (ujR q y1 pos) y3 w0 y4 y2 (EH q pos) z6 z3 j5 z1 S9 z8
  ·exact lu8 (z:=q) (QG q band.xx) (aUB q (by simpa only [q,y0] using prices)) (eix q (by have Q3:=aeP.1.2;norm_num at Q3;exact Q3) neg) w2 (Np q b.hz) (NT q gate.nqFour76) (id7 q TF) (bm5 q band) a8 a19 a31 y6 y8 y7 z0 z9 z4 z5 (ugS q jR) (ujS q y1 neg) y3 w0 y4 y2 z2 z3 j5 z1 S9 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqu (z:=q) a20 a31 y6 y8 y7 z4 z5 (uf9 q jR) (ujR q y1 pos) y3 y4 y2 (EH q pos) z6 z3 y5 z7 j1 z8
  ·exact fqv (z:=q) a20 a31 y6 y8 y7 z0 z9 z4 z5 (uf9 q jR) (ujS q y1 neg) y3 y4 y2 z2 z3 y5 z7 j1 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqw (z:=q) a13 a31 (ahs q jR) y6 y8 y7 z4 z5 (ujR q y1 pos) y3 w2 y4 y2 (EH q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact fqx (z:=q) a13 a31 (ahs q jR) y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqy (z:=q) a20 a31 y6 y8 y7 z4 z5 (ugA q jR) (ujR q y1 pos) y3 w0 y4 y2 (EH q pos) z6 z3 y5 j1 z8
  ·exact fqz (z:=q) a18 a20 a31 y6 y8 y7 z0 z9 z4 z5 (ugA q jR) (ujS q y1 neg) y3 w0 y4 y2 z2 z3 y5 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqA (z:=q) (⟨Nb q gate.crossEven73x77,⟨ui6 q ht,aUB q (by simpa only [q,y0] using prices)⟩⟩) (abq q gate.crossRear9) (QG q band.xx) (cNh q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) a13 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugL q jR) y3 y4 y2 (EH q pos) z6 z3 y5 z7 j1 z8
  ·exact fqB (z:=q) (⟨Nb q gate.crossEven73x77,aUB q (by simpa only [q,y0] using prices)⟩) (ui6 q ht) y9 p4 (abq q gate.crossRear9) (Lc q gate.crossFour73) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugL q jR) y3 y4 y2 z2 z3 y5 z7 j1 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqC (z:=q) a13 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugK q jR) y3 w2 y4 y2 (EH q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact fqD (z:=q) (⟨Nb q gate.crossEven73x77,aUB q (by simpa only [q,y0] using prices)⟩) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugK q jR) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqE (z:=q) (⟨Nb q gate.crossEven73x77,aUB q (by simpa only [q,y0] using prices)⟩) a13 a31 y6 y8 y7 z4 z5 (ugJ q jR) (ujR q y1 pos) y3 w2 y4 y2 (EH q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact fqF (z:=q) (aUB q (by simpa only [q,y0] using prices)) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ugJ q jR) (ujS q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lu9 (z:=q) (Ot q b.n3) (aUB q (by simpa only [q,y0] using prices)) a20 y9 (if7 q (by simpa only [q,y0] using TF)) (afG q geo.tr.2) (ad7 q gate.cross22) (Np q b.hz) (NT q gate.nqFour76) (Vj q b.p12) z0 a31 a8 (ujf q b.mI) (VB q b.lH) (acQ q geo.tr.1) a9 a10 a19 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugC q jR) y3 w2 y4 y2 (EH q pos) z6 z3 j5 y5 S9 z8
  ·exact lva (z:=q) (QG q band.xx) (aUB q (by simpa only [q,y0] using prices)) a20 w0 a31 z6 a8 z1 (by have h76:=aeP.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (20480+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (20480+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(cUp q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75)),⟨(cUq q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75)),(cUr q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75))⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(cUs q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75)),⟨(cUt q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75)),(cUu q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75))⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(cUv q J75 jf75 (by simpa only [q,y0] using jp75)),⟨(cUw q J75 jf75 (by simpa only [q,y0] using jp75)),(cUx q J75 jf75 (by simpa only [q,y0] using jp75))⟩⟩))) a9 a10 a19 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugC q jR) y3 w2 y4 y2 z2 z3 j5 y5 S9 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact hIS (z:=q) a13 a31 y7 z0 z9 z4 z5 (ujR q y1 pos) (ugE q jR) y3 y4 y2 (EH q pos) z2 y9 z3 y5 z7 p4 p2 z8
  ·exact hIT (z:=q) a13 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugE q jR) y3 y4 y2 z2 h8 y9 z3 y5 z7 p4 p2 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqf (z:=q) a19 a31 y6 y8 y7 z0 z9 z4 z5 (ujR q y1 pos) (ugB q jR) y3 y4 y2 z2 y5 z1 j1 p2 z8
  ·exact fqg (z:=q) a19 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugB q jR) y3 y4 y2 z2 h8 y5 z1 j1 p2 z8
 ·by_contra! jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp1 (z:=q) (amy q j6) (amz q j3) (w4 q j3 b.n3) a18 (cwC q (by simpa only [q,y0] using spduo)) a20 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ajp q b.n3 h3) y3 y4 y2 (EH q pos) z6 z3 y5 z7 j1 z8
  ·exact uAdD (z:=q) (Np q b.hz) (amy q j6) (amz q j3) (NT q gate.nqFour76) (w4 q j3 b.n3) a18 (cwC q (by simpa only [q,y0] using spduo)) a20 a31 y6 y8 y7 z0 z4 z5 (ujS q y1 neg) (ajp q b.n3 h3) y3 y4 y2 z6 z3 y5 z7 j1 z8
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp3 (z:=q) (⟨Nb q gate.crossEven73x77,⟨ui6 q ht,aUB q (by simpa only [q,y0] using prices)⟩⟩) a13 a31 y7 z0 z4 z5 (ujR q y1 pos) (ugj q badL) y3 y4 y2 (EH q pos) z6 y9 z3 y5 z7 p4 p2 z8
  ·exact fp4 (z:=q) (ui6 q ht) a13 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugj q badL) y3 y4 y2 z2 h8 y9 z3 y5 z7 p4 p2 z8
theorem l30 {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 2048 d->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 2048 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .psi db (2*dt+du) (back+lI) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .psi 2048 d C S74->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .psi 2048 d C->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine2048:=band.fine2048 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have p5:=aeP.1.2
 norm_num at p5
 have L6:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a31:=aA1 q fine2048
 have Q4:=urv q r.r2
 have y6:=TZ q b.kJ
 have j8:=ue8 q r.r3
 have y8:=TC q b.kM
 have H3:=Vj q b.p12
 have w7:=ud8 q r.r0
 have p6:=uen q r.r4
 have y7:=ueo q b.p11
 have z0:=Sm q b.lG
 have w6:=ueE q r.r6
 have z4:=um5 q jS
 have z5:=unN q mn
 have y3:=Tq q r.dn
 have L0:=ujr q L6
 have w0:=HA q r.tn
 have h4:=ugu q r.ht
 have y4:=udy q r.un
 have H5:=ujs q r.ixn
 have h9:=ufd q r.ha
 have H0:=ufe q r.sn
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have L9:=VB q b.lH
 have z6:=UK q b.p8
 have J5:=ujf q b.mI
 have y9:=QG q band.xx
 have z3:=Ql q b.kU
 have j5:=ug5 q rfl
 have y5:=Ss q b.n0
 have z7:=O2 q b.n1
 have z1:=Ot q b.n3
 have D1:=hL6 q TF
 have S4:=hMr q TF
 have p2:=cLv q prices
 have z8:=uwy q prices
 have J2:=uml q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqh (z:=q) a10 a19 a31 y6 j8 p6 z4 z5 (ujR q y1 pos) (ahl q mv.dn mv.tn (j2 mv.dn jR)) h4 y4 h9 H0 y2 (EH q pos) z3 y5 z7 z1 p2
  ·exact fqi (z:=q) a10 a19 a31 y6 j8 w7 p6 w6 z4 z5 (ujS q y1 neg) (ahl q mv.dn mv.tn (j2 mv.dn jR)) h4 y4 h9 H0 y2 z2 z3 y5 z7 z1 p2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqj (z:=q) (⟨bXp q prices,⟨y9,eoj q gate.aJN⟩⟩) (aba q gate.crossFour68) (Vj q b.p12) (Sm q b.lG) (ugu q r.ht) (VB q b.lH) (ujf q b.mI) (uqG q geo.tr.1) a19 a31 y6 y8 y7 z4 z5 (ugb q jR) (ujR q y1 pos) y3 w0 y4 y2 (EH q pos) z6 z3 z7 z1 p2
  ·exact hI2 (z:=q) (afA q gate.cross15) (VJ q b.r0) h4 y9 (bXp q prices) a19 a31 y6 y8 y7 z0 w6 z4 z5 (ugb q jR) (ujS q y1 neg) y3 w0 y4 H5 y2 z2 z3 z7 z1 p2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lGj (z:=q) (dv2 q TF) (enu q prices) (aUB q prices) (b99 q prices) (dEt q TF) y5 z1 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (cxu q prices) a31 Q4 y8 H3 z0 z4 z5 (fnb q p5 pos) (ujR q y1 pos) y3 L0 w0 y4 y2 (EH q pos) L9 z6 J5 y9 z3 j5 z7 D1 S4 p2 z8 J2 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lGk (z:=q) (dv2 q TF) (enu q prices) (uiz q b.r3) (uhS q b.mI) (u3s q boostT) (cxu q prices) (ejD q prices) (afG q geo.tr.2) (bm5 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(cUp q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(cUq q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(cUr q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(cUs q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(cUt q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(cUu q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(cUv q J75 jf75 jp75),⟨(cUw q J75 jf75 jp75),(cUx q J75 jf75 jp75)⟩⟩))) (VJ q b.r0) (dEt q TF) y5 z1 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a31 y6 y8 y7 z0 w6 z4 z5 (eix q p5 neg) (ujS q y1 neg) y3 L0 w0 y4 H5 y2 z2 y9 z3 j5 z7 D1 S4 p2 z8 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine2048:=band.fine2048 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have p5:=aeP.1.2
   norm_num at p5
   have a17:=aek q failB
   have a31:=aA1 q fine2048
   have y6:=TZ q b.kJ
   have j8:=ue8 q r.r3
   have y8:=TC q b.kM
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have z4:=um5 q jS
   have z5:=unN q mn
   have Q8:=ury q ri
   have j9:=uft q boost0
   have y3:=Tq q r.dn
   have L2:=uiY q bound
   have L3:=uid q gm
   have H6:=ug3 q jn
   have h0:=uge q lm
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z6:=UK q b.p8
   have y9:=QG q band.xx
   have z3:=Ql q b.kU
   have y5:=Ss q b.n0
   have z7:=O2 q b.n1
   have z1:=Ot q b.n3
   have D1:=hL6 q TF
   have D5:=hMp q TF
   have S4:=hMr q TF
   have Q2:=ejD q prices
   have z8:=uwy q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGl (z:=q) (⟨⟨urv q r.r2,uz4 q r.r5⟩,⟨fOt q prices,proofY185 q (by dsimp only[q];linarith only[pos])⟩⟩) (ufd q r.ha) (ufe q r.sn) (aM0 q failB) (avc q failB) (HA q r.tn) z7 (am8 q failB) (auL q failB) (dv2 q TF) (enu q prices) (b99 q prices) (af5 q failB) Q2 (bm5 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(cUp q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(cUq q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(cUr q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(cUs q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(cUt q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(cUu q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(cUv q J75 jf75 jp75),⟨(cUw q J75 jf75 jp75),(cUx q J75 jf75 jp75)⟩⟩))) y8 (Vj q b.p12) (VB q b.lH) (ujf q b.mI) S4 (dEt q TF) (umJ q ln) (anP q bad4) (Sm q b.lG) w6 (VJ q b.r0) z2 (uml q geo.tr.1) (ain q bad6) (aiI q bad7) a17 a31 y6 j8 w7 p6 z4 z5 (fnb q p5 pos) (ujR q y1 pos) Q8 j9 y3 L2 L3 H6 h0 y2 z6 y9 z3 y5 z1 D1 z8
   ·exact lGm (z:=q) (⟨⟨⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,proofI11100_15751_410000000_8600_2814_42500_0_0 q badF⟩,⟨proofK29H29X0 q jn failB,⟨proofK31H31X0 q jn failB,fOt q prices⟩⟩⟩,fEp q band⟩) (ufd q r.ha) (ufe q r.sn) (aUB q prices) (aHf q failB) (aM0 q failB) (am8 q failB) (auL q failB) (dv2 q TF) (af5 q failB) z6 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(cUp q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(cUq q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(cUr q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(cUs q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(cUt q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(cUu q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(cUv q J75 jf75 jp75),⟨(cUw q J75 jf75 jp75),(cUx q J75 jf75 jp75)⟩⟩))) (dEt q TF) (umJ q ln) (ain q bad6) a31 (HA q r.tn) z1 (b99 q prices) (bib q band) (anP q bad4) a17 y6 j8 y8 w7 p6 w6 z4 z5 (eix q p5 neg) (ujS q y1 neg) j9 y3 L2 L3 H6 h0 y2 z2 y9 z3 y5 z7 D5 S4 Q2 z8
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine2048:=band.fine2048 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have p5:=aeP.1.2
   norm_num at p5
   have a10:=aba q gate.crossFour68
   have a17:=aek q failB
   have a31:=aA1 q fine2048
   have y6:=TZ q b.kJ
   have y8:=TC q b.kM
   have w7:=ud8 q r.r0
   have y7:=ueo q b.p11
   have z0:=Sm q b.lG
   have w6:=ueE q r.r6
   have z4:=um5 q jS
   have z5:=unN q mn
   have j9:=uft q boost0
   have y3:=Tq q r.dn
   have h4:=ugu q r.ht
   have y4:=udy q r.un
   have H4:=uiE q gn
   have h0:=uge q lm
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z6:=UK q b.p8
   have z3:=Ql q b.kU
   have y5:=Ss q b.n0
   have z1:=Ot q b.n3
   have G7:=lSx q TF
   have D5:=hMp q TF
   have z8:=uwy q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGn (z:=q) (bXp q prices) (aUB q prices) (ue8 q r.r3) (uen q r.r4) (QG q band.xx) (ug5 q rfl) (w1 q fit.range) (b99 q prices) (fx8 q TF rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.he.1 | done)⟩;norm_num [jA.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (ug3 q jn) a10 a17 a31 y6 y8 w7 y7 z4 z5 (fnb q p5 pos) (ujR q y1 pos) (ugM q jR) j9 y3 h4 y4 H4 h0 y2 (EH q pos) z6 z3 y5 z1 G7 D5 z8
   ·exact lGo (z:=q) (aUB q prices) (ue8 q r.r3) (uen q r.r4) (ufd q r.ha) (ufe q r.sn) (QG q band.xx) (ug5 q rfl) (w1 q fit.range) (b99 q prices) (fx8 q TF rfl) (ug3 q jn) a10 a17 a31 y6 y8 w7 z0 w6 z4 z5 (eix q p5 neg) (ujS q y1 neg) (ugM q jR) j9 y3 h4 y4 H4 h0 y2 z2 z6 z3 y5 z1 G7 D5 z8
theorem mI5 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 2048 d->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 2048 d C S74->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 2048 d C->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :aei x z:=by
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine2048:=band.fine2048 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a18:=adB q gate.short63
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a31:=aA1 q fine2048
 have y6:=TZ q b.kJ
 have y8:=TC q b.kM
 have y7:=ueo q b.p11
 have z0:=Sm q b.lG
 have z9:=VJ q b.r0
 have h5:=uiz q b.r3
 have z4:=um5 q jS
 have z5:=unN q mn
 have y3:=Tq q (le_refl 0)
 have w0:=HA q (le_refl 0)
 have w2:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have z6:=UK q b.p8
 have h8:=uhS q b.mI
 have y9:=QG q band.xx
 have z3:=Ql q b.kU
 have y5:=Ss q b.n0
 have z7:=O2 q b.n1
 have z1:=Ot q b.n3
 have j1:=cxu q (by simpa only [q,y0] using prices)
 have L7:=f9S q (by simpa only [q,y0] using TF)
 have p4:=cNh q (by simpa only [q,y0] using prices)
 have p2:=cLv q (by simpa only [q,y0] using prices)
 have z8:=uwy q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lv6 (z:=q) (bXp q (by simpa only [q,y0] using prices)) (ui6 q ht) (aUB q (by simpa only [q,y0] using prices)) (dv3 q (by simpa only [q,y0] using TF)) y9 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1A q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1A q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (dEN q J75 jf75 (by simpa only [q,y0] using jp75)))) a19 a31 y6 y8 y7 z4 z5 (ugS q jR) (ujR q y1 pos) y3 w0 y4 y2 (EH q pos) z6 z3 z1 L7 z8
  ·exact lv7 (z:=q) (bXp q (by simpa only [q,y0] using prices)) (aUB q (by simpa only [q,y0] using prices)) w2 y5 (cwi q band) (bib q band) y9 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1A q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1A q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (dEN q J75 jf75 (by simpa only [q,y0] using jp75)))) a19 a31 y6 y8 y7 z0 z9 z4 z5 (ugS q jR) (ujS q y1 neg) y3 w0 y4 y2 z2 z3 z1 L7 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqu (z:=q) a20 a31 y6 y8 y7 z4 z5 (uf9 q jR) (ujR q y1 pos) y3 y4 y2 (EH q pos) z6 z3 y5 z7 j1 z8
  ·exact fqv (z:=q) a20 a31 y6 y8 y7 z0 z9 z4 z5 (uf9 q jR) (ujS q y1 neg) y3 y4 y2 z2 z3 y5 z7 j1 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqw (z:=q) a13 a31 (ahs q jR) y6 y8 y7 z4 z5 (ujR q y1 pos) y3 w2 y4 y2 (EH q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact fqx (z:=q) a13 a31 (ahs q jR) y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqy (z:=q) a20 a31 y6 y8 y7 z4 z5 (ugA q jR) (ujR q y1 pos) y3 w0 y4 y2 (EH q pos) z6 z3 y5 j1 z8
  ·exact fqz (z:=q) a18 a20 a31 y6 y8 y7 z0 z9 z4 z5 (ugA q jR) (ujS q y1 neg) y3 w0 y4 y2 z2 z3 y5 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqA (z:=q) (⟨Nb q gate.crossEven73x77,⟨ui6 q ht,aUB q (by simpa only [q,y0] using prices)⟩⟩) (abq q gate.crossRear9) (QG q band.xx) (cNh q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) a13 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugL q jR) y3 y4 y2 (EH q pos) z6 z3 y5 z7 j1 z8
  ·exact fqB (z:=q) (⟨Nb q gate.crossEven73x77,aUB q (by simpa only [q,y0] using prices)⟩) (ui6 q ht) y9 p4 (abq q gate.crossRear9) (Lc q gate.crossFour73) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugL q jR) y3 y4 y2 z2 z3 y5 z7 j1 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqC (z:=q) a13 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugK q jR) y3 w2 y4 y2 (EH q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact fqD (z:=q) (⟨Nb q gate.crossEven73x77,aUB q (by simpa only [q,y0] using prices)⟩) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugK q jR) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqE (z:=q) (⟨Nb q gate.crossEven73x77,aUB q (by simpa only [q,y0] using prices)⟩) a13 a31 y6 y8 y7 z4 z5 (ugJ q jR) (ujR q y1 pos) y3 w2 y4 y2 (EH q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact fqF (z:=q) (aUB q (by simpa only [q,y0] using prices)) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ugJ q jR) (ujS q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lv8 (z:=q) (ui6 q ht) (aUB q (by simpa only [q,y0] using prices)) z1 (bib q band) (afG q geo.tr.2) (afA q gate.cross15) (ad7 q gate.cross22) (Vj q b.p12) z0 (VB q b.lH) (ujf q b.mI) (Np q b.hz) (NT q gate.nqFour76) (acQ q geo.tr.1) y9 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1A q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1A q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (dEN q J75 jf75 (by simpa only [q,y0] using jp75)))) a19 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugC q jR) y3 w0 y4 y2 (EH q pos) z6 z3 y5 L7 z8
  ·exact lv9 (z:=q) (aUB q (by simpa only [q,y0] using prices)) w2 (VB q b.lH) (bXp q (by simpa only [q,y0] using prices)) (Np q b.hz) (NT q gate.nqFour76) z0 h5 h8 y9 z1 z7 (bHn q (by rcases geo.degrees.first with e|e;left;unfold lZ.aQN at e;linarith only[e];right;unfold lZ.aQO at e;linarith only[e])) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (i1O q band) (bm5 q band) (by have h76:=aeP.1.1;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (86016+(4*q.sr+((-21)*q.x15+((-42)*q.x18+84*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (86016+(4*q.sr+((-24)*q.x10+(48*q.x14+(27*q.x15+(48*q.x17+((-90)*q.x18+84*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1A q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨Pr,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (b1A q Pr (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (dEN q J75 jf75 (by simpa only [q,y0] using jp75)))) a19 a31 y6 y8 y7 z9 z4 z5 (ujS q y1 neg) (ugC q jR) y3 w0 y4 y2 z2 z6 z3 y5 L7 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwa (z:=q) (TZ q b.kJ) (TC q b.kM) (aA1 q fine2048) (Ot q b.n3) (aUB q (by simpa only [q,y0] using prices)) a13 y7 z0 z9 z4 z5 (ujR q y1 pos) (ugE q jR) y3 y4 y2 (EH q pos) z2 y9 z3 y5 z7 L7 p4 p2 z8
  ·exact lwb (z:=q) (aA1 q fine2048) (Ot q b.n3) (aUB q (by simpa only [q,y0] using prices)) a13 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugE q jR) y3 y4 y2 z2 h8 y9 z3 y5 z7 L7 p4 p2 z8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqf (z:=q) a19 a31 y6 y8 y7 z0 z9 z4 z5 (ujR q y1 pos) (ugB q jR) y3 y4 y2 z2 y5 z1 j1 p2 z8
  ·exact fqg (z:=q) a19 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugB q jR) y3 y4 y2 z2 h8 y5 z1 j1 p2 z8
 ·by_contra! jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp1 (z:=q) (amy q j6) (amz q j3) (w4 q j3 b.n3) a18 (cwC q (by simpa only [q,y0] using spduo)) a20 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ajp q b.n3 h3) y3 y4 y2 (EH q pos) z6 z3 y5 z7 j1 z8
  ·exact uAdD (z:=q) (Np q b.hz) (amy q j6) (amz q j3) (NT q gate.nqFour76) (w4 q j3 b.n3) a18 (cwC q (by simpa only [q,y0] using spduo)) a20 a31 y6 y8 y7 z0 z4 z5 (ujS q y1 neg) (ajp q b.n3 h3) y3 y4 y2 z6 z3 y5 z7 j1 z8
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fp3 (z:=q) (⟨Nb q gate.crossEven73x77,⟨ui6 q ht,aUB q (by simpa only [q,y0] using prices)⟩⟩) a13 a31 y7 z0 z4 z5 (ujR q y1 pos) (ugj q badL) y3 y4 y2 (EH q pos) z6 y9 z3 y5 z7 p4 p2 z8
  ·exact fp4 (z:=q) (ui6 q ht) a13 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugj q badL) y3 y4 y2 z2 h8 y9 z3 y5 z7 p4 p2 z8
theorem l31 {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 2048 d->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .skip 2048 d C S74->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .skip 2048 d C->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine2048:=band.fine2048 (by decide)
 have y1:=aeP.1.1
 norm_num at y1
 have L6:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a31:=aA1 q fine2048
 have y6:=TZ q b.kJ
 have j8:=ue8 q r.r3
 have y8:=TC q b.kM
 have H3:=Vj q b.p12
 have w7:=ud8 q r.r0
 have p6:=uen q r.r4
 have y7:=ueo q b.p11
 have z0:=Sm q b.lG
 have w6:=ueE q r.r6
 have z4:=um5 q jS
 have z5:=unN q mn
 have y3:=Tq q r.dn
 have L0:=ujr q L6
 have w0:=HA q r.tn
 have h4:=ugu q r.ht
 have y4:=udy q r.un
 have H5:=ujs q r.ixn
 have h9:=ufd q r.ha
 have H0:=ufe q r.sn
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have L9:=VB q b.lH
 have z6:=UK q b.p8
 have J5:=ujf q b.mI
 have y9:=QG q band.xx
 have z3:=Ql q b.kU
 have j5:=ug5 q rfl
 have y5:=Ss q b.n0
 have z7:=O2 q b.n1
 have z1:=Ot q b.n3
 have S5:=hLO q TF
 have p2:=cLv q prices
 have z8:=uwy q prices
 have J0:=fsJ q TF
 have J2:=uml q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqh (z:=q) a10 a19 a31 y6 j8 p6 z4 z5 (ujR q y1 pos) (ahl q mv.dn mv.tn (j2 mv.dn jR)) h4 y4 h9 H0 y2 (EH q pos) z3 y5 z7 z1 p2
  ·exact fqi (z:=q) a10 a19 a31 y6 j8 w7 p6 w6 z4 z5 (ujS q y1 neg) (ahl q mv.dn mv.tn (j2 mv.dn jR)) h4 y4 h9 H0 y2 z2 z3 y5 z7 z1 p2
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact fqj (z:=q) (⟨bXp q prices,⟨y9,eoj q gate.aJN⟩⟩) (aba q gate.crossFour68) (Vj q b.p12) (Sm q b.lG) (ugu q r.ht) (VB q b.lH) (ujf q b.mI) (uqG q geo.tr.1) a19 a31 y6 y8 y7 z4 z5 (ugb q jR) (ujR q y1 pos) y3 w0 y4 y2 (EH q pos) z6 z3 z7 z1 p2
  ·exact lGp (z:=q) (VJ q b.r0) y4 (dv3 q TF) a19 a31 y6 y8 y7 z0 w6 z4 z5 (ugb q jR) (ujS q y1 neg) y3 L0 w0 H5 y2 z2 z3 j5 z7 z1 p2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lGq (z:=q) (dv3 q TF) (aUB q prices) a19 a31 H3 y7 z0 z4 z5 (ujR q y1 pos) y3 L0 w0 y4 y2 (EH q pos) L9 z6 J5 y9 z3 j5 z7 S5 z8 J0 J2 (u18 q ⟨ht,jR⟩)
  ·exact lGr (z:=q) (⟨⟨⟨VJ q b.r0,⟨enu q prices,fOt q prices⟩⟩,⟨⟨L0,j5⟩,⟨y5,aUB q prices⟩⟩⟩,proofCredit q b.n0 ⟨ht,jR⟩⟩) (dv3 q TF) a19 a31 y6 y8 y7 z0 w6 z4 z5 (ujS q y1 neg) y3 w0 y4 H5 y2 z2 y9 z3 z7 S5 z8 J0 (u18 q ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine2048:=band.fine2048 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have a17:=aek q failB
   have a31:=aA1 q fine2048
   have y6:=TZ q b.kJ
   have j8:=ue8 q r.r3
   have y8:=TC q b.kM
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have z4:=um5 q jS
   have z5:=unN q mn
   have j9:=uft q boost0
   have y3:=Tq q r.dn
   have L2:=uiY q bound
   have L3:=uid q gm
   have h9:=ufd q r.ha
   have H6:=ug3 q jn
   have h0:=uge q lm
   have H0:=ufe q r.sn
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have y9:=QG q band.xx
   have z3:=Ql q b.kU
   have z7:=O2 q b.n1
   have S5:=hLO q TF
   have z8:=uwy q prices
   have J0:=fsJ q TF
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGs (z:=q) (⟨anP q bad4,aUB q prices⟩) (Vj q b.p12) (Sm q b.lG) w6 (HA q r.tn) h9 H0 z2 (VB q b.lH) (ujf q b.mI) (anK q failB) (am8 q failB) (acQ q geo.tr.1) w7 (UK q b.p8) (af5 q failB) (ap8 q bad8) (az7 q bad11) (aiR q bad3) (ain q bad6) (aiI q bad7) a17 a31 y6 j8 y8 p6 z4 z5 (ujR q y1 pos) j9 y3 L2 L3 H6 h0 y2 y9 z3 z7 S5 z8 J0
   ·exact lGt (z:=q) (⟨⟨y8,⟨umJ q ln,UK q b.p8⟩⟩,⟨⟨Ss q b.n0,aUB q prices⟩,⟨aM0 q failB,avc q failB⟩⟩⟩) (az5 q failB) (aMZ q failB) (aHe q failB) (af5 q failB) (anP q bad4) (aiI q bad7) a17 a31 y6 j8 w7 p6 w6 z4 z5 (ujS q y1 neg) j9 y3 L2 L3 h9 H6 h0 H0 y2 z2 y9 z3 z7 S5 z8 J0
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have y1:=aeP.1.1
   norm_num at y1
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have a43:=aAf q fit.aoy
   have y6:=TZ q b.kJ
   have y8:=TC q b.kM
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have z0:=Sm q b.lG
   have w6:=ueE q r.r6
   have z4:=um5 q jS
   have z5:=unN q mn
   have j9:=uft q boost0
   have y3:=Tq q r.dn
   have S0:=ulq q jt
   have y4:=udy q r.un
   have H4:=uiE q gn
   have h0:=uge q lm
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z6:=UK q b.p8
   have y9:=QG q band.xx
   have z3:=Ql q b.kU
   have y5:=Ss q b.n0
   have L7:=f9S q TF
   have z8:=uwy q prices
   have J0:=fsJ q TF
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGu (z:=q) (aba q gate.crossFour68) (ueo q b.p11) (ugu q r.ht) (aA1 q fine2048) (Ot q b.n3) (aUB q prices) a17 a19 a43 y6 y8 w7 p6 z4 z5 (ujR q y1 pos) (ugM q jR) j9 y3 S0 y4 H4 h0 y2 (EH q pos) z6 y9 z3 y5 L7 z8 J0
   ·exact lGv (z:=q) (aba q gate.crossFour68) (ugu q r.ht) (aA1 q fine2048) (Ot q b.n3) (aUB q prices) a17 a19 a43 y6 y8 w7 z0 w6 z4 z5 (ujS q y1 neg) (ugM q jR) j9 y3 S0 y4 H4 h0 y2 z2 z6 y9 z3 y5 L7 z8 J0
theorem mI6 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:jA,oU .g 256 d->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (aeP:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 256 d C S74->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 256 d C->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have p5:=aeP.1.2
 norm_num at p5
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a29:=aAd q fine256
 have y6:=TZ q b.kJ
 have y8:=TC q b.kM
 have y7:=ueo q b.p11
 have z0:=Sm q b.lG
 have z9:=VJ q b.r0
 have h5:=uiz q b.r3
 have w9:=um2 q jS
 have j0:=upi q mn
 have p3:=edJ q p5
 have w5:=QY q band.cc
 have y3:=Tq q (le_refl 0)
 have w2:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w3:=RL q band.cap
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have z6:=UK q b.p8
 have h8:=uhS q b.mI
 have y9:=QG q band.xx
 have z3:=Ql q b.kU
 have y5:=Ss q b.n0
 have z7:=O2 q b.n1
 have z1:=Ot q b.n3
 have G6:=f9B q (by simpa only [q,y0] using prices)
 have H7:=hLC q (by simpa only [q,y0] using TF)
 have h6:=fr6 q (by simpa only [q,y0] using TF)
 have H8:=hLD q (by simpa only [q,y0] using TF)
 have D4:=hMn q (by simpa only [q,y0] using TF)
 have L1:=cM7 q (by simpa only [q,y0] using prices)
 have j4:=aCp q (by simpa only [q,y0] using prices)
 have J4:=bgL q (by simpa only [q,y0] using prices)
 have D6:=eev q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwc (z:=q) y5 (HA q le_rfl) a19 a29 y6 y8 y7 z0 w9 j0 p3 (ujL q y1 pos) (ugS q jR) y3 y4 w3 y2 z6 y9 z1 G6 h6 j4
  ·exact lwd (z:=q) z9 z2 y5 (HA q le_rfl) a19 a29 y6 y8 y7 z0 w9 j0 p3 (ujM q y1 neg) (ugS q jR) y3 y4 w3 y2 z6 y9 z1 G6 h6 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwe (z:=q) (bFd q TF) (avF q (by simpa only [q,y0] using prices)) (Np q b.hz) z0 (aUX q (by simpa only [q,y0] using prices)) (HA q le_rfl) (a5O q (by simpa only [q,y0] using TF)) y9 (a2w q (by simpa only [q,y0] using prices)) j4 (adB q gate.short63) a29 (bre q (by simpa only [q,y0] using prices)) (aRf q band) a20 y6 y8 y7 w9 j0 p3 (ujL q y1 pos) (uf9 q jR) y3 w2 y4 y2 (EH q pos) z6 y5 z7 H7 H8
  ·exact lwf (z:=q) (VJ q b.r0) (upi q mn) (bFd q TF) (avF q (by simpa only [q,y0] using prices)) (OS q b.lH) (Np q b.hz) (aUX q (by simpa only [q,y0] using prices)) (HA q le_rfl) (a5O q (by simpa only [q,y0] using TF)) y9 (a2w q (by simpa only [q,y0] using prices)) j4 a29 (bre q (by simpa only [q,y0] using prices)) (aRf q band) a20 y6 y8 y7 z0 w9 p3 (ujM q y1 neg) (uf9 q jR) w5 y3 w2 y4 y2 z6 y5 z7 H7 H8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwh (z:=q) (⟨avF q (by simpa only [q,y0] using prices),bre q (by simpa only [q,y0] using prices)⟩) a29 (Nb q gate.crossEven73x77) (aZg q (by simpa only [q,y0] using prices)) (aar q gate.cross3) z0 w5 (VB q b.lH) (cwV q (by simpa only [q,y0] using TF)) (usA q geo.tr.2) (u2A q geo.tr.1) (aYN q band) z7 (bHu q (by simpa only [q,y0] using TF)) w3 j4 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 (ahs q jR) y6 y8 y7 w9 j0 p3 (ujL q y1 pos) y3 w2 y4 y2 (EH q pos) z6 y9 z3 y5 z1 h6 L1
  ·exact lwi (z:=q) (⟨bFd q (by simpa only [q,y0] using TF),avF q (by simpa only [q,y0] using prices)⟩) w5 (aZg q (by simpa only [q,y0] using prices)) a29 (HA q (le_refl 0)) (aRf q band) (Nb q gate.crossEven73x77) z7 (cwV q (by simpa only [q,y0] using TF)) (bHu q (by simpa only [q,y0] using TF)) w3 j4 a13 (ahs q jR) y6 y8 y7 z0 z9 w9 j0 p3 (ujM q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 h6 L1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwj (z:=q) (⟨⟨uwd q b.r2,uoP q b.r1⟩,⟨bg5 q (by simpa only [q,y0] using TF),avF q (by simpa only [q,y0] using prices)⟩⟩) (aeZ q gate.crossPlus73) (Vj q b.p12) (ujf q b.mI) z7 (bFd q (by simpa only [q,y0] using TF)) (afG q geo.tr.2) (ad7 q gate.cross22) z9 z2 (Np q b.hz) (aUX q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (aRf q band) (adB q gate.short63) a29 z0 w5 (VB q b.lH) (a2w q (by simpa only [q,y0] using prices)) (aNp q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) (aYN q band) (a5O q (by simpa only [q,y0] using TF)) y5 (HA q le_rfl) a20 y6 y8 y7 w9 j0 p3 (ujL q y1 pos) (ugA q jR) y3 w2 y4 w3 y2 (EH q pos) z6 y9 H7 h6 H8 j4
  ·exact lwk (z:=q) (⟨bg5 q (by simpa only [q,y0] using TF),avF q (by simpa only [q,y0] using prices)⟩) z7 (bFd q (by simpa only [q,y0] using TF)) (ad7 q gate.cross22) (Np q b.hz) (NT q gate.nqFour76) (aRf q band) (adB q gate.short63) a29 z9 w5 z2 (aUX q (by simpa only [q,y0] using prices)) (a2w q (by simpa only [q,y0] using prices)) (aNp q (by simpa only [q,y0] using prices)) (aYP q band) (aYN q band) (a5O q (by simpa only [q,y0] using TF)) j0 (HA q le_rfl) a20 y6 y8 y7 z0 w9 p3 (ujM q y1 neg) (ugA q jR) y3 w2 y4 w3 y2 z6 y9 y5 H7 h6 H8 j4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwl (z:=q) (aSC q (by simpa only [q,y0] using prices)) (bg5 q (by simpa only [q,y0] using TF)) (a8w q (by simpa only [q,y0] using prices)) (avF q (by simpa only [q,y0] using prices)) (Ql q b.kU) (NT q gate.nqFour76) L1 (abq q gate.crossRear9) a29 w5 (HA q (le_refl 0)) (aUX q (by simpa only [q,y0] using prices)) (a2w q (by simpa only [q,y0] using prices)) (bre q (by simpa only [q,y0] using prices)) (aNp q (by simpa only [q,y0] using prices)) (aYP q band) (aYN q band) (cwU q (by simpa only [q,y0] using TF)) (a5O q (by simpa only [q,y0] using TF)) (aar q gate.cross3) (uoP q b.r1) w3 z2 h8 j4 (Lc q gate.crossFour73) a13 y6 y8 y7 z0 w9 j0 p3 (ujL q y1 pos) (ugL q jR) y3 w2 y4 y2 z6 y9 y5 H7 h6 H8
  ·exact lwm (z:=q) (VJ q b.r0) (aSC q (by simpa only [q,y0] using prices)) (bg5 q (by simpa only [q,y0] using TF)) (a8w q (by simpa only [q,y0] using prices)) (avF q (by simpa only [q,y0] using prices)) (Ql q b.kU) (NT q gate.nqFour76) L1 (abq q gate.crossRear9) a29 j0 (HA q (le_refl 0)) (aUX q (by simpa only [q,y0] using prices)) (a2w q (by simpa only [q,y0] using prices)) (bre q (by simpa only [q,y0] using prices)) (aNp q (by simpa only [q,y0] using prices)) (aYP q band) (aYN q band) (cwU q (by simpa only [q,y0] using TF)) (a5O q (by simpa only [q,y0] using TF)) (aar q gate.cross3) (uoP q b.r1) w3 z2 h8 j4 (Lc q gate.crossFour73) a13 y6 y8 y7 z0 w9 p3 (ujM q y1 neg) (ugL q jR) w5 y3 w2 y4 y2 z6 y9 y5 H7 h6 H8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwn (z:=q) (Vj q b.p12) (VJ q b.r0) (uoP q b.r1) (ca8 q (by simpa only [q,y0] using prices)) (avF q (by simpa only [q,y0] using prices)) (OS q b.lH) (aZg q (by simpa only [q,y0] using prices)) a29 z0 w5 (HA q (le_refl 0)) (VB q b.lH) z7 (Nb q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (bWA q band) (aYN q band) w3 j4 (cwU q (by simpa only [q,y0] using TF)) (cwV q (by simpa only [q,y0] using TF)) (bHu q (by simpa only [q,y0] using TF)) (asv q gate.crossEven75) (aar q gate.cross3) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 y6 y8 y7 w9 j0 p3 (ujL q y1 pos) (ugK q jR) y3 w2 y4 y2 (EH q pos) z6 y9 z3 y5 z1 h6 L1
  ·exact lwo (z:=q) (Vj q b.p12) (uoP q b.r1) (uiz q b.r3) (ca8 q (by simpa only [q,y0] using prices)) (avF q (by simpa only [q,y0] using prices)) (aZg q (by simpa only [q,y0] using prices)) a29 w5 (HA q (le_refl 0)) (VB q b.lH) z7 (aUX q (by simpa only [q,y0] using prices)) (a2w q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (aUj q geo.tr.2) (u2A q geo.tr.1) (bWA q band) (aYP q band) (blA q geo.tr.1) (aYN q band) (aZw q gate.crossEven75x77) w3 j4 (cwU q (by simpa only [q,y0] using TF)) (cwV q (by simpa only [q,y0] using TF)) (bHu q (by simpa only [q,y0] using TF)) (asv q gate.crossEven75) (aar q gate.cross3) a13 y6 y8 y7 z0 z9 w9 j0 p3 (ujM q y1 neg) (ugK q jR) y3 w2 y4 y2 z2 y9 z3 y5 z1 h6 L1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwp (z:=q) (bFd q TF) (avF q (by simpa only [q,y0] using prices)) (OS q b.lH) (cwU q (by simpa only [q,y0] using TF)) (aZg q (by simpa only [q,y0] using prices)) (Vj q b.p12) z0 z9 w5 (VB q b.lH) (ujf q b.mI) z7 (a5O q (by simpa only [q,y0] using TF)) (cwV q (by simpa only [q,y0] using TF)) (aRf q band) (a9g q band) (acQ q geo.tr.1) (Nb q gate.crossEven73x77) a29 (bHu q (by simpa only [q,y0] using TF)) (aar q gate.cross3) w3 j4 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 y6 y8 y7 w9 j0 p3 (ujL q y1 pos) (ugJ q jR) y3 w2 y4 y2 (EH q pos) z6 y9 z3 y5 z1 h6 L1
  ·exact lwq (z:=q) (bFd q TF) (avF q (by simpa only [q,y0] using prices)) (cwU q (by simpa only [q,y0] using TF)) (Nb q gate.crossEven73x77) (aZg q (by simpa only [q,y0] using prices)) z7 (a5O q (by simpa only [q,y0] using TF)) (cwV q (by simpa only [q,y0] using TF)) (aYP q band) (aYN q band) a29 w5 (bHu q (by simpa only [q,y0] using TF)) (aar q gate.cross3) w3 j4 a13 y6 y8 y7 z0 z9 w9 j0 p3 (ujM q y1 neg) (ugJ q jR) y3 w2 y4 y2 z2 y9 z3 y5 z1 h6 L1
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lws (z:=q) (⟨cbG q gate.aBO,payVZ8123 q (by simpa only [q,y0] using prices)⟩) (bg5 q (by simpa only [q,y0] using TF)) (a8w q (by simpa only [q,y0] using prices)) (avF q (by simpa only [q,y0] using prices)) (aeZ q gate.crossPlus73) (bsc q band) (aSC q (by simpa only [q,y0] using prices)) (a9g q band) a19 z9 z2 z1 (bFd q TF) (Np q b.hz) (NT q gate.nqFour76) z0 a29 (VB q b.lH) (a5O q (by simpa only [q,y0] using TF)) (aNp q (by simpa only [q,y0] using prices)) (aUX q (by simpa only [q,y0] using prices)) w5 (a2w q (by simpa only [q,y0] using prices)) (Vj q b.p12) (uoP q b.r1) (ujf q b.mI) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (acQ q geo.tr.1) (afG q geo.tr.2) (aRf q band) (cdZ q band) w3 j4 (HA q le_rfl) a20 y6 y8 y7 w9 j0 p3 (ujL q y1 pos) (ugC q jR) y3 w2 y4 y2 (EH q pos) z6 y9 y5 H7 h6 H8
  ·exact lwt (z:=q) (⟨cbG q gate.aBO,payVZ8123 q (by simpa only [q,y0] using prices)⟩) (bg5 q (by simpa only [q,y0] using TF)) (a8w q (by simpa only [q,y0] using prices)) (avF q (by simpa only [q,y0] using prices)) (bFf q band) (aSC q (by simpa only [q,y0] using prices)) (a9g q band) z1 (bFd q TF) a19 (ad7 q gate.cross22) (cwp q band) (bic q band) (Np q b.hz) (a2w q (by simpa only [q,y0] using prices)) (aNp q (by simpa only [q,y0] using prices)) (a5O q (by simpa only [q,y0] using TF)) (NT q gate.nqFour76) (aUX q (by simpa only [q,y0] using prices)) (f6p q (by simpa only [q,y0] using TF)) a29 (aRf q band) z9 j0 w3 z2 j4 (HA q le_rfl) a20 y6 y8 y7 z0 w9 p3 (ujM q y1 neg) (ugC q jR) w5 y3 w2 y4 y2 z6 y9 y5 H7 h6 H8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwu (z:=q) (abq q gate.crossRear9) (bg5 q (by simpa only [q,y0] using TF)) (ca4 q (by simpa only [q,y0] using TF)) (avF q (by simpa only [q,y0] using prices)) L1 (bHu q (by simpa only [q,y0] using TF)) H8 (cwy q (by simpa only [q,y0] using TF)) a13 a29 y7 z0 z9 w9 j0 p3 (ujL q y1 pos) (ugE q jR) y3 y4 y2 (EH q pos) z2 y9 y5 z1 H7 h6 j4 J4
  ·exact lwv (z:=q) (abq q gate.crossRear9) (bFd q TF) (avF q (by simpa only [q,y0] using prices)) (RL q band.cap) (O2 q b.n1) L1 (bHu q (by simpa only [q,y0] using TF)) H8 (cwy q (by simpa only [q,y0] using TF)) a13 a29 y7 z0 z9 h5 w9 j0 p3 (ujM q y1 neg) (ugE q jR) y3 y4 y2 z2 h8 y9 y5 z1 H7 h6 j4 J4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDV (z:=q) (aSC q (by simpa only [q,y0] using prices)) (ca4 q (by simpa only [q,y0] using TF)) (Np q b.hz) (cM7 q (by simpa only [q,y0] using prices)) y6 y8 z1 a19 a29 y7 z0 z9 w9 j0 p3 (ujL q y1 pos) (ugB q jR) y3 y4 y2 (EH q pos) z2 y9 y5 D4 j4 J4 D6
  ·exact lDW (z:=q) (bg5 q (by simpa only [q,y0] using TF)) (ca4 q (by simpa only [q,y0] using TF)) (Np q b.hz) (cM7 q (by simpa only [q,y0] using prices)) z1 a19 a29 y7 z0 z9 h5 w9 j0 p3 (ujM q y1 neg) (ugB q jR) y3 y4 y2 z2 h8 y9 y5 D4 j4 J4 D6
 ·by_contra! jR
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have j3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have h3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lww (z:=q) (Sx q gate.short41b) (bg5 q (by simpa only [q,y0] using TF)) (avF q (by simpa only [q,y0] using prices)) w5 (Np q b.hz) D6 (amy q j6) (amz q j3) (NT q gate.nqFour76) z0 (adB q gate.short63) a29 y9 (aeZ q gate.crossPlus73) (w4 q j3 b.n3) (HA q le_rfl) (cwy q (by simpa only [q,y0] using TF)) (cwD q (by simpa only [q,y0] using spduo)) a20 y6 y8 y7 w9 j0 p3 (ujL q y1 pos) (ajp q b.n3 h3) y3 w2 y4 y2 (EH q pos) z6 y5 z7 H7 H8
  ·exact lwx (z:=q) (Sx q gate.short41b) (bg5 q (by simpa only [q,y0] using TF)) (avF q (by simpa only [q,y0] using prices)) (Np q b.hz) D6 (amy q j6) (amz q j3) (NT q gate.nqFour76) (adB q gate.short63) a29 y9 (aeZ q gate.crossPlus73) (w4 q j3 b.n3) (HA q le_rfl) (cwy q (by simpa only [q,y0] using TF)) (cwD q (by simpa only [q,y0] using spduo)) a20 y6 y8 y7 z0 w9 p3 (ujM q y1 neg) (ajp q b.n3 h3) w5 y3 w2 y4 y2 z6 y5 z7 H7 H8
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lwy (z:=q) (abq q gate.crossRear9) (bg5 q (by simpa only [q,y0] using TF)) (ca4 q (by simpa only [q,y0] using TF)) (avF q (by simpa only [q,y0] using prices)) y6 y8 L1 (bre q (by simpa only [q,y0] using prices)) (a5O q (by simpa only [q,y0] using TF)) (bHu q (by simpa only [q,y0] using TF)) w3 z6 a13 a29 y7 z0 z9 w9 j0 p3 (ujL q y1 pos) (ugj q badL) y3 w2 y4 y2 (EH q pos) z2 y9 y5 z1 H7 h6 j4
  ·exact lwz (z:=q) (Lc q gate.crossFour73) (abq q gate.crossRear9) (bg5 q (by simpa only [q,y0] using TF)) (ca4 q (by simpa only [q,y0] using TF)) (avF q (by simpa only [q,y0] using prices)) L1 (bre q (by simpa only [q,y0] using prices)) (a5O q (by simpa only [q,y0] using TF)) (bHu q (by simpa only [q,y0] using TF)) w3 a13 a29 y7 z0 z9 h5 w9 j0 p3 (ujM q y1 neg) (ugj q badL) y3 w2 y4 y2 z2 h8 y9 y5 z1 H7 h6 j4
theorem l32 {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 (joint cr xr sr mix:ℚ) (band:LN 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 {heavy:ℚ} (hHeavy:0<=heavy) (prices:(∀ d:jA,oU .g 256 d->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rich80:(∀ (d:jA) (c79:ℤ),aSr .g 256 d c79->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+c79*heavy))
 (aeP:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:jA) (C S74:ℤ),uiA .aux 256 d C S74->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (TF:∀ (d:jA) (C:ℤ),LF .aux 256 d C->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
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
 have p5:=aeP.1.2
 norm_num at p5
 have L6:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a29:=aAd q fine256
 have y6:=TZ q b.kJ
 have j8:=ue8 q r.r3
 have y8:=TC q b.kM
 have H3:=Vj q b.p12
 have w7:=ud8 q r.r0
 have p6:=uen q r.r4
 have y7:=ueo q b.p11
 have z0:=Sm q b.lG
 have w6:=ueE q r.r6
 have w9:=um2 q jS
 have j0:=upi q mn
 have p3:=edJ q p5
 have w5:=QY q band.cc
 have y3:=Tq q r.dn
 have L0:=ujr q L6
 have w0:=HA q r.tn
 have h4:=ugu q r.ht
 have y4:=udy q r.un
 have H5:=ujs q r.ixn
 have h9:=ufd q r.ha
 have w3:=RL q band.cap
 have H0:=ufe q r.sn
 have y2:=TM q b.p9
 have z2:=OS q b.lH
 have L9:=VB q b.lH
 have z6:=UK q b.p8
 have J5:=ujf q b.mI
 have y9:=QG q band.xx
 have z3:=Ql q b.kU
 have j5:=ug5 q rfl
 have y5:=Ss q b.n0
 have z7:=O2 q b.n1
 have z1:=Ot q b.n3
 have H7:=hLC q TF
 have h6:=fr6 q TF
 have H8:=hLD q TF
 have D8:=hK1 q TF
 have D2:=hL9 q TF
 have D3:=hMa q TF
 have D9:=hMu q TF
 have j4:=aCp q prices
 have G0:=hM1 q TF
 have J4:=bgL q prices
 have S7:=ejs q TF
 have J7:=aJA q band
 have K0:=cM6 q geo.tr.2
 have J8:=fx5 q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lGw (z:=q) (⟨⟨bg5 q TF,a8w q prices⟩,⟨Np q b.hz,⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩⟩) (uz4 q r.r5) (Vj q b.p12) (Sm q b.lG) (ana q mv.dn mv.tn (j2 mv.dn jR)) (ca4 q TF) (VB q b.lH) (UK q b.p8) (ujf q b.mI) (uqG q geo.tr.1) (Lc q gate.crossFour73) y9 (a2w q prices) (aUX q prices) p3 (a5O q TF) J7 a10 a19 a29 y6 j8 p6 w9 j0 (ujL q y1 pos) (ahl q mv.dn mv.tn (j2 mv.dn jR)) h4 y4 h9 w3 H0 y2 (EH q pos) y5 z7 z1 J4
  ·exact lGx (z:=q) (⟨⟨bg5 q TF,a8w q prices⟩,⟨Np q b.hz,⟨a8P q gate.aq6,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩⟩) (Sm q b.lG) (ana q mv.dn mv.tn (j2 mv.dn jR)) (ca4 q TF) (Ql q b.kU) (cpV q band) (u2A q geo.tr.1) (Lc q gate.crossFour73) y9 (a2w q prices) (aUX q prices) p3 (a5O q TF) J7 a10 a19 a29 y6 j8 w7 p6 w6 w9 j0 (ujM q y1 neg) (ahl q mv.dn mv.tn (j2 mv.dn jR)) h4 y4 h9 w3 H0 y2 z2 y5 z7 z1 J4
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lGy (z:=q) a19 y6 y8 y7 z0 w9 j0 (ujL q y1 pos) (ugb q jR) y3 L0 w0 w3 y2 z6 y9 j5 z7 z1 j4
  ·exact lGz (z:=q) a19 y6 y8 y7 z0 w6 w9 j0 (ujM q y1 neg) (ugb q jR) y3 w0 y4 H5 w3 y2 z2 y9 z7 z1 j4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lGA (z:=q) (⟨a8y q prices,bre q prices⟩) (VJ q b.r0) (uoP q b.r1) z2 (dEu q TF) (a5O q TF) J8 H3 L9 J5 (urv q mv.Ov.ldeg) (aUX q prices) (ejr q prices) J8 a19 a29 y6 y8 y7 z0 w9 j0 p3 (ujL q y1 pos) w5 y3 L0 w0 y4 w3 y2 (EH q pos) z6 y9 z3 j5 y5 z7 z1 H7 h6 H8 D8 D2 D9 j4 G0 S7 J7 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact lGB (z:=q) (a8y q prices) (aNp q prices) (bFd q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using TF)) (uoP q b.r1) (a5O q TF) (VJ q b.r0) J7 (cdZ q band) z1 (bre q prices) (dEu q TF) (cwy q TF) H7 a19 a29 y6 y8 H3 y7 z0 w9 j0 p3 (ujM q y1 neg) w5 y3 L0 w0 y4 w3 y2 (u6I q neg) z2 L9 z6 J5 y9 z3 j5 y5 z7 H8 D2 D3 j4 S7 J8 K0 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have failB:-346642028000+1100000*x 1+20000*(back+lI)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,bY5 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine256:=band.fine256 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have p5:=aeP.1.2
   norm_num at p5
   have a17:=aek q failB
   have a29:=aAd q fine256
   have y6:=TZ q b.kJ
   have j8:=ue8 q r.r3
   have y8:=TC q b.kM
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have w9:=um2 q jS
   have p3:=edJ q p5
   have j9:=uft q boost0
   have w5:=QY q band.cc
   have y3:=Tq q r.dn
   have L2:=uiY q bound
   have L3:=uid q gm
   have H4:=uiE q gn
   have H6:=ug3 q jn
   have S8:=umJ q ln
   have h0:=uge q lm
   have y2:=TM q b.p9
   have z6:=UK q b.p8
   have y9:=QG q band.xx
   have z3:=Ql q b.kU
   have y5:=Ss q b.n0
   have z7:=O2 q b.n1
   have z1:=Ot q b.n3
   have D8:=hK1 q TF
   have D2:=hL9 q TF
   have D3:=hMa q TF
   have D4:=hMn q TF
   have D9:=hMu q TF
   have G0:=hM1 q TF
   have D7:=hNm q TF
   have S7:=ejs q TF
   have J7:=aJA q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGC (z:=q) (⟨⟨urv q r.r2,Sm q b.lG⟩,⟨duU q prices,⟨aMZ q failB,proofY185 q (by dsimp only[q];linarith only[pos])⟩⟩⟩) (uz4 q r.r5) (az4 q failB) (bg5 q TF) (a8y q prices) (avc q failB) (HA q r.tn) (af5 q failB) (ap8 q bad8) (a5O q TF) (fx5 q geo.tr.1) (Vj q b.p12) (VB q b.lH) (ujf q b.mI) (a2w q prices) (dEu q TF) (ueE q r.r6) (upi q (by have v75:=band.mn;norm_num at v75;exact v75)) (OS q b.lH) (by change (232783872+((-208)*q.x10+((-228)*q.x14+((-253)*q.x15+((-380)*q.x17+(132*q.x18+((-6)*q.x19+((-1040)*q.x4+((-1040)*q.x5+1040*q.x6)))))))))<=0;dsimp only [q];have r75:=ri;unfold ufj kH nJ jH at r75;linarith only [r75]) (cwy q TF) (aCp q prices) (ufd q r.ha) (ufe q r.sn) (fx5 q geo.tr.1) (aiR q bad3) (anP q (by dsimp only[q];linarith only[hHeavy,bad4])) (ain q bad6) (aiI q bad7) a17 a29 y6 j8 y8 w7 p6 w9 p3 (ujL q y1 pos) j9 w5 y3 L2 L3 H4 H6 h0 y2 z6 y9 z3 y5 z7 z1 D8 D3 D4 D9 G0 D7 S7 J7
   ·exact lGD (z:=q) (⟨⟨proofI11100_15751_410000000_8600_2814_42500_0_0 q badF,proofK29H29X1 q jn fail80⟩,⟨proofK31H31X1 q jn fail80,idT q rich80⟩⟩) (upi q mn) (az4 q failB) (bg5 q TF) (a8y q prices) (aSR q failB) (aM0 q failB) (avc q failB) (uz4 q r.r5) (Vj q b.p12) (Sm q b.lG) (ueE q r.r6) (uk5 q r.r7) (ufd q r.ha) (ufe q r.sn) (OS q b.lH) (VB q b.lH) (ujf q b.mI) (f6p q TF) (aRf q band) (a9g q band) (acQ q geo.tr.1) (afG q geo.tr.2) (aiR q bad3) h0 S7 (af5 q failB) (ap8 q bad8) p6 a29 (HA q r.tn) (RL q band.cap) (ain q bad6) (aiI q bad7) (dEu q TF) (anP q (by dsimp only[q];linarith only[hHeavy,bad4])) a17 y6 j8 y8 w7 w9 p3 (ujM q y1 neg) j9 w5 y3 L2 L3 H6 S8 y2 (u6I q neg) z6 y9 z3 y5 z7 z1 D2 D3
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine256:=band.fine256 (by decide)
   have y1:=aeP.1.1
   norm_num at y1
   have p5:=aeP.1.2
   norm_num at p5
   have a19:=Sx q gate.short41b
   have a29:=aAd q fine256
   have y6:=TZ q b.kJ
   have y8:=TC q b.kM
   have w7:=ud8 q r.r0
   have y7:=ueo q b.p11
   have z0:=Sm q b.lG
   have w6:=ueE q r.r6
   have w9:=um2 q jS
   have j0:=upi q mn
   have p3:=edJ q p5
   have y3:=Tq q r.dn
   have y4:=udy q r.un
   have H6:=ug3 q jn
   have w3:=RL q band.cap
   have y2:=TM q b.p9
   have z2:=OS q b.lH
   have z6:=UK q b.p8
   have y9:=QG q band.xx
   have y5:=Ss q b.n0
   have z1:=Ot q b.n3
   have h6:=fr6 q TF
   have j4:=aCp q prices
   have D7:=hNm q TF
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact lGE (z:=q) (bg5 q TF) (a8y q prices) (Ql q b.kU) (ejs q TF) (ue8 q r.r3) (uen q r.r4) w6 (uft q boost0) (ujr q L6) (ufd q r.ha) (ufe q r.sn) z2 (ug5 q rfl) (w1 q fit.range) (ulq q jt) (uge q lm) (uiE q gn) (aek q failB) a19 a29 y6 y8 w7 y7 z0 w9 j0 p3 (ujL q y1 pos) (ugM q jR) y3 y4 H6 w3 y2 z6 y9 y5 z1 h6 j4 D7
   ·exact lGF (z:=q) (bg5 q TF) (ujr q L6) (a8y q prices) (Ql q b.kU) (ug5 q rfl) (ejs q TF) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (HA q r.tn) (ufd q r.ha) (ufe q r.sn) (w1 q fit.range) (uge q lm) (uiE q gn) (aek q failB) a19 a29 y6 y8 w7 z0 w6 w9 j0 p3 (ujM q y1 neg) (ugM q jR) y3 y4 H6 w3 y2 z2 z6 y9 y5 z1 h6 j4 D7
end ProximityPrize.SubmissionBinaryLower.ucl
