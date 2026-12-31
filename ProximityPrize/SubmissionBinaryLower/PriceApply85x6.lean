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
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
private theorem j2 {x t a i:ℚ} (h:0<=x) (g:1640000<144*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 90000000
private theorem w1 (q:Site74) (h:q.x1+3*(q.x4+q.x5)<=348200):F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem L4 (q:Site74) (h:q.x4+q.x5<=20272):F5043 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem w4 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem uDff {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 16 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 16 d C S74->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 16 d C->0<=d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have y1:=rebate.1.1
 norm_num at y1
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have y6:=udf q b.p15
 have y8:=udr q b.p10
 have H3:=ug9 q b.p12
 have y7:=ueo q b.p11
 have J3:=uwd q b.r2
 have z0:=ueR q b.p17
 have w8:=up9 q cut
 have p7:=uuD q mn
 have z9:=uiy q b.r0
 have L8:=uoP q b.r1
 have h5:=uiz q b.r3
 have Q7:=uAZn q b.s
 have w5:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have w0:=uf5 q (le_refl 0)
 have w2:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w3:=ueb q band.cap
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have z6:=ud3 q b.p8
 have h8:=uhS q b.p13
 have y9:=ueI q band.xx
 have H2:=uuE q rfl
 have j5:=ug5 q rfl
 have y5:=udh q b.n0
 have z7:=ueh q b.n1
 have z1:=udt q b.n3
 have p0:=give5 q (by simpa only [q,y0] using duo)
 have p1:=give14 q (by simpa only [q,y0] using duo)
 have H1:=uCKJ q (by simpa only [q,y0] using duo) rfl (by norm_num [q])
 have Q0:=uCK7 q (by simpa only [q,y0] using spduo)
 have J6:=uCK8 q (by simpa only [q,y0] using duo) rfl
 have L5:=uCLB q (by simpa only [q,y0] using duo) rfl (by norm_num [q])
 have h7:=uAga q (by simpa only [q,y0] using duo)
 have J2:=uml q geo.tr.1
 have G2:=uqG q geo.tr.1
 have j7:=uyi q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB68 (z:=q) (payR23016170000 q (by simpa only [q,y0] using duo)) (BF9053 q band) (BF9634 q band) w0 (uCKI q (by simpa only [q,y0] using duo)) w5 (uqA q b.hz) z9 z2 (BF9011 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (LF6013 q J75 jf75 (by simpa only [q,y0] using jp75)))) a8 a19 y6 y8 y7 z0 w8 p7 (ujJ q y1 pos) (ugS q bad) y3 w2 y4 w3 y2 z6 y9 j5 y5 z1 p0 p1 H1 J6 h7 j7
  ·exact uB69 (z:=q) (payR23016170000 q (by simpa only [q,y0] using duo)) (guard77x9642 q gate.cross22) (BF9053 q band) (BF9634 q band) w0 (uCKI q (by simpa only [q,y0] using duo)) w5 (uqA q b.hz) H3 L8 J3 h5 J2 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9011 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (LF6013 q J75 jf75 (by simpa only [q,y0] using jp75)))) a8 a19 y6 y8 y7 z0 w8 p7 z9 (ujK q y1 neg) (ugS q bad) y3 w2 y4 w3 y2 z2 y9 j5 y5 z1 p0 p1 H1 J6 h7 j7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7A (z:=q) (payR23011376000 q (by simpa only [q,y0] using duo)) (payR4012883000 q (by simpa only [q,y0] using duo)) H3 J3 L8 H2 H1 (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (BF9053 q band) z6 (uCKI q (by simpa only [q,y0] using duo)) (ui6 q rfl) (atom18 q gate.short63) w5 j7 a9 a20 y6 y8 y7 z0 w8 p7 z9 (ujJ q y1 pos) (uf9 q bad) y3 w0 y4 w3 y2 z2 y9 y5 z7 p0 p1
  ·exact uB7B (z:=q) (payR4012883000 q (by simpa only [q,y0] using duo)) H2 H1 (BF9053 q band) p7 (uCKI q (by simpa only [q,y0] using duo)) (ui6 q rfl) (atom18 q gate.short63) j7 a9 a20 y6 y8 y7 z0 w8 z9 (ujK q y1 neg) (uf9 q bad) w5 y3 w0 y4 w3 y2 z2 y9 y5 z7 p0 p1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7C (z:=q) (uej q band.cc) (payR4012883000 q (by simpa only [q,y0] using duo)) (uCKI q (by simpa only [q,y0] using duo)) w2 H1 (uAvV q band) a12 w0 (BF9017 q gate.crossEven75) p1 a13 (atom34 q bad) y6 y8 y7 z0 w8 p7 z9 (ujJ q y1 pos) y3 y4 w3 y2 z2 y9 H2 y5 z7 z1 p0 L5 h7
  ·exact uB7D (z:=q) (payR4012883000 q (by simpa only [q,y0] using duo)) (uCKI q (by simpa only [q,y0] using duo)) w2 H1 (uAvV q band) a12 w5 w0 (BF9017 q gate.crossEven75) p1 a13 (atom34 q bad) y6 y8 y7 z0 w8 p7 z9 (ujK q y1 neg) y3 y4 w3 y2 z2 y9 H2 y5 z7 z1 p0 L5 h7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7E (z:=q) (payR23016170000 q (by simpa only [q,y0] using duo)) a20 H3 L8 w0 (uqA q b.hz) z1 (uCKI q (by simpa only [q,y0] using duo)) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (BF9053 q band) a8 a19 y6 y8 y7 z0 w8 p7 z9 (ujJ q y1 pos) (ugA q bad) w5 y3 w2 y4 w3 y2 z2 z6 y9 H2 y5 p0 p1 H1 h7 j7
  ·exact uB7F (z:=q) (atom10 q gate.crossFour68) (payR23016170000 q (by simpa only [q,y0] using duo)) (payR4012883000 q (by simpa only [q,y0] using duo)) w0 z1 (uCKI q (by simpa only [q,y0] using duo)) (uCK9 q (by simpa only [q,y0] using duo)) (guard77x9642 q gate.cross22) (BF9053 q band) a8 a19 y6 y8 H3 y7 J3 z0 w8 p7 z9 L8 (ujK q y1 neg) (ugA q bad) w5 y3 w2 y4 w3 y2 z2 y9 H2 y5 p0 p1 H1 h7 j7 G2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7G (z:=q) (atom13 q gate.crossEven73) (uej q band.cc) (payR4012883000 q (by simpa only [q,y0] using duo)) a9 (atom11 q gate.crossFour73) y6 y8 y7 z0 w8 p7 z9 (ujJ q y1 pos) (ugL q bad) y3 w0 y4 w3 y2 z2 y9 y5 z7 p0 p1
  ·exact uB7H (z:=q) (atom13 q gate.crossEven73) (payR4012883000 q (by simpa only [q,y0] using duo)) a9 (atom11 q gate.crossFour73) y6 y8 y7 z0 w8 z9 (ujK q y1 neg) (ugL q bad) w5 y3 w0 y4 w3 y2 z2 y9 y5 z7 p0 p1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7I (z:=q) (uej q band.cc) (payR4012883000 q (by simpa only [q,y0] using duo)) (uCKI q (by simpa only [q,y0] using duo)) (atom11130 q gate.crossEven73x77) (BF9053 q band) w2 H1 (uAvV q band) a12 (BF9017 q gate.crossEven75) w0 p1 a13 y6 y8 y7 z0 w8 p7 z9 (ujJ q y1 pos) (ugK q bad) y3 y4 w3 y2 z2 y9 H2 y5 z7 z1 p0 L5 h7
  ·exact uB7J (z:=q) (payR4012883000 q (by simpa only [q,y0] using duo)) (uCKI q (by simpa only [q,y0] using duo)) (atom11130 q gate.crossEven73x77) (BF9053 q band) w2 H1 (uAvV q band) a12 (BF9017 q gate.crossEven75) w5 w0 p1 a13 y6 y8 y7 z0 w8 p7 z9 (ujK q y1 neg) (ugK q bad) y3 y4 w3 y2 z2 y9 H2 y5 z7 z1 p0 L5 h7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7K (z:=q) (uej q band.cc) (payR4012883000 q (by simpa only [q,y0] using duo)) (uCKI q (by simpa only [q,y0] using duo)) w2 z7 H1 (uAvV q band) w0 p1 a12 a13 y6 y8 y7 z0 w8 p7 z9 (ujJ q y1 pos) (ugJ q bad) y3 y4 w3 y2 z2 y9 H2 y5 z1 p0 L5 h7
  ·exact uB7L (z:=q) (payR4012883000 q (by simpa only [q,y0] using duo)) (uCKI q (by simpa only [q,y0] using duo)) w2 z7 H1 (uAvV q band) w5 w0 p1 a12 a13 y6 y8 y7 z0 w8 p7 z9 (ujK q y1 neg) (ugJ q bad) y3 y4 w3 y2 z2 y9 H2 y5 z1 p0 L5 h7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7M (z:=q) (payR23016170000 q (by simpa only [q,y0] using duo)) (payR35001100000 q (by simpa only [q,y0] using duo)) (atom10 q gate.crossFour68) (BF186313 q band) (BF186323 q band) w5 (uqA q b.hz) (uAAn q geo.tr.2) (usA q geo.tr.2) (uCFW q band) (uAeu q geo.tr.1) (BF8004 q geo.tr.2) (BF9053 q band) (BF9634 q band) w0 (uCKI q (by simpa only [q,y0] using duo)) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (LF6013 q J75 jf75 (by simpa only [q,y0] using jp75)))) a8 a19 y6 y8 H3 y7 J3 z0 w8 p7 z9 L8 h5 (ujJ q y1 pos) (ugC q bad) y3 w2 y4 w3 y2 z2 z6 y9 j5 y5 z1 p0 p1 H1 J6 h7 j7 J2
  ·exact uB7N (z:=q) (payR23011376000 q (by simpa only [q,y0] using duo)) (payR23016170000 q (by simpa only [q,y0] using duo)) (payR35001100000 q (by simpa only [q,y0] using duo)) (payR4012883000 q (by simpa only [q,y0] using duo)) (atom10 q gate.crossFour68) H2 (BF186313 q band) (BF186323 q band) H3 J3 L8 w5 (uqA q b.hz) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFW q band) (BF8004 q geo.tr.2) (BF9053 q band) (BF9634 q band) w0 (uCKI q (by simpa only [q,y0] using duo)) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (LF6013 q J75 jf75 (by simpa only [q,y0] using jp75)))) a8 a19 y6 y8 y7 z0 w8 p7 z9 (ujK q y1 neg) (ugC q bad) y3 w2 y4 w3 y2 z2 y9 j5 y5 z1 p0 p1 H1 J6 h7 j7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7O (z:=q) z1 p1 h7 (uCKI q (by simpa only [q,y0] using duo)) a12 a13 y7 z0 w8 p7 z9 (ujJ q y1 pos) (ugE q bad) y3 w0 y4 w3 y2 (ubz q pos) z2 y9 H2 y5 p0 H1 L5
  ·exact uB7P (z:=q) y7 p7 z9 z1 h7 (uCKI q (by simpa only [q,y0] using duo)) a12 a13 z0 w8 h5 (ujK q y1 neg) (ugE q bad) w5 y3 w0 y4 w3 y2 z2 h8 y9 H2 y5 p0 p1 H1 L5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBts (z:=q) (atom10 q gate.crossFour68) (payR23011376000 q (by simpa only [q,y0] using duo)) (uej q band.cc) (payR4012883000 q (by simpa only [q,y0] using duo)) H3 J3 h5 w0 (uiN q b.p16) H2 (uqA q b.hz) z1 p1 h7 (usA q geo.tr.2) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF9053 q band) z9 y2 z2 (uCKI q (by simpa only [q,y0] using duo)) (uCK9 q (by simpa only [q,y0] using duo)) a8 a19 y6 y8 y7 z0 w8 p7 (ujJ q y1 pos) (ugB q bad) y3 w2 y4 w3 (ubz q pos) z6 y9 j5 y5 p0 H1 J6
  ·exact uBtt (z:=q) (atom10 q gate.crossFour68) (payR23011376000 q (by simpa only [q,y0] using duo)) (payR4012883000 q (by simpa only [q,y0] using duo)) y6 y8 w5 w0 y2 (uqA q b.hz) z1 p1 (uCKI q (by simpa only [q,y0] using duo)) h7 (BF9053 q band) H2 (uCK9 q (by simpa only [q,y0] using duo)) a8 a19 y7 z0 w8 p7 z9 L8 h5 (ujK q y1 neg) (ugB q bad) y3 w2 y4 w3 z2 h8 y9 j5 y5 p0 H1 J6
 ·by_contra! bad
  have h3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7Q (z:=q) (payR23011376000 q (by simpa only [q,y0] using duo)) (payR4012883000 q (by simpa only [q,y0] using duo)) (atom10 q gate.crossFour68) z1 (BF186323 q band) H3 J3 z9 L8 z2 (uiN q b.p16) H2 H1 (atom4823 q h3) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF9053 q band) z0 a19 a8 (ui6 q rfl) (uCKI q (by simpa only [q,y0] using duo)) (uhRWide q b.n3 h3) (atom11 q gate.crossFour73) w5 j7 a9 a20 y6 y8 y7 w8 p7 (ujJ q y1 pos) (ulDWide q b.n3 j6) y3 w0 y4 w3 y2 (ubz q pos) z6 y9 y5 z7 p0 p1 Q0
  ·exact uB7R (z:=q) (payR23011376000 q (by simpa only [q,y0] using duo)) (payR4012883000 q (by simpa only [q,y0] using duo)) (uAga q (by simpa only [q,y0] using duo)) (atom10 q gate.crossFour68) z1 (BF186323 q band) (atom4823 q h3) (guard77x9640 q gate.nqFour76) a9 (uqA q b.hz) (uCFW q band) (BF9053 q band) (BF9634 q band) w8 a19 H2 p1 H1 a8 (ui6 q rfl) (uhRWide q b.n3 h3) (atom11 q gate.crossFour73) z6 j7 a20 y6 y8 y7 z0 p7 z9 (ujK q y1 neg) Q7 (ulDWide q b.n3 j6) w5 y3 w0 y4 w3 y2 z2 y9 y5 z7 p0 Q0
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7S (z:=q) (atom10 q gate.crossFour68) y6 y8 z9 z2 z1 (ui6 q rfl) (uCKI q (by simpa only [q,y0] using duo)) z7 a13 j7 a12 y7 z0 w8 p7 (ujJ q y1 pos) (umf q badR) (ugj q badL) y3 w0 y4 w3 y2 (ubz q pos) z6 y9 H2 y5 p0 p1 L5
  ·exact uB7T (z:=q) (atom10 q gate.crossFour68) y6 y8 z1 (ui6 q rfl) (uCKI q (by simpa only [q,y0] using duo)) w5 z7 a13 h7 j7 a12 y7 z0 w8 p7 z9 h5 (ujK q y1 neg) (umf q badR) (ugj q badL) y3 w0 y4 w3 y2 z2 h8 y9 H2 y5 p0 p1 L5
theorem uCYS {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 16 d C S74->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 16 d C->0<=d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have y1:=rebate.1.1
 norm_num at y1
 have L6:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a43:=atom43 q fit.area
 have y6:=udf q b.p15
 have y8:=udr q b.p10
 have H3:=ug9 q b.p12
 have w7:=ud8 q r.r0
 have p6:=uen q r.r4
 have y7:=ueo q b.p11
 have z0:=ueR q b.p17
 have w8:=up9 q cut
 have p7:=uuD q mn
 have w6:=ueE q r.r6
 have Q6:=uk5 q r.r7
 have w5:=uej q band.cc
 have y3:=udW q r.dn
 have L0:=ujr q L6
 have w0:=uf5 q r.tn
 have h4:=ugu q r.ht
 have y4:=udy q r.un
 have H5:=ujs q r.ixn
 have h9:=ufd q r.ha
 have w3:=ueb q band.cap
 have H0:=ufe q r.sn
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have z6:=ud3 q b.p8
 have y9:=ueI q band.xx
 have j5:=ug5 q rfl
 have y5:=udh q b.n0
 have z7:=ueh q b.n1
 have z1:=udt q b.n3
 have p0:=give5 q duo
 have p1:=give14 q duo
 have G9:=uCKI q duo
 have S2:=uAw7 q duo
 have Q1:=uCK9 q duo
 have h7:=uAga q duo
 have Q9:=uyj q geo.tr.1
 have G4:=uCE9 q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBv2 (z:=q) (atom9 q gate.crossPlus73) (atom35 q fit.volume) y6 y8 y7 w5 h9 H0 (BF9053 q band) (atom11 q gate.crossFour73) w7 p6 z0 w8 p7 w6 (ujJ q y1 pos) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) y3 h4 y4 w3 y2 z2 z6 y9 y5 z7 z1 p0 p1
  ·exact uBv3 (z:=q) (atom9 q gate.crossPlus73) (atom35 q fit.volume) y6 y8 z6 (BF9053 q band) (atom11 q gate.crossFour73) w7 p6 z0 w8 w6 (ujK q y1 neg) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) w5 y3 h4 y4 h9 w3 H0 y2 z2 y9 y5 z7 z1 p0 p1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBv4 (z:=q) a8 a19 y6 y8 z0 w8 p7 (ujJ q y1 pos) (ugb q bad) y3 w0 y4 w3 y2 (ubz q pos) y9 z7 z1 p0 p1
  ·exact uBv5 (z:=q) a8 a19 y6 y8 y7 z0 w8 w6 (ujK q y1 neg) (ugb q bad) w5 y3 L0 y4 H5 w3 y2 z2 y9 j5 z7 z1 p0 p1
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBv6 (z:=q) (payR23011376000 q duo) (payR3011678000 q prices) (LF6177 q prices) a19 (unh q r.bn) (ui6 q ht) y4 p0 p1 (LF6256 q prices) (guard77x9640 q gate.nqFour76) (BF9053 q band) a43 y6 y8 y7 z0 w8 p7 (ujJ q y1 pos) y3 L0 w0 w3 y2 z6 y9 j5 y5 z1 G9 S2 Q1 h7 (u18 q ⟨ht,bad⟩)
  ·exact uBv7 (z:=q) (payR23011376000 q duo) (ujr q L6) (payR3011678000 q prices) (ug5 q rfl) (LF6177 q prices) a19 (uiy q b.r0) (unh q r.bn) (ui6 q ht) p0 p1 (LF6256 q prices) (guard77x9640 q gate.nqFour76) (BF9053 q band) a43 y6 y8 H3 y7 z0 w8 p7 w6 Q6 (ujK q y1 neg) y3 w0 y4 H5 w3 y2 z2 y9 y5 z1 G9 S2 Q1 h7 Q9 G4 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have a8:=atom8 q gate.cross15
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have y6:=udf q b.p15
   have j8:=ue8 q r.r3
   have y8:=udr q b.p10
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have y7:=ueo q b.p11
   have z0:=ueR q b.p17
   have w8:=up9 q cut
   have p7:=uuD q mn
   have w6:=ueE q r.r6
   have J9:=unh q r.bn
   have j9:=uft q boost0
   have y3:=udW q r.dn
   have L3:=uid q gm
   have y4:=udy q r.un
   have H4:=uiE q gn
   have H5:=ujs q r.ixn
   have H6:=ug3 q jn
   have w3:=ueb q band.cap
   have h0:=uge q lm
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z6:=ud3 q b.p8
   have y9:=ueI q band.xx
   have y5:=udh q b.n0
   have z1:=udt q b.n3
   have p0:=give5 q duo
   have p1:=give14 q duo
   have S1:=give17 q duo
   have S2:=uAw7 q duo
   have S3:=uAxE q duo
   have j7:=uyi q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBv8 (z:=q) (payR23011376000 q duo) (ugu q r.ht) (payR3011678000 q prices) (payR3022037000 q prices) (ueh q b.n1) (BF186313 q band) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) (BF9634 q band) (w1 q fit.range) (uiE q gn) (atom12 q gate.cross3) (atom0 q bad5) (LF6166 q prices) (LF6256 q prices) (uf5 q r.tn) (LF6177 q prices) (by change ((-1)*q.db+q.du)<=0;dsimp only [q];linarith only [bound]) (atom4819 q bad9) H5 (umJ q ln) (BF9011 q band) (atom4 q bad2) (LF5140 q prices) (atom5 q bad0) a8 a10 a17 a19 y6 j8 y8 w7 p6 y7 z0 w8 p7 w6 (ujJ q y1 pos) J9 j9 y3 L3 y4 H6 w3 h0 y2 z2 z6 y9 y5 z1 p0 p1 S1 S2 S3 j7
   ·exact uBv9 (z:=q) (payR23011376000 q duo) (payR3011678000 q prices) (payR3022037000 q prices) (ueh q b.n1) (BF186313 q band) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) (BF9634 q band) (uiy q b.r0) (w1 q fit.range) (atom12 q gate.cross3) (atom0 q bad5) (LF6166 q prices) (LF6256 q prices) (uf5 q r.tn) (LF6177 q prices) (by change ((-1)*q.db+q.du)<=0;dsimp only [q];linarith only [bound]) (atom4819 q bad9) j8 (umJ q ln) (BF9011 q band) (atom4 q bad2) (LF5140 q prices) (atom5 q bad0) a8 a10 a17 a19 y6 y8 w7 p6 y7 z0 w8 p7 w6 (ujK q y1 neg) J9 j9 y3 L3 y4 H4 H5 H6 w3 h0 y2 z2 z6 y9 y5 z1 p0 p1 S1 S2 S3 j7
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have a8:=atom8 q gate.cross15
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
   have y6:=udf q b.p15
   have Q5:=uADq q r.hb
   have y8:=udr q b.p10
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have y7:=ueo q b.p11
   have z0:=ueR q b.p17
   have w8:=up9 q cut
   have p7:=uuD q mn
   have w6:=ueE q r.r6
   have J9:=unh q r.bn
   have j9:=uft q boost0
   have y3:=udW q r.dn
   have S0:=ulq q jt
   have h4:=ugu q r.ht
   have y4:=udy q r.un
   have H4:=uiE q gn
   have H5:=ujs q r.ixn
   have h9:=ufd q r.ha
   have S8:=umJ q ln
   have h0:=uge q lm
   have H0:=ufe q r.sn
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z6:=ud3 q b.p8
   have y9:=ueI q band.xx
   have y5:=udh q b.n0
   have z1:=udt q b.n3
   have p0:=give5 q duo
   have p1:=give14 q duo
   have S1:=give17 q duo
   have S3:=uAxE q duo
   have h7:=uAga q duo
   have j7:=uyi q band
   have G5:=uAvX q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwA (z:=q) (payR23016170000 q duo) (payR3011678000 q prices) (payR35001100000 q duo) (LF6177 q prices) (guard77x9640 q gate.nqFour76) (ue8 q r.r3) (LF6166 q prices) (ueb q band.cap) (w1 q fit.range) (ug3 q jn) a10 a17 a19 a43 y6 y8 w7 p6 y7 z0 w8 p7 w6 (ujJ q y1 pos) (ugM q bad) J9 j9 y3 S0 y4 H4 h9 S8 h0 H0 y2 (ubz q pos) z2 z6 y9 y5 z1 p0 p1 S1 S3 h7 j7
   ·exact uBwB (z:=q) (payR23016170000 q duo) (payR3011678000 q prices) (payR35001100000 q duo) (guard77x9640 q gate.nqFour76) (uej q band.cc) (LF6177 q prices) (ue8 q r.r3) (LF6166 q prices) j7 (ueb q band.cap) z6 (w1 q fit.range) (ug3 q jn) a8 a10 a17 a19 y6 Q5 y8 w7 p6 y7 z0 w8 p7 w6 (ujK q y1 neg) (ugM q bad) J9 j9 y3 S0 h4 y4 H4 H5 h9 S8 h0 H0 y2 z2 y9 y5 z1 p0 p1 S1 S3 h7 G5
theorem uDfg {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 2048 d C S74->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have p5:=rebate.1.2
 norm_num at p5
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
 have y6:=udf q b.p15
 have y8:=udr q b.p10
 have y7:=ueo q b.p11
 have z0:=ueR q b.p17
 have z9:=uiy q b.r0
 have h5:=uiz q b.r3
 have z4:=um5 q cut
 have z5:=unN q mn
 have H9:=uAR2 q p5
 have y3:=udW q (le_refl 0)
 have w0:=uf5 q (le_refl 0)
 have w2:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have z6:=ud3 q b.p8
 have h8:=uhS q b.p13
 have y9:=ueI q band.xx
 have z3:=ueC q b.p14
 have j5:=ug5 q rfl
 have y5:=udh q b.n0
 have z7:=ueh q b.n1
 have z1:=udt q b.n3
 have j1:=give54 q (by simpa only [q,y0] using prices)
 have D0:=uCI4 q (by simpa only [q,y0] using duo) rfl
 have p4:=uAf7 q (by simpa only [q,y0] using prices)
 have p2:=uAAt q (by simpa only [q,y0] using prices)
 have z8:=uwy q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7U (z:=q) y5 (LF6085 q (by simpa only [q,y0] using duo)) a8 a19 a31 y6 y8 y7 z4 z5 (ugS q bad) H9 (ujR q y1 pos) y3 w0 y4 y2 (ubz q pos) z6 y9 z3 j5 z1 D0 z8
  ·exact uB7V (z:=q) z6 y5 (LF6085 q (by simpa only [q,y0] using duo)) a8 a19 a31 y6 y8 y7 z0 z9 z4 z5 (ugS q bad) H9 (ujS q y1 neg) y3 w0 y4 y2 z2 y9 z3 j5 z1 D0 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdf (z:=q) a20 a31 y6 y8 y7 z4 z5 (uf9 q bad) (ujR q y1 pos) y3 y4 y2 (ubz q pos) z6 z3 y5 z7 j1 z8
  ·exact uAdg (z:=q) a20 a31 y6 y8 y7 z0 z9 z4 z5 (uf9 q bad) (ujS q y1 neg) y3 y4 y2 z2 z3 y5 z7 j1 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdh (z:=q) a13 a31 (atom34 q bad) y6 y8 y7 z4 z5 (ujR q y1 pos) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact uAdi (z:=q) a13 a31 (atom34 q bad) y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdj (z:=q) a20 a31 y6 y8 y7 z4 z5 (ugA q bad) (ujR q y1 pos) y3 w0 y4 y2 (ubz q pos) z6 z3 y5 j1 z8
  ·exact uAdk (z:=q) a18 a20 a31 y6 y8 y7 z0 z9 z4 z5 (ugA q bad) (ujS q y1 neg) y3 w0 y4 y2 z2 z3 y5 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdl (z:=q) (atom140972 q gate.crossRear9) (ueI q band.xx) (uAf7 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) a13 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugL q bad) y3 y4 y2 (ubz q pos) z6 z3 y5 z7 j1 z8
  ·exact uAdm (z:=q) (ui6 q ht) y9 p4 (atom140972 q gate.crossRear9) (atom11 q gate.crossFour73) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugL q bad) y3 y4 y2 z2 z3 y5 z7 j1 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdn (z:=q) a13 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugK q bad) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact uAdo (z:=q) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugK q bad) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdp (z:=q) a13 a31 y6 y8 y7 z4 z5 (ugJ q bad) (ujR q y1 pos) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact uAdq (z:=q) (payR4023813001 q (by simpa only [q,y0] using prices)) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ugJ q bad) (ujS q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7W (z:=q) a19 a20 w0 (LF6085 q (by simpa only [q,y0] using duo)) a9 a10 a31 y6 y8 y7 z4 z5 H9 (ujR q y1 pos) (ugC q bad) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 j5 y5 D0 z8
  ·exact uB7X (z:=q) a19 a20 w0 (LF6085 q (by simpa only [q,y0] using duo)) a9 a10 a31 y6 y8 y7 z0 z4 z5 H9 (ujS q y1 neg) (ugC q bad) y3 w2 y4 y2 z6 y9 z3 j5 y5 D0 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtc (z:=q) a13 a31 y7 z0 z9 z4 z5 (ujR q y1 pos) (ugE q bad) y3 y4 y2 (ubz q pos) z2 y9 z3 y5 z7 p4 p2 z8
  ·exact uAtd (z:=q) a13 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugE q bad) y3 y4 y2 z2 h8 y9 z3 y5 z7 p4 p2 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdQ (z:=q) a19 a31 y6 y8 y7 z0 z9 z4 z5 (ujR q y1 pos) (ugB q bad) y3 y4 y2 z2 y5 z1 j1 p2 z8
  ·exact uAdR (z:=q) a19 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugB q bad) y3 y4 y2 z2 h8 y5 z1 j1 p2 z8
 ·by_contra! bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdC (z:=q) (atom4822 q j6) (atom4824 q j3) (w4 q j3 b.n3) a18 (LF5215 q (by simpa only [q,y0] using spduo)) a20 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (uhRWide q b.n3 h3) y3 y4 y2 (ubz q pos) z6 z3 y5 z7 j1 z8
  ·exact uAdD (z:=q) (uqA q b.hz) (atom4822 q j6) (atom4824 q j3) (guard77x9640 q gate.nqFour76) (w4 q j3 b.n3) a18 (LF5215 q (by simpa only [q,y0] using spduo)) a20 a31 y6 y8 y7 z0 z4 z5 (ujS q y1 neg) (uhRWide q b.n3 h3) y3 y4 y2 z6 z3 y5 z7 j1 z8
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdE (z:=q) a13 a31 y7 z0 z4 z5 (ujR q y1 pos) (ugj q badL) y3 y4 y2 (ubz q pos) z6 y9 z3 y5 z7 p4 p2 z8
  ·exact uAdF (z:=q) (ui6 q ht) a13 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugj q badL) y3 y4 y2 z2 h8 y9 z3 y5 z7 p4 p2 z8
theorem uCYT {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 2048 d C S74->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have p5:=rebate.1.2
 norm_num at p5
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
 have y6:=udf q b.p15
 have j8:=ue8 q r.r3
 have y8:=udr q b.p10
 have w7:=ud8 q r.r0
 have p6:=uen q r.r4
 have y7:=ueo q b.p11
 have z0:=ueR q b.p17
 have w6:=ueE q r.r6
 have z4:=um5 q cut
 have z5:=unN q mn
 have H9:=uAR2 q p5
 have y3:=udW q r.dn
 have w0:=uf5 q r.tn
 have h4:=ugu q r.ht
 have y4:=udy q r.un
 have H5:=ujs q r.ixn
 have h9:=ufd q r.ha
 have H0:=ufe q r.sn
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have L9:=uiN q b.p16
 have z6:=ud3 q b.p8
 have y9:=ueI q band.xx
 have z3:=ueC q b.p14
 have y5:=udh q b.n0
 have z7:=ueh q b.n1
 have z1:=udt q b.n3
 have j1:=give54 q prices
 have S6:=uAyQ q duo
 have p2:=uAAt q prices
 have z8:=uwy q prices
 have J1:=uAgk q prices
 have G1:=uAzB q prices
 have J2:=uml q geo.tr.1
 have G3:=usA q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdS (z:=q) a10 a19 a31 y6 j8 p6 z4 z5 (ujR q y1 pos) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) h4 y4 h9 H0 y2 (ubz q pos) z3 y5 z7 z1 p2
  ·exact uAdT (z:=q) a10 a19 a31 y6 j8 w7 p6 w6 z4 z5 (ujS q y1 neg) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) h4 y4 h9 H0 y2 z2 z3 y5 z7 z1 p2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdU (z:=q) (atom10 q gate.crossFour68) (ug9 q b.p12) (ueR q b.p17) (ugu q r.ht) (uiN q b.p16) (ujf q b.p13) (uqG q geo.tr.1) a19 a31 y6 y8 y7 z4 z5 (ugb q bad) (ujR q y1 pos) y3 w0 y4 y2 (ubz q pos) z6 z3 z7 z1 p2
  ·exact uAtm (z:=q) (atom8 q gate.cross15) (uiy q b.r0) h4 y9 (boost77x241020 q prices) a19 a31 y6 y8 y7 z0 w6 z4 z5 (ugb q bad) (ujS q y1 neg) y3 w0 y4 H5 y2 z2 z3 z7 z1 p2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwC (z:=q) (boost77x241020 q prices) (udt q b.n3) a31 y8 y7 z0 z4 z5 H9 (ujR q y1 pos) y3 w0 y4 y2 (ubz q pos) L9 z6 y9 z3 y5 z7 j1 S6 z8 J1 G1 J2 G3 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBwD (z:=q) z1 (LF6085 q duo) a31 y6 y8 y7 z0 z4 z5 H9 (ujS q y1 neg) y3 w0 y4 y2 z6 y9 z3 y5 z7 j1 S6 z8 J1 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have p5:=rebate.1.2
   norm_num at p5
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
   have y6:=udf q b.p15
   have j8:=ue8 q r.r3
   have y8:=udr q b.p10
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have z4:=um5 q cut
   have z5:=unN q mn
   have H9:=uAR2 q p5
   have j9:=uft q boost0
   have y3:=udW q r.dn
   have L2:=uiY q bound
   have H4:=uiE q gn
   have H6:=ug3 q jn
   have h0:=uge q lm
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z6:=ud3 q b.p8
   have y9:=ueI q band.xx
   have z3:=ueC q b.p14
   have y5:=udh q b.n0
   have z7:=ueh q b.n1
   have z1:=udt q b.n3
   have S6:=uAyQ q duo
   have z8:=uwy q prices
   have J1:=uAgk q prices
   have G1:=uAzB q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwE (z:=q) (atom180627 q failB) (atom792431 q failB) (payJ278200 q prices) (atom4817 q failB) (LF6085 q duo) (atom3 q bad4) (uCLb q prices) (uid q gm) (uf5 q r.tn) (BF9022 q band) y8 (ug9 q b.p12) (uiN q b.p16) y5 z7 (ujf q b.p13) (atom6 q bad6) (ueR q b.p17) w6 (ufd q r.ha) (ufe q r.sn) z2 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (uml q geo.tr.1) (atom2 q bad3) (atom7 q bad7) a17 a31 y6 j8 w7 p6 z4 z5 H9 (ujR q y1 pos) j9 y3 L2 H4 H6 h0 y2 z6 y9 z3 z1 S6 z8 J1 G1
   ·exact uBwF (z:=q) z6 (atom180607 q failB) (payJ278200 q prices) (uf5 q r.tn) (atom180591 q failB) (atom4817 q failB) (LF6085 q duo) (uiE q gn) (ufd q r.ha) (ufe q r.sn) z1 (atom3 q bad4) (uCLb q prices) (uid q gm) (BF9022 q band) (atom6 q bad6) (atom7 q bad7) a17 a31 y6 j8 y8 w7 p6 w6 z4 z5 H9 (ujS q y1 neg) j9 y3 L2 H6 h0 y2 z2 y9 z3 y5 z7 S6 z8 J1
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have p5:=rebate.1.2
   norm_num at p5
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
   have y6:=udf q b.p15
   have y8:=udr q b.p10
   have w7:=ud8 q r.r0
   have y7:=ueo q b.p11
   have z0:=ueR q b.p17
   have w6:=ueE q r.r6
   have z4:=um5 q cut
   have z5:=unN q mn
   have H9:=uAR2 q p5
   have j9:=uft q boost0
   have y3:=udW q r.dn
   have h4:=ugu q r.ht
   have y4:=udy q r.un
   have H4:=uiE q gn
   have h0:=uge q lm
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z6:=ud3 q b.p8
   have y9:=ueI q band.xx
   have z3:=ueC q b.p14
   have y5:=udh q b.n0
   have z1:=udt q b.n3
   have G8:=uCI5 q duo
   have z8:=uwy q prices
   have J1:=uAgk q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwG (z:=q) (boost77x241020 q prices) (payR4023813001 q prices) (uf5 q r.tn) (LF6085 q duo) (ue8 q r.r3) (uen q r.r4) (ufd q r.ha) (ufe q r.sn) (uAzB q prices) (L4 q fit.low) (w1 q fit.range) (by change (q.x20+(q.x27+(-1)*q.x8))<=0;dsimp only [q];ring_nf<;>norm_num) (uCI4 q duo rfl) (ulq q jt) a10 a17 a31 y6 y8 w7 y7 z4 z5 H9 (ujR q y1 pos) (ugM q bad) j9 y3 h4 y4 H4 h0 y2 (ubz q pos) z6 y9 z3 y5 z1 G8 z8 J1
   ·exact uBwH (z:=q) (ue8 q r.r3) (uen q r.r4) (uf5 q r.tn) (ufd q r.ha) (ufe q r.sn) (w1 q fit.range) (ulq q jt) a10 a17 a31 y6 y8 w7 z0 w6 z4 z5 H9 (ujS q y1 neg) (ugM q bad) j9 y3 h4 y4 H4 h0 y2 z2 z6 y9 z3 y5 z1 G8 z8 J1
theorem uDfh {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 2048 d C S74->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
 have y6:=udf q b.p15
 have y8:=udr q b.p10
 have y7:=ueo q b.p11
 have z0:=ueR q b.p17
 have z9:=uiy q b.r0
 have h5:=uiz q b.r3
 have z4:=um5 q cut
 have z5:=unN q mn
 have y3:=udW q (le_refl 0)
 have w0:=uf5 q (le_refl 0)
 have w2:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have z6:=ud3 q b.p8
 have h8:=uhS q b.p13
 have y9:=ueI q band.xx
 have z3:=ueC q b.p14
 have j5:=ug5 q rfl
 have y5:=udh q b.n0
 have z7:=ueh q b.n1
 have z1:=udt q b.n3
 have j1:=give54 q (by simpa only [q,y0] using prices)
 have S9:=uCI1 q (by simpa only [q,y0] using duo) rfl
 have p4:=uAf7 q (by simpa only [q,y0] using prices)
 have p2:=uAAt q (by simpa only [q,y0] using prices)
 have z8:=uwy q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBl5 (z:=q) (atom10 q gate.crossFour68) (ui6 q ht) (ueI q band.xx) (udh q b.n0) (payR4023813001 q (by simpa only [q,y0] using prices)) (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (20480+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (20480+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75)),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75)),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75))⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75)),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75)),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75))⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(LF6058 q J75 jf75 (by simpa only [q,y0] using jp75)),⟨(LF6059 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6060 q J75 jf75 (by simpa only [q,y0] using jp75))⟩⟩))) a8 a19 a31 y6 y8 y7 z4 z5 (ugS q bad) (ujR q y1 pos) y3 w0 y4 y2 (ubz q pos) z6 z3 j5 z1 S9 z8
  ·exact uBl6 (z:=q) (ueI q band.xx) (payR4023813001 q (by simpa only [q,y0] using prices)) (uAZm q (by have Q3:=rebate.1.2;norm_num at Q3;exact Q3) neg) w2 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (rate78i6x186700 q duo) (BF9022 q band) a8 a19 a31 y6 y8 y7 z0 z9 z4 z5 (ugS q bad) (ujS q y1 neg) y3 w0 y4 y2 z2 z3 j5 z1 S9 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdf (z:=q) a20 a31 y6 y8 y7 z4 z5 (uf9 q bad) (ujR q y1 pos) y3 y4 y2 (ubz q pos) z6 z3 y5 z7 j1 z8
  ·exact uAdg (z:=q) a20 a31 y6 y8 y7 z0 z9 z4 z5 (uf9 q bad) (ujS q y1 neg) y3 y4 y2 z2 z3 y5 z7 j1 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdh (z:=q) a13 a31 (atom34 q bad) y6 y8 y7 z4 z5 (ujR q y1 pos) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact uAdi (z:=q) a13 a31 (atom34 q bad) y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdj (z:=q) a20 a31 y6 y8 y7 z4 z5 (ugA q bad) (ujR q y1 pos) y3 w0 y4 y2 (ubz q pos) z6 z3 y5 j1 z8
  ·exact uAdk (z:=q) a18 a20 a31 y6 y8 y7 z0 z9 z4 z5 (ugA q bad) (ujS q y1 neg) y3 w0 y4 y2 z2 z3 y5 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdl (z:=q) (atom140972 q gate.crossRear9) (ueI q band.xx) (uAf7 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) a13 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugL q bad) y3 y4 y2 (ubz q pos) z6 z3 y5 z7 j1 z8
  ·exact uAdm (z:=q) (ui6 q ht) y9 p4 (atom140972 q gate.crossRear9) (atom11 q gate.crossFour73) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugL q bad) y3 y4 y2 z2 z3 y5 z7 j1 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdn (z:=q) a13 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugK q bad) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact uAdo (z:=q) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugK q bad) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdp (z:=q) a13 a31 y6 y8 y7 z4 z5 (ugJ q bad) (ujR q y1 pos) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact uAdq (z:=q) (payR4023813001 q (by simpa only [q,y0] using prices)) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ugJ q bad) (ujS q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBl7 (z:=q) (udt q b.n3) (payR4023813001 q (by simpa only [q,y0] using prices)) a20 y9 (boost77x241073 q (by simpa only [q,y0] using duo)) (BF9003 q geo.tr.2) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (ug9 q b.p12) z0 a31 a8 (ujf q b.p13) (uiN q b.p16) (BF9002 q geo.tr.1) a9 a10 a19 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugC q bad) y3 w2 y4 y2 (ubz q pos) z6 z3 j5 y5 S9 z8
  ·exact uBl8 (z:=q) (ueI q band.xx) (payR4023813001 q (by simpa only [q,y0] using prices)) a20 w0 a31 z6 a8 z1 (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (20480+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (20480+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75)),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75)),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,y0] using jp75))⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75)),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75)),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,y0] using jp75))⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(LF6058 q J75 jf75 (by simpa only [q,y0] using jp75)),⟨(LF6059 q J75 jf75 (by simpa only [q,y0] using jp75)),(LF6060 q J75 jf75 (by simpa only [q,y0] using jp75))⟩⟩))) a9 a10 a19 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugC q bad) y3 w2 y4 y2 z2 z3 j5 y5 S9 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtc (z:=q) a13 a31 y7 z0 z9 z4 z5 (ujR q y1 pos) (ugE q bad) y3 y4 y2 (ubz q pos) z2 y9 z3 y5 z7 p4 p2 z8
  ·exact uAtd (z:=q) a13 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugE q bad) y3 y4 y2 z2 h8 y9 z3 y5 z7 p4 p2 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdQ (z:=q) a19 a31 y6 y8 y7 z0 z9 z4 z5 (ujR q y1 pos) (ugB q bad) y3 y4 y2 z2 y5 z1 j1 p2 z8
  ·exact uAdR (z:=q) a19 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugB q bad) y3 y4 y2 z2 h8 y5 z1 j1 p2 z8
 ·by_contra! bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdC (z:=q) (atom4822 q j6) (atom4824 q j3) (w4 q j3 b.n3) a18 (LF5215 q (by simpa only [q,y0] using spduo)) a20 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (uhRWide q b.n3 h3) y3 y4 y2 (ubz q pos) z6 z3 y5 z7 j1 z8
  ·exact uAdD (z:=q) (uqA q b.hz) (atom4822 q j6) (atom4824 q j3) (guard77x9640 q gate.nqFour76) (w4 q j3 b.n3) a18 (LF5215 q (by simpa only [q,y0] using spduo)) a20 a31 y6 y8 y7 z0 z4 z5 (ujS q y1 neg) (uhRWide q b.n3 h3) y3 y4 y2 z6 z3 y5 z7 j1 z8
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdE (z:=q) a13 a31 y7 z0 z4 z5 (ujR q y1 pos) (ugj q badL) y3 y4 y2 (ubz q pos) z6 y9 z3 y5 z7 p4 p2 z8
  ·exact uAdF (z:=q) (ui6 q ht) a13 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugj q badL) y3 y4 y2 z2 h8 y9 z3 y5 z7 p4 p2 z8
theorem uCYU {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 2048 d C S74->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have p5:=rebate.1.2
 norm_num at p5
 have L6:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
 have Q4:=urv q r.r2
 have y6:=udf q b.p15
 have j8:=ue8 q r.r3
 have y8:=udr q b.p10
 have H3:=ug9 q b.p12
 have w7:=ud8 q r.r0
 have p6:=uen q r.r4
 have y7:=ueo q b.p11
 have z0:=ueR q b.p17
 have w6:=ueE q r.r6
 have z4:=um5 q cut
 have z5:=unN q mn
 have y3:=udW q r.dn
 have L0:=ujr q L6
 have w0:=uf5 q r.tn
 have h4:=ugu q r.ht
 have y4:=udy q r.un
 have H5:=ujs q r.ixn
 have h9:=ufd q r.ha
 have H0:=ufe q r.sn
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have L9:=uiN q b.p16
 have z6:=ud3 q b.p8
 have J5:=ujf q b.p13
 have y9:=ueI q band.xx
 have z3:=ueC q b.p14
 have j5:=ug5 q rfl
 have y5:=udh q b.n0
 have z7:=ueh q b.n1
 have z1:=udt q b.n3
 have D1:=uAxH q duo
 have S4:=uAxd q duo
 have p2:=uAAt q prices
 have z8:=uwy q prices
 have J2:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdS (z:=q) a10 a19 a31 y6 j8 p6 z4 z5 (ujR q y1 pos) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) h4 y4 h9 H0 y2 (ubz q pos) z3 y5 z7 z1 p2
  ·exact uAdT (z:=q) a10 a19 a31 y6 j8 w7 p6 w6 z4 z5 (ujS q y1 neg) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) h4 y4 h9 H0 y2 z2 z3 y5 z7 z1 p2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdU (z:=q) (atom10 q gate.crossFour68) (ug9 q b.p12) (ueR q b.p17) (ugu q r.ht) (uiN q b.p16) (ujf q b.p13) (uqG q geo.tr.1) a19 a31 y6 y8 y7 z4 z5 (ugb q bad) (ujR q y1 pos) y3 w0 y4 y2 (ubz q pos) z6 z3 z7 z1 p2
  ·exact uAtm (z:=q) (atom8 q gate.cross15) (uiy q b.r0) h4 y9 (boost77x241020 q prices) a19 a31 y6 y8 y7 z0 w6 z4 z5 (ugb q bad) (ujS q y1 neg) y3 w0 y4 H5 y2 z2 z3 z7 z1 p2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwI (z:=q) (lift78x181271 q duo) (lift20x238640 q prices) (payR4023813001 q prices) (uAgk q prices) (LF5191 q duo) y5 z1 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (give54 q prices) a31 Q4 y8 H3 z0 z4 z5 (uAZl q p5 pos) (ujR q y1 pos) y3 L0 w0 y4 y2 (ubz q pos) L9 z6 J5 y9 z3 j5 z7 D1 S4 p2 z8 J2 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBwJ (z:=q) (lift78x181271 q duo) (lift20x238640 q prices) (uiz q b.r3) (uhS q b.p13) (u3s q boostT) (give54 q prices) (uCLb q prices) (BF9003 q geo.tr.2) (BF9022 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(LF6058 q J75 jf75 jp75),⟨(LF6059 q J75 jf75 jp75),(LF6060 q J75 jf75 jp75)⟩⟩))) (uiy q b.r0) (LF5191 q duo) y5 z1 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a31 y6 y8 y7 z0 w6 z4 z5 (uAZm q p5 neg) (ujS q y1 neg) y3 L0 w0 y4 H5 y2 z2 y9 z3 j5 z7 D1 S4 p2 z8 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have p5:=rebate.1.2
   norm_num at p5
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
   have y6:=udf q b.p15
   have j8:=ue8 q r.r3
   have y8:=udr q b.p10
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have z4:=um5 q cut
   have z5:=unN q mn
   have Q8:=ury q ri
   have j9:=uft q boost0
   have y3:=udW q r.dn
   have L2:=uiY q bound
   have L3:=uid q gm
   have H6:=ug3 q jn
   have h0:=uge q lm
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z6:=ud3 q b.p8
   have y9:=ueI q band.xx
   have z3:=ueC q b.p14
   have y5:=udh q b.n0
   have z7:=ueh q b.n1
   have z1:=udt q b.n3
   have D1:=uAxH q duo
   have D5:=uAxb q duo
   have S4:=uAxd q duo
   have Q2:=uCLb q prices
   have z8:=uwy q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwK (z:=q) (ufd q r.ha) (ufe q r.sn) (atom792429 q failB) (atom792431 q failB) (uf5 q r.tn) z7 (atom180591 q failB) (atom180607 q failB) (lift78x181271 q duo) (lift20x238640 q prices) (uAgk q prices) (atom4817 q failB) Q2 (BF9022 q band) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(LF6058 q J75 jf75 jp75),⟨(LF6059 q J75 jf75 jp75),(LF6060 q J75 jf75 jp75)⟩⟩))) y8 (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) S4 (LF5191 q duo) (umJ q ln) (atom3 q bad4) (ueR q b.p17) w6 (uiy q b.r0) z2 (uml q geo.tr.1) (atom6 q bad6) (atom7 q bad7) a17 a31 y6 j8 w7 p6 z4 z5 (uAZl q p5 pos) (ujR q y1 pos) Q8 j9 y3 L2 L3 H6 h0 y2 z6 y9 z3 y5 z1 D1 z8
   ·exact uBwL (z:=q) (ufd q r.ha) (ufe q r.sn) (payR4023813001 q prices) (atom792426 q failB) (atom792429 q failB) (atom180591 q failB) (atom180607 q failB) (lift78x181271 q duo) (atom4817 q failB) z6 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>exact(Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d=>exact(Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z=>exact(Or.inr (Or.inr ⟨(LF6058 q J75 jf75 jp75),⟨(LF6059 q J75 jf75 jp75),(LF6060 q J75 jf75 jp75)⟩⟩))) (LF5191 q duo) (umJ q ln) (atom6 q bad6) a31 (uf5 q r.tn) z1 (uAgk q prices) (BF8013 q band) (atom3 q bad4) a17 y6 j8 y8 w7 p6 w6 z4 z5 (uAZm q p5 neg) (ujS q y1 neg) j9 y3 L2 L3 H6 h0 y2 z2 y9 z3 y5 z7 D5 S4 Q2 z8
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have p5:=rebate.1.2
   norm_num at p5
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
   have y6:=udf q b.p15
   have y8:=udr q b.p10
   have w7:=ud8 q r.r0
   have y7:=ueo q b.p11
   have z0:=ueR q b.p17
   have w6:=ueE q r.r6
   have z4:=um5 q cut
   have z5:=unN q mn
   have j9:=uft q boost0
   have y3:=udW q r.dn
   have h4:=ugu q r.ht
   have y4:=udy q r.un
   have H4:=uiE q gn
   have h0:=uge q lm
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z6:=ud3 q b.p8
   have z3:=ueC q b.p14
   have y5:=udh q b.n0
   have z1:=udt q b.n3
   have G7:=uCI2 q duo
   have D5:=uAxb q duo
   have z8:=uwy q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwM (z:=q) (boost77x241020 q prices) (payR4023813001 q prices) (ue8 q r.r3) (uen q r.r4) (ueI q band.xx) (ug5 q rfl) (w1 q fit.range) (uAgk q prices) (uCI1 q duo rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (ug3 q jn) a10 a17 a31 y6 y8 w7 y7 z4 z5 (uAZl q p5 pos) (ujR q y1 pos) (ugM q bad) j9 y3 h4 y4 H4 h0 y2 (ubz q pos) z6 z3 y5 z1 G7 D5 z8
   ·exact uBwN (z:=q) (payR4023813001 q prices) (ue8 q r.r3) (uen q r.r4) (ufd q r.ha) (ufe q r.sn) (ueI q band.xx) (ug5 q rfl) (w1 q fit.range) (uAgk q prices) (uCI1 q duo rfl) (ug3 q jn) a10 a17 a31 y6 y8 w7 z0 w6 z4 z5 (uAZm q p5 neg) (ujS q y1 neg) (ugM q bad) j9 y3 h4 y4 H4 h0 y2 z2 z6 z3 y5 z1 G7 D5 z8
theorem uDfi {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 2048 d C S74->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C->0<=d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
 have y6:=udf q b.p15
 have y8:=udr q b.p10
 have y7:=ueo q b.p11
 have z0:=ueR q b.p17
 have z9:=uiy q b.r0
 have h5:=uiz q b.r3
 have z4:=um5 q cut
 have z5:=unN q mn
 have y3:=udW q (le_refl 0)
 have w0:=uf5 q (le_refl 0)
 have w2:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have z6:=ud3 q b.p8
 have h8:=uhS q b.p13
 have y9:=ueI q band.xx
 have z3:=ueC q b.p14
 have y5:=udh q b.n0
 have z7:=ueh q b.n1
 have z1:=udt q b.n3
 have j1:=give54 q (by simpa only [q,y0] using prices)
 have L7:=give98 q (by simpa only [q,y0] using duo)
 have p4:=uAf7 q (by simpa only [q,y0] using prices)
 have p2:=uAAt q (by simpa only [q,y0] using prices)
 have z8:=uwy q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmA (z:=q) (boost77x241020 q (by simpa only [q,y0] using prices)) (ui6 q ht) (payR4023813001 q (by simpa only [q,y0] using prices)) (lift78x181276 q (by simpa only [q,y0] using duo)) y9 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (LF6084 q J75 jf75 (by simpa only [q,y0] using jp75)))) a19 a31 y6 y8 y7 z4 z5 (ugS q bad) (ujR q y1 pos) y3 w0 y4 y2 (ubz q pos) z6 z3 z1 L7 z8
  ·exact uBmB (z:=q) (boost77x241020 q (by simpa only [q,y0] using prices)) (payR4023813001 q (by simpa only [q,y0] using prices)) w2 y5 (BF8012 q band) (BF8013 q band) y9 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (LF6084 q J75 jf75 (by simpa only [q,y0] using jp75)))) a19 a31 y6 y8 y7 z0 z9 z4 z5 (ugS q bad) (ujS q y1 neg) y3 w0 y4 y2 z2 z3 z1 L7 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdf (z:=q) a20 a31 y6 y8 y7 z4 z5 (uf9 q bad) (ujR q y1 pos) y3 y4 y2 (ubz q pos) z6 z3 y5 z7 j1 z8
  ·exact uAdg (z:=q) a20 a31 y6 y8 y7 z0 z9 z4 z5 (uf9 q bad) (ujS q y1 neg) y3 y4 y2 z2 z3 y5 z7 j1 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdh (z:=q) a13 a31 (atom34 q bad) y6 y8 y7 z4 z5 (ujR q y1 pos) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact uAdi (z:=q) a13 a31 (atom34 q bad) y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdj (z:=q) a20 a31 y6 y8 y7 z4 z5 (ugA q bad) (ujR q y1 pos) y3 w0 y4 y2 (ubz q pos) z6 z3 y5 j1 z8
  ·exact uAdk (z:=q) a18 a20 a31 y6 y8 y7 z0 z9 z4 z5 (ugA q bad) (ujS q y1 neg) y3 w0 y4 y2 z2 z3 y5 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdl (z:=q) (atom140972 q gate.crossRear9) (ueI q band.xx) (uAf7 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) a13 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugL q bad) y3 y4 y2 (ubz q pos) z6 z3 y5 z7 j1 z8
  ·exact uAdm (z:=q) (ui6 q ht) y9 p4 (atom140972 q gate.crossRear9) (atom11 q gate.crossFour73) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugL q bad) y3 y4 y2 z2 z3 y5 z7 j1 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdn (z:=q) a13 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugK q bad) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact uAdo (z:=q) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ujS q y1 neg) (ugK q bad) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdp (z:=q) a13 a31 y6 y8 y7 z4 z5 (ugJ q bad) (ujR q y1 pos) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 y5 z1 p4 z8
  ·exact uAdq (z:=q) (payR4023813001 q (by simpa only [q,y0] using prices)) a13 a31 y6 y8 y7 z0 z9 z4 z5 (ugJ q bad) (ujS q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 p4 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmC (z:=q) (ui6 q ht) (payR4023813001 q (by simpa only [q,y0] using prices)) z1 (BF8013 q band) (BF9003 q geo.tr.2) (atom8 q gate.cross15) (guard77x9642 q gate.cross22) (ug9 q b.p12) z0 (uiN q b.p16) (ujf q b.p13) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9002 q geo.tr.1) y9 (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (LF6084 q J75 jf75 (by simpa only [q,y0] using jp75)))) a19 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (ugC q bad) y3 w0 y4 y2 (ubz q pos) z6 z3 y5 L7 z8
  ·exact uBmD (z:=q) (payR4023813001 q (by simpa only [q,y0] using prices)) w2 (uiN q b.p16) (boost77x241020 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) z0 h5 h8 y9 z1 z7 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9034 q band) (BF9022 q band) (by have h76:=rebate.1.1;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h<;>rw[h] at h76;left;change (86016+(4*q.sr+((-21)*q.x15+((-42)*q.x18+84*q.x19))))<=0;dsimp only [q];linarith only [h76];right;change (86016+(4*q.sr+((-24)*q.x10+(48*q.x14+(27*q.x15+(48*q.x17+((-90)*q.x18+84*q.x19)))))))<=0;dsimp only [q];linarith only [h76]) (by obtain⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | d=>obtain⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact(Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,y0] using tp75))) | z=>exact(Or.inr (LF6084 q J75 jf75 (by simpa only [q,y0] using jp75)))) a19 a31 y6 y8 y7 z9 z4 z5 (ujS q y1 neg) (ugC q bad) y3 w0 y4 y2 z2 z6 z3 y5 L7 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmE (z:=q) (udf q b.p15) (udr q b.p10) (atom31 q fine2048) (udt q b.n3) (payR4023813001 q (by simpa only [q,y0] using prices)) a13 y7 z0 z9 z4 z5 (ujR q y1 pos) (ugE q bad) y3 y4 y2 (ubz q pos) z2 y9 z3 y5 z7 L7 p4 p2 z8
  ·exact uBmF (z:=q) (atom31 q fine2048) (udt q b.n3) (payR4023813001 q (by simpa only [q,y0] using prices)) a13 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugE q bad) y3 y4 y2 z2 h8 y9 z3 y5 z7 L7 p4 p2 z8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdQ (z:=q) a19 a31 y6 y8 y7 z0 z9 z4 z5 (ujR q y1 pos) (ugB q bad) y3 y4 y2 z2 y5 z1 j1 p2 z8
  ·exact uAdR (z:=q) a19 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugB q bad) y3 y4 y2 z2 h8 y5 z1 j1 p2 z8
 ·by_contra! bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdC (z:=q) (atom4822 q j6) (atom4824 q j3) (w4 q j3 b.n3) a18 (LF5215 q (by simpa only [q,y0] using spduo)) a20 a31 y6 y8 y7 z4 z5 (ujR q y1 pos) (uhRWide q b.n3 h3) y3 y4 y2 (ubz q pos) z6 z3 y5 z7 j1 z8
  ·exact uAdD (z:=q) (uqA q b.hz) (atom4822 q j6) (atom4824 q j3) (guard77x9640 q gate.nqFour76) (w4 q j3 b.n3) a18 (LF5215 q (by simpa only [q,y0] using spduo)) a20 a31 y6 y8 y7 z0 z4 z5 (ujS q y1 neg) (uhRWide q b.n3 h3) y3 y4 y2 z6 z3 y5 z7 j1 z8
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdE (z:=q) a13 a31 y7 z0 z4 z5 (ujR q y1 pos) (ugj q badL) y3 y4 y2 (ubz q pos) z6 y9 z3 y5 z7 p4 p2 z8
  ·exact uAdF (z:=q) (ui6 q ht) a13 a31 y7 z0 z9 h5 z4 z5 (ujS q y1 neg) (ugj q badL) y3 y4 y2 z2 h8 y9 z3 y5 z7 p4 p2 z8
theorem uCYV {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 2048 d C S74->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C->0<=d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have L6:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
 have y6:=udf q b.p15
 have j8:=ue8 q r.r3
 have y8:=udr q b.p10
 have H3:=ug9 q b.p12
 have w7:=ud8 q r.r0
 have p6:=uen q r.r4
 have y7:=ueo q b.p11
 have z0:=ueR q b.p17
 have w6:=ueE q r.r6
 have z4:=um5 q cut
 have z5:=unN q mn
 have y3:=udW q r.dn
 have L0:=ujr q L6
 have w0:=uf5 q r.tn
 have h4:=ugu q r.ht
 have y4:=udy q r.un
 have H5:=ujs q r.ixn
 have h9:=ufd q r.ha
 have H0:=ufe q r.sn
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have L9:=uiN q b.p16
 have z6:=ud3 q b.p8
 have J5:=ujf q b.p13
 have y9:=ueI q band.xx
 have z3:=ueC q b.p14
 have j5:=ug5 q rfl
 have y5:=udh q b.n0
 have z7:=ueh q b.n1
 have z1:=udt q b.n3
 have S5:=uAx4 q duo
 have p2:=uAAt q prices
 have z8:=uwy q prices
 have J0:=uAgb q duo
 have J2:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdS (z:=q) a10 a19 a31 y6 j8 p6 z4 z5 (ujR q y1 pos) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) h4 y4 h9 H0 y2 (ubz q pos) z3 y5 z7 z1 p2
  ·exact uAdT (z:=q) a10 a19 a31 y6 j8 w7 p6 w6 z4 z5 (ujS q y1 neg) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) h4 y4 h9 H0 y2 z2 z3 y5 z7 z1 p2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdU (z:=q) (atom10 q gate.crossFour68) (ug9 q b.p12) (ueR q b.p17) (ugu q r.ht) (uiN q b.p16) (ujf q b.p13) (uqG q geo.tr.1) a19 a31 y6 y8 y7 z4 z5 (ugb q bad) (ujR q y1 pos) y3 w0 y4 y2 (ubz q pos) z6 z3 z7 z1 p2
  ·exact uBwO (z:=q) (uiy q b.r0) y4 (lift78x181276 q duo) a19 a31 y6 y8 y7 z0 w6 z4 z5 (ugb q bad) (ujS q y1 neg) y3 L0 w0 H5 y2 z2 z3 j5 z7 z1 p2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwP (z:=q) (lift78x181276 q duo) (payR4023813001 q prices) a19 a31 H3 y7 z0 z4 z5 (ujR q y1 pos) y3 L0 w0 y4 y2 (ubz q pos) L9 z6 J5 y9 z3 j5 z7 S5 z8 J0 J2 (u18 q ⟨ht,bad⟩)
  ·exact uBwQ (z:=q) (lift78x181276 q duo) a19 a31 y6 y8 y7 z0 w6 z4 z5 (ujS q y1 neg) y3 w0 y4 H5 y2 z2 y9 z3 z7 S5 z8 J0 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
   have y6:=udf q b.p15
   have j8:=ue8 q r.r3
   have y8:=udr q b.p10
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have z4:=um5 q cut
   have z5:=unN q mn
   have j9:=uft q boost0
   have y3:=udW q r.dn
   have L2:=uiY q bound
   have L3:=uid q gm
   have h9:=ufd q r.ha
   have H6:=ug3 q jn
   have h0:=uge q lm
   have H0:=ufe q r.sn
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have y9:=ueI q band.xx
   have z3:=ueC q b.p14
   have z7:=ueh q b.n1
   have S5:=uAx4 q duo
   have z8:=uwy q prices
   have J0:=uAgb q duo
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwR (z:=q) (ug9 q b.p12) (ueR q b.p17) w6 (uf5 q r.tn) h9 H0 z2 (uiN q b.p16) (ujf q b.p13) (atom180567 q failB) (atom180591 q failB) (BF9002 q geo.tr.1) w7 (ud3 q b.p8) (atom4817 q failB) (atom4818 q bad8) (atom4821 q bad11) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a31 y6 j8 y8 p6 z4 z5 (ujR q y1 pos) j9 y3 L2 L3 H6 h0 y2 y9 z3 z7 S5 z8 J0
   ·exact uBwS (z:=q) (atom791719 q failB) (atom792419 q failB) (atom792422 q failB) (atom4817 q failB) (atom3 q bad4) (atom7 q bad7) a17 a31 y6 j8 w7 p6 w6 z4 z5 (ujS q y1 neg) j9 y3 L2 L3 h9 H6 h0 H0 y2 z2 y9 z3 z7 S5 z8 J0
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have y1:=rebate.1.1
   norm_num at y1
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
   have y6:=udf q b.p15
   have y8:=udr q b.p10
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have z0:=ueR q b.p17
   have w6:=ueE q r.r6
   have z4:=um5 q cut
   have z5:=unN q mn
   have j9:=uft q boost0
   have y3:=udW q r.dn
   have S0:=ulq q jt
   have y4:=udy q r.un
   have H4:=uiE q gn
   have h0:=uge q lm
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z6:=ud3 q b.p8
   have y9:=ueI q band.xx
   have z3:=ueC q b.p14
   have y5:=udh q b.n0
   have L7:=give98 q duo
   have z8:=uwy q prices
   have J0:=uAgb q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwT (z:=q) (atom10 q gate.crossFour68) (ueo q b.p11) (ugu q r.ht) (atom31 q fine2048) (udt q b.n3) (payR4023813001 q prices) a17 a19 a43 y6 y8 w7 p6 z4 z5 (ujR q y1 pos) (ugM q bad) j9 y3 S0 y4 H4 h0 y2 (ubz q pos) z6 y9 z3 y5 L7 z8 J0
   ·exact uBwU (z:=q) (atom10 q gate.crossFour68) (ugu q r.ht) (atom31 q fine2048) (udt q b.n3) (payR4023813001 q prices) a17 a19 a43 y6 y8 w7 z0 w6 z4 z5 (ujS q y1 neg) (ugM q bad) j9 y3 S0 y4 H4 h0 y2 z2 z6 y9 z3 y5 L7 z8 J0
theorem uDfj {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 256 d C S74->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 256 d C->0<=d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have p5:=rebate.1.2
 norm_num at p5
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have y6:=udf q b.p15
 have y8:=udr q b.p10
 have y7:=ueo q b.p11
 have z0:=ueR q b.p17
 have z9:=uiy q b.r0
 have h5:=uiz q b.r3
 have w9:=um2 q cut
 have j0:=upi q mn
 have p3:=uARu q p5
 have w5:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have w2:=ui6 q ht
 have y4:=udy q (le_refl 0)
 have w3:=ueb q band.cap
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have z6:=ud3 q b.p8
 have h8:=uhS q b.p13
 have y9:=ueI q band.xx
 have z3:=ueC q b.p14
 have y5:=udh q b.n0
 have z7:=ueh q b.n1
 have z1:=udt q b.n3
 have G6:=give41 q (by simpa only [q,y0] using prices)
 have H7:=uAwn q (by simpa only [q,y0] using duo)
 have h6:=uAfn q (by simpa only [q,y0] using duo)
 have H8:=uAwp q (by simpa only [q,y0] using duo)
 have D4:=uAxZ q (by simpa only [q,y0] using duo)
 have L1:=uATu q (by simpa only [q,y0] using prices)
 have j4:=uAAs q (by simpa only [q,y0] using prices)
 have J4:=uAyV q (by simpa only [q,y0] using prices)
 have D6:=uAT4 q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmG (z:=q) y5 (uf5 q le_rfl) a19 a29 y6 y8 y7 z0 w9 j0 p3 (ujL q y1 pos) (ugS q bad) y3 y4 w3 y2 z6 y9 z1 G6 h6 j4
  ·exact uBmH (z:=q) z9 z2 y5 (uf5 q le_rfl) a19 a29 y6 y8 y7 z0 w9 j0 p3 (ujM q y1 neg) (ugS q bad) y3 y4 w3 y2 z6 y9 z1 G6 h6 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmI (z:=q) (rate78i6x186289 q duo) (payR3016182000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) z0 (give25 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) (LF6082 q (by simpa only [q,y0] using duo)) y9 (give27 q (by simpa only [q,y0] using prices)) j4 (atom18 q gate.short63) a29 (uAAw q (by simpa only [q,y0] using prices)) (BF9032 q band) a20 y6 y8 y7 w9 j0 p3 (ujL q y1 pos) (uf9 q bad) y3 w2 y4 y2 (ubz q pos) z6 y5 z7 H7 H8
  ·exact uBmJ (z:=q) (uiy q b.r0) (upi q mn) (rate78i6x186289 q duo) (payR3016182000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (uqA q b.hz) (give25 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) (LF6082 q (by simpa only [q,y0] using duo)) y9 (give27 q (by simpa only [q,y0] using prices)) j4 a29 (uAAw q (by simpa only [q,y0] using prices)) (BF9032 q band) a20 y6 y8 y7 z0 w9 p3 (ujM q y1 neg) (uf9 q bad) w5 y3 w2 y4 y2 z6 y5 z7 H7 H8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmL (z:=q) a29 (atom11130 q gate.crossEven73x77) (lift78x231900 q (by simpa only [q,y0] using prices)) (atom12 q gate.cross3) z0 w5 (uiN q b.p16) (LF6185 q (by simpa only [q,y0] using duo)) (usA q geo.tr.2) (u2A q geo.tr.1) (uAFE q band) z7 (LF6137 q (by simpa only [q,y0] using duo)) w3 j4 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 (atom34 q bad) y6 y8 y7 w9 j0 p3 (ujL q y1 pos) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 y5 z1 h6 L1
  ·exact uBmM (z:=q) w5 (lift78x231900 q (by simpa only [q,y0] using prices)) a29 (uf5 q (le_refl 0)) (BF9032 q band) (atom11130 q gate.crossEven73x77) z7 (LF6185 q (by simpa only [q,y0] using duo)) (LF6137 q (by simpa only [q,y0] using duo)) w3 j4 a13 (atom34 q bad) y6 y8 y7 z0 z9 w9 j0 p3 (ujM q y1 neg) y3 w2 y4 y2 z2 y9 z3 y5 z1 h6 L1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmN (z:=q) (atom9 q gate.crossPlus73) (ug9 q b.p12) (ujf q b.p13) z7 (rate78i6x186289 q (by simpa only [q,y0] using duo)) (BF9003 q geo.tr.2) (guard77x9642 q gate.cross22) z9 z2 (uqA q b.hz) (give25 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (BF9032 q band) (atom18 q gate.short63) a29 z0 w5 (uiN q b.p16) (give27 q (by simpa only [q,y0] using prices)) (LF6075 q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) (uAFE q band) (LF6082 q (by simpa only [q,y0] using duo)) y5 (uf5 q le_rfl) a20 y6 y8 y7 w9 j0 p3 (ujL q y1 pos) (ugA q bad) y3 w2 y4 w3 y2 (ubz q pos) z6 y9 H7 h6 H8 j4
  ·exact uBmO (z:=q) z7 (rate78i6x186289 q (by simpa only [q,y0] using duo)) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9032 q band) (atom18 q gate.short63) a29 z9 w5 z2 (give25 q (by simpa only [q,y0] using prices)) (give27 q (by simpa only [q,y0] using prices)) (LF6075 q (by simpa only [q,y0] using prices)) (uCFE q band) (uAFE q band) (LF6082 q (by simpa only [q,y0] using duo)) j0 (uf5 q le_rfl) a20 y6 y8 y7 z0 w9 p3 (ujM q y1 neg) (ugA q bad) y3 w2 y4 w3 y2 z6 y9 y5 H7 h6 H8 j4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmP (z:=q) (boost77x197810 q (by simpa only [q,y0] using prices)) (payR23015258001 q (by simpa only [q,y0] using duo)) (boost77x241084 q (by simpa only [q,y0] using prices)) (payR3016182000 q (by simpa only [q,y0] using prices)) (ueC q b.p14) (guard77x9640 q gate.nqFour76) L1 (atom140972 q gate.crossRear9) a29 w5 (uf5 q (le_refl 0)) (give25 q (by simpa only [q,y0] using prices)) (give27 q (by simpa only [q,y0] using prices)) (uAAw q (by simpa only [q,y0] using prices)) (LF6075 q (by simpa only [q,y0] using prices)) (uCFE q band) (uAFE q band) (LF6180 q (by simpa only [q,y0] using duo)) (LF6082 q (by simpa only [q,y0] using duo)) (atom12 q gate.cross3) (uoP q b.r1) w3 z2 h8 j4 (atom11 q gate.crossFour73) a13 y6 y8 y7 z0 w9 j0 p3 (ujL q y1 pos) (ugL q bad) y3 w2 y4 y2 z6 y9 y5 H7 h6 H8
  ·exact uBmQ (z:=q) (uiy q b.r0) (boost77x197810 q (by simpa only [q,y0] using prices)) (payR23015258001 q (by simpa only [q,y0] using duo)) (boost77x241084 q (by simpa only [q,y0] using prices)) (payR3016182000 q (by simpa only [q,y0] using prices)) (ueC q b.p14) (guard77x9640 q gate.nqFour76) L1 (atom140972 q gate.crossRear9) a29 j0 (uf5 q (le_refl 0)) (give25 q (by simpa only [q,y0] using prices)) (give27 q (by simpa only [q,y0] using prices)) (uAAw q (by simpa only [q,y0] using prices)) (LF6075 q (by simpa only [q,y0] using prices)) (uCFE q band) (uAFE q band) (LF6180 q (by simpa only [q,y0] using duo)) (LF6082 q (by simpa only [q,y0] using duo)) (atom12 q gate.cross3) (uoP q b.r1) w3 z2 h8 j4 (atom11 q gate.crossFour73) a13 y6 y8 y7 z0 w9 p3 (ujM q y1 neg) (ugL q bad) w5 y3 w2 y4 y2 z6 y9 y5 H7 h6 H8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmR (z:=q) (ug9 q b.p12) (uiy q b.r0) (uoP q b.r1) (boost77x241086 q (by simpa only [q,y0] using prices)) (payR3016182000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (lift78x231900 q (by simpa only [q,y0] using prices)) a29 z0 w5 (uf5 q (le_refl 0)) (uiN q b.p16) z7 (atom11130 q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (uAes q band) (uAFE q band) w3 j4 (LF6180 q (by simpa only [q,y0] using duo)) (LF6185 q (by simpa only [q,y0] using duo)) (LF6137 q (by simpa only [q,y0] using duo)) (BF9017 q gate.crossEven75) (atom12 q gate.cross3) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 y6 y8 y7 w9 j0 p3 (ujL q y1 pos) (ugK q bad) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 y5 z1 h6 L1
  ·exact uBmS (z:=q) (ug9 q b.p12) (uoP q b.r1) (uiz q b.r3) (boost77x241086 q (by simpa only [q,y0] using prices)) (payR3016182000 q (by simpa only [q,y0] using prices)) (lift78x231900 q (by simpa only [q,y0] using prices)) a29 w5 (uf5 q (le_refl 0)) (uiN q b.p16) z7 (give25 q (by simpa only [q,y0] using prices)) (give27 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (uAAn q geo.tr.2) (u2A q geo.tr.1) (uAes q band) (uCFE q band) (uAeu q geo.tr.1) (uAFE q band) (BF18176 q gate.crossEven75x77) w3 j4 (LF6180 q (by simpa only [q,y0] using duo)) (LF6185 q (by simpa only [q,y0] using duo)) (LF6137 q (by simpa only [q,y0] using duo)) (BF9017 q gate.crossEven75) (atom12 q gate.cross3) a13 y6 y8 y7 z0 z9 w9 j0 p3 (ujM q y1 neg) (ugK q bad) y3 w2 y4 y2 z2 y9 z3 y5 z1 h6 L1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmT (z:=q) (rate78i6x186289 q duo) (payR3016182000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (LF6180 q (by simpa only [q,y0] using duo)) (lift78x231900 q (by simpa only [q,y0] using prices)) (ug9 q b.p12) z0 z9 w5 (uiN q b.p16) (ujf q b.p13) z7 (LF6082 q (by simpa only [q,y0] using duo)) (LF6185 q (by simpa only [q,y0] using duo)) (BF9032 q band) (BF9062 q band) (BF9002 q geo.tr.1) (atom11130 q gate.crossEven73x77) a29 (LF6137 q (by simpa only [q,y0] using duo)) (atom12 q gate.cross3) w3 j4 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a13 y6 y8 y7 w9 j0 p3 (ujL q y1 pos) (ugJ q bad) y3 w2 y4 y2 (ubz q pos) z6 y9 z3 y5 z1 h6 L1
  ·exact uBmU (z:=q) (rate78i6x186289 q duo) (payR3016182000 q (by simpa only [q,y0] using prices)) (LF6180 q (by simpa only [q,y0] using duo)) (atom11130 q gate.crossEven73x77) (lift78x231900 q (by simpa only [q,y0] using prices)) z7 (LF6082 q (by simpa only [q,y0] using duo)) (LF6185 q (by simpa only [q,y0] using duo)) (uCFE q band) (uAFE q band) a29 w5 (LF6137 q (by simpa only [q,y0] using duo)) (atom12 q gate.cross3) w3 j4 a13 y6 y8 y7 z0 z9 w9 j0 p3 (ujM q y1 neg) (ugJ q bad) y3 w2 y4 y2 z2 y9 z3 y5 z1 h6 L1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmW (z:=q) (payR23015258001 q (by simpa only [q,y0] using duo)) (boost77x241084 q (by simpa only [q,y0] using prices)) (payR3016182000 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) (bandU791414 q band) (boost77x197810 q (by simpa only [q,y0] using prices)) (BF9062 q band) a19 z9 z2 z1 (rate78i6x186289 q duo) (uqA q b.hz) (guard77x9640 q gate.nqFour76) z0 a29 (uiN q b.p16) (LF6082 q (by simpa only [q,y0] using duo)) (LF6075 q (by simpa only [q,y0] using prices)) (give25 q (by simpa only [q,y0] using prices)) w5 (give27 q (by simpa only [q,y0] using prices)) (ug9 q b.p12) (uoP q b.r1) (ujf q b.p13) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9032 q band) (BF9033 q band) w3 j4 (uf5 q le_rfl) a20 y6 y8 y7 w9 j0 p3 (ujL q y1 pos) (ugC q bad) y3 w2 y4 y2 (ubz q pos) z6 y9 y5 H7 h6 H8
  ·exact uBmX (z:=q) (payR23015258001 q (by simpa only [q,y0] using duo)) (boost77x241084 q (by simpa only [q,y0] using prices)) (payR3016182000 q (by simpa only [q,y0] using prices)) (gridBand791129 q band) (boost77x197810 q (by simpa only [q,y0] using prices)) (BF9062 q band) z1 (rate78i6x186289 q duo) a19 (guard77x9642 q gate.cross22) (BF9065 q band) (BF9066 q band) (uqA q b.hz) (give27 q (by simpa only [q,y0] using prices)) (LF6075 q (by simpa only [q,y0] using prices)) (LF6082 q (by simpa only [q,y0] using duo)) (guard77x9640 q gate.nqFour76) (give25 q (by simpa only [q,y0] using prices)) (LF6170 q (by simpa only [q,y0] using duo)) a29 (BF9032 q band) z9 j0 w3 z2 j4 (uf5 q le_rfl) a20 y6 y8 y7 z0 w9 p3 (ujM q y1 neg) (ugC q bad) w5 y3 w2 y4 y2 z6 y9 y5 H7 h6 H8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmY (z:=q) (atom140972 q gate.crossRear9) (payR23015258001 q (by simpa only [q,y0] using duo)) (payR24022529001 q (by simpa only [q,y0] using duo)) (payR3016182000 q (by simpa only [q,y0] using prices)) L1 (LF6137 q (by simpa only [q,y0] using duo)) H8 (LF5193 q (by simpa only [q,y0] using duo)) a13 a29 y7 z0 z9 w9 j0 p3 (ujL q y1 pos) (ugE q bad) y3 y4 y2 (ubz q pos) z2 y9 y5 z1 H7 h6 j4 J4
  ·exact uBmZ (z:=q) (atom140972 q gate.crossRear9) (rate78i6x186289 q duo) (payR3016182000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (ueh q b.n1) L1 (LF6137 q (by simpa only [q,y0] using duo)) H8 (LF5193 q (by simpa only [q,y0] using duo)) a13 a29 y7 z0 z9 h5 w9 j0 p3 (ujM q y1 neg) (ugE q bad) y3 y4 y2 z2 h8 y9 y5 z1 H7 h6 j4 J4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtv (z:=q) (boost77x197810 q (by simpa only [q,y0] using prices)) (payR24022529001 q (by simpa only [q,y0] using duo)) (uqA q b.hz) (uATu q (by simpa only [q,y0] using prices)) y6 y8 z1 a19 a29 y7 z0 z9 w9 j0 p3 (ujL q y1 pos) (ugB q bad) y3 y4 y2 (ubz q pos) z2 y9 y5 D4 j4 J4 D6
  ·exact uBtw (z:=q) (payR23015258001 q (by simpa only [q,y0] using duo)) (payR24022529001 q (by simpa only [q,y0] using duo)) (uqA q b.hz) (uATu q (by simpa only [q,y0] using prices)) z1 a19 a29 y7 z0 z9 h5 w9 j0 p3 (ujM q y1 neg) (ugB q bad) y3 y4 y2 z2 h8 y9 y5 D4 j4 J4 D6
 ·by_contra! bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have j3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBma (z:=q) (atom19 q gate.short41b) (payR23015258001 q (by simpa only [q,y0] using duo)) (payR3016182000 q (by simpa only [q,y0] using prices)) w5 (uqA q b.hz) D6 (atom4822 q j6) (atom4824 q j3) (guard77x9640 q gate.nqFour76) z0 (atom18 q gate.short63) a29 y9 (atom9 q gate.crossPlus73) (w4 q j3 b.n3) (uf5 q le_rfl) (LF5193 q (by simpa only [q,y0] using duo)) (LF5216 q (by simpa only [q,y0] using spduo)) a20 y6 y8 y7 w9 j0 p3 (ujL q y1 pos) (uhRWide q b.n3 h3) y3 w2 y4 y2 (ubz q pos) z6 y5 z7 H7 H8
  ·exact uBmb (z:=q) (atom19 q gate.short41b) (payR23015258001 q (by simpa only [q,y0] using duo)) (payR3016182000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) D6 (atom4822 q j6) (atom4824 q j3) (guard77x9640 q gate.nqFour76) (atom18 q gate.short63) a29 y9 (atom9 q gate.crossPlus73) (w4 q j3 b.n3) (uf5 q le_rfl) (LF5193 q (by simpa only [q,y0] using duo)) (LF5216 q (by simpa only [q,y0] using spduo)) a20 y6 y8 y7 z0 w9 p3 (ujM q y1 neg) (uhRWide q b.n3 h3) w5 y3 w2 y4 y2 z6 y5 z7 H7 H8
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmc (z:=q) (atom140972 q gate.crossRear9) (payR23015258001 q (by simpa only [q,y0] using duo)) (payR24022529001 q (by simpa only [q,y0] using duo)) (payR3016182000 q (by simpa only [q,y0] using prices)) y6 y8 L1 (uAAw q (by simpa only [q,y0] using prices)) (LF6082 q (by simpa only [q,y0] using duo)) (LF6137 q (by simpa only [q,y0] using duo)) w3 z6 a13 a29 y7 z0 z9 w9 j0 p3 (ujL q y1 pos) (ugj q badL) y3 w2 y4 y2 (ubz q pos) z2 y9 y5 z1 H7 h6 j4
  ·exact uBmd (z:=q) (atom11 q gate.crossFour73) (atom140972 q gate.crossRear9) (payR23015258001 q (by simpa only [q,y0] using duo)) (payR24022529001 q (by simpa only [q,y0] using duo)) (payR3016182000 q (by simpa only [q,y0] using prices)) L1 (uAAw q (by simpa only [q,y0] using prices)) (LF6082 q (by simpa only [q,y0] using duo)) (LF6137 q (by simpa only [q,y0] using duo)) w3 a13 a29 y7 z0 z9 h5 w9 j0 p3 (ujM q y1 neg) (ugj q badL) y3 w2 y4 y2 z2 h8 y9 y5 z1 H7 h6 j4
theorem uCYW {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 256 d C S74->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 256 d C->0<=d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have y1:=rebate.1.1
 norm_num at y1
 have p5:=rebate.1.2
 norm_num at p5
 have L6:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a29:=atom29 q fine256
 have y6:=udf q b.p15
 have j8:=ue8 q r.r3
 have y8:=udr q b.p10
 have H3:=ug9 q b.p12
 have w7:=ud8 q r.r0
 have p6:=uen q r.r4
 have y7:=ueo q b.p11
 have z0:=ueR q b.p17
 have w6:=ueE q r.r6
 have w9:=um2 q cut
 have j0:=upi q mn
 have p3:=uARu q p5
 have w5:=uej q band.cc
 have y3:=udW q r.dn
 have L0:=ujr q L6
 have w0:=uf5 q r.tn
 have h4:=ugu q r.ht
 have y4:=udy q r.un
 have H5:=ujs q r.ixn
 have h9:=ufd q r.ha
 have w3:=ueb q band.cap
 have H0:=ufe q r.sn
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have L9:=uiN q b.p16
 have z6:=ud3 q b.p8
 have J5:=ujf q b.p13
 have y9:=ueI q band.xx
 have z3:=ueC q b.p14
 have j5:=ug5 q rfl
 have y5:=udh q b.n0
 have z7:=ueh q b.n1
 have z1:=udt q b.n3
 have H7:=uAwn q duo
 have h6:=uAfn q duo
 have H8:=uAwp q duo
 have D8:=uAw9 q duo
 have D2:=uAxL q duo
 have D3:=uAxM q duo
 have D9:=uAxj q duo
 have j4:=uAAs q prices
 have G0:=uAyL q duo
 have J4:=uAyV q prices
 have S7:=uAzM q duo
 have J7:=uAFG q band
 have K0:=uATc q geo.tr.2
 have J8:=uCFA q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwV (z:=q) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (ugD78a q mv.dn mv.tn (j2 mv.dn bad)) (payR24022529001 q duo) (uiN q b.p16) (ud3 q b.p8) (ujf q b.p13) (uqG q geo.tr.1) (atom11 q gate.crossFour73) y9 (give27 q prices) (give25 q prices) p3 (LF6082 q duo) J7 a10 a19 a29 y6 j8 p6 w9 j0 (ujL q y1 pos) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) h4 y4 h9 w3 H0 y2 (ubz q pos) y5 z7 z1 J4
  ·exact uBwW (z:=q) (ueR q b.p17) (ugD78a q mv.dn mv.tn (j2 mv.dn bad)) (payR24022529001 q duo) (ueC q b.p14) (uCEi q band) (u2A q geo.tr.1) (atom11 q gate.crossFour73) y9 (give27 q prices) (give25 q prices) p3 (LF6082 q duo) J7 a10 a19 a29 y6 j8 w7 p6 w6 w9 j0 (ujM q y1 neg) (ugDOld77 q mv.dn mv.tn (j2 mv.dn bad)) h4 y4 h9 w3 H0 y2 z2 y5 z7 z1 J4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwX (z:=q) a19 y6 y8 y7 z0 w9 j0 (ujL q y1 pos) (ugb q bad) y3 L0 w0 w3 y2 z6 y9 j5 z7 z1 j4
  ·exact uBwY (z:=q) a19 y6 y8 y7 z0 w6 w9 j0 (ujM q y1 neg) (ugb q bad) y3 w0 y4 H5 w3 y2 z2 y9 z7 z1 j4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwZ (z:=q) (uiy q b.r0) (uoP q b.r1) z2 (LF5192 q duo) (LF6082 q duo) J8 H3 L9 J5 (urv q mv.roof.ldeg) (give25 q prices) (uAzJ q prices) J8 a19 a29 y6 y8 y7 z0 w9 j0 p3 (ujL q y1 pos) w5 y3 L0 w0 y4 w3 y2 (ubz q pos) z6 y9 z3 j5 y5 z7 z1 H7 h6 H8 D8 D2 D9 j4 G0 S7 J7 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBwa (z:=q) (LF6075 q prices) (rate78i6x186289 q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using duo)) (uoP q b.r1) (LF6082 q duo) (uiy q b.r0) J7 (BF9033 q band) z1 (uAAw q prices) (LF5192 q duo) (LF5193 q duo) H7 a19 a29 y6 y8 H3 y7 z0 w9 j0 p3 (ujM q y1 neg) w5 y3 L0 w0 y4 w3 y2 (u6I q neg) z2 L9 z6 J5 y9 z3 j5 y5 z7 H8 D2 D3 j4 S7 J8 K0 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have p5:=rebate.1.2
   norm_num at p5
   have a17:=atom17 q failB
   have a29:=atom29 q fine256
   have y6:=udf q b.p15
   have j8:=ue8 q r.r3
   have y8:=udr q b.p10
   have w7:=ud8 q r.r0
   have p6:=uen q r.r4
   have w9:=um2 q cut
   have p3:=uARu q p5
   have j9:=uft q boost0
   have w5:=uej q band.cc
   have y3:=udW q r.dn
   have L2:=uiY q bound
   have L3:=uid q gm
   have H4:=uiE q gn
   have H6:=ug3 q jn
   have S8:=umJ q ln
   have h0:=uge q lm
   have y2:=udX q b.p9
   have z6:=ud3 q b.p8
   have y9:=ueI q band.xx
   have z3:=ueC q b.p14
   have y5:=udh q b.n0
   have z7:=ueh q b.n1
   have z1:=udt q b.n3
   have D8:=uAw9 q duo
   have D2:=uAxL q duo
   have D3:=uAxM q duo
   have D4:=uAxZ q duo
   have D9:=uAxj q duo
   have G0:=uAyL q duo
   have D7:=uAyv q duo
   have S7:=uAzM q duo
   have J7:=uAFG q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwb (z:=q) (uz4 q r.r5) (atom180627 q failB) (payR23015258001 q duo) (payR3016766000 q prices) (atom792431 q failB) (uf5 q r.tn) (atom4817 q failB) (atom4818 q bad8) (LF6082 q duo) (uCFA q geo.tr.1) (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) (give27 q prices) (LF5192 q duo) (ueE q r.r6) (upi q (by have v75:=band.mn;norm_num at v75;exact v75)) (udY q b.p16) (by change (232783872+((-208)*q.x10+((-228)*q.x14+((-253)*q.x15+((-380)*q.x17+(132*q.x18+((-6)*q.x19+((-1040)*q.x4+((-1040)*q.x5+1040*q.x6)))))))))<=0;dsimp only [q];have r75:=ri;unfold ufj qDegree uDegree yDegree at r75;linarith only [r75]) (LF5193 q duo) (uAAs q prices) (ufd q r.ha) (ufe q r.sn) (uCFA q geo.tr.1) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a29 y6 j8 y8 w7 p6 w9 p3 (ujL q y1 pos) j9 w5 y3 L2 L3 H4 H6 h0 y2 z6 y9 z3 y5 z7 z1 D8 D3 D4 D9 G0 D7 S7 J7
   ·exact uBwc (z:=q) (upi q mn) (atom180627 q failB) (payR23015258001 q duo) (payR3016766000 q prices) (atom791729 q failB) (atom792429 q failB) (atom792431 q failB) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (ueE q r.r6) (uk5 q r.r7) (ufd q r.ha) (ufe q r.sn) (udY q b.p16) (uiN q b.p16) (ujf q b.p13) (LF6170 q duo) (BF9032 q band) (BF9062 q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (atom2 q bad3) h0 S7 (atom4817 q failB) (atom4818 q bad8) p6 a29 (uf5 q r.tn) (ueb q band.cap) (atom6 q bad6) (atom7 q bad7) (LF5192 q duo) (atom3 q bad4) a17 y6 j8 y8 w7 w9 p3 (ujM q y1 neg) j9 w5 y3 L2 L3 H6 S8 y2 (u6I q neg) z6 y9 z3 y5 z7 z1 D2 D3
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have y1:=rebate.1.1
   norm_num at y1
   have p5:=rebate.1.2
   norm_num at p5
   have a19:=atom19 q gate.short41b
   have a29:=atom29 q fine256
   have y6:=udf q b.p15
   have y8:=udr q b.p10
   have w7:=ud8 q r.r0
   have y7:=ueo q b.p11
   have z0:=ueR q b.p17
   have w6:=ueE q r.r6
   have w9:=um2 q cut
   have j0:=upi q mn
   have p3:=uARu q p5
   have y3:=udW q r.dn
   have y4:=udy q r.un
   have H6:=ug3 q jn
   have w3:=ueb q band.cap
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z6:=ud3 q b.p8
   have y9:=ueI q band.xx
   have y5:=udh q b.n0
   have z1:=udt q b.n3
   have h6:=uAfn q duo
   have j4:=uAAs q prices
   have D7:=uAyv q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwd (z:=q) (payR23015258001 q duo) (payR3016766000 q prices) (ueC q b.p14) (uAzM q duo) (ue8 q r.r3) (uen q r.r4) w6 (uft q boost0) (ujr q L6) (ufd q r.ha) (ufe q r.sn) z2 (ug5 q rfl) (w1 q fit.range) (ulq q jt) (uge q lm) (uiE q gn) (atom17 q failB) a19 a29 y6 y8 w7 y7 z0 w9 j0 p3 (ujL q y1 pos) (ugM q bad) y3 y4 H6 w3 y2 z6 y9 y5 z1 h6 j4 D7
   ·exact uBwe (z:=q) (payR23015258001 q duo) (ujr q L6) (payR3016766000 q prices) (ueC q b.p14) (ug5 q rfl) (uAzM q duo) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (uf5 q r.tn) (ufd q r.ha) (ufe q r.sn) (w1 q fit.range) (uge q lm) (uiE q gn) (atom17 q failB) a19 a29 y6 y8 w7 z0 w6 w9 j0 p3 (ujM q y1 neg) (ugM q bad) y3 y4 H6 w3 y2 z2 z6 y9 y5 z1 h6 j4 D7
end ProximityPrize.SubmissionBinaryLower.ucl
