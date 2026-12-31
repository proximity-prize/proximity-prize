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
set_option maxHeartbeats 90000000
private theorem useAtom78x5003 (q:Site74) (h:q.x1+3*(q.x4+q.x5)≤348200) : F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))≤0
 linarith only[h]
private theorem useAtom78x5043 (q:Site74) (h:q.x4+q.x5≤20272) : F5043 q:=by
 change ((-20272)+(q.x4+q.x5))≤0
 linarith only[h]
private theorem useAtom78x5156 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))≤2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0≤q.x6) : F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))≤0
 linarith only[h,nn]
private theorem shift76 (d:Line53) (g:ℤ): d.total g 0 0 = d.total g 0 (2*0+0):=by norm_num
theorem uDff {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 16 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 16 d C S74 → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a132:=uuD q mn
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a263:=uAZn q b.s
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a354:=give5 q (by simpa only [q,shift76] using duo)
 have a363:=give14 q (by simpa only [q,shift76] using duo)
 have a597:=uCKJ q (by simpa only [q,shift76] using duo) rfl (by norm_num [q])
 have a692:=uCK7 q (by simpa only [q,shift76] using spduo)
 have a694:=uCK8 q (by simpa only [q,shift76] using duo) rfl
 have a698:=uCLB q (by simpa only [q,shift76] using duo) rfl (by norm_num [q])
 have a890:=uAga q (by simpa only [q,shift76] using duo)
 have a966:=uml q geo.tr.1
 have a1001:=uqG q geo.tr.1
 have a1005:=uyi q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB68 (z:=q) (BF9053 q band) (BF9634 q band) a298 (uCKI q (by simpa only [q,shift76] using duo)) a293 (uqA q b.hz) a134 a327 (BF9011 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6013 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a8 a19 a115 a118 a127 a130 a131 a132 (ujJ q gFee pos) (ugS q bad) a294 a300 a302 a307 a320 a331 a337 a346 a348 a350 a354 a363 a597 a694 a890 a1005
  ·exact uB69 (z:=q) (guard77x9642 q gate.cross22) (BF9053 q band) (BF9634 q band) a298 (uCKI q (by simpa only [q,shift76] using duo)) a293 (uqA q b.hz) a122 a139 a129 a140 a966 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9011 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6013 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a8 a19 a115 a118 a127 a130 a131 a132 a134 (ujK q gFee neg) (ugS q bad) a294 a300 a302 a307 a320 a327 a337 a346 a348 a350 a354 a363 a597 a694 a890 a1005
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7A (z:=q) a122 a129 a139 a345 a597 (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (BF9053 q band) a331 (uCKI q (by simpa only [q,shift76] using duo)) (ui6 q rfl) (atom18 q gate.short63) a293 a1005 a9 a20 a115 a118 a127 a130 a131 a132 a134 (ujJ q gFee pos) (uf9 q bad) a294 a298 a302 a307 a320 a327 a337 a348 a349 a354 a363
  ·exact uB7B (z:=q) a345 a597 (BF9053 q band) a132 (uCKI q (by simpa only [q,shift76] using duo)) (ui6 q rfl) (atom18 q gate.short63) a1005 a9 a20 a115 a118 a127 a130 a131 a134 (ujK q gFee neg) (uf9 q bad) a293 a294 a298 a302 a307 a320 a327 a337 a348 a349 a354 a363
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7C (z:=q) a300 a597 (uAvV q band) a12 a298 (BF9017 q gate.crossEven75) a363 a13 (atom34 q bad) a115 a118 a127 a130 a131 a132 a134 (ujJ q gFee pos) a294 a302 a307 a320 a327 a337 a345 a348 a349 a350 a354 a698 a890
  ·exact uB7D (z:=q) a300 a597 (uAvV q band) a12 a293 a298 (BF9017 q gate.crossEven75) a363 a13 (atom34 q bad) a115 a118 a127 a130 a131 a132 a134 (ujK q gFee neg) a294 a302 a307 a320 a327 a337 a345 a348 a349 a350 a354 a698 a890
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7E (z:=q) a20 a122 a139 a298 (uqA q b.hz) a350 (uCKI q (by simpa only [q,shift76] using duo)) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (BF9053 q band) a8 a19 a115 a118 a127 a130 a131 a132 a134 (ujJ q gFee pos) (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a331 a337 a345 a348 a354 a363 a597 a890 a1005
  ·exact uB7F (z:=q) a298 a350 (uCKI q (by simpa only [q,shift76] using duo)) (uCK9 q (by simpa only [q,shift76] using duo)) (guard77x9642 q gate.cross22) (BF9053 q band) a8 a19 a115 a118 a122 a127 a129 a130 a131 a132 a134 a139 (ujK q gFee neg) (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a337 a345 a348 a354 a363 a597 a890 a1005 a1001
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7G (z:=q) a9 (atom11 q gate.crossFour73) a115 a118 a127 a130 a131 a132 a134 (ujJ q gFee pos) (ugL q bad) a294 a298 a302 a307 a320 a327 a337 a348 a349 a354 a363
  ·exact uB7H (z:=q) a9 (atom11 q gate.crossFour73) a115 a118 a127 a130 a131 a134 (ujK q gFee neg) (ugL q bad) a293 a294 a298 a302 a307 a320 a327 a337 a348 a349 a354 a363
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7I (z:=q) (atom11130 q gate.crossEven73x77) (BF9053 q band) a300 a597 (uAvV q band) a12 (BF9017 q gate.crossEven75) a298 a363 a13 a115 a118 a127 a130 a131 a132 a134 (ujJ q gFee pos) (ugK q bad) a294 a302 a307 a320 a327 a337 a345 a348 a349 a350 a354 a698 a890
  ·exact uB7J (z:=q) (atom11130 q gate.crossEven73x77) (BF9053 q band) a300 a597 (uAvV q band) a12 (BF9017 q gate.crossEven75) a293 a298 a363 a13 a115 a118 a127 a130 a131 a132 a134 (ujK q gFee neg) (ugK q bad) a294 a302 a307 a320 a327 a337 a345 a348 a349 a350 a354 a698 a890
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7K (z:=q) a300 a349 a597 (uAvV q band) a298 a363 a12 a13 a115 a118 a127 a130 a131 a132 a134 (ujJ q gFee pos) (ugJ q bad) a294 a302 a307 a320 a327 a337 a345 a348 a350 a354 a698 a890
  ·exact uB7L (z:=q) a300 a349 a597 (uAvV q band) a293 a298 a363 a12 a13 a115 a118 a127 a130 a131 a132 a134 (ujK q gFee neg) (ugJ q bad) a294 a302 a307 a320 a327 a337 a345 a348 a350 a354 a698 a890
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7M (z:=q) (atom10 q gate.crossFour68) (BF186313 q band) (BF186323 q band) a293 (uqA q b.hz) (uAAn q geo.tr.2) (usA q geo.tr.2) (uCFW q band) (uAeu q geo.tr.1) (BF8004 q geo.tr.2) (BF9053 q band) (BF9634 q band) a298 (uCKI q (by simpa only [q,shift76] using duo)) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6013 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a8 a19 a115 a118 a122 a127 a129 a130 a131 a132 a134 a139 a140 (ujJ q gFee pos) (ugC q bad) a294 a300 a302 a307 a320 a327 a331 a337 a346 a348 a350 a354 a363 a597 a694 a890 a1005 a966
  ·exact uB7N (z:=q) (atom10 q gate.crossFour68) a345 (BF186313 q band) (BF186323 q band) a122 a129 a139 a293 (uqA q b.hz) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFW q band) (BF8004 q geo.tr.2) (BF9053 q band) (BF9634 q band) a298 (uCKI q (by simpa only [q,shift76] using duo)) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6012 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6013 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a8 a19 a115 a118 a127 a130 a131 a132 a134 (ujK q gFee neg) (ugC q bad) a294 a300 a302 a307 a320 a327 a337 a346 a348 a350 a354 a363 a597 a694 a890 a1005
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7O (z:=q) a350 a363 a890 (uCKI q (by simpa only [q,shift76] using duo)) a12 a13 a127 a130 a131 a132 a134 (ujJ q gFee pos) (ugE q bad) a294 a298 a302 a307 a320 (ubz q pos) a327 a337 a345 a348 a354 a597 a698
  ·exact uB7P (z:=q) a127 a132 a134 a350 a890 (uCKI q (by simpa only [q,shift76] using duo)) a12 a13 a130 a131 a140 (ujK q gFee neg) (ugE q bad) a293 a294 a298 a302 a307 a320 a327 a333 a337 a345 a348 a354 a363 a597 a698
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBts (z:=q) a122 a129 a140 a298 (uiN q b.p16) a345 (uqA q b.hz) a350 a363 a890 (usA q geo.tr.2) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF9053 q band) a134 a320 a327 (uCKI q (by simpa only [q,shift76] using duo)) (uCK9 q (by simpa only [q,shift76] using duo)) a8 a19 a115 a118 a127 a130 a131 a132 (ujJ q gFee pos) (ugB q bad) a294 a300 a302 a307 (ubz q pos) a331 a337 a346 a348 a354 a597 a694
  ·exact uBtt (z:=q) a115 a118 a293 a298 a320 (uqA q b.hz) a350 a363 (uCKI q (by simpa only [q,shift76] using duo)) a890 (BF9053 q band) a345 (uCK9 q (by simpa only [q,shift76] using duo)) a8 a19 a127 a130 a131 a132 a134 a139 a140 (ujK q gFee neg) (ugB q bad) a294 a300 a302 a307 a327 a333 a337 a346 a348 a354 a597 a694
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7Q (z:=q) (atom10 q gate.crossFour68) a350 (BF186323 q band) a122 a129 a134 a139 a327 (uiN q b.p16) a345 a597 (atom4823 q badx6) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8004 q geo.tr.2) (BF9053 q band) a130 a19 a8 (ui6 q rfl) (uCKI q (by simpa only [q,shift76] using duo)) (uhRWide q b.n3 badx6) (atom11 q gate.crossFour73) a293 a1005 a9 a20 a115 a118 a127 a131 a132 (ujJ q gFee pos) (ulDWide q b.n3 badx23) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a348 a349 a354 a363 a692
  ·exact uB7R (z:=q) (atom10 q gate.crossFour68) a350 (BF186323 q band) (atom4823 q badx6) (guard77x9640 q gate.nqFour76) a9 (uqA q b.hz) (uCFW q band) (BF9053 q band) (BF9634 q band) a131 a19 a345 a363 a597 a8 (ui6 q rfl) (uhRWide q b.n3 badx6) (atom11 q gate.crossFour73) a331 a1005 a20 a115 a118 a127 a130 a132 a134 (ujK q gFee neg) a263 (ulDWide q b.n3 badx23) a293 a294 a298 a302 a307 a320 a327 a337 a348 a349 a354 a692
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7S (z:=q) (atom10 q gate.crossFour68) a115 a118 a134 a327 a350 (ui6 q rfl) (uCKI q (by simpa only [q,shift76] using duo)) a349 a13 a1005 a12 a127 a130 a131 a132 (ujJ q gFee pos) (umf q badR) (ugj q badL) a294 a298 a302 a307 a320 (ubz q pos) a331 a337 a345 a348 a354 a363 a698
  ·exact uB7T (z:=q) (atom10 q gate.crossFour68) a115 a118 a350 (ui6 q rfl) (uCKI q (by simpa only [q,shift76] using duo)) a293 a349 a13 a890 a1005 a12 a127 a130 a131 a132 a134 a140 (ujK q gFee neg) (umf q badR) (ugj q badL) a294 a298 a302 a307 a320 a327 a333 a337 a345 a348 a354 a363 a698
theorem uCYS {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 16 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 16 d C S74 → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 16 d C → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a43:=atom43 q fit.area
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a131:=up9 q cut
 have a132:=uuD q mn
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a354:=give5 q duo
 have a363:=give14 q duo
 have a596:=uCKI q duo
 have a630:=uAw7 q duo
 have a695:=uCK9 q duo
 have a890:=uAga q duo
 have a991:=uyj q geo.tr.1
 have a1047:=uCE9 q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBv2 (z:=q) (atom9 q gate.crossPlus73) (atom35 q fit.volume) a115 a118 a127 a293 a305 a313 (BF9053 q band) (atom11 q gate.crossFour73) a125 a126 a130 a131 a132 a133 (ujJ q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a307 a320 a327 a331 a337 a348 a349 a350 a354 a363
  ·exact uBv3 (z:=q) (atom9 q gate.crossPlus73) (atom35 q fit.volume) a115 a118 a331 (BF9053 q band) (atom11 q gate.crossFour73) a125 a126 a130 a131 a133 (ujK q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 a320 a327 a337 a348 a349 a350 a354 a363
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBv4 (z:=q) a8 a19 a115 a118 a130 a131 a132 (ujJ q gFee pos) (ugb q bad) a294 a298 a302 a307 a320 (ubz q pos) a337 a349 a350 a354 a363
  ·exact uBv5 (z:=q) a8 a19 a115 a118 a127 a130 a131 a133 (ujK q gFee neg) (ugb q bad) a293 a294 a297 a302 a304 a307 a320 a327 a337 a346 a349 a350 a354 a363
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBv6 (z:=q) a19 (unh q r.bn) (ui6 q ht) a302 a354 a363 (LF6256 q prices) (guard77x9640 q gate.nqFour76) (BF9053 q band) a43 a115 a118 a127 a130 a131 a132 (ujJ q gFee pos) a294 a297 a298 a307 a320 a331 a337 a346 a348 a350 a596 a630 a695 a890 (u18 q ⟨ht,bad⟩)
  ·exact uBv7 (z:=q) a19 (uiy q b.r0) (unh q r.bn) (ui6 q ht) a354 a363 (LF6256 q prices) (guard77x9640 q gate.nqFour76) (BF9053 q band) a43 a115 a118 a122 a127 a130 a131 a132 a133 a138 (ujK q gFee neg) a294 a298 a302 a304 a307 a320 a327 a337 a348 a350 a596 a630 a695 a890 a991 a1047 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a8:=atom8 q gate.cross15
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a131:=up9 q cut
   have a132:=uuD q mn
   have a133:=ueE q r.r6
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a304:=ujs q r.ixn
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a354:=give5 q duo
   have a363:=give14 q duo
   have a366:=give17 q duo
   have a630:=uAw7 q duo
   have a643:=uAxE q duo
   have a1005:=uyi q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBv8 (z:=q) (BF186313 q band) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) (BF9634 q band) (useAtom78x5003 q fit.range) (uiE q gn) (atom12 q gate.cross3) (atom0 q bad5) (LF6166 q prices) (LF6256 q prices) (uf5 q r.tn) (LF6177 q prices) (by change ((-1)*q.db+q.du)≤0;dsimp only [q];linarith only [bound]) (atom4819 q bad9) a304 (umJ q ln) (BF9011 q band) (atom4 q bad2) (LF5140 q prices) (atom5 q bad0) a8 a10 a17 a19 a115 a117 a118 a125 a126 a127 a130 a131 a132 a133 (ujJ q gFee pos) a284 a285 a294 a296 a302 a306 a307 a312 a320 a327 a331 a337 a348 a350 a354 a363 a366 a630 a643 a1005
   ·exact uBv9 (z:=q) (BF186313 q band) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (BF9053 q band) (BF9634 q band) (uiy q b.r0) (useAtom78x5003 q fit.range) (atom12 q gate.cross3) (atom0 q bad5) (LF6166 q prices) (LF6256 q prices) (uf5 q r.tn) (LF6177 q prices) (by change ((-1)*q.db+q.du)≤0;dsimp only [q];linarith only [bound]) (atom4819 q bad9) a117 (umJ q ln) (BF9011 q band) (atom4 q bad2) (LF5140 q prices) (atom5 q bad0) a8 a10 a17 a19 a115 a118 a125 a126 a127 a130 a131 a132 a133 (ujK q gFee neg) a284 a285 a294 a296 a302 a303 a304 a306 a307 a312 a320 a327 a331 a337 a348 a350 a354 a363 a366 a630 a643 a1005
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a8:=atom8 q gate.cross15
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a116:=uADq q r.hb
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a131:=up9 q cut
   have a132:=uuD q mn
   have a133:=ueE q r.r6
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a304:=ujs q r.ixn
   have a305:=ufd q r.ha
   have a311:=umJ q ln
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a354:=give5 q duo
   have a363:=give14 q duo
   have a366:=give17 q duo
   have a643:=uAxE q duo
   have a890:=uAga q duo
   have a1005:=uyi q band
   have a1048:=uAvX q band
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwA (z:=q) (guard77x9640 q gate.nqFour76) (ue8 q r.r3) (LF6166 q prices) (ueb q band.cap) (useAtom78x5003 q fit.range) (ug3 q jn) a10 a17 a19 a43 a115 a118 a125 a126 a127 a130 a131 a132 a133 (ujJ q gFee pos) (ugM q bad) a284 a285 a294 a299 a302 a303 a305 a311 a312 a313 a320 (ubz q pos) a327 a331 a337 a348 a350 a354 a363 a366 a643 a890 a1005
   ·exact uBwB (z:=q) (guard77x9640 q gate.nqFour76) (uej q band.cc) (LF6177 q prices) (ue8 q r.r3) (LF6166 q prices) a1005 (ueb q band.cap) a331 (useAtom78x5003 q fit.range) (ug3 q jn) a8 a10 a17 a19 a115 a116 a118 a125 a126 a127 a130 a131 a132 a133 (ujK q gFee neg) (ugM q bad) a284 a285 a294 a299 a301 a302 a303 a304 a305 a311 a312 a313 a320 a327 a337 a348 a350 a354 a363 a366 a643 a890 a1048
theorem uDfg {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d → 0≤d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 2048 d C S74 → 0≤d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C → 0≤d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a245:=uAR2 q mFee
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a400:=give54 q (by simpa only [q,shift76] using prices)
 have a490:=uCI4 q (by simpa only [q,shift76] using duo) rfl
 have a741:=uAf7 q (by simpa only [q,shift76] using prices)
 have a833:=uAAt q (by simpa only [q,shift76] using prices)
 have a889:=uwy q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7U (z:=q) a348 (LF6085 q (by simpa only [q,shift76] using duo)) a8 a19 a31 a115 a118 a127 a204 a205 (ugS q bad) a245 (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a337 a341 a346 a350 a490 a889
  ·exact uB7V (z:=q) a331 a348 (LF6085 q (by simpa only [q,shift76] using duo)) a8 a19 a31 a115 a118 a127 a130 a134 a204 a205 (ugS q bad) a245 (ujS q gFee neg) a294 a298 a302 a320 a327 a337 a341 a346 a350 a490 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdf (z:=q) a20 a31 a115 a118 a127 a204 a205 (uf9 q bad) (ujR q gFee pos) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdg (z:=q) a20 a31 a115 a118 a127 a130 a134 a204 a205 (uf9 q bad) (ujS q gFee neg) a294 a302 a320 a327 a341 a348 a349 a400 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdh (z:=q) a13 a31 (atom34 q bad) a115 a118 a127 a204 a205 (ujR q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdi (z:=q) a13 a31 (atom34 q bad) a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdj (z:=q) a20 a31 a115 a118 a127 a204 a205 (ugA q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a348 a400 a889
  ·exact uAdk (z:=q) a18 a20 a31 a115 a118 a127 a130 a134 a204 a205 (ugA q bad) (ujS q gFee neg) a294 a298 a302 a320 a327 a341 a348 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdl (z:=q) (atom11 q gate.crossFour73) a13 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugL q bad) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdm (z:=q) a337 a741 (atom140972 q gate.crossRear9) (atom11 q gate.crossFour73) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugL q bad) a294 a302 a320 a327 a341 a348 a349 a400 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdn (z:=q) a13 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugK q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdo (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugK q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdp (z:=q) a13 a31 a115 a118 a127 a204 a205 (ugJ q bad) (ujR q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdq (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ugJ q bad) (ujS q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB7W (z:=q) a19 a20 a298 (LF6085 q (by simpa only [q,shift76] using duo)) a9 a10 a31 a115 a118 a127 a204 a205 a245 (ujR q gFee pos) (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a346 a348 a490 a889
  ·exact uB7X (z:=q) a19 a20 a298 (LF6085 q (by simpa only [q,shift76] using duo)) a9 a10 a31 a115 a118 a127 a130 a204 a205 a245 (ujS q gFee neg) (ugC q bad) a294 a300 a302 a320 a331 a337 a341 a346 a348 a490 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtc (z:=q) a13 a31 a127 a130 a134 a204 a205 (ujR q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a341 a348 a349 a741 a833 a889
  ·exact uAtd (z:=q) a13 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a341 a348 a349 a741 a833 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdQ (z:=q) a19 a31 a115 a118 a127 a130 a134 a204 a205 (ujR q gFee pos) (ugB q bad) a294 a302 a320 a327 a348 a350 a400 a833 a889
  ·exact uAdR (z:=q) a19 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a348 a350 a400 a833 a889
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdC (z:=q) (atom4822 q badx23) (atom4824 q bad75) (useAtom78x5156 q bad75 b.n3) a18 (LF5215 q (by simpa only [q,shift76] using spduo)) a20 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (uhRWide q b.n3 badx6) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdD (z:=q) (uqA q b.hz) (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) (useAtom78x5156 q bad75 b.n3) a18 (LF5215 q (by simpa only [q,shift76] using spduo)) a20 a31 a115 a118 a127 a130 a204 a205 (ujS q gFee neg) (uhRWide q b.n3 badx6) a294 a302 a320 a331 a341 a348 a349 a400 a889
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdE (z:=q) a13 a31 a127 a130 a204 a205 (ujR q gFee pos) (ugj q badL) a294 a302 a320 (ubz q pos) a331 a337 a341 a348 a349 a741 a833 a889
  ·exact uAdF (z:=q) a13 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugj q badL) a294 a302 a320 a327 a333 a337 a341 a348 a349 a741 a833 a889
theorem uCYT {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d → 0≤d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 2048 d C S74 → 0≤d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 2048 d C → 0≤d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a204:=um5 q cut
 have a205:=unN q mn
 have a245:=uAR2 q mFee
 have a294:=udW q r.dn
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a400:=give54 q prices
 have a822:=uAyQ q duo
 have a833:=uAAt q prices
 have a889:=uwy q prices
 have a908:=uAgk q prices
 have a934:=uAzB q prices
 have a966:=uml q geo.tr.1
 have a1011:=usA q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdS (z:=q) a10 a19 a31 a115 a117 a126 a204 a205 (ujR q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a349 a350 a833
  ·exact uAdT (z:=q) a10 a19 a31 a115 a117 a125 a126 a133 a204 a205 (ujS q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a833
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdU (z:=q) a19 a31 a115 a118 a127 a204 a205 (ugb q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a349 a350 a833
  ·exact uAtm (z:=q) (atom8 q gate.cross15) (uiy q b.r0) a301 a337 (boost77x241020 q prices) a19 a31 a115 a118 a127 a130 a133 a204 a205 (ugb q bad) (ujS q gFee neg) a294 a298 a302 a304 a320 a327 a341 a349 a350 a833
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwC (z:=q) a31 a118 a127 a130 a204 a205 a245 (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a330 a331 a337 a341 a348 a349 a400 a822 a889 a908 a934 a966 a1011 (uhm q ⟨ht,bad⟩)
  ·exact uBwD (z:=q) a350 (LF6085 q duo) a31 a115 a118 a127 a130 a204 a205 a245 (ujS q gFee neg) a294 a298 a302 a320 a331 a337 a341 a348 a349 a400 a822 a889 a908 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a245:=uAR2 q mFee
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a822:=uAyQ q duo
   have a889:=uwy q prices
   have a908:=uAgk q prices
   have a934:=uAzB q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwE (z:=q) (payJ278200 q prices) (atom4817 q failB) (LF6085 q duo) (atom3 q bad4) (uCLb q prices) (uid q gm) (uf5 q r.tn) (BF9022 q band) a118 (ug9 q b.p12) (uiN q b.p16) a348 a349 (ujf q b.p13) (atom6 q bad6) (ueR q b.p17) a133 (ufd q r.ha) (ufe q r.sn) a327 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (uml q geo.tr.1) (atom2 q bad3) (atom7 q bad7) a17 a31 a115 a117 a125 a126 a204 a205 a245 (ujR q gFee pos) a285 a294 a295 a303 a306 a312 a320 a331 a337 a341 a350 a822 a889 a908 a934
   ·exact uBwF (z:=q) a331 (atom180607 q failB) (payJ278200 q prices) (uf5 q r.tn) (atom180591 q failB) (atom4817 q failB) (LF6085 q duo) (uiE q gn) (ufd q r.ha) (ufe q r.sn) a350 (atom3 q bad4) (uCLb q prices) (uid q gm) (BF9022 q band) (atom6 q bad6) (atom7 q bad7) a17 a31 a115 a117 a118 a125 a126 a133 a204 a205 a245 (ujS q gFee neg) a285 a294 a295 a306 a312 a320 a327 a337 a341 a348 a349 a822 a889 a908
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a245:=uAR2 q mFee
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a491:=uCI5 q duo
   have a889:=uwy q prices
   have a908:=uAgk q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwG (z:=q) (uf5 q r.tn) (LF6085 q duo) (ue8 q r.r3) (uen q r.r4) (ufd q r.ha) (ufe q r.sn) (uAzB q prices) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) (by change (q.x20+(q.x27+(-1)*q.x8))≤0;dsimp only [q];ring_nf <;> norm_num) (uCI4 q duo rfl) (ulq q jt) a10 a17 a31 a115 a118 a125 a127 a204 a205 a245 (ujR q gFee pos) (ugM q bad) a285 a294 a301 a302 a303 a312 a320 (ubz q pos) a331 a337 a341 a348 a350 a491 a889 a908
   ·exact uBwH (z:=q) (ue8 q r.r3) (uen q r.r4) (uf5 q r.tn) (ufd q r.ha) (ufe q r.sn) (useAtom78x5003 q fit.range) (ulq q jt) a10 a17 a31 a115 a118 a125 a130 a133 a204 a205 a245 (ujS q gFee neg) (ugM q bad) a285 a294 a301 a302 a303 a312 a320 a327 a331 a337 a341 a348 a350 a491 a889 a908
theorem uDfh {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d → 0≤d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .psi 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 2048 d C S74 → 0≤d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a400:=give54 q (by simpa only [q,shift76] using prices)
 have a487:=uCI1 q (by simpa only [q,shift76] using duo) rfl
 have a741:=uAf7 q (by simpa only [q,shift76] using prices)
 have a833:=uAAt q (by simpa only [q,shift76] using prices)
 have a889:=uwy q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBl5 (z:=q) (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h <;> rw[h] at h76;left;change (20480+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))≤0;dsimp only [q];linarith only [h76];right;change (20480+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))≤0;dsimp only [q];linarith only [h76]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75)),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75)),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75))⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75)),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75)),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75))⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF6058 q J75 jf75 (by simpa only [q,shift76] using jp75)),⟨(LF6059 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6060 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩⟩))) a8 a19 a31 a115 a118 a127 a204 a205 (ugS q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a346 a350 a487 a889
  ·exact uBl6 (z:=q) (uAZm q (by have hfee:=rebate.1.2;norm_num at hfee;exact hfee) neg) a300 (uqA q b.hz) (guard77x9640 q gate.nqFour76) (rate78i6x186700 q duo) (BF9022 q band) a8 a19 a31 a115 a118 a127 a130 a134 a204 a205 (ugS q bad) (ujS q gFee neg) a294 a298 a302 a320 a327 a341 a346 a350 a487 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdf (z:=q) a20 a31 a115 a118 a127 a204 a205 (uf9 q bad) (ujR q gFee pos) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdg (z:=q) a20 a31 a115 a118 a127 a130 a134 a204 a205 (uf9 q bad) (ujS q gFee neg) a294 a302 a320 a327 a341 a348 a349 a400 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdh (z:=q) a13 a31 (atom34 q bad) a115 a118 a127 a204 a205 (ujR q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdi (z:=q) a13 a31 (atom34 q bad) a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdj (z:=q) a20 a31 a115 a118 a127 a204 a205 (ugA q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a348 a400 a889
  ·exact uAdk (z:=q) a18 a20 a31 a115 a118 a127 a130 a134 a204 a205 (ugA q bad) (ujS q gFee neg) a294 a298 a302 a320 a327 a341 a348 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdl (z:=q) (atom11 q gate.crossFour73) a13 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugL q bad) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdm (z:=q) a337 a741 (atom140972 q gate.crossRear9) (atom11 q gate.crossFour73) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugL q bad) a294 a302 a320 a327 a341 a348 a349 a400 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdn (z:=q) a13 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugK q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdo (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugK q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdp (z:=q) a13 a31 a115 a118 a127 a204 a205 (ugJ q bad) (ujR q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdq (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ugJ q bad) (ujS q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBl7 (z:=q) a20 a337 (boost77x241073 q (by simpa only [q,shift76] using duo)) (BF9003 q geo.tr.2) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (ug9 q b.p12) a130 a31 a8 (ujf q b.p13) (uiN q b.p16) (BF9002 q geo.tr.1) a9 a10 a19 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a346 a348 a487 a889
  ·exact uBl8 (z:=q) a20 a298 a31 a331 a8 a350 (by have h76:=rebate.1.2;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h <;> rw[h] at h76;left;change (20480+(2*q.mix+((-5)*q.x15+((-4)*q.x18+14*q.x19))))≤0;dsimp only [q];linarith only [h76];right;change (20480+(2*q.mix+((-4)*q.x10+(8*q.x14+(3*q.x15+(8*q.x17+((-12)*q.x18+14*q.x19)))))))≤0;dsimp only [q];linarith only [h76]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75)),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75)),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) (by simpa only [q,shift76] using jp75))⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75)),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75)),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) (by simpa only [q,shift76] using jp75))⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF6058 q J75 jf75 (by simpa only [q,shift76] using jp75)),⟨(LF6059 q J75 jf75 (by simpa only [q,shift76] using jp75)),(LF6060 q J75 jf75 (by simpa only [q,shift76] using jp75))⟩⟩))) a9 a10 a19 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugC q bad) a294 a300 a302 a320 a327 a341 a346 a348 a487 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAtc (z:=q) a13 a31 a127 a130 a134 a204 a205 (ujR q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a341 a348 a349 a741 a833 a889
  ·exact uAtd (z:=q) a13 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a341 a348 a349 a741 a833 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdQ (z:=q) a19 a31 a115 a118 a127 a130 a134 a204 a205 (ujR q gFee pos) (ugB q bad) a294 a302 a320 a327 a348 a350 a400 a833 a889
  ·exact uAdR (z:=q) a19 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a348 a350 a400 a833 a889
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdC (z:=q) (atom4822 q badx23) (atom4824 q bad75) (useAtom78x5156 q bad75 b.n3) a18 (LF5215 q (by simpa only [q,shift76] using spduo)) a20 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (uhRWide q b.n3 badx6) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdD (z:=q) (uqA q b.hz) (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) (useAtom78x5156 q bad75 b.n3) a18 (LF5215 q (by simpa only [q,shift76] using spduo)) a20 a31 a115 a118 a127 a130 a204 a205 (ujS q gFee neg) (uhRWide q b.n3 badx6) a294 a302 a320 a331 a341 a348 a349 a400 a889
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdE (z:=q) a13 a31 a127 a130 a204 a205 (ujR q gFee pos) (ugj q badL) a294 a302 a320 (ubz q pos) a331 a337 a341 a348 a349 a741 a833 a889
  ·exact uAdF (z:=q) a13 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugj q badL) a294 a302 a320 a327 a333 a337 a341 a348 a349 a741 a833 a889
theorem uCYU {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d → 0≤d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .psi ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .psi 2048 d C S74 → 0≤d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .psi 2048 d C → 0≤d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
 have a114:=urv q r.r2
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a204:=um5 q cut
 have a205:=unN q mn
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a655:=uAxH q duo
 have a708:=uAxd q duo
 have a833:=uAAt q prices
 have a889:=uwy q prices
 have a966:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdS (z:=q) a10 a19 a31 a115 a117 a126 a204 a205 (ujR q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a349 a350 a833
  ·exact uAdT (z:=q) a10 a19 a31 a115 a117 a125 a126 a133 a204 a205 (ujS q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a833
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdU (z:=q) a19 a31 a115 a118 a127 a204 a205 (ugb q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a349 a350 a833
  ·exact uAtm (z:=q) (atom8 q gate.cross15) (uiy q b.r0) a301 a337 (boost77x241020 q prices) a19 a31 a115 a118 a127 a130 a133 a204 a205 (ugb q bad) (ujS q gFee neg) a294 a298 a302 a304 a320 a327 a341 a349 a350 a833
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwI (z:=q) (LF5191 q duo) a348 a350 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (give54 q prices) a31 a114 a118 a122 a130 a204 a205 (uAZl q mFee pos) (ujR q gFee pos) a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a349 a655 a708 a833 a889 a966 (uhm q ⟨ht,bad⟩)
  ·exact uBwJ (z:=q) (lift78x181271 q duo) (lift20x238640 q prices) (uiz q b.r3) (uhS q b.p13) (u3s q boostT) (give54 q prices) (uCLb q prices) (BF9003 q geo.tr.2) (BF9022 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF6058 q J75 jf75 jp75),⟨(LF6059 q J75 jf75 jp75),(LF6060 q J75 jf75 jp75)⟩⟩))) (uiy q b.r0) (LF5191 q duo) a348 a350 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) a31 a115 a118 a127 a130 a133 a204 a205 (uAZm q mFee neg) (ujS q gFee neg) a294 a297 a298 a302 a304 a320 a327 a337 a341 a346 a349 a655 a708 a833 a889 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a275:=ury q ri
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a655:=uAxH q duo
   have a706:=uAxb q duo
   have a708:=uAxd q duo
   have a780:=uCLb q prices
   have a889:=uwy q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwK (z:=q) (uf5 q r.tn) a349 (atom180591 q failB) (atom180607 q failB) (lift78x181271 q duo) (lift20x238640 q prices) (uAgk q prices) (atom4817 q failB) a780 (BF9022 q band) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF6058 q J75 jf75 jp75),⟨(LF6059 q J75 jf75 jp75),(LF6060 q J75 jf75 jp75)⟩⟩))) a118 (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) a708 (LF5191 q duo) (umJ q ln) (atom3 q bad4) (ueR q b.p17) a133 (uiy q b.r0) a327 (uml q geo.tr.1) (atom6 q bad6) (atom7 q bad7) a17 a31 a115 a117 a125 a126 a204 a205 (uAZl q mFee pos) (ujR q gFee pos) a275 a285 a294 a295 a296 a306 a312 a320 a331 a337 a341 a348 a350 a655 a889
   ·exact uBwL (z:=q) (atom180591 q failB) (atom180607 q failB) (lift78x181271 q duo) (atom4817 q failB) a331 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => exact (Or.inl ⟨(LF6052 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),⟨(LF6053 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75),(LF6054 q J75 (by dsimp only [q];linarith only[je75 rfl,min75]) jp75)⟩⟩) | d => exact (Or.inr (Or.inl ⟨(LF6055 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),⟨(LF6056 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75),(LF6057 q J75 (by dsimp only [q];linarith only[jd75 rfl,min75]) jp75)⟩⟩)) | z => exact (Or.inr (Or.inr ⟨(LF6058 q J75 jf75 jp75),⟨(LF6059 q J75 jf75 jp75),(LF6060 q J75 jf75 jp75)⟩⟩))) (LF5191 q duo) (umJ q ln) (atom6 q bad6) a31 (uf5 q r.tn) a350 (uAgk q prices) (BF8013 q band) (atom3 q bad4) a17 a115 a117 a118 a125 a126 a133 a204 a205 (uAZm q mFee neg) (ujS q gFee neg) a285 a294 a295 a296 a306 a312 a320 a327 a337 a341 a348 a349 a706 a708 a780 a889
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a488:=uCI2 q duo
   have a706:=uAxb q duo
   have a889:=uwy q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwM (z:=q) (ue8 q r.r3) (uen q r.r4) (ueI q band.xx) (ug5 q rfl) (useAtom78x5003 q fit.range) (uAgk q prices) (uCI1 q duo rfl) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) (ug3 q jn) a10 a17 a31 a115 a118 a125 a127 a204 a205 (uAZl q mFee pos) (ujR q gFee pos) (ugM q bad) a285 a294 a301 a302 a303 a312 a320 (ubz q pos) a331 a341 a348 a350 a488 a706 a889
   ·exact uBwN (z:=q) (ue8 q r.r3) (uen q r.r4) (ufd q r.ha) (ufe q r.sn) (ueI q band.xx) (ug5 q rfl) (useAtom78x5003 q fit.range) (uAgk q prices) (uCI1 q duo rfl) (ug3 q jn) a10 a17 a31 a115 a118 a125 a130 a133 a204 a205 (uAZm q mFee neg) (ujS q gFee neg) (ugM q bad) a285 a294 a301 a302 a303 a312 a320 a327 a331 a341 a348 a350 a488 a706 a889
theorem uDfi {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d → 0≤d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (jw:u1Y 2048 .skip 0 0 (back+0) 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr mix back)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 2048 d C S74 → 0≤d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C → 0≤d.total 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a400:=give54 q (by simpa only [q,shift76] using prices)
 have a444:=give98 q (by simpa only [q,shift76] using duo)
 have a741:=uAf7 q (by simpa only [q,shift76] using prices)
 have a833:=uAAt q (by simpa only [q,shift76] using prices)
 have a889:=uwy q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmA (z:=q) (lift78x181276 q (by simpa only [q,shift76] using duo)) a337 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6084 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a19 a31 a115 a118 a127 a204 a205 (ugS q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a350 a444 a889
  ·exact uBmB (z:=q) a300 a348 (BF8012 q band) (BF8013 q band) a337 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6084 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a19 a31 a115 a118 a127 a130 a134 a204 a205 (ugS q bad) (ujS q gFee neg) a294 a298 a302 a320 a327 a341 a350 a444 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdf (z:=q) a20 a31 a115 a118 a127 a204 a205 (uf9 q bad) (ujR q gFee pos) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdg (z:=q) a20 a31 a115 a118 a127 a130 a134 a204 a205 (uf9 q bad) (ujS q gFee neg) a294 a302 a320 a327 a341 a348 a349 a400 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdh (z:=q) a13 a31 (atom34 q bad) a115 a118 a127 a204 a205 (ujR q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdi (z:=q) a13 a31 (atom34 q bad) a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdj (z:=q) a20 a31 a115 a118 a127 a204 a205 (ugA q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a348 a400 a889
  ·exact uAdk (z:=q) a18 a20 a31 a115 a118 a127 a130 a134 a204 a205 (ugA q bad) (ujS q gFee neg) a294 a298 a302 a320 a327 a341 a348 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdl (z:=q) (atom11 q gate.crossFour73) a13 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugL q bad) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdm (z:=q) a337 a741 (atom140972 q gate.crossRear9) (atom11 q gate.crossFour73) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugL q bad) a294 a302 a320 a327 a341 a348 a349 a400 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdn (z:=q) a13 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugK q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdo (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ujS q gFee neg) (ugK q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdp (z:=q) a13 a31 a115 a118 a127 a204 a205 (ugJ q bad) (ujR q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a741 a889
  ·exact uAdq (z:=q) a13 a31 a115 a118 a127 a130 a134 a204 a205 (ugJ q bad) (ujS q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a741 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmC (z:=q) a350 (BF8013 q band) (BF9003 q geo.tr.2) (atom8 q gate.cross15) (guard77x9642 q gate.cross22) (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9002 q geo.tr.1) a337 (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6084 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a19 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (ugC q bad) a294 a298 a302 a320 (ubz q pos) a331 a341 a348 a444 a889
  ·exact uBmD (z:=q) a300 (uiN q b.p16) (boost77x241020 q (by simpa only [q,shift76] using prices)) (uqA q b.hz) (guard77x9640 q gate.nqFour76) a130 a140 a333 a337 a350 a349 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9034 q band) (BF9022 q band) (by have h76:=rebate.1.1;norm_num at h76;rcases max_choice (0:ℚ) (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) with h|h <;> rw[h] at h76;left;change (86016+(4*q.sr+((-21)*q.x15+((-42)*q.x18+84*q.x19))))≤0;dsimp only [q];linarith only [h76];right;change (86016+(4*q.sr+((-24)*q.x10+(48*q.x14+(27*q.x15+(48*q.x17+((-90)*q.x18+84*q.x19)))))))≤0;dsimp only [q];linarith only [h76]) (by obtain ⟨m75,J75,⟨jf75,⟨c75,min75,_,_,je75,jd75,_⟩,tr75⟩,jp75⟩:=jw;norm_num at min75;cases m75 with | e => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | d => obtain ⟨T75,tc75,tp75⟩:=tr75 (by intro h;cases h) rfl;exact (Or.inl (LF6083 q T75 (by dsimp only [q];linarith only[tc75]) (by simpa only [q,shift76] using tp75))) | z => exact (Or.inr (LF6084 q J75 jf75 (by simpa only [q,shift76] using jp75)))) a19 a31 a115 a118 a127 a134 a204 a205 (ujS q gFee neg) (ugC q bad) a294 a298 a302 a320 a327 a331 a341 a348 a444 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmE (z:=q) a13 a127 a130 a134 a204 a205 (ujR q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a341 a348 a349 a444 a741 a833 a889
  ·exact uBmF (z:=q) a13 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a341 a348 a349 a444 a741 a833 a889
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdQ (z:=q) a19 a31 a115 a118 a127 a130 a134 a204 a205 (ujR q gFee pos) (ugB q bad) a294 a302 a320 a327 a348 a350 a400 a833 a889
  ·exact uAdR (z:=q) a19 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a348 a350 a400 a833 a889
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdC (z:=q) (atom4822 q badx23) (atom4824 q bad75) (useAtom78x5156 q bad75 b.n3) a18 (LF5215 q (by simpa only [q,shift76] using spduo)) a20 a31 a115 a118 a127 a204 a205 (ujR q gFee pos) (uhRWide q b.n3 badx6) a294 a302 a320 (ubz q pos) a331 a341 a348 a349 a400 a889
  ·exact uAdD (z:=q) (uqA q b.hz) (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) (useAtom78x5156 q bad75 b.n3) a18 (LF5215 q (by simpa only [q,shift76] using spduo)) a20 a31 a115 a118 a127 a130 a204 a205 (ujS q gFee neg) (uhRWide q b.n3 badx6) a294 a302 a320 a331 a341 a348 a349 a400 a889
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdE (z:=q) a13 a31 a127 a130 a204 a205 (ujR q gFee pos) (ugj q badL) a294 a302 a320 (ubz q pos) a331 a337 a341 a348 a349 a741 a833 a889
  ·exact uAdF (z:=q) a13 a31 a127 a130 a134 a140 a204 a205 (ujS q gFee neg) (ugj q badL) a294 a302 a320 a327 a333 a337 a341 a348 a349 a741 a833 a889
theorem uCYV {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 2048 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 2048 d → 0≤d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 2048 .skip ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .skip 2048 d C S74 → 0≤d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .skip 2048 d C → 0≤d.total 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a204:=um5 q cut
 have a205:=unN q mn
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a776:=uAx4 q duo
 have a833:=uAAt q prices
 have a889:=uwy q prices
 have a891:=uAgb q duo
 have a966:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdS (z:=q) a10 a19 a31 a115 a117 a126 a204 a205 (ujR q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a349 a350 a833
  ·exact uAdT (z:=q) a10 a19 a31 a115 a117 a125 a126 a133 a204 a205 (ujS q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 a327 a341 a348 a349 a350 a833
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uAdU (z:=q) a19 a31 a115 a118 a127 a204 a205 (ugb q bad) (ujR q gFee pos) a294 a298 a302 a320 (ubz q pos) a331 a341 a349 a350 a833
  ·exact uBwO (z:=q) (uiy q b.r0) a302 (lift78x181276 q duo) a19 a31 a115 a118 a127 a130 a133 a204 a205 (ugb q bad) (ujS q gFee neg) a294 a297 a298 a304 a320 a327 a341 a346 a349 a350 a833
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwP (z:=q) a19 a31 a122 a127 a130 a204 a205 (ujR q gFee pos) a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a337 a341 a346 a349 a776 a889 a891 a966 (u18 q ⟨ht,bad⟩)
  ·exact uBwQ (z:=q) (lift78x181276 q duo) a19 a31 a115 a118 a127 a130 a133 a204 a205 (ujS q gFee neg) a294 a298 a302 a304 a320 a327 a337 a341 a349 a776 a889 a891 (u18 q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=atom17 q failB
   have a31:=atom31 q fine2048
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a349:=ueh q b.n1
   have a776:=uAx4 q duo
   have a889:=uwy q prices
   have a891:=uAgb q duo
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwR (z:=q) (ug9 q b.p12) (ueR q b.p17) a133 (uf5 q r.tn) a305 a313 a327 (uiN q b.p16) (ujf q b.p13) (atom180567 q failB) (atom180591 q failB) (BF9002 q geo.tr.1) a125 (ud3 q b.p8) (atom4817 q failB) (atom4818 q bad8) (atom4821 q bad11) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a31 a115 a117 a118 a126 a204 a205 (ujR q gFee pos) a285 a294 a295 a296 a306 a312 a320 a337 a341 a349 a776 a889 a891
   ·exact uBwS (z:=q) (atom4817 q failB) (atom3 q bad4) (atom7 q bad7) a17 a31 a115 a117 a125 a126 a133 a204 a205 (ujS q gFee neg) a285 a294 a295 a296 a305 a306 a312 a313 a320 a327 a337 a341 a349 a776 a889 a891
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have gFee:=rebate.1.1
   norm_num at gFee
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a444:=give98 q duo
   have a889:=uwy q prices
   have a891:=uAgb q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwT (z:=q) a17 a19 a43 a115 a118 a125 a126 a204 a205 (ujR q gFee pos) (ugM q bad) a285 a294 a299 a302 a303 a312 a320 (ubz q pos) a331 a337 a341 a348 a444 a889 a891
   ·exact uBwU (z:=q) a17 a19 a43 a115 a118 a125 a130 a133 a204 a205 (ujS q gFee neg) (ugM q bad) a285 a294 a299 a302 a303 a312 a320 a327 a331 a337 a341 a348 a444 a889 a891
theorem uDfj {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d → 0≤d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 256 d C S74 → 0≤d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Fits60 x z:=by
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,mix,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a160:=um2 q cut
 have a161:=upi q mn
 have a195:=uARu q mFee
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a387:=give41 q (by simpa only [q,shift76] using prices)
 have a549:=uAwn q (by simpa only [q,shift76] using duo)
 have a553:=uAfn q (by simpa only [q,shift76] using duo)
 have a556:=uAwp q (by simpa only [q,shift76] using duo)
 have a704:=uAxZ q (by simpa only [q,shift76] using duo)
 have a738:=uATu q (by simpa only [q,shift76] using prices)
 have a798:=uAAs q (by simpa only [q,shift76] using prices)
 have a831:=uAyV q (by simpa only [q,shift76] using prices)
 have a886:=uAT4 q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmG (z:=q) a348 (uf5 q le_rfl) a19 a29 a115 a118 a127 a130 a160 a161 a195 (ujL q gFee pos) (ugS q bad) a294 a302 a307 a320 a331 a337 a350 a387 a553 a798
  ·exact uBmH (z:=q) a134 a327 a348 (uf5 q le_rfl) a19 a29 a115 a118 a127 a130 a160 a161 a195 (ujM q gFee neg) (ugS q bad) a294 a302 a307 a320 a331 a337 a350 a387 a553 a798
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmI (z:=q) a130 (give25 q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) (LF6082 q (by simpa only [q,shift76] using duo)) a337 (give27 q (by simpa only [q,shift76] using prices)) a798 (atom18 q gate.short63) a29 (uAAw q (by simpa only [q,shift76] using prices)) (BF9032 q band) a20 a115 a118 a127 a160 a161 a195 (ujL q gFee pos) (uf9 q bad) a294 a300 a302 a320 (ubz q pos) a331 a348 a349 a549 a556
  ·exact uBmJ (z:=q) (give25 q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) (LF6082 q (by simpa only [q,shift76] using duo)) a337 (give27 q (by simpa only [q,shift76] using prices)) a798 a29 (uAAw q (by simpa only [q,shift76] using prices)) (BF9032 q band) a20 a115 a118 a127 a130 a160 a195 (ujM q gFee neg) (uf9 q bad) a293 a294 a300 a302 a320 a331 a348 a349 a549 a556
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmL (z:=q) a29 (atom11130 q gate.crossEven73x77) (lift78x231900 q (by simpa only [q,shift76] using prices)) (atom12 q gate.cross3) a130 a293 (uiN q b.p16) (LF6185 q (by simpa only [q,shift76] using duo)) (usA q geo.tr.2) (u2A q geo.tr.1) (uAFE q band) a349 (LF6137 q (by simpa only [q,shift76] using duo)) a307 a798 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) a13 (atom34 q bad) a115 a118 a127 a160 a161 a195 (ujL q gFee pos) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a553 a738
  ·exact uBmM (z:=q) a293 (lift78x231900 q (by simpa only [q,shift76] using prices)) a29 (uf5 q (le_refl 0)) (BF9032 q band) (atom11130 q gate.crossEven73x77) a349 (LF6185 q (by simpa only [q,shift76] using duo)) (LF6137 q (by simpa only [q,shift76] using duo)) a307 a798 a13 (atom34 q bad) a115 a118 a127 a130 a134 a160 a161 a195 (ujM q gFee neg) a294 a300 a302 a320 a327 a337 a341 a348 a350 a553 a738
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmN (z:=q) (atom9 q gate.crossPlus73) (ug9 q b.p12) (ujf q b.p13) a349 (rate78i6x186289 q (by simpa only [q,shift76] using duo)) (BF9003 q geo.tr.2) (guard77x9642 q gate.cross22) a134 a327 (uqA q b.hz) (give25 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (BF9032 q band) (atom18 q gate.short63) a29 a130 a293 (uiN q b.p16) (give27 q (by simpa only [q,shift76] using prices)) (LF6075 q (by simpa only [q,shift76] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) (uAFE q band) (LF6082 q (by simpa only [q,shift76] using duo)) a348 (uf5 q le_rfl) a20 a115 a118 a127 a160 a161 a195 (ujL q gFee pos) (ugA q bad) a294 a300 a302 a307 a320 (ubz q pos) a331 a337 a549 a553 a556 a798
  ·exact uBmO (z:=q) a349 (rate78i6x186289 q (by simpa only [q,shift76] using duo)) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9032 q band) (atom18 q gate.short63) a29 a134 a293 a327 (give25 q (by simpa only [q,shift76] using prices)) (give27 q (by simpa only [q,shift76] using prices)) (LF6075 q (by simpa only [q,shift76] using prices)) (uCFE q band) (uAFE q band) (LF6082 q (by simpa only [q,shift76] using duo)) a161 (uf5 q le_rfl) a20 a115 a118 a127 a130 a160 a195 (ujM q gFee neg) (ugA q bad) a294 a300 a302 a307 a320 a331 a337 a348 a549 a553 a556 a798
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmP (z:=q) a738 (atom140972 q gate.crossRear9) a29 a293 (uf5 q (le_refl 0)) (give25 q (by simpa only [q,shift76] using prices)) (give27 q (by simpa only [q,shift76] using prices)) (uAAw q (by simpa only [q,shift76] using prices)) (LF6075 q (by simpa only [q,shift76] using prices)) (uCFE q band) (uAFE q band) (LF6180 q (by simpa only [q,shift76] using duo)) (LF6082 q (by simpa only [q,shift76] using duo)) (atom12 q gate.cross3) (uoP q b.r1) a307 a327 a333 a798 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a160 a161 a195 (ujL q gFee pos) (ugL q bad) a294 a300 a302 a320 a331 a337 a348 a549 a553 a556
  ·exact uBmQ (z:=q) a738 (atom140972 q gate.crossRear9) a29 a161 (uf5 q (le_refl 0)) (give25 q (by simpa only [q,shift76] using prices)) (give27 q (by simpa only [q,shift76] using prices)) (uAAw q (by simpa only [q,shift76] using prices)) (LF6075 q (by simpa only [q,shift76] using prices)) (uCFE q band) (uAFE q band) (LF6180 q (by simpa only [q,shift76] using duo)) (LF6082 q (by simpa only [q,shift76] using duo)) (atom12 q gate.cross3) (uoP q b.r1) a307 a327 a333 a798 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a160 a195 (ujM q gFee neg) (ugL q bad) a293 a294 a300 a302 a320 a331 a337 a348 a549 a553 a556
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmR (z:=q) (lift78x231900 q (by simpa only [q,shift76] using prices)) a29 a130 a293 (uf5 q (le_refl 0)) (uiN q b.p16) a349 (atom11130 q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (uAes q band) (uAFE q band) a307 a798 (LF6180 q (by simpa only [q,shift76] using duo)) (LF6185 q (by simpa only [q,shift76] using duo)) (LF6137 q (by simpa only [q,shift76] using duo)) (BF9017 q gate.crossEven75) (atom12 q gate.cross3) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) a13 a115 a118 a127 a160 a161 a195 (ujL q gFee pos) (ugK q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a553 a738
  ·exact uBmS (z:=q) (lift78x231900 q (by simpa only [q,shift76] using prices)) a29 a293 (uf5 q (le_refl 0)) (uiN q b.p16) a349 (give25 q (by simpa only [q,shift76] using prices)) (give27 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (uAAn q geo.tr.2) (u2A q geo.tr.1) (uAes q band) (uCFE q band) (uAeu q geo.tr.1) (uAFE q band) (BF18176 q gate.crossEven75x77) a307 a798 (LF6180 q (by simpa only [q,shift76] using duo)) (LF6185 q (by simpa only [q,shift76] using duo)) (LF6137 q (by simpa only [q,shift76] using duo)) (BF9017 q gate.crossEven75) (atom12 q gate.cross3) a13 a115 a118 a127 a130 a134 a160 a161 a195 (ujM q gFee neg) (ugK q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a553 a738
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmT (z:=q) (LF6180 q (by simpa only [q,shift76] using duo)) (lift78x231900 q (by simpa only [q,shift76] using prices)) (ug9 q b.p12) a130 a134 a293 (uiN q b.p16) (ujf q b.p13) a349 (LF6082 q (by simpa only [q,shift76] using duo)) (LF6185 q (by simpa only [q,shift76] using duo)) (BF9032 q band) (BF9062 q band) (BF9002 q geo.tr.1) (atom11130 q gate.crossEven73x77) a29 (LF6137 q (by simpa only [q,shift76] using duo)) (atom12 q gate.cross3) a307 a798 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) a13 a115 a118 a127 a160 a161 a195 (ujL q gFee pos) (ugJ q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a341 a348 a350 a553 a738
  ·exact uBmU (z:=q) (LF6180 q (by simpa only [q,shift76] using duo)) (atom11130 q gate.crossEven73x77) (lift78x231900 q (by simpa only [q,shift76] using prices)) a349 (LF6082 q (by simpa only [q,shift76] using duo)) (LF6185 q (by simpa only [q,shift76] using duo)) (uCFE q band) (uAFE q band) a29 a293 (LF6137 q (by simpa only [q,shift76] using duo)) (atom12 q gate.cross3) a307 a798 a13 a115 a118 a127 a130 a134 a160 a161 a195 (ujM q gFee neg) (ugJ q bad) a294 a300 a302 a320 a327 a337 a341 a348 a350 a553 a738
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmW (z:=q) (boost77x197810 q (by simpa only [q,shift76] using prices)) (BF9062 q band) a19 a134 a327 a350 (rate78i6x186289 q duo) (uqA q b.hz) (guard77x9640 q gate.nqFour76) a130 a29 (uiN q b.p16) (LF6082 q (by simpa only [q,shift76] using duo)) (LF6075 q (by simpa only [q,shift76] using prices)) (give25 q (by simpa only [q,shift76] using prices)) a293 (give27 q (by simpa only [q,shift76] using prices)) (ug9 q b.p12) (uoP q b.r1) (ujf q b.p13) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9032 q band) (BF9033 q band) a307 a798 (uf5 q le_rfl) a20 a115 a118 a127 a160 a161 a195 (ujL q gFee pos) (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a337 a348 a549 a553 a556
  ·exact uBmX (z:=q) (boost77x197810 q (by simpa only [q,shift76] using prices)) (BF9062 q band) a350 (rate78i6x186289 q duo) a19 (guard77x9642 q gate.cross22) (BF9065 q band) (BF9066 q band) (uqA q b.hz) (give27 q (by simpa only [q,shift76] using prices)) (LF6075 q (by simpa only [q,shift76] using prices)) (LF6082 q (by simpa only [q,shift76] using duo)) (guard77x9640 q gate.nqFour76) (give25 q (by simpa only [q,shift76] using prices)) (LF6170 q (by simpa only [q,shift76] using duo)) a29 (BF9032 q band) a134 a161 a307 a327 a798 (uf5 q le_rfl) a20 a115 a118 a127 a130 a160 a195 (ujM q gFee neg) (ugC q bad) a293 a294 a300 a302 a320 a331 a337 a348 a549 a553 a556
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmY (z:=q) a738 (LF6137 q (by simpa only [q,shift76] using duo)) a556 (LF5193 q (by simpa only [q,shift76] using duo)) a13 a29 a127 a130 a134 a160 a161 a195 (ujL q gFee pos) (ugE q bad) a294 a302 a320 (ubz q pos) a327 a337 a348 a350 a549 a553 a798 a831
  ·exact uBmZ (z:=q) a738 (LF6137 q (by simpa only [q,shift76] using duo)) a556 (LF5193 q (by simpa only [q,shift76] using duo)) a13 a29 a127 a130 a134 a140 a160 a161 a195 (ujM q gFee neg) (ugE q bad) a294 a302 a320 a327 a333 a337 a348 a350 a549 a553 a798 a831
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtv (z:=q) a115 a118 a350 a19 a29 a127 a130 a134 a160 a161 a195 (ujL q gFee pos) (ugB q bad) a294 a302 a320 (ubz q pos) a327 a337 a348 a704 a798 a831 a886
  ·exact uBtw (z:=q) a350 a19 a29 a127 a130 a134 a140 a160 a161 a195 (ujM q gFee neg) (ugB q bad) a294 a302 a320 a327 a333 a337 a348 a704 a798 a831 a886
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBma (z:=q) a293 (uqA q b.hz) a886 (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) a130 (atom18 q gate.short63) a29 a337 (atom9 q gate.crossPlus73) (useAtom78x5156 q bad75 b.n3) (uf5 q le_rfl) (LF5193 q (by simpa only [q,shift76] using duo)) (LF5216 q (by simpa only [q,shift76] using spduo)) a20 a115 a118 a127 a160 a161 a195 (ujL q gFee pos) (uhRWide q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a348 a349 a549 a556
  ·exact uBmb (z:=q) (uqA q b.hz) a886 (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) (atom18 q gate.short63) a29 a337 (atom9 q gate.crossPlus73) (useAtom78x5156 q bad75 b.n3) (uf5 q le_rfl) (LF5193 q (by simpa only [q,shift76] using duo)) (LF5216 q (by simpa only [q,shift76] using spduo)) a20 a115 a118 a127 a130 a160 a195 (ujM q gFee neg) (uhRWide q b.n3 badx6) a293 a294 a300 a302 a320 a331 a348 a349 a549 a556
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBmc (z:=q) a115 a118 a738 (uAAw q (by simpa only [q,shift76] using prices)) (LF6082 q (by simpa only [q,shift76] using duo)) (LF6137 q (by simpa only [q,shift76] using duo)) a307 a331 a13 a29 a127 a130 a134 a160 a161 a195 (ujL q gFee pos) (ugj q badL) a294 a300 a302 a320 (ubz q pos) a327 a337 a348 a350 a549 a553 a798
  ·exact uBmd (z:=q) a738 (uAAw q (by simpa only [q,shift76] using prices)) (LF6082 q (by simpa only [q,shift76] using duo)) (LF6137 q (by simpa only [q,shift76] using duo)) a307 a13 a29 a127 a130 a134 a140 a160 a161 a195 (ujM q gFee neg) (ugj q badL) a294 a300 a302 a320 a327 a333 a337 a348 a350 a549 a553 a798
theorem uCYW {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (joint cr xr sr mix:ℚ) (band:Band53 256 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (prices:(∀ d:Line53,ub6 .g 256 d → 0≤d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr))
 (rebate:ujI 256 .aux ((x 18-x 19)/2) (x 15-2*x 19) joint (8*((x 18-x 19)/2)+2*(x 10)-4*(x 17+x 15-x 19)-4*(x 14)) sr mix)
 (spduo:(∀ (d:Line53) (C S74:ℤ),uiA .aux 256 d C S74 → 0≤d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+S74*(x 23)))
 (duo:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤d.total 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr + C*mix)
 :Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have gFee:=rebate.1.1
 norm_num at gFee
 have mFee:=rebate.1.2
 norm_num at mFee
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a29:=atom29 q fine256
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a160:=um2 q cut
 have a161:=upi q mn
 have a195:=uARu q mFee
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a549:=uAwn q duo
 have a553:=uAfn q duo
 have a556:=uAwp q duo
 have a634:=uAw9 q duo
 have a664:=uAxL q duo
 have a666:=uAxM q duo
 have a734:=uAxj q duo
 have a798:=uAAs q prices
 have a813:=uAyL q duo
 have a831:=uAyV q prices
 have a963:=uAzM q duo
 have a973:=uAFG q band
 have a997:=uATc q geo.tr.2
 have a1049:=uCFA q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwV (z:=q) (atom11 q gate.crossFour73) a337 (give27 q prices) (give25 q prices) a195 (LF6082 q duo) a973 a10 a19 a29 a115 a117 a126 a160 a161 (ujL q gFee pos) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 (ubz q pos) a348 a349 a350 a831
  ·exact uBwW (z:=q) (atom11 q gate.crossFour73) a337 (give27 q prices) (give25 q prices) a195 (LF6082 q duo) a973 a10 a19 a29 a115 a117 a125 a126 a133 a160 a161 (ujM q gFee neg) (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a307 a313 a320 a327 a348 a349 a350 a831
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwX (z:=q) a19 a115 a118 a127 a130 a160 a161 (ujL q gFee pos) (ugb q bad) a294 a297 a298 a307 a320 a331 a337 a346 a349 a350 a798
  ·exact uBwY (z:=q) a19 a115 a118 a127 a130 a133 a160 a161 (ujM q gFee neg) (ugb q bad) a294 a298 a302 a304 a307 a320 a327 a337 a349 a350 a798
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBwZ (z:=q) (uiy q b.r0) (uoP q b.r1) a327 (LF5192 q duo) (LF6082 q duo) a1049 a122 a330 a332 (urv q mv.roof.ldeg) (give25 q prices) (uAzJ q prices) a1049 a19 a29 a115 a118 a127 a130 a160 a161 a195 (ujL q gFee pos) a293 a294 a297 a298 a302 a307 a320 (ubz q pos) a331 a337 a341 a346 a348 a349 a350 a549 a553 a556 a634 a664 a734 a798 a813 a963 a973 (uhm q ⟨ht,bad⟩)
  ·exact uBwa (z:=q) (LF6075 q prices) (rate78i6x186289 q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using duo)) (uoP q b.r1) (LF6082 q duo) (uiy q b.r0) a973 (BF9033 q band) a350 (uAAw q prices) (LF5192 q duo) (LF5193 q duo) a549 a19 a29 a115 a118 a122 a127 a130 a160 a161 a195 (ujM q gFee neg) a293 a294 a297 a298 a302 a307 a320 (u6I q neg) a327 a330 a331 a332 a337 a341 a346 a348 a349 a556 a664 a666 a798 a963 a1049 a997 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a17:=atom17 q failB
   have a29:=atom29 q fine256
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a160:=um2 q cut
   have a195:=uARu q mFee
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a312:=uge q lm
   have a320:=udX q b.p9
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a634:=uAw9 q duo
   have a664:=uAxL q duo
   have a666:=uAxM q duo
   have a704:=uAxZ q duo
   have a734:=uAxj q duo
   have a813:=uAyL q duo
   have a903:=uAyv q duo
   have a963:=uAzM q duo
   have a973:=uAFG q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwb (z:=q) (uf5 q r.tn) (atom4817 q failB) (atom4818 q bad8) (LF6082 q duo) (uCFA q geo.tr.1) (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) (give27 q prices) (LF5192 q duo) (ueE q r.r6) (upi q (by have v75:=band.mn;norm_num at v75;exact v75)) (udY q b.p16) (by change (232783872+((-208)*q.x10+((-228)*q.x14+((-253)*q.x15+((-380)*q.x17+(132*q.x18+((-6)*q.x19+((-1040)*q.x4+((-1040)*q.x5+1040*q.x6)))))))))≤0;dsimp only [q];have r75:=ri;unfold ufj qDegree uDegree yDegree at r75;linarith only [r75]) (LF5193 q duo) (uAAs q prices) (ufd q r.ha) (ufe q r.sn) (uCFA q geo.tr.1) (atom2 q bad3) (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a29 a115 a117 a118 a125 a126 a160 a195 (ujL q gFee pos) a285 a293 a294 a295 a296 a303 a306 a312 a320 a331 a337 a341 a348 a349 a350 a634 a666 a704 a734 a813 a903 a963 a973
   ·exact uBwc (z:=q) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (ueE q r.r6) (uk5 q r.r7) (ufd q r.ha) (ufe q r.sn) (udY q b.p16) (uiN q b.p16) (ujf q b.p13) (LF6170 q duo) (BF9032 q band) (BF9062 q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (atom2 q bad3) a312 a963 (atom4817 q failB) (atom4818 q bad8) a126 a29 (uf5 q r.tn) (ueb q band.cap) (atom6 q bad6) (atom7 q bad7) (LF5192 q duo) (atom3 q bad4) a17 a115 a117 a118 a125 a160 a195 (ujM q gFee neg) a285 a293 a294 a295 a296 a306 a311 a320 (u6I q neg) a331 a337 a341 a348 a349 a350 a664 a666
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,mix,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have gFee:=rebate.1.1
   norm_num at gFee
   have mFee:=rebate.1.2
   norm_num at mFee
   have a19:=atom19 q gate.short41b
   have a29:=atom29 q fine256
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a161:=upi q mn
   have a195:=uARu q mFee
   have a294:=udW q r.dn
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a553:=uAfn q duo
   have a798:=uAAs q prices
   have a903:=uAyv q duo
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBwd (z:=q) (ue8 q r.r3) (uen q r.r4) a133 (uft q boost0) (ujr q hoff) (ufd q r.ha) (ufe q r.sn) a327 (ug5 q rfl) (useAtom78x5003 q fit.range) (ulq q jt) (uge q lm) (uiE q gn) (atom17 q failB) a19 a29 a115 a118 a125 a127 a130 a160 a161 a195 (ujL q gFee pos) (ugM q bad) a294 a302 a306 a307 a320 a331 a337 a348 a350 a553 a798 a903
   ·exact uBwe (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (uf5 q r.tn) (ufd q r.ha) (ufe q r.sn) (useAtom78x5003 q fit.range) (uge q lm) (uiE q gn) (atom17 q failB) a19 a29 a115 a118 a125 a130 a133 a160 a161 a195 (ujM q gFee neg) (ugM q bad) a294 a302 a306 a307 a320 a327 a331 a337 a348 a350 a553 a798 a903
end ProximityPrize.SubmissionBinaryLower.ucl
