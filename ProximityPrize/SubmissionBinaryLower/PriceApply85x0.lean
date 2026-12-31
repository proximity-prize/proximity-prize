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
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
private theorem w0 {x t a i:ℚ} (h:0<=x) (g:1640000<144*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 90000000
private theorem w4 (q:Site74) (h:q.x1+3*(q.x4+q.x5)<=348200):F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem H6 (q:Site74) (h:q.x4+q.x5<=20272):F5043 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem w5 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem uDdx {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have y6:=udf q b.p15
 have y9:=udr q b.p10
 have y7:=ueo q b.p11
 have y8:=ueR q b.p17
 have w6:=uiy q b.r0
 have j4:=uiz q b.r3
 have p3:=um4 q cut
 have j2:=unM q mn
 have X1:=u1h q b.cor
 have z4:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have z6:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have y1:=um6 q fee
 have y2:=udX q b.p9
 have z8:=udY q b.p16
 have z1:=ud3 q b.p8
 have p7:=uhS q b.p13
 have z2:=ueC q b.p14
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z5:=udt q b.n3
 have H1:=give57 q (by simpa only [q,y0] using prices)
 have j3:=uATp q (by simpa only [q,y0] using prices)
 have K4:=uCJN q (by simpa only [q,y0] using prices) rfl
 have D4:=uCJd q (by simpa only [q,y0] using prices) rfl
 have L8:=uAxq q (by simpa only [q,y0] using prices)
 have S5:=uCLm q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  exact uBzp (z:=q) (rate78i6x186288 q (by simpa only [q,y0] using prices)) (boost77x241055 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF5155 q (by simpa only [q,y0] using prices)) (half77 q band) (atom8 q gate.cross15) z4 (uqA q b.hz) (uCFb q band) (LF6070 q (by simpa only [q,y0] using prices)) (LF6062 q (by simpa only [q,y0] using prices)) a19 y6 y9 y7 y8 p3 j2 (ugS q bad) y3 z6 y5 y1 y2 z1 z2 z5 H1 j3 L8
 ·by_contra! bad
  exact uBzq (z:=q) (payR3012719000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (atom18 q gate.short63) (LF6062 q (by simpa only [q,y0] using prices)) a20 L8 (BF9010 q band) j3 (uCJe q (by simpa only [q,y0] using prices)) (LF5155 q (by simpa only [q,y0] using prices)) a9 y6 y9 y7 y8 p3 j2 (uf9 q bad) y3 z6 y5 y1 y2 z1 z2 w2 y4 z3 H1 K4 D4
 ·by_contra! bad
  exact uBzr (z:=q) (atom11130 q gate.crossEven73x77) (rate78i6x186288 q (by simpa only [q,y0] using prices)) (unM q mn) (payR3012719000 q (by simpa only [q,y0] using prices)) (ueC q b.p14) (ueh q b.n1) (LF5155 q (by simpa only [q,y0] using prices)) a12 a13 (atom34 q bad) y6 y9 y7 y8 p3 z4 y3 z6 y5 y1 y2 z1 y4 z5 H1 j3 S5
 ·by_contra! bad
  exact uBzs (z:=q) (rate78i6x186288 q prices) (guard77x9640 q gate.nqFour76) z4 (uqA q b.hz) (guard77x9642 q gate.cross22) (boost77x25542 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) y4 z3 (LF6062 q (by simpa only [q,y0] using prices)) (LF5155 q (by simpa only [q,y0] using prices)) (BF9010 q band) (uCJe q (by simpa only [q,y0] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a9 a20 y6 y9 y7 y8 p3 j2 (ugA q bad) y3 z6 y5 y1 y2 z1 z2 w2 H1 j3 D4 L8
 ·by_contra! bad
  exact uBzt (z:=q) (payR3012719000 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) z4 (LF6062 q (by simpa only [q,y0] using prices)) (uCFb q band) (LF5155 q (by simpa only [q,y0] using prices)) a12 (by change ((-1048576)+(1024*q.joint+((-1)*q.x18+q.x19)))<=0;dsimp only [q];linarith only [band.fine512 (by decide)]) (atom11 q gate.crossFour73) a13 y6 y9 y7 y8 p3 j2 (ugL q bad) y3 z6 y5 y1 y2 z1 z2 y4 z3 H1 j3
 ·by_contra! bad
  exact uBzu (z:=q) (payR3012719000 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) z5 (LF5155 q (by simpa only [q,y0] using prices)) (LF6062 q (by simpa only [q,y0] using prices)) (rate78i6x186288 q (by simpa only [q,y0] using prices)) (uCFt q band) (half77 q band) (BF18176 q gate.crossEven75x77) (gridBand791153 q band) (LF6070 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a13 y6 y9 y7 y8 p3 (ugK q bad) z4 y3 z6 y5 y1 y2 z1 z2 y4 z3 j3 L8 S5
 ·by_contra! bad
  exact uBzv (z:=q) (payR3012719000 q (by simpa only [q,y0] using prices)) (LF5155 q (by simpa only [q,y0] using prices)) j2 z4 (rate78i6x186288 q (by simpa only [q,y0] using prices)) (boost77x241055 q (by simpa only [q,y0] using prices)) (half77 q band) (gridBand791153 q band) (atom11130 q gate.crossEven73x77) (LF6062 q (by simpa only [q,y0] using prices)) (LF6070 q (by simpa only [q,y0] using prices)) a12 y6 y9 y7 y8 p3 (ugJ q bad) y3 z6 y5 y1 y2 z1 z2 y4 z5 H1 j3 L8 S5
 ·by_contra! bad
  exact uBzw (z:=q) (atom18 q gate.short63) z4 (rate78i6x186288 q (by simpa only [q,y0] using prices)) (boost77x241055 q (by simpa only [q,y0] using prices)) (half77 q band) (LF6062 q (by simpa only [q,y0] using prices)) (BF9010 q band) a19 a20 y6 y9 y7 y8 p3 j2 (ugC q bad) y3 z6 y5 y1 y2 z1 z2 y4 H1 j3
 ·by_contra! bad
  exact uBzx (z:=q) (atom11130 q gate.crossEven73x77) (rate78i6x186288 q (by simpa only [q,y0] using prices)) (payR3012719000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (LF5155 q (by simpa only [q,y0] using prices)) a13 y7 y8 w6 j4 p3 j2 X1 (ugE q bad) y3 z6 y5 y1 y2 z8 p7 y4 z3 H1 j3 S5
 ·by_contra! bad
  exact uBtA (z:=q) (udf q b.p15) (udr q b.p10) (rate78i6x186288 q (by simpa only [q,y0] using prices)) (LF5155 q (by simpa only [q,y0] using prices)) a19 (LF6070 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) z3 (uCJe q (by simpa only [q,y0] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a12 a13 y7 y8 w6 j4 p3 j2 (ugB q bad) y3 z6 y5 y1 y2 z8 p7 w2 y4 z5 H1 j3 D4
 ·by_contra! bad
  have w8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uBzy (z:=q) (rate78i6x186288 q (by simpa only [q,y0] using prices)) (atom20 q gate.wr72) z4 (uqA q b.hz) (atom4822 q w8) (atom4824 q p5) (guard77x9640 q gate.nqFour76) (boost77x25542 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF5155 q (by simpa only [q,y0] using prices)) (LF6062 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (uCJe q (by simpa only [q,y0] using prices)) (w5 q p5 b.n3) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (LF5157 q (by simpa only [q,y0] using spprices)) a9 y6 y9 y7 y8 p3 j2 (uhRWide q b.n3 h0) y3 z6 y5 y1 y2 z1 z2 w2 y4 z3 H1 K4 D4
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uBzz (z:=q) (atom140972 q gate.crossRear9) (rate78i6x186288 q (by simpa only [q,y0] using prices)) (payR3012719000 q (by simpa only [q,y0] using prices)) (LF5155 q (by simpa only [q,y0] using prices)) a13 y7 y8 w6 j4 p3 j2 (ugj q badL) y3 z6 y5 y1 y2 z8 p7 y4 z3 z5 H1 j3 S5
theorem uCXp {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have a43:=atom43 q fit.area
 have a46:=atom46 q fit.high
 have y6:=udf q b.p15
 have w7:=ue8 q r.r3
 have y9:=udr q b.p10
 have w3:=ud8 q r.r0
 have w9:=uen q r.r4
 have y7:=ueo q b.p11
 have y8:=ueR q b.p17
 have p0:=ueE q r.r6
 have p3:=um4 q cut
 have j2:=unM q mn
 have y3:=udW q r.dn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have j6:=ufd q r.ha
 have j7:=ufe q r.sn
 have y1:=um6 q fee
 have y2:=udX q b.p9
 have z8:=udY q b.p16
 have z1:=ud3 q b.p8
 have z7:=ueI q band.xx
 have z2:=ueC q b.p14
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have H1:=give57 q prices
 have j3:=uATp q prices
 have X4:=uCJe q prices
 have Q1:=uAxG q prices
 have S3:=uAf0 q prices
 have D5:=uAxQ q prices
 have L8:=uAxq q prices
 have S7:=uAgC q prices
 constructor
 ·by_contra! bad
  exact done0 (z:=q) (payR23022137000 q prices) (ugD78a q mv.dn mv.tn (w0 mv.dn bad)) (ugD144 q bad) (uf5 q mv.tn) (give57 q prices) (atom6800011 q gate.new6800011) (ugD77a q mv.dn mv.tn (w0 mv.dn bad)) (boost77x241318 q spprices) (guard77x9640 q gate.nqFour76) (boost77x162574 q prices) (atom11 q gate.crossFour73) (udt q b.n3) (LF6070 q prices) (LF6062 q prices) (LF5155 q prices) (atom10 q gate.crossFour68) a19 j3 (LF5247 q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (BF8033 q band) a9 a46 y6 w7 w3 w9 p0 p3 j2 (ugDOld77 q mv.dn mv.tn (w0 mv.dn bad)) h8 y5 j6 j7 y1 y2 z8 z2 y4 z3 X4 D5
 ·by_contra! bad
  exact done1 (z:=q) (payR23022137000 q prices) (uf5 q mv.tn) (udt q b.n3) (LF5155 q prices) a8 a19 a30 a43 y6 y9 y7 y8 p3 j2 (ugb q bad) y3 y5 y1 y2 z1 z2 z3 D5 L8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done2 (z:=q) (lift78x181003 q prices) (atom19 q gate.short41b) (payR23022137000 q prices) (boost77x241055 q prices) (ugu q r.ht) (payR3012719000 q prices) (LF6062 q prices) (LF6064 q prices) (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) (LF6063 q prices) (uiy q b.r0) z8 (LF6070 q prices) (BF9002 q geo.tr.1) y8 (udt q b.n3) (uCLm q prices) (LF5247 q prices) (ui6 q ht) (uf5 q mv.tn) (LF5155 q prices) (BF8033 q band) a30 y6 y9 y7 p3 j2 y3 y5 y1 y2 z1 z7 z2 y4 z3 H1 j3 Q1 S3 L8 S7 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have y6:=udf q b.p15
   have w7:=ue8 q r.r3
   have y9:=udr q b.p10
   have h7:=ug9 q b.p12
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p0:=ueE q r.r6
   have p3:=um4 q cut
   have j2:=unM q mn
   have j5:=uft q boost0
   have L1:=uiY q bound
   have L2:=uid q gm
   have h9:=ug3 q jn
   have G6:=umJ q ln
   have y1:=um6 q fee
   have y2:=udX q b.p9
   have z8:=udY q b.p16
   have H7:=uiN q b.p16
   have z1:=ud3 q b.p8
   have H0:=ujf q b.p13
   have z7:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have z5:=udt q b.n3
   have j3:=uATp q prices
   have Q1:=uAxG q prices
   have S3:=uAf0 q prices
   have S7:=uAgC q prices
   have H8:=uml q geo.tr.1
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done3 (z:=q) (atom11 q gate.crossFour73) (atom180627 q failB) (payR23022137000 q prices) (payR3012719000 q prices) (atom792431 q failB) (lift78x181003 q prices) (atom2 q bad3) (atom4817 q failB) (ueh q b.n1) (LF6061 q prices) (LF6062 q prices) (LF6063 q prices) (LF6064 q prices) (udW q r.dn) (uge q lm) (uiE q gn) (atom6 q bad6) (atom7 q bad7) (LF5155 q prices) (ufd q r.ha) (ufe q r.sn) (BF8033 q band) (atom3 q bad4) a17 a30 y6 w7 y9 h7 w3 w9 p0 p3 j2 j5 L1 L2 h9 G6 y1 y2 z8 H7 z1 H0 z7 z2 y4 z5 j3 Q1 S3 S7 H8
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=atom10 q gate.crossFour68
   have a43:=atom43 q fit.area
   have y6:=udf q b.p15
   have y9:=udr q b.p10
   have w3:=ud8 q r.r0
   have y7:=ueo q b.p11
   have y8:=ueR q b.p17
   have p3:=um4 q cut
   have j2:=unM q mn
   have y3:=udW q r.dn
   have h8:=ugu q r.ht
   have y5:=udy q r.un
   have h9:=ug3 q jn
   have y1:=um6 q fee
   have y2:=udX q b.p9
   have z1:=ud3 q b.p8
   have z7:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have j3:=uATp q prices
   have S3:=uAf0 q prices
   have D5:=uAxQ q prices
   have S7:=uAgC q prices
   by_contra! bad
   exact done4 (z:=q) (lift78x181003 q prices) (boost77x241055 q prices) (LF5155 q prices) (ue8 q r.r3) (uen q r.r4) (ueE q r.r6) (uft q boost0) (udY q b.p16) (udt q b.n3) (w4 q fit.range) (uge q lm) (uiE q gn) (atom17 q failB) (LF6064 q prices) a10 a43 y6 y9 w3 y7 y8 p3 j2 (ugM q bad) y3 h8 y5 h9 y1 y2 z1 z7 z2 y4 j3 S3 D5 S7
theorem sta128 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have j1:=band.fine (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q j1
 have y6:=udf q b.p15
 have y9:=udr q b.p10
 have h7:=ug9 q b.p12
 have y7:=ueo q b.p11
 have y8:=ueR q b.p17
 have w6:=uiy q b.r0
 have J8:=uoP q b.r1
 have j4:=uiz q b.r3
 have p1:=umS q cut
 have J0:=uoQ q mn
 have z4:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have w1:=uf5 q (le_refl 0)
 have z6:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z9:=ueb q band.cap
 have y1:=um6 q fee
 have y2:=udX q b.p9
 have z8:=udY q b.p16
 have H7:=uiN q b.p16
 have z1:=ud3 q b.p8
 have H0:=ujf q b.p13
 have p7:=uhS q b.p13
 have z7:=ueI q band.xx
 have z2:=ueC q b.p14
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z5:=udt q b.n3
 have j0:=give8 q (by simpa only [q,y0] using prices)
 have H2:=give10 q (by simpa only [q,y0] using prices)
 have H4:=give16 q (by simpa only [q,y0] using prices)
 have L4:=give49 q (by simpa only [q,y0] using prices)
 have X5:=uCKG q (by simpa only [q,y0] using spprices) rfl
 have S4:=uCLj q (by simpa only [q,y0] using prices)
 have C8:=uww q geo.tr.2
 have J4:=u2A q geo.tr.1
 have D9:=uCFX q band
 have Q9:=uAvb q band
 have L5:=uAAm q band
 have J6:=uAet q band
 have K0:=uAvc q band
 have G0:=uCFY q band
 have K1:=uAvd q band
 constructor
 ·by_contra! bad
  exact uBz0 (z:=q) a19 a28 y6 y9 y7 y8 p1 (ugS q bad) z4 y3 w1 y5 z9 y1 y2 z1 y4 z5 j0
 ·by_contra! bad
  exact uBz1 (z:=q) (uqA q b.hz) (payR4023306000 q (by simpa only [q,y0] using prices)) (uAve q band) a18 J6 (BF9050 q band) (BF9020 q band) a20 a28 y6 y9 h7 y7 y8 w6 J8 p1 J0 (uf9 q bad) z4 y3 w1 z6 y5 y1 y2 z8 H7 z1 H0 z2 y4 z3 j0 H2 H4 L4 D9 Q9 L5 J6 J4 C8
 ·by_contra! bad
  exact uBz2 (z:=q) (atom11130 q gate.crossEven73x77) (uiy q b.r0) (uf5 q (le_refl 0)) (udY q b.p16) (ueC q b.p14) (ueh q b.n1) (payR4013868000 q (by simpa only [q,y0] using prices)) a13 a28 (atom34 q bad) y6 y9 y7 y8 p1 z4 y3 z6 y5 z9 y1 y2 z1 y4 z5 j0 S4
 ·by_contra! bad
  exact uBz3 (z:=q) (payR23022141000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (payR4023306000 q (by simpa only [q,y0] using prices)) z6 z9 (rate78i8x149250 q (by simpa only [q,y0] using prices)) (uCGA q band) (BF8048 q band) a18 a20 a28 y6 y9 y7 y8 p1 (ugA q bad) z4 y3 w1 y5 y1 y2 z1 z2 y4 z3 j0 H2 H4 L4 K0 L5
 ·by_contra! bad
  exact uBz4 (z:=q) (ug9 q b.p12) (uiy q b.r0) (uoP q b.r1) (uoQ q mn) (udY q b.p16) (uiN q b.p16) (payR4013868000 q (by simpa only [q,y0] using prices)) (payR4023306000 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (uCEg q band) (uCEh q band) (u2A q geo.tr.1) (uAet q band) (uAev q geo.tr.2) (bandU791329 q band) (bandU791349 q band) (bandU791354 q band) (cut128x792629 q band) (u0O q band) (BF8048 q band) (split145014 q gate.cross145014) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) L5 (atom12 q gate.cross3) a28 w1 z2 z3 H4 D9 (atom11 q gate.crossFour73) a13 y6 y9 y7 y8 p1 (ugL q bad) z4 y3 z6 y5 z9 y1 y2 z1 y4 j0 H2 L4
 ·by_contra! bad
  exact uBz5 (z:=q) (uf5 q (le_refl 0)) (payR4013868000 q (by simpa only [q,y0] using prices)) (payR4023306000 q (by simpa only [q,y0] using prices)) w6 z8 z2 (atom140972 q gate.crossRear9) (boost77x241148 q (by simpa only [q,y0] using spprices)) H2 (atom11130 q gate.crossEven73x77) a13 a28 y6 y9 y7 y8 p1 (ugK q bad) z4 y3 z6 y5 z9 y1 y2 z1 y4 z3 j0 S4
 ·by_contra! bad
  exact uBz6 (z:=q) (atom12 q gate.cross3) (atom140972 q gate.crossRear9) (uf5 q (le_refl 0)) (ueC q b.p14) (payR4013868000 q (by simpa only [q,y0] using prices)) w6 z8 H4 (rate78i8x149250 q (by simpa only [q,y0] using prices)) (uCGA q band) (u0O q band) (BF8048 q band) (BF9039 q band) (lift78x231909 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) a13 a28 y6 y9 y7 y8 p1 (ugJ q bad) z4 y3 z6 y5 z9 y1 y2 z1 y4 z5 j0 S4
 ·by_contra! bad
  exact uBz7 (z:=q) (payR23022141000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (payR4023306000 q (by simpa only [q,y0] using prices)) (uAeq q band) (uAer q band) (cut128x792839 q band) (rect79x794504 q band) z6 (boost77x241271 q (by simpa only [q,y0] using spprices)) (uAez q band) (BF8048 q band) a19 (rate78i8x149250 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9642 q gate.cross22) (BF9058 q band) (rate78i6x186286 q prices) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9028 q band) (BF9039 q band) (BF9048 q band) (row68950 q band) H2 G0 a18 a20 a28 y6 y9 y7 y8 p1 J0 (ugC q bad) z4 y3 w1 y5 y1 y2 z1 z2 y4 z3 j0 H4 L4 G0 L5
 ·by_contra! bad
  exact uBz8 (z:=q) (atom11130 q gate.crossEven73x77) (payR3014733000 q (by simpa only [q,y0] using prices)) (give49 q (by simpa only [q,y0] using prices)) (payR4013868000 q (by simpa only [q,y0] using prices)) (payR4023306000 q (by simpa only [q,y0] using prices)) a13 a28 y7 y8 w6 j4 p1 J0 (ugE q bad) y3 z6 y5 y1 y2 z8 p7 y4 z3 z5 j0 S4
 ·by_contra! bad
  exact uBtB (z:=q) a19 a28 y6 y9 y7 y8 w6 p1 J0 (ugB q bad) y3 y5 y1 y2 z8 y4 z3 z5 j0 L4
 ·by_contra! bad
  have h0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have w8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uBz9 (z:=q) (guard77x9642 q gate.cross22) (atom4822 q w8) (atom4824 q p5) a28 (BF9050 q band) (w5 q p5 b.n3) a18 a9 a20 y6 y9 y7 y8 p1 (ulDWide q b.n3 w8) z4 y3 w1 z6 y5 y1 y2 z1 z7 z2 w2 y4 z3 j0 H2 H4 L4 X5 K1 L5 J6
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uB0A (z:=q) (atom140972 q gate.crossRear9) (payR3014733000 q (by simpa only [q,y0] using prices)) (payR4013868000 q (by simpa only [q,y0] using prices)) z7 (atom11130 q gate.crossEven73x77) (boost77x241148 q (by simpa only [q,y0] using spprices)) (boost77x241322 q (by simpa only [q,y0] using spprices)) L4 (LF5248 q (by simpa only [q,y0] using prices)) a13 a28 y7 y8 w6 j4 p1 J0 (ugj q badL) y3 z6 y5 y1 y2 z8 p7 y4 z3 z5 j0 S4
theorem uCXq {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have j1:=band.fine (by decide)
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
 have a19:=atom19 q gate.short41b
 have a28:=atom28 q j1
 have y6:=udf q b.p15
 have w7:=ue8 q r.r3
 have y9:=udr q b.p10
 have h7:=ug9 q b.p12
 have w3:=ud8 q r.r0
 have w9:=uen q r.r4
 have y7:=ueo q b.p11
 have y8:=ueR q b.p17
 have p0:=ueE q r.r6
 have p1:=umS q cut
 have J0:=uoQ q mn
 have z4:=uej q band.cc
 have y3:=udW q r.dn
 have L6:=ujr q H9
 have w1:=uf5 q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have j6:=ufd q r.ha
 have z9:=ueb q band.cap
 have j7:=ufe q r.sn
 have y1:=um6 q fee
 have y2:=udX q b.p9
 have z8:=udY q b.p16
 have H7:=uiN q b.p16
 have z1:=ud3 q b.p8
 have H0:=ujf q b.p13
 have z7:=ueI q band.xx
 have z2:=ueC q b.p14
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z5:=udt q b.n3
 have j0:=give8 q prices
 have H2:=give10 q prices
 have H4:=give16 q prices
 have L4:=give49 q prices
 have S2:=uAfp q prices
 have X8:=uCKY q prices
 have Q2:=uAxk q prices
 have Q6:=uAy1 q prices
 have H8:=uml q geo.tr.1
 have C2:=uCGA q band
 have K7:=uAez q band
 have C3:=uAFF q band
 have D6:=u0O q band
 constructor
 ·by_contra! bad
  exact done5 (z:=q) (ueR q b.p17) (uoQ q mn) (payR23014770000 q prices) (ugD78a q mv.dn mv.tn (w0 mv.dn bad)) (ugD147 q (w0 mv.dn bad)) (ujr q H9) (uf5 q r.tn) (payR3014733000 q prices) (ug5 q rfl) (give49 q prices) (atom6800006 q gate.new6800006) (atom6800015 q gate.new6800015) (uqG q geo.tr.1) (atom10 q gate.crossFour68) (boost77x241157 q spprices) (uAFF q band) (uAvb q band) (BF8011 q band) (BF9039 q band) (BF9057 q band) (span128x77 q band) (row68950 q band) (BF208008 q band) (gridBand791111 q band) (gridBand791120 q band) (BF9018 q band) (BF9020 q band) (BF9028 q band) (BF9055 q band) (guard77x9640 q gate.nqFour76) z2 D6 (atom11 q gate.crossFour73) y3 z5 H4 (LF5248 q prices) a28 K7 a9 a19 y6 w7 w3 w9 p0 p1 (ugDOld77 q mv.dn mv.tn (w0 mv.dn bad)) z4 h8 y5 j6 z9 j7 y1 y2 z8 y4 z3 j0 H2 X8
 ·by_contra! bad
  exact done6 (z:=q) (give8 q prices) a19 a28 y6 y9 y7 y8 p1 (ugb q bad) z4 y3 L6 z9 y1 y2 z1 w2 z3 z5 H2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done7 (z:=q) (ugu q r.ht) (payR3012009000 q prices) (payR3012012000 q prices) (payR3014733000 q prices) (payR4023306000 q prices) (lift78x181008 q prices) (uCEl q band) (BF9002 q geo.tr.1) (LF6190 q prices) (LF6044 q prices) (uhS q b.p13) H8 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9055 q band) (BF9020 q band) (LF5249 q prices) (uoP q b.r1) (uiy q b.r0) z8 (LF5248 q prices) (ui6 q ht) (LF5250 q prices) a19 a28 y6 y9 h7 y7 y8 p1 J0 z4 y3 L6 w1 y5 z9 y1 y2 H7 z1 H0 z7 z2 w2 y4 z3 z5 j0 H2 H4 L4 S2 Q2 Q6 C2 K7 C3 D6 H8 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have j1:=band.fine (by decide)
   have a17:=atom17 q failB
   have a28:=atom28 q j1
   have y6:=udf q b.p15
   have w7:=ue8 q r.r3
   have y9:=udr q b.p10
   have X0:=uz4 q r.r5
   have h7:=ug9 q b.p12
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p0:=ueE q r.r6
   have p1:=umS q cut
   have j5:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have L1:=uiY q bound
   have L2:=uid q gm
   have H3:=uiE q gn
   have j6:=ufd q r.ha
   have h9:=ug3 q jn
   have h3:=uge q lm
   have j7:=ufe q r.sn
   have y1:=um6 q fee
   have y2:=udX q b.p9
   have z8:=udY q b.p16
   have H7:=uiN q b.p16
   have z1:=ud3 q b.p8
   have H0:=ujf q b.p13
   have z7:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have z3:=ueh q b.n1
   have z5:=udt q b.n3
   have j0:=give8 q prices
   have H2:=give10 q prices
   have H4:=give16 q prices
   have X2:=uCIf q prices
   have S2:=uAfp q prices
   have X6:=uCKR q prices
   have Q2:=uAxk q prices
   have Q6:=uAy1 q prices
   have H8:=uml q geo.tr.1
   have D6:=u0O q band
   have C4:=uCGB q band
   have C5:=uAvi q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done8 (z:=q) (atom180607 q failB) (payR3012009000 q prices) (payR3012012000 q prices) (payR3014733000 q prices) (atom791719 q failB) (atom792422 q failB) (atom792426 q failB) (atom792429 q failB) (atom792431 q failB) (ueR q b.p17) (LF6190 q prices) (atom180567 q failB) (atom180591 q failB) (boost77x241071 q prices) (boost77x241180 q spprices) (uCGA q band) (BF8010 q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (lift78x181008 q prices) (lift78x183008 q prices) (lift78x187008 q prices) (BF208008 q band) (BF9039 q band) (BF9057 q band) (atom2 q bad3) (uADr q r.r1) (uk5 q r.r7) (uf5 q r.tn) (atom4817 q failB) (atom4818 q bad8) (LF6044 q prices) H8 (BF9020 q band) (LF5249 q prices) (uoQ q (by have v75:=band.mn;norm_num at v75;exact v75)) (LF5250 q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (ueb q band.cap) H8 (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a28 y6 w7 y9 X0 h7 w3 w9 p0 p1 j5 z4 y3 L1 L2 H3 j6 h9 h3 j7 y1 y2 z8 H7 z1 H0 z7 z2 y4 z3 z5 j0 H2 H4 X2 S2 X6 Q2 Q6 C4 C5 D6 H8
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have j1:=band.fine (by decide)
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a28:=atom28 q j1
   have y6:=udf q b.p15
   have w7:=ue8 q r.r3
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p0:=ueE q r.r6
   have p1:=umS q cut
   have G5:=unh q r.bn
   have j5:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have S0:=ulq q jt
   have y5:=udy q r.un
   have H3:=uiE q gn
   have j6:=ufd q r.ha
   have z9:=ueb q band.cap
   have h3:=uge q lm
   have j7:=ufe q r.sn
   have y1:=um6 q fee
   have y2:=udX q b.p9
   have z8:=udY q b.p16
   have y4:=udh q b.n0
   have j0:=give8 q prices
   have S2:=uAfp q prices
   by_contra! bad
   exact done9 (z:=q) (udt q b.n3) (w4 q fit.range) (LF5249 q prices) a17 a19 a28 y6 w7 w3 w9 p0 p1 (ugM q bad) G5 j5 z4 y3 S0 y5 H3 j6 z9 h3 j7 y1 y2 z8 y4 j0 S2
theorem uDdy {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
 have y6:=udf q b.p15
 have y9:=udr q b.p10
 have y7:=ueo q b.p11
 have y8:=ueR q b.p17
 have w6:=uiy q b.r0
 have j4:=uiz q b.r3
 have p4:=um5 q cut
 have j9:=unN q mn
 have z4:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have z6:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have y1:=um6 q fee
 have y2:=udX q b.p9
 have z8:=udY q b.p16
 have z1:=ud3 q b.p8
 have p7:=uhS q b.p13
 have z7:=ueI q band.xx
 have z2:=ueC q b.p14
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z5:=udt q b.n3
 have L7:=give58 q (by simpa only [q,y0] using prices)
 have D3:=give71 q (by simpa only [q,y0] using prices)
 have K3:=uCI6 q (by simpa only [q,y0] using prices) rfl
 have K5:=uCLN q (by simpa only [q,y0] using prices) rfl
 have h4:=uAxr q (by simpa only [q,y0] using prices)
 have S6:=uCLn q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  exact uB0B (z:=q) y4 z5 (uf5 q le_rfl) (LF6069 q (by simpa only [q,y0] using prices)) a8 a19 a31 y6 y9 y7 y8 p4 j9 (ugS q bad) y3 z6 y5 y1 y2 z1 z7 z2 w2 D3 K5 h4
 ·by_contra! bad
  exact uB0C (z:=q) (atom18 q gate.short63) (udh q b.n0) (ueh q b.n1) (LF6069 q (by simpa only [q,y0] using prices)) D3 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 a20 a31 y6 y9 y7 y8 p4 j9 (uf9 q bad) y3 z6 y5 y1 y2 z1 z7 z2 w2 L7 K3 h4
 ·by_contra! bad
  exact uB0D (z:=q) (atom11130 q gate.crossEven73x77) (uiy q b.r0) (unN q mn) (atom31 q fine2048) (udY q b.p16) (payR33011009233 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (give58 q (by simpa only [q,y0] using prices)) (LF6069 q (by simpa only [q,y0] using prices)) a12 a13 (atom34 q bad) y6 y9 y7 y8 p4 z4 y3 z6 y5 y1 y2 z1 z7 y4 z5 h4 S6
 ·by_contra! bad
  exact uB0E (z:=q) (atom18 q gate.short63) y4 z3 (uf5 q le_rfl) (LF6069 q (by simpa only [q,y0] using prices)) a20 a31 y6 y9 y7 y8 p4 j9 (ugA q bad) y3 z6 y5 y1 y2 z1 z7 z2 L7 D3 h4
 ·by_contra! bad
  exact uB0F (z:=q) (atom6800000 q gate.new6800000) (atom6800001 q gate.new6800001) a12 z3 (LF6069 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) a13 a31 y6 y9 y7 y8 p4 j9 (ugL q bad) y3 z6 y5 y1 y2 z1 z7 z2 y4 L7 h4
 ·by_contra! bad
  exact uB0G (z:=q) (uiy q b.r0) (unN q mn) (udY q b.p16) (payR33011009233 q (by simpa only [q,y0] using prices)) (atom6800003 q gate.new6800003) a31 L7 (LF6069 q (by simpa only [q,y0] using prices)) a13 y6 y9 y7 y8 p4 (ugK q bad) z4 y3 z6 y5 y1 y2 z1 z7 z2 y4 z3 h4 S6
 ·by_contra! bad
  exact uB0H (z:=q) (uiy q b.r0) (udY q b.p16) (payR33011009233 q (by simpa only [q,y0] using prices)) (atom6800001 q gate.new6800001) (atom6800003 q gate.new6800003) a13 a31 z5 (LF6069 q (by simpa only [q,y0] using prices)) a12 y6 y9 y7 y8 p4 j9 (ugJ q bad) y3 z6 y5 y1 y2 z1 z7 z2 w2 y4 L7 K5 h4 S6
 ·by_contra! bad
  exact uB0I (z:=q) (atom18 q gate.short63) j9 y4 z3 (uf5 q le_rfl) (LF6069 q (by simpa only [q,y0] using prices)) (BF9022 q band) a31 a9 a20 y6 y9 y7 y8 p4 (ugC q bad) z4 y3 z6 y5 y1 y2 z1 z7 z2 w2 L7 D3 K3 h4
 ·by_contra! bad
  exact uB0J (z:=q) (atom11130 q gate.crossEven73x77) (atom31 q fine2048) (payR33011009233 q (by simpa only [q,y0] using prices)) (give58 q (by simpa only [q,y0] using prices)) (LF6069 q (by simpa only [q,y0] using prices)) a13 y7 y8 w6 j4 p4 j9 (ugE q bad) y3 z6 y5 y1 y2 z8 p7 z7 y4 z3 z5 h4 S6
 ·by_contra! bad
  exact uBtC (z:=q) (udf q b.p15) (udr q b.p10) (atom31 q fine2048) (give58 q (by simpa only [q,y0] using prices)) (LF6069 q (by simpa only [q,y0] using prices)) a19 y7 y8 w6 j4 p4 j9 (ugB q bad) y3 z6 y5 y1 y2 z8 p7 z7 y4 z3 z5 h4
 ·by_contra! bad
  have w8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0K (z:=q) (atom4823 q h0) (atom18 q gate.short63) (LF6069 q (by simpa only [q,y0] using prices)) a19 z4 (BF8013 q band) a20 a31 y6 y9 y7 y8 p4 j9 (uhRWide q b.n3 h0) y3 z6 y5 y1 y2 z1 z2 y4 z3 L7
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uB0L (z:=q) (payR33011009233 q (by simpa only [q,y0] using prices)) a31 L7 (LF6069 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a13 y7 y8 w6 j4 p4 j9 (ugj q badL) y3 z6 y5 y1 y2 z8 p7 z7 y4 z3 z5 h4 S6
theorem uCXr {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
 have y6:=udf q b.p15
 have w7:=ue8 q r.r3
 have y9:=udr q b.p10
 have w3:=ud8 q r.r0
 have w9:=uen q r.r4
 have y7:=ueo q b.p11
 have y8:=ueR q b.p17
 have p0:=ueE q r.r6
 have p4:=um5 q cut
 have j9:=unN q mn
 have y3:=udW q r.dn
 have L6:=ujr q H9
 have y5:=udy q r.un
 have j6:=ufd q r.ha
 have j7:=ufe q r.sn
 have y1:=um6 q fee
 have y2:=udX q b.p9
 have z8:=udY q b.p16
 have z1:=ud3 q b.p8
 have z7:=ueI q band.xx
 have z2:=ueC q b.p14
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z5:=udt q b.n3
 have X9:=uCKc q prices
 have h4:=uAxr q prices
 have Q3:=uAx2 q prices
 have S9:=uAgJ q prices
 have Q4:=uCL0 q prices
 constructor
 ·by_contra! bad
  exact done10 (z:=q) (ugD78a q mv.dn mv.tn (w0 mv.dn bad)) (give58 q prices) (boost77x241088 q spprices) (uej q band.cc) y3 (BF8013 q band) (atom11 q gate.crossFour73) j9 z5 (LF6069 q prices) a31 (by change (4*q.dt+(q.x27+(-1)*q.x8))<=0;dsimp only [q];linarith only [mv.ht]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5251 q prices) a9 a10 a19 y6 w7 w3 w9 p0 p4 (ugDOld77 q mv.dn mv.tn (w0 mv.dn bad)) y5 j6 j7 y1 y2 z8 z7 z2 y4 z3 X9 h4 Q4
 ·by_contra! bad
  exact done11 (z:=q) (ujr q H9) (uf5 q r.tn) (atom31 q fine2048) (ug5 q rfl) (LF6069 q prices) a19 y6 y9 y7 y8 p4 j9 (ugb q bad) y3 y5 y1 y2 z1 z7 z2 z3 z5 h4 Q4
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done12 (z:=q) (payR33011010976 q prices) (ug9 q b.p12) (uiy q b.r0) z8 (uiN q b.p16) (ujf q b.p13) (BF9002 q geo.tr.1) (LF5253 q prices) (uAyz q prices) (uf5 q mv.tn) (LF6069 q prices) (LF6250 q prices) (BF9003 q geo.tr.2) (BF9022 q band) a8 a19 a31 y6 y9 y7 y8 p4 j9 y3 L6 y5 y1 y2 z1 z7 z2 w2 z3 z5 h4 Q3 S9 Q4 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have a17:=atom17 q failB
   have a27:=atom27 q fit.size
   have a31:=atom31 q fine2048
   have y6:=udf q b.p15
   have w7:=ue8 q r.r3
   have y9:=udr q b.p10
   have w3:=ud8 q r.r0
   have p0:=ueE q r.r6
   have p4:=um5 q cut
   have j9:=unN q mn
   have j5:=uft q boost0
   have y3:=udW q r.dn
   have L1:=uiY q bound
   have L2:=uid q gm
   have h9:=ug3 q jn
   have h3:=uge q lm
   have y1:=um6 q fee
   have y2:=udX q b.p9
   have z8:=udY q b.p16
   have z1:=ud3 q b.p8
   have z7:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have z3:=ueh q b.n1
   have Q3:=uAx2 q prices
   have S9:=uAgJ q prices
   have Q5:=uAyz q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done13 (z:=q) (boost77x241088 q spprices) (payR33011010976 q prices) (LF6069 q prices) (atom792431 q failB) (atom7 q bad7) (uen q r.r4) (uf5 q r.tn) (udt q b.n3) (atom4817 q failB) (ug9 q b.p12) (ueo q b.p11) (udy q r.un) (ufd q r.ha) (ufe q r.sn) (atom3 q bad4) (atom6 q bad6) (uCLn q prices) (ujf q b.p13) (uiN q b.p16) (by change ((-1)*q.ix+q.sl)<=0;dsimp only [q];linarith only [mv.si]) (uiE q gn) (LF5253 q prices) (uiy q b.r0) (BF8003 q geo.tr.1) (atom2 q bad3) a17 a27 a31 y6 w7 y9 w3 p0 p4 j9 j5 y3 L1 L2 h9 h3 y1 y2 z8 z1 z7 z2 y4 z3 Q3 S9 Q5
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have y6:=udf q b.p15
   have w7:=ue8 q r.r3
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p0:=ueE q r.r6
   have p4:=um5 q cut
   have j5:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have S0:=ulq q jt
   have y5:=udy q r.un
   have H3:=uiE q gn
   have j6:=ufd q r.ha
   have h3:=uge q lm
   have j7:=ufe q r.sn
   have y1:=um6 q fee
   have y2:=udX q b.p9
   have z8:=udY q b.p16
   have z7:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have z5:=udt q b.n3
   have C1:=uCLO q prices
   have S9:=uAgJ q prices
   have Q5:=uAyz q prices
   by_contra! bad
   exact done14 (z:=q) (unN q mn) (uf5 q r.tn) (payR33011010976 q prices) (LF6069 q prices) (atom10 q gate.crossFour68) (atom11 q gate.crossFour73) (atom31 q fine2048) (H6 q fit.low) (w4 q fit.range) a8 a17 a19 y6 w7 w3 w9 p0 p4 (ugM q bad) j5 z4 y3 S0 y5 H3 j6 h3 j7 y1 y2 z8 z7 z2 y4 z5 C1 S9 Q5
theorem sta256 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have K9:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have y6:=udf q b.p15
 have y9:=udr q b.p10
 have h7:=ug9 q b.p12
 have y7:=ueo q b.p11
 have y8:=ueR q b.p17
 have w6:=uiy q b.r0
 have j4:=uiz q b.r3
 have p2:=um2 q cut
 have L0:=upi q mn
 have z4:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have w1:=uf5 q (le_refl 0)
 have z6:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z9:=ueb q band.cap
 have y1:=um6 q fee
 have y2:=udX q b.p9
 have z8:=udY q b.p16
 have H7:=uiN q b.p16
 have z1:=ud3 q b.p8
 have H0:=ujf q b.p13
 have p7:=uhS q b.p13
 have z2:=ueC q b.p14
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z5:=udt q b.n3
 have h6:=uAxh q (by simpa only [q,y0] using prices)
 have J5:=uCLk q (by simpa only [q,y0] using prices)
 have J3:=uAzH q (by simpa only [q,y0] using prices)
 have K8:=uwv q K9
 have J4:=u2A q geo.tr.1
 have K2:=uAeu q geo.tr.1
 have G1:=uCFZ q band
 have G2:=uAFE q band
 have G3:=uAev q geo.tr.2
 constructor
 ·by_contra! bad
  exact uB0M (z:=q) (payR23018487000 q (by simpa only [q,y0] using prices)) (boost77x241057 q (by simpa only [q,y0] using prices)) (atom29 q fine256) (ui6 q ht) (ueb q band.cap) a19 y6 y9 y7 y8 p2 (ugS q bad) z4 y3 w1 y5 y1 y2 z1 z2 y4 z5 J3
 ·by_contra! bad
  exact uB0N (z:=q) (atom18 q gate.short63) (LF6234 q (by simpa only [q,y0] using prices)) a20 a29 y6 y9 h7 y7 y8 w6 p2 L0 (uf9 q bad) z4 y3 w1 y5 y1 y2 z8 H7 z1 H0 p7 z2 y4 z3 h6 K8 K2 G1 G2 J4 G3
 ·by_contra! bad
  exact uB0O (z:=q) (atom11130 q gate.crossEven73x77) (ug9 q b.p12) (uiy q b.r0) (uiz q b.r3) (payR23018487000 q (by simpa only [q,y0] using prices)) (boost77x241057 q (by simpa only [q,y0] using prices)) (atom29 q fine256) (uf5 q (le_refl 0)) (ueb q band.cap) (udY q b.p16) (payR4018439000 q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (uCEi q band) (uAvQ q geo.tr.2) (uAFE q band) (uAev q geo.tr.2) (gridBand791126 q band) (gridBand791129 q band) a13 (atom34 q bad) y6 y9 y7 y8 p2 z4 y3 z6 y5 y1 y2 z1 z2 y4 z5 J5 J3
 ·by_contra! bad
  exact uB0P (z:=q) (atom18 q gate.short63) z6 z2 (LF6234 q (by simpa only [q,y0] using prices)) (boost77x241057 q (by simpa only [q,y0] using prices)) (uAFG q band) a20 a29 y6 y9 y7 y8 p2 (ugA q bad) z4 y3 w1 y5 z9 y1 y2 z1 y4 h6 J3
 ·by_contra! bad
  exact uB0Q (z:=q) (payR3017496000 q (by simpa only [q,y0] using prices)) (boost77x241057 q (by simpa only [q,y0] using prices)) (uAFG q band) J5 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (atom12 q gate.cross3) L0 z2 (LF6234 q (by simpa only [q,y0] using prices)) (uCFE q band) (atom11 q gate.crossFour73) a13 a29 y6 y9 y7 y8 p2 (ugL q bad) z4 y3 w1 y5 z9 y1 y2 z1 y4 z3 h6
 ·by_contra! bad
  exact uB0R (z:=q) (payR3017496000 q (by simpa only [q,y0] using prices)) (payR4018439000 q (by simpa only [q,y0] using prices)) h7 w6 L0 w1 z8 H7 H0 p7 z2 z5 (LF6234 q (by simpa only [q,y0] using prices)) (atom140972 q gate.crossRear9) (boost77x241151 q (by simpa only [q,y0] using spprices)) (uAFG q band) K8 J4 (uAFE q band) G3 (BF18176 q gate.crossEven75x77) (atom11130 q gate.crossEven73x77) a13 a29 y6 y9 y7 y8 p2 (ugK q bad) z4 y3 z6 y5 z9 y1 y2 z1 y4 z3 h6 J5
 ·by_contra! bad
  exact uB0S (z:=q) (payR23018487000 q (by simpa only [q,y0] using prices)) (boost77x241057 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (payR3017496000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (payR4018439000 q (by simpa only [q,y0] using prices)) a29 w6 z8 z3 h6 (atom11130 q gate.crossEven73x77) (boost77x241151 q (by simpa only [q,y0] using spprices)) a13 y6 y9 y7 y8 p2 (ugJ q bad) z4 y3 z6 y5 y1 y2 z1 z2 y4 z5 J5 J3
 ·by_contra! bad
  exact uB0T (z:=q) (uiy q b.r0) (atom19 q gate.short41b) (payR23018487000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (udt q b.n3) (uqG q geo.tr.1) (atom18 q gate.short63) z6 z2 (boost77x241057 q (by simpa only [q,y0] using prices)) (uAFG q band) (gridBand791129 q band) (bandU791414 q band) a20 a29 y6 y9 y7 y8 p2 (ugC q bad) z4 y3 w1 y5 z9 y1 y2 z1 y4 h6 J3
 ·by_contra! bad
  exact uB0U (z:=q) (atom11130 q gate.crossEven73x77) (payR23018487000 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (payR3017496000 q (by simpa only [q,y0] using prices)) (payR4018439000 q (by simpa only [q,y0] using prices)) a13 a29 y7 y8 w6 j4 p2 L0 (ugE q bad) y3 z6 y5 y1 y2 z8 p7 y4 z3 z5 h6 J5
 ·by_contra! bad
  exact uBtD (z:=q) a19 a29 y6 y9 y7 y8 w6 p2 L0 (ugB q bad) y3 w1 y5 y1 y2 z8 y4 z3 z5 h6
 ·by_contra! bad
  have w8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0V (z:=q) (uqA q b.hz) (atom4822 q w8) (atom4824 q p5) (guard77x9640 q gate.nqFour76) (LF6234 q (by simpa only [q,y0] using prices)) (ulDWide q b.n3 w8) (atom9 q gate.crossPlus73) (LF5158 q (by simpa only [q,y0] using spprices)) (atom18 q gate.short63) (w5 q p5 b.n3) a20 a29 y6 y9 y7 y8 p2 L0 (uhRWide q b.n3 h0) z4 y3 w1 y5 y1 y2 z1 z2 y4 z3 h6 G1 G2
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uB0W (z:=q) (atom11130 q gate.crossEven73x77) (uf5 q (le_refl 0)) (payR3017496000 q (by simpa only [q,y0] using prices)) (payR4018439000 q (by simpa only [q,y0] using prices)) a13 a29 y7 y8 w6 j4 p2 L0 (ugj q badL) y3 z6 y5 y1 y2 z8 p7 y4 z3 z5 h6 J5
theorem uCXs {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a29:=atom29 q fine256
 have y6:=udf q b.p15
 have w7:=ue8 q r.r3
 have y9:=udr q b.p10
 have w3:=ud8 q r.r0
 have w9:=uen q r.r4
 have y7:=ueo q b.p11
 have y8:=ueR q b.p17
 have p0:=ueE q r.r6
 have p2:=um2 q cut
 have z4:=uej q band.cc
 have y3:=udW q r.dn
 have L6:=ujr q H9
 have w1:=uf5 q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have j6:=ufd q r.ha
 have z9:=ueb q band.cap
 have j7:=ufe q r.sn
 have y1:=um6 q fee
 have y2:=udX q b.p9
 have z8:=udY q b.p16
 have z1:=ud3 q b.p8
 have z7:=ueI q band.xx
 have z2:=ueC q b.p14
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z5:=udt q b.n3
 have G9:=give70 q prices
 have h6:=uAxh q prices
 have S8:=uAgE q prices
 have D1:=uAgu q prices
 have D7:=uAFG q band
 constructor
 ·by_contra! bad
  exact done15 (z:=q) (ugD144 q bad) (boost77x241057 q prices) (uf5 q r.tn) (payR31019925000 q prices) (atom6800010 q gate.new6800010) (atom6800015 q gate.new6800015) (atom10 q gate.crossFour68) a19 (ugD147 q (w0 mv.dn bad)) (boost77x241319 q spprices) (boost77x241324 q spprices) (cash796621 q (pay78.1.2.2 rfl rfl)) (BF9065 q band) (BF9066 q band) (gridBand791126 q band) (bandU791414 q band) (shapeU791835 q band) (ugD78a q mv.dn mv.tn (w0 mv.dn bad)) (lift78x231603 q prices) (lift78x231604 q prices) (BF9062 q band) (guard77x9640 q gate.nqFour76) (LF6234 q prices) z2 D7 (atom11 q gate.crossFour73) a29 y6 w7 w3 w9 p0 p2 (ugDOld77 q mv.dn mv.tn (w0 mv.dn bad)) z4 y3 h8 y5 j6 z9 j7 y1 y2 z8 y4 z3 z5 h6
 ·by_contra! bad
  exact done16 (z:=q) a19 a29 y6 y9 y7 y8 p2 (ugb q bad) z4 y3 w1 y5 z9 y1 y2 z1 z3 z5 h6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done17 (z:=q) (atom19 q gate.short41b) (ugu q r.ht) (payR3017496000 q prices) (payR3020615000 q prices) (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) (LF6234 q prices) (uiy q b.r0) (upi q (by have hv:=band.mn;norm_num at hv;exact hv)) z8 (LF6247 q prices) (LF6255 q prices) (BF9002 q geo.tr.1) (BF9033 q band) (LF5254 q prices) a29 y6 y9 y7 y8 p2 z4 y3 L6 w1 y5 z9 y1 y2 z1 z7 z2 w2 y4 z3 z5 G9 h6 S8 D1 D7 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a17:=atom17 q failB
   have y6:=udf q b.p15
   have w7:=ue8 q r.r3
   have y9:=udr q b.p10
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p2:=um2 q cut
   have j5:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have L1:=uiY q bound
   have L2:=uid q gm
   have h9:=ug3 q jn
   have G6:=umJ q ln
   have h3:=uge q lm
   have y1:=um6 q fee
   have y2:=udX q b.p9
   have z1:=ud3 q b.p8
   have z7:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have z3:=ueh q b.n1
   have z5:=udt q b.n3
   have G9:=give70 q prices
   have X7:=uCKX q prices
   have C0:=uCLD q prices
   have S8:=uAgE q prices
   have D1:=uAgu q prices
   have D7:=uAFG q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done18 (z:=q) (atom180627 q failB) (boost77x241324 q spprices) (payR3020615000 q prices) (LF6234 q prices) (atom792431 q failB) (atom180567 q failB) (atom180591 q failB) (boost77x241057 q prices) (boost77x241119 q spprices) (uCEi q band) (BF9062 q band) (gridBand791129 q band) (gridBand791138 q band) (lift20x230576 q prices) (atom4817 q failB) (BF9003 q geo.tr.2) (ueR q b.p17) (uAAn q geo.tr.2) (uAFE q band) (LF6247 q prices) (BF9002 q geo.tr.1) (ug9 q b.p12) (atom3 q bad4) (uAxh q prices) (ujf q b.p13) (uiN q b.p16) (LF5254 q prices) (ueE q r.r6) (upi q (by have v75:=band.mn;norm_num at v75;exact v75)) (udY q b.p16) (atom29 q fine256) (uf5 q r.tn) (LF5255 q prices) (uAzH q prices) (ujr q H9) (udy q r.un) (ufd q r.ha) (ufe q r.sn) (ug5 q rfl) (by change ((-1)*q.ix+q.sl)<=0;dsimp only [q];linarith only [mv.si]) (urv q mv.roof.ldeg) (BF8003 q geo.tr.1) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 y6 w7 y9 w3 w9 p2 j5 z4 y3 L1 L2 h9 G6 h3 y1 y2 z1 z7 z2 y4 z3 z5 G9 X7 C0 S8 D1 D7
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have y6:=udf q b.p15
   have w7:=ue8 q r.r3
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p0:=ueE q r.r6
   have p2:=um2 q cut
   have L0:=upi q mn
   have j5:=uft q boost0
   have y3:=udW q r.dn
   have S0:=ulq q jt
   have y5:=udy q r.un
   have H3:=uiE q gn
   have j6:=ufd q r.ha
   have h3:=uge q lm
   have j7:=ufe q r.sn
   have y1:=um6 q fee
   have y2:=udX q b.p9
   have z8:=udY q b.p16
   have z7:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have z5:=udt q b.n3
   have S8:=uAgE q prices
   have J3:=uAzH q prices
   have D1:=uAgu q prices
   by_contra! bad
   exact done19 (z:=q) (udr q b.p10) (payR23018487000 q prices) (boost77x241057 q prices) (atom29 q fine256) (uej q band.cc) (payR3020615000 q prices) (ueb q band.cap) a17 a19 y6 w7 w3 w9 p0 p2 L0 (ugM q bad) j5 y3 S0 y5 H3 j6 h3 j7 y1 y2 z8 z7 z2 y4 z5 S8 J3 D1
theorem sta32 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have C9:=(band.cut32x73 rfl).2
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have y6:=udf q b.p15
 have y9:=udr q b.p10
 have h7:=ug9 q b.p12
 have y7:=ueo q b.p11
 have y8:=ueR q b.p17
 have w6:=uiy q b.r0
 have p6:=umC q cut
 have D2:=uon q mn
 have J8:=uoP q b.r1
 have j4:=uiz q b.r3
 have J9:=upJ q C9
 have z4:=uej q band.cc
 have y3:=udW q (le_refl 0)
 have w1:=uf5 q (le_refl 0)
 have z6:=ui6 q ht
 have y5:=udy q (le_refl 0)
 have z9:=ueb q band.cap
 have y1:=um6 q fee
 have y2:=udX q b.p9
 have z8:=udY q b.p16
 have z1:=ud3 q b.p8
 have H0:=ujf q b.p13
 have p7:=uhS q b.p13
 have z7:=ueI q band.xx
 have z2:=ueC q b.p14
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z5:=udt q b.n3
 have L3:=give3 q (by simpa only [q,y0] using prices)
 have G7:=give36 q (by simpa only [q,y0] using prices)
 have H5:=uCIw q (by simpa only [q,y0] using prices) rfl
 have X3:=uCI7 q (by simpa only [q,y0] using spprices) rfl
 have S1:=uCJY q (by simpa only [q,y0] using prices)
 have J2:=uAw0 q (by simpa only [q,y0] using prices)
 have h5:=uAfu q (by simpa only [q,y0] using prices)
 have L9:=uAx8 q (by simpa only [q,y0] using prices)
 have j8:=uAgs q (by simpa only [q,y0] using prices)
 have H8:=uml q geo.tr.1
 have Q8:=uqG q geo.tr.1
 have J7:=uATa q band
 have G4:=u7N q band
 constructor
 ·by_contra! bad
  exact uB0X (z:=q) (LF6028 q (by simpa only [q,y0] using prices)) a8 a19 y6 y9 y7 y8 p6 (ugS q bad) z4 y3 z6 y5 z9 y1 y2 z1 z7 w2 z5 H5 h5 j8
 ·by_contra! bad
  exact uB0Y (z:=q) (atom20 q gate.wr72) (payR4023237000 q (by simpa only [q,y0] using prices)) (uAfi q (by simpa only [q,y0] using prices)) (LF6262 q (by simpa only [q,y0] using prices)) (LF6028 q (by simpa only [q,y0] using prices)) a9 a18 y6 y9 h7 y7 y8 w6 p6 J8 (uf9 q bad) z4 y3 w1 z6 y5 z9 y1 y2 z8 z1 H0 z7 z2 w2 y4 z3 L3 H5 j8 J7 H8
 ·by_contra! bad
  exact uB0Z (z:=q) (atom12 q gate.cross3) (LF6028 q (by simpa only [q,y0] using prices)) a13 (atom34 q bad) y6 y9 y7 y8 p6 z4 y3 z6 y5 z9 y1 y2 z1 w2 y4 z5 H5 h5 L9
 ·by_contra! bad
  exact uB0a (z:=q) (payR4023237000 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (uAfi q (by simpa only [q,y0] using prices)) (uwt q band) z9 z2 y4 L3 w1 h5 (LF6028 q (by simpa only [q,y0] using prices)) a11 (BF9014 q band) a9 a19 a20 y6 y9 y7 y8 p6 (ugA q bad) z4 y3 z6 y5 y1 y2 z1 z7 w2 G7 H5 S1 j8
 ·by_contra! bad
  exact uB0b (z:=q) (payR3023236000 q (by simpa only [q,y0] using prices)) (payR4023237000 q (by simpa only [q,y0] using prices)) G7 L9 (LF6262 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) h5 (LF6028 q (by simpa only [q,y0] using prices)) (BF9027 q band) (atom12 q gate.cross3) w1 z2 J9 (uAfi q (by simpa only [q,y0] using prices)) J7 (atom11 q gate.crossFour73) a13 y6 y9 y7 y8 p6 (ugL q bad) z4 y3 z6 y5 z9 y1 y2 z1 z7 y4 z3 S1 j8
 ·by_contra! bad
  exact uB0c (z:=q) (atom11130 q gate.crossEven73x77) (payR4023237000 q (by simpa only [q,y0] using prices)) (uAfi q (by simpa only [q,y0] using prices)) (atom12 q gate.cross3) z7 j8 (LF6028 q (by simpa only [q,y0] using prices)) a13 y6 y9 y7 y8 p6 (ugK q bad) z4 y3 z6 y5 z9 y1 y2 z1 w2 y4 H5 S1 h5 L9
 ·by_contra! bad
  exact uB0d (z:=q) (payR3023236000 q (by simpa only [q,y0] using prices)) (payR3023244000 q (by simpa only [q,y0] using prices)) (ueC q b.p14) (payR4023237000 q (by simpa only [q,y0] using prices)) w1 z7 z3 (uAfi q (by simpa only [q,y0] using prices)) J2 j8 (LF6262 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (uwt q band) (u4S q band) (BF9051 q band) (atom12 q gate.cross3) (LF6028 q (by simpa only [q,y0] using prices)) a13 y6 y9 y7 y8 p6 (ugJ q bad) z4 y3 z6 y5 z9 y1 y2 z1 w2 y4 z5 H5 h5 L9
 ·by_contra! bad
  exact uB0e (z:=q) (payR4023237000 q (by simpa only [q,y0] using prices)) (uAfi q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) J2 (LF6028 q (by simpa only [q,y0] using prices)) a9 (atom11 q gate.crossFour73) a19 a20 y6 y9 y7 y8 p6 (ugC q bad) z4 y3 w1 z6 y5 z9 y1 y2 z1 z7 w2 y4 L3 G7 H5 S1 h5 j8 G4
 ·by_contra! bad
  exact uB0f (z:=q) J9 z9 h5 j8 (LF6028 q (by simpa only [q,y0] using prices)) a13 y7 y8 w6 p6 D2 j4 (ugE q bad) y3 z6 y5 y1 y2 z8 p7 w2 y4 z3 z5 H5 L9
 ·by_contra! bad
  exact uBtE (z:=q) J8 J9 w1 h5 j8 (LF6028 q (by simpa only [q,y0] using prices)) a10 a19 y7 y8 w6 p6 D2 j4 (ugB q bad) y3 z6 y5 y1 y2 z8 p7 w2 y4 z3 z5 H5
 ·by_contra! bad
  have h0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have w8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have w8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p5:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have h0:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0g (z:=q) (payR4023237000 q (by simpa only [q,y0] using prices)) a18 (uAfi q (by simpa only [q,y0] using prices)) (atom4822 q w8) (atom4824 q p5) (guard77x9642 q gate.cross22) (LF6262 q (by simpa only [q,y0] using prices)) (LF6263 q (by simpa only [q,y0] using prices)) J2 (LF6028 q (by simpa only [q,y0] using prices)) (BF9027 q band) (BF9014 q band) (BF9026 q band) (w5 q p5 b.n3) D2 a9 a20 y6 y9 h7 y7 y8 w6 p6 J8 J9 (ulDWide q b.n3 w8) (uhRWide q b.n3 h0) z4 y3 w1 z6 y5 z9 y1 y2 z8 z1 H0 z7 z2 w2 y4 z3 L3 H5 X3 j8 G4 Q8
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uB0h (z:=q) (payR3023236000 q (by simpa only [q,y0] using prices)) (payR3023244000 q (by simpa only [q,y0] using prices)) (payR4023237000 q (by simpa only [q,y0] using prices)) (step77x32 q band) (rectPrice77 q band) z4 w1 z2 (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (BF9026 q band) (BF9061 q band) z7 h5 (LF6262 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (LF6028 q (by simpa only [q,y0] using prices)) (BF9014 q band) z9 (atom12 q gate.cross3) z3 z5 (uAfi q (by simpa only [q,y0] using prices)) J7 a13 y7 y8 w6 p6 D2 j4 J9 (ugj q badL) y3 z6 y5 y1 y2 z8 p7 w2 y4 H5 S1 J2 L9 j8
theorem mova32 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have M0:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have H9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have y6:=udf q b.p15
 have w7:=ue8 q r.r3
 have y9:=udr q b.p10
 have w3:=ud8 q r.r0
 have w9:=uen q r.r4
 have y7:=ueo q b.p11
 have y8:=ueR q b.p17
 have p0:=ueE q r.r6
 have p6:=umC q cut
 have G5:=unh q r.bn
 have z4:=uej q band.cc
 have y3:=udW q r.dn
 have L6:=ujr q H9
 have w1:=uf5 q r.tn
 have h8:=ugu q r.ht
 have y5:=udy q r.un
 have j6:=ufd q r.ha
 have z9:=ueb q band.cap
 have j7:=ufe q r.sn
 have y1:=um6 q fee
 have y2:=udX q b.p9
 have z8:=udY q b.p16
 have z1:=ud3 q b.p8
 have z7:=ueI q band.xx
 have z2:=ueC q b.p14
 have w2:=ug5 q rfl
 have y4:=udh q b.n0
 have z3:=ueh q b.n1
 have z5:=udt q b.n3
 have L3:=give3 q prices
 have G8:=give67 q prices
 have J1:=uAfi q prices
 have J2:=uAw0 q prices
 have h5:=uAfu q prices
 have Q0:=uAw8 q prices
 have L9:=uAx8 q prices
 have K6:=uCLr q prices
 have D0:=uAgm q prices
 have Q7:=uAzF q prices
 have j8:=uAgs q prices
 have D8:=uwt q band
 have C6:=u4R q M0
 have C7:=u4S q band
 constructor
 ·by_contra! bad
  exact done20 (z:=q) (ugD78a q mv.dn mv.tn (w0 mv.dn bad)) a11 z7 L3 j8 y3 z2 (LF6028 q prices) D8 a10 a19 y6 w7 w3 w9 p0 p6 (ugDOld77 q mv.dn mv.tn (w0 mv.dn bad)) z4 h8 y5 j6 z9 j7 y1 y2 z8 y4 z3 z5 J1 K6
 ·by_contra! bad
  exact done21 (z:=q) w1 z2 (LF6028 q prices) a8 a19 y6 y9 y7 y8 (ugb q bad) z4 y3 y5 z9 y1 y2 z1 z7 z3 z5 J1 J2 K6 j8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done22 (z:=q) (payR3015750000 q prices) (payR3020789000 q prices) (payR3020796000 q prices) (payR3023236000 q prices) (LF6028 q prices) (LF5256 q prices) (LF6262 q prices) (step77x32 q band) a8 a9 a10 (atom11 q gate.crossFour73) a19 y6 y9 y7 y8 p6 G5 z4 y3 L6 w1 y5 z9 y1 y2 z1 z7 z2 w2 y4 z3 z5 L3 G8 J1 J2 h5 Q0 L9 D0 Q7 j8 D8 C6 C7 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have y6:=udf q b.p15
   have w7:=ue8 q r.r3
   have y9:=udr q b.p10
   have w3:=ud8 q r.r0
   have w9:=uen q r.r4
   have p0:=ueE q r.r6
   have p6:=umC q cut
   have j5:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have L1:=uiY q bound
   have L2:=uid q gm
   have h8:=ugu q r.ht
   have H3:=uiE q gn
   have h9:=ug3 q jn
   have z9:=ueb q band.cap
   have h3:=uge q lm
   have y1:=um6 q fee
   have y2:=udX q b.p9
   have z8:=udY q b.p16
   have z1:=ud3 q b.p8
   have z7:=ueI q band.xx
   have z2:=ueC q b.p14
   have y4:=udh q b.n0
   have z5:=udt q b.n3
   have G8:=give67 q prices
   have J1:=uAfi q prices
   have Q0:=uAw8 q prices
   have D0:=uAgm q prices
   have Q7:=uAzF q prices
   have j8:=uAgs q prices
   have D8:=uwt q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done23 (z:=q) (atom180591 q failB) (payR3015750000 q prices) (payR3020789000 q prices) (payR3020796000 q prices) (payR3023236000 q prices) (ueh q b.n1) (give3 q prices) (payR4023237000 q prices) (atom791719 q failB) (atom792416 q failB) (atom792419 q failB) (atom792422 q failB) (atom11 q gate.crossFour73) (ueR q b.p17) (atom180567 q failB) (contour77 q band) (uADr q r.r1) (ug9 q b.p12) (uk5 q r.r7) (ufd q r.ha) (ufe q r.sn) (twinPrice77 q band) (BF9002 q geo.tr.1) (atom1 q bad1) (umJ q ln) (atom4817 q failB) (atom4819 q bad9) (atom4821 q bad11) (LF6028 q prices) (guard77x9642 q gate.cross22) (BF9025 q band) (BF9061 q band) (BF9026 q band) (atom19 q gate.short41b) (LF5256 q prices) (BF8002 q band) (atom0 q bad5) (atom2 q bad3) (atom5 q bad0) a9 a17 y6 w7 y9 w3 w9 p0 p6 j5 z4 y3 L1 L2 h8 H3 h9 z9 h3 y1 y2 z8 z1 z7 z2 y4 z5 G8 J1 Q0 D0 Q7 j8 D8
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q failB
   have y6:=udf q b.p15
   have y9:=udr q b.p10
   have w3:=ud8 q r.r0
   have y7:=ueo q b.p11
   have y8:=ueR q b.p17
   have p6:=umC q cut
   have j5:=uft q boost0
   have z4:=uej q band.cc
   have y3:=udW q r.dn
   have h8:=ugu q r.ht
   have y5:=udy q r.un
   have H3:=uiE q gn
   have h9:=ug3 q jn
   have z9:=ueb q band.cap
   have h3:=uge q lm
   have y1:=um6 q fee
   have y2:=udX q b.p9
   have z1:=ud3 q b.p8
   have z7:=ueI q band.xx
   have y4:=udh q b.n0
   have L3:=give3 q prices
   have J1:=uAfi q prices
   have h5:=uAfu q prices
   have D0:=uAgm q prices
   by_contra! bad
   exact done24 (z:=q) (unh q r.bn) (payR3020789000 q prices) (payR3020796000 q prices) (ue8 q r.r3) (uAzF q prices) (atom11 q gate.crossFour73) (uen q r.r4) (ueE q r.r6) (udY q b.p16) (uCJY q prices) (w4 q fit.range) a8 a17 y6 y9 w3 y7 y8 p6 (ugM q bad) j5 z4 y3 h8 y5 H3 h9 z9 h3 y1 y2 z1 z7 y4 L3 J1 h5 D0
end ProximityPrize.SubmissionBinaryLower.ucl
