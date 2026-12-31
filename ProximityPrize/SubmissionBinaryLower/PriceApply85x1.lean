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
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
private theorem w2 {x t a i:ℚ} (h:0<=x) (g:1640000<144*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 90000000
private theorem w0 (q:Site74) (h:q.x1+3*(q.x4+q.x5)<=348200):F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem w4 (q:Site74) (h:q.x4+q.x5<=20272):F5043 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem H8 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem H9 (q:Site74) (h:2*q.x1+4*(q.x4+q.x5)<3*q.x27+32500):F5237 q:=by
 change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0
 linarith only[h]
private theorem y0 (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem sta512 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have z4:=udf q b.p15
 have z6:=udr q b.p10
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have z7:=uiy q b.r0
 have z8:=uiz q b.r3
 have p5:=um3 q cut
 have h7:=un3 q mn
 have z0:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have j0:=uf5 q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have z9:=um6 q fee
 have y4:=udX q b.p9
 have y7:=udY q b.p16
 have w3:=ud3 q b.p8
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have y3:=udh q b.n0
 have z5:=ueh q b.n1
 have y9:=udt q b.n3
 have h8:=give56 q (by simpa only [q,y0] using prices)
 have J5:=uAwl q (by simpa only [q,y0] using prices)
 have S0:=uAwm q (by simpa only [q,y0] using prices)
 have D3:=uCLl q (by simpa only [q,y0] using prices)
 have j2:=uAT9 q (by simpa only [q,y0] using prices)
 have K1:=uCFa q band
 constructor
 ·by_contra! bad
  exact uB0i (z:=q) (payR23017466000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) a19 z4 z6 y6 y5 p5 h7 (ugS q bad) y1 j0 y2 z9 y4 w3 y8 y3 y9 h8 j2
 ·by_contra! bad
  exact uB0j (z:=q) (payR23017466000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (BF9046 q band) a18 j0 (LF5159 q (by simpa only [q,y0] using prices)) z0 a20 z4 z6 y6 y5 p5 h7 (uf9 q bad) y1 z3 y2 z9 y4 w3 y8 y3 z5 h8 J5 S0 j2 K1
 ·by_contra! bad
  exact uB0k (z:=q) (atom11130 q gate.crossEven73x77) (uiy q b.r0) (uf5 q (le_refl 0)) (ueb q band.cap) (udY q b.p16) (ueh q b.n1) (payR4015098000 q (by simpa only [q,y0] using prices)) (LF5159 q (by simpa only [q,y0] using prices)) a13 (atom34 q bad) z4 z6 y6 y5 p5 z0 y1 z3 y2 z9 y4 w3 y8 y3 y9 h8 D3 j2
 ·by_contra! bad
  exact uB0l (z:=q) (atom20 q gate.wr72) (payR23017466000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) z0 (uATb q band) z5 (LF5159 q (by simpa only [q,y0] using prices)) a18 z4 z6 y6 y5 p5 h7 (ugA q bad) y1 j0 y2 z9 y4 w3 y8 y3 h8 J5 j2
 ·by_contra! bad
  exact uB0m (z:=q) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) z0 (uCFL q band) (atom12 q gate.cross3) j0 z5 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5159 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) a13 z4 z6 y6 y5 p5 h7 (ugL q bad) y1 z3 y2 z9 y4 w3 y8 y3 h8 J5 j2
 ·by_contra! bad
  exact uB0n (z:=q) (uiy q b.r0) (atom140972 q gate.crossRear9) (un3 q mn) (payR23017466000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (udY q b.p16) (payR4015098000 q (by simpa only [q,y0] using prices)) j0 y9 (boost77x241058 q (by simpa only [q,y0] using prices)) (boost77x241154 q (by simpa only [q,y0] using spprices)) (uATb q band) (BF18176 q gate.crossEven75x77) (atom11130 q gate.crossEven73x77) z5 (LF5159 q (by simpa only [q,y0] using prices)) a13 z4 z6 y6 y5 p5 (ugK q bad) z0 y1 z3 y2 z9 y4 w3 y8 y3 h8 S0 D3 j2
 ·by_contra! bad
  exact uB0o (z:=q) (uiy q b.r0) (uf5 q (le_refl 0)) (udY q b.p16) (payR4015098000 q (by simpa only [q,y0] using prices)) (LF5159 q (by simpa only [q,y0] using prices)) z0 (ueb q band.cap) (atom11130 q gate.crossEven73x77) (boost77x241058 q (by simpa only [q,y0] using prices)) a13 z4 z6 y6 y5 p5 h7 (ugJ q bad) y1 z3 y2 z9 y4 w3 y8 y3 y9 h8 D3 j2
 ·by_contra! bad
  exact uB0p (z:=q) (atom19 q gate.short41b) (atom20 q gate.wr72) (payR23017466000 q (by simpa only [q,y0] using prices)) (uej q band.cc) (ueb q band.cap) (udt q b.n3) (uCEj q band) z5 (LF5159 q (by simpa only [q,y0] using prices)) a18 z4 z6 y6 y5 p5 h7 (ugC q bad) y1 j0 y2 z9 y4 w3 y8 y3 h8 J5 j2
 ·by_contra! bad
  exact uB0q (z:=q) (atom11130 q gate.crossEven73x77) (uf5 q (le_refl 0)) (payR4015098000 q (by simpa only [q,y0] using prices)) (LF5159 q (by simpa only [q,y0] using prices)) a13 y6 y5 z7 z8 p5 h7 (ugE q bad) y1 z3 y2 z9 y4 y7 z1 y3 z5 y9 h8 D3 j2
 ·by_contra! bad
  exact uBtF (z:=q) j0 (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a19 z4 z6 y6 y5 z7 p5 h7 (ugB q bad) y1 y2 z9 y4 y7 y3 z5 y9 h8 S0 j2
 ·by_contra! bad
  have H2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have L2:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0r (z:=q) (payR23017466000 q (by simpa only [q,y0] using prices)) z0 (uqA q b.hz) h8 (atom4822 q H2) (atom4824 q L2) (guard77x9640 q gate.nqFour76) a18 j0 y8 j2 (by change ((-1048576)+(1024*q.joint+((-1)*q.x18+q.x19)))<=0;dsimp only [q];linarith only [band.fine512 (by decide)]) (by change (q.joint+((-1)*q.x15+2*q.x19))<=0;dsimp only [q];linarith only [band.cap]) (LF5160 q (by simpa only [q,y0] using spprices)) (H8 q L2 b.n3) a20 z4 z6 y6 y5 p5 h7 (uhRWide q b.n3 j6) y1 z3 y2 z9 y4 w3 y3 z5 J5 S0
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uB0s (z:=q) (atom11130 q gate.crossEven73x77) (uf5 q (le_refl 0)) (payR4015098000 q (by simpa only [q,y0] using prices)) (LF5159 q (by simpa only [q,y0] using prices)) a13 y6 y5 z7 z8 p5 h7 (ugj q badL) y1 z3 y2 z9 y4 y7 z1 y3 z5 y9 h8 D3 j2
theorem uCXt {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have C9:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have z4:=udf q b.p15
 have h9:=ue8 q r.r3
 have z6:=udr q b.p10
 have w5:=ud8 q r.r0
 have w6:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have w1:=ueE q r.r6
 have p5:=um3 q cut
 have h7:=un3 q mn
 have z0:=uej q band.cc
 have y1:=udW q r.dn
 have X3:=ujr q C9
 have j0:=uf5 q r.tn
 have j5:=ugu q r.ht
 have y2:=udy q r.un
 have w7:=ufd q r.ha
 have w9:=ufe q r.sn
 have z9:=um6 q fee
 have y4:=udX q b.p9
 have y7:=udY q b.p16
 have w3:=ud3 q b.p8
 have p2:=ueI q band.xx
 have y8:=ueC q b.p14
 have j8:=ug5 q rfl
 have y3:=udh q b.n0
 have z5:=ueh q b.n1
 have y9:=udt q b.n3
 have h8:=give56 q prices
 have J5:=uAwl q prices
 have S0:=uAwm q prices
 have D4:=uAgc q prices
 have Q6:=uAy4 q prices
 have j2:=uAT9 q prices
 have G1:=uATb q band
 have K0:=uAvj q
 constructor
 ·by_contra! bad
  exact done25 (z:=q) (payR23017466000 q prices) (ugD144 q bad) (uf5 q r.tn) (payR5023327000 q prices) (atom6800015 q gate.new6800015) (atom10 q gate.crossFour68) a19 (ugD147 q (w2 mv.dn bad)) (BF8051 q band) (ugD78a q mv.dn mv.tn (w2 mv.dn bad)) (guard77x9640 q gate.nqFour76) (LF5159 q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) z0 G1 (atom11 q gate.crossFour73) z4 h9 w5 w6 w1 p5 h7 (ugDOld77 q mv.dn mv.tn (w2 mv.dn bad)) y1 j5 y2 w7 w9 z9 y4 y7 y8 y3 z5 y9 h8 j2
 ·by_contra! bad
  exact done26 (z:=q) (LF5159 q prices) a19 z4 z6 y6 y5 p5 h7 (ugb q bad) y1 j0 y2 z9 y4 w3 y8 z5 y9 h8 j2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done27 (z:=q) (payR23017466000 q prices) (payR3013115000 q prices) (lift78x231803 q prices) a19 (ug9 q b.p12) (LF6106 q prices) (ujf q b.p13) (uiN q b.p16) (LF6108 q prices) (BF9002 q geo.tr.1) (BF9041 q band) y3 (LF5257 q prices) (LF5159 q prices) (LF5258 q prices) (uiy q b.r0) (uiY q bound) y7 a30 z4 z6 y6 y5 p5 h7 z0 y1 X3 j0 y2 z9 y4 w3 p2 y8 j8 z5 y9 h8 J5 S0 D4 Q6 j2 G1 K0 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=atom17 q z2
   have a30:=atom30 q fine512
   have z4:=udf q b.p15
   have h9:=ue8 q r.r3
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have w1:=ueE q r.r6
   have p5:=um3 q cut
   have h7:=un3 q mn
   have G3:=ury q ri
   have j4:=uft q boost0
   have z0:=uej q band.cc
   have y1:=udW q r.dn
   have S6:=uiY q bound
   have L3:=uid q gm
   have H4:=ug3 q jn
   have J4:=umJ q ln
   have h0:=uge q lm
   have z9:=um6 q fee
   have y4:=udX q b.p9
   have y7:=udY q b.p16
   have w3:=ud3 q b.p8
   have p2:=ueI q band.xx
   have y8:=ueC q b.p14
   have y3:=udh q b.n0
   have y9:=udt q b.n3
   have G5:=uAwU q prices
   have D4:=uAgc q prices
   have Q6:=uAy4 q prices
   have j2:=uAT9 q prices
   have G1:=uATb q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done28 (z:=q) (atom180627 q z2) (payR23017466000 q prices) (payR3013115000 q prices) (atom792431 q z2) (uf5 q r.tn) (atom180567 q z2) (atom180591 q z2) (uCFI q band) (lift78x231802 q prices) (lift78x231803 q prices) (ueR q b.p17) (BF9003 q geo.tr.2) (atom4817 q z2) (LF6106 q prices) (LF6107 q prices) (LF6108 q prices) (BF9002 q geo.tr.1) (BF9041 q band) (udr q b.p10) (ug9 q b.p12) (ueh q b.n1) (ujf q b.p13) (uiN q b.p16) (LF5257 q prices) (ufd q r.ha) (ufe q r.sn) (atom3 q bad4) (uiE q gn) (LF5258 q prices) (LF5159 q prices) (BF8003 q geo.tr.1) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a30 z4 h9 w5 w6 w1 p5 h7 G3 j4 z0 y1 S6 L3 H4 J4 h0 z9 y4 y7 w3 p2 y8 y3 y9 G5 D4 Q6 j2 G1
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=atom17 q z2
   have a20:=atom20 q gate.wr72
   have a30:=atom30 q fine512
   have z4:=udf q b.p15
   have h9:=ue8 q r.r3
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have w1:=ueE q r.r6
   have p5:=um3 q cut
   have j4:=uft q boost0
   have y1:=udW q r.dn
   have j0:=uf5 q r.tn
   have S7:=ulq q jt
   have y2:=udy q r.un
   have L4:=uiE q gn
   have w8:=ueb q band.cap
   have h0:=uge q lm
   have z9:=um6 q fee
   have y4:=udX q b.p9
   have y7:=udY q b.p16
   have p2:=ueI q band.xx
   have y8:=ueC q b.p14
   have y3:=udh q b.n0
   have G5:=uAwU q prices
   have D4:=uAgc q prices
   have j2:=uAT9 q prices
   by_contra! bad
   exact done29 (z:=q) (payR23017466000 q prices) (payR3013115000 q prices) (un3 q (by have v75:=band.mn;norm_num at v75;exact v75)) (atom19 q gate.short41b) (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (w0 q fit.range) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a17 a20 a30 z4 h9 w5 w6 w1 p5 (ugM q bad) j4 y1 j0 S7 y2 L4 w8 h0 z9 y4 y7 p2 y8 y3 G5 D4 j2
theorem sta64 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have K8:=(band.cut64x73 rfl).2
 have h5:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q h5
 have z4:=udf q b.p15
 have z6:=udr q b.p10
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have z7:=uiy q b.r0
 have z8:=uiz q b.r3
 have p3:=ume q cut
 have S5:=uph q mn
 have D7:=usm q K8
 have X2:=u1h q b.cor
 have z0:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have w8:=ueb q band.cap
 have z9:=um6 q fee
 have y4:=udX q b.p9
 have y7:=udY q b.p16
 have w3:=ud3 q b.p8
 have z1:=uhS q b.p13
 have p2:=ueI q band.xx
 have y8:=ueC q b.p14
 have j8:=ug5 q rfl
 have y3:=udh q b.n0
 have z5:=ueh q b.n1
 have y9:=udt q b.n3
 have L5:=give24 q (by simpa only [q,y0] using prices)
 have J9:=uCIi q (by simpa only [q,y0] using prices)
 have X7:=uCJ0 q (by simpa only [q,y0] using prices) rfl
 have J6:=uAw5 q (by simpa only [q,y0] using prices)
 have H1:=uAxp q (by simpa only [q,y0] using prices)
 have J3:=uAyE q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  exact uB0t (z:=q) a19 a65 z4 z6 y6 y5 p3 (ugS q bad) z0 y1 z3 y2 w8 z9 y4 w3 y3 y9 L5
 ·by_contra! bad
  exact uB0u (z:=q) (atom20 q gate.wr72) (payR23022426000 q (by simpa only [q,y0] using prices)) (payR3021244000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (LF6140 q (by simpa only [q,y0] using prices)) a9 a65 z4 z6 y6 y5 p3 (uf9 q bad) z0 y1 z3 y2 w8 z9 y4 w3 p2 y3 J9 J6 H1
 ·by_contra! bad
  exact uB0v (z:=q) (payR3021244000 q (by simpa only [q,y0] using prices)) z7 w8 y7 p2 y8 z5 (LF6140 q (by simpa only [q,y0] using prices)) (lift20x248336 q (by simpa only [q,y0] using prices)) a65 (LF6027 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a12 a13 (atom34 q bad) z4 z6 y6 y5 p3 z0 y1 z3 y2 z9 y4 w3 y3 y9 H1 J3
 ·by_contra! bad
  exact uB0w (z:=q) (atom10 q gate.crossFour68) (back77x140397 q (by simpa only [q,mul_zero,add_zero] using prices)) (lift78x181577 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR23022426000 q (by simpa only [q,y0] using prices)) (lift78x231605 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3019809000 q (by simpa only [q,y0] using prices)) (ueI q band.xx) (uCIi q (by simpa only [q,y0] using prices)) (BF8022 q band) (stairPrice77 q band) a19 y8 y9 H1 (fourGrid78 q band) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) a9 a20 a65 z4 z6 y6 y5 p3 (ugA q bad) z0 y1 z3 y2 w8 z9 y4 w3 y3 L5 J6
 ·by_contra! bad
  exact uB0x (z:=q) (payR3021244000 q (by simpa only [q,y0] using prices)) (LF6140 q (by simpa only [q,y0] using prices)) S5 (LF6027 q (by simpa only [q,y0] using prices)) (BF9015 q band) (BF9016 q band) (BF9008 q band) a12 z0 a65 L5 (atom11 q gate.crossFour73) a13 z4 z6 y6 y5 p3 D7 (ugL q bad) y1 z3 y2 w8 z9 y4 w3 p2 y8 y3 J9 H1
 ·by_contra! bad
  exact uB0y (z:=q) (payR3021244000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (uf5 q (le_refl 0)) z5 (lift20x248336 q (by simpa only [q,y0] using prices)) p2 (LF6140 q (by simpa only [q,y0] using prices)) (back77x140397 q (by simpa only [q,mul_zero,add_zero] using prices)) (rate78i8x149370 q (by simpa only [q,mul_zero,add_zero] using spprices)) (atom11130 q gate.crossEven73x77) z7 y7 a65 (LF6027 q (by simpa only [q,y0] using prices)) y9 L5 (BF9017 q gate.crossEven75) a12 a13 z4 z6 y6 y5 p3 (ugK q bad) z0 y1 z3 y2 z9 y4 w3 y8 y3 H1 J3
 ·by_contra! bad
  exact uB0z (z:=q) (lift78x231605 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3021244000 q (by simpa only [q,y0] using prices)) z7 (uf5 q (le_refl 0)) y7 p2 J9 (lift20x248336 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) a65 (LF6027 q (by simpa only [q,y0] using prices)) a12 z4 z6 y6 y5 p3 (ugJ q bad) z0 y1 z3 y2 w8 z9 y4 w3 y3 y9 L5 H1 J3
 ·by_contra! bad
  exact uB00 (z:=q) (atom10 q gate.crossFour68) (payR23022426000 q (by simpa only [q,y0] using prices)) p2 y8 (back77x140397 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x241155 q (by simpa only [q,y0] using spprices)) (boost77x241156 q (by simpa only [q,y0] using spprices)) (BF9005 q band) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (gridBand791102 q band) a19 y9 H1 (BF9015 q band) (BF9016 q band) a9 a20 a65 z4 z6 y6 y5 p3 (ugC q bad) z0 y1 z3 y2 w8 z9 y4 w3 y3 L5 J6
 ·by_contra! bad
  exact uB01 (z:=q) (atom11130 q gate.crossEven73x77) (back77x140397 q (by simpa only [q,mul_zero,add_zero] using prices)) (usm q K8) (payR3021244000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (give24 q (by simpa only [q,y0] using prices)) (atom65 q h5) a13 y6 y5 z7 z8 p3 S5 X2 (ugE q bad) y1 z3 y2 z9 y4 y7 z1 y3 z5 H1 J3
 ·by_contra! bad
  exact uBtH (z:=q) (payR23022426000 q (by simpa only [q,y0] using prices)) (lift78x231605 q (by simpa only [q,y0] using prices)) L5 (guard77x9642 q gate.cross22) (back77x140397 q (by simpa only [q,y0] using prices)) z8 z1 (uqA q b.hz) (uCJ1 q (by simpa only [q,y0] using prices)) (LF6027 q (by simpa only [q,y0] using prices)) z0 p2 (atom10 q gate.crossFour68) (BF9019 q band) a19 a65 z4 z6 y6 y5 z7 p3 S5 D7 (ugB q bad) y1 z3 y2 z9 y4 y7 y3 y9 J9 H1
 ·by_contra! bad
  have H2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have L2:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB02 (z:=q) (atom4822 q H2) (guard77x9642 q gate.cross22) a19 H1 (uiN q b.p16) (LF6139 q (by simpa only [q,y0] using prices)) (LF6140 q (by simpa only [q,y0] using prices)) p3 S5 D7 (uf5 q le_rfl) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9005 q band) (ulDWide q b.n3 H2) y8 z5 (uCJ1 q (by simpa only [q,y0] using prices)) (LF5161 q (by simpa only [q,y0] using spprices)) a9 a20 a65 z4 z6 y6 y5 (uhRWide q b.n3 j6) z0 y1 z3 y2 z9 y4 w3 p2 j8 y3 L5 J9 X7 J6
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uB03 (z:=q) (lift78x231605 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3021244000 q (by simpa only [q,y0] using prices)) z4 z6 (boost77x241155 q (by simpa only [q,y0] using spprices)) (boost77x241156 q (by simpa only [q,y0] using spprices)) (quadPrice76 q band) (fourGrid78 q band) (back77x140397 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (lift78x181577 q (by simpa only [q,mul_zero,add_zero] using prices)) (umf q badR) (LF6140 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a12 z5 (LF6027 q (by simpa only [q,y0] using prices)) z0 p2 L5 (BF9019 q band) a13 a65 y6 y5 z7 z8 p3 S5 D7 (ugj q badL) y1 z3 y2 z9 y4 y7 z1 y3 y9 J9 H1 J3
theorem mova64 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (hHeavy:0<=heavy) (w:uiR .a 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price80 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost heavy:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have h5:=band.triple64x73 rfl
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a35:=atom35 q fit.volume
 have a65:=atom65 q h5
 have z4:=udf q b.p15
 have h9:=ue8 q r.r3
 have z6:=udr q b.p10
 have w5:=ud8 q r.r0
 have w6:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have w1:=ueE q r.r6
 have p3:=ume q cut
 have z0:=uej q band.cc
 have y1:=udW q r.dn
 have j5:=ugu q r.ht
 have y2:=udy q r.un
 have w7:=ufd q r.ha
 have w8:=ueb q band.cap
 have w9:=ufe q r.sn
 have z9:=um6 q fee
 have y4:=udX q b.p9
 have y7:=udY q b.p16
 have w3:=ud3 q b.p8
 have p2:=ueI q band.xx
 have y3:=udh q b.n0
 have z5:=ueh q b.n1
 have y9:=udt q b.n3
 have K5:=uCJ1 q prices
 have J6:=uAw5 q prices
 have Q0:=uCKi q prices
 have H1:=uAxp q prices
 have J3:=uAyE q prices
 have Q3:=uAyU q prices
 have Q5:=uAy3 q prices
 have Q7:=uAzI q prices
 constructor
 ·by_contra! bad
  exact done30 (z:=q) (udr q b.p10) (lift78x181577 q prices) (payR3019809000 q prices) (atom9 q gate.crossPlus73) (back77x140397 q prices) (BF8024 q band) (quadPrice76 q band) (stairPrice77 q band) (ugD78a q mv.dn mv.tn (w2 mv.dn bad)) (lift78x231605 q prices) (LF6139 q prices) (LF6140 q prices) (guard77x9640 q gate.nqFour76) (w0 q fit.range) (LF6032 q prices) (LF6027 q prices) (atom19 q gate.short41b) y1 w3 (ueC q b.p14) y9 H1 (w4 q fit.low) (LF5259 q prices) a8 (BF8022 q band) (BF8030 q band) a10 (atom11 q gate.crossFour73) a35 a65 z4 h9 w5 w6 w1 p3 (ugDOld77 q mv.dn mv.tn (w2 mv.dn bad)) z0 j5 y2 w7 w9 z9 y4 y7 p2 y3 z5 K5 Q0
 ·by_contra! bad
  exact done31 (z:=q) (payR3019809000 q prices) (uCIi q prices) w8 (lift78x181577 q prices) (lift78x231605 q prices) (LF6140 q prices) (guard77x9642 q gate.cross22) (payJX501558 q prices) j5 (ueC q b.p14) (BF9005 q band) (guard77x9640 q gate.nqFour76) (atom19 q gate.short41b) (LF6139 q prices) (uCFM q band) (BF8018 q band) (BF8021 q band) (BF8022 q band) (stairPrice77 q band) a8 a65 z4 z6 y6 y5 p3 (ugb q bad) z0 y1 y2 z9 y4 w3 p2 z5 y9 J6 Q0 H1 J3
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done32 (z:=q) (payR3011808000 q prices) (payR3011818000 q prices) (uf5 q r.tn) (lift78x181577 q prices) (quadPrice76 q band) (ueC q b.p14) (LF6033 q prices) (ug9 q b.p12) (uoP q b.r1) y7 (LF6032 q prices) (LF6035 q prices) (uwd q b.r2) (uiy q b.r0) (by change (384+((-3)*q.x15+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [(band.cut64x73 rfl).2]) (uiN q b.p16) (by have D6:=band.mn;norm_num at D6;change (128+((-1)*q.x15+2*q.x18))<=0;dsimp only [q];linarith only [D6]) (ujf q b.p13) (uhS q b.p13) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) (BF9008 q band) (BF9021 q band) (BF9004 q band) J6 (uCIi q prices) a65 z4 z6 y6 y5 p3 z0 y1 y2 w8 z9 y4 w3 p2 y3 z5 y9 K5 Q0 H1 J3 Q3 Q5 Q7 (utf q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have z2:-345994028000+1100000*x 1+20000*(back+boost)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,workRich80 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have h5:=band.triple64x73 rfl
   have a17:=atom17 q z2
   have a65:=atom65 q h5
   have z4:=udf q b.p15
   have h9:=ue8 q r.r3
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have p3:=ume q cut
   have G3:=ury q ri
   have j4:=uft q boost0
   have z0:=uej q band.cc
   have y1:=udW q r.dn
   have S6:=uiY q bound
   have L3:=uid q gm
   have H4:=ug3 q jn
   have h0:=uge q lm
   have z9:=um6 q fee
   have y4:=udX q b.p9
   have w3:=ud3 q b.p8
   have p2:=ueI q band.xx
   have y3:=udh q b.n0
   have z5:=ueh q b.n1
   have y9:=udt q b.n3
   have Q5:=uAy3 q prices
   have Q7:=uAzI q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done33 (z:=q) (payR13011813001 q rich80) (back77x140397 q prices) (atom180607 q z2) (payR3011808000 q prices) (payR3011818000 q prices) (payR3021244000 q prices) (atom5900003 q bad4) (atom791719 q z2) (atom792419 q z2) (atom792422 q z2) (atom792426 q z2) (guard77x9640 q gate.nqFour76) (octPrice77 q band) (atom180567 q z2) (atom180591 q z2) (lift78x181577 q prices) (lift78x231605 q prices) (boost77x241043 q prices) (atom792416 q z2) (stairPrice77 q band) (fourGrid78 q band) (ueb q band.cap) (quadPrice76 q band) (BF9005 q band) (BF9003 q geo.tr.2) (BF8020 q mv.roof.sh) (uk5 q r.r7) (uf5 q r.tn) (uCIi q prices) (LF6140 q prices) (LF6032 q prices) (LF6027 q prices) (LF6033 q prices) (uhS q b.p13) (LF6034 q prices) (ueR q b.p17) (LF6035 q prices) (atom4817 q z2) (atom4818 q bad8) (uAyU q prices) (ueC q b.p14) (uiE q gn) (atom4819 q bad9) (atom0 q bad5) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9016 q band) (BF9008 q band) (BF9021 q band) (BF9004 q band) (BF9019 q band) (udr q b.p10) (ueE q r.r6) (udY q b.p16) (atom6 q bad6) (LF5260 q prices) (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) (umJ q ln) (LF5261 q prices) (ufd q r.ha) (ufe q r.sn) (by have D6:=band.mn;norm_num at D6;change (128+((-1)*q.x15+2*q.x18))<=0;dsimp only [q];linarith only [D6]) (by change (384+((-3)*q.x15+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [(band.cut64x73 rfl).2]) (BF8003 q geo.tr.1) (BF8023 q band) (atom2 q bad3) (atom7 q bad7) a17 a65 z4 h9 w5 w6 p3 G3 j4 z0 y1 S6 L3 H4 h0 z9 y4 w3 p2 y3 z5 y9 Q5 Q7
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have h5:=band.triple64x73 rfl
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q z2
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a65:=atom65 q h5
   have z4:=udf q b.p15
   have h9:=ue8 q r.r3
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have w1:=ueE q r.r6
   have p3:=ume q cut
   have j4:=uft q boost0
   have z0:=uej q band.cc
   have y1:=udW q r.dn
   have S7:=ulq q jt
   have j5:=ugu q r.ht
   have y2:=udy q r.un
   have L4:=uiE q gn
   have w7:=ufd q r.ha
   have h0:=uge q lm
   have w9:=ufe q r.sn
   have z9:=um6 q fee
   have y4:=udX q b.p9
   have y7:=udY q b.p16
   have y3:=udh q b.n0
   have y9:=udt q b.n3
   have Q3:=uAyU q prices
   by_contra! bad
   exact done34 (z:=q) (atom10 q gate.crossFour68) (udr q b.p10) (back77x140397 q prices) (payR23022426000 q prices) (payR3011808000 q prices) (ueI q band.xx) (give24 q prices) a8 a17 a35 a43 a65 z4 h9 w5 w6 w1 p3 (ugM q bad) j4 z0 y1 S7 j5 y2 L4 w7 h0 w9 z9 y4 y7 y3 y9 Q3
theorem uDfO {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)) (w:upH .even 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have h4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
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
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have z4:=udf q b.p15
 have z6:=udr q b.p10
 have p0:=ug9 q b.p12
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have z7:=uiy q b.r0
 have j3:=uoP q b.r1
 have z8:=uiz q b.r3
 have p6:=um4 q cut
 have j9:=unM q mn
 have K2:=uAZo q le
 have z0:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have j0:=uf5 q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have y4:=udX q b.p9
 have y7:=udY q b.p16
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have X5:=uuE q rfl
 have j8:=ug5 q rfl
 have y3:=udh q b.n0
 have y9:=udt q b.n3
 have H7:=give29 q (by simpa only [q,y0] using prices)
 have K3:=give60 q (by simpa only [q,y0] using prices)
 have L6:=give76 q (by simpa only [q,y0] using prices)
 have K4:=uCI8 q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have J2:=uCJQ q (by simpa only [q,y0] using prices) rfl
 have G8:=uCJU q (by simpa only [q,y0] using prices) rfl
 have h3:=uAwv q (by simpa only [q,y0] using prices)
 have L9:=uAyZ q (by simpa only [q,y0] using prices)
 have H6:=uAyu q (by simpa only [q,y0] using prices)
 have Q8:=uAzL q (by simpa only [q,y0] using prices)
 have H3:=uwv q h4
 have J0:=u4T q geo.tr.1
 have D5:=uyj q geo.tr.1
 have J7:=uCFb q band
 constructor
 ·by_contra! bad
  exact uB04 (z:=q) (lift78x181584 q (by simpa only [q,y0] using prices)) (atom19 q gate.short41b) (payR3023405000 q (by simpa only [q,y0] using prices)) (udh q b.n0) L9 a8 a10 a30 y6 y5 z7 z8 p6 (ugS q bad) z0 y1 z3 y2 y4 y7 z1 j8 y9 H7 L6 J2
 ·by_contra! bad
  exact uB05 (z:=q) (atom20 q gate.wr72) (payR3018258000 q (by simpa only [q,y0] using prices)) (payR3023405000 q (by simpa only [q,y0] using prices)) (give29 q (by simpa only [q,y0] using prices)) (atom8 q gate.cross15) (LF6068 q (by simpa only [q,y0] using prices)) (LF6269 q (by simpa only [q,y0] using prices)) j0 y3 (ueh q b.n1) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5162 q (by simpa only [q,y0] using prices)) (LF5163 q (by simpa only [q,y0] using prices)) a9 a30 y6 y5 z7 z8 p6 j9 (uf9 q bad) y1 z3 y2 y4 y7 z1 y8 j8 K3 L6 J2 G8
 ·by_contra! bad
  exact uB06 (z:=q) (payR3012356000 q (by simpa only [q,y0] using prices)) (lift78x181584 q (by simpa only [q,y0] using prices)) (uCFt q band) z6 z0 (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (ueh q b.n1) (LF6068 q (by simpa only [q,y0] using prices)) J7 a13 y3 L9 (LF5165 q (by simpa only [q,y0] using prices)) a12 a30 (atom34 q bad) y6 y5 z7 j3 z8 p6 j9 y1 z3 y2 y7 z1 y8 y9 L6 h3 H6
 ·by_contra! bad
  exact uB07 (z:=q) (payR3018258000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) z0 (LF6068 q (by simpa only [q,y0] using prices)) (LF6269 q (by simpa only [q,y0] using prices)) (uCFt q band) a30 H7 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5162 q (by simpa only [q,y0] using prices)) (LF5164 q (by simpa only [q,y0] using prices)) a9 a20 y6 y5 z7 z8 p6 j9 (ugA q bad) y1 z3 y2 y4 y7 z1 y8 j8 y3 L6 J2 H6
 ·by_contra! bad
  exact uB08 (z:=q) (atom11130 q gate.crossEven73x77) (uf5 q (le_refl 0)) (payR3018258000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (give29 q (by simpa only [q,y0] using prices)) z0 (uCFt q band) (half77 q band) (LF6136 q (by simpa only [q,y0] using prices)) (atom140972 q gate.crossRear9) (LF6068 q (by simpa only [q,y0] using prices)) a12 a13 a30 y4 h3 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5162 q (by simpa only [q,y0] using prices)) (LF5165 q (by simpa only [q,y0] using prices)) a9 (atom11 q gate.crossFour73) y6 y5 z7 j3 z8 p6 j9 (ugL q bad) y1 z3 y2 y7 z1 y8 X5 y3 L6 K4 H6
 ·by_contra! bad
  exact uB09 (z:=q) (uf5 q (le_refl 0)) (payR3012356000 q (by simpa only [q,y0] using prices)) (payR3018258000 q (by simpa only [q,y0] using prices)) z4 z6 p0 (uwd q b.r2) (u3r q ri) z0 y4 (ujf q b.p13) H6 (LF6136 q (by simpa only [q,y0] using prices)) (LF6270 q (by simpa only [q,y0] using prices)) (atom140972 q gate.crossRear9) (lift78x181584 q (by simpa only [q,y0] using prices)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (half77 q band) (by cases flat with | false=>right;exact(by have e:=bill ⟨-32800000,-100400000,400000,50000000,-400000,-400000,600000000,100000000,-49600000,49600000,49600000,-99200000⟩ ⟨(by intro hh;decide),Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩;norm_num [T60.EvenLine74.total] at e;change (131072248+((-3000)*q.cr+((-500)*q.joint+((-1)*q.x10+((-2)*q.x14+((-496)*q.x15+((-248)*q.x16+((-374)*q.x17+(249*q.x18+(121*q.x19+((-248)*q.x27+((-500)*q.x4+((-336)*q.x5+(502*q.x6+248*q.x8))))))))))))))<=0;dsimp only [q];linarith only [e]) | true=>left;exact(by have e:=bill ⟨-100000000,-100000000,25000000,25000000,0,-25000000,600000000,0,0,0,-50000000,0⟩ ⟨(by intro hh;cases hh),Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩;norm_num [T60.EvenLine74.total] at e;change (1048576+((-48)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(1*q.x18+(1*q.x19+(4*q.x27+((-8)*q.x4+8*q.x6))))))))))<=0;dsimp only [q];linarith only [e])) L9 (atom11130 q gate.crossEven73x77) (LF6068 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (LF5162 q (by simpa only [q,y0] using prices)) (LF5165 q (by simpa only [q,y0] using prices)) J7 a12 a13 a30 y6 y5 z7 j3 z8 p6 j9 (ugK q bad) y1 z3 y2 y7 z1 y8 y3 y9 h3
 ·by_contra! bad
  exact uB1A (z:=q) (uf5 q (le_refl 0)) (payR3012356000 q (by simpa only [q,y0] using prices)) (payR3018258000 q (by simpa only [q,y0] using prices)) L9 (LF5162 q (by simpa only [q,y0] using prices)) (uCFt q band) (half77 q band) (lift78x181584 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) (boost77x151043 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF6068 q (by simpa only [q,y0] using prices)) j3 z0 y3 (LF5165 q (by simpa only [q,y0] using prices)) a12 a30 y6 y5 z7 z8 p6 j9 (ugJ q bad) y1 z3 y2 y4 y7 z1 y8 y9 L6 h3 H6
 ·by_contra! bad
  exact uB1B (z:=q) (payR3018258000 q (by simpa only [q,y0] using prices)) a11 j9 y8 (LF6068 q (by simpa only [q,y0] using prices)) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,Or.inl rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) a8 (LF5164 q (by simpa only [q,y0] using prices)) a9 a19 a30 y6 y5 z7 z8 p6 (ugC q bad) z0 y1 z3 y2 y4 y7 z1 j8 y3 H7 L6 J2
 ·by_contra! bad
  exact uB1C (z:=q) (atom11130 q gate.crossEven73x77) (lift78x181584 q (by simpa only [q,y0] using prices)) (payR3012356000 q (by simpa only [q,y0] using prices)) (payR3018258000 q (by simpa only [q,y0] using prices)) (payR3023405000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (uAwv q (by simpa only [q,y0] using prices)) a12 a30 y9 (LF5162 q (by simpa only [q,y0] using prices)) (LF5165 q (by simpa only [q,y0] using prices)) K2 J0 a9 a10 a13 a19 p0 y6 y5 z7 j3 z8 p6 j9 (ugE q bad) z0 y1 j0 z3 y2 y4 y7 z1 y8 j8 y3 K4 J2 L9 H6 J7 D5
 ·by_contra! bad
  exact uBtI (z:=q) (lift78x181584 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (payR3018258000 q (by simpa only [q,y0] using prices)) (payR3023405000 q (by simpa only [q,y0] using prices)) (give29 q (by simpa only [q,y0] using prices)) (LF6068 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) z7 a30 L6 a8 (LF5164 q (by simpa only [q,y0] using prices)) z0 a10 (atom11 q gate.crossFour73) a12 a13 a19 p0 y6 y5 j3 z8 p6 j9 (ugB q bad) K2 y1 z3 y2 y4 y7 z1 y8 j8 y3 y9 J2 G8 L9 H6 Q8 H3 J0
 ·by_contra! bad
  have H2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have L2:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1D (z:=q) (atom19 q gate.short41b) (payR3018258000 q (by simpa only [q,y0] using prices)) (payR3023405000 q (by simpa only [q,y0] using prices)) (atom4823 q j6) (LF6268 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (ud3 q b.p8) (LF6068 q (by simpa only [q,y0] using prices)) (LF6269 q (by simpa only [q,y0] using prices)) (LF6270 q (by simpa only [q,y0] using prices)) K3 (LF6271 q (by simpa only [q,y0] using prices)) a20 j0 a30 (LF5163 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (LF5164 q (by simpa only [q,y0] using prices)) J7 a9 z4 z6 y6 y5 z7 p6 j9 (uhRWide q b.n3 j6) y1 z3 y2 y4 y7 y8 j8 y3 L6 J2 G8 H6
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uB1E (z:=q) (uf5 q (le_refl 0)) (payR3012356000 q (by simpa only [q,y0] using prices)) (payR3018258000 q (by simpa only [q,y0] using prices)) (payR3023405000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) p0 y6 z7 j3 p6 j9 (LF5162 q (by simpa only [q,y0] using prices)) (LF6068 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (lift78x181584 q (by simpa only [q,y0] using prices)) J0 a13 y9 a12 a30 y5 z8 (umf q badR) (ugj q badL) z0 y1 z3 y2 y4 y7 z1 y8 j8 y3 J2 h3 L9 H6
theorem uCX8 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have h4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a21:=atom21 q fit.spread
 have a30:=atom30 q fine512
 have a35:=atom35 q fit.volume
 have z4:=udf q b.p15
 have z6:=udr q b.p10
 have p0:=ug9 q b.p12
 have w5:=ud8 q r.r0
 have w6:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have w1:=ueE q r.r6
 have p1:=uk5 q r.r7
 have p6:=um4 q cut
 have j9:=unM q mn
 have H5:=u3r q ri
 have y1:=udW q r.dn
 have j5:=ugu q r.ht
 have y2:=udy q r.un
 have L0:=ujs q r.ixn
 have w7:=ufd q r.ha
 have w9:=ufe q r.sn
 have y4:=udX q b.p9
 have y7:=udY q b.p16
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have y3:=udh q b.n0
 have z5:=ueh q b.n1
 have y9:=udt q b.n3
 have H7:=give29 q prices
 have G7:=uAwh q prices
 have h3:=uAwv q prices
 have C0:=uCLC q prices
 have Q2:=uAyR q prices
 have L9:=uAyZ q prices
 have H6:=uAyu q prices
 have Q8:=uAzL q prices
 have L1:=uwu q fst
 have H3:=uwv q h4
 have C2:=uCGC q geo.tr.1
 constructor
 ·by_contra! bad
  exact done35 (z:=q) (uz4 q r.r5) (payR3018258000 q prices) (payR3023405000 q prices) H7 (LF6136 q prices) (LF6269 q prices) (uADr q r.r1) (ugD78a q mv.dn mv.tn (w2 mv.dn bad)) (BF9002 q geo.tr.1) z5 (guard77x9640 q gate.nqFour76) (ugD77a q mv.dn mv.tn (w2 mv.dn bad)) y4 y9 (LF5162 q prices) (LF6272 q prices) (LF6068 q prices) (BF9010 q band) a10 (atom11 q gate.crossFour73) a30 w5 w6 y5 w1 p1 p6 j9 (ugDOld77 q mv.dn mv.tn (w2 mv.dn bad)) y1 j5 y2 w7 w9 y7 z1 y8 y3 L9 Q8
 ·by_contra! bad
  exact done36 (z:=q) (lift78x181584 q prices) (payR3018258000 q prices) (payR3023405000 q prices) (give29 q prices) (LF6068 q prices) (uiy q b.r0) (uiz q b.r3) a30 z5 (uf5 q mv.tn) (LF5162 q prices) a8 a19 y6 y5 w1 p1 p6 j9 (ugb q bad) H5 y1 j5 y2 L0 y4 y7 z1 y8 y9 G7 H6
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done37 (z:=q) (lift78x181584 q prices) (atom19 q gate.short41b) (payR3012356000 q prices) (payR3023155000 q prices) (atom8 q gate.cross15) (atom12 q gate.cross3) (uf5 q r.tn) (give76 q prices) (atom11130 q gate.crossEven73x77) (LF5165 q prices) (LF5263 q prices) (uej q band.cc) (LF5262 q prices) (LF6068 q prices) (uiy q b.r0) (uiz q b.r3) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (ue8 q r.r3) w6 (uft q boost0) (uiY q bound) w7 w9 (u3s q boostT) w5 (uADr q r.r1) (BF8033 q band) a10 a13 a21 a30 a35 z4 z6 p0 y6 y5 w1 p1 p6 j9 y1 y2 L0 y4 y7 z1 y8 y3 z5 y9 H7 h3 C0 Q2 H6 L1 H3 C2 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a12:=atom12 q gate.cross3
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q z2
   have h9:=ue8 q r.r3
   have z6:=udr q b.p10
   have S4:=uADr q r.r1
   have p0:=ug9 q b.p12
   have w5:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y5:=ueR q b.p17
   have w1:=ueE q r.r6
   have p1:=uk5 q r.r7
   have p6:=um4 q cut
   have j4:=uft q boost0
   have z0:=uej q band.cc
   have y1:=udW q r.dn
   have S6:=uiY q bound
   have L3:=uid q gm
   have y2:=udy q r.un
   have w7:=ufd q r.ha
   have H4:=ug3 q jn
   have J4:=umJ q ln
   have w9:=ufe q r.sn
   have y4:=udX q b.p9
   have y7:=udY q b.p16
   have y8:=ueC q b.p14
   have y3:=udh q b.n0
   have z5:=ueh q b.n1
   have y9:=udt q b.n3
   have G4:=give21 q prices
   have C1:=uCLE q prices
   have Q2:=uAyR q prices
   have L1:=uwu q fst
   have C3:=uCGD q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done38 (z:=q) (uiz q b.r3) (payR3018258000 q prices) (payR3023155000 q prices) (ujs q r.ixn) (atom180591 q z2) (half1024Top79 q band) (uwd q b.r2) (uiE q gn) (atom11130 q gate.crossEven73x77) (atom180607 q z2) (lift78x191038 q prices) (uge q lm) (atom140972 q gate.crossRear9) (boost77x158327 q prices) (half77 q band) (atom4817 q z2) (LF6068 q prices) (uiy q b.r0) (atom30 q fine512) (LF5262 q prices) (unM q (by have v75:=band.mn;norm_num at v75;exact v75)) (atom3 q bad4) (LF5263 q prices) (LF5165 q prices) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a12 a13 a17 h9 z6 S4 p0 w5 y6 y5 w1 p1 p6 j4 z0 y1 S6 L3 y2 w7 H4 J4 w9 y4 y7 y8 y3 z5 y9 G4 C1 Q2 L1 C3
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q z2
   have a43:=atom43 q fit.area
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have w1:=ueE q r.r6
   have p1:=uk5 q r.r7
   have p6:=um4 q cut
   have j9:=unM q mn
   have j4:=uft q boost0
   have y1:=udW q r.dn
   have S7:=ulq q jt
   have j5:=ugu q r.ht
   have y2:=udy q r.un
   have L4:=uiE q gn
   have w7:=ufd q r.ha
   have J4:=umJ q ln
   have h0:=uge q lm
   have w9:=ufe q r.sn
   have y7:=udY q b.p16
   have z1:=uhS q b.p13
   have y8:=ueC q b.p14
   have G4:=give21 q prices
   have G7:=uAwh q prices
   have X9:=uCK5 q prices
   by_contra! bad
   exact done39 (z:=q) (lift78x191038 q prices) (give29 q prices) (boost77x158327 q prices) (lift78x181584 q prices) (uz4 q r.r5) (atom4817 q z2) (guard77x9640 q gate.nqFour76) (half77 q band) (atom12 q gate.cross3) (udh q b.n0) (give76 q prices) (LF6068 q prices) (LF6136 q prices) (uADr q r.r1) (uej q band.cc) (ujf q b.p13) (LF5263 q prices) (ue8 q r.r3) (uwu q fst) (uwv q h4) (uCGD q band) (uwd q b.r2) (uiY q bound) (atom30 q fine512) (uAyR q prices) (w4 q fit.low) (w0 q fit.range) (LF5162 q prices) (LF5165 q prices) (ug3 q jn) a9 a10 a17 a43 w5 w6 w1 p1 p6 j9 (ugM q bad) j4 y1 S7 j5 y2 L4 w7 J4 h0 w9 y7 z1 y8 G4 G7 X9
theorem uDfP {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have S3:F9045 q:=by cases flat with | false=>right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true=>left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have ht:(0:ℚ)=0:=rfl
 have h4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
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
 have h6:=band.fine (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q h6
 have z4:=udf q b.p15
 have z6:=udr q b.p10
 have p0:=ug9 q b.p12
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have z7:=uiy q b.r0
 have j3:=uoP q b.r1
 have z8:=uiz q b.r3
 have p4:=umS q cut
 have H0:=uoQ q mn
 have H5:=u3r q ri
 have z0:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have w8:=ueb q band.cap
 have y4:=udX q b.p9
 have y7:=udY q b.p16
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have D8:=uqA q b.hz
 have y3:=udh q b.n0
 have z5:=ueh q b.n1
 have y9:=udt q b.n3
 have J1:=give75 q (by simpa only [q,y0] using prices)
 have L7:=uAwQ q (by simpa only [q,y0] using prices)
 have D9:=uCLK q (by simpa only [q,y0] using prices)
 have L8:=uAxx q (by simpa only [q,y0] using prices)
 have j1:=uAx9 q (by simpa only [q,y0] using prices)
 have G0:=uCLs q (by simpa only [q,y0] using prices)
 have S2:=uAzD q (by simpa only [q,y0] using prices)
 have H3:=uwv q h4
 have J0:=u4T q geo.tr.1
 have D5:=uyj q geo.tr.1
 have G2:=uAAm q band
 have J8:=uCFc q band
 constructor
 ·by_contra! bad
  exact uB1F (z:=q) a10 a19 a28 y6 y5 z7 z8 p4 (ugS q bad) z0 y1 z3 y2 y4 y7 z1 y3 y9 J1 j1
 ·by_contra! bad
  exact uB1G (z:=q) (atom18 q gate.short63) (uf5 q (le_refl 0)) (LF6207 q (by simpa only [q,y0] using prices)) y3 (LF5166 q (by simpa only [q,y0] using prices)) y8 j1 z5 (BF9028 q band) a9 a20 a28 y6 y5 z7 z8 p4 (uf9 q bad) z0 y1 z3 y2 w8 y4 y7 z1 J1 L7 D9
 ·by_contra! bad
  exact uB1H (z:=q) (payR4013812000 q (by simpa only [q,y0] using prices)) (payR4018238000 q (by simpa only [q,y0] using prices)) (LF5266 q (by simpa only [q,y0] using prices)) D9 (uiN q b.p16) (uuE q rfl) (LF6207 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (boost77x20933 q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])) (usA q geo.tr.2) (u2A q geo.tr.1) (uCEl q band) (uCEm q band) (uAvb q band) G2 (uAeu q geo.tr.1) (BF8048 q band) (BF9039 q band) (uf5 q le_rfl) (LF6145 q (by simpa only [q,y0] using prices)) (LF6144 q (by simpa only [q,y0] using prices)) z5 H5 z4 z6 (ud3 q b.p8) (LF6204 q (by simpa only [q,y0] using prices)) S2 (LF6205 q (by simpa only [q,y0] using prices)) (BF9017 q gate.crossEven75) S3 a12 H0 y4 (LF5036 q (by simpa only [q,y0] using prices)) (LF5035 q (by simpa only [q,y0] using prices)) w8 (LF5038 q (by simpa only [q,y0] using prices)) p0 y8 J1 H3 J8 a13 a28 (atom34 q bad) y6 y5 z7 j3 z8 p4 z0 y1 z3 y2 y7 z1 y3 y9 L7 L8 G0
 ·by_contra! bad
  exact uB1I (z:=q) (payR4013812000 q (by simpa only [q,y0] using prices)) (atom8 q gate.cross15) a19 a28 H0 y8 (LF6207 q (by simpa only [q,y0] using prices)) (uCGA q band) (uAez q band) a9 a20 y6 y5 z7 z8 p4 (ugA q bad) z0 y1 z3 y2 w8 y4 y7 z1 y3 J1 D9 j1
 ·by_contra! bad
  exact uB1J (z:=q) (atom11130 q gate.crossEven73x77) (udt q b.n3) (payR4013812000 q (by simpa only [q,y0] using prices)) (payR4018238000 q (by simpa only [q,y0] using prices)) (uAer q band) a28 j3 z0 J1 (atom140972 q gate.crossRear9) (atom11 q gate.crossFour73) a12 y6 y5 z7 z8 p4 H0 (ugL q bad) y1 z3 y2 w8 y4 y7 z1 y8 y3 L7 j1
 ·by_contra! bad
  exact uB1K (z:=q) (ujf q b.p13) (payR4013812000 q (by simpa only [q,y0] using prices)) (payR4018238000 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (LF6144 q (by simpa only [q,y0] using prices)) H5 J1 (LF6145 q (by simpa only [q,y0] using prices)) (BF9017 q gate.crossEven75) S3 z6 a12 H0 (uiN q b.p16) (LF5035 q (by simpa only [q,y0] using prices)) w8 (uf5 q le_rfl) (LF5038 q (by simpa only [q,y0] using prices)) (LF5036 q (by simpa only [q,y0] using prices)) p0 (LF5039 q (by simpa only [q,y0] using prices)) z4 y4 (ud3 q b.p8) z5 y8 (uwd q b.r2) H3 J8 (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8034 q band) (BF8039 q band) (BF8037 q band) a13 a28 y6 y5 z7 j3 z8 p4 (ugK q bad) z0 y1 z3 y2 y7 z1 y3 y9 L7 L8 G0
 ·by_contra! bad
  exact uB1L (z:=q) (atom11130 q gate.crossEven73x77) (uwd q b.r2) (payR4013812000 q (by simpa only [q,y0] using prices)) (payR4018238000 q (by simpa only [q,y0] using prices)) H0 (atom140972 q gate.crossRear9) (BF9003 q geo.tr.2) (ud3 q b.p8) (uuE q rfl) (boost77x20933 q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])) z4 z6 H3 H5 y4 z5 (LF6205 q (by simpa only [q,y0] using prices)) (LF6144 q (by simpa only [q,y0] using prices)) p0 w8 y8 J1 L7 S2 (ujf q b.p13) S3 a12 a13 a28 y6 y5 z7 j3 z8 p4 (ugJ q bad) z0 y1 z3 y2 y7 z1 y3 y9 L8 G0
 ·by_contra! bad
  have K9:F378502 q:=by
   have e:=bill ⟨-100000000,-168000000,50000000,34000000,-12000000,-48000000,12000000,52000000,0,0,0,28000000⟩ ⟨by intro;decide,by exact⟨rfl,rfl⟩⟩
   dsimp only [F378502,RationalRows.holds,coords,R378502,RationalRows.qval,RationalRows.coord,q]
   norm_num [T60.EvenLine74.total] at e
   linear_combination (1/2000000:ℚ)*e
  exact uB1M (z:=q) (payR4013812000 q (by simpa only [q,y0] using prices)) a11 (atom18 q gate.short63) (uf5 q (le_refl 0)) y8 (LF6207 q (by simpa only [q,y0] using prices)) (by have e:=bill ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (uAez q band) (u0O q band) a9 a20 w8 (guard77x9642 q gate.cross22) K9 D8 (guard77x9640 q gate.nqFour76) a10 a19 a28 y6 y5 z7 z8 p4 (ugC q bad) z0 y1 z3 y2 y4 y7 z1 y3 y9 J1 j1
 ·by_contra! bad
  exact uB1N (z:=q) (atom11130 q gate.crossEven73x77) (uoP q b.r1) (atom140972 q gate.crossRear9) (uhS q b.p13) (uqA q b.hz) (ueh q b.n1) (payR4013812000 q (by simpa only [q,y0] using prices)) (payR4018238000 q (by simpa only [q,y0] using prices)) (LF5266 q (by simpa only [q,y0] using prices)) (LF6207 q (by simpa only [q,y0] using prices)) a13 a28 p0 y6 y5 z7 z8 p4 H0 (ugE q bad) H5 z0 y1 z3 y2 y4 y7 y8 y3 L8 j1 S2 D5
 ·by_contra! bad
  exact uBtJ (z:=q) (atom11130 q gate.crossEven73x77) (ueb q band.cap) (payR4018238000 q (by simpa only [q,y0] using prices)) (LF5266 q (by simpa only [q,y0] using prices)) a10 a13 a19 a28 p0 y6 y5 z7 j3 p4 H0 (ugB q bad) z0 y1 z3 y2 y4 y7 z1 y8 D8 y3 y9 L8 j1 S2 H3 J0
 ·by_contra! bad
  have H2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have L2:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1O (z:=q) (uqA q b.hz) (payR4013812000 q (by simpa only [q,y0] using prices)) w8 (guard77x9642 q gate.cross22) (LF6207 q (by simpa only [q,y0] using prices)) a13 (LF5038 q (by simpa only [q,y0] using prices)) (uiN q b.p16) z1 (atom4823 q j6) (atom18 q gate.short63) j1 (LF6208 q (by simpa only [q,y0] using prices)) H3 J0 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9028 q band) (BF9048 q band) (BF9044 q band) (BF9018 q band) S3 L7 (uf5 q le_rfl) (LF5166 q (by simpa only [q,y0] using prices)) (ud3 q b.p8) z0 J8 (BF8039 q band) a9 a20 a28 z4 z6 y6 y5 z7 p4 H0 (uhRWide q b.n3 j6) y1 z3 y2 y4 y7 y8 y3 z5 D9 J8 G2
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  have X0:F378505 q:=by
   have e:=bill ⟨0,-175000000,50000000,37500000,-62500000,-50000000,12500000,50000000,0,0,0,0⟩ ⟨by intro;decide,by exact⟨rfl,rfl⟩⟩
   dsimp only [F378505,RationalRows.holds,coords,R378505,RationalRows.qval,RationalRows.coord,q]
   norm_num [T60.EvenLine74.total] at e
   linear_combination (1/12500000:ℚ)*e
  exact uB1P (z:=q) (payR4018238000 q (by simpa only [q,y0] using prices)) (uCLK q (by simpa only [q,y0] using prices)) (uwv q h4) j3 (uiN q b.p16) X0 z6 (atom140972 q gate.crossRear9) (split145014 q gate.cross145014) (BF9003 q geo.tr.2) (uuE q rfl) (atom11130 q gate.crossEven73x77) (boost77x20933 q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])) a12 y6 z7 p4 H0 j1 (LF5036 q (by simpa only [q,y0] using prices)) p0 J0 a13 a28 y5 z8 (umf q badR) (ugj q badL) z0 y1 z3 y2 y4 y7 z1 y8 y3 y9 L7 L8 G0
theorem uCX9 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have S3:F9045 q:=by cases flat with | false=>right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true=>left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have h4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have h6:=band.fine (by decide)
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a21:=atom21 q fit.spread
 have a28:=atom28 q h6
 have a35:=atom35 q fit.volume
 have a43:=atom43 q fit.area
 have z4:=udf q b.p15
 have z6:=udr q b.p10
 have p0:=ug9 q b.p12
 have w5:=ud8 q r.r0
 have w6:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have w1:=ueE q r.r6
 have p1:=uk5 q r.r7
 have p4:=umS q cut
 have H0:=uoQ q mn
 have H5:=u3r q ri
 have z0:=uej q band.cc
 have y1:=udW q r.dn
 have j0:=uf5 q r.tn
 have j5:=ugu q r.ht
 have y2:=udy q r.un
 have L0:=ujs q r.ixn
 have w7:=ufd q r.ha
 have w8:=ueb q band.cap
 have w9:=ufe q r.sn
 have y4:=udX q b.p9
 have y7:=udY q b.p16
 have X4:=ujf q b.p13
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have y3:=udh q b.n0
 have z5:=ueh q b.n1
 have y9:=udt q b.n3
 have L7:=uAwQ q prices
 have G6:=uAwY q prices
 have D0:=uAfh q prices
 have G9:=uAwt q prices
 have Q1:=uAxm q prices
 have L8:=uAxx q prices
 have S2:=uAzD q prices
 have K6:=uAez q band
 have Q9:=u0O q band
 have L1:=uwu q fst
 have H3:=uwv q h4
 have K7:=uCGE q band
 have C4:=uCGF q band
 have J0:=u4T q geo.tr.1
 have C5:=uAAn q geo.tr.2
 constructor
 ·by_contra! bad
  exact done40 (z:=q) (payR3022730000 q prices) (ugD78a q mv.dn mv.tn (w2 mv.dn bad)) (guard77x9640 q gate.nqFour76) y9 (LF6205 q prices) (LF6204 q prices) (LF6260 q prices) (BF9028 q band) H0 z5 (LF5264 q prices) (LF5265 q prices) (LF5266 q prices) (uADr q r.r1) (atom9 q gate.crossPlus73) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))<=0;dsimp only [q];linarith only [mv.roof.lq]) (LF5036 q prices) y8 (ue8 q r.r3) K6 L1 H3 K7 (BF8037 q band) a10 (atom11 q gate.crossFour73) a28 a35 a43 w5 w6 y5 w1 p1 p4 (ugDOld77 q mv.dn mv.tn (w2 mv.dn bad)) z0 y1 j5 y2 w7 w9 y7 z1 y3 S2
 ·by_contra! bad
  exact done41 (z:=q) (atom10 q gate.crossFour68) (ugu q r.ht) (payR3022730000 q prices) (payR4013812000 q prices) (payR4018238000 q prices) j0 y8 (LF6145 q prices) (LF6207 q prices) (uCEl q band) (uiy q b.r0) (uiz q b.r3) p4 a28 z0 y1 y2 w8 z5 L8 a8 (LF5265 q prices) a19 a43 y6 y5 w1 p1 H0 (ugb q bad) H5 L0 y4 y7 z1 y9
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done42 (z:=q) (atom19 q gate.short41b) (payR3022730000 q prices) (payR4013812000 q prices) (payR4018238000 q prices) (give75 q prices) (uuE q rfl) (LF5036 q prices) (LF6245 q prices) (boost77x20933 q prices rfl (by norm_num [q,ht,hu])) (boost77x39601 q prices) (boost77x160522 q prices) (lift78x191043 q prices) (lift78x231982 q prices) (LF6145 q prices) (LF6207 q prices) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (atom11130 q gate.crossEven73x77) H0 (uiz q b.r3) (uiy q b.r0) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (LF5035 q prices) a8 a10 (atom11 q gate.crossFour73) a12 a13 a21 a28 a35 z4 z6 p0 y6 y5 w1 p1 p4 H5 z0 y1 j0 y2 L0 w8 y4 y7 X4 z1 y8 y3 z5 y9 L7 G6 D0 G9 Q1 L8 L1 H3 K7 K6 C4 Q9 J0 C5 (utf q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have h6:=band.fine (by decide)
   have a11:=atom11 q gate.crossFour73
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q z2
   have a21:=atom21 q fit.spread
   have a28:=atom28 q h6
   have a35:=atom35 q fit.volume
   have h9:=ue8 q r.r3
   have z6:=udr q b.p10
   have S4:=uADr q r.r1
   have p0:=ug9 q b.p12
   have w5:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y5:=ueR q b.p17
   have w1:=ueE q r.r6
   have p1:=uk5 q r.r7
   have p4:=umS q cut
   have H0:=uoQ q mn
   have j4:=uft q boost0
   have z0:=uej q band.cc
   have y1:=udW q r.dn
   have L3:=uid q gm
   have y2:=udy q r.un
   have w7:=ufd q r.ha
   have H4:=ug3 q jn
   have J4:=umJ q ln
   have h0:=uge q lm
   have w9:=ufe q r.sn
   have y4:=udX q b.p9
   have y7:=udY q b.p16
   have z1:=uhS q b.p13
   have y8:=ueC q b.p14
   have y3:=udh q b.n0
   have z5:=ueh q b.n1
   have y9:=udt q b.n3
   have G6:=uAwY q prices
   have D0:=uAfh q prices
   have G9:=uAwt q prices
   have Q1:=uAxm q prices
   have Q9:=u0O q band
   have L1:=uwu q fst
   have C6:=uAvk q band
   have C7:=uAvl q band
   have C8:=uCGG q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done43 (z:=q) (atom180607 q z2) (payR4018238000 q prices) (atom791719 q z2) (atom791729 q z2) (LF6145 q prices) (atom180567 q z2) (lift78x231982 q prices) (uiE q gn) (lift78x191043 q prices) (atom180591 q z2) (uwd q b.r2) (atom4818 q bad8) (LF5035 q prices) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (boost77x20425 q prices) (boost77x25472 q prices) (boost77x39601 q prices) (atom140972 q gate.crossRear9) (boost77x160522 q prices) (uAet q band) (span128x77 q band) (LF6244 q prices) (atom4817 q z2) (LF6245 q prices) (udf q b.p15) (atom43 q fit.area) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (H9 q fit.width) (ugu q r.ht) (BF9039 q band) (BF9060 q band) (BF9057 q band) (BF9020 q band) S3 (atom12 q gate.cross3) (uiy q b.r0) (uiz q b.r3) (ujs q r.ixn) (by change ((-1)*q.db+q.du)<=0;dsimp only [q];linarith only [bound]) (LF5036 q prices) (LF5037 q prices) (atom3 q bad4) (atom0 q bad5) (LF5038 q prices) (LF5039 q prices) (BF8004 q geo.tr.2) (BF8009 q band) (BF8010 q band) (BF8011 q band) (atom2 q bad3) (atom5 q bad0) (atom6 q bad6) (atom7 q bad7) (atom11 q gate.crossFour73) a13 a17 a21 a28 a35 h9 z6 S4 p0 w5 y6 y5 w1 p1 p4 H0 j4 z0 y1 L3 y2 w7 H4 J4 h0 w9 y4 y7 z1 y8 y3 z5 y9 G6 D0 G9 Q1 L1 C6 C7 C8 Q9
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q z2
   have a43:=atom43 q fit.area
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have w1:=ueE q r.r6
   have p1:=uk5 q r.r7
   have p4:=umS q cut
   have j4:=uft q boost0
   have z0:=uej q band.cc
   have y1:=udW q r.dn
   have j5:=ugu q r.ht
   have y2:=udy q r.un
   have L4:=uiE q gn
   have w7:=ufd q r.ha
   have H4:=ug3 q jn
   have h0:=uge q lm
   have w9:=ufe q r.sn
   have y7:=udY q b.p16
   have z1:=uhS q b.p13
   have y8:=ueC q b.p14
   have y3:=udh q b.n0
   have y9:=udt q b.n3
   have X6:=uCIm q prices
   have D0:=uAfh q prices
   have j1:=uAx9 q prices
   by_contra! bad
   exact done44 (z:=q) (lift78x191043 q prices) (payR4013812000 q prices) (ueR q b.p17) (uiz q b.r3) (atom28 q h6) (ueb q band.cap) (udX q b.p9) (w4 q fit.low) (w0 q fit.range) (LF5036 q prices) a10 a17 a43 w5 w6 w1 p1 p4 (ugM q bad) j4 z0 y1 j5 y2 L4 w7 H4 h0 w9 y7 z1 y8 y3 y9 X6 D0 j1
theorem uDfQ {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)) (w:upH .even 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
 have z4:=udf q b.p15
 have z6:=udr q b.p10
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have z7:=uiy q b.r0
 have j3:=uoP q b.r1
 have z8:=uiz q b.r3
 have p7:=um5 q cut
 have j7:=unN q mn
 have z0:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have y4:=udX q b.p9
 have y7:=udY q b.p16
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have j8:=ug5 q rfl
 have D8:=uqA q b.hz
 have y3:=udh q b.n0
 have z5:=ueh q b.n1
 have y9:=udt q b.n3
 have H7:=give30 q (by simpa only [q,y0] using prices)
 have S8:=give46 q (by simpa only [q,y0] using prices)
 have S9:=give85 q (by simpa only [q,y0] using prices) rfl
 have h3:=uAww q (by simpa only [q,y0] using prices)
 have S1:=uCLQ q (by simpa only [q,y0] using prices)
 have j1:=uAyA q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  exact uB1Q (z:=q) a10 a19 a31 y6 y5 z7 z8 p7 (ugS q bad) z0 y1 z3 y2 y4 y7 z1 y3 y9 H7 j1
 ·by_contra! bad
  exact uB1R (z:=q) (atom18 q gate.short63) z5 (uf5 q le_rfl) (LF6017 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) a31 y6 y5 z7 z8 p7 j7 (uf9 q bad) y1 z3 y2 y4 y7 z1 y8 j8 y3 S9 h3 j1
 ·by_contra! bad
  exact uB1S (z:=q) (atom11130 q gate.crossEven73x77) (payR5016229000 q (by simpa only [q,y0] using prices)) (payR5016322000 q (by simpa only [q,y0] using prices)) y3 z5 (LF6017 q (by simpa only [q,y0] using prices)) (LF6143 q (by simpa only [q,y0] using prices)) a13 j3 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5045 q (by simpa only [q,y0] using prices)) a12 a31 (atom34 q bad) y6 y5 z7 z8 p7 j7 y1 z3 y2 y4 y7 z1 y8 y9 S8 h3 S1
 ·by_contra! bad
  exact uB1T (z:=q) (atom10 q gate.crossFour68) (uej q band.cc) (payR5016229000 q (by simpa only [q,y0] using prices)) a20 y3 (LF6017 q (by simpa only [q,y0] using prices)) a9 a19 a31 y6 y5 z7 z8 p7 j7 (ugA q bad) y1 z3 y2 y4 y7 z1 y8 H7 S1 j1
 ·by_contra! bad
  exact uB1U (z:=q) (atom11130 q gate.crossEven73x77) (udr q b.p10) (uoP q b.r1) (uqA q b.hz) (ueh q b.n1) (payR5016229000 q (by simpa only [q,y0] using prices)) (payR5016322000 q (by simpa only [q,y0] using prices)) (uCLQ q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (uAev q geo.tr.2) a12 a13 y9 (uf5 q le_rfl) (LF5045 q (by simpa only [q,y0] using prices)) a9 a31 y6 y5 z7 z8 p7 j7 (ugL q bad) y1 z3 y2 y4 y7 z1 y8 j8 y3 S9 h3 j1
 ·by_contra! bad
  exact uB1V (z:=q) (ueh q b.n1) (payR5016229000 q (by simpa only [q,y0] using prices)) (payR5016322000 q (by simpa only [q,y0] using prices)) (uCLQ q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (LF6017 q (by simpa only [q,y0] using prices)) (LF6143 q (by simpa only [q,y0] using prices)) a12 a13 a31 y6 y5 z7 j3 z8 p7 j7 (ugK q bad) y1 z3 y2 y7 z1 y8 y3 y9 h3
 ·by_contra! bad
  exact uB1W (z:=q) (payR5016229000 q (by simpa only [q,y0] using prices)) (payR5016322000 q (by simpa only [q,y0] using prices)) (uiN q b.p16) (LF6017 q (by simpa only [q,y0] using prices)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (gridBand793612 q band) (gridBand793618 q band) z6 (ug9 q b.p12) z5 (atom11130 q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (uAeu q geo.tr.1) (BF8012 q band) j3 z0 y3 (LF6143 q (by simpa only [q,y0] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5045 q (by simpa only [q,y0] using prices)) a12 a31 y6 y5 z7 z8 p7 j7 (ugJ q bad) y1 z3 y2 y4 y7 z1 y8 y9 H7 h3 S1
 ·by_contra! bad
  exact uB1X (z:=q) a11 (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,Or.inl rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) a9 a20 a31 y6 y5 z7 z8 p7 j7 (ugC q bad) y1 z3 y2 y4 y7 z1 y8 j8 y3 H7 S9
 ·by_contra! bad
  exact uB1Y (z:=q) (atom10 q gate.crossFour68) (uoP q b.r1) (uqA q b.hz) (payR5016229000 q (by simpa only [q,y0] using prices)) (payR5016322000 q (by simpa only [q,y0] using prices)) a12 (ug9 q b.p12) y6 z7 z0 j1 (LF6017 q (by simpa only [q,y0] using prices)) (LF6143 q (by simpa only [q,y0] using prices)) (BF9002 q geo.tr.1) h3 (atom11 q gate.crossFour73) a31 y5 z8 p7 j7 (ugE q bad) y1 z3 y2 y4 y7 z1 y8 y3 z5 y9 S8 S1
 ·by_contra! bad
  exact uBtK (z:=q) (atom11130 q gate.crossEven73x77) (payR5016229000 q (by simpa only [q,y0] using prices)) a12 (ug9 q b.p12) y6 j3 z0 j8 S9 j1 (LF6017 q (by simpa only [q,y0] using prices)) (BF9002 q geo.tr.1) a10 a19 a31 y5 z8 p7 j7 (ugB q bad) y1 z3 y2 y7 z1 y8 D8 y3 z5 y9 S1
 ·by_contra! bad
  have H2:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have L2:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1Z (z:=q) (payR5016229000 q (by simpa only [q,y0] using prices)) (uCLQ q (by simpa only [q,y0] using prices)) (atom4823 q j6) (atom18 q gate.short63) (LF6017 q (by simpa only [q,y0] using prices)) a31 (uf5 q le_rfl) (LF5045 q (by simpa only [q,y0] using prices)) (ud3 q b.p8) (BF8013 q band) a9 a20 z4 z6 y6 y5 z7 p7 j7 (uhRWide q b.n3 j6) y1 z3 y2 y4 y7 y8 j8 y3 z5 S9
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uB1a (z:=q) (udr q b.p10) (uoP q b.r1) (unN q mn) (uiN q b.p16) (ud3 q b.p8) (ujf q b.p13) (ueh q b.n1) (payR5016229000 q (by simpa only [q,y0] using prices)) (payR5016322000 q (by simpa only [q,y0] using prices)) (uAvQ q geo.tr.2) (uAev q geo.tr.2) (ug9 q b.p12) y6 z7 S1 (LF6017 q (by simpa only [q,y0] using prices)) (LF6143 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (gridBand793612 q band) (gridBand793618 q band) (gridBand793624 q band) a12 a13 a31 y5 z8 p7 (umf q badR) z0 y1 z3 y2 y4 y7 z1 y8 y3 y9 S8 h3
theorem uCYA {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a27:=atom27 q fit.size
 have a31:=atom31 q fine2048
 have a43:=atom43 q fit.area
 have p0:=ug9 q b.p12
 have w5:=ud8 q r.r0
 have w6:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have w1:=ueE q r.r6
 have p1:=uk5 q r.r7
 have p7:=um5 q cut
 have j7:=unN q mn
 have H5:=u3r q ri
 have y1:=udW q r.dn
 have j5:=ugu q r.ht
 have y2:=udy q r.un
 have L0:=ujs q r.ixn
 have w7:=ufd q r.ha
 have w9:=ufe q r.sn
 have y4:=udX q b.p9
 have y7:=udY q b.p16
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have y3:=udh q b.n0
 have y9:=udt q b.n3
 have S8:=give46 q prices
 have h3:=uAww q prices
 have D1:=uAfs q prices
 have D2:=uAf4 q prices
 have Q4:=uAyo q prices
 have K0:=uAvj q
 have D5:=uyj q geo.tr.1
 constructor
 ·by_contra! bad
  exact done45 (z:=q) (ue8 q r.r3) (udr q b.p10) (uiN q b.p16) (ugD147 q (w2 mv.dn bad)) (BF9003 q geo.tr.2) (uADr q r.r1) (uej q band.cc) y4 (BF8020 q mv.roof.sh) (BF9002 q geo.tr.1) (BF9022 q band) (guard77x9640 q gate.nqFour76) (ueh q b.n1) y9 (LF6017 q prices) a10 (atom11 q gate.crossFour73) a31 a43 w5 w6 y5 w1 p1 p7 j7 (ugDOld77 q mv.dn mv.tn (w2 mv.dn bad)) y1 j5 y2 w7 w9 y7 z1 y8 y3 S8
 ·by_contra! bad
  exact done46 (z:=q) (uiy q b.r0) (uiz q b.r3) p7 y1 y2 a31 y8 (ueh q b.n1) (uf5 q mv.tn) (LF6017 q prices) a19 a43 y6 y5 w1 p1 j7 (ugb q bad) H5 L0 y4 y7 z1 y9
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done47 (z:=q) (atom19 q gate.short41b) (ugu q r.ht) (uCLQ q prices) (liftEven4879 q prices) a10 (uej q band.cc) y3 y9 (atom140972 q gate.crossRear9) (lift78x231720 q prices) (BF8012 q band) (BF8013 q band) (atom12 q gate.cross3) (uiy q b.r0) (uiz q b.r3) (uf5 q r.tn) z1 (ueh q b.n1) (LF5044 q prices) (LF6017 q prices) (LF6143 q prices) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) a13 a27 a31 p0 y6 y5 w1 p1 p7 j7 H5 y1 y2 L0 y4 y7 y8 h3 D1 D2 Q4 D5 K0 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z2
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have h4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
    rcases geo.degrees.shifted with e|e
    ·left
     unfold terminalSmall.ut8 at e
     linear_combination e
    ·right
     unfold terminalSmall.umR at e
     linear_combination e
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a11:=atom11 q gate.crossFour73
   have a12:=atom12 q gate.cross3
   have a17:=atom17 q z2
   have z4:=udf q b.p15
   have X1:=uADq q r.hb
   have S4:=uADr q r.r1
   have w6:=uen q r.r4
   have y6:=ueo q b.p11
   have w1:=ueE q r.r6
   have p7:=um5 q cut
   have j7:=unN q mn
   have j4:=uft q boost0
   have y1:=udW q r.dn
   have L3:=uid q gm
   have y2:=udy q r.un
   have L0:=ujs q r.ixn
   have w7:=ufd q r.ha
   have H4:=ug3 q jn
   have h0:=uge q lm
   have w9:=ufe q r.sn
   have y4:=udX q b.p9
   have y7:=udY q b.p16
   have z1:=uhS q b.p13
   have y8:=ueC q b.p14
   have y3:=udh q b.n0
   have D1:=uAfs q prices
   have D2:=uAf4 q prices
   have Q4:=uAyo q prices
   have L1:=uwu q fst
   have H3:=uwv q h4
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done48 (z:=q) (atom10 q gate.crossFour68) (ugu q r.ht) (payR5016229000 q prices) (atom792411 q z2) (uiy q b.r0) (uiY q bound) (LF6017 q prices) (LF6143 q prices) (atom791719 q z2) (liftEven4879 q prices) (lift78x231720 q prices) (atom140972 q gate.crossRear9) (atom180567 q z2) (atom4820 q bad10) (uiz q b.r3) (atom4817 q z2) (atom4818 q bad8) (atom4821 q bad11) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (udt q b.n3) (atom7 q bad7) (umJ q ln) (BF9022 q band) (ud8 q r.r0) (ueR q b.p17) (atom27 q fit.size) (atom31 q fine2048) (LF5044 q prices) (uiE q gn) (uk5 q r.r7) (ueh q b.n1) (ug9 q b.p12) (uej q band.cc) (by change (2+(2*q.ix+((-1)*q.x1+q.x9)))<=0;dsimp only [q];linarith only [mv.roof.lbs]) (BF8012 q band) (BF8013 q band) (atom0 q bad5) (atom2 q bad3) (atom11 q gate.crossFour73) a12 a17 z4 X1 S4 w6 y6 w1 p7 j7 j4 y1 L3 y2 L0 w7 H4 h0 w9 y4 y7 z1 y8 y3 D1 D2 Q4 L1 H3
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q z2
   have a43:=atom43 q fit.area
   have w5:=ud8 q r.r0
   have w6:=uen q r.r4
   have w1:=ueE q r.r6
   have p1:=uk5 q r.r7
   have p7:=um5 q cut
   have j7:=unN q mn
   have j4:=uft q boost0
   have y1:=udW q r.dn
   have j5:=ugu q r.ht
   have y2:=udy q r.un
   have L4:=uiE q gn
   have w7:=ufd q r.ha
   have H4:=ug3 q jn
   have h0:=uge q lm
   have w9:=ufe q r.sn
   have y7:=udY q b.p16
   have z1:=uhS q b.p13
   have y8:=ueC q b.p14
   have y3:=udh q b.n0
   have D1:=uAfs q prices
   have X8:=uCK3 q prices
   have D2:=uAf4 q prices
   have j1:=uAyA q prices
   by_contra! bad
   exact done49 (z:=q) (payR5016229000 q prices) (LF5044 q prices) (LF6017 q prices) (atom12 q gate.cross3) (uwd q b.r2) (atom31 q fine2048) (w4 q fit.low) (w0 q fit.range) (uf5 q mv.tn) (LF5045 q prices) a9 a17 a43 w5 w6 w1 p1 p7 j7 (ugM q bad) j4 y1 j5 y2 L4 w7 H4 h0 w9 y7 z1 y8 y3 D1 X8 D2 j1
end ProximityPrize.SubmissionBinaryLower.ucl
