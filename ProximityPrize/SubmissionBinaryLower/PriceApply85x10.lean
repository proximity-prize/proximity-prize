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
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
private theorem w5 {x t a i:ℚ} (h:0<=x) (g:1640000<144*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 90000000
private theorem w2 (q:Site74) (h:q.x1+3*(q.x4+q.x5)<=348200):F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem H2 (q:Site74) (h:q.x4+q.x5<=20272):F5043 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem w3 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))<=2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0<=q.x6):F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0
 linarith only[h,nn]
private theorem y0 (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem stp256 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have y6:=udf q b.p15
 have y7:=udr q b.p10
 have H5:=ug9 q b.p12
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w0:=uiy q b.r0
 have S2:=uoP q b.r1
 have H3:=uiz q b.r3
 have p2:=um2 q cut
 have j4:=upi q mn
 have z5:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have w1:=uf5 q (le_refl 0)
 have z6:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have j9:=uiN q b.p16
 have z8:=ud3 q b.p8
 have S8:=ujf q b.p13
 have H6:=uhS q b.p13
 have y4:=ueI q band.xx
 have z3:=ueC q b.p14
 have w4:=ug5 q rfl
 have p4:=uqA q b.hz
 have y5:=udh q b.n0
 have z9:=ueh q b.n1
 have z4:=udt q b.n3
 have w9:=give26 q (by simpa only [q,y0] using prices)
 have h4:=give84 q (by simpa only [q,y0] using prices)
 have J6:=uCJV q (by simpa only [q,y0] using prices) rfl
 have H7:=uAxn q (by simpa only [q,y0] using prices)
 have D3:=uAxo q (by simpa only [q,y0] using prices)
 have D5:=uAFE q band
 have L4:=uvs q geo.tr.1
 have L5:=u0M q geo.tr.2
 have J8:=uAex q band
 have Q1:=uCF9 q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrb (z:=q) (payR23016412000 q (by simpa only [q,y0] using prices)) (uej q band.cc) (udh q b.n0) (LF6047 q (by simpa only [q,y0] using prices)) a19 y6 y7 y9 y8 p2 j4 (ugS q bad) y1 w1 y3 z1 (uer q fee pos) y2 z8 y4 z3 z4 w9 D3
  ·exact uBrc (z:=q) (payR23016412000 q (by simpa only [q,y0] using prices)) (udh q b.n0) (LF6047 q (by simpa only [q,y0] using prices)) a19 a29 y6 y7 y9 y8 w0 (ugS q bad) z5 y1 w1 y3 z1 (ues q fee neg) y2 z2 y4 z3 z4 w9 D3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrd (z:=q) (ueb q band.cap) (payR4020304000 q (by simpa only [q,y0] using prices)) w0 z2 p4 (guard77x9640 q gate.nqFour76) (BF9032 q band) a18 L5 a9 a20 a29 y6 y7 H5 y9 y8 S2 p2 j4 (uf9 q bad) z5 y1 w1 y3 (uer q fee pos) y2 (ubz q pos) j9 z8 S8 y4 z3 w4 y5 z9 w9 J6 J8 D5 L4 L5
  ·exact uBre (z:=q) (ueb q band.cap) (uqA q b.hz) (payR4020304000 q (by simpa only [q,y0] using prices)) a18 a9 a20 a29 y6 y7 y9 y8 w0 p2 (uf9 q bad) z5 y1 w1 z6 y3 (ues q fee neg) y2 z2 y4 z3 w4 y5 z9 w9 J6 Q1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrg (z:=q) (atom11130 q gate.crossEven73x77) (ueR q b.p17) (atom29 q fine256) (ueb q band.cap) (ueh q b.n1) (payR4020304000 q (by simpa only [q,y0] using prices)) a13 (atom34 q bad) y6 y7 y9 p2 j4 y1 z6 y3 (uer q fee pos) y2 (ubz q pos) z8 y4 z3 y5 z4 w9 h4 H7
  ·exact uBrh (z:=q) (atom11130 q gate.crossEven73x77) (ueb q band.cap) (LF6047 q (by simpa only [q,y0] using prices)) a13 (atom34 q bad) y6 y7 y9 y8 w0 p2 j4 y1 z6 y3 (ues q fee neg) y2 z2 y4 z3 y5 z4 w9 h4 H7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBri (z:=q) (atom19 q gate.short41b) (payR23016412000 q (by simpa only [q,y0] using prices)) (payR4020304000 q (by simpa only [q,y0] using prices)) H5 w0 S8 (uAFG q band) L4 (guard77x9642 q gate.cross22) p4 (guard77x9640 q gate.nqFour76) (BF9033 q band) (BF9062 q band) a20 y8 z5 j9 z3 (LF6047 q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFE q band) D5 a18 a29 y6 y7 y9 p2 j4 (ugA q bad) y1 w1 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 y4 y5 w9 h4
  ·exact uBrj (z:=q) (atom19 q gate.short41b) (atom20 q gate.wr72) (payR4020304000 q (by simpa only [q,y0] using prices)) (uAFG q band) a9 p2 j4 p4 (LF6047 q (by simpa only [q,y0] using prices)) (uCFE q band) a18 a29 y6 y7 y9 y8 w0 (ugA q bad) z5 y1 w1 y3 z1 (ues q fee neg) y2 z2 y4 z3 y5 w9 h4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrk (z:=q) (uiy q b.r0) (payR23016412000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (payR4020304000 q (by simpa only [q,y0] using prices)) (LF6047 q (by simpa only [q,y0] using prices)) a9 H5 z6 (ubz q pos) j9 S8 (boost77x241102 q (by simpa only [q,y0] using spprices)) (u2A q geo.tr.1) H7 (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) z3 J8 (atom12 q gate.cross3) a29 z5 z9 (atom11 q gate.crossFour73) a13 y6 y7 y9 y8 p2 j4 (ugL q bad) y1 w1 y3 z1 (uer q fee pos) y2 z8 y4 w4 y5 w9 h4 J6
  ·exact uBrl (z:=q) (payR23016412000 q (by simpa only [q,y0] using prices)) (payR4020304000 q (by simpa only [q,y0] using prices)) (LF6047 q (by simpa only [q,y0] using prices)) (uAFE q band) (gridBand791126 q band) (gridBand791129 q band) a9 z6 (boost77x241102 q (by simpa only [q,y0] using spprices)) H7 (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) p2 J8 (atom12 q gate.cross3) a29 z9 (atom11 q gate.crossFour73) a13 y6 y7 y9 y8 w0 (ugL q bad) z5 y1 w1 y3 z1 (ues q fee neg) y2 z2 y4 z3 w4 y5 w9 h4 J6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrm (z:=q) (uiy q b.r0) (uf5 q (le_refl 0)) (udY q b.p16) (ueh q b.n1) (payR4020304000 q (by simpa only [q,y0] using prices)) a29 y8 j9 (uAFG q band) L4 L5 z1 (LF6047 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a13 y6 y7 y9 p2 j4 (ugK q bad) y1 z6 y3 (uer q fee pos) y2 (ubz q pos) z8 y4 z3 y5 z4 w9 h4 H7
  ·exact uBrn (z:=q) (atom29 q fine256) (uej q band.cc) (payR4020304000 q (by simpa only [q,y0] using prices)) z9 (boost77x241102 q (by simpa only [q,y0] using spprices)) (boost77x241104 q (by simpa only [q,y0] using spprices)) z1 (LF6047 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a13 y6 y7 y9 y8 w0 p2 j4 (ugK q bad) y1 z6 y3 (ues q fee neg) y2 z2 y4 z3 y5 z4 w9 h4 H7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBro (z:=q) (uiy q b.r0) (uf5 q (le_refl 0)) (udY q b.p16) (ueh q b.n1) (payR4020304000 q (by simpa only [q,y0] using prices)) a29 y8 j9 (atom11130 q gate.crossEven73x77) (uAFG q band) L4 L5 (atom12 q gate.cross3) z1 (LF6047 q (by simpa only [q,y0] using prices)) a13 y6 y7 y9 p2 j4 (ugJ q bad) y1 z6 y3 (uer q fee pos) y2 (ubz q pos) z8 y4 z3 y5 z4 w9 h4 H7
  ·exact uBrp (z:=q) (payR4020304000 q (by simpa only [q,y0] using prices)) a29 z5 z9 (atom11130 q gate.crossEven73x77) (boost77x241104 q (by simpa only [q,y0] using spprices)) (atom12 q gate.cross3) z1 (LF6047 q (by simpa only [q,y0] using prices)) a13 y6 y7 y9 y8 w0 p2 j4 (ugJ q bad) y1 z6 y3 (ues q fee neg) y2 z2 y4 z3 y5 z4 w9 h4 H7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrr (z:=q) (uiy q b.r0) (atom19 q gate.short41b) (payR23016412000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (udt q b.n3) (payR4020304000 q (by simpa only [q,y0] using prices)) j9 L4 L5 w1 (LF6047 q (by simpa only [q,y0] using prices)) y8 a18 a29 Q1 a20 y6 y7 y9 p2 j4 (ugC q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 y4 z3 y5 w9 h4
  ·exact uBrs (z:=q) (atom19 q gate.short41b) (payR23016412000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (udt q b.n3) (payR4020304000 q (by simpa only [q,y0] using prices)) (gridBand791129 q band) (boost77x241106 q (by simpa only [q,y0] using spprices)) w1 (LF6047 q (by simpa only [q,y0] using prices)) a18 a29 J8 a20 y6 y7 y9 y8 w0 p2 (ugC q bad) z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 y5 w9 h4
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrt (z:=q) (atom11 q gate.crossFour73) (atom140972 q gate.crossRear9) (payR4020304000 q (by simpa only [q,y0] using prices)) z9 h4 H7 a13 a29 y9 y8 w0 p2 j4 (ugE q bad) y1 y3 z1 (uer q fee pos) y2 (ubz q pos) z2 y4 w4 y5 z4 w9 J6 D3
  ·exact uBru (z:=q) (atom11 q gate.crossFour73) (ueC q b.p14) (payR4020304000 q (by simpa only [q,y0] using prices)) z5 z9 h4 H7 a13 a29 y9 y8 w0 H3 p2 j4 (ugE q bad) y1 y3 z1 (ues q fee neg) y2 z2 H6 y4 w4 y5 z4 w9 J6 D3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuN (z:=q) (payR23016412000 q (by simpa only [q,y0] using prices)) a10 a19 a29 y9 y8 w0 p2 j4 (ugB q bad) y1 w1 y3 (uer q fee pos) (ubz q pos) z2 y4 p4 y5 z4 w9 h4
  ·exact uBuO (z:=q) (payR23016412000 q (by simpa only [q,y0] using prices)) (uAxn q (by simpa only [q,y0] using prices)) a10 a19 a29 y9 y8 w0 H3 p2 (ugB q bad) z5 y1 w1 y3 (ues q fee neg) z2 H6 y4 p4 y5 z4 w9 h4
 ·by_contra! bad
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p7:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrv (z:=q) (atom4822 q w7) (atom4824 q p7) (LF6047 q (by simpa only [q,y0] using prices)) (ulDWide q b.n3 w7) (LF5229 q (by simpa only [q,y0] using spprices)) y6 (w3 q p7 b.n3) a9 a18 a20 a29 y7 H5 y9 y8 p2 j4 (uhRWide q b.n3 j8) z5 y1 w1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) j9 z8 S8 y4 z3 w4 y5 z9 w9 J6 J8 D5 L4 L5
  ·exact uBrw (z:=q) p4 (guard77x9640 q gate.nqFour76) (atom4822 q w7) (atom4824 q p7) (LF6047 q (by simpa only [q,y0] using prices)) (ulDWide q b.n3 w7) (LF5229 q (by simpa only [q,y0] using spprices)) a18 (w3 q p7 b.n3) a9 a20 a29 y6 y7 y9 y8 p2 j4 (uhRWide q b.n3 j8) z5 y1 w1 z6 y3 (ues q fee neg) y2 z8 y4 z3 w4 y5 z9 w9 J6 J8 D5
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrx (z:=q) (atom11 q gate.crossFour73) (atom140972 q gate.crossRear9) (ueh q b.n1) (payR4020304000 q (by simpa only [q,y0] using prices)) h4 (ui6 q rfl) a13 a29 y9 y8 w0 p2 j4 (ugj q badL) y1 y3 z1 (uer q fee pos) y2 (ubz q pos) z2 y4 w4 y5 z4 w9 J6 H7
  ·exact uBry (z:=q) (atom11130 q gate.crossEven73x77) (ug9 q b.p12) (upi q mn) (payR23016412000 q (by simpa only [q,y0] using prices)) (payR4020304000 q (by simpa only [q,y0] using prices)) (uws q geo.tr.1) a11 z3 z6 (atom12 q gate.cross3) z9 a13 a29 y9 y8 w0 H3 p2 (ugj q badL) z5 y1 y3 z1 (ues q fee neg) y2 z2 H6 y4 w4 y5 z4 w9 J6 H7
theorem uCYv {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a29:=atom29 q fine256
 have y6:=udf q b.p15
 have j5:=ue8 q r.r3
 have y7:=udr q b.p10
 have p1:=ud8 q r.r0
 have p6:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w6:=ueE q r.r6
 have p2:=um2 q cut
 have j4:=upi q mn
 have z5:=uej q band.cc
 have y1:=udW q r.dn
 have L6:=ujr q S0
 have w1:=uf5 q r.tn
 have h3:=ugu q r.ht
 have y3:=udy q r.un
 have J1:=ujs q r.ixn
 have J4:=ufd q r.ha
 have z1:=ueb q band.cap
 have J5:=ufe q r.sn
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have z8:=ud3 q b.p8
 have y4:=ueI q band.xx
 have z3:=ueC q b.p14
 have w4:=ug5 q rfl
 have y5:=udh q b.n0
 have z9:=ueh q b.n1
 have z4:=udt q b.n3
 have w9:=give26 q prices
 have K3:=uCJW q prices
 have S7:=uAfz q prices
 have H7:=uAxn q prices
 have K8:=uCLZ q prices
 have Q5:=uAFG q band
 have Q7:=uAes q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzB (z:=q) (atom10 q gate.crossFour68) a19 J4 J5 (ugD147 q (w5 mv.dn bad)) p1 w6 z2 Q5 (atom11 q gate.crossFour73) a29 y6 j5 y7 p6 p2 j4 (ugDOld77 q mv.dn mv.tn (w5 mv.dn bad)) y1 h3 y3 z1 (uer q fee pos) y2 (ubz q pos) y4 y5 z9 z4 w9
  ·exact uBzC (z:=q) (atom10 q gate.crossFour68) a19 (ugD147 q (w5 mv.dn bad)) (rebate462x79 q (pay78.2 rfl rfl neg)) p2 Q5 (atom11 q gate.crossFour73) a29 y6 j5 p1 p6 w6 (ugDOld77 q mv.dn mv.tn (w5 mv.dn bad)) z5 y1 h3 y3 J4 z1 J5 (ues q fee neg) y2 z2 y4 z3 y5 z9 z4 w9
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzD (z:=q) a19 a29 y6 y7 y9 y8 p2 (ugb q bad) z5 y1 w1 y3 z1 (uer q fee pos) y2 z8 y4 z9 z4 w9
  ·exact uBzE (z:=q) a19 a29 y6 y7 y9 y8 w6 (ugb q bad) z5 y1 L6 w1 J1 z1 (ues q fee neg) y2 z2 y4 z3 w4 z9 z4 w9
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzF (z:=q) (uiy q b.r0) (ugu q r.ht) (payR3012090000 q prices) (udY q b.p16) (payR4020304000 q prices) (LF5144 q prices) (LF6050 q prices) (lift78x231204 q prices) (lift78x231207 q prices) z5 z3 (LF6048 q prices) (LF6046 q prices) (LF6206 q prices) (uiN q b.p16) (ug9 q b.p12) (ujf q b.p13) (urv q mv.roof.ldeg) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (LF5141 q prices) (LF5142 q prices) a19 a29 y6 y7 y9 y8 p2 j4 y1 L6 w1 y3 (uer q fee pos) y2 (ubz q pos) z8 y4 w4 y5 z9 z4 w9 K3 S7 H7 K8 Q7 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBzG (z:=q) (payR3012090000 q prices) (payR3017819000 q prices) (LF5144 q prices) (lift78x231204 q prices) (boost77x241263 q spprices) (boost77x241264 q spprices) (boost77x241266 q spprices) (atom790115 q bad.1) (uCEi q band) j4 (LF6049 q prices) (LF6050 q prices) (LF6048 q prices) (LF6046 q prices) (LF6206 q prices) (uiy q b.r0) (LF5141 q prices) (LF5142 q prices) a19 a29 y6 y7 y9 y8 w6 p2 z5 y1 L6 w1 y3 J1 (ues q fee neg) y2 z2 y4 z3 w4 y5 z9 z4 w9 K3 S7 H7 K8 Q5 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z7
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have a17:=atom17 q z7
   have a29:=atom29 q fine256
   have y6:=udf q b.p15
   have j5:=ue8 q r.r3
   have y7:=udr q b.p10
   have p1:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have p2:=um2 q cut
   have j4:=upi q mn
   have h9:=uft q boost0
   have z5:=uej q band.cc
   have y1:=udW q r.dn
   have L9:=uiY q bound
   have J0:=uid q gm
   have H0:=ug3 q jn
   have z1:=ueb q band.cap
   have L1:=uge q lm
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z8:=ud3 q b.p8
   have y4:=ueI q band.xx
   have z3:=ueC q b.p14
   have y5:=udh q b.n0
   have z4:=udt q b.n3
   have w9:=give26 q prices
   have S7:=uAfz q prices
   have X0:=uCLp q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzH (z:=q) (payR23016412000 q prices) (boost77x241264 q spprices) (payR3012090000 q prices) (atom791729 q z7) (atom792426 q z7) (atom792429 q z7) (atom792431 q z7) w6 z5 (uiE q gn) z2 (atom180627 q z7) (lift78x231204 q prices) (lift78x231207 q prices) (boost77x241263 q spprices) (boost77x241266 q spprices) (uCEi q band) (BF9003 q geo.tr.2) (BF9062 q band) (BF9066 q band) (gridBand791132 q band) (gridBand791141 q band) (atom2 q bad3) (atom7 q bad7) (uz4 q r.r5) (atom4818 q bad8) (LF6050 q prices) (boost77x173214 q prices) (boost77x173505 q prices) (atom180567 q z7) (atom180591 q z7) (atom180607 q z7) (u2A q geo.tr.1) (LF6046 q prices) (LF6047 q prices) (LF6048 q prices) (LF6049 q prices) (ug9 q b.p12) (ueR q b.p17) (ujf q b.p13) (uiN q b.p16) (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (ufd q r.ha) (ufe q r.sn) (BF9002 q geo.tr.1) (ueh q b.n1) (atom6 q bad6) (uCLZ q prices) (umJ q ln) (LF5143 q prices) (uf5 q r.tn) (LF5141 q prices) j5 (LF5142 q prices) (LF5144 q prices) (uAFG q band) (atom3 q bad4) a17 a29 y6 y7 p1 p6 p2 j4 h9 y1 L9 J0 H0 z1 L1 (uer q fee pos) y2 (ubz q pos) z8 y4 y5 z4 w9 S7 X0
   ·exact uBzI (z:=q) (payR3012090000 q prices) (ufd q r.ha) (ufe q r.sn) (atom791729 q z7) (atom792431 q z7) (uiE q gn) (atom180627 q z7) (boost77x241263 q spprices) (boost77x241264 q spprices) (boost77x241266 q spprices) (atom180591 q z7) (atom180607 q z7) (lift78x231204 q prices) (lift78x231205 q prices) (lift78x231207 q prices) (LF6046 q prices) (LF6047 q prices) (LF6048 q prices) (LF6049 q prices) (atom4817 q z7) (atom2 q bad3) (atom7 q bad7) (LF6050 q prices) y7 (ueh q b.n1) (atom6 q bad6) (uCLZ q prices) (umJ q ln) (LF5143 q prices) (uf5 q r.tn) (LF5141 q prices) (LF5142 q prices) (LF5144 q prices) p2 (uAFG q band) (atom3 q bad4) a17 a29 y6 j5 p1 p6 w6 h9 z5 y1 L9 J0 H0 z1 L1 (ues q fee neg) y2 z2 z8 y4 z3 y5 z4 w9 S7 X0
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a43:=atom43 q fit.area
   have y6:=udf q b.p15
   have y7:=udr q b.p10
   have p1:=ud8 q r.r0
   have y8:=ueR q b.p17
   have w6:=ueE q r.r6
   have p2:=um2 q cut
   have j4:=upi q mn
   have z5:=uej q band.cc
   have y1:=udW q r.dn
   have h3:=ugu q r.ht
   have y3:=udy q r.un
   have H0:=ug3 q jn
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z8:=ud3 q b.p8
   have y4:=ueI q band.xx
   have z3:=ueC q b.p14
   have y5:=udh q b.n0
   have w9:=give26 q prices
   have h4:=give84 q prices
   have S7:=uAfz q prices
   have D3:=uAxo q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzJ (z:=q) (payR23016412000 q prices) (uf5 q r.tn) (payR3012090000 q prices) (ufd q r.ha) (ufe q r.sn) (LF6047 q prices) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ueb q band.cap) (udt q b.n3) (w2 q fit.range) (LF5143 q prices) (LF5141 q prices) (uge q lm) (uiE q gn) (atom17 q z7) a9 a43 y6 y7 p1 y8 w6 p2 j4 (ugM q bad) y1 h3 y3 H0 (uer q fee pos) y2 z2 z8 y4 z3 y5 w9 h4 S7 D3
   ·exact uBzK (z:=q) (payR23016412000 q prices) (ujr q S0) (payR3012090000 q prices) (ug5 q rfl) (atom19 q gate.short41b) (ufd q r.ha) (ufe q r.sn) (ulq q jt) (LF6047 q prices) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ueb q band.cap) (udt q b.n3) (w2 q fit.range) (LF5143 q prices) (LF5141 q prices) (uge q lm) (uiE q gn) (atom17 q z7) a9 a43 y6 y7 p1 y8 w6 p2 (ugM q bad) z5 y1 h3 y3 H0 (ues q fee neg) y2 z2 z8 y4 z3 y5 w9 h4 S7 D3
theorem stp32 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have h8:=(band.cut32x73 rfl).2
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have y6:=udf q b.p15
 have y7:=udr q b.p10
 have H5:=ug9 q b.p12
 have y9:=ueo q b.p11
 have Q8:=uwd q b.r2
 have y8:=ueR q b.p17
 have w0:=uiy q b.r0
 have j0:=umC q cut
 have h5:=uon q mn
 have S2:=uoP q b.r1
 have H3:=uiz q b.r3
 have j6:=upJ q h8
 have Q9:=u1h q b.cor
 have z5:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have w1:=uf5 q (le_refl 0)
 have z6:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have j9:=uiN q b.p16
 have z8:=ud3 q b.p8
 have H6:=uhS q b.p13
 have y4:=ueI q band.xx
 have z3:=ueC q b.p14
 have w4:=ug5 q rfl
 have p4:=uqA q b.hz
 have y5:=udh q b.n0
 have z9:=ueh q b.n1
 have z4:=udt q b.n3
 have D1:=give99 q (by simpa only [q,y0] using prices) rfl
 have K6:=uCJy q (by simpa only [q,y0] using spprices)
 have h0:=uAft q (by simpa only [q,y0] using prices)
 have j7:=uAxi q (by simpa only [q,y0] using prices)
 have H8:=uAyD q (by simpa only [q,y0] using prices)
 have h7:=uAgM q (by simpa only [q,y0] using prices)
 have H1:=uAyq q (by simpa only [q,y0] using prices)
 have J3:=uAgY q (by simpa only [q,y0] using prices)
 have Q4:=uml q geo.tr.1
 have H4:=usA q geo.tr.2
 have D6:=uATa q band
 have J7:=u7N q band
 have Q0:=uAew q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBrz (z:=q) h5 j6 z3 a8 a19 y6 y7 y9 y8 j0 (ugS q bad) z5 y1 z6 y3 z1 (uer q fee pos) y2 z8 y4 w4 z4 D1 h0 H1
  ·exact uBr0 (z:=q) a19 y6 y7 y9 y8 w0 (ugS q bad) Q9 z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 z4 h0 H1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr2 (z:=q) (atom18 q gate.short63) (BF9027 q band) a9 a20 y6 y7 H5 y9 Q8 y8 w0 j0 h5 S2 j6 (uf9 q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z2 j9 z8 w4 y5 z9 D1 j7 h7 J7 Q4 H4
  ·exact uBr3 (z:=q) (atom11 q gate.crossFour73) (uCIe q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (BF8005 q band) a9 a20 y6 y7 y9 y8 w0 j0 (uf9 q bad) z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 w4 y5 z9 D1 j7 h7 J7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr4 (z:=q) a13 (atom34 q bad) y6 y7 y9 y8 w0 j0 j6 y1 z6 y3 z1 (uer q fee pos) y2 z2 y4 y5 z4 h0 H8 h7
  ·exact uBr5 (z:=q) a13 (atom34 q bad) y6 y7 y9 y8 w0 Q9 z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 y5 z4 h0 H8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr6 (z:=q) (payR3013495000 q (by simpa only [q,y0] using prices)) a8 z5 y4 (LF6026 q (by simpa only [q,y0] using prices)) (u4S q band) p4 (u2A q geo.tr.1) (uCFf q band) (BF9025 q band) a9 a19 a20 y6 y7 H5 y9 Q8 y8 w0 j0 h5 S2 j6 (ugA q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z2 j9 z8 w4 y5 z9 D1 h0 j7 h7 H1 D6 Q4 H4
  ·exact uBr7 (z:=q) (payR3013495000 q (by simpa only [q,y0] using prices)) j0 h5 j6 (boost77x241030 q (by simpa only [q,y0] using prices)) (LF6026 q (by simpa only [q,y0] using prices)) (u4S q band) p4 (guard77x9642 q gate.cross22) (BF9027 q band) a9 a19 a20 y6 y7 y9 y8 w0 (ugA q bad) z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 w4 y5 z9 D1 h0 j7 h7 H1 D6
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBr8 (z:=q) (LF6183 q (by simpa only [q,y0] using prices)) (uAvY q band) H8 (atom140972 q gate.crossRear9) (BF9027 q band) a12 h5 j6 (ui6 q rfl) z5 j7 J7 (atom11 q gate.crossFour73) a13 y6 y7 y9 y8 j0 (ugL q bad) y1 w1 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 y4 y5 z9 h7 H1
  ·exact uBr9 (z:=q) (LF6183 q (by simpa only [q,y0] using prices)) (uAvY q band) H8 (atom140972 q gate.crossRear9) (BF9027 q band) a12 j0 h7 (ui6 q rfl) J7 (atom11 q gate.crossFour73) a13 y6 y7 y9 y8 w0 (ugL q bad) z5 y1 w1 y3 z1 (ues q fee neg) y2 z2 y4 z3 y5 z9 j7 H1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsA (z:=q) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (payR3013495000 q (by simpa only [q,y0] using prices)) (LF6184 q (by simpa only [q,y0] using prices)) a13 y6 y7 y9 y8 w0 j0 j6 (ugK q bad) y1 z6 y3 z1 (uer q fee pos) y2 z2 y4 y5 h0 H8 h7 J3
  ·exact uBsB (z:=q) (atom11130 q gate.crossEven73x77) (payR3013495000 q (by simpa only [q,y0] using prices)) (LF6184 q (by simpa only [q,y0] using prices)) (uAgM q (by simpa only [q,y0] using prices)) a13 y6 y7 y9 y8 w0 (ugK q bad) z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 y5 h0 j7 H8 J3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsD (z:=q) a13 y6 y7 y9 y8 w0 j0 j6 (ugJ q bad) y1 z6 y3 z1 (uer q fee pos) y2 z2 y4 y5 z4 h0 H8 h7
  ·exact uBsE (z:=q) a13 y6 y7 y9 y8 w0 (ugJ q bad) z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 y5 z4 h0 j7 H8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsF (z:=q) (payR3013495000 q (by simpa only [q,y0] using prices)) (ueC q b.p14) (uAvY q band) (BF8001 q band) (BF9002 q geo.tr.1) z5 y4 (BF9051 q band) p4 (guard77x9640 q gate.nqFour76) a8 a19 y6 y7 H5 y9 y8 w0 j0 h5 S2 j6 (ugC q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z2 j9 z8 w4 y5 z4 D1 h0 j7 h7 H1 Q0 Q4 H4
  ·exact uBsG (z:=q) (u4S q band) (guard77x9642 q gate.cross22) (BF9002 q geo.tr.1) (BF9025 q band) (BF9051 q band) p4 (guard77x9640 q gate.nqFour76) a8 a19 y6 y7 y9 y8 w0 (ugC q bad) z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 w4 y5 z4 D1 h0 j7 h7 H1 Q0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsH (z:=q) (atom140972 q gate.crossRear9) (payR3013495000 q (by simpa only [q,y0] using prices)) (payR3013500000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (LF6184 q (by simpa only [q,y0] using prices)) (uAgM q (by simpa only [q,y0] using prices)) (uAyq q (by simpa only [q,y0] using prices)) a13 y9 y8 w0 j0 h5 j6 (ugE q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z2 y5 h0 j7 H8 J3
  ·exact uBsI (z:=q) a12 a13 y8 H3 (ugE q bad) z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 H6 y4 z3 y5 z9 j7 H8 H1
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuQ (z:=q) a10 a19 y9 y8 w0 j0 h5 j6 (ugB q bad) y1 z6 y3 z1 (uer q fee pos) (ubz q pos) z2 p4 y5 z4 h0 j7
  ·exact uBuR (z:=q) a10 a19 y9 y8 j0 S2 H3 (ugB q bad) z5 y1 z6 y3 z1 (ues q fee neg) z2 H6 y4 p4 y5 z4 h0 j7
 ·by_contra! bad
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p7:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p7:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsJ (z:=q) (step77x32 q band) (atom4822 q w7) (atom4823 q j8) (atom4824 q p7) (guard77x9640 q gate.nqFour76) a8 a9 p4 (LF6184 q (by simpa only [q,y0] using prices)) j0 w1 z1 z9 (LF5230 q (by simpa only [q,y0] using spprices)) (w3 q p7 b.n3) a19 z4 D6 a20 y6 y7 y9 y8 h5 (ulDWide q b.n3 w7) (uhRWide q b.n3 j8) z5 y1 z6 y3 (uer q fee pos) y2 z8 y4 z3 y5 K6 j7
  ·exact uBsK (z:=q) (umC q cut) (uCFG q band) (step77x32 q band) p4 (atom4822 q w7) (atom4823 q j8) (atom4824 q p7) (LF6184 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (LF6167 q (by simpa only [q,y0] using prices)) y8 w1 z1 (LF5230 q (by simpa only [q,y0] using spprices)) (w3 q p7 b.n3) a19 z4 D6 a20 y6 y7 y9 w0 (ulDWide q b.n3 w7) (uhRWide q b.n3 j8) z5 y1 z6 y3 (ues q fee neg) y2 z2 z8 y4 z3 y5 z9 K6 j7
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsL (z:=q) (payR3013495000 q (by simpa only [q,y0] using prices)) (payR3013500000 q (by simpa only [q,y0] using prices)) (LF6184 q (by simpa only [q,y0] using prices)) (uAft q (by simpa only [q,y0] using prices)) (lift78x231901 q (by simpa only [q,y0] using prices)) H5 H3 z5 y4 z3 (LF6183 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (BF9026 q band) (BF9051 q band) (BF9061 q band) (umf q badR) w1 j9 (atom11130 q gate.crossEven73x77) H4 (u2A q geo.tr.1) (uCFG q band) (BF8004 q geo.tr.2) (BF8008 q band) (stairPrice77x32 q band) y6 y7 (LF6132 q (by simpa only [q,y0] using prices)) h7 H1 z8 z9 z4 J7 a12 a13 y9 y8 w0 j0 h5 j6 (ugj q badL) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z2 y5 j7 H8 J3
  ·exact uBsM (z:=q) (payR3013495000 q (by simpa only [q,y0] using prices)) (payR3013500000 q (by simpa only [q,y0] using prices)) (uAft q (by simpa only [q,y0] using prices)) y6 (LF6167 q (by simpa only [q,y0] using prices)) (boost77x241107 q (by simpa only [q,y0] using spprices)) (lift78x231901 q (by simpa only [q,mul_zero,add_zero] using prices)) (twinPrice77 q band) z8 (LF6184 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (BF9026 q band) (BF9051 q band) (BF9061 q band) y7 H5 w1 j9 (LF6183 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (uAAn q geo.tr.2) H4 (u2A q geo.tr.1) (uCFG q band) (BF8008 q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (stairPrice77x32 q band) (LF6132 q (by simpa only [q,y0] using prices)) z9 h7 H1 j0 y9 w0 h5 j6 z4 J7 a12 a13 y8 H3 (umf q badR) (ugj q badL) z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 H6 y4 z3 y5 j7 H8 J3
theorem movp32 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have h8:=(band.cut32x73 rfl).2
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have y6:=udf q b.p15
 have j5:=ue8 q r.r3
 have y7:=udr q b.p10
 have H5:=ug9 q b.p12
 have p1:=ud8 q r.r0
 have p6:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w6:=ueE q r.r6
 have j0:=umC q cut
 have h5:=uon q mn
 have G6:=uk5 q r.r7
 have j6:=upJ q h8
 have K0:=unh q r.bn
 have z5:=uej q band.cc
 have y1:=udW q r.dn
 have L6:=ujr q S0
 have w1:=uf5 q r.tn
 have h3:=ugu q r.ht
 have y3:=udy q r.un
 have J1:=ujs q r.ixn
 have J4:=ufd q r.ha
 have z1:=ueb q band.cap
 have J5:=ufe q r.sn
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have z8:=ud3 q b.p8
 have y4:=ueI q band.xx
 have z3:=ueC q b.p14
 have w4:=ug5 q rfl
 have y5:=udh q b.n0
 have z9:=ueh q b.n1
 have z4:=udt q b.n3
 have D0:=give64 q prices
 have Q3:=uCIe q prices
 have S4:=uAfj q prices
 have h0:=uAft q prices
 have G2:=uAxa q prices
 have j7:=uAxi q prices
 have H8:=uAyD q prices
 have K9:=uCLi q prices
 have G4:=uAyM q prices
 have h7:=uAgM q prices
 have H1:=uAyq q prices
 have J3:=uAgY q prices
 have G5:=uAzE q prices
 have D4:=uwt q band
 have X2:=u4R q X7
 have X3:=u4S q band
 have X4:=uATc q geo.tr.2
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzL (z:=q) (ugD78a q mv.dn mv.tn (w5 mv.dn bad)) (payR3013500000 q prices) z9 (LF6132 q prices) (LF6183 q prices) (LF6184 q prices) a10 z5 (LF6026 q prices) H1 D4 (BF9027 q band) (atom11 q gate.crossFour73) y6 j5 p1 p6 w6 j0 j6 (ugDOld77 q mv.dn mv.tn (w5 mv.dn bad)) y1 h3 y3 J4 z1 J5 (uer q fee pos) y2 z2 y4 z3 y5 z4 K9 J3
  ·exact uBzM (z:=q) (ugD78a q mv.dn mv.tn (w5 mv.dn bad)) (payR3013500000 q prices) (uADr q r.r1) (uz4 q r.r5) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFf q band) y8 j0 h5 j6 z9 (uhS q b.p13) (LF6183 q prices) a10 (LF6132 q prices) (LF6184 q prices) (LF6026 q prices) G6 D4 X4 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9025 q band) (atom11 q gate.crossFour73) a35 y6 j5 p1 p6 w6 (ugDOld77 q mv.dn mv.tn (w5 mv.dn bad)) z5 y1 h3 y3 J4 z1 J5 (ues q fee neg) y2 z2 y4 z3 y5 z4 K9 J3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzN (z:=q) (uiy q b.r0) (umC q cut) (upJ q h8) (boost77x241107 q spprices) (ugu q r.ht) (payR3013495000 q prices) (udy q r.un) (udY q b.p16) (uqA q b.hz) (LF6183 q prices) (LF6184 q prices) (uAFC q band) (LF6026 q prices) a8 a19 y6 y7 y9 y8 (ugb q bad) z5 y1 L6 w1 z1 (uer q fee pos) y2 (ubz q pos) z8 y4 w4 z9 z4 Q3 H1
  ·exact uBzO (z:=q) (uiy q b.r0) (boost77x241107 q spprices) (ujr q S0) (ugu q r.ht) (payR3013495000 q prices) (ug5 q rfl) (uqA q b.hz) (LF6183 q prices) (LF6184 q prices) (atom8 q gate.cross15) (uAFC q band) a19 y6 y7 y9 y8 w6 (ugb q bad) z5 y1 w1 y3 J1 z1 (ues q fee neg) y2 z2 y4 z3 z9 z4 j7 H1
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzP (z:=q) (boost77x241107 q spprices) (boost77x241269 q spprices) (payR3021642000 q prices) (uqA q b.hz) (LF6183 q prices) (LF6184 q prices) (ui6 q ht) (boost77x156116 q prices) (boost77x173112 q prices) a10 a19 y6 y7 y9 y8 j0 h5 j6 K0 z5 y1 L6 w1 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 y4 z3 w4 y5 z9 z4 D0 Q3 S4 h0 G2 j7 H8 G4 h7 H1 G5 D4 X2 X3 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact uBzQ (z:=q) (boost77x241107 q spprices) (boost77x241269 q spprices) (payR3021642000 q prices) (uiy q b.r0) (ui6 q ht) (uqA q b.hz) (LF6183 q prices) (LF6184 q prices) (guard77x9640 q gate.nqFour76) (boost77x156116 q prices) (boost77x159302 q prices) (BF8006 q band) a8 a10 a19 y6 y7 H5 y9 y8 w6 j0 G6 j6 K0 z5 y1 L6 w1 y3 J1 z1 (ues q fee neg) y2 z2 y4 z3 w4 y5 z9 z4 D0 Q3 S4 h0 G2 j7 H8 G4 h7 H1 G5 D4 X2 X3 X4 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z7
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have h8:=(band.cut32x73 rfl).2
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q z7
   have a43:=atom43 q fit.area
   have y6:=udf q b.p15
   have j5:=ue8 q r.r3
   have y7:=udr q b.p10
   have p1:=ud8 q r.r0
   have p6:=uen q r.r4
   have y8:=ueR q b.p17
   have w6:=ueE q r.r6
   have j0:=umC q cut
   have h5:=uon q mn
   have j6:=upJ q h8
   have h9:=uft q boost0
   have z5:=uej q band.cc
   have y1:=udW q r.dn
   have L9:=uiY q bound
   have J0:=uid q gm
   have h3:=ugu q r.ht
   have y3:=udy q r.un
   have H0:=ug3 q jn
   have z1:=ueb q band.cap
   have L1:=uge q lm
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z8:=ud3 q b.p8
   have y4:=ueI q band.xx
   have z3:=ueC q b.p14
   have y5:=udh q b.n0
   have z4:=udt q b.n3
   have D0:=give64 q prices
   have S4:=uAfj q prices
   have G2:=uAxa q prices
   have G4:=uAyM q prices
   have G5:=uAzE q prices
   have D4:=uwt q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzR (z:=q) (boost77x241269 q spprices) (payR3023066000 q prices) (LF6184 q prices) (umJ q ln) (boost77x156116 q prices) (boost77x159302 q prices) (boost77x173112 q prices) (rectPrice77 q band) (uz4 q r.r5) (uk5 q r.r7) (atom4817 q z7) (atom4819 q bad9) (atom4821 q bad11) (LF6261 q prices) (guard77x9640 q gate.nqFour76) (boost77x20871 q prices) (atom180567 q z7) (u4S q band) (usA q geo.tr.2) (u2A q geo.tr.1) (BF9051 q band) (step77x32 q band) (contour77 q band) z3 j5 (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) (uADr q mv.roof.lphi) (urv q mv.roof.ldeg) (ufd q r.ha) (ufe q r.sn) (ueo q b.p11) (atom12 q gate.cross3) (unh q r.bn) (BF9002 q geo.tr.1) (BF9014 q band) (BF9026 q band) (atom11 q gate.crossFour73) (LF5145 q prices) (atom19 q gate.short41b) (ujr q S0) (ug5 q rfl) (uAgM q prices) (LF5146 q prices) (LF5147 q prices) (BF8001 q band) (BF8002 q band) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) a9 a10 a17 a43 y6 y7 p1 p6 y8 w6 j0 h5 j6 h9 z5 y1 L9 J0 h3 y3 H0 z1 L1 (uer q fee pos) y2 (ubz q pos) z2 z8 y4 y5 z4 D0 S4 G2 G4 G5 D4
   ·exact uBzS (z:=q) (payR3023066000 q prices) (LF6184 q prices) (boost77x241147 q spprices) (boost77x241269 q spprices) (uz4 q r.r5) (umJ q ln) (atom4821 q bad11) (guard77x9640 q gate.nqFour76) (boost77x156116 q prices) (boost77x159302 q prices) (boost77x173112 q prices) (u4S q band) (step77x32 q band) (contour77 q band) (refund78 q (pay78.1.1.1 rfl rfl) neg) (atom4817 q z7) j6 (LF6261 q prices) (ug9 q b.p12) (uk5 q r.r7) (uADr q mv.roof.lphi) h5 (uiE q gn) (atom4819 q bad9) (uiN q b.p16) (uhS q b.p13) (ufd q r.ha) (ufe q r.sn) (atom12 q gate.cross3) (uiy q b.r0) (uATc q geo.tr.2) (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9014 q band) (BF9026 q band) (atom11 q gate.crossFour73) (LF5145 q prices) (LF5147 q prices) (atom19 q gate.short41b) (ujr q S0) (ug5 q rfl) (uAgM q prices) (LF5146 q prices) (BF8001 q band) (BF8002 q band) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) a9 a10 a17 a43 y6 j5 y7 p1 p6 y8 w6 j0 h9 z5 y1 L9 J0 h3 y3 H0 z1 L1 (ues q fee neg) y2 z2 z8 y4 z3 y5 z4 D0 S4 G2 G4 G5 D4
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have h8:=(band.cut32x73 rfl).2
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q z7
   have a19:=atom19 q gate.short41b
   have y6:=udf q b.p15
   have y7:=udr q b.p10
   have p1:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have j0:=umC q cut
   have h5:=uon q mn
   have j6:=upJ q h8
   have h9:=uft q boost0
   have z5:=uej q band.cc
   have y1:=udW q r.dn
   have D8:=ulq q jt
   have y3:=udy q r.un
   have S3:=uiE q gn
   have z1:=ueb q band.cap
   have L1:=uge q lm
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z8:=ud3 q b.p8
   have y4:=ueI q band.xx
   have z3:=ueC q b.p14
   have y5:=udh q b.n0
   have D0:=give64 q prices
   have S4:=uAfj q prices
   have h0:=uAft q prices
   have h7:=uAgM q prices
   have J3:=uAgY q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzT (z:=q) (boost77x241269 q spprices) (uej q band.cc) (ugu q r.ht) (payR3023066000 q prices) (ueI q band.xx) (LF6183 q prices) (ueR q b.p17) (LF6132 q prices) (LF6184 q prices) (guard77x9640 q gate.nqFour76) (boost77x156116 q prices) (uwt q band) (atom11 q gate.crossFour73) (ue8 q r.r3) w6 (ufd q r.ha) (ufe q r.sn) z2 (w2 q fit.range) (LF5146 q prices) (ug3 q jn) a8 a17 a19 y6 y7 p1 p6 j0 h5 j6 (ugM q bad) h9 y1 D8 y3 S3 z1 L1 (uer q fee pos) y2 (ubz q pos) z8 y5 S4 h0 h7 J3
   ·exact uBzU (z:=q) (boost77x241269 q spprices) (ugu q r.ht) (payR3023066000 q prices) (LF6183 q prices) (ueR q b.p17) j0 (LF6132 q prices) (LF6184 q prices) (guard77x9640 q gate.nqFour76) (boost77x156116 q prices) (uwt q band) (atom11 q gate.crossFour73) (ue8 q r.r3) (ufd q r.ha) (ufe q r.sn) h7 (w2 q fit.range) (LF5146 q prices) (ug3 q jn) a8 a17 a19 y6 y7 p1 p6 w6 (ugM q bad) h9 z5 y1 D8 y3 S3 z1 L1 (ues q fee neg) y2 z2 z8 y4 z3 y5 D0 S4 h0 J3
theorem stp512 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have y6:=udf q b.p15
 have y7:=udr q b.p10
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w0:=uiy q b.r0
 have H3:=uiz q b.r3
 have w8:=um3 q cut
 have p3:=un3 q mn
 have z5:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have w1:=uf5 q (le_refl 0)
 have z6:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have j9:=uiN q b.p16
 have z8:=ud3 q b.p8
 have H6:=uhS q b.p13
 have y4:=ueI q band.xx
 have z3:=ueC q b.p14
 have w4:=ug5 q rfl
 have p4:=uqA q b.hz
 have y5:=udh q b.n0
 have z9:=ueh q b.n1
 have z4:=udt q b.n3
 have G9:=uCIu q (by simpa only [q,y0] using prices) rfl
 have h6:=uAwk q (by simpa only [q,y0] using prices)
 have D2:=uCJm q (by simpa only [q,y0] using prices) rfl
 have G1:=uAw1 q (by simpa only [q,y0] using prices)
 have L7:=uCLT q (by simpa only [q,y0] using prices)
 have J9:=uAym q (by simpa only [q,y0] using prices)
 have p0:=uAUA q (by simpa only [q,y0] using prices)
 have S1:=uws q geo.tr.1
 have H4:=usA q geo.tr.2
 have L4:=uvs q geo.tr.1
 have L5:=u0M q geo.tr.2
 have L0:=uAey q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsO (z:=q) z1 z3 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a10 a19 a30 y6 y7 y9 y8 w8 p3 (ugS q bad) y1 w1 y3 (uer q fee pos) y2 z8 y4 w4 y5 z4 D2 p0
  ·exact uBsP (z:=q) z1 z3 a10 a19 a30 y6 y7 y9 y8 w0 w8 p3 (ugS q bad) y1 w1 y3 (ues q fee neg) y2 z2 y4 w4 y5 z4 D2 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsQ (z:=q) (uqA q b.hz) (payR4013932000 q (by simpa only [q,y0] using prices)) a18 w1 z3 (LF6006 q (by simpa only [q,y0] using prices)) a9 a20 a30 y7 y8 w8 p3 (uf9 q bad) y1 z6 y3 (uer q fee pos) y2 (ubz q pos) j9 y4 w4 y5 z9 G9 h6 p0 L0 L4 H4
  ·exact uBsR (z:=q) (uqA q b.hz) (payR4013932000 q (by simpa only [q,y0] using prices)) a18 w1 z3 (LF6006 q (by simpa only [q,y0] using prices)) z5 a9 a20 a30 y6 y7 y9 y8 w0 w8 p3 (uf9 q bad) y1 z6 y3 (ues q fee neg) y2 z2 y4 w4 y5 z9 G9 h6 G1 p0 L0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsS (z:=q) (atom11130 q gate.crossEven73x77) (payR23017460000 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (atom30 q fine512) (ueh q b.n1) (payR4013932000 q (by simpa only [q,y0] using prices)) a13 (atom34 q bad) y6 y7 y9 w8 p3 y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 y4 z3 y5 z4 L7 p0
  ·exact uBsT (z:=q) (atom11130 q gate.crossEven73x77) (payR23017460000 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (atom30 q fine512) (ueh q b.n1) (payR4013932000 q (by simpa only [q,y0] using prices)) a13 (atom34 q bad) y6 y7 y9 y8 w0 w8 p3 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 y5 z4 L7 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsU (z:=q) (payR23017460000 q (by simpa only [q,y0] using prices)) (payR4013932000 q (by simpa only [q,y0] using prices)) (boost77x173647 q (by simpa only [q,y0] using prices)) p4 (guard77x9640 q gate.nqFour76) (BF9046 q band) a20 a30 (LF6006 q (by simpa only [q,y0] using prices)) (uCFL q band) j9 y8 S1 H4 z1 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 a18 y6 y7 y9 w8 p3 (ugA q bad) y1 w1 y3 (uer q fee pos) y2 (ubz q pos) z8 y4 z3 w4 y5 h6 D2 p0
  ·exact uBsV (z:=q) (payR23017460000 q (by simpa only [q,y0] using prices)) (payR4013932000 q (by simpa only [q,y0] using prices)) (boost77x173647 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9642 q gate.cross22) p4 (guard77x9640 q gate.nqFour76) a20 (LF6006 q (by simpa only [q,y0] using prices)) z5 a30 L0 z1 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 a18 y6 y7 y9 y8 w0 w8 p3 (ugA q bad) y1 w1 y3 (ues q fee neg) y2 z2 y4 z3 w4 y5 h6 D2 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsW (z:=q) (atom18 q gate.short63) (payR23017460000 q (by simpa only [q,y0] using prices)) (payR4013932000 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) y8 j9 S1 H4 (split145014 q gate.cross145014) L7 (atom140972 q gate.crossRear9) w1 z9 (LF6006 q (by simpa only [q,y0] using prices)) a30 z5 L0 (atom12 q gate.cross3) (atom11 q gate.crossFour73) a13 y6 y7 y9 w8 p3 (ugL q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 y4 z3 y5 h6 p0
  ·exact uBsX (z:=q) (atom18 q gate.short63) (payR23017460000 q (by simpa only [q,y0] using prices)) (payR4013932000 q (by simpa only [q,y0] using prices)) (atom9 q gate.crossPlus73) (boost77x241109 q (by simpa only [q,y0] using spprices)) L7 (atom140972 q gate.crossRear9) w1 z9 (LF6006 q (by simpa only [q,y0] using prices)) a30 z5 L0 (atom12 q gate.cross3) (atom11 q gate.crossFour73) a13 y6 y7 y9 y8 w0 w8 p3 (ugL q bad) y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 y5 h6 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsZ (z:=q) (atom11130 q gate.crossEven73x77) (ueR q b.p17) (uiy q b.r0) (payR23017460000 q (by simpa only [q,y0] using prices)) (uej q band.cc) (uf5 q (le_refl 0)) (atom30 q fine512) (udY q b.p16) (uiN q b.p16) (payR4013932000 q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (uAvQ q geo.tr.2) (usA q geo.tr.2) (uCFI q band) a13 y6 y7 y9 w8 p3 (ugK q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 y4 z3 y5 z4 L7 p0
  ·exact uBsa (z:=q) (atom11130 q gate.crossEven73x77) (uf5 q (le_refl 0)) (atom30 q fine512) (payR4013932000 q (by simpa only [q,y0] using prices)) (atom12 q gate.cross3) a13 y6 y7 y9 y8 w0 w8 p3 (ugK q bad) y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 y5 z4 L7 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsb (z:=q) (ueR q b.p17) (payR23017460000 q (by simpa only [q,y0] using prices)) (uej q band.cc) (uf5 q (le_refl 0)) (ueh q b.n1) (payR4013932000 q (by simpa only [q,y0] using prices)) (LF6006 q (by simpa only [q,y0] using prices)) a30 (atom11130 q gate.crossEven73x77) (boost77x173647 q (by simpa only [q,y0] using prices)) (uATb q band) a13 y6 y7 y9 w8 p3 (ugJ q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 y4 z3 y5 z4 L7 p0
  ·exact uBsc (z:=q) (payR23017460000 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (ueh q b.n1) (payR4013932000 q (by simpa only [q,y0] using prices)) (LF6006 q (by simpa only [q,y0] using prices)) a30 z5 (boost77x173647 q (by simpa only [q,y0] using prices)) (uATb q band) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a13 y6 y7 y9 y8 w0 w8 p3 (ugJ q bad) y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 y5 z4 L7 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsd (z:=q) (payR23017460000 q (by simpa only [q,y0] using prices)) (udt q b.n3) z6 (boost77x173647 q (by simpa only [q,y0] using prices)) H4 a19 (ug9 q b.p12) j9 (ujf q b.p13) (guard77x9642 q gate.cross22) (BF9002 q geo.tr.1) p4 (LF6006 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) z3 y8 z5 L0 a20 z1 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 a18 a30 y6 y7 y9 w8 p3 (ugC q bad) y1 w1 y3 (uer q fee pos) y2 (ubz q pos) z8 y4 w4 y5 h6 D2 p0
  ·exact uBse (z:=q) (atom19 q gate.short41b) (payR23017460000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (gridBand791144 q band) (boost77x241031 q (by simpa only [q,y0] using prices)) z6 p4 (LF6006 q (by simpa only [q,y0] using prices)) (guard77x9642 q gate.cross22) (boost77x173647 q (by simpa only [q,mul_zero,add_zero] using prices)) z5 L0 a20 z1 z3 a9 a18 a30 y6 y7 y9 y8 w0 w8 p3 (ugC q bad) y1 w1 y3 (ues q fee neg) y2 z2 y4 w4 y5 h6 D2 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsf (z:=q) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (payR23017460000 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (atom30 q fine512) (payR4013932000 q (by simpa only [q,y0] using prices)) a13 y9 y8 w0 w8 p3 (ugE q bad) y1 y3 z1 (uer q fee pos) y2 (ubz q pos) z2 y4 y5 z4 h6 L7 J9 p0
  ·exact uBsg (z:=q) (atom11 q gate.crossFour73) (atom140972 q gate.crossRear9) (payR23017460000 q (by simpa only [q,y0] using prices)) (atom30 q fine512) (payR4013932000 q (by simpa only [q,y0] using prices)) (LF6241 q (by simpa only [q,mul_zero,add_zero] using prices)) a13 y9 y8 w0 H3 w8 p3 (ugE q bad) y1 y3 z1 (ues q fee neg) y2 z2 H6 y4 y5 z4 h6 L7 J9 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuS (z:=q) a10 a19 a30 y9 y8 w0 w8 p3 (ugB q bad) y1 y3 (uer q fee pos) (ubz q pos) z2 y4 p4 y5 z9 z4 h6 p0
  ·exact uBuT (z:=q) a10 a19 a30 y9 y8 w0 H3 w8 p3 (ugB q bad) y1 y3 (ues q fee neg) z2 H6 y4 p4 y5 z9 z4 h6 p0
 ·by_contra! bad
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p7:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsh (z:=q) y9 w0 z2 (atom4822 q w7) (atom4824 q p7) w1 (LF6006 q (by simpa only [q,y0] using prices)) (ulDWide q b.n3 w7) z1 (LF5231 q (by simpa only [q,y0] using spprices)) (w3 q p7 b.n3) a9 a18 a20 a30 y7 y8 w8 p3 (uhRWide q b.n3 j8) y1 z6 y3 (uer q fee pos) y2 (ubz q pos) j9 y4 z3 w4 y5 z9 G9 h6 D2 p0 L0 S1 L5
  ·exact uBsi (z:=q) p4 (atom4822 q w7) (atom4824 q p7) (LF6006 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) a18 (w3 q p7 b.n3) (LF5231 q (by simpa only [q,y0] using spprices)) (ulDWide q b.n3 w7) a9 a20 a30 y6 y7 y9 y8 w8 p3 (uhRWide q b.n3 j8) z5 y1 z6 y3 (ues q fee neg) y2 z8 y4 z3 w4 y5 z9 G9 h6 G1 p0 L0
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsk (z:=q) (atom140972 q gate.crossRear9) (payR23017460000 q (by simpa only [q,y0] using prices)) (uf5 q (le_refl 0)) (udt q b.n3) (payR4013932000 q (by simpa only [q,y0] using prices)) z6 z8 a13 a30 y9 y8 w0 w8 p3 (ugj q badL) y1 y3 z1 (uer q fee pos) y2 (ubz q pos) z2 y4 y5 h6 L7 J9 p0
  ·exact uBsl (z:=q) (atom140972 q gate.crossRear9) (payR4013932000 q (by simpa only [q,y0] using prices)) a11 (atom12 q gate.cross3) z6 z3 z4 a13 a30 y9 y8 w0 H3 w8 p3 (ugj q badL) y1 y3 z1 (ues q fee neg) y2 z2 H6 y4 y5 h6 L7 J9 p0
theorem uCYw {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have S0:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have X5:=urv q r.r2
 have y6:=udf q b.p15
 have j5:=ue8 q r.r3
 have y7:=udr q b.p10
 have H5:=ug9 q b.p12
 have p1:=ud8 q r.r0
 have p6:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w6:=ueE q r.r6
 have G6:=uk5 q r.r7
 have w8:=um3 q cut
 have p3:=un3 q mn
 have z5:=uej q band.cc
 have y1:=udW q r.dn
 have L6:=ujr q S0
 have w1:=uf5 q r.tn
 have h3:=ugu q r.ht
 have y3:=udy q r.un
 have J1:=ujs q r.ixn
 have J4:=ufd q r.ha
 have z1:=ueb q band.cap
 have J5:=ufe q r.sn
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have j9:=uiN q b.p16
 have z8:=ud3 q b.p8
 have S8:=ujf q b.p13
 have y4:=ueI q band.xx
 have z3:=ueC q b.p14
 have w4:=ug5 q rfl
 have y5:=udh q b.n0
 have z9:=ueh q b.n1
 have z4:=udt q b.n3
 have D9:=give34 q prices
 have G0:=uAwX q prices
 have h6:=uAwk q prices
 have G1:=uAw1 q prices
 have S6:=uAfy q prices
 have G3:=uAyG q prices
 have J9:=uAym q prices
 have p0:=uAUA q prices
 have X6:=uww q geo.tr.2
 have Q6:=uqG q geo.tr.1
 have S1:=uws q geo.tr.1
 have L8:=uAFD q band
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzV (z:=q) (ugD78a q mv.dn mv.tn (w5 mv.dn bad)) (uAwk q prices) p1 z8 z4 (boost77x241054 q prices) (LF6006 q prices) (LF6241 q prices) z5 a30 L8 (atom11 q gate.crossFour73) y6 j5 y7 p6 w8 p3 (ugDOld77 q mv.dn mv.tn (w5 mv.dn bad)) y1 h3 y3 z1 (uer q fee pos) y2 (ubz q pos) y4 z3 y5 z9 J9 p0
  ·exact uBzW (z:=q) (ugD78a q mv.dn mv.tn (w5 mv.dn bad)) (guard77x9640 q gate.nqFour76) (LF6006 q prices) (LF6241 q prices) z5 L8 (atom11 q gate.crossFour73) a30 y6 j5 p1 p6 w6 w8 (ugDOld77 q mv.dn mv.tn (w5 mv.dn bad)) y1 h3 y3 J4 z1 J5 (ues q fee neg) y2 z2 y4 z3 y5 z9 J9 p0
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzX (z:=q) a19 y6 y7 y9 y8 w8 p3 (ugb q bad) y1 L6 w1 z1 (uer q fee pos) y2 z8 y4 z3 w4 z9 z4 p0
  ·exact uBzY (z:=q) a19 a30 y6 y7 y9 y8 w6 w8 (ugb q bad) y1 L6 w1 J1 z1 (ues q fee neg) y2 z2 y4 z3 w4 z9 z4 p0
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzZ (z:=q) (payR3020877000 q prices) (LF6006 q prices) (LF6191 q prices) (LF6192 q prices) (LF5148 q prices) a19 a30 X5 y6 y7 H5 y9 y8 w8 p3 y1 L6 w1 y3 (uer q fee pos) y2 (ubz q pos) j9 z8 S8 y4 w4 y5 z9 z4 D9 G0 h6 G1 S6 G3 J9 p0 L8 Q6 (utf q b.n0 ⟨ht,bad⟩)
  ·exact uBza (z:=q) (payR23017460000 q prices) (payR3020877000 q prices) (LF6006 q prices) (LF6231 q prices) (LF6191 q prices) (LF6192 q prices) (uiy q b.r0) L6 w4 (LF5148 q prices) (LF5149 q prices) a19 a30 y6 y7 H5 y9 y8 w6 G6 w8 p3 z5 y1 w1 y3 J1 (ues q fee neg) y2 z2 S8 y4 z3 y5 z9 z4 D9 G0 h6 G1 S6 G3 J9 p0 L8 S1 X6 (utf q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm z7
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=atom17 q z7
   have a30:=atom30 q fine512
   have y6:=udf q b.p15
   have j5:=ue8 q r.r3
   have y7:=udr q b.p10
   have p1:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have w8:=um3 q cut
   have p3:=un3 q mn
   have h9:=uft q boost0
   have y1:=udW q r.dn
   have L9:=uiY q bound
   have J0:=uid q gm
   have S3:=uiE q gn
   have H0:=ug3 q jn
   have L1:=uge q lm
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z8:=ud3 q b.p8
   have y4:=ueI q band.xx
   have y5:=udh q b.n0
   have z4:=udt q b.n3
   have D9:=give34 q prices
   have G0:=uAwX q prices
   have S6:=uAfy q prices
   have G3:=uAyG q prices
   have p0:=uAUA q prices
   have L8:=uAFD q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzb (z:=q) (atom180627 q z7) (payR3020877000 q prices) (atom792431 q z7) (atom4818 q bad8) (atom180567 q z7) (atom180591 q z7) (atom180607 q z7) (lift20x245618 q prices) (payJC414350 q prices) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (BF9002 q geo.tr.1) (atom2 q bad3) (uf5 q r.tn) (umJ q ln) (atom4817 q z7) (LF6006 q prices) (LF6191 q prices) (LF6230 q prices) (LF6231 q prices) (ueh q b.n1) (LF5150 q prices) (atom7 q bad7) (LF5148 q prices) (atom3 q bad4) (atom6 q bad6) a17 a30 y6 j5 y7 p1 p6 w8 p3 h9 y1 L9 J0 S3 H0 L1 (uer q fee pos) y2 (ubz q pos) z8 y4 y5 z4 D9 G0 S6 G3 p0 L8
   ·exact uBzc (z:=q) (atom180627 q z7) (payR3020877000 q prices) (ufd q r.ha) (ufe q r.sn) (atom792431 q z7) (atom4818 q bad8) (atom180567 q z7) (atom180591 q z7) (atom180607 q z7) (payJC414350 q prices) (lift20x245616 q prices) (lift20x245618 q prices) (atom2 q bad3) (uf5 q r.tn) (umJ q ln) (atom4817 q z7) (BF8051 q band) (LF6006 q prices) (LF6191 q prices) (uej q band.cc) (LF6230 q prices) (LF6231 q prices) (uAwk q prices) (ueC q b.p14) (ueh q b.n1) (LF5150 q prices) (atom7 q bad7) (LF5149 q prices) (LF5148 q prices) (atom3 q bad4) (atom6 q bad6) a17 a30 y6 j5 y7 p1 p6 w6 w8 p3 h9 y1 L9 J0 S3 H0 L1 (ues q fee neg) y2 z2 z8 y4 y5 z4 D9 G0 S6 G3 p0 L8
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q z7
   have a19:=atom19 q gate.short41b
   have a30:=atom30 q fine512
   have y6:=udf q b.p15
   have y7:=udr q b.p10
   have p1:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have w8:=um3 q cut
   have p3:=un3 q mn
   have h9:=uft q boost0
   have y1:=udW q r.dn
   have D8:=ulq q jt
   have y3:=udy q r.un
   have S3:=uiE q gn
   have L1:=uge q lm
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z8:=ud3 q b.p8
   have y4:=ueI q band.xx
   have y5:=udh q b.n0
   have z4:=udt q b.n3
   have K4:=uCJn q prices
   have S6:=uAfy q prices
   have p0:=uAUA q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzd (z:=q) (ue8 q r.r3) (uf5 q r.tn) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (ueC q b.p14) (w2 q fit.range) a10 a17 a19 a30 y6 y7 p1 p6 w6 w8 p3 (ugM q bad) h9 y1 D8 y3 S3 L1 (uer q fee pos) y2 z2 z8 y4 y5 z4 K4 S6 p0
   ·exact uBze (z:=q) (ue8 q r.r3) (uf5 q r.tn) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (ueC q b.p14) (w2 q fit.range) a10 a17 a19 a30 y6 y7 p1 p6 w6 w8 p3 (ugM q bad) h9 y1 D8 y3 S3 L1 (ues q fee neg) y2 z2 z8 y4 y5 z4 K4 S6 p0
theorem stp64 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have h8:=(band.cut64x73 rfl).2
 have H9:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q H9
 have y6:=udf q b.p15
 have y7:=udr q b.p10
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w0:=uiy q b.r0
 have S2:=uoP q b.r1
 have H3:=uiz q b.r3
 have p5:=ume q cut
 have j2:=uph q mn
 have j1:=usm q h8
 have z5:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have z6:=ui6 q ht
 have y3:=udy q (le_refl 0)
 have z1:=ueb q band.cap
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have z8:=ud3 q b.p8
 have H6:=uhS q b.p13
 have y4:=ueI q band.xx
 have z3:=ueC q b.p14
 have w4:=ug5 q rfl
 have p4:=uqA q b.hz
 have y5:=udh q b.n0
 have z9:=ueh q b.n1
 have z4:=udt q b.n3
 have G7:=give39 q (by simpa only [q,y0] using prices)
 have S9:=give55 q (by simpa only [q,y0] using prices)
 have Q2:=give78 q (by simpa only [q,y0] using prices)
 have G8:=uCIs q (by simpa only [q,y0] using prices) rfl
 have K5:=uCJp q (by simpa only [q,y0] using prices) rfl
 have D7:=uCJv q (by simpa only [q,y0] using prices) rfl
 have L3:=uAxc q (by simpa only [q,y0] using prices)
 have L2:=uCLX q (by simpa only [q,y0] using prices)
 have j3:=uAgL q (by simpa only [q,y0] using prices)
 have J2:=uAgU q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsm (z:=q) a65 y4 y5 (lift78x231902 q (by simpa only [q,y0] using prices)) y8 (uiN q b.p16) p4 (LF6029 q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (u2A q geo.tr.1) a19 y6 y7 y9 p5 j2 j1 (ugS q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 z3 z4 G7 L3
  ·exact uBsn (z:=q) y5 (lift78x231902 q (by simpa only [q,y0] using prices)) p5 j2 j1 p4 j3 (LF6029 q (by simpa only [q,y0] using prices)) (uCFM q band) (BF8022 q band) a19 a65 y6 y7 y9 y8 w0 (ugS q bad) z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 z4 G7 L3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBso (z:=q) y8 (atom18 q gate.short63) z5 y4 p4 (uf5 q le_rfl) (LF6029 q (by simpa only [q,y0] using prices)) S9 (BF9015 q band) (BF9016 q band) a9 a65 y6 y7 y9 p5 j2 j1 (uf9 q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 w4 y5 z9 K5 D7
  ·exact uBsp (z:=q) (atom18 q gate.short63) p4 (uf5 q le_rfl) (LF6029 q (by simpa only [q,y0] using prices)) S9 (BF9015 q band) (BF9016 q band) a9 a65 y6 y7 y9 y8 w0 (uf9 q bad) z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 w4 y5 z9 K5 D7
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsq (z:=q) (atom11130 q gate.crossEven73x77) (payR3015173000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) a13 (atom34 q bad) y6 y7 y9 p5 j2 j1 y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 z3 y5 z4 L2 j3
  ·exact uBsr (z:=q) (atom11130 q gate.crossEven73x77) (payR3015173000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) a13 (atom34 q bad) y6 y7 y9 y8 w0 p5 j2 j1 y1 z6 y3 z1 (ues q fee neg) y2 z2 z3 y5 z4 L2 j3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBss (z:=q) (atom10 q gate.crossFour68) (payR23015145000 q (by simpa only [q,y0] using prices)) (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) (lift78x231902 q (by simpa only [q,y0] using prices)) (BF9002 q geo.tr.1) (stairPrice77 q band) (guard77x9642 q gate.cross22) y5 (guard77x9640 q gate.nqFour76) (rate78i6x186282 q prices) y8 a19 y4 p4 z4 j3 (LF6029 q (by simpa only [q,y0] using prices)) z3 (BF9015 q band) (BF9016 q band) a9 a20 a65 y6 y7 y9 p5 j2 j1 (ugA q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 w4 G8 D7 L3
  ·exact uBst (z:=q) (atom10 q gate.crossFour68) (payR23015145000 q (by simpa only [q,y0] using prices)) (payR3015173000 q (by simpa only [q,y0] using prices)) S9 (lift78x231902 q (by simpa only [q,y0] using prices)) (BF9005 q band) (guard77x9642 q gate.cross22) y5 (guard77x9640 q gate.nqFour76) (rate78i6x186282 q prices) a19 p4 z4 j3 (LF6029 q (by simpa only [q,y0] using prices)) p5 j2 j1 (BF9015 q band) (BF9016 q band) a9 a20 a65 y6 y7 y9 y8 w0 (ugA q bad) z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 w4 G8 D7 L3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsv (z:=q) (lift78x231902 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3015173000 q (by simpa only [q,y0] using prices)) z9 L2 (rate78i6x186282 q (by simpa only [q,y0] using prices)) (BF8022 q band) (octPrice77 q band) z5 z3 (BF9005 q band) (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) y8 y4 (uf5 q le_rfl) (LF6029 q (by simpa only [q,y0] using prices)) a12 a65 (atom11 q gate.crossFour73) a13 y6 y7 y9 p5 j2 j1 (ugL q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 y5 S9 L3 j3
  ·exact uBsw (z:=q) (ume q cut) (usm q h8) (lift78x231902 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3015173000 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) z9 L2 (uCFM q band) (BF8022 q band) j3 (uf5 q le_rfl) (LF6029 q (by simpa only [q,y0] using prices)) a12 (atom11 q gate.crossFour73) a13 a65 y6 y7 y9 y8 w0 (ugL q bad) z5 y1 z6 y3 z1 (ues q fee neg) y2 z2 y4 z3 y5 S9 L3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsx (z:=q) (payR3015173000 q (by simpa only [q,y0] using prices)) z9 (boost77x241032 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a13 y6 y7 y9 p5 j2 j1 (ugK q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 z3 y5 z4 L2 j3
  ·exact uBsy (z:=q) (payR3015173000 q (by simpa only [q,y0] using prices)) z9 (boost77x241032 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a13 y6 y7 y9 y8 w0 p5 j2 j1 (ugK q bad) y1 z6 y3 z1 (ues q fee neg) y2 z2 z3 y5 z4 L2 j3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBsz (z:=q) (ueo q b.p11) (payR3015173000 q (by simpa only [q,y0] using prices)) (ud3 q b.p8) (lift78x231902 q (by simpa only [q,y0] using prices)) (boost77x241032 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (rate78i8x148828 q (by simpa only [q,mul_zero,add_zero] using prices)) a12 (uiN q b.p16) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8043 q gate.crossEven75) a13 y6 y7 y8 p5 j2 j1 (ugJ q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z3 y5 z4 L2 j3
  ·exact uBs0 (z:=q) (lift78x231902 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR3015173000 q (by simpa only [q,y0] using prices)) a65 (atom11130 q gate.crossEven73x77) (payJC460252 q (by simpa only [q,y0] using prices)) a12 z5 y4 (BF8043 q gate.crossEven75) a13 y6 y7 y9 y8 w0 p5 j2 j1 (ugJ q bad) y1 z6 y3 z1 (ues q fee neg) y2 z2 z3 y5 z4 L2 j3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs1 (z:=q) (payR23015145000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (atom18 q gate.short63) z5 y4 (rate78i6x186282 q (by simpa only [q,y0] using prices)) (lift78x231902 q (by simpa only [q,y0] using prices)) (quadPrice76 q band) (octPrice77 q band) w0 (guard77x9642 q gate.cross22) (payJ335304 q (by simpa only [q,y0] using prices)) (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) G7 (guard77x9640 q gate.nqFour76) (BF9002 q geo.tr.1) y8 a20 p4 j3 (LF6029 q (by simpa only [q,y0] using prices)) L3 z3 (BF9015 q band) (BF9016 q band) a9 a10 a19 a65 y6 y7 y9 p5 j2 j1 (ugC q bad) y1 z6 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 w4 y5 G8
  ·exact uBs2 (z:=q) (payR23015145000 q (by simpa only [q,y0] using prices)) (boost77x241231 q (by simpa only [q,y0] using spprices)) (udt q b.n3) (atom18 q gate.short63) (uiN q b.p16) (boost77x241230 q (by simpa only [q,y0] using spprices)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9005 q band) (quadPrice76 q band) (octPrice77 q band) (lift78x231902 q (by simpa only [q,mul_zero,add_zero] using prices)) (rate78i6x186282 q prices) j2 G7 (guard77x9640 q gate.nqFour76) (stairPrice77 q band) p5 a20 p4 (LF6029 q (by simpa only [q,y0] using prices)) L3 j1 (BF9015 q band) (BF9016 q band) a9 a10 a19 a65 y6 y7 y9 y8 w0 (ugC q bad) z5 y1 z6 y3 (ues q fee neg) y2 z2 y4 z3 w4 y5 G8 j3
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs3 (z:=q) (atom10 q gate.crossFour68) (rate78i6x186282 q prices) (atom19 q gate.short41b) a9 (atom11 q gate.crossFour73) a65 y9 y8 w0 p5 j2 j1 (ugE q bad) y1 z6 y3 (uer q fee pos) y2 (ubz q pos) z2 y5 z9 L2 j3
  ·exact uBs4 (z:=q) (atom10 q gate.crossFour68) (ueo q b.p11) (uiy q b.r0) (rate78i6x186282 q prices) (atom19 q gate.short41b) (udt q b.n3) a9 (atom11 q gate.crossFour73) a65 y8 H3 p5 (ugE q bad) z5 y1 z6 y3 (ues q fee neg) y2 z2 H6 y4 y5 z9 L2 j3 J2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBuU (z:=q) (udf q b.p15) (udr q b.p10) (ud3 q b.p8) (uqA q b.hz) (give39 q (by simpa only [q,y0] using prices)) (give55 q (by simpa only [q,y0] using prices)) a10 a19 a65 y9 y8 w0 p5 j2 j1 (ugB q bad) y1 z6 y3 (uer q fee pos) y2 (ubz q pos) z2 z4 Q2 L2 j3
  ·exact uBuV (z:=q) (uiy q b.r0) (usm q h8) (udX q b.p9) (give39 q (by simpa only [q,y0] using prices)) (give55 q (by simpa only [q,y0] using prices)) a10 a19 a65 y9 y8 S2 H3 p5 (ugB q bad) z5 y1 z6 y3 (ues q fee neg) z2 H6 y4 p4 z4 Q2 L2 j3
 ·by_contra! bad
  have w7:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have p7:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have j8:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs6 (z:=q) p4 (atom4822 q w7) (LF6029 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (ulDWide q b.n3 w7) z9 (w3 q p7 b.n3) (LF5232 q (by simpa only [q,y0] using spprices)) a9 a20 a65 y6 y7 y9 p5 j2 j1 (uhRWide q b.n3 j8) y1 z6 y3 (uer q fee pos) y2 (ubz q pos) z8 w4 y5 S9 D7 j3
  ·exact uBs7 (z:=q) Q2 (atom4822 q w7) (atom4824 q p7) (guard77x9640 q gate.nqFour76) (atom18 q gate.short63) p4 (LF6029 q (by simpa only [q,y0] using prices)) (BF9005 q band) z9 (LF5232 q (by simpa only [q,y0] using spprices)) (ulDWide q b.n3 w7) (w3 q p7 b.n3) a9 a20 a65 y6 y7 y9 y8 (uhRWide q b.n3 j8) z5 y1 z6 y3 (ues q fee neg) y2 z8 y4 z3 w4 y5 S9 D7 j3
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBs8 (z:=q) (atom140972 q gate.crossRear9) (payR3015173000 q (by simpa only [q,y0] using prices)) (udt q b.n3) a12 a13 a65 y9 y8 w0 p5 j2 j1 (umf q badR) (ugj q badL) y1 z6 y3 (uer q fee pos) y2 (ubz q pos) z2 y5 L2 j3
  ·exact uBs9 (z:=q) (ueR q b.p17) (atom140972 q gate.crossRear9) (payR3015173000 q (by simpa only [q,y0] using prices)) a12 a13 a65 y9 w0 H3 p5 (umf q badR) (ugj q badL) z5 y1 z6 y3 (ues q fee neg) y2 z2 H6 y4 y5 z4 L2 j3
theorem movp64 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (hHeavy:0<=heavy) (w:uiR .p 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price80 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost heavy:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have h8:=(band.cut64x73 rfl).2
 have H9:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a65:=atom65 q H9
 have y6:=udf q b.p15
 have j5:=ue8 q r.r3
 have y7:=udr q b.p10
 have p1:=ud8 q r.r0
 have p6:=uen q r.r4
 have y9:=ueo q b.p11
 have y8:=ueR q b.p17
 have w6:=ueE q r.r6
 have p5:=ume q cut
 have j2:=uph q mn
 have j1:=usm q h8
 have z5:=uej q band.cc
 have y1:=udW q r.dn
 have w1:=uf5 q r.tn
 have h3:=ugu q r.ht
 have y3:=udy q r.un
 have J1:=ujs q r.ixn
 have J4:=ufd q r.ha
 have z1:=ueb q band.cap
 have J5:=ufe q r.sn
 have y2:=udX q b.p9
 have z2:=udY q b.p16
 have z8:=ud3 q b.p8
 have y4:=ueI q band.xx
 have z3:=ueC q b.p14
 have y5:=udh q b.n0
 have z9:=ueh q b.n1
 have S5:=uAfv q prices
 have K7:=uCKh q prices
 have L3:=uAxc q prices
 have j3:=uAgL q prices
 have J2:=uAgU q prices
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzf (z:=q) (ugD78a q mv.dn mv.tn (w5 mv.dn bad)) (udt q b.n3) (uz4 q r.r5) y8 (ujf q b.p13) (uiN q b.p16) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) y7 z5 z8 y4 z3 (LF6029 q prices) (guard77x9640 q gate.nqFour76) (quadPrice76 q band) J4 J5 (LF5151 q prices) a9 (atom11 q gate.crossFour73) a65 y6 j5 p1 p6 w6 p5 j2 j1 (ugDOld77 q mv.dn mv.tn (w5 mv.dn bad)) y1 h3 y3 z1 (uer q fee pos) y2 (ubz q pos) z2 y5 z9 J2
  ·exact uBzg (z:=q) (ueR q b.p17) (ugD78a q mv.dn mv.tn (w5 mv.dn bad)) j1 (udt q b.n3) (LF6029 q prices) (uCFM q band) (BF8022 q band) z3 (LF5151 q prices) a9 (atom11 q gate.crossFour73) a65 y6 j5 p1 p6 w6 p5 (ugDOld77 q mv.dn mv.tn (w5 mv.dn bad)) z5 y1 h3 y3 J4 z1 J5 (ues q fee neg) y2 z2 y4 y5 z9 J2
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzh (z:=q) (lift78x231902 q prices) (ugu q r.ht) z5 y4 (uqA q b.hz) (LF6029 q prices) (udt q b.n3) (LF5152 q prices) a19 a65 y6 y7 y9 y8 p5 j2 j1 (ugb q bad) y1 w1 y3 z1 (uer q fee pos) y2 z8 z9 L3 J2
  ·exact uBzi (z:=q) (lift78x231902 q prices) (ugu q r.ht) z3 (uqA q b.hz) (LF6029 q prices) (uiy q b.r0) (udt q b.n3) (LF5152 q prices) a19 a65 y6 y7 y9 y8 w6 p5 (ugb q bad) z5 y1 w1 y3 J1 z1 (ues q fee neg) y2 z2 y4 z9 L3 J2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBzj (z:=q) (boost77x173779 q prices) (uej q band.cc) (payR3020984000 q prices) (ug9 q b.p12) (uoP q b.r1) (uiN q b.p16) (rate78i6x186282 q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using prices)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (stairPrice77 q band) (udt q b.n3) (uqA q b.hz) (LF6029 q prices) (BF9015 q band) (BF9016 q band) J2 (LF5153 q prices) j2 w1 (LF5151 q prices) (LF5154 q prices) a65 y6 y7 y9 y8 p5 j1 y1 y3 z1 (uer q fee pos) y2 (ubz q pos) z8 y4 y5 z9 S5 K7 L3 j3 (utf q b.n0 ⟨ht,bad⟩)
  ·exact uBzk (z:=q) (ume q cut) (boost77x173779 q prices) (rate78i6x186282 q (by simpa only [q,hd,ht,hu,mul_zero,add_zero] using prices)) (payR23015145000 q prices) (payR3015173000 q prices) (payR3017093000 q prices) (payR3017195000 q prices) (payR3020984000 q prices) (udt q b.n3) (uCLw q prices) (uCLX q prices) (uqA q b.hz) (LF6029 q prices) (BF9015 q band) (BF9016 q band) (uiy q b.r0) J2 (LF5153 q prices) w1 (LF5151 q prices) (LF5154 q prices) a65 y6 y7 y9 y8 w6 z5 y1 y3 J1 z1 (ues q fee neg) y2 z2 y4 z3 y5 z9 S5 K7 L3 j3 (utf q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm fail80
  have z7:-345994028000+1100000*x 1+20000*(back+boost)+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j+work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j-8100000*l+12000000*g<=0:=by
   linarith only[fail80,workRich80 (t:=x 1) (n:=x 4) (m:=x 5) (v:=x 6) (db:=db) (dt:=dt) (du:=du) (ix:=ix) (back:=back) (j:=j) hHeavy]
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have h8:=(band.cut64x73 rfl).2
   have H9:=band.triple64x73 rfl
   have a17:=atom17 q z7
   have a65:=atom65 q H9
   have y6:=udf q b.p15
   have j5:=ue8 q r.r3
   have y7:=udr q b.p10
   have p1:=ud8 q r.r0
   have p6:=uen q r.r4
   have w6:=ueE q r.r6
   have p5:=ume q cut
   have j2:=uph q mn
   have j1:=usm q h8
   have h9:=uft q boost0
   have z5:=uej q band.cc
   have L9:=uiY q bound
   have J0:=uid q gm
   have H0:=ug3 q jn
   have z1:=ueb q band.cap
   have K1:=umJ q ln
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z8:=ud3 q b.p8
   have y4:=ueI q band.xx
   have z3:=ueC q b.p14
   have z4:=udt q b.n3
   have S5:=uAfv q prices
   have j3:=uAgL q prices
   have J2:=uAgU q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzl (z:=q) (atom11 q gate.crossFour73) (payR13016980000 q rich80) (payR23015145000 q prices) (boost77x241231 q spprices) (boost77x241326 q spprices) (payR3015173000 q prices) (payR3017093000 q prices) (payR3017195000 q prices) (atom5900003 q bad4) (atom791719 q z7) (atom792422 q z7) (boost77x173779 q prices) (atom180567 q z7) (atom180591 q z7) (lift78x231902 q prices) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (stairPrice77 q band) (octPrice77 q band) (BF9002 q geo.tr.1) z5 (ugu q r.ht) y4 z3 (atom4818 q bad8) (atom4821 q bad11) (LF6029 q prices) (quadPrice76 q band) (atom4817 q z7) w6 z2 p6 (udW q r.dn) (udh q b.n0) (ueh q b.n1) (uge q lm) (LF5154 q prices) (LF5153 q prices) (LF5151 q prices) (BF8022 q band) (BF8030 q band) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a65 y6 j5 y7 p1 p5 j2 j1 h9 L9 J0 H0 z1 K1 (uer q fee pos) y2 (ubz q pos) z8 z4 S5 j3 J2
   ·exact uBzm (z:=q) (atom11 q gate.crossFour73) (payR13016980000 q rich80) (payR23015145000 q prices) (payR3015173000 q prices) (payR3017093000 q prices) (payR3017195000 q prices) (atom5900003 q bad4) (uADq q r.hb) (ueo q b.p11) (uiy q b.r0) (unh q r.bn) (boost77x241230 q spprices) (boost77x241231 q spprices) (boost77x241232 q spprices) (boost77x241326 q spprices) (atom791719 q z7) (atom792422 q z7) (cash796629 q (pay78.1.1.2 rfl rfl neg)) (stairPrice77 q band) (gridBand791102 q band) (gridBand791105 q band) (rect795009 q band) (cash796639 q (pay78.1.1.2 rfl rfl neg)) (cash796649 q (pay78.1.1.2 rfl rfl neg)) (mid796679 q band) (cash796719 q (pay78.1.1.2 rfl rfl neg)) (ugu q r.ht) (uqA q b.hz) (uCLw q prices) (atom4818 q bad8) (atom4821 q bad11) (LF6029 q prices) (boost77x173281 q prices) (boost77x173779 q prices) (atom180567 q z7) (atom180591 q z7) (BF9005 q band) (octPrice77 q band) (fourGrid78 q band) (atom4817 q z7) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (udh q b.n0) (ueh q b.n1) (LF5154 q prices) (LF5153 q prices) (uge q lm) y7 (udW q r.dn) (LF5151 q prices) (BF8022 q band) (BF8030 q band) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a65 y6 j5 p1 p6 w6 h9 z5 L9 J0 H0 z1 K1 (ues q fee neg) y2 z2 z8 y4 z3 z4 S5 j3 J2
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,heavy,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have h8:=(band.cut64x73 rfl).2
   have H9:=band.triple64x73 rfl
   have a10:=atom10 q gate.crossFour68
   have a65:=atom65 q H9
   have y6:=udf q b.p15
   have y7:=udr q b.p10
   have p1:=ud8 q r.r0
   have y9:=ueo q b.p11
   have y8:=ueR q b.p17
   have w6:=ueE q r.r6
   have p5:=ume q cut
   have j2:=uph q mn
   have j1:=usm q h8
   have y1:=udW q r.dn
   have h3:=ugu q r.ht
   have y3:=udy q r.un
   have H0:=ug3 q jn
   have z1:=ueb q band.cap
   have y2:=udX q b.p9
   have z2:=udY q b.p16
   have z8:=ud3 q b.p8
   have y5:=udh q b.n0
   have z4:=udt q b.n3
   have K2:=uCIt q prices
   have S5:=uAfv q prices
   have X1:=uCLw q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact uBzn (z:=q) (boost77x241231 q spprices) (payR3017093000 q prices) (ueI q band.xx) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (uAgL q prices) (H2 q fit.low) (w2 q fit.range) (LF5153 q prices) (ulq q jt) (uge q lm) (uiE q gn) (atom17 q z7) a10 a65 y6 y7 p1 y8 w6 p5 j2 j1 (ugM q bad) y1 h3 y3 H0 z1 (uer q fee pos) y2 z2 z8 y5 z4 K2 S5 X1
   ·exact uBzo (z:=q) (boost77x241231 q spprices) (uej q band.cc) (payR3017093000 q prices) (ud3 q b.p8) (ueI q band.xx) (ueC q b.p14) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (uAgL q prices) (H2 q fit.low) (w2 q fit.range) (LF5153 q prices) (uge q lm) (uiE q gn) (atom17 q z7) a10 a65 y6 y7 p1 y9 y8 w6 p5 j2 j1 (ugM q bad) y1 h3 y3 H0 z1 (ues q fee neg) y2 z2 y5 z4 K2 S5 X1
end ProximityPrize.SubmissionBinaryLower.ucl
