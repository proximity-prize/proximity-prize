import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x478gen71s0r18
import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.FourthCollision48
import ProximityPrize.SubmissionBinaryLower.LLPrice69
import ProximityPrize.SubmissionBinaryLower.RatioPrice69
import ProximityPrize.SubmissionBinaryLower.EdgePrice70

set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6407NativePlace BetaKernel.Table B6430Wall1R B6430Wall1R.Point39

/-- Degree and width estimates used for the finite moving pencil. -/
def Clearance72 (n db dt ix:ℚ):Prop:=
 dt+ix≤10000 ∧ 3*(db+dt+ix)+2*(n+dt)≤36158

theorem Clearance72.ofSpan {n db dt ix:ℚ}
 (dn:0≤db) (tn:0≤dt) (ixn:0≤ ix) (nn:0≤n)
 (span:15*(db+dt+ix)+10*(n+dt)+ix≤160000):Clearance72 n db dt ix:=by
 constructor
 ·linarith only[dn,tn,nn,span]
 ·linarith only[ixn,span]

private theorem spanE16 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:Fits72 x z)
 (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (ri:wall1RowIII x) (le:lossEven72 x) (h16:EvenSmall53 x z db (2*dt+du) back dt) :
 15*(db+dt+ix)+10*(x 4+dt)+ix≤160000:=by
 have b:=mv.base53
 simp only[EvenSmall53,uDegree,yDegree] at h16
 obtain ⟨_,J,C,xr,S,band,fee,prices⟩:=h16
 have pair:=band.pair1671 rfl
 have mn:=band.mn
 norm_num only[Int.cast_ofNat] at mn
 unfold wall1RowIII uDegree yDegree qDegree at ri
 unfold lossEven72 uDegree yDegree qDegree at le
 have q0:=prices _ evenBid0x72
 norm_num[Line53.total,Line53.offset] at q0
 have q2:=prices _ evenBid2x72
 norm_num[Line53.total,Line53.offset] at q2
 have cut:(x 15-2*x 19≤13520∧448*J≤2097152+199*(x 15-2*x 19)) ∨
    (13520≤x 15-2*x 19∧320*J≤2097152+133*(x 15-2*x 19)∧x 15-2*x 19≤31600) ∨
    31600≤x 15-2*x 19:=by
  rcases pair with ⟨high|⟨mid,_⟩,lo⟩
  ·exact Or.inr (Or.inr high)
  rcases lo with hy|hy
  ·rcases le_total (x 15-2*x 19) 31600 with h|h
   ·exact Or.inr (Or.inl ⟨hy,mid,h⟩)
   exact Or.inr (Or.inr h)
  rcases le_total (x 15-2*x 19) 13520 with h|h
  ·exact Or.inl ⟨h,hy⟩
  rcases le_total (x 15-2*x 19) 31600 with t|t
  ·exact Or.inr (Or.inl ⟨h,mid,t⟩)
  exact Or.inr (Or.inr t)
 rcases cut with ⟨hy,cap⟩|⟨hy,cap,upper⟩|hy
 ·linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,gate.crossFour68,band.cc,mn,band.cap,cap,fit.volume,q0]
 ·linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,gate.crossFour68,hy,band.cc,mn,cap,fit.volume,q0]
 ·linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,gate.short41b,gate.crossFour68,hy,band.cc,mn,band.cap,q2]

private theorem spanF16 {x:ℕ→ℚ} {z back ee db dt du ix sl joint cr xr sr:ℚ}
 (gate:StableGuard72 x z) (fit:Fits72 x z) (b:Base53 x z ee db dt du ix sl back) (bound:du≤db) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
  (cap:joint≤x 15-2*x 19):15*(db+dt+ix)+10*(x 4+dt)+ix≤160000:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF367⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap]

private theorem roomA32 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have pr1:=prices ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p2⟩
 norm_num [Line53.total,Line53.offset] at pr1
 have pr5:=prices ⟨5548128364,4773474819,-4592918645,1879380069,1879380069,-1586109066,-361883794,161005149,1206736997,5000,0,6000,-1782827109,579233858,83687178,0,96538960⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofA3263x273⟩
 norm_num [Line53.total,Line53.offset] at pr5
 constructor
 ·linarith only[b.dn,b.ha,b.ht,b.n0,b.n1,b.p15,b.p16,b.p8,b.r0,b.r3,b.r4,b.r6,b.sn,b.un,band.cap,band.cc,fee,fit65.volume,gate.crossFour68,mn,pr1,pr5]
 ·linarith only[b.ha,b.ht,b.n0,b.n1,b.p10,b.p15,b.p17,b.p8,b.p9,b.r0,b.sn,b.un,band.cap,band.cc,bound,fee,fit65.volume,gate.crossFour68,mn,pr1,pr5]

private theorem roomA64 {P:ℤ} (hp:64≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .a P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have hpq:(64:ℚ)≤P:=by exact_mod_cast hp
 have pr0:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 hp⟩
 norm_num [Line53.total,Line53.offset] at pr0
 constructor
 ·linarith only[b.dn,b.ha,b.ht,b.n0,b.n1,b.p11,b.p15,b.p16,b.p9,b.r3,b.r4,b.r6,b.sn,b.un,band.cc,fee,fit65.high,fit65.variation,gate.crossFour68,mn,pr0,hpq]
 ·linarith only[b.ha,b.ht,b.n0,b.n1,b.p10,b.p15,b.p17,b.p8,b.p9,b.r0,b.sn,b.un,band.cc,fee,fit65.variation,gate.cross15,gate.cross22,gate.short63,mn,pr0,hpq]

private theorem roomF32 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have p2:=prices ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF32y60p2⟩
 norm_num [Line53.total,Line53.offset] at p2
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw[max_eq_left cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hb,b.ht,b.n0,b.n1,b.n3,b.p11,b.p14,b.p15,b.p16,b.p9,b.r4,b.r6,b.sn,b.un,band.cap,band.cc,fee,fit65.volume,gate.crossFour68,p2]
  ·linarith only[b.ha,b.hb,b.ht,b.n0,b.n1,b.n3,b.p11,b.p14,b.p15,b.p17,b.p8,b.p9,b.sn,b.un,band.cap,band.cc,bound,fee,fit65.volume,gate.crossFour68,p2]
 ·rw[max_eq_right cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hm,b.ht,b.n0,b.n1,b.n3,b.p10,b.p14,b.p15,b.r3,b.sn,b.un,band.cap,band.cc,cut,fee,gate.crossFour68,mn,p2]
  ·linarith only[b.dn,b.ha,b.hm,b.ht,b.n0,b.n1,b.n3,b.p11,b.p14,b.p15,b.p8,b.r3,b.sn,b.un,band.cap,band.cc,cut,fee,gate.crossFour68,mn,p2]

private theorem roomF64 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have p1:=prices ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF64y60p1⟩
 norm_num [Line53.total,Line53.offset] at p1
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw[max_eq_left cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.ht,b.n0,b.n1,b.n3,b.p14,b.p15,b.p16,b.p8,b.r0,b.r3,b.r4,b.r6,b.sn,b.un,band.cap,band.cc,fee,gate.crossFour68,mn,p1]
  ·linarith only[b.ha,b.ht,b.n0,b.n1,b.n3,b.p10,b.p11,b.p14,b.p15,b.p17,b.p8,b.r3,b.sn,b.un,band.cap,band.cc,fee,gate.crossFour68,gate.short41b,mn,p1]
 ·rw[max_eq_right cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hb,b.ht,b.n0,b.n1,b.n3,b.p11,b.p14,b.p15,b.p8,b.r4,b.sn,b.un,band.cap,band.cc,cut,fee,gate.crossFour68,mn,p1]
  ·linarith only[b.ha,b.hb,b.ht,b.n0,b.n1,b.n3,b.p11,b.p14,b.p15,b.p8,b.r4,b.sn,b.un,band.cap,band.cc,cut,fee,gate.crossFour68,gate.short41b,mn,p1]

private theorem roomF128 {P:ℤ} (hp:128≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .f P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have hpq:(128:ℚ)≤P:=by exact_mod_cast hp
 have rate11:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 hp⟩
 norm_num [Line53.total,Line53.offset] at rate11
 have rate14:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 hp⟩
 norm_num [Line53.total,Line53.offset] at rate14
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw[max_eq_left cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hb,b.ht,b.n0,b.n3,b.p11,b.p15,b.p16,b.p17,b.r4,b.r6,b.sn,b.un,band.cap,band.cc,fee,fit65.volume,gate.crossFour68,mn,rate11,rate14,hpq]
  ·linarith only[b.ha,b.hb,b.ht,b.n0,b.n1,b.p11,b.p15,b.p17,b.p8,b.p9,b.sn,b.un,band.cap,band.cc,fee,fit65.volume,gate.crossFour68,gate.short41b,mn,rate11,rate14,hpq]
 ·rw[max_eq_right cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.ht,b.n0,b.n3,b.p15,b.p9,b.r3,b.r4,b.sn,b.un,band.cap,band.cc,cut,fee,fit65.volume,gate.crossFour68,mn,rate11,rate14,hpq]
  ·linarith only[b.ha,b.ht,b.n0,b.n1,b.p10,b.p11,b.p15,b.p8,b.r4,b.sn,b.un,band.cap,band.cc,cut,fee,fit65.volume,gate.crossFour68,gate.short41b,mn,rate11,rate14,hpq]

private theorem roomP32 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have pr0:=prices ⟨14072809312,9990687148,-23887214711,5840446282,6378281561,-3434276745,-3599992132,0,364867523,213579947,0,463051179,-3330401495,2120,261139767,112097999,324925093⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP32y60p2⟩
 norm_num [Line53.total,Line53.offset] at pr0
 have pr3:=prices ⟨3275035500,2773539577,-2668628273,1064955168,1119008856,-546596060,-739983691,0,128019346,5000,0,6000,-503663631,100,11174093,51152140,50919473⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseP32y60x423q0⟩
 norm_num [Line53.total,Line53.offset] at pr3
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw[max_eq_left cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hb,b.ht,b.n0,b.n1,b.p14,b.p15,b.p16,b.p9,b.r0,b.r4,b.r6,b.sn,b.un,band.cap,band.cc,band.xx,fee,fit65.volume,gate.crossFour68,pr0,pr3]
  ·linarith only[b.dn,b.ha,b.ht,b.n0,b.n1,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r4,b.r6,b.sn,b.un,band.cap,band.cc,band.xx,fee,fit65.volume,gate.crossFour68,pr0,pr3]
 ·rw[max_eq_right cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hb,b.hm,b.ht,b.n0,b.n1,b.p14,b.p15,b.p9,b.sn,b.un,band.cap,band.cc,band.xx,cut,fee,gate.crossFour68,mn,pr0,pr3]
  ·linarith only[b.dn,b.ha,b.hb,b.ht,b.n0,b.n1,b.p11,b.p14,b.p15,b.p8,b.r4,b.sn,b.un,band.cap,band.cc,band.xx,cut,fee,gate.crossFour68,mn,pr0,pr3]

private theorem roomP64 {P:ℤ} (hp:64≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .p P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have hpq:(64:ℚ)≤P:=by exact_mod_cast hp
 have pr0:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 hp⟩
 norm_num [Line53.total,Line53.offset] at pr0
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw[max_eq_left cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.ht,b.n0,b.n1,b.p11,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,b.sn,b.un,band.cap,band.cc,band.xx,fee,fit65.high,fit65.variation,gate.crossFour68,mn,pr0,hpq]
  ·linarith only[b.dn,b.ha,b.hb,b.ht,b.n0,b.n1,b.p11,b.p15,b.p16,b.p17,b.r6,b.sn,b.un,band.cap,band.cc,band.xx,fee,fit65.high,fit65.variation,gate.crossFour68,mn,mv.core.plain53.r0,pr0,hpq]
 ·rw[max_eq_right cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hb,b.hm,b.ht,b.n0,b.n1,b.p11,b.p15,b.p8,b.sn,b.un,band.cap,band.cc,band.xx,cut,fee,fit65.high,fit65.variation,gate.crossFour68,mn,pr0,hpq]
  ·linarith only[b.ha,b.hb,b.hm,b.ht,b.n0,b.n1,b.p11,b.p15,b.p8,b.sn,b.un,band.cap,band.cc,band.xx,bound,cut,fee,fit65.high,fit65.variation,gate.crossFour68,mn,pr0,hpq]

private theorem roomG32 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .g 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have rateG3:=prices ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseG32y60x44q0⟩
 norm_num [Line53.total,Line53.offset] at rateG3
 have rateG6:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
 norm_num [Line53.total,Line53.offset] at rateG6
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw[max_eq_left cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hb,b.hm,b.ht,b.n0,b.n1,b.p15,b.p16,b.r0,b.r4,b.r6,b.sn,b.un,band.cap,band.cc,band.xx,fee,fit65.volume,gate.crossFour68,mn,rateG3,rateG6]
  ·linarith only[b.ha,b.hb,b.ht,b.n0,b.n1,b.p11,b.p15,b.p16,b.p8,b.r0,b.sn,b.un,band.cap,band.cc,band.xx,bound,fee,fit65.volume,gate.crossFour68,mn,mv.core.plain53.r0,rateG3,rateG6]
 ·rw[max_eq_right cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hb,b.hm,b.ht,b.n0,b.n1,b.p10,b.p15,b.sn,b.un,band.cap,band.cc,band.xx,cut,fee,fit65.volume,gate.crossFour68,mn,rateG3,rateG6]
  ·linarith only[b.dn,b.ha,b.hm,b.ht,b.n0,b.n1,b.p10,b.p11,b.p15,b.p8,b.sn,b.un,band.cap,band.cc,band.xx,cut,fee,fit65.volume,gate.crossFour68,mn,rateG3,rateG6]

private theorem roomG64 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .g 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have rateG12:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
 norm_num [Line53.total,Line53.offset] at rateG12
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw[max_eq_left cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hb,b.ht,b.n0,b.n1,b.n3,b.p11,b.p15,b.p16,b.r0,b.r4,b.r6,b.sn,b.un,band.cap,band.cc,band.xx,fee,fit65.volume,gate.crossFour68,mn,rateG12]
  ·linarith only[b.dn,b.ha,b.hb,b.ht,b.n0,b.n1,b.n3,b.p11,b.p15,b.p16,b.p8,b.r4,b.sn,b.un,band.cap,band.cc,band.xx,fee,fit65.volume,gate.crossFour68,mn,mv.core.plain53.r0,rateG12]
 ·rw[max_eq_right cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hm,b.ht,b.n0,b.n1,b.n3,b.p11,b.p15,b.p8,b.r3,b.sn,b.un,band.cap,band.cc,band.xx,cut,fee,fit65.volume,gate.crossFour68,mn,rateG12]
  ·linarith only[b.ha,b.hm,b.ht,b.n0,b.n1,b.n3,b.p10,b.p11,b.p15,b.p8,b.sn,b.un,band.cap,band.cc,band.xx,bound,cut,fee,fit65.volume,gate.crossFour68,mn,rateG12]

private theorem roomG128 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .g 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have fine:=band.fine (by decide)
 have rateG17:=prices ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p1⟩
 norm_num [Line53.total,Line53.offset] at rateG17
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw[max_eq_left cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hb,b.ht,b.n0,b.p10,b.p15,b.p16,b.r0,b.r4,b.r6,b.sn,b.un,band.cap,band.cc,band.xx,fee,fine,fit65.area,fit65.high,gate.crossFour68,mn,rateG17]
  ·linarith only[b.dn,b.ha,b.hb,b.ht,b.n0,b.p11,b.p15,b.p16,b.p17,b.p9,b.sn,b.un,band.cap,band.cc,band.xx,fee,fine,fit65.area,fit65.high,gate.crossFour68,mn,mv.core.plain53.r0,rateG17]
 ·rw[max_eq_right cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.ht,b.n0,b.p11,b.p15,b.p8,b.r3,b.r4,b.sn,b.un,band.cap,band.cc,band.xx,cut,fee,fine,fit65.area,fit65.high,gate.crossFour68,mn,rateG17]
  ·linarith only[b.ha,b.hb,b.ht,b.n0,b.p11,b.p15,b.p8,b.r0,b.sn,b.un,band.cap,band.cc,band.xx,bound,cut,fee,fine,fit65.area,fit65.high,gate.crossFour68,mn,rateG17]

private theorem roomG256 {P:ℤ} (hp:256≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .g P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have hpq:(256:ℚ)≤P:=by exact_mod_cast hp
 have fine256:=band.fine256 hp
 have rateG7:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r18 hp⟩
 norm_num [Line53.total,Line53.offset] at rateG7
 have rateG8:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 hp⟩
 norm_num [Line53.total,Line53.offset] at rateG8
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw[max_eq_left cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hb,b.ht,b.n0,b.n1,b.n3,b.p11,b.p15,b.p16,b.r0,b.r4,b.r6,b.sn,b.un,band.cap,band.cc,fee,fine256,gate.crossFour68,mn,rateG8,hpq]
  ·linarith only[b.dn,b.ha,b.hb,b.ht,b.n0,b.n1,b.n3,b.p11,b.p15,b.p16,b.p17,b.p9,b.sn,b.un,band.cap,band.cc,fee,fine256,gate.crossFour68,mn,mv.core.plain53.r0,rateG8,hpq]
 ·rw[max_eq_right cut] at fee
  constructor
  ·linarith only[b.dn,b.ha,b.hm,b.ht,b.n0,b.n1,b.n3,b.p11,b.p15,b.p8,b.r3,b.sn,b.un,band.cap,band.cc,cut,fee,fine256,gate.crossFour68,mn,rateG7,hpq]
  ·linarith only[b.dn,b.ha,b.hm,b.ht,b.n0,b.n1,b.n3,b.p10,b.p11,b.p15,b.p8,b.sn,b.un,band.cap,band.cc,cut,fee,fine256,gate.crossFour68,mn,rateG7,hpq]

private theorem roomE32 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have pr1:=prices ⟨28788011155,18930558093,-31951037070,10621744958,8308796775,-7895739655,-10827504612,1268911596,2724471732,3897898953,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p2⟩⟩
 norm_num [Line53.total,Line53.offset] at pr1
 have pr5:=prices ⟨201320523,140648635,-145932044,65099940,44360373,-14895780,-63257000,10235403,17063686,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,SpanE32new69⟩⟩
 norm_num [Line53.total,Line53.offset] at pr5
 constructor
 ·linarith only[b.dn,b.ha,b.hz,b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.r0,b.r7,b.sn,b.tn,b.un,band.cap,band.cc,gate.crossFour68,mn,mv.core.plain53.r2,pr1,pr5]
 ·linarith only[b.ha,b.ht,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r0,b.r6,b.r7,b.sn,b.un,band.cap,band.cc,bound,gate.crossFour68,mn,mv.core.plain53.r2,pr1,pr5]

private theorem roomE64 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .even 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have pr3:=prices ⟨163218460,121595179,-191304931,54511082,41244251,-14156382,-55211897,4626426,14678461,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,SpanE64new69⟩⟩
 norm_num [Line53.total,Line53.offset] at pr3
 constructor
 ·linarith only[b.dn,b.ha,b.hz,b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.r0,b.r4,b.r7,b.sn,b.tn,b.un,band.cap,band.cc,fit65.volume,gate.crossFour68,mn,pr3]
 ·linarith only[b.dn,b.ha,b.ht,b.n0,b.n1,b.n3,b.p13,b.p16,b.p17,b.r0,b.r6,b.r7,b.sn,b.un,band.cap,band.cc,fit65.volume,gate.crossFour68,mn,mv.core.plain53.r2,pr3]

private theorem roomE128 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .even 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have pr23:=prices ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE128spread1x66⟩⟩
 norm_num [Line53.total,Line53.offset] at pr23
 have pr25:=prices ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE128spreadx67⟩⟩
 norm_num [Line53.total,Line53.offset] at pr25
 have pr5:=prices ⟨404315577830,315755069231,-303812053970,142075992713,106556994035,-35518996678,-142075986713,0,35518996678,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,payE128span⟩⟩
 norm_num [Line53.total,Line53.offset] at pr5
 constructor
 ·linarith only[b.dn,b.ha,b.hz,b.n0,b.n1,b.p13,b.p16,b.p17,b.r0,b.r4,b.r7,b.sn,b.tn,b.un,band.cap,band.cc,gate.crossFour68,mn,pr23,pr25,pr5]
 ·linarith only[b.dn,b.ha,b.ht,b.n1,b.p13,b.p16,b.p17,b.r0,b.r6,b.r7,b.sn,b.un,band.cap,band.cc,fit65.variation,fit65.volume,gate.cross15,gate.crossFour68,mn,mv.core.plain53.r2,pr5]

private theorem roomE256 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .even 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have pr35:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 (by decide)⟩⟩
 norm_num [Line53.total,Line53.offset] at pr35
 have pr8:=prices ⟨7133957697,5566291351,-5355747953,2519177770,1863849177,-642340097,-2506189075,0,629351603,120,0,200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x88y0r5⟩⟩
 norm_num [Line53.total,Line53.offset] at pr8
 constructor
 ·linarith only[b.dn,b.ha,b.hz,b.n0,b.n3,b.p13,b.p14,b.p16,b.p17,b.r0,b.r4,b.r7,b.sn,b.tn,b.un,band.cap,band.cc,gate.crossFour68,mn,pr35,pr8]
 ·linarith only[b.dn,b.ha,b.ht,b.n0,b.p13,b.p14,b.p16,b.p17,b.r0,b.r6,b.r7,b.sn,b.un,band.cap,band.cc,fit65.area,fit65.high,gate.crossFour68,mn,mv.core.plain53.r2,pr8]

private theorem roomE512 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .even 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have pr10:=prices ⟨404487143022,315840841210,-377297391341,142348376383,106352149241,-109509867761,-142035131730,0,35369747836,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,payE512span⟩⟩
 norm_num [Line53.total,Line53.offset] at pr10
 constructor
 ·linarith only[b.dn,b.ha,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r0,b.r4,b.r7,b.sn,b.tn,b.un,band.cap,band.cc,gate.crossFour68,mn,pr10]
 ·linarith only[b.ha,b.ht,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r0,b.r6,b.r7,b.sn,b.un,band.cap,band.cc,bound,gate.crossFour68,mn,mv.core.plain53.r2,pr10]

private theorem roomE1024 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .even 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have pr1:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 (by decide)⟩⟩
 norm_num [Line53.total,Line53.offset] at pr1
 have pr12:=prices ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x98⟩⟩
 norm_num [Line53.total,Line53.offset] at pr12
 have pr35:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 (by decide)⟩⟩
 norm_num [Line53.total,Line53.offset] at pr35
 have pr36:=prices ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,cashE1024x68p5721477724⟩⟩
 norm_num [Line53.total,Line53.offset] at pr36
 constructor
 ·linarith only[b.dn,b.ha,b.hz,b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.r0,b.r4,b.r7,b.sn,b.tn,b.un,band.cap,band.cc,gate.crossFour68,mn,pr12,pr35,pr36]
 ·linarith only[b.ha,b.ht,b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.r0,b.r6,b.r7,b.sn,b.un,band.cap,band.cc,bound,fit65.high,gate.crossFour68,mn,mv.core.plain53.r2,pr1,pr12]

private theorem roomE2048 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (w:Witness53 .even 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 simp only [Fee53] at fee
 have pr1:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 (by decide)⟩⟩
 norm_num [Line53.total,Line53.offset] at pr1
 have pr13:=prices ⟨14215442,11107347,-10684302,5000429,3754182,-6279375,-4982801,0,1225929,2000,0,6000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,SpanE2048new69 (by decide)⟩⟩
 norm_num [Line53.total,Line53.offset] at pr13
 have pr31:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread1x66 (by decide)⟩⟩
 norm_num [Line53.total,Line53.offset] at pr31
 have pr37:=prices ⟨10897593541,10688242529,-9743450159,3496721552,4697488593,-8194209745,-4877720829,172668659,1562201826,120,139567346,200,668662,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pay71PriceProofE6463x233p0r15 (by decide)⟩⟩
 norm_num [Line53.total,Line53.offset] at pr37
 constructor
 ·linarith only[b.dn,b.ha,b.ht,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r0,b.r4,b.r7,b.sn,b.un,band.cap,band.cc,gate.crossFour68,mn,pr13,pr31,pr37]
 ·linarith only[b.dn,b.ha,b.ht,b.n0,b.n1,b.p13,b.p14,b.p16,b.p17,b.r0,b.r6,b.r7,b.sn,b.un,band.cap,band.cc,fit65.high,gate.crossFour68,mn,mv.core.plain53.r2,pr1,pr13]

theorem spendRoom72 {x:ℕ→ℚ} {z ee db dt du ix sl back τ:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z)
 (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (pr:StrongExtraGrid72 x z db (2*dt+du) back dt τ):
 Clearance72 (x 4) db dt ix:=by
 have b:=mv.base53
 have short:=Clearance72.ofSpan b.dn b.tn b.ixn b.n0
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  exact short (spanF16 gate fit65 b bound ri le band fee prices band.cap)
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  exact short (passP367 gate fit65 b bound ri le band fee prices band.cap).span
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,gg,w,fw⟩⟩|⟨ri,le,h16|⟨P,lev,_,w,extra⟩⟩
 ·exact short (priceEarly65 gate fit65 mv bound early).span
 ·cases m with
  | a =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact roomA32 gate fit65 mv bound w
   ·exact roomA64 hp gate fit65 mv bound w
  | f =>
   have split:P=32∨P=64∨128≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|hp
   ·exact roomF32 gate fit65 mv bound w
   ·exact roomF64 gate fit65 mv bound w
   ·exact roomF128 hp gate fit65 mv bound w
  | p =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact roomP32 gate fit65 mv bound w
   ·exact roomP64 hp gate fit65 mv bound w
  | g =>
   have split:P=32∨P=64∨P=128∨256≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|rfl|hp
   ·exact roomG32 gate fit65 mv bound w
   ·exact roomG64 gate fit65 mv bound w
   ·exact roomG128 gate fit65 mv bound w
   ·exact roomG256 hp gate fit65 mv bound w
  | even => exact (ne rfl).elim
 ·exact short (spanE16 gate fit65 mv bound ri le h16)
 have split:P=32∨P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
 rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact roomE32 gate fit65 mv bound w
 ·exact roomE64 gate fit65 mv bound w
 ·exact roomE128 gate fit65 mv bound w
 ·exact roomE256 gate fit65 mv bound w
 ·exact roomE512 gate fit65 mv bound w
 ·exact roomE1024 gate fit65 mv bound w
 ·exact roomE2048 gate fit65 mv bound w

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R BetaKernel.Table

theorem moveRoom72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (pay:MoveBill69 x z db (2*dt+du) dt cash) (paid:cash≤back) :
 Clearance72 (x 4) db dt ix:=by
 apply Clearance72.ofSpan mv.dn mv.tn (mv.sn.trans mv.si) mv.core.row.1
 rcases pay with h|h|h
 ·exact (LLPrice69Core gate fit mv bound h.old paid).span
 ·exact ratioSpan72 gate fit mv bound h paid
 exact (edgePrice70Core gate fit mv bound h.old).span

end ProximityPrize.SubmissionBinaryLower.T60
