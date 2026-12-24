import ProximityPrize.SubmissionBinaryLower.FreshA6464
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteA64y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeA64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<277380000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p2 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨1684235600,1925738800,-1808694200,559830500,934628800,-805080000,0,0,558256100,0,27939306,182850500,-878285317,270492500,44542068,10535200,44568096⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y61 hp⟩
  norm_num[Line53.total,Line53.offset] at p3
  have new0:=prices ⟨1854763867,1751466007,-1645016283,509656009,849557105,-726790410,0,0,502011540,50,24728868,349475005,-799087488,243344373,40247795,9911825,40557392⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointA64_0_63 hp⟩
  norm_num[Line53.total,Line53.offset] at new0
  have fresh0:=prices ⟨150000450,148511328,-149999900,68406235,56042090,-124447726,-20755365,1500000,13373600,50,652645,3549490,-49375322,14958004,3488550,5381365,1285139⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_0_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh0
  have fresh1:=prices ⟨18533909,17519734,-16454536,5119912,8476445,-13595756,0,0,5459152,9861370,247361,3472599,-8027680,2623074,359132,11189,437176⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_1_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh1
  have fresh2:=prices ⟨18568269,17508275,-16443695,5063789,8523645,-7329507,0,0,5088514,3612093,247198,3526531,-8030294,2462300,406732,82571,410380⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshA64_2_64 hp⟩
  norm_num[Line53.total,Line53.offset] at fresh2
  constructor
  ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p17,b.cor,b.op3,b.op1,b.tn,b.un,b.sn,b.ht,b.ha,b.hb,pp,mn,band.cc,p1,fee]
  ·linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.s,b.op3,b.op1,b.dn,b.tn,b.un,pp,mn,band.cc,p1,fee]
  ·intro db0 dt0 du0 ix0
   linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,band.xx,p2,p3,low,new0,fresh2,fee]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·have levels:P=64∨P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=64:=by exact_mod_cast heq
    rcases band.layer64 heq with layer|layer|layer
    ·linarith only[b.n1,b.p10,b.p15,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r4,u0,pp,mn,band.cap,band.cc,band.xx,p2,fresh2,jn,jt,lm,gn,failure,fee,layer]
    ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r4,b.r6,u0,low,crs3,ri,le,pp,mn,band.cc,band.xx,band.mn,band.cap,p1,p2,p3,new0,fresh0,fresh1,fresh2,jn,jt,jo,ln,lm,gn,gm,failure,fee,hpp,layer]
    ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.tn,b.un,b.sn,b.ht,b.ha,b.r4,b.r6,u0,pp,mn,band.cc,band.xx,p2,fresh1,fresh2,jn,lm,gn,failure,fee,layer]
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    rcases band.p128 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·linarith only[b.n1,b.p9,b.p10,b.p14,b.p15,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,u0,band.cap,p2,fresh2,jn,lm,gn,failure,fee,hpp,i0,i3,i4]
    ·linarith only[b.n1,b.p9,b.p10,b.p14,b.p15,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,u0,band.xx,p2,fresh2,jn,lm,gn,failure,fee,hpp,i0,i1,i3]
    ·linarith only[b.n1,b.p8,b.p9,b.p15,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.ixn,b.r0,u0,band.cc,band.xx,band.mn,p2,fresh2,jn,lm,gn,failure,fee,hpp,i0,i1]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,fresh1,fresh2,jn,lm,gn,failure,fee,hpp,i2]
    ·linarith only[b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.r0,b.r6,u0,band.cc,band.xx,p2,fresh1,jn,lm,gn,failure,fee,hpp,i0,i2]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,fresh1,jn,lm,gn,failure,fee,hpp,fine,i0]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·linarith only[b.n1,b.p9,b.p10,b.p14,b.p15,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,u0,p2,fresh2,jn,lm,gn,failure,fee,hpp,i0,i1,i3,i4]
    ·linarith only[b.n1,b.p9,b.p10,b.p14,b.p15,b.p17,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,u0,band.xx,p2,fresh1,jn,lm,gn,failure,fee,hpp,i0,i1,i3]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.r0,b.r4,b.r6,u0,band.cc,band.xx,band.mn,p2,fresh1,jn,lm,gn,failure,fee,hpp,i0,i1]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,fresh1,jn,lm,gn,failure,fee,hpp,i0,i2]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,fresh1,jn,lm,gn,failure,fee,hpp,i0,i2]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,fresh1,jn,lm,gn,failure,fee,hpp,i0,i2]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.bn,b.tn,b.sn,b.ht,b.ha,b.hm,b.r0,b.r6,u0,band.cc,band.xx,band.mn,p2,fresh1,jn,lm,gn,failure,fee,hpp,fine,i0]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    linarith only[b.n1,b.p9,b.p10,b.p15,b.p17,b.op1,b.bn,b.tn,b.sn,b.ht,b.ha,b.hm,u0,band.cc,band.xx,band.mn,p2,fresh1,fresh2,jn,lm,gn,failure,fee,hpp,fine]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    linarith only[b.n1,b.p9,b.p10,b.p15,b.p17,b.op1,b.bn,b.tn,b.sn,b.ht,b.ha,b.hm,u0,band.cc,band.xx,band.mn,p2,fresh1,fresh2,jn,lm,gn,failure,fee,hpp,fine]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    linarith only[b.n1,b.p9,b.p10,b.p15,b.p17,b.op1,b.bn,b.tn,b.sn,b.ht,b.ha,b.hm,u0,band.cc,band.xx,band.mn,p2,fresh1,fresh2,jn,lm,gn,failure,fee,hpp,fine]
  ·linarith only[b.p9,b.p15,b.p16,b.op1,b.bn,b.tn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r4,b.r6,pp,mn,band.cap,band.cc,band.xx,p2,low,fresh0,jt,ln,lm,gn,failure,fee]
  ·linarith only[b.n1,b.p15,b.p16,b.op1,b.bn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,pp,mn,band.cap,band.cc,band.xx,p2,fresh0,jt,jo,ln,lm,gn,failure,fee]
