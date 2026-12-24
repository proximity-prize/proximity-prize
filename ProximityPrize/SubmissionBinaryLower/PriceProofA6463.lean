import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteA64y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeA64y60 {P:ℤ} (hp:64≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276920000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
  constructor
  ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p17,b.cor,b.op3,b.op1,b.tn,b.un,b.sn,b.ht,b.ha,b.hb,pp,mn,band.cc,p1,fee]
  ·linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.cor,b.op3,b.op1,b.dn,b.tn,b.un,pp,mn,band.cc,p1,fee]
  ·intro db0 dt0 du0 ix0
   linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,band.xx,p2,p3,low,new0,fee]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.cor,b.op1,b.tn,b.sn,b.ha,b.r0,b.r4,b.r6,u0,pp,mn,band.cap,band.cc,band.xx,p2,p3,new0,jn,lm,gn,failure,fee]
  ·linarith only[b.p10,b.p15,b.p16,b.p17,b.cor,b.op1,b.bn,b.tn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,pp,mn,band.cap,band.cc,p2,low,jt,ln,lm,gn,failure,fee]
  ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.cor,b.op1,b.bn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,pp,mn,band.cap,band.cc,p2,jt,jo,ln,lm,gn,failure,fee]
