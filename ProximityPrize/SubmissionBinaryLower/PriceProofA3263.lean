import ProximityPrize.SubmissionBinaryLower.PointA3263
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteA32y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeA32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276920000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p0:=prices ⟨2018191917,1934626650,-1816604943,584904344,915724810,-840826601,-11415853,0,576256843,178978884,27284163,350017071,-869620022,276605405,44528483,0,46100548⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p2:=prices ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨1991208300,1352062800,-1824021700,587310200,919761900,-1106455900,-51866600,0,517420400,2613526000,29600000,157659500,-878363050,248362800,64365900,0,41393300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y61⟩
  norm_num[Line53.total,Line53.offset] at p3
  have q0:=prices ⟨260860,268934,-331631,150000,124841,-201037,-50123,2,29644,62742,670,26657,-104400,21304,8119,10130,2769⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32a62p0⟩
  norm_num[Line53.total,Line53.offset] at q0
  have q1:=prices ⟨447907,445948,-418821,150000,196067,-233422,-19513,1,91557,6,6296,69069,-180428,45813,10775,7651,7626⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32a62p1⟩
  norm_num[Line53.total,Line53.offset] at q1
  have new0:=prices ⟨18063129,17676744,-16603074,5470941,8247645,-13717986,-417908,0,5252646,16248754,249583,2733663,-7827037,2521266,380993,0,420208⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointA32_0_63⟩
  norm_num[Line53.total,Line53.offset] at new0
  have new1:=prices ⟨17773454,17773354,-16694470,6571981,7221814,-13793195,-1339487,0,2406226,50,250950,1504247,-6471978,1283510,414185,535521,213915⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointA32_1_63⟩
  norm_num[Line53.total,Line53.offset] at new1
  constructor
  ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p15,b.p16,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r6,mn,band.cc,p2,fee]
  ·linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.cor,b.op1,b.dn,b.tn,b.un,mn,band.cc,p2,fee]
  ·intro db0 dt0 du0 ix0
   linarith only[b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,mn,band.cap,band.cc,band.xx,p0,p2,p3,q1,fee]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
   ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.p17,b.tn,b.sn,b.hb,b.ixn,b.r4,u0,mn,band.cc,band.xx,p2,p3,q0,crs3,jn,lm,gn,failure,fee,i2]
   ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.tn,b.r0,b.r4,b.r6,u0,mn,band.cc,p2,p3,new0,jn,ln,lm,gn,failure,fee,i0,i2]
   ·linarith only[b.n1,b.p9,b.p15,b.p16,b.op1,b.tn,b.un,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,mn,band.cc,p2,new0,jn,lm,gn,failure,fee,i0,i2]
   ·linarith only[b.n1,b.p8,b.p15,b.p16,b.op1,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.r0,b.r6,u0,mn,band.cc,p2,new0,jn,jt,lm,gn,failure,fee,i0,i2]
   ·linarith only[b.n1,b.p9,b.p15,b.p17,b.op1,b.tn,b.un,b.sn,b.ht,b.hb,b.ixn,b.r4,u0,mn,band.cc,p2,new0,jn,lm,gn,failure,fee,i0,i2]
   ·linarith only[b.n1,b.p8,b.p9,b.p11,b.p15,b.p17,b.op1,b.tn,b.un,b.sn,b.ht,b.hb,b.r4,u0,mn,band.cap,band.cc,band.xx,p2,new1,jn,lm,gn,failure,fee,i0]
  ·linarith only[b.n3,b.p8,b.p11,b.p15,b.p17,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,mn,band.cap,band.cc,band.xx,p2,new1,jt,ln,lm,gn,failure,fee]
  ·linarith only[b.p8,b.p15,b.p17,b.op1,b.bn,b.tn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,mn,band.cap,band.cc,band.xx,p2,new1,jt,jo,ln,lm,gn,failure,fee]
