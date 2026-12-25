import ProximityPrize.SubmissionBinaryLower.SharpF32r44
import ProximityPrize.SubmissionBinaryLower.SharpF32r46
import ProximityPrize.SubmissionBinaryLower.PointF3263
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteF32y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeF32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<277833000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p2:=prices ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF32y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have q0:=prices ⟨589401,565942,-545412,150000,301035,-331231,-51152,4,93878,140533,8217,116683,-212458,12,13599,530,5216⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF32a62p0⟩
  norm_num[Line53.total,Line53.offset] at q0
  have new0:=prices ⟨18540540,17517523,-16452444,4584629,9010005,-13594034,-1700649,0,2473057,50,247329,2894909,-6022633,0,384569,94624,140018⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF32_0_63⟩
  norm_num[Line53.total,Line53.offset] at new0
  have new1:=prices ⟨17662273,17810434,-16729549,4841073,8981588,-13822061,-1702505,0,2884682,21100895,251475,2104480,-6676885,0,467304,0,160257⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointF32_1_63⟩
  norm_num[Line53.total,Line53.offset] at new1
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p11,b.p14,b.p15,b.p17,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,band.cap,band.cc,p2,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.hb,b.r4,mn,band.cap,band.cc,p2,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.cor,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,p2,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,band.cap,band.cc,p2,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have row65:=prices ⟨100000060,100000060,-97777867,25999357,53848218,-34556887,-8703086,4,16877386,-398633,1451723,1200000090,-37975566,10,2461674,0,937632⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpF32r44⟩
    norm_num[Line53.total,Line53.offset] at row65
    linarith only[b.n0,b.p11,row65,q0,b.n1,b.p9,b.n3,b.p17,mn,b.dn,dt0,b.p15,b.p10,band.cc,b.bn,band.xx,b.p8,b.un,b.s,crs3,fee]
   ·rw[max_eq_right cut] at fee
    have row65:=prices ⟨100000060,100000060,-97777867,25999357,53848218,-34556887,-8703086,4,16877386,-398633,1451723,1200000090,-37975566,10,2461674,0,937632⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpF32r46⟩
    norm_num[Line53.total,Line53.offset] at row65
    linarith only[new0,b.s,fee,b.p15,b.dn,b.bn,b.n0,q0,crs3,b.p10,dt0,b.p8,row65,b.n1,b.un,band.xx,b.p11,cut,mn,band.cc,b.p9]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,mn,band.cap,band.cc,p2,new1,jn,lm,gn,failure,fee,layer]
    ·linarith only[b.n1,b.p9,b.p15,b.p16,b.op1,b.tn,b.un,b.sn,b.ht,b.hb,b.ixn,b.r0,b.r4,b.r6,u0,mn,band.cap,band.cc,band.xx,p2,new0,jn,lm,gn,failure,fee,layer]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,u0,mn,band.cc,band.xx,p2,new0,new1,jn,lm,gn,failure,fee,layer]
   ·rw[max_eq_right cut] at fee
    rcases band.layer32 rfl with layer|layer|layer
    ·linarith only[b.n1,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,mn,band.cap,band.cc,p2,new1,jn,lm,gn,failure,fee,cut,layer]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hm,b.r4,u0,mn,band.cap,band.cc,band.xx,p2,new0,jn,lm,gn,failure,fee,cut,layer]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.ht,b.ixn,b.r4,u0,mn,band.cc,band.xx,p2,new0,new1,jn,jt,lm,gn,failure,fee,cut,layer]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p14,b.p15,b.p16,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,band.cap,band.cc,band.xx,p2,low,new0,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p9,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r4,mn,band.cap,band.cc,p2,low,new1,jt,ln,lm,gn,failure,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.p10,b.p14,b.p15,b.p16,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r4,b.r6,band.cap,band.cc,band.xx,p2,new0,jt,jo,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,mn,band.cap,band.cc,p2,new1,jt,jo,ln,lm,gn,failure,fee,cut]
