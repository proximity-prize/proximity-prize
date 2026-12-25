import ProximityPrize.SubmissionBinaryLower.StableGuard63
import ProximityPrize.SubmissionBinaryLower.LampE32
import ProximityPrize.SubmissionBinaryLower.PointE3263
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeE32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (low:x 4+x 5≤18600) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<277833000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have p1:=prices ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p1⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨28788011155,18930558093,-31951037070,10621744958,8308796775,-7895739655,-10827504612,1268911596,2724471732,3897898953,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p2⟩⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨13440243269,9279136093,-23096053620,6222109502,5325922668,-2766965455,-6699838619,485304092,1851649309,5992779035,36803891,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p3⟩⟩
  norm_num[Line53.total,Line53.offset] at p3
  have p4:=prices ⟨56024,38811,-55071,21518,24385,-31137,-27847,185,9791,64197,1000,6226,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y62⟩⟩
  norm_num[Line53.total,Line53.offset] at p4
  have new1:=prices ⟨41025628,27133404,-25351288,11971899,9040154,-17053345,-12381862,681502,3752272,17435222,238121,7215172,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pointE32_1_63⟩⟩
  norm_num[Line53.total,Line53.offset] at new1
  have lamp:=prices ⟨22130505,17723544,-16681560,7058490,6710727,4256165,-8235764,93556,2702912,50,236694,1225945,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,pointE32_cash64⟩⟩
  norm_num[Line53.total,Line53.offset] at lamp
  constructor
  ·linarith only[b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r6,b.r7,mn,band.cap,band.cc,p2]
  ·linarith only[b.hz,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,ri,mn,band.cap,band.cc,p2]
  ·intro db0 dt0 du0 ix0
   rcases band.layer32 rfl with layer|layer|layer
   ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n1,b.p8,b.p9,b.p11,b.p13,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,ri,mn,band.cap,band.cc,p3,p4,crs3,lamp,layer,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,ri,mn,band.cap,band.cc,p3,p4,crs3,lamp,layer,a0,a1,a2]
   ·linarith only[b.hz,b.n1,b.p9,b.p11,b.p13,b.p16,b.s,b.cor,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,b.r7,mn,band.cap,band.cc,p1,p2,layer]
   ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,ri,mn,band.cc,p2,p4,new1,layer,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n1,b.n3,b.p9,b.p11,b.p12,b.p13,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,ri,mn,band.cc,p2,p4,new1,layer,a0,a1,a2]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  ·rcases band.layer32 rfl with layer|layer|layer
   ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.hb,b.r4,mn,band.cap,band.cc,p3,crs3,lamp,jn,ln,gn,failure,layer,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n0,b.n1,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,mn,band.cap,band.cc,p3,crs3,lamp,jn,ln,gn,failure,layer,a2]
   ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.s,b.op1,b.dn,b.un,b.ht,b.r0,b.r6,b.r7,mn,band.cc,p1,jn,lm,gn,failure,layer]
   ·rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p13,b.p16,b.dn,b.un,b.ixn,b.r0,b.r6,ri,mn,band.cc,p3,p4,crs3,new1,jn,ln,gn,failure,layer,roof]
    ·unfold terminalSmall.Predicate33 at a0
     unfold terminalSmall.Predicate35 at a1
     linarith only[b.n0,b.n1,b.p9,b.p13,b.p16,b.p17,b.dn,b.un,b.ixn,b.r0,ri,mn,band.cc,p3,p4,crs3,new1,jn,ln,gn,failure,layer,a0,a1,a2]
  ·rcases band.layer32 rfl with layer|layer|layer
   ·linarith only[b.n3,b.p11,b.p13,b.p16,b.s,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,mn,band.cap,band.cc,p3,jt,ln,lm,gn,failure,layer]
   ·linarith only[b.p11,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,mn,band.cap,band.cc,p1,p2,low,jt,ln,lm,gn,failure,layer]
   ·linarith only[b.n3,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,mn,band.cc,p2,p3,p4,low,jt,ln,lm,gn,failure,layer]
  ·linarith only[b.bn,band.cap,b.ha,gate.short41b,b.r7,jo,p2,jt,b.n0,b.hm,b.sn,b.op1,failure,b.p11,b.p16,gn,mn,band.cc,b.p17,p3,b.dn,b.p13,lm,b.r0,b.un]
