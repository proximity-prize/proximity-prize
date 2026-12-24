import ProximityPrize.SubmissionBinaryLower.MoveDebitA32w003x63
import ProximityPrize.SubmissionBinaryLower.MoveDebitA32wide0463
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceSiteA32y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeA32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨2018191917,1934626650,-1816604943,584904344,915724810,-840826601,-11415853,0,576256843,178978884,27284163,350017071,-869620022,276605405,44528483,0,46100548⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨2028387084,1931226457,-1813388234,614096333,883885820,-1104568521,-47945747,0,483473187,168663601,27236035,324832434,-821935175,236055725,45493086,16610315,39342268⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨1991208300,1352062800,-1824021700,587310200,919761900,-1106455900,-51866600,0,517420400,2613526000,29600000,157659500,-878363050,248362800,64365900,0,41393300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y61⟩
  norm_num[Line53.total,Line53.offset] at p3
  have q0:=prices ⟨260860,268934,-331631,150000,124841,-201037,-50123,2,29644,62742,670,26657,-104400,21304,8119,10130,2769⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32a62p0⟩
  norm_num[Line53.total,Line53.offset] at q0
  have q1:=prices ⟨447907,445948,-418821,150000,196067,-233422,-19513,1,91557,6,6296,69069,-180428,45813,10775,7651,7626⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32a62p1⟩
  norm_num[Line53.total,Line53.offset] at q1
  have debitA32w003x:=prices ⟨51717987832,51717987832,-53897180859,22320652451,22203251524,-44523902873,-4627939109,0,14101301895,37329820517,0,22261951477,-21044622938,6775668924,1004350172,29350052,1129278154⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitA32w003x⟩
  norm_num[Line53.total,Line53.offset] at debitA32w003x
  have debitA32wide04:=prices ⟨756402160161,756402160161,-707928868797,229660477246,355242486014,-584902962158,-35812849681,0,203470738873,700275494458,11033527989,90691095519,-314428264554,98222981928,15476992282,2320946942,16370496988⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitA32wide04⟩
  norm_num[Line53.total,Line53.offset] at debitA32wide04
  simp only[Fee53] at fee
  constructor
  · linarith only[b.si,b.n3,b.ht,b.ha,b.sn,b.dn,b.n1,b.p17,b.cor,b.un,b.p10,b.p15,b.n0,b.hm,endcross,mn,band.cc,p2,fee]
  · linarith only[b.si,b.op1,b.sn,b.n3,fee,b.p11,b.p8,b.p9,b.un,short41b,b.tn,b.r6,b.p16,mn,b.dn,b.n1,p2,band.cc,b.p15,b.p10,b.cor]
  · intro db0 dt0 du0 ix0
    linarith only[band.cap,short41b,mn,b.p16,b.op1,b.n3,b.p9,b.p10,band.xx,b.p15,b.p8,b.p11,p2,p0,band.cc,b.r6,p3,q1,fee,db0,dt0,du0,ix0]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.sn,b.tn,b.p9,b.p8,b.n3,b.p15,b.p17,ri,b.ha,b.p14,b.n0,b.n1,b.p10,b.p11,u0,mn,band.cc,p3,fee,jn,lm,gn,failure,i2]
    · linarith only[band.cc,band.xx,u0,p1,b.p9,b.p11,mn,b.dn,jn,i2,b.p15,failure,p3,fee,b.p8,ri,b.sn,b.p17,b.tn,gn,b.ha,b.n3,b.n0,b.p10,b.n1]
    · linarith only[b.p8,i3,b.p10,i2,fee,jn,b.hz,failure,b.n1,b.p9,b.p17,b.op1,b.n3,b.dn,debitA32wide04,band.xx,b.tn,debitA32w003x,band.cc,p3,b.p15,b.un,b.p11,ln,b.ixn]
    · linarith only[i2,failure,q0,b.n0,b.tn,b.p9,debitA32wide04,crs3,b.n1,b.dn,band.xx,u0,band.cc,b.ha,b.n3,b.p11,gn,b.p10,b.sn,b.p17,mn,b.p8,fee,i0,b.p15,jn]
    · linarith only[i0,band.xx,b.n3,b.p10,fee,b.p9,b.tn,failure,crs3,jn,b.p15,p2,gn,mn,b.p17,debitA32wide04,i2,b.p8,b.dn,b.sn,b.p11,b.ha,u0,b.n0,b.n1,band.cc]
    · rcases band.long32 rfl with lowtail|high|mass
      · linarith only[i0,lowtail]
      · linarith only[b.p10,band.cc,high,failure,band.xx,lm,b.hb,u0,jn,b.hm,gn,fee,b.p16,b.p15,b.p9,mn,band.cap,b.dn,b.n1,b.p11,q1,b.n0,b.r6,endcross,p2,b.sn,b.ht]
      · linarith only[b.tn,b.n3,b.p15,band.cc,jn,b.p8,b.p11,b.n0,band.xx,low,b.ha,i0,failure,b.p9,b.dn,debitA32wide04,mn,ri,gn,mass,u0,b.p17,b.sn,fee,b.p10]
  · linarith only[b.un,b.bn,b.n0,p2,fee,mn,q1,b.p16,b.p10,band.cap,b.sn,jt,b.p9,b.hb,b.dn,band.cc,b.p15,short41b,band.xx,b.r0,b.n3,b.r6,b.op1,failure,lm,b.r4,gn]
  · linarith only[jo,b.r6,band.xx,b.p9,b.sn,short41b,fee,b.ha,failure,b.ht,b.r4,band.cap,b.r0,jt,b.un,p2,q1,endcross,b.hb,band.cc,gn,b.p15,lm,b.p16,b.bn,mn,b.n0]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
