import ProximityPrize.SubmissionBinaryLower.MoveDebitE32w000063
import ProximityPrize.SubmissionBinaryLower.MoveDebitE32w105x63
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeE32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
  have mn:=band.mn
  norm_num at mn
  have p1:=prices ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p1⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨28788011155,18930558093,-31951037070,10621744958,8308796775,-7895739655,-10827504612,1268911596,2724471732,3897898953,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p2⟩⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨13440243269,9279136093,-23096053620,6222109502,5325922668,-2766965455,-6699838619,485304092,1851649309,5992779035,36803891,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p3⟩⟩
  norm_num[Line53.total,Line53.offset] at p3
  have p4:=prices ⟨56024,38811,-55071,21518,24385,-31137,-27847,185,9791,64197,1000,6226,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y62⟩⟩
  norm_num[Line53.total,Line53.offset] at p4
  have debitE32w0000:=prices ⟨223659639142,181978152313,-144870124923,70818048087,44706709942,-25688128586,-66662200663,0,17799643945,9461715938,182255226,23040858908,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,debitE32w0000⟩⟩
  norm_num[Line53.total,Line53.offset] at debitE32w0000
  have debitE32w105x:=prices ⟨3032392071555,535220583755,-4999999999980,1478671168409,1243470055213,-2567015799293,-1553720901706,155125423228,284993856215,0,17394935519,30,104776357104,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,debitE32w105x⟩⟩
  norm_num[Line53.total,Line53.offset] at debitE32w105x
  simp only[Fee53] at fee
  constructor
  · linarith only[mn,endcross,b.r7,b.r6,b.p17,b.un,b.dn,b.ha,b.n0,b.n1,b.sn,b.ht,b.n3,p2,band.cap,band.cc,b.r0,b.p16,b.p13,still.r2,b.p14]
  · linarith only[b.n3,b.p17,p2,b.tn,b.sn,mn,b.dn,ri,b.un,b.r6,b.si,short41b,b.op1,b.p13,band.cc,band.cap,b.p14,b.p11,still.r2,b.p9,b.p16]
  · intro db0 dt0 du0 ix0
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.r6,crs3,mn,b.p9,b.p16,b.p11,b.p17,p3,ix0,still.r3,b.p13,debitE32w0000,ri,band.cc,du0,i2,dt0,band.cap,b.n1,db0,p4]
    · linarith only[band.cc,ix0,i2,debitE32w0000,i0,du0,mn,p4,p3,b.p16,b.n1,b.r6,b.p9,ri,b.p11,crs3,b.p17,dt0,b.p13,db0,still.r3]
    · linarith only[p3,b.r6,b.op1,still.r2,ix0,band.cc,debitE32w0000,mn,p4,du0,b.n1,b.p17,b.p16,b.p9,dt0,db0,ri,b.p13,i2,i0,b.p11]
    · linarith only[p4,band.cc,i3,b.r6,b.n1,b.p17,b.p9,dt0,mn,b.p11,i2,du0,b.p16,b.op1,ix0,debitE32w0000,still.r2,ri,db0,p3,b.p13]
    · linarith only[du0,mn,p4,b.p17,dt0,b.p16,debitE32w0000,b.n1,i2,p3,b.p9,i0,ix0,band.cc,b.op1,b.r6,db0,b.p13,still.r2,b.p11,p2]
    · linarith only[p2,i0,du0,b.p13,dt0,ix0,b.p17,band.cc,still.r3,b.n1,b.p9,b.n3,mn,b.r6,db0,band.cap,b.op1,b.p16,b.p11,p1,short41b]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[debitE32w0000,jn,b.un,p3,b.p9,band.cc,b.dn,b.p16,b.n1,gn,band.cap,roof,b.p13,failure,b.p11,b.ha,crs3,b.sn,p4,b.p10,i2,mn,b.p8,ln,b.n0,b.p15]
      · linarith only[crs3,b.p17,b.un,p4,mn,jn,i2,gn,band.cc,ln,failure,roof,still.r0,b.p9,b.p13,b.dn,p3,b.n0,b.n1,debitE32w0000,i0,b.r0,b.p16,b.r6]
      · linarith only[b.n0,b.p8,b.hm,gn,b.p10,roof,b.p13,p3,b.un,i0,ln,debitE32w0000,b.p11,crs3,p4,band.cc,mn,i2,b.dn,b.sn,b.p9,b.n1,jn,failure,b.p16,b.p15]
      · linarith only[b.un,b.tn,crs3,b.p16,jn,i3,gn,still.r2,band.cc,failure,debitE32w0000,mn,b.dn,b.r6,b.r7,b.n3,b.p11,i2,b.p13,p4,b.n0,ln,b.p9,b.n1]
      · linarith only[i0,b.p9,band.cc,b.p16,p3,b.n0,failure,jn,b.r6,b.dn,b.n1,ln,b.p11,b.ixn,b.p13,gn,mn,roof,b.p17,debitE32w0000,p4,crs3,i2,b.un]
      · linarith only[b.p9,p1,jn,failure,b.tn,b.un,gn,debitE32w105x,b.r0,b.p13,short41b,i0,b.dn,b.n3,b.bn,b.p16,still.r0,b.op1,band.cc,b.p17,mn,roof,b.p8]
    unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[gn,b.r0,still.r0,b.p17,b.r1,b.p16,b.n0,i2,b.un,band.cap,b.n1,p4,b.p9,band.cc,jn,p3,failure,still.r3,debitE32w0000,b.dn,mn,b.p13,crs3,ln,a0]
    · linarith only[failure,p4,b.un,still.r3,b.n0,band.cc,i0,b.p16,still.r0,i2,crs3,a0,b.dn,b.n1,ln,b.r0,gn,p3,mn,b.p13,b.p17,b.r1,debitE32w0000,b.p9,jn]
    · linarith only[still.r0,b.sn,b.p16,failure,i2,p4,jn,gn,b.p12,b.un,a0,band.cc,p3,ln,b.ha,b.p13,i0,still.r2,debitE32w0000,b.dn,b.n0,crs3,b.r6,mn,b.n1,b.p11]
    · linarith only[gn,b.dn,b.sn,b.p12,mn,crs3,i2,p4,jn,still.r0,b.un,b.p16,still.r2,failure,b.p13,b.r6,a0,p3,b.n0,ln,b.n1,band.cc,b.ha,i3,debitE32w0000,b.p11]
    · linarith only[b.p12,b.un,jn,band.cc,b.p16,b.r6,still.r0,i0,p4,crs3,b.ha,a0,debitE32w0000,b.dn,i2,mn,b.p13,b.n0,failure,b.sn,b.n1,still.r2,ln,p3,gn,b.p11]
    · linarith only[p1,b.op1,b.p17,jn,b.tn,b.bn,b.p16,i0,debitE32w105x,failure,b.r0,b.p13,b.dn,mn,band.cc,b.un,short41b,a2,gn,b.p9,b.n3,b.r6,b.p11]
  · linarith only[b.r7,band.cap,p4,b.r6,jt,lm,b.dn,gn,p3,b.p16,debitE32w105x,b.sn,b.un,b.r0,b.op1,low,b.ha,band.cc,failure,still.r2,b.p17,b.n0,mn,b.ht,b.p13]
  · linarith only[jo,b.r7,p3,b.r6,still.r2,b.p13,b.ht,band.cap,b.bn,b.p17,gn,b.r0,b.dn,endcross,lm,b.n0,jt,b.ha,b.sn,band.cc,mn,b.un,p2,failure,b.p16]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
