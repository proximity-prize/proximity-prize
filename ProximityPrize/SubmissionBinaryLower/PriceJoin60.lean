import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteF32y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteP64y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteG128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteG256y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF64y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteA32y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteE64y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteA64y60
import ProximityPrize.SubmissionBinaryLower.PriceCaseG32y60
import ProximityPrize.SubmissionBinaryLower.PriceCaseG64y60
import ProximityPrize.SubmissionBinaryLower.PriceCaseP32y60
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60














set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
section
theorem activeF32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨1973685818,1949469895,-1830647198,477497844,1034686561,-989114738,-191515386,0,273669976,1803859656,27494258,280160328,-719638152,81075117,65880912,0,15203888⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF32y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨2029634017,1930810592,-1812994811,486604894,1011053514,-1363647747,-176619816,0,309870406,308141973,27230149,325179979,-687156551,2120,42400405,288621,17223040⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF32y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨12044541781,7950727979,-23277198969,5035204393,6675265067,-7004502759,-2195712229,0,1790188599,3171521661,0,746595080,-4438470620,2120,363706269,0,99454923⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF32y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have q0:=prices ⟨589401,565942,-545412,150000,301035,-331231,-51152,4,93878,140533,8217,116683,-212458,12,13599,530,5216⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF32a62p0⟩
  norm_num[Line53.total,Line53.offset] at q0
  have q1:=prices ⟨67943352,66191940,-52952906,15138589,32999513,-38800935,-5081515,0,9913273,0,1000000,11759022,-22682806,0,1404569,118982,561235⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF32a62p1⟩
  norm_num[Line53.total,Line53.offset] at q1
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[band.cc,b.n3,b.p16,b.r7,b.n1,b.sn,b.op1,band.zn,b.un,b.n0,b.r0,b.p9,b.r4,fee,b.dn,band.cap,b.ha,b.ht,b.cor,b.p10,b.p15,b.p13,p2]
    rw[max_eq_right cut] at fee
    linarith only[b.dn,b.op1,b.ht,b.r0,band.cap,band.cc,b.n1,b.r4,b.ha,b.p16,mn,band.zn,b.p9,b.p10,b.p15,fee,b.r7,p2,b.n3,b.sn,b.n0,b.un,b.p13]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.ht,b.n1,band.cc,b.r7,fee,b.ixn,b.p15,b.p9,b.p13,b.tn,b.cor,b.n3,b.r4,band.cap,b.un,b.p10,b.p11,b.op1,p2,band.zn,b.dn,b.p16]
    rw[max_eq_right cut] at fee
    linarith only[b.dn,b.p9,band.zn,band.cc,band.cap,b.n1,b.tn,b.op3,b.n3,cut,fee,b.p15,mn,b.ixn,b.r4,b.un,b.ht,p2,b.p10]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n1,fee,b.op1,p0,b.un,b.p8,p1,b.p10,b.dn,band.cap,b.p15,band.cc,b.tn,b.p11,b.n3,band.xx,mn,b.p17,b.p9,p2,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.p10,b.n1,b.n3,b.op1,b.p8,b.tn,b.p17,band.xx,b.un,b.p15,mn,band.cc,b.hz,b.dn,b.p9,p0,p1,b.p11,p2,fee,band.cap]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[u0,band.zn,band.cap,band.cc,b.n3,b.p9,b.p11,b.p15,b.p16,b.p17,b.op1,b.bn,b.dn,b.sn,b.ht,b.hb,b.r4,b.r6,p0,p2,i2,fee,jn,lm,gn,failure]
      · linarith only[u0,band.cc,band.xx,b.n3,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.r0,b.r4,b.r6,p0,p2,i0,i2,fee,jn,lm,gn,failure,q0]
      · linarith only[u0,mn,band.cc,band.xx,b.n0,b.n1,b.n3,b.p9,b.p11,b.p15,b.p16,b.p17,b.op1,b.dn,b.sn,b.ht,b.hb,b.r4,b.r6,p0,i2,fee,jn,lm,gn,failure,q0]
      · linarith only[u0,mn,band.cc,band.xx,b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p15,b.p17,b.dn,b.sn,b.hb,b.r4,p2,crs3,i0,i2,fee,jn,lm,gn,failure,q0]
      · linarith only[u0,mn,band.cc,band.xx,b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p15,b.p17,b.dn,b.sn,b.hb,b.r4,p2,crs3,i0,i2,fee,jn,lm,gn,failure,q0]
      · linarith only[mn,b.bn,q1,b.p16,p2,b.r4,lm,band.cc,failure,b.n1,i0,band.xx,band.cap,jn,b.r0,fee,b.p9,b.dn,b.tn,gn,u0,b.p15,b.p11,b.r6,b.p10]
    rw[max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[u0,mn,band.cap,band.cc,b.n3,b.p9,b.p15,b.op1,b.bn,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r4,p0,p2,i2,cut,fee,jn,lm,gn,failure]
    · linarith only[u0,mn,band.cc,b.n3,b.p9,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.ixn,b.r4,p0,p2,i0,i2,cut,fee,jn,lm,gn,failure]
    · linarith only[u0,mn,band.cc,band.xx,b.n0,b.n1,b.n3,b.p10,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r4,p0,i2,cut,fee,jn,lm,gn,failure,q0]
    · linarith only[u0,mn,band.cc,band.xx,b.n0,b.n1,b.n3,b.p10,b.p15,b.dn,b.sn,b.ha,b.ixn,b.r4,p2,crs3,i0,i2,cut,fee,jn,lm,gn,failure,q0]
    · linarith only[u0,mn,band.cc,band.xx,b.n0,b.n1,b.n3,b.p9,b.p15,b.dn,b.sn,b.hb,b.ixn,b.r4,p2,crs3,i0,i2,cut,fee,jn,lm,gn,failure,q0]
    · linarith only[b.dn,mn,band.cap,b.bn,u0,b.r4,b.p10,band.xx,band.cc,fee,failure,p2,b.p15,q1,gn,b.p8,b.n3,i0,b.n1,lm,jn,cut,b.p11,b.p9]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.un,b.tn,gn,b.ht,band.cap,p1,b.ha,b.r4,b.op3,b.p15,b.dn,band.xx,b.p10,band.cc,b.ixn,b.sn,b.p11,band.zn,fee,failure,b.r7,p2,b.bn,low,lm,b.p16,b.n0,b.p13]
    rw[max_eq_right cut] at fee
    linarith only[b.ixn,b.p15,fee,b.un,mn,b.ht,b.p10,b.n3,b.tn,cut,b.bn,b.sn,b.dn,b.r4,b.ha,p2,jn,b.op3,band.cap,band.cc,b.n0,p0]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.ixn,b.tn,jn,b.op1,b.p11,fee,b.dn,b.n1,b.sn,b.un,b.p15,band.zn,p2,band.cc,b.bn,b.n0,b.r4,b.p10,p1,b.ht,band.xx,band.cap,b.ha,b.p16,b.r6]
    rw[max_eq_right cut] at fee
    linarith only[b.ixn,b.un,band.cap,p2,b.p10,band.cc,b.op3,cut,b.p15,p0,b.r4,b.n0,fee,b.tn,b.dn,b.bn,mn,jn,b.ha,b.n1,b.sn,b.ht]

end
section
theorem activeE32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨2176208868,1827798260,-1715544224,720123859,697343305,-354432695,-837189049,0,256915174,432896401,25772126,110690487,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p0⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p1⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨28788011155,18930558093,-31951037070,10621744958,8308796775,-7895739655,-10827504612,1268911596,2724471732,3897898953,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p2⟩⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨13440243269,9279136093,-23096053620,6222109502,5325922668,-2766965455,-6699838619,485304092,1851649309,5992779035,36803891,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p3⟩⟩
  norm_num[Line53.total,Line53.offset] at p3
  constructor
  · linarith only[b.n1,b.p14,b.p17,b.dn,band.cc,b.r7,b.ht,mn,b.un,b.p13,p2,b.op1,b.p16,b.n3,band.cap,b.n0,b.r6,b.r0,b.p11,b.p9]
  · linarith only[mn,b.p16,band.cap,b.p17,b.p13,b.r6,b.n1,p2,b.n3,band.cc,b.ixn,b.op1,b.un,b.r7,b.dn,b.tn,b.p14,b.p9,b.p11,b.hz]
  · intro db0 dt0 du0 ix0
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[b.p17,b.p9,b.p11,b.ixn,b.n1,b.dn,mn,i1,b.un,band.cc,p2,band.cap,p0,b.tn,b.r6,b.n3,b.op1,b.p16,b.hz,roof,b.p13]
      · linarith only[b.p16,mn,b.dn,band.cc,b.tn,b.ixn,roof,b.hz,i0,b.r6,b.op2,b.p13,b.p8,low,b.p11,b.p9,ri,i2,p0,b.un,b.cor]
      · linarith only[b.p11,le,b.r6,b.dn,roof,b.p8,b.ixn,b.p9,p0,b.short39,b.tn,mn,b.p16,b.p13,band.cc,i2,b.un,i3,ri,b.n3]
      · linarith only[b.op2,b.p17,low,b.p13,b.tn,band.cc,b.p16,b.ixn,mn,roof,b.r6,b.un,b.p9,i2,b.hz,b.dn,b.p11,p1,p0,b.cor,ri]
      · linarith only[ri,p0,b.hz,b.r6,roof,b.p11,band.cc,b.p16,b.p13,b.dn,b.un,low,mn,p1,b.cor,b.ixn,i2,b.p17,b.op2,b.tn,b.p9]
      · linarith only[mn,b.ixn,roof,i0,b.s,b.tn,b.r6,p1,b.p8,b.un,b.p11,b.p16,ri,band.cc,low,b.dn,b.p9,b.op1,b.p13,b.hz]
    unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[p2,a2,b.p16,b.r7,band.cap,p0,b.p11,b.r6,b.p9,b.un,mn,b.n1,b.p13,band.cc,i1,b.ixn,b.tn,b.op1,b.dn,b.hz,b.n3]
    · linarith only[i2,b.p16,mn,b.dn,b.hz,b.p11,p0,b.cor,low,b.p17,band.cc,b.ixn,ri,b.tn,b.r6,b.op2,b.p13,a2,b.un,b.p9,i0]
    · linarith only[a2,i2,b.un,b.tn,b.r6,band.cc,b.p13,p2,mn,b.p16,p0,b.n1,b.p17,b.ixn,b.p11,b.p9,b.dn,band.cap,b.op3,b.n3,b.hz]
    · linarith only[b.op1,b.tn,b.dn,b.p16,b.p11,b.p9,band.cc,b.hz,b.un,b.p13,b.p17,p0,mn,b.r6,i0,b.n3,i2,a2,b.n1,p2,b.ixn]
    · linarith only[b.p16,b.p13,b.tn,p2,mn,band.cap,b.n1,b.r6,p1,b.op1,b.ixn,b.n3,b.r7,b.dn,b.un,b.p11,a2,band.cc,b.p9,i0,b.hz]
    · linarith only[band.cc,b.n1,b.ixn,mn,b.n3,b.op1,b.r7,b.un,b.dn,b.s,b.p16,b.p13,p2,band.cap,b.p9,p1,b.tn,i0,b.p11,b.r6,b.hz]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  have p4:=prices ⟨56024,38811,-55071,21518,24385,-31137,-27847,185,9791,64197,1000,6226,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y62⟩⟩
  norm_num[Line53.total,Line53.offset] at p4
  · rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[u0,mn,band.cap,band.cc,b.n0,b.n1,b.p8,b.p9,b.p11,b.p13,b.p16,b.dn,b.ixn,b.r6,ri,p3,crs3,i2,jn,ln,gn,failure,roof,p4]
      · linarith only[u0,mn,band.cc,b.n0,b.n1,b.p8,b.p13,b.p16,b.dn,b.sn,b.ha,b.ixn,b.r0,b.r6,ri,p3,crs3,i0,i2,jn,ln,gn,failure,roof,p4]
      · linarith only[u0,mn,band.cc,b.n0,b.n1,b.p9,b.p13,b.p16,b.p17,b.dn,b.ixn,b.r0,b.r6,ri,p3,crs3,i0,i2,jn,ln,gn,failure,roof,p4]
      · linarith only[u0,mn,band.cc,b.n0,b.n1,b.p9,b.p13,b.p16,b.p17,b.dn,b.ixn,b.r0,b.r6,ri,p3,crs3,i2,i3,jn,ln,gn,failure,roof,p4]
      · linarith only[u0,mn,band.cc,b.n0,b.n1,b.p9,b.p13,b.p16,b.p17,b.dn,b.ixn,b.r0,b.r6,ri,p1,p2,crs3,i2,jn,ln,gn,failure,roof,p4]
      · linarith only[mn,band.cap,band.cc,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ht,b.r4,b.r6,p1,i0,jn,lm,gn,failure,roof,p4]
    unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[u0,mn,band.cap,band.cc,b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r0,b.r6,ri,p3,crs3,i2,jn,ln,gn,failure,a2,p4]
    · linarith only[u0,mn,band.cc,b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r0,b.r6,ri,p3,crs3,i0,i2,jn,ln,gn,failure,a2,p4]
    · linarith only[u0,mn,band.cc,b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r0,b.r6,ri,p3,crs3,i0,i2,jn,ln,gn,failure,a2,p4]
    · linarith only[u0,mn,band.cc,b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r0,b.r6,ri,p3,crs3,i2,i3,jn,ln,gn,failure,a2,p4]
    · linarith only[u0,mn,band.cc,b.n0,b.n1,b.p13,b.p16,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r0,b.r6,ri,p1,p2,crs3,i2,jn,ln,gn,failure,a2,p4]
    · linarith only[mn,band.cap,band.cc,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.sn,b.ht,b.ha,b.ixn,p1,i0,jn,lm,gn,failure,a0,a1,a2,p4]
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.hz,b.n3,b.s,b.p14,jt,b.p13,gn,b.dn,b.n0,b.r6,lm,b.ha,i2,b.tn,b.op1,failure,b.p16,b.un,b.sn,mn,b.bn,b.r7,p3,b.p11,band.cc]
    · linarith only[failure,lm,b.dn,b.p9,b.ixn,gn,b.r6,i2,b.tn,b.p11,b.r7,p2,p3,mn,band.cc,b.op1,b.n0,b.un,b.n3,i0,b.p16,b.p13,b.hz,b.p17]
    · linarith only[b.tn,gn,b.p13,b.un,b.r6,b.p16,b.n0,failure,b.n3,b.p11,b.p17,b.op1,b.r7,b.dn,mn,i2,b.p9,lm,p3,p2,b.ixn,i0,band.cc,b.hz]
    · linarith only[b.p13,p1,b.r6,low,b.hz,b.dn,p3,i2,b.tn,b.r7,gn,jt,b.op1,b.n3,b.p16,failure,mn,lm,b.cor,b.sn,band.cc,b.ha,b.n0,b.p11,b.un]
    · linarith only[b.p13,i2,b.ixn,b.p9,b.p11,jn,mn,b.tn,b.op1,b.r7,b.p17,p3,b.n0,low,b.n3,b.p16,b.un,b.hz,b.dn,p2,b.r6,band.cc]
    · linarith only[b.dn,b.p15,gn,b.tn,b.r7,b.sn,b.bn,band.cc,b.r0,low,failure,b.p13,b.p10,b.op1,b.ixn,b.n0,b.p16,i0,p2,band.cap,b.ht,b.un,lm,b.p17,mn,b.ha]
  · linarith only[b.bn,p2,jn,mn,b.tn,band.cap,b.hz,band.cc,p3,b.ixn,b.p17,b.p9,b.un,b.r7,b.dn,b.op1,b.p11,b.n1,b.p10,b.p15,b.n0,b.p16,b.p13]

end
section
theorem activeP64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨1522509477,1418182333,-1331568027,365537066,734463174,-448078999,-324069446,0,78425916,38284520,20000000,166435599,-321265385,50933720,8352131,15967409,39992794⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p0 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨12859256939,9245665531,-23103251726,5220367568,6331263655,-5125566770,-3579860993,809851801,479509526,1880347632,40492591,960,-2962475517,128888015,110939794,194790788,322391017⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p2 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have q0:=prices ⟨70177561,69718078,-65328737,17811660,36160514,-17544390,-15938117,0,3917712,0,1000001,8102694,-15768817,0,401569,803136,1958856⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64a62p0 hp⟩
  norm_num[Line53.total,Line53.offset] at q0
  have q1:=prices ⟨67068843,67068843,-62483874,16853898,34749399,-23687389,-15114516,0,3743740,6973047,1000001,7837725,-15230784,0,399957,799913,1871870⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64a62p1 hp⟩
  norm_num[Line53.total,Line53.offset] at q1
  have q2:=prices ⟨53356821,53356821,-47759234,11789958,27552381,-39342337,-11103921,0,2537098,0,1000000,6421537,-11769639,0,325166,809914,1402059⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64a62p2 hp⟩
  norm_num[Line53.total,Line53.offset] at q2
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n3,b.dn,band.xx,band.cc,b.s,b.op3,b.r6,b.p15,fee,b.p16,b.un,p1,band.cap,b.ht,b.r0,b.n1,b.r4,b.p9,b.n0,b.p11,mn,b.p10,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.s,b.p9,b.dn,mn,b.n0,b.ixn,b.r4,band.cc,band.xx,band.cap,b.un,b.n1,p1,fee,b.n3,b.ht,b.r6,b.p11,b.p10,b.p16,b.op3,b.p15,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.s,p1,band.xx,b.p15,fee,b.p8,b.n3,mn,band.cc,b.p16,band.cap,b.r6,b.n1,b.p11,pp,b.tn,b.short39,b.p10,b.ixn,b.un,b.p9,b.dn]
    rw[max_eq_right cut] at fee
    linarith only[b.un,p1,b.tn,b.p11,b.ixn,b.short39,b.p9,fee,b.dn,b.s,mn,b.n3,band.xx,b.p15,b.n1,b.p8,band.cc,b.r6,band.cap,b.p16,b.p10,pp]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.r4,b.p9,b.s,b.p11,band.cc,db0,b.un,b.p16,band.cap,band.zn,b.r6,b.tn,low,b.ixn,b.p10,b.n1,mn,band.xx,p0,b.bn,b.p15,fee,pp]
    rw[max_eq_right cut] at fee
    linarith only[band.zn,b.p15,b.r6,mn,b.p10,db0,band.xx,fee,low,b.s,b.n1,p0,b.p11,b.bn,b.tn,b.un,b.ixn,band.cc,b.r4,b.p9,b.p16,band.cap,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · have levels:P=64∨128≤P:=by unfold Levels53 at lev;omega
    rcases levels with heq|hbig
    · have cases64:(x 15-2*x 19)≤3072∨3*joint≤2*(x 15-2*x 19)∨11008≤x 15-2*x 19:=by
        rcases band.p64 heq with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
        ·left;linarith only[i0]
        ·left;linarith only[i0]
        ·exact Or.inl i1
        ·right;left;linarith only[i0,i2]
        ·right;left;linarith only[i0,i2]
        ·exact Or.inr (Or.inr i0)
      rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
      · rw[max_eq_left cut] at fee
        rcases cases64 with sY|sJ|bigY
        · linarith only[b.p15,sY,b.sn,failure,fee,b.p9,b.r0,b.tn,b.dn,b.r6,gn,p1,b.n0,b.hb,b.p16,jn,band.xx,b.n1,b.ixn,band.zn,b.hm,lm,q0,u0,band.cap,band.cc,pp]
        · linarith only[b.tn,b.p10,b.sn,gn,q0,lm,q1,fee,band.zn,u0,band.xx,sJ,b.p15,jn,failure,b.p16,b.dn,b.ha,b.n0,p1,b.n1,b.r6,b.r0,b.hm,b.ixn,band.cc,pp]
        · linarith only[b.r6,band.zn,b.p16,jn,b.p15,gn,b.p10,lm,b.tn,band.xx,b.p8,fee,p1,b.dn,band.cap,b.n0,failure,bigY,b.n1,b.sn,b.ha,b.ixn,b.p11,q2,band.cc,u0,pp]
      rw[max_eq_right cut] at fee
      rcases cases64 with sY|sJ|bigY
      · linarith only[fee,b.tn,mn,b.p10,b.p15,failure,b.p9,lm,band.xx,b.n0,jn,b.ixn,b.sn,q0,sY,p1,gn,b.dn,band.cc,cut,u0,band.cap,b.n1,b.hm,pp]
      · linarith only[q0,mn,gn,b.p10,b.tn,lm,jn,b.p9,u0,b.dn,sJ,b.p11,p1,q1,failure,b.p15,b.n1,cut,b.n0,band.cc,b.r4,fee,b.p8,band.xx,pp]
      · linarith only[lm,b.hm,band.cap,q2,b.p9,b.tn,b.n0,failure,cut,gn,mn,b.dn,p1,band.xx,b.sn,b.p15,bigY,u0,b.ixn,b.n1,b.p10,fee,band.cc,jn,pp]
    have hpp:128≤(P:ℚ):=by exact_mod_cast hbig
    have mn128:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[band.mn,hpp]
    have q3:=prices ⟨42689676,42689675,-38944443,7963314,24038965,-13805471,-7575012,0,2223200,0,1000001,6428424,-11630813,0,491526,907172,1158860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64a62p3 hbig⟩
    norm_num[Line53.total,Line53.offset] at q3
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p11,band.zn,q2,failure,b.r6,gn,b.hb,u0,b.sn,band.cap,b.n1,b.p16,band.xx,b.dn,q3,p1,b.p9,fee,b.p15,band.cc,b.hm,lm,b.n0,jn,b.tn,b.ixn,hpp]
    rw[max_eq_right cut] at fee
    linarith only[b.p9,b.dn,jn,failure,band.xx,gn,cut,b.p10,mn128,q0,b.ixn,lm,q3,b.n0,p1,b.p15,band.cap,b.tn,fee,b.sn,band.cc,b.hm,u0,b.n1,hpp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.ha,b.r4,b.r6,b.ixn,band.cap,failure,b.bn,b.un,b.p16,low,b.op3,gn,b.sn,b.n0,lm,b.p15,b.r0,fee,band.cc,band.zn,b.s,b.p10,b.tn,band.xx,b.tight42,b.dn,p2,pp]
    rw[max_eq_right cut] at fee
    linarith only[band.cap,band.xx,b.dn,b.p15,mn,p2,lm,b.p10,b.bn,b.n0,b.ha,cut,gn,b.ixn,fee,band.cc,b.sn,b.tn,low,b.r4,band.zn,b.op3,b.tight42,failure,b.un,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n1,band.cc,b.p16,b.s,b.r4,p2,failure,band.zn,b.p10,b.un,b.r6,jt,b.r0,b.op1,b.bn,b.op3,lm,b.sn,b.ha,gn,b.dn,b.n0,fee,b.p15,band.cap,band.xx,b.ixn,pp]
    rw[max_eq_right cut] at fee
    linarith only[cut,b.n0,p2,lm,band.cc,band.xx,band.zn,jt,gn,b.n1,b.sn,b.op3,b.ha,b.p10,b.ixn,b.un,fee,b.r4,b.dn,b.tn,b.p15,band.cap,failure,mn,b.bn,pp]

end
section
theorem activeG128y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨1430718002,1418070731,-1331662267,336617318,763382922,-456230674,-225754711,0,33392610,0,20000000,161645718,-418381178,2120,41122699,28120528,18836770⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨11330132400,7226699137,-23114238005,4720146739,6836977623,-10560988862,-2934514811,160831897,185315252,6096469778,47919821,960,-3640871207,2120,333102028,34905702,244860902⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have q0:=prices ⟨583451,536198,-597316,150000,343485,-35677,-101071,0,16162,3126,9013,62088,-188624,0,18737,12488,8468⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128a62p0⟩
  norm_num[Line53.total,Line53.offset] at q0
  have q1:=prices ⟨648985,594842,-590699,150000,337961,-342731,-102154,1,32602,250366,8883,72632,-184107,66,17946,11862,8527⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128a62p1⟩
  norm_num[Line53.total,Line53.offset] at q1
  have q2:=prices ⟨634280,623101,-585272,150000,333603,-471823,-102074,0,14679,136363,8807,70150,-180039,5,17170,11595,8526⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128a62p2⟩
  norm_num[Line53.total,Line53.offset] at q2
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.s,b.p16,b.tn,b.r0,b.ht,b.p15,b.un,b.r4,b.n0,b.p10,band.cap,p1,mn,b.n1,b.r6,fee,band.xx,b.dn,b.op1,b.p9,band.cc,b.n3]
    rw[max_eq_right cut] at fee
    linarith only[b.p11,b.ixn,b.un,b.p15,band.cc,b.n0,band.xx,b.ha,b.r4,b.r6,b.p10,fee,b.sn,p1,band.cap,mn,b.op1,b.p16,b.cor,b.n1,b.dn,b.n3,b.ht]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[p1,b.n1,band.cc,band.cap,b.p15,band.xx,b.op3,b.dn,b.p11,fee,b.p10,b.r4,b.tn,b.s,b.r6,mn,b.p9,b.p16,b.un,b.ixn,b.n3,b.ht]
    rw[max_eq_right cut] at fee
    linarith only[band.cap,b.n3,band.xx,b.hz,b.dn,b.tn,b.p15,b.p9,b.p11,mn,b.p8,b.ixn,fee,b.r6,b.op1,b.n1,b.p16,b.un,b.p10,b.cor,p1,band.cc]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p11,b.r4,band.xx,low,b.ixn,mn,b.p16,b.un,b.p10,db0,band.cc,b.r6,b.s,b.p9,b.bn,b.tn,p0,band.zn,b.n0,fee,b.p15]
    rw[max_eq_right cut] at fee
    linarith only[b.op2,b.p10,b.n0,b.r6,mn,b.un,band.cc,b.p15,b.dn,b.p16,p0,b.p14,b.n3,b.hz,b.p9,b.tn,b.s,b.p11,band.xx,b.ixn,fee,b.p8]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[u0,band.zn,band.cap,b.n0,b.n1,b.n3,b.p10,b.p15,b.p16,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r0,b.r6,p1,i0,i3,i4,fee,jn,lm,gn,failure,q0]
      · linarith only[u0,band.xx,b.n0,b.n1,b.n3,b.p15,b.p16,b.p17,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,p1,i0,i1,i2,i3,fee,jn,lm,gn,failure,q0]
      · linarith only[u0,mn,band.cc,band.xx,b.n1,b.n3,b.p9,b.p15,b.p16,b.p17,b.dn,b.tn,b.sn,b.hb,b.r0,b.r4,b.r6,p1,crs3,i0,i1,fee,jn,lm,gn,failure,q1]
      · linarith only[u0,mn,band.cc,band.xx,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.r0,b.r4,b.r6,p1,crs3,i0,i2,fee,jn,lm,gn,failure,q1]
      · linarith only[u0,band.zn,band.cc,band.xx,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.ixn,b.r6,p1,crs3,i0,i2,fee,jn,lm,gn,failure,q1]
      · linarith only[u0,mn,band.cap,band.cc,band.xx,b.n1,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r6,p1,p2,crs3,i0,fee,jn,lm,gn,failure,q2]
    rw[max_eq_right cut] at fee
    rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[u0,band.cap,b.n0,b.n1,b.n3,b.p9,b.p15,b.dn,b.sn,b.hb,b.ixn,b.r4,ri,p1,i0,i2,i3,i4,fee,jn,lm,gn,failure,q0]
    · linarith only[u0,band.xx,b.n0,b.n1,b.n3,b.p15,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,ri,p1,i0,i1,i2,i3,fee,jn,lm,gn,failure,q0]
    · linarith only[u0,mn,band.cc,band.xx,b.n1,b.n3,b.p9,b.p15,b.op1,b.bn,b.dn,b.tn,b.sn,b.hb,b.ixn,b.r4,ri,i0,i1,fee,jn,lm,gn,failure,q1]
    · linarith only[u0,mn,band.cc,band.xx,b.n1,b.n3,b.p15,b.op1,b.bn,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r4,ri,i0,i2,fee,jn,lm,gn,failure,q1]
    · linarith only[u0,mn,band.cc,band.xx,b.n1,b.n3,b.p15,b.op1,b.bn,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r4,ri,i0,i2,fee,jn,lm,gn,failure,q1]
    · linarith only[u0,mn,band.cap,band.cc,band.xx,b.n1,b.n3,b.p15,b.bn,b.dn,b.tn,b.sn,b.ha,b.hb,b.hm,b.ixn,ri,i0,fee,jn,lm,gn,failure,q2]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.un,b.ixn,jt,jn,lm,p2,b.p15,band.cap,fee,failure,mn,b.r6,b.r4,b.op3,b.ha,b.tight42,low,b.p10,b.p16,b.dn,gn,b.bn,b.p11,b.sn,band.cc,band.xx,b.s]
    rw[max_eq_right cut] at fee
    linarith only[p2,b.r4,fee,b.un,b.p10,b.ixn,b.bn,b.ht,mn,b.p15,band.xx,band.cc,p1,b.n3,b.ha,failure,b.s,lm,b.n0,b.op3,gn,b.dn,band.cap,jt,b.sn]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[band.cap,lm,b.r4,b.un,b.p11,b.p15,b.p16,band.xx,b.sn,mn,band.cc,b.p10,fee,b.n0,p2,b.ha,b.op1,b.ht,b.ixn,b.r6,failure,b.dn,jt,b.n1,b.bn,gn,b.s]
    rw[max_eq_right cut] at fee
    linarith only[fee,b.tn,b.ha,b.n0,b.sn,band.cap,b.s,b.r4,b.p15,b.ixn,b.op3,failure,p2,gn,band.zn,b.ht,band.cc,lm,b.un,b.n1,band.xx,mn,b.p10,jt,b.dn]

end
section
theorem activeG256y60 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:256≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨1379528681,1379528681,-1331708218,322538383,777461857,-637134172,-227833198,0,34394842,171948838,20000000,135916846,-416367200,2120,40790127,27310403,19030846⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p0 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have q0:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 hp⟩
  norm_num[Line53.total,Line53.offset] at q0
  have q1:=prices ⟨6484184,6495140,-6630655,1600477,3872598,-5472954,-1137902,0,188723,4594379,100000,676540,-2070099,109721,201757,134869,95385⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p1 hp⟩
  norm_num[Line53.total,Line53.offset] at q1
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.r4,b.un,b.sn,b.ha,b.p15,b.p10,p1,fee,b.p16,b.n1,mn,band.zn,b.p9,b.op1,band.cap,band.cc,b.ht,b.r6,b.n3,b.r0,b.dn,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.p16,fee,b.dn,b.n1,b.n0,b.p9,b.un,b.ht,b.p10,b.ixn,b.n3,band.zn,p1,band.cc,b.op1,b.p11,band.xx,b.r6,band.cap,b.r4,mn,b.p15,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p11,pp,band.cap,b.ixn,band.xx,b.p14,fee,b.op2,b.r6,p1,b.n3,b.tn,b.n1,b.p9,b.p16,b.un,b.p10,b.p15,band.cc,b.dn,mn,b.p8,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.dn,b.tn,b.p9,band.xx,b.ixn,b.p8,b.p11,mn,b.n1,b.un,p1,b.p16,fee,b.hz,b.n3,band.cc,b.p15,b.p10,b.op1,b.p14,band.cap,b.r6,pp]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p9,b.p8,band.cap,b.dn,b.p15,band.cc,b.p14,mn,fee,b.bn,b.tn,b.p11,b.s,b.n1,b.un,b.ixn,pp,b.r6,b.p10,b.n0,p0,b.p16,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[fee,b.p16,b.un,mn,b.dn,band.xx,b.r6,b.n0,b.tn,band.cc,b.p11,b.bn,b.p9,band.cap,p0,b.p10,b.s,b.p15,b.n1,b.p8,b.ixn,b.p14,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · have cases256:4*joint+1000≤2*(x 15-2*x 19)∨4096≤x 15-2*x 19:=by
      have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
      rcases levels with heq|heq|heq|heq
      ·rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
       ·left;linarith only[i0,i1,i2,i3,i4]
       ·left;linarith only[i0,i1,i2,i3]
       ·left;linarith only[i0,i1]
       ·left;linarith only[i0,i1,i2]
       ·left;linarith only[i0,i1,i2]
       ·left;linarith only[i0,i1,i2]
       ·right;linarith only[i0]
      ·rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
       ·left;linarith only[i0,i1,i2,i3,i4]
       ·left;linarith only[i0,i1,i2,i3]
       ·left;linarith only[i0,i1]
       ·right;linarith only[i0]
       ·right;linarith only[i0]
      ·rcases band.p1024 heq with ⟨i0,i1,i2,i3,i4⟩|i0
       ·left;linarith only[i0,i1,i2,i3,i4]
       ·right;linarith only[i0]
      right
      have hpp:2048=(P:ℚ):=by exact_mod_cast heq.symm
      linarith only[band.mn,band.zn,hpp]
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases cases256 with loJ|hiY
      · linarith only[u0,band.zn,mn,band.cc,band.xx,b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.dn,b.sn,b.hb,b.r0,b.r4,b.r6,p1,crs3,loJ,fee,jn,lm,gn,failure,q1,pp]
      linarith only[u0,mn,band.cap,band.cc,band.xx,b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r4,b.r6,p1,crs3,hiY,fee,jn,lm,gn,failure,q0,pp]
    rw[max_eq_right cut] at fee
    rcases cases256 with loJ|hiY
    · linarith only[b.n1,band.zn,b.p10,loJ,b.r4,b.n3,b.p15,band.cc,jn,b.ixn,fee,band.xx,gn,b.ha,mn,ri,b.tn,b.sn,failure,u0,lm,b.n0,q1,b.dn,pp]
    linarith only[u0,mn,band.cap,band.cc,band.xx,b.n0,b.n1,b.n3,b.p9,b.p15,b.op1,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r4,ri,hiY,fee,jn,lm,gn,failure,q0,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[band.cc,b.r6,b.n0,b.p16,b.p9,b.ixn,b.p15,band.zn,b.p11,b.un,b.dn,b.op3,band.cap,b.p10,mn,b.r4,b.bn,band.xx,p1,jn,fee,low,b.tn,b.tight42,pp]
    rw[max_eq_right cut] at fee
    linarith only[fee,b.r4,b.tn,band.xx,p1,b.tight42,b.un,mn,band.cc,band.zn,b.p16,b.dn,b.bn,jn,b.p9,b.p15,b.r6,b.n0,b.ixn,b.p11,band.cap,b.p10,low,b.op3,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.un,b.n1,p1,b.p15,b.bn,b.sn,mn,band.cap,b.p8,b.hb,fee,b.ixn,band.xx,b.r6,b.p16,b.tn,b.dn,b.op1,b.n0,jn,band.cc,b.p11,b.hz,b.p14,b.p9,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.p11,b.tn,b.dn,b.n1,b.n0,band.xx,mn,b.sn,b.p16,b.p15,b.bn,fee,b.hz,band.cc,b.r6,b.op1,b.hb,b.p8,b.ixn,p1,jn,band.cap,b.un,b.p14,b.p9,pp]

end
section
theorem activeF128y60 {P:ℤ} (hp:128≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨1435187905,1418135201,-1331614180,328356080,771644160,-498200764,-103206010,0,229413410,0,20000000,262491137,-544513445,2120,34649176,6146917,12915938⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p0 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p8,b.p17,b.ha,b.hb,b.un,b.n0,p1,b.p10,b.p14,b.p11,band.cc,b.p15,b.ht,b.op1,mn,band.cap,b.sn,b.n3,pp,fee,b.n1,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[band.cc,b.ht,b.p17,mn,b.n0,pp,fee,b.p14,b.p15,b.p10,b.ha,b.op1,b.p8,b.n3,b.n1,b.sn,b.hb,p1,b.p11,band.cap,b.un,b.hz]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[p1,b.p11,b.p14,b.p15,band.cap,mn,b.p17,b.n1,b.un,b.p8,fee,b.p10,b.tn,b.dn,band.cc,pp,b.n3,b.short39,b.p9]
    rw[max_eq_right cut] at fee
    linarith only[b.n1,b.p17,b.p11,b.un,b.p15,band.cap,b.hz,p1,b.op2,band.cc,b.tn,b.p10,b.n3,b.p14,b.p8,mn,fee,b.p9,b.dn,pp]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[band.cc,b.p14,b.p9,b.n0,b.s,band.xx,p0,b.n3,b.p8,b.un,b.p15,fee,b.dn,b.p17,pp,mn,b.p11,b.tn,b.short39,b.p10]
    rw[max_eq_right cut] at fee
    linarith only[band.cap,fee,b.p17,b.p9,b.bn,b.n3,b.p11,b.s,b.n0,b.dn,b.p8,b.p15,p0,b.p10,band.xx,mn,b.tn,p1,b.un,band.cc,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p15,b.sn,b.n0,b.p8,mn,failure,b.bn,b.ha,fee,lm,jn,band.xx,band.cc,b.p9,u0,b.p17,b.s,pp,b.p11,b.cor,b.op1,b.p10,p0,gn,b.p14,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,jn,b.s,fee,b.p9,b.p8,b.p11,mn,b.n3,b.ha,b.short39,p0,band.cc,b.dn,b.p17,b.p10,b.tn,band.xx,failure,b.p15,b.p14,gn,b.sn,u0,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.dn,band.cc,b.un,b.p10,mn,band.cap,p1,b.p14,b.p17,b.sn,b.p9,b.p8,b.n3,b.hb,b.p15,pp,b.p11,b.short39,jn,b.tn,b.n0,fee,b.bn]
    rw[max_eq_right cut] at fee
    linarith only[b.bn,band.cap,b.p8,b.hb,b.p11,fee,b.p15,mn,b.n3,b.p14,b.dn,b.hz,b.ixn,b.sn,band.cc,b.tn,b.p9,jn,b.n0,b.p17,b.un,b.op3,p1,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p14,b.n0,b.short39,b.p11,b.un,p1,b.n1,jn,fee,pp,b.sn,b.p17,b.dn,b.tn,b.p10,band.cap,band.cc,b.hb,b.p15,b.p8,b.bn,b.p9,mn]
    rw[max_eq_right cut] at fee
    linarith only[b.dn,b.un,b.p17,jn,mn,b.bn,b.p14,b.p11,b.n0,b.tn,band.cap,p1,fee,band.cc,b.p15,b.hb,b.hz,b.p10,b.n1,b.sn,b.p8,b.p9,b.op1,pp]

end
section
theorem activeF64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨1461612126,1418115826,-1331634534,342144218,757856022,-510587919,-115133494,0,251161218,0,20000000,235094868,-530314195,2120,27928572,0,13953401⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF64y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF64y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n3,b.op1,b.p15,b.p8,mn,b.p11,b.un,b.p10,b.p17,fee,b.hb,b.p14,b.dn,band.cap,b.sn,b.ha,band.cc,b.ht,p1,b.n1,b.n0]
    rw[max_eq_right cut] at fee
    linarith only[mn,b.p14,b.p15,b.p17,b.n0,b.ht,b.n3,p1,b.p10,b.op1,b.n1,b.un,b.dn,b.sn,band.cap,b.hb,b.p8,fee,b.p11,band.cc,b.ha]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p10,b.n3,b.p14,b.p9,b.n1,b.p8,b.p17,b.p15,mn,b.short39,b.dn,band.cap,b.un,band.cc,fee,b.tn,p1,b.p11]
    rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p11,b.n1,b.un,b.hz,mn,fee,b.n3,b.p17,b.p15,b.p9,b.op2,b.tn,p1,b.dn,b.p14,band.cc,band.cap,b.p10]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[fee,b.tn,mn,band.cc,b.p15,b.n1,p1,b.p17,b.un,p0,b.bn,b.p9,b.dn,b.p11,b.p10,b.n3,b.p8,band.cap,b.s]
    rw[max_eq_right cut] at fee
    linarith only[b.bn,b.p10,band.cc,band.cap,p0,mn,b.n1,fee,b.s,b.p8,p1,b.p15,b.n3,b.un,b.p17,b.p11,b.tn,b.p9,b.dn]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.op1,p0,failure,b.p17,b.cor,b.p8,jn,b.p10,gn,b.sn,b.p14,b.p11,fee,band.cc,b.n0,b.hz,b.bn,b.p9,b.ha,lm,b.p15,low,mn,u0]
    rw[max_eq_right cut] at fee
    linarith only[band.cc,lm,fee,b.p15,p1,mn,b.cor,b.p8,b.p10,gn,b.n0,b.ixn,b.dn,band.cap,b.n3,p0,b.ha,b.p17,u0,b.sn,b.bn,jn,failure,b.p11]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p11,mn,b.p10,p1,b.hb,b.sn,b.tn,band.cap,b.n3,band.cc,b.op1,b.un,failure,b.p17,b.dn,b.p15,fee,gn,b.p9,b.n1,lm,b.n0,p0,b.p8,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.p11,b.short39,b.p9,b.n3,band.cc,b.un,mn,band.cap,b.tn,fee,b.p14,b.p17,b.dn,b.p10,b.p8,b.n0,b.sn,b.bn,b.p15,jn,p1,b.hb]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.un,failure,lm,band.cap,b.p15,b.p10,b.p11,mn,b.op1,p0,band.cc,b.dn,p1,b.n0,b.p17,fee,b.p8,b.p9,b.sn,b.n3,b.hz,b.tn,gn,b.n1,b.hb]
    rw[max_eq_right cut] at fee
    linarith only[b.p17,b.p15,b.sn,b.n1,band.cap,b.p14,b.n0,b.p9,b.tn,band.cc,b.p10,b.p8,b.short39,jn,p1,b.bn,b.p11,mn,fee,b.dn,b.un,b.hb]

end
section
theorem activeA32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
  simp only[Fee53] at fee
  constructor
  · linarith only[b.dn,b.un,b.p8,p2,b.p17,band.cc,b.cor,mn,b.hb,b.p15,b.p11,b.ht,b.op1,fee,b.p9,b.ha,b.n0,b.n1,b.sn,b.n3]
  · linarith only[p2,b.n3,b.p9,band.cc,b.p10,mn,b.p15,fee,b.dn,b.p8,b.p11,b.un,b.n1,b.s,b.op3,b.short39,b.tn,b.p17]
  · intro db0 dt0 du0 ix0
    linarith only[b.p10,band.cap,p1,b.dn,p0,p2,b.n3,b.n1,b.p11,b.un,mn,b.p8,band.xx,b.op3,band.cc,b.tn,b.p9,b.p17,b.p15,fee,b.short39]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[u0,mn,band.cc,band.xx,b.n0,b.n1,b.n3,b.p10,b.p15,b.p16,b.tn,b.sn,b.ha,b.hm,b.ixn,b.r0,b.r6,p2,p3,crs3,i2,fee,jn,lm,gn,failure,q0]
    · linarith only[u0,mn,band.cc,band.xx,b.n0,b.n1,b.p8,b.p11,b.p15,b.p17,b.tn,b.sn,b.ha,b.hb,b.ixn,p2,p3,crs3,i0,i2,fee,jn,lm,gn,failure,q0]
    · linarith only[u0,band.cc,band.xx,b.n0,b.n1,b.p9,b.p10,b.p15,b.p17,b.tn,b.sn,b.hb,b.r4,p2,p3,crs3,i1,i2,i3,fee,jn,lm,gn,failure,q0]
    · linarith only[u0,band.cc,band.xx,b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.p17,b.tn,b.sn,b.ha,b.ixn,p2,p3,crs3,i1,i2,i3,fee,jn,lm,gn,failure,q0]
    · linarith only[u0,mn,band.cc,band.xx,b.n1,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r6,p1,p2,p3,crs3,i2,fee,jn,lm,gn,failure,q0]
    · linarith only[u0,mn,band.cap,band.cc,band.xx,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.dn,b.sn,b.ht,b.hm,b.r0,b.r6,p2,i0,fee,jn,lm,gn,failure,q1]
  · linarith only[b.n0,b.p11,b.tn,b.s,p2,b.bn,b.p15,b.op3,band.cc,b.un,b.n3,fee,b.p10,b.hb,b.sn,mn,b.p9,b.dn,b.p8,jn,b.p17,b.hz]
  · linarith only[b.p11,jn,b.n0,b.op1,fee,b.p8,band.cc,b.un,b.n1,p2,b.dn,b.s,b.hb,mn,b.tn,b.p9,b.bn,b.p17,b.sn,b.p15,b.p10,b.hz]

end
section
theorem activeE64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨2134684448,1864998440,-1743547347,695469029,747325351,-286468707,-846041884,28009386,248301374,0,20000000,65359571,663623,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p0 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨37235456310,29995201001,-27622395265,13415769279,9582693234,-3194230371,-13096344322,1001,3194230372,0,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p1 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨3187124529,2864833791,-3672172515,1070463536,1149485084,-440409474,-1300853990,52693436,381760859,0,29245924,66593449,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y61 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p3
  constructor
  · linarith only[b.op1,b.p17,b.sn,band.cc,b.n0,b.un,b.ht,b.tail,b.ha,b.r7,mn,b.p11,p1,b.hm,b.p13,b.en,b.p14,b.dn,b.n3,b.p16,b.r0]
  · linarith only[le,b.short39,b.p9,b.p16,b.ixn,b.p11,b.p17,b.cor,ri,b.n3,b.r7,b.r6,mn,b.p13]
  · intro db0 dt0 du0 ix0
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    · linarith only[b.p16,roof,p0,b.p9,b.ixn,b.op1,b.n0,b.p11,b.s,b.op2,b.cor,band.cc,b.p13,b.un,b.dn,b.tn,mn,b.p14,b.p17,b.r6,pp]
    unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    linarith only[b.p13,p0,b.ixn,mn,b.n0,b.un,p2,a2,b.r6,b.n3,b.p9,b.dn,b.bn,band.cc,b.p11,b.p17,b.op1,b.s,b.tn,b.p16]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · have hlev:P=64∨128≤P:=by unfold Levels53 at lev;omega
    rcases hlev with rfl|hp2
    · have p4:=prices ⟨56186,56186,-61019,24901,25701,-9890,-29787,0,8972,0,1000,3708,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y62⟩⟩
      norm_num[Line53.total,Line53.offset] at p4
      rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
      · linarith only[u0,band.zn,mn,band.cc,b.n0,b.n1,b.n3,b.p8,b.p9,b.p13,b.p16,b.dn,b.ixn,b.r0,b.r6,ri,jn,ln,gn,failure,roof,p4]
      unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[u0,band.zn,mn,band.cc,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.dn,b.ixn,b.r1,b.r6,ri,jn,ln,gn,failure,a0,a2,p4]
    · have pp2:128≤(P:ℚ):=by exact_mod_cast hp2
      have mn2:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp2,band.mn]
      have p4:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
      norm_num[Line53.total,Line53.offset] at p4
      rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
      · linarith only[mn2,band.cc,b.n0,b.n1,b.p9,b.p13,b.p16,b.cor,b.dn,b.un,b.ixn,b.r0,b.r4,b.r6,p1,p3,crs3,jn,lm,gn,failure,roof,p4]
      unfold terminalSmall.Predicate33 at a0
      unfold terminalSmall.Predicate35 at a1
      linarith only[mn2,band.cc,b.n0,b.n1,b.p13,b.p16,b.p17,b.cor,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,p1,p3,crs3,jn,lm,gn,failure,a0,a1,a2,p4]
  · linarith only[b.ha,b.p16,b.op1,b.un,b.r7,lm,b.p17,b.p9,b.p13,b.r6,gn,b.n3,b.p11,band.cc,b.cor,b.tn,failure,mn,b.dn,jt,b.sn,b.hz,p2,b.n0]
  · linarith only[b.s,b.ha,b.dn,b.p9,gn,failure,mn,b.p11,b.p17,b.p13,b.n0,b.r6,b.un,jt,p2,lm,band.cc,b.n1,b.r7,b.op3,b.p16,b.tn,b.sn,b.hz]

end
section
theorem activeA64y60 {P:ℤ} (hp:64≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨1449635404,1418154908,-1331595452,396648445,703351795,-613041867,-11252177,0,431000171,0,20000000,169428820,-632806255,206882202,28902043,0,34480014⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p0 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p2 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨1684235600,1925738800,-1808694200,559830500,934628800,-805080000,0,0,558256100,0,27939306,182850500,-878285317,270492500,44542068,10535200,44568096⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y61 hp⟩
  norm_num[Line53.total,Line53.offset] at p3
  simp only[Fee53] at fee
  constructor
  · linarith only[band.cc,b.un,b.p11,p1,b.n1,b.n0,b.ixn,b.p15,b.ha,fee,b.n3,b.s,b.p17,b.p8,b.dn,b.hb,b.op1,b.sn,mn,b.hz,pp]
  · linarith only[b.p9,pp,b.n3,b.un,b.n1,b.p8,b.p15,band.cc,b.tn,mn,b.op2,fee,p1,b.p10,b.s,b.dn,b.p17,b.p11,b.hz]
  · intro db0 dt0 du0 ix0
    linarith only[b.p8,b.op1,b.p15,fee,b.un,b.n3,p0,b.p11,b.p10,band.cc,b.s,pp,b.n0,b.p17,mn,p2,b.tn,b.p9,b.dn,band.cap,b.hz]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · linarith only[jn,b.p8,band.cc,b.p15,p1,b.p14,b.dn,ln,b.ha,b.p17,failure,band.xx,b.p11,gn,b.p10,mn,b.sn,b.tn,u0,b.p9,p3,b.n1,b.n0,fee,pp]
  · linarith only[b.p17,b.short39,b.tn,b.op3,b.sn,fee,b.dn,b.p11,b.ha,mn,band.cap,b.s,b.n3,band.cc,b.p8,b.un,low,b.p15,b.p10,gn,jt,failure,b.n0,p2,lm,pp]
  · linarith only[b.n0,band.cc,b.dn,b.hb,b.p8,b.cor,mn,band.cap,b.bn,b.p11,b.p9,b.p15,pp,failure,p2,b.un,b.n1,b.sn,jt,fee,gn,b.p17,lm,b.hz,b.ha,b.op1]

end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
theorem spend60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276465000000) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
  (pr:Strong53 x z db (2*dt+du) back dt):
   Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,gg,w⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·exfalso
  refine early60 (back:=back) mv.core.plain53 ri le ?_
  obtain ⟨low,⟨c,h⟩|⟨c,h⟩⟩:=early
  ·exact ⟨low,.inl ⟨c,by linarith only[h,mv.dn,mv.tn,mv.un]⟩⟩
  exact ⟨low,.inr ⟨c,by linarith only[h,mv.dn,mv.tn,mv.un]⟩⟩
 ·cases m with
  | g =>
   have split:P=32∨P=64∨P=128∨256≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|rfl|hp
   ·exact activeG32y60 low crs3 mv bound ri le ((gg rfl).2)
   ·exact activeG64y60 low crs3 mv bound ri le ((gg rfl).2)
   ·exact activeG128y60 low crs3 mv bound ri le w
   exact activeG256y60 hp lev low crs3 mv bound ri le w
  | f =>
   have split:P=32∨P=64∨128≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|hp
   ·exact activeF32y60 low crs3 mv bound ri le w
   ·exact activeF64y60 low crs3 mv bound ri le w
   exact activeF128y60 hp low crs3 mv bound ri le w
  | p =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact activeP32y60 low crs3 mv bound ri le w
   exact activeP64y60 hp lev low crs3 mv bound ri le w
  | a =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact activeA32y60 low crs3 mv bound ri le w
   exact activeA64y60 hp low crs3 mv bound ri le w
  | even => exact (ne rfl).elim
 have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
 rcases split with rfl|hp
 ·exact activeE32y60 low crs3 mv bound ri le w
 exact activeE64y60 hp lev low crs3 mv bound ri le w
