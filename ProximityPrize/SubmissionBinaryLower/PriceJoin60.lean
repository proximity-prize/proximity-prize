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
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.n1,b.ha,b.p11,band.cap,b.n3,b.cor,b.un,b.p15,b.ht,b.p17,b.op1,fee,b.p8,b.p9,b.hb,b.dn,p2,b.p14,band.cc,b.sn]
    rw[max_eq_right cut] at fee
    linarith only[b.un,band.cc,b.n0,b.p17,b.dn,fee,b.p15,b.p11,b.op1,mn,b.p8,b.ha,p2,b.sn,b.ht,b.p10,b.hb,band.cap,b.n1,b.p14,b.n3]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n3,b.p8,b.p11,b.s,b.un,b.p15,fee,b.short39,b.p9,b.p17,band.cc,band.cap,b.dn,b.tn,p2,b.n1,b.p10,b.p14]
    rw[max_eq_right cut] at fee
    linarith only[b.tn,b.p15,b.p14,fee,b.un,band.cc,band.cap,b.p11,b.op2,b.p9,b.p8,mn,b.n1,p2,b.p10,b.dn,b.n3,cut,b.hz]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n1,fee,b.op1,p0,b.un,b.p8,p1,b.p10,b.dn,band.cap,b.p15,band.cc,b.tn,b.p11,b.n3,band.xx,mn,b.p17,b.p9,p2,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[band.xx,p1,b.tn,b.un,b.dn,p0,b.p11,mn,b.n1,cut,band.cc,b.p8,band.cap,b.p9,b.n3,fee,b.p15,b.p10,b.op1,p2,b.hz]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[b.p9,b.n0,b.sn,mn,failure,lm,u0,b.p8,b.p10,i2,jn,b.hz,b.p17,b.s,p0,b.bn,b.n3,b.p15,b.ha,b.op1,fee,b.p11,gn,band.cap,band.cc]
      · linarith only[i2,u0,b.p10,band.cc,i0,b.short39,b.p11,lm,b.sn,failure,b.s,fee,b.n0,gn,b.p9,b.ha,jn,b.p17,b.n3,mn,b.p8,b.bn,p0,b.p15]
      · linarith only[b.p10,b.ha,b.sn,b.ht,i3,jn,b.p8,b.op1,b.n3,b.s,b.p17,band.cc,gn,b.p9,i2,b.p15,i1,u0,failure,b.n0,fee,p0,lm,b.p11,b.hz]
      · linarith only[i2,b.p8,b.s,failure,b.p17,p1,jn,gn,b.ha,band.xx,lm,b.p11,u0,b.p10,b.p9,band.cc,b.sn,i0,b.n3,fee,b.dn,mn,b.op3,b.p15,b.n0,b.hz]
      · linarith only[band.cc,b.s,b.n0,lm,b.p10,mn,b.dn,failure,gn,i0,b.ha,b.p15,band.xx,b.op1,p1,b.p8,b.p9,u0,b.p11,jn,b.n3,fee,b.p17,i2,b.sn,b.hz]
      · linarith only[b.p9,b.sn,b.n0,b.p15,jn,b.bn,b.p10,b.p17,gn,fee,b.ha,i0,failure,mn,b.p8,b.n3,b.s,band.xx,band.cc,b.dn,p1,b.p11,lm,band.cap,u0]
    rw[max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[failure,cut,b.s,b.short39,b.ha,b.n0,b.bn,mn,i2,b.p11,gn,jn,fee,b.p8,lm,b.p10,b.p15,b.p9,p0,b.sn,band.cap,u0,band.cc,b.n3]
    · linarith only[b.sn,lm,b.short39,gn,mn,jn,b.p9,b.p10,b.s,b.p11,b.p8,b.n3,b.n0,band.cc,b.p15,b.ha,failure,i0,fee,i2,b.bn,cut,p0,u0]
    · linarith only[b.tn,b.p8,b.s,mn,b.ha,gn,b.p15,u0,fee,b.op2,b.cor,b.p9,failure,jn,i2,band.xx,b.n0,b.p10,p0,p1,band.cc,cut,b.p11,b.dn,b.sn,b.hz]
    · linarith only[b.p11,b.n0,b.p9,p1,b.op1,mn,b.sn,b.p8,b.p10,b.dn,i0,i2,band.cc,lm,b.p15,cut,gn,jn,band.xx,failure,b.ha,b.n3,fee,b.s,u0,b.hz]
    · linarith only[b.n0,b.s,band.cc,b.p10,cut,i0,b.p8,b.ha,u0,i2,b.p11,jn,mn,gn,band.xx,b.dn,b.sn,b.op1,b.p15,fee,lm,p1,failure,b.p9,b.n3,b.hz]
    · linarith only[band.cc,b.n0,b.p8,lm,b.p11,band.xx,gn,b.p9,p1,b.ha,b.dn,b.p15,cut,b.sn,i0,b.op1,b.s,failure,band.cap,b.p10,fee,jn,u0,b.n3,mn,b.hz]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p15,b.n0,fee,b.s,b.n3,b.p9,b.p14,b.hb,b.op1,p2,b.p11,b.p10,band.cap,b.p17,b.sn,b.bn,band.cc,b.un,jn,b.dn,b.p8,b.tn,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.p10,band.cc,b.dn,b.p15,b.p8,b.p14,b.un,b.p9,jn,mn,cut,b.hb,b.n0,b.short39,fee,b.sn,band.cap,p2,b.tn,b.p11,b.bn,b.n3]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[band.cc,b.un,b.p8,b.p9,fee,b.p15,jn,b.tn,b.s,b.p10,b.dn,b.n0,band.cap,b.op1,p2,b.n1,b.hb,b.p17,b.p11,b.sn,b.hz,b.bn,b.p14]
    rw[max_eq_right cut] at fee
    linarith only[jn,b.p11,b.bn,b.p8,mn,fee,b.n0,b.hb,b.p10,b.op1,b.p15,b.tn,b.un,band.cap,p2,b.p14,band.cc,b.dn,b.sn,b.n1,b.p9,cut,b.hz]

end
section
theorem activeE32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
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
      · linarith only[roof,mn,i2,b.p13,p0,band.cc,b.un,b.r6,b.dn,b.cor,b.s,ri,b.ixn,b.tn,i0,b.op2,b.p9,b.p16,b.p11,b.hz,b.p8]
      · linarith only[band.cc,b.tn,b.ixn,b.n1,i2,b.p8,b.short39,b.dn,b.p9,b.un,roof,b.r6,le,b.p13,b.p11,ri,p0,mn,b.p16,b.cor]
      · linarith only[i2,b.ixn,b.dn,b.p13,b.r6,b.un,b.op2,le,ri,roof,band.cc,b.p11,b.p9,mn,b.tn,p1,b.cor,p0,b.p16,b.hz,b.p17]
      · linarith only[b.p11,b.dn,le,roof,p0,p1,b.p17,b.tn,b.p13,b.p9,b.op2,b.un,b.cor,ri,i2,mn,b.r6,b.ixn,b.p16,band.cc,b.hz]
      · linarith only[roof,b.dn,b.p13,b.s,b.tn,b.n3,b.p11,b.op1,i0,ri,b.p16,b.ixn,b.p9,b.r6,p1,band.cc,b.un,mn,b.p8,b.hz]
    unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[p2,a2,b.p16,b.r7,band.cap,p0,b.p11,b.r6,b.p9,b.un,mn,b.n1,b.p13,band.cc,i1,b.ixn,b.tn,b.op1,b.dn,b.hz,b.n3]
    · linarith only[b.cor,b.p17,b.r6,b.op2,band.cc,mn,b.tn,b.ixn,a2,b.p13,ri,b.p11,b.dn,b.p16,b.p9,b.un,i2,p0,b.s,i0,b.hz]
    · linarith only[a2,i2,b.un,b.tn,b.r6,band.cc,b.p13,p2,mn,b.p16,p0,b.n1,b.p17,b.ixn,b.p11,b.p9,b.dn,band.cap,b.op3,b.n3,b.hz]
    · linarith only[b.ixn,p2,b.p9,b.p13,b.n3,b.n1,band.cap,a2,b.r7,p1,b.p16,b.dn,b.r6,b.p11,i0,b.op1,b.un,b.tn,band.cc,mn,b.hz]
    · linarith only[b.p16,b.p13,b.tn,p2,mn,band.cap,b.n1,b.r6,p1,b.op1,b.ixn,b.n3,b.r7,b.dn,b.un,b.p11,a2,band.cc,b.p9,i0,b.hz]
    · linarith only[band.cc,b.n1,b.ixn,mn,b.n3,b.op1,b.r7,b.un,b.dn,b.s,b.p16,b.p13,p2,band.cap,b.p9,p1,b.tn,i0,b.p11,b.r6,b.hz]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[p0,b.ht,b.p16,failure,roof,band.cc,b.p15,b.p13,gn,jn,b.p8,b.ha,b.dn,b.p11,b.n3,ln,b.sn,band.cap,b.op1,i2,u0,b.p10,b.n0,mn,b.p9,b.s]
      · linarith only[jn,mn,gn,b.n0,b.p10,b.sn,b.p9,b.n1,i0,b.p16,p2,i2,b.ha,b.p11,band.cc,b.op1,roof,b.p13,b.n3,b.p15,b.p8,b.un,p0,failure,b.hz,b.dn]
      · linarith only[b.p10,roof,b.sn,b.n0,gn,b.p15,b.op1,ln,mn,band.cc,failure,b.p8,b.p11,b.p9,u0,b.dn,p1,b.p13,i2,b.cor,p0,jn,b.ha,b.p16,b.s,b.hz]
      · linarith only[b.n0,b.p15,b.p16,b.p9,le,gn,roof,b.p8,b.p11,ln,band.cc,u0,i2,i1,mn,b.sn,b.dn,b.p10,jn,b.ht,b.op2,b.p13,p0,b.ha,failure,b.n3]
      · linarith only[b.n0,b.sn,b.p15,b.p8,gn,roof,b.p13,b.ht,b.op1,i2,mn,b.p10,failure,p1,b.p16,ln,b.n3,b.p11,jn,p0,b.dn,u0,band.cc,b.ha,b.p9,p3]
      · linarith only[b.p9,b.un,b.n0,b.p8,b.sn,gn,jn,i0,b.p13,mn,b.dn,b.r6,roof,p1,b.p16,b.p11,b.op1,band.cc,lm,failure,b.ha,b.n3,b.s,b.hz]
    unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[p0,jn,b.ht,u0,b.r6,b.p16,b.n3,ln,band.cc,i2,mn,b.dn,b.s,b.p11,b.p9,a2,failure,b.ixn,b.p17,gn,b.p13,b.n0,b.op1,band.cap]
    · linarith only[b.un,b.r6,p0,b.p13,jn,i2,b.p11,p2,b.p16,b.dn,gn,i0,b.p17,failure,band.cc,a2,b.n3,b.p9,b.op1,mn,b.n0,b.n1,b.p8,b.hz]
    · linarith only[b.p13,gn,p0,b.p17,b.p16,b.r6,jn,u0,failure,a2,b.n3,b.n0,i1,mn,band.cc,ln,b.dn,b.p11,b.p9,i2,b.ixn,b.hz,b.op1,b.s]
    · linarith only[b.p16,b.n3,a2,b.p13,b.p8,band.cc,u0,gn,failure,i2,p1,b.dn,p3,ln,p0,jn,b.r6,a0,b.p12,b.r1,b.p11,b.op1,b.p9,b.n0,b.hz]
    · linarith only[p0,b.p9,b.n0,a0,failure,b.p13,b.p8,band.cc,b.ht,b.r6,ln,b.op1,a2,jn,b.p12,u0,b.p11,b.p16,b.n3,p3,gn,p1,i2,b.dn,b.p17]
    · linarith only[b.n3,band.cap,b.n0,b.ha,b.p9,band.cc,b.dn,b.p11,b.r7,p1,b.tn,i0,b.un,a2,gn,jn,b.p13,b.p16,b.bn,failure,p2,b.r6,b.sn,mn,b.op1]
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.hz,b.n3,b.s,b.p14,jt,b.p13,gn,b.dn,b.n0,b.r6,lm,b.ha,i2,b.tn,b.op1,failure,b.p16,b.un,b.sn,mn,b.bn,b.r7,p3,b.p11,band.cc]
    · linarith only[failure,lm,b.dn,b.p9,b.ixn,gn,b.r6,i2,b.tn,b.p11,b.r7,p2,p3,mn,band.cc,b.op1,b.n0,b.un,b.n3,i0,b.p16,b.p13,b.hz,b.p17]
    · linarith only[b.tn,gn,b.p13,b.un,b.r6,b.p16,b.n0,failure,b.n3,b.p11,b.p17,b.op1,b.r7,b.dn,mn,i2,b.p9,lm,p3,p2,b.ixn,i0,band.cc,b.hz]
    · linarith only[b.un,failure,b.dn,p3,b.r6,band.cc,p1,b.n0,i2,jt,b.ha,mn,b.tn,b.n3,lm,b.sn,b.p17,b.p13,b.r7,gn,b.cor,b.op1,b.p11,b.hz,b.p16]
    · linarith only[b.dn,b.p17,b.n0,b.tn,b.p9,b.p13,p2,b.op1,b.r6,p3,b.p11,band.cc,i2,mn,b.p16,b.un,b.ixn,i0,jn,b.r7,b.n3,b.hz]
    · linarith only[b.un,b.dn,lm,b.sn,b.p17,jt,p1,gn,band.cap,i0,b.p16,band.cc,p2,b.r0,b.p11,mn,b.n0,failure,b.ha,b.hm,b.op1,b.r7,b.p13,b.n3,b.ht]
  · linarith only[mn,b.n1,b.p11,b.dn,band.cap,jn,b.p14,p2,b.r7,b.tn,b.p16,b.n0,band.cc,b.bn,b.un,b.p13,b.p17,b.op1,b.p8,b.ixn,b.p9,b.hz]

end
section
theorem activeP64y60 {P:ℤ} (hp:64≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.r6,fee,b.dn,b.op1,b.p15,band.cap,mn,p1,b.p14,b.s,b.p16,pp,band.cc,b.sn,b.un,band.xx,b.ht,b.ha,b.p11,b.p10,b.p9,b.p8,b.n1,b.n0]
    rw[max_eq_right cut] at fee
    linarith only[b.p15,band.cc,p1,b.ht,fee,band.cap,b.s,b.dn,b.hb,b.sn,b.op3,b.un,b.n0,b.p8,mn,b.n1,band.xx,pp,b.p11,b.op1,b.ha,b.p17,b.hz]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.s,p1,band.xx,b.p15,fee,b.p8,b.n3,mn,band.cc,b.p16,band.cap,b.r6,b.n1,b.p11,pp,b.tn,b.short39,b.p10,b.ixn,b.un,b.p9,b.dn]
    rw[max_eq_right cut] at fee
    linarith only[mn,b.p10,fee,band.xx,p1,b.p8,b.dn,cut,pp,b.n3,b.p15,b.p9,b.short39,b.un,b.tn,b.n1,band.cc,b.s,b.p11,band.cap]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p16,b.dn,b.p17,b.s,pp,b.tn,band.cc,b.n1,b.r6,mn,b.p10,b.un,b.short39,band.xx,b.p15,band.cap,b.cor,b.p11,fee,b.p9,b.ixn,b.p14,p0]
    rw[max_eq_right cut] at fee
    linarith only[b.n1,p2,p0,fee,b.dn,b.p8,band.cap,b.n3,b.p9,b.un,band.cc,b.s,mn,b.p11,pp,b.p14,b.p10,b.tn,b.p15,band.xx,cut,b.op1]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p9,b.n3,b.tn,b.dn,jn,b.p17,failure,gn,pp,b.p10,b.op2,band.xx,band.cc,b.p16,b.sn,b.p15,mn,b.r6,band.cap,b.ha,b.n0,fee,p0,b.p14,b.hz,b.s,b.p11,u0]
    rw[max_eq_right cut] at fee
    linarith only[b.bn,b.cor,mn,jn,b.n0,b.p8,lm,fee,b.s,b.tn,b.p15,u0,b.p14,band.xx,pp,gn,b.p10,b.sn,b.p11,band.cc,band.cap,b.p17,b.dn,b.ha,failure,p0]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.p16,pp,b.ha,b.sn,b.n3,failure,lm,b.op1,b.r6,band.cc,b.p17,b.p15,p2,b.bn,b.cor,b.un,b.p11,band.cap,b.p14,fee,b.p9,jt,b.dn,b.hb,gn,b.hz,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.op1,b.n0,b.un,b.hb,jt,fee,p2,pp,b.tn,b.p15,gn,band.cap,lm,b.sn,b.p11,failure,b.p8,b.bn,b.p17,band.cc,band.xx,b.p14,b.ha,b.n3,b.dn,b.hz,mn]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hb,failure,b.p11,b.n0,p2,lm,b.ha,b.op1,b.bn,b.sn,b.p15,b.p9,pp,b.r6,band.cap,b.p14,b.dn,band.xx,jt,fee,b.p8,gn,band.cc,b.cor,b.un,b.n1,b.p16,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.un,b.n0,b.p15,pp,gn,b.tn,b.p8,p2,b.sn,lm,b.hb,jt,b.p17,mn,failure,band.xx,fee,b.n1,b.p11,b.op1,b.p14,b.ha,b.dn,band.cap,b.p9,band.cc,b.hz]

end
section
theorem activeG128y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.p9,b.ha,band.cap,band.cc,b.p15,b.op1,b.p10,p1,mn,b.op3,band.xx,b.p8,b.un,b.s,b.r6,b.sn,b.p11,b.p16,b.dn,fee,b.hz,b.n1]
    rw[max_eq_right cut] at fee
    linarith only[b.p11,b.n1,b.p15,b.dn,b.un,b.op1,mn,band.xx,b.r4,b.p10,b.p9,b.op3,p1,band.cap,band.cc,b.cor,fee,b.n0,b.p8,b.p17,b.hz]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p15,b.n1,b.ixn,fee,band.xx,b.tn,p1,b.p9,b.s,mn,b.r6,b.dn,b.n3,band.cap,b.short39,b.un,b.p17,b.p11,band.cc,b.p16,b.p10]
    rw[max_eq_right cut] at fee
    linarith only[band.cap,band.cc,fee,b.p8,b.n3,cut,b.p15,b.un,b.tn,b.dn,b.s,b.p9,b.short39,mn,b.n1,b.p10,b.p11,band.xx,p1]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p15,b.p10,b.short39,b.p16,b.dn,b.r6,band.xx,b.p14,mn,band.cc,b.p9,b.n0,b.ixn,b.tn,b.p11,b.n3,p0,fee,b.p17,b.s,b.un]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,fee,b.dn,b.p10,b.p15,band.cc,p0,b.p14,b.p11,b.tn,b.p9,band.xx,mn,b.p17,b.cor,b.un,b.s,b.op2,b.p8,b.hz]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[mn,b.p10,p0,band.cap,b.r6,b.op3,b.p11,b.sn,b.dn,lm,b.p9,band.cc,p2,b.p15,b.ha,b.p17,b.n3,u0,gn,failure,b.bn,jn,b.tn,fee,b.p16,b.cor,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,failure,b.p10,b.n3,jn,b.p11,band.cc,band.xx,fee,b.ha,b.hb,gn,u0,p0,mn,b.dn,b.p8,lm,ri,b.bn,b.op1,band.cap,b.sn,b.p14,b.p15,p2]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,lm,b.hb,b.ht,b.p17,p2,b.n3,failure,band.xx,band.cap,gn,mn,b.r6,b.dn,b.sn,fee,b.p15,b.bn,b.un,b.p11,b.ha,b.op1,band.cc,b.p16,jt,b.cor,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.p14,b.s,b.n0,fee,b.tn,b.p15,b.op1,mn,gn,b.p9,band.cap,b.n3,jt,p2,failure,b.sn,b.ha,band.xx,b.p8,lm,b.hb,b.un,band.cc,b.dn,b.p11,b.hz]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,lm,b.hb,b.dn,b.un,b.p8,jt,failure,b.tn,mn,b.p16,b.r6,b.ha,b.p9,fee,gn,b.sn,b.p15,b.op1,b.p11,b.cor,b.n1,band.xx,p2,band.cc,band.cap,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,band.xx,b.p15,b.n1,jt,p2,b.dn,b.p8,failure,fee,ri,b.op1,b.sn,b.p14,mn,band.cap,band.cc,gn,b.ha,b.hb,b.un,b.p11,b.p17,lm,b.bn,b.hz]

end
section
theorem activeG256y60 {P:ℤ} (hp:256≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
  simp only[Fee53] at fee
  constructor
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[band.cap,b.p9,b.n0,b.hb,fee,b.r6,b.ha,b.p17,b.sn,b.p15,b.op1,b.dn,b.p16,b.p14,p1,mn,band.xx,band.cc,b.ht,b.un,pp,b.p11,b.n3,b.n1]
    rw[max_eq_right cut] at fee
    linarith only[b.hb,b.hm,b.n3,b.n1,b.p15,p1,b.un,b.dn,band.cap,mn,b.n0,band.xx,pp,b.sn,b.p8,fee,b.ht,b.ha,b.op1,b.p14,band.cc,b.p11,b.p17]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p11,pp,band.cap,b.ixn,band.xx,b.p14,fee,b.op2,b.r6,p1,b.n3,b.tn,b.n1,b.p9,b.p16,b.un,b.p10,b.p15,band.cc,b.dn,mn,b.p8,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[band.cc,fee,b.dn,b.n1,b.tn,b.n3,b.p11,b.p14,p1,b.un,b.p8,b.p10,b.op2,mn,band.xx,pp,cut,b.p15,band.cap,b.p9,b.hz]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p9,b.p8,band.cap,b.dn,b.p15,band.cc,b.p14,mn,fee,b.bn,b.tn,b.p11,b.s,b.n1,b.un,b.ixn,pp,b.r6,b.p10,b.n0,p0,b.p16,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.dn,b.p15,b.p9,p0,pp,b.p14,b.p11,mn,band.cc,b.tn,cut,b.p8,b.op1,b.p10,fee,b.un,band.cap,b.n1,band.xx,b.s,b.hz]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p10,p0,b.op1,jn,b.n3,b.sn,b.p15,b.p16,failure,b.p9,pp,band.xx,gn,b.ha,u0,b.r6,b.tn,b.p17,b.p11,lm,b.n1,band.cap,fee,mn,b.cor,b.dn,band.cc,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.n3,mn,b.n0,b.n1,b.p14,failure,fee,b.p11,band.cap,b.bn,jn,ri,b.p10,lm,b.dn,band.cc,u0,b.ha,b.p8,p0,pp,band.xx,gn,b.tn,b.p15,b.sn]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.p15,b.p9,band.xx,b.p17,band.cap,b.dn,p0,b.n3,jn,b.r6,b.un,b.op1,b.p10,pp,b.tn,b.p16,b.hz,p1,mn,b.p11,b.p14,fee,b.p8,band.cc]
    rw[max_eq_right cut] at fee
    linarith only[b.n3,b.un,b.p15,b.dn,b.p11,band.cc,band.xx,b.hb,pp,b.tn,b.p8,fee,b.bn,b.p9,mn,b.p10,cut,band.cap,b.p14,jn,b.op3,b.n0,b.hz,p1,b.sn]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.bn,b.tn,b.p8,b.un,band.cc,band.xx,b.dn,failure,fee,lm,gn,mn,p1,b.p11,b.r6,b.n1,band.cap,b.p15,b.p14,b.hb,b.n0,b.p16,b.sn,pp,jt,b.hz,b.p9,b.op1]
    rw[max_eq_right cut] at fee
    linarith only[b.p17,b.n0,b.ha,p1,b.tn,b.sn,b.p11,b.bn,fee,lm,b.hb,failure,b.p14,b.op1,band.cap,gn,b.n1,pp,b.p9,band.cc,b.un,b.p8,b.p15,mn,b.dn,band.xx,b.hz]

end
section
theorem activeF128y60 {P:ℤ} (hp:128≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
    linarith only[b.p8,b.p11,b.p15,b.n1,mn,pp,b.n3,fee,b.un,b.p10,b.tn,b.dn,b.p14,band.cc,p1,band.cap,cut,b.op2,b.p9,b.hz]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[band.cc,b.p14,b.p9,b.n0,b.s,band.xx,p0,b.n3,b.p8,b.un,b.p15,fee,b.dn,b.p17,pp,mn,b.p11,b.tn,b.short39,b.p10]
    rw[max_eq_right cut] at fee
    linarith only[b.n3,b.p15,mn,p0,band.cc,b.un,band.xx,pp,b.dn,b.p10,band.cap,b.p8,b.tn,b.n0,b.p11,b.op1,b.p9,b.s,fee,cut,p1,b.hz]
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
    linarith only[b.n0,cut,b.p8,b.n3,failure,b.p15,gn,b.sn,b.hb,b.op3,b.p9,fee,band.cap,b.un,b.bn,b.tn,lm,b.dn,pp,mn,b.p11,p1,b.ha,b.p14,band.cc,b.hz]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p14,b.n0,b.short39,b.p11,b.un,p1,b.n1,jn,fee,pp,b.sn,b.p17,b.dn,b.tn,b.p10,band.cap,band.cc,b.hb,b.p15,b.p8,b.bn,b.p9,mn]
    rw[max_eq_right cut] at fee
    linarith only[b.n1,b.p15,b.n0,band.cc,p1,b.p8,b.p10,jn,b.p11,b.p9,band.cap,band.xx,b.un,pp,b.sn,b.dn,b.hb,b.op1,b.hz,b.p14,mn,cut,fee,p0,b.tn]

end
section
theorem activeF64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
    linarith only[b.p10,b.tn,band.cap,p1,mn,b.n3,band.cc,b.dn,b.op2,b.un,b.p8,cut,b.n1,b.p9,b.p14,fee,b.p15,b.hz,b.p11]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[fee,b.tn,mn,band.cc,b.p15,b.n1,p1,b.p17,b.un,p0,b.bn,b.p9,b.dn,b.p11,b.p10,b.n3,b.p8,band.cap,b.s]
    rw[max_eq_right cut] at fee
    linarith only[band.cc,b.n1,b.bn,b.p9,mn,b.p11,b.s,p1,p0,cut,band.cap,b.p10,b.tn,fee,b.p15,b.p8,b.dn,b.n3,b.un]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[mn,b.p15,jn,gn,b.bn,b.p14,b.p10,b.p11,u0,b.ha,lm,p0,band.cc,b.n0,b.p8,fee,b.cor,b.s,b.sn,b.op1,b.p17,b.hz,b.p9,failure]
    rw[max_eq_right cut] at fee
    linarith only[b.p9,band.cc,p0,b.n0,b.cor,jn,b.short39,u0,b.sn,b.p15,fee,b.p8,b.p14,failure,b.p11,mn,cut,b.ha,lm,gn,b.p10,b.s,b.bn]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p11,mn,b.p10,p1,b.hb,b.sn,b.tn,band.cap,b.n3,band.cc,b.op1,b.un,failure,b.p17,b.dn,b.p15,fee,gn,b.p9,b.n1,lm,b.n0,p0,b.p8,b.hz]
    rw[max_eq_right cut] at fee
    linarith only[b.sn,b.bn,b.p11,b.p10,b.p9,b.p15,b.dn,fee,mn,b.p14,b.n3,jn,b.short39,b.n0,band.cap,p1,b.hb,cut,b.tn,b.un,band.cc,b.p8]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.un,failure,lm,band.cap,b.p15,b.p10,b.p11,mn,b.op1,p0,band.cc,b.dn,p1,b.n0,b.p17,fee,b.p8,b.p9,b.sn,b.n3,b.hz,b.tn,gn,b.n1,b.hb]
    rw[max_eq_right cut] at fee
    linarith only[b.p9,b.p14,b.n1,b.tn,b.sn,b.un,b.p15,b.p8,b.p11,p1,band.cap,jn,b.dn,b.p10,cut,mn,band.cc,b.bn,fee,b.short39,b.hb,b.n0]

end
section
theorem activeA32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
  simp only[Fee53] at fee
  constructor
  · linarith only[b.dn,b.un,b.p8,p2,b.p17,band.cc,b.cor,mn,b.hb,b.p15,b.p11,b.ht,b.op1,fee,b.p9,b.ha,b.n0,b.n1,b.sn,b.n3]
  · linarith only[p2,b.n3,b.p9,band.cc,b.p10,mn,b.p15,fee,b.dn,b.p8,b.p11,b.un,b.n1,b.s,b.op3,b.short39,b.tn,b.p17]
  · intro db0 dt0 du0 ix0
    linarith only[b.p15,b.p9,b.dn,b.un,p1,p0,b.p8,band.cc,b.p10,mn,b.s,band.cap,b.p17,b.n3,b.tn,fee,band.xx,b.p11,b.bn,b.short39]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.p11,failure,p3,jn,b.p10,b.n0,b.ha,b.p9,b.p15,i2,band.cc,u0,b.tn,b.p8,b.n1,fee,b.s,gn,b.p14,mn,b.p17,b.sn,lm,b.n3]
    · linarith only[b.n0,b.cor,p2,i2,b.dn,b.p9,b.n1,p3,b.s,b.tn,b.p17,b.ha,mn,b.p15,b.p10,b.p11,b.op3,fee,b.sn,b.p8,band.cc,jn,gn,failure,b.hz]
    · linarith only[fee,ln,b.p15,b.ixn,b.un,p2,b.p8,i2,b.dn,b.op1,band.cc,jn,b.p11,b.n1,i1,b.tn,i3,b.p9,p3,b.n3,failure,b.p17,b.p10,b.hz]
    · linarith only[b.n1,band.xx,i2,fee,u0,p1,b.p15,gn,mn,b.p11,p3,failure,b.p17,b.sn,b.p9,b.n3,jn,b.p10,b.tn,b.ha,ri,b.n0,band.cc,lm,b.p8]
    · linarith only[b.p8,gn,b.n0,mn,fee,b.n1,jn,failure,band.xx,b.sn,lm,u0,p3,b.p9,b.p10,p1,b.p15,i2,b.ha,b.n3,ri,b.tn,band.cc,b.p11,b.p17]
    · linarith only[b.p9,fee,band.cc,b.n0,mn,b.p17,b.sn,failure,b.p10,b.dn,p2,b.p11,i0,b.tn,band.xx,b.ha,p1,gn,b.bn,b.p8,b.n3,b.p15,jn,b.op3,band.cap,u0]
  · linarith only[b.n0,b.p11,b.tn,b.s,p2,b.bn,b.p15,b.op3,band.cc,b.un,b.n3,fee,b.p10,b.hb,b.sn,mn,b.p9,b.dn,b.p8,jn,b.p17,b.hz]
  · linarith only[b.p11,jn,b.n0,b.op1,fee,b.p8,band.cc,b.un,b.n1,p2,b.dn,b.s,b.hb,mn,b.tn,b.p9,b.bn,b.p17,b.sn,b.p15,b.p10,b.hz]

end
section
theorem activeE64y60 {P:ℤ} (hp:64≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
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
    · linarith only[mn,b.r6,band.cc,b.p16,b.ixn,b.s,b.short39,b.un,b.tn,roof,b.dn,b.p14,b.p13,b.p17,b.cor,b.p9,b.p11,b.op3,p0,b.n0]
    unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    linarith only[b.p13,p0,b.ixn,mn,b.n0,b.un,p2,a2,b.r6,b.n3,b.p9,b.dn,b.bn,band.cc,b.p11,b.p17,b.op1,b.s,b.tn,b.p16]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    · linarith only[b.p16,b.p15,jn,b.op1,failure,b.hb,b.p11,b.tn,b.n0,b.p9,b.hz,band.cc,b.p13,b.n3,b.sn,b.ha,mn,roof,b.un,p3,gn,b.dn,lm,b.p8]
    unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    linarith only[b.p17,b.sn,b.n1,b.n3,b.dn,mn,b.p12,b.p14,b.cor,gn,band.cc,b.ha,jn,b.p11,lm,failure,p3,b.op1,a0,b.un,b.p13,b.p16,a2,b.r6,b.hz]
  · linarith only[b.ha,b.p16,b.op1,b.un,b.r7,lm,b.p17,b.p9,b.p13,b.r6,gn,b.n3,b.p11,band.cc,b.cor,b.tn,failure,mn,b.dn,jt,b.sn,b.hz,p2,b.n0]
  · linarith only[b.s,b.ha,b.dn,b.p9,gn,failure,mn,b.p11,b.p17,b.p13,b.n0,b.r6,b.un,jt,p2,lm,band.cc,b.n1,b.r7,b.op3,b.p16,b.tn,b.sn,b.hz]

end
section
theorem activeA64y60 {P:ℤ} (hp:64≤P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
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
  · linarith only[fee,b.s,b.p14,b.n0,b.p8,b.op1,pp,b.ha,p1,mn,b.p9,b.hb,b.p11,b.p15,band.cc,b.ht,b.un,b.sn,b.p17,b.n1,b.hz]
  · linarith only[b.p9,pp,b.n3,b.un,b.n1,b.p8,b.p15,band.cc,b.tn,mn,b.op2,fee,p1,b.p10,b.s,b.dn,b.p17,b.p11,b.hz]
  · intro db0 dt0 du0 ix0
    linarith only[b.p8,b.op1,b.p15,fee,b.un,b.n3,p0,b.p11,b.p10,band.cc,b.s,pp,b.n0,b.p17,mn,p2,b.tn,b.p9,b.dn,band.cap,b.hz]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · linarith only[b.n1,band.cc,failure,mn,pp,b.p11,b.dn,gn,b.cor,ri,b.tn,fee,u0,b.p17,b.sn,p3,jn,b.p9,b.ha,b.p10,b.n0,band.xx,b.p8,b.p14,b.p15]
  · linarith only[b.ha,b.s,jt,b.dn,b.sn,fee,b.p17,failure,band.cc,p2,b.n3,b.p11,b.un,b.p8,b.n0,mn,b.p15,pp,b.short39,b.tn,lm,b.op3,b.p10,gn,band.cap,b.hz]
  · linarith only[b.n0,band.cc,b.dn,b.hb,b.p8,b.cor,mn,band.cap,b.bn,b.p11,b.p9,b.p15,pp,failure,p2,b.un,b.n1,b.sn,jt,fee,gn,b.p17,lm,b.hz,b.ha,b.op1]

end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
theorem spend60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
  (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
  (pr:Strong53 x z db (2*dt+du) back dt):
   Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,_,w⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·exfalso
  refine early60 (back:=back) mv.core.plain53 ri le ?_
  obtain ⟨low,⟨c,h⟩|⟨c,h⟩⟩:=early
  ·exact ⟨low,.inl ⟨c,by linarith only[h,mv.dn,mv.tn,mv.un]⟩⟩
  exact ⟨low,.inr ⟨c,by linarith only[h,mv.dn,mv.tn,mv.un]⟩⟩
 ·cases m with
  | g =>
   have split:P=32∨P=64∨P=128∨256≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|rfl|hp
   ·exact activeG32y60 mv bound ri le w
   ·exact activeG64y60 mv bound ri le w
   ·exact activeG128y60 mv bound ri le w
   exact activeG256y60 hp mv bound ri le w
  | f =>
   have split:P=32∨P=64∨128≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|rfl|hp
   ·exact activeF32y60 mv bound ri le w
   ·exact activeF64y60 mv bound ri le w
   exact activeF128y60 hp mv bound ri le w
  | p =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact activeP32y60 mv bound ri le w
   exact activeP64y60 hp mv bound ri le w
  | a =>
   have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
   rcases split with rfl|hp
   ·exact activeA32y60 mv bound ri le w
   exact activeA64y60 hp mv bound ri le w
  | even => exact (ne rfl).elim
 have split:P=32∨64≤P:=by unfold Levels53 at lev;omega
 rcases split with rfl|hp
 ·exact activeE32y60 mv bound ri le w
 exact activeE64y60 hp mv bound ri le w
