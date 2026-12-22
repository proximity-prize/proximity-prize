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
set_option maxHeartbeats 49000000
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
      linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.p17,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.ixn,band.cap,p2,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.hb,b.r4,mn,cut,band.cap,p2,band.cc,fee,band.xx]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.cor,b.op1,b.dn,b.tn,b.un,b.ixn,band.cap,b.r6,p2,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,cut,band.cap,p2,band.cc,fee,band.xx]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p0,p1,p2,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,mn,cut,band.cap,p0,p1,p2,band.cc,fee,band.xx]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.r0,b.r4,mn,band.cap,u0,jn,lm,gn,b.r6,failure,p0,p2,band.cc,fee,band.xx,i0,i1,i2]
      · linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.p17,b.op1,b.un,b.sn,b.ht,b.ha,b.ixn,mn,u0,jn,lm,gn,failure,p0,p2,band.cc,fee,band.xx,i0,i1,i2]
      · linarith only[b.n0,b.n1,b.p10,b.p15,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.hm,b.ixn,u0,jn,lm,gn,failure,p0,p2,band.cc,fee,band.xx,i0,i1,i2,i3]
      · linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,mn,u0,jn,lm,gn,b.r6,failure,p1,p2,band.cc,fee,band.xx,i0,i1,i2,i3]
      · linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,mn,u0,jn,lm,gn,b.r6,failure,p1,p2,band.cc,fee,band.xx,i0,i1,i2,i3]
      · linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.p17,b.op1,b.dn,b.sn,b.ht,b.hb,b.r0,b.r4,mn,band.cap,u0,jn,lm,gn,b.r6,failure,p1,p2,band.cc,fee,band.xx,i0]
    rw[max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.n0,b.n1,b.p9,b.p15,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,mn,cut,band.cap,u0,jn,lm,gn,failure,p0,p2,band.cc,fee,band.xx,i0,i1,i2]
    · linarith only[b.n0,b.n1,b.p9,b.p15,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,mn,cut,u0,jn,lm,gn,failure,p0,p2,band.cc,fee,band.xx,i0,i1,i2]
    · linarith only[b.n0,b.n1,b.p9,b.p15,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,mn,cut,u0,jn,lm,gn,failure,p0,p2,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.n0,b.n1,b.p9,b.p15,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,mn,cut,u0,jn,lm,gn,failure,p1,p2,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.n0,b.n1,b.p9,b.p15,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,mn,cut,u0,jn,lm,gn,failure,p1,p2,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.dn,b.ht,b.ixn,b.r4,mn,cut,band.cap,u0,jn,lm,gn,failure,p1,p2,band.cc,fee,band.xx,i0]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r4,band.cap,jt,jo,lm,gn,b.r6,failure,p1,p2,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.p9,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,b.sn,b.ht,b.hb,b.ixn,b.r4,mn,cut,band.cap,jt,jo,lm,gn,failure,p0,p2,band.cc,fee,band.xx]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p9,b.p11,b.p14,b.p15,b.p16,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r4,band.cap,jt,jo,ln,lm,gn,b.r6,failure,p1,p2,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.p9,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r4,mn,cut,band.cap,jt,jo,ln,lm,gn,failure,p0,p2,band.cc,fee,band.xx]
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
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.op1,b.dn,b.un,b.ht,b.ixn,b.r0,band.cap,mn,b.r6,b.r7,p2,band.cc]
  · linarith only[b.hz,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,ri,band.cap,mn,b.r6,b.r7,p2,band.cc]
  · intro db0 dt0 du0 ix0
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    · linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,roof,band.cap,mn,p0,p1,p2,band.cc]
    unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    linarith only[b.hz,b.n1,b.n3,b.p9,b.p11,b.p12,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,a0,a1,a2,band.cap,mn,p0,p1,p2,band.cc]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.dn,b.ht,b.ixn,b.r0,roof,band.cap,mn,u0,jn,ln,lm,gn,failure,p0,p3,band.cc,i0,i1,i2]
      · linarith only[b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.dn,b.ht,b.ixn,b.r0,roof,mn,u0,jn,ln,lm,gn,failure,p0,p3,band.cc,i0,i1,i2]
      · linarith only[b.n1,b.p8,b.p13,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,roof,mn,u0,jn,ln,lm,gn,failure,p0,p3,band.cc,i0,i1,i2,i3]
      · linarith only[b.n1,b.p8,b.p13,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,roof,mn,u0,jn,ln,lm,gn,failure,p0,p3,band.cc,i0,i1,i2,i3]
      · linarith only[b.n1,b.p8,b.p10,b.p13,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r0,roof,mn,u0,jn,ln,lm,gn,failure,p0,p1,p3,band.cc,i0,i1,i2,i3]
      · linarith only[b.n0,b.n1,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,b.r0,b.r4,roof,band.cap,mn,jn,lm,gn,failure,p1,p2,band.cc,i0]
    unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.n0,b.p13,b.p16,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r0,a0,a1,a2,band.cap,mn,u0,jn,jo,ln,gn,failure,p0,p3,band.cc,i0,i1,i2]
    · linarith only[b.n0,b.p9,b.p13,b.p16,b.p17,b.op1,b.dn,b.ht,b.ixn,b.r0,a0,a1,a2,mn,u0,jn,jo,ln,gn,failure,p0,p3,band.cc,i0,i1,i2]
    · linarith only[b.n0,b.p9,b.p13,b.p16,b.p17,b.op1,b.dn,b.ht,b.ixn,b.r0,a0,a1,a2,mn,u0,jn,jo,ln,gn,failure,p0,p3,band.cc,i0,i1,i2,i3]
    · linarith only[b.n0,b.n1,b.p9,b.p13,b.p16,b.p17,b.op1,b.dn,b.ht,b.ixn,b.r0,a0,a1,a2,u0,jn,ln,gn,failure,p0,p3,band.cc,i0,i1,i2,i3]
    · linarith only[b.n0,b.n1,b.p9,b.p13,b.p16,b.p17,b.op1,b.dn,b.ht,b.ixn,b.r0,a0,a1,a2,mn,u0,jn,ln,gn,failure,p0,p1,p3,band.cc,i0,i1,i2,i3]
    · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,a0,a1,a2,band.cap,mn,jn,jo,lm,gn,failure,p1,p2,band.cc,i0]
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.n3,b.p9,b.p13,b.p16,b.op1,b.bn,b.dn,b.un,b.ht,b.ixn,b.r0,band.cap,mn,jt,ln,lm,gn,b.r6,b.r7,failure,p2,p3,band.cc,i0,i1,i2]
    · linarith only[b.n3,b.p9,b.p13,b.p16,b.op1,b.bn,b.dn,b.un,b.ht,b.ixn,b.r0,mn,jt,ln,lm,gn,b.r6,b.r7,failure,p2,p3,band.cc,i0,i1,i2]
    · linarith only[b.n3,b.p9,b.p13,b.p16,b.op1,b.bn,b.dn,b.un,b.ht,b.ixn,b.r0,jt,ln,lm,gn,b.r6,b.r7,failure,p2,p3,band.cc,i0,i1,i2,i3]
    · linarith only[b.n3,b.p9,b.p13,b.p16,b.op1,b.bn,b.dn,b.un,b.ht,b.ixn,b.r0,jt,ln,lm,gn,b.r6,b.r7,failure,p2,p3,band.cc,i0,i1,i2,i3]
    · linarith only[b.p9,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.ht,b.ixn,b.r0,mn,jt,jo,ln,lm,gn,b.r6,b.r7,failure,p1,p2,p3,band.cc,i0,i1,i2,i3]
    · linarith only[b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,band.cap,mn,jt,jo,ln,lm,gn,b.r6,b.r7,failure,p1,p2,band.cc,i0]
  · linarith only[b.p11,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,band.cap,mn,jt,jo,ln,lm,gn,b.r6,b.r7,failure,p1,p2,p3,band.cc]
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
      linarith only[b.n0,b.n1,b.p9,b.p11,b.p15,b.p16,b.s,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,mn,band.cap,b.r6,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p11,b.p15,b.s,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r4,mn,cut,band.cap,p1,band.cc,fee,band.xx,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.short39,b.cor,b.op1,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.cor,b.op1,b.dn,b.tn,b.un,mn,cut,band.cap,p1,band.cc,fee,band.xx,pp]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.cor,b.op1,b.dn,b.tn,b.un,b.ixn,band.cap,b.r6,p0,p1,p2,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,cut,band.cap,p0,p1,p2,band.cc,fee,band.xx,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.n1,b.p10,b.p15,b.p16,b.p17,b.cor,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r0,mn,band.cap,u0,jn,lm,gn,b.r6,failure,p0,p2,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.cor,b.op1,b.dn,b.ht,b.ixn,b.r0,mn,cut,band.cap,u0,jn,lm,gn,failure,p0,p2,band.cc,fee,band.xx,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.cor,b.op1,b.dn,b.un,b.ht,b.r4,band.cap,jt,jo,ln,lm,gn,b.r6,failure,p1,p2,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.p10,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,mn,cut,band.cap,jt,jo,ln,lm,gn,failure,p1,p2,band.cc,fee,band.xx,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p8,b.p9,b.p14,b.p15,b.p16,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,band.cap,jt,jo,ln,lm,gn,b.r6,failure,p0,p2,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p9,b.p10,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,mn,cut,band.cap,jt,jo,ln,lm,gn,failure,p0,p2,band.cc,fee,band.xx,pp]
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
      linarith only[b.n0,b.n1,b.p9,b.p15,b.p16,b.s,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.r0,mn,band.cap,b.r6,p1,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.s,b.cor,b.op1,b.dn,b.un,b.ht,b.ixn,b.r4,mn,cut,band.cap,p1,band.cc,fee,band.xx]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.short39,b.cor,b.op1,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p1,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.short39,b.cor,b.op1,b.dn,b.tn,b.un,mn,cut,band.cap,p1,band.cc,fee,band.xx]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.cor,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p0,p2,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,ri,mn,band.cap,p0,p2,band.cc,fee,band.xx]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n1,b.p8,b.p9,b.p15,b.p16,b.cor,b.op1,b.dn,b.tn,b.sn,b.ht,b.hb,b.ixn,b.r0,mn,band.cap,u0,jn,lm,gn,b.r6,failure,p0,p2,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.op1,b.dn,b.tn,b.sn,b.ht,b.ha,b.hm,ri,mn,u0,jn,lm,gn,failure,p0,band.cc,fee,band.xx]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,mn,band.cap,jt,jo,ln,lm,gn,b.r6,failure,p1,p2,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.p10,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,ri,mn,band.cap,jt,jo,ln,lm,gn,failure,p0,p2,band.cc,fee,band.xx]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p8,b.p10,b.p15,b.p16,b.p17,b.cor,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,mn,band.cap,jt,jo,ln,lm,gn,b.r6,failure,p2,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p9,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,ri,mn,band.cap,jt,jo,ln,lm,gn,failure,p0,p2,band.cc,fee,band.xx]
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
      linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.hb,b.r0,b.r4,mn,band.cap,b.r6,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.hb,b.r0,b.r4,mn,cut,band.cap,p1,band.cc,fee,band.xx,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,cut,band.cap,p1,band.cc,fee,band.xx,pp]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.cor,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p0,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,ri,mn,band.cap,p0,p1,band.cc,fee,band.xx,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n1,b.p8,b.p11,b.p15,b.p16,b.cor,b.op1,b.dn,b.sn,b.ht,b.ha,b.hb,b.ixn,mn,band.cap,u0,jn,ln,lm,gn,b.r6,failure,p0,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p11,b.p14,b.p15,b.op1,b.tn,b.sn,b.ht,b.ha,b.hb,b.ixn,ri,mn,band.cap,u0,jn,lm,gn,failure,p0,band.cc,fee,band.xx,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p9,b.p15,b.p16,b.p17,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.hb,b.r0,b.r4,mn,band.cap,jt,jo,ln,lm,gn,b.r6,failure,p0,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p9,b.p11,b.p15,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.hb,b.r4,mn,cut,band.cap,jt,jo,ln,lm,gn,failure,p0,p1,band.cc,fee,band.xx,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p9,b.p15,b.p16,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r4,mn,band.cap,jt,jo,ln,lm,gn,b.r6,failure,p0,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p9,b.p15,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.hb,b.r0,b.r4,mn,cut,band.cap,jt,jo,ln,lm,gn,failure,p0,p1,band.cc,fee,band.xx,pp]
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
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.r0,mn,band.cap,b.r6,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,mn,cut,band.cap,p1,band.cc,fee,band.xx,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,cut,band.cap,p1,band.cc,fee,band.xx,pp]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.cor,b.op1,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p0,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.cor,b.op1,b.dn,b.tn,b.un,mn,cut,band.cap,p0,p1,band.cc,fee,band.xx,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.cor,b.op1,b.dn,b.sn,b.ht,b.ha,b.r0,mn,band.cap,u0,jn,lm,gn,b.r6,failure,p0,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.op1,b.tn,b.sn,b.ht,b.ha,b.hm,ri,mn,band.cap,u0,jn,lm,gn,failure,p0,p1,band.cc,fee,band.xx,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p9,b.p10,b.p15,b.p17,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.r4,mn,band.cap,jt,jo,ln,lm,gn,failure,p0,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.p15,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r4,mn,cut,band.cap,jt,jo,ln,lm,gn,failure,p0,p1,band.cc,fee,band.xx,pp]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p8,b.p9,b.p15,b.p17,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,mn,band.cap,jt,jo,ln,lm,gn,failure,p0,p1,band.cc,fee,band.xx,pp]
    rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p9,b.p15,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,mn,cut,band.cap,jt,jo,ln,lm,gn,failure,p0,p1,band.cc,fee,band.xx,pp]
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
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.hm,b.r0,mn,band.cap,b.r6,p1,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,mn,cut,band.cap,p1,band.cc,fee,band.xx]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,mn,band.cap,b.r6,p1,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,mn,cut,band.cap,p1,band.cc,fee,band.xx]
  · intro db0 dt0 du0 ix0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.cor,b.op1,b.bn,b.dn,b.tn,b.un,mn,band.cap,p0,p1,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.cor,b.op1,b.bn,b.dn,b.tn,b.un,mn,cut,band.cap,p0,p1,band.cc,fee,band.xx]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.n1,b.p8,b.p10,b.p15,b.p16,b.cor,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r0,mn,band.cap,u0,jn,ln,lm,gn,b.r6,failure,p0,p1,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.n1,b.p8,b.p9,b.p15,b.cor,b.op1,b.dn,b.sn,b.ht,b.hb,b.ixn,b.r0,mn,cut,band.cap,u0,jn,ln,lm,gn,failure,p0,p1,band.cc,fee,band.xx]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p8,b.p10,b.p11,b.p15,b.p16,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,mn,band.cap,jt,jo,ln,lm,gn,b.r6,failure,p0,p1,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.p9,b.p10,b.p15,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,mn,cut,band.cap,jt,jo,ln,lm,gn,failure,p0,p1,band.cc,fee,band.xx]
  · rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    · rw[max_eq_left cut] at fee
      linarith only[b.p8,b.p9,b.p15,b.p17,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,mn,band.cap,jt,jo,ln,lm,gn,failure,p0,p1,band.cc,fee,band.xx]
    rw[max_eq_right cut] at fee
    linarith only[b.p8,b.p9,b.p10,b.p15,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,mn,cut,band.cap,jt,jo,ln,lm,gn,failure,p0,p1,band.cc,fee,band.xx]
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
  simp only[Fee53] at fee
  constructor
  · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p15,b.p17,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,mn,p2,band.cc,fee,band.xx]
  · linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.cor,b.op1,b.dn,b.tn,b.un,mn,p2,band.cc,fee,band.xx]
  · intro db0 dt0 du0 ix0
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,b.dn,b.tn,b.un,band.cap,mn,p0,p1,p2,band.cc,fee,band.xx]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.n0,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,band.cap,mn,u0,jn,jo,lm,gn,b.r6,failure,p0,p2,band.cc,fee,band.xx,i0,i1,i2]
    · linarith only[b.n0,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,mn,u0,jn,jo,lm,gn,b.r6,failure,p0,p2,band.cc,fee,band.xx,i0,i1,i2]
    · linarith only[b.n0,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,mn,u0,jn,jo,lm,gn,b.r6,failure,p0,p1,p2,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.n0,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,mn,u0,jn,jo,lm,gn,b.r6,failure,p1,p2,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.n0,b.p9,b.p15,b.p16,b.op1,b.dn,b.sn,b.ht,b.hb,b.hm,b.ixn,b.r0,mn,u0,jn,jo,lm,gn,b.r6,failure,p1,p2,band.cc,fee,band.xx,i0,i1,i2,i3]
    · linarith only[b.n0,b.p10,b.p15,b.p17,b.op1,b.dn,b.sn,b.ht,b.ha,b.hm,b.ixn,band.cap,mn,u0,jn,jo,lm,gn,failure,p1,p2,band.cc,fee,band.xx,i0]
  · linarith only[b.p10,b.p15,b.p17,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,band.cap,mn,jt,jo,ln,lm,gn,failure,p1,p2,band.cc,fee,band.xx]
  · linarith only[b.n1,b.p10,b.p15,b.p16,b.op1,b.bn,b.un,b.sn,b.ht,b.ha,b.hm,b.ixn,b.r0,band.cap,mn,jt,jo,ln,lm,gn,b.r6,failure,p1,p2,band.cc,fee,band.xx]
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
  constructor
  · linarith only[b.n0,b.p9,b.p13,b.p14,b.p16,b.p17,b.op3,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,le,mn,b.r6,b.r7,p1,band.cc,pp]
  · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.cor,b.ixn,ri,le,mn,b.r6,b.r7,pp]
  · intro db0 dt0 du0 ix0
    rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.cor,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,roof,mn,p0,p2,band.cc,pp]
    unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    linarith only[b.n0,b.n3,b.p9,b.p11,b.p12,b.p13,b.p16,b.cor,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,a0,a1,a2,mn,p0,p2,band.cc,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases mv.roof.cut mv.core.row with roof|⟨a0,a1,a2⟩
    · linarith only[b.n0,b.n1,b.p8,b.p13,b.p15,b.p16,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,roof,mn,jn,lm,gn,failure,p0,p2,band.cc,pp]
    unfold terminalSmall.Predicate33 at a0
    unfold terminalSmall.Predicate35 at a1
    linarith only[b.n0,b.n1,b.p13,b.p16,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r0,b.r1,a0,a1,a2,mn,jn,lm,gn,failure,p0,p2,band.cc,pp]
  · linarith only[b.p9,b.p11,b.p13,b.p16,b.p17,b.cor,b.op1,b.dn,b.un,b.ht,b.r0,mn,jt,jo,ln,lm,gn,b.r6,b.r7,failure,p1,p2,band.cc,pp]
  · linarith only[b.p9,b.p13,b.p16,b.p17,b.cor,b.op1,b.bn,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,mn,jt,jo,ln,lm,gn,b.r6,b.r7,failure,p2,band.cc,pp]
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
  simp only[Fee53] at fee
  constructor
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p17,b.s,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,mn,p1,band.cc,fee,band.xx,pp]
  · linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.cor,b.op1,b.dn,b.tn,b.un,mn,p1,band.cc,fee,band.xx,pp]
  · intro db0 dt0 du0 ix0
    linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.cor,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,band.cap,mn,b.r6,p0,p2,band.cc,fee,band.xx,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.cor,b.op1,b.tn,b.sn,b.ht,b.hb,b.ixn,b.r0,band.cap,mn,u0,jn,lm,gn,b.r6,failure,p0,p2,band.cc,fee,band.xx,pp]
  · linarith only[b.p9,b.p10,b.p15,b.p16,b.cor,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hm,b.r0,band.cap,mn,jt,jo,ln,lm,gn,b.r6,failure,p1,p2,band.cc,fee,band.xx,pp]
  · linarith only[b.n1,b.p8,b.p10,b.p15,b.p16,b.p17,b.cor,b.op1,b.un,b.sn,b.ht,b.ha,b.r0,band.cap,mn,jt,jo,ln,lm,gn,b.r6,failure,p0,p2,band.cc,fee,band.xx,pp]
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4500000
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
