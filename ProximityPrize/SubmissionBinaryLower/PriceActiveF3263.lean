import ProximityPrize.SubmissionBinaryLower.MoveDebitF32w000x63
import ProximityPrize.SubmissionBinaryLower.MoveDebitF32w003x63
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF32y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeF32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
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
  have debitF32w000x:=prices ⟨768041104082,650392994665,-608611887966,173722745219,345973904491,-218041461824,-67345467254,0,104075962265,577025969572,9926167322,287187606212,-249216500304,0,18939140852,0,5781997904⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitF32w000x⟩
  norm_num[Line53.total,Line53.offset] at debitF32w000x
  have debitF32w003x:=prices ⟨703385178617,627811768380,-690066196722,215078097199,355209286038,-570287382135,-89047192618,0,118651037239,782535302784,10375857858,193565227430,-252698193168,0,13736616162,0,6591724291⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitF32w003x⟩
  norm_num[Line53.total,Line53.offset] at debitF32w003x
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.p10,b.sn,b.n0,b.dn,b.p14,b.ht,b.n3,b.p16,b.cor,b.hb,b.p15,b.p9,b.un,b.n1,b.r0,b.r4,b.r6,endcross,band.cap,band.cc,p2,fee]
    · linarith only[b.p8,b.un,b.sn,b.p9,band.cap,b.n3,band.cc,b.dn,short41b,p2,b.p11,b.p15,b.p14,b.p10,b.tn,fee,b.si,b.n1,b.p16,b.cor,b.r6]
    · intro db0 dt0 du0 ix0
      linarith only[b.n1,b.p8,b.p15,b.p10,b.r6,mn,b.p16,b.n0,band.cc,b.bn,p2,q0,b.p9,b.p11,endcross,band.cap,band.xx,q1,fee,db0,dt0,du0,ix0]
    intro j l g jn jt jo ln lm gn gm failure
    refine ⟨?_,?_,?_⟩
    · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[fee,endcross,b.dn,b.hb,b.ht,b.p11,p2,b.sn,b.p15,b.p16,gn,u0,b.p9,still.r0,jn,mn,band.cc,failure,b.p8,ln,b.n0,b.p10,b.n1,debitF32w000x,debitF32w003x,i2]
      · linarith only[b.p17,b.dn,b.n1,b.p15,b.p10,crs3,b.ht,b.sn,b.ha,b.p8,b.n0,b.p9,b.p11,b.n3,u0,mn,band.cc,p0,fee,debitF32w003x,jn,gn,failure,i0,i2]
      · linarith only[b.n0,endcross,b.p11,mn,b.n3,jn,band.cc,b.p10,fee,p2,i0,failure,b.sn,i2,b.p15,b.p8,b.hz,b.p17,b.p9,debitF32w003x,b.ha,b.n1,b.bn,b.dn,gn]
      · linarith only[fee,band.cc,u0,p1,jn,gn,b.p9,b.p15,b.p8,b.n1,b.ha,b.p11,b.n3,b.sn,debitF32w003x,b.p17,band.xx,b.p10,b.n0,b.dn,endcross,mn,failure,i2,i0,b.ht]
      · linarith only[fee,b.s,b.p11,b.dn,gn,i0,i2,endcross,b.p17,u0,b.p15,b.ha,mn,failure,b.n0,b.hz,b.p9,b.n1,ln,b.p10,b.sn,debitF32w003x,jn,b.p8,band.cc]
      · rcases band.long32 rfl with lowtail|high|mass
        · linarith only[i0,lowtail]
        · linarith only[jn,band.xx,b.r4,lm,gn,q1,jo,b.tn,band.cc,b.hb,failure,short41b,b.dn,high,b.p16,b.sn,fee,mn,u0,p2,b.p10,b.p9,band.cap,b.r0,b.p15,still.r0]
        · linarith only[still.r0,jn,b.hb,b.n0,b.sn,i0,band.cc,debitF32w003x,lm,mass,b.p10,short41b,q1,b.p16,b.r4,gn,mn,b.r0,b.p9,b.dn,u0,b.p15,p1,failure,band.xx,fee]
    · linarith only[b.p16,b.p9,b.hb,low,b.bn,fee,short41b,b.dn,b.sn,b.p15,band.cap,b.p14,b.n0,p2,jt,failure,b.un,q1,b.r4,gn,b.r6,b.r0,lm,band.cc,band.xx,b.ha]
    · linarith only[b.r4,jt,fee,b.sn,b.n0,band.cap,b.dn,b.hb,p2,b.p15,b.p9,b.r6,band.cc,b.un,b.p16,q1,failure,b.bn,jo,endcross,lm,b.p14,gn,b.ha,band.xx,b.r0,b.ht]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[mn,b.n0,fee,b.dn,b.n3,cut,b.r4,b.sn,b.p10,b.p9,band.cc,b.n1,b.un,b.ht,b.hb,b.p15,band.cap,b.p14,p2,endcross]
  · linarith only[band.cc,b.p8,b.dn,b.n3,band.cap,mn,fee,b.un,b.n1,b.p15,p2,cut,b.p10,b.p11,b.p14,short41b,b.tn,b.p9]
  · intro db0 dt0 du0 ix0
    linarith only[q1,band.cc,b.p15,b.n1,cut,db0,b.p8,b.p10,b.p9,p2,b.n0,q0,fee,band.cap,du0,band.xx,b.bn,dt0,mn,endcross,b.p11]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[jn,b.sn,b.dn,b.p15,fee,cut,b.ht,b.p8,u0,b.p9,gn,b.hb,band.cc,debitF32w003x,failure,i2,b.p10,p2,endcross,b.p11,ln,debitF32w000x,mn,b.n1,b.n0]
    · linarith only[failure,b.sn,b.p11,b.n1,b.hm,mn,b.p9,b.dn,cut,b.p8,i2,b.hb,band.cc,b.ht,endcross,ln,p2,jn,debitF32w003x,b.p15,gn,b.n0,u0,fee,i0]
    · linarith only[i2,b.n1,b.p10,b.n3,b.p9,band.cc,endcross,b.p8,b.n0,u0,debitF32w003x,i0,gn,fee,b.sn,b.ht,cut,b.p15,jn,b.ha,b.dn,failure,p0,b.p11,mn]
    · linarith only[debitF32w003x,gn,b.ha,p2,jn,ln,b.sn,i0,failure,b.n0,b.dn,mn,fee,b.ht,b.n1,cut,u0,endcross,b.si,b.p11,b.p10,b.p8,b.p15,band.cc,i2]
    · linarith only[b.n1,b.ht,failure,band.cc,endcross,b.dn,p2,b.p8,b.sn,b.p10,b.p15,b.n0,cut,i0,i2,b.p11,b.ha,ln,jn,u0,b.si,fee,mn,debitF32w003x,gn]
    · rcases band.long32 rfl with lowtail|high|mass
      · linarith only[i0,lowtail]
      · linarith only[b.dn,q1,b.hm,high,b.p9,mn,fee,p2,lm,b.sn,failure,b.tn,b.p10,band.xx,jn,b.r4,band.cc,gn,cut,b.n1,band.cap,b.p15,u0,short41b]
      · linarith only[b.dn,jn,b.n0,debitF32w003x,fee,b.p15,gn,cut,lm,band.xx,i0,short41b,u0,b.sn,q1,b.r4,b.p10,failure,b.hm,band.cc,mn,p1,b.p9,mass]
  · linarith only[b.ha,failure,lm,b.sn,b.bn,b.r4,debitF32w003x,b.dn,b.hb,band.cap,b.p9,b.un,fee,b.n0,p2,short41b,jt,low,b.p15,mn,gn,cut,band.cc]
  · linarith only[endcross,p2,band.cc,fee,lm,b.r4,b.n0,mn,b.ht,cut,b.hb,b.un,jo,jt,b.ha,b.p15,b.p9,b.bn,b.dn,failure,gn,band.cap,b.sn,debitF32w000x]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
