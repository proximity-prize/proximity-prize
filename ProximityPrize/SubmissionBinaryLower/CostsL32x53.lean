import ProximityPrize.SubmissionBinaryLower.Faces53
import ProximityPrize.SubmissionBinaryLower.RatesL32x53

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}

theorem capsA32x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2136755220,1143067629,-1230148563,461215011,561717219,-931960102,-113771432,0,293679955,1571567836,5225622,291279358,-494547311,140966529,35532879,0,23494397⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA32_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨1759460682,1309799127,-1234489832,493593558,532983395,-987363403,-123651583,0,233330001,0,5228584,199437623,-447274123,114640687,28366788,16409673,19106757⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA32_1x53⟩⟩
  norm_num [Line53.total] at pay1
  simp only [Fee53] at fee
  rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
  · linarith only [b.p9,b.p10,b.p13,b.p15,b.p16,b.tight42,b.op1,b.dn,b.un,b.ht,b.ixn,band.cap,mn,jj,pay0,b.r6,b.r7,c.f0,c.f2,c.f7,c.f8,c.f14,band.cc,band.xx,fee]
  · linarith only [b.p9,b.p10,b.p13,b.p15,b.p16,b.tight42,b.op1,b.dn,b.un,b.ht,b.ixn,mn,lo,jj,pay0,b.r6,b.r7,c.f0,c.f2,c.f7,c.f8,c.f14,band.cc,band.xx,fee]
  · linarith only [b.p9,b.p10,b.p13,b.p15,b.p16,b.tight42,b.op1,b.dn,b.un,b.ht,b.ixn,mn,lo,jj,pay0,b.r6,b.r7,c.f0,c.f2,c.f7,c.f8,c.f14,band.cc,band.xx,fee]
  · linarith only [b.p9,b.p10,b.p13,b.p15,b.p16,b.tight42,b.op1,b.dn,b.un,b.ht,b.ixn,mn,jj,zz,pay0,b.r6,b.r7,c.f0,c.f2,c.f7,c.f8,c.f14,band.cc,band.xx,fee]
  · linarith only [b.p9,b.p10,b.p13,b.p15,b.p16,b.tight42,b.op1,b.dn,b.un,b.ht,b.ixn,mn,jj,zz,pay0,b.r6,b.r7,c.f0,c.f2,c.f7,c.f8,c.f14,band.cc,band.xx,fee]
  · linarith only [b.n0,b.p9,b.p10,b.p13,b.p15,b.p16,b.s,b.cor,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,lo,pay1,b.r6,b.r7,c.f1,c.f12,band.cc,band.xx,fee]

theorem capsE32x53 (m:Move48 x z ee db dt du ix sl back) (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back) (bad:Miss53 x db dt du ix back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):False:=by
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨3505529766,1868158366,-1776406837,894977154,582737824,-271561637,-856412095,48209867,235109512,76740955,5329838,23818326,150,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE32_0x53⟩⟩
  norm_num [Line53.total] at pay0
  rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
  · cases bad with
    | full jn jt jo ln lm gate lost=>
      unfold Move48.limitCold51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n3,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,ri,band.cap,mn,pay0,b.r6,jt,jo,ln,gate,lost,cc,band.cc,b.n0,b.n1,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r5,b.r7,le,band.zn,jn,lm]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n3,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r1,b.r4,ri,band.cap,pay0,b.r6,b.r7,jt,jo,ln,gate,lost,c1,c3,band.cc,b.n0,b.n1,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r2,b.r3,b.r5,le,mn,band.zn,jn,lm,c2]
    | fold jn jt jo ln lm gn ge gate lost=>
      unfold Move48.limit51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n0,b.p13,b.p16,b.p17,b.op3,b.op1,b.bn,b.un,b.sn,b.ha,b.r0,b.r4,band.cap,mn,pay0,b.r6,jt,jo,ln,gate,gn,ge,lost,cc,band.cc,b.n1,b.n3,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op2,b.en,b.tail,b.dn,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r5,b.r7,ri,le,band.zn,jn,lm]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n0,b.p16,b.p17,b.op3,b.op1,b.bn,b.un,b.sn,b.ha,b.r0,b.r1,b.r4,band.cap,pay0,b.r6,b.r7,jt,jo,ln,gate,gn,ge,lost,c1,c3,band.cc,b.n1,b.n3,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op2,b.en,b.tail,b.dn,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r2,b.r3,b.r5,ri,le,mn,band.zn,jn,lm,c2]
    | trim jn jt jo ln lm sm gate lost=>
      unfold Move48.limit51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n0,b.p13,b.p16,b.p17,b.op3,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,band.cap,mn,pay0,b.r6,jt,jo,ln,gate,lost,cc,band.cc,b.n1,b.n3,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op2,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r5,b.r7,ri,le,band.zn,jn,lm]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n0,b.p16,b.p17,b.op3,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r1,b.r4,band.cap,pay0,b.r6,b.r7,jt,jo,ln,gate,lost,c1,c3,band.cc,b.n1,b.n3,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op2,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r2,b.r3,b.r5,ri,le,mn,band.zn,jn,lm,c2]
  · cases bad with
    | full jn jt jo ln lm gate lost=>
      unfold Move48.limitCold51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n3,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,ri,mn,lo,jj,pay0,b.r6,jt,jo,ln,gate,lost,cc,band.cc,b.n0,b.n1,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r5,b.r7,le,band.cap,band.zn,jn,lm]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n3,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r1,b.r4,ri,lo,jj,pay0,b.r6,b.r7,jt,jo,ln,gate,lost,c1,c3,band.cc,b.n0,b.n1,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r2,b.r3,b.r5,le,band.cap,mn,band.zn,jn,lm,c2]
    | fold jn jt jo ln lm gn ge gate lost=>
      unfold Move48.limit51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n0,b.p13,b.p16,b.p17,b.op3,b.op1,b.bn,b.un,b.sn,b.ha,b.r0,b.r4,mn,lo,jj,pay0,b.r6,jt,jo,ln,gate,gn,ge,lost,cc,band.cc]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n0,b.p16,b.p17,b.op3,b.op1,b.bn,b.un,b.sn,b.ha,b.r0,b.r1,b.r4,lo,jj,pay0,b.r6,b.r7,jt,jo,ln,gate,gn,ge,lost,c1,c3,band.cc]
    | trim jn jt jo ln lm sm gate lost=>
      unfold Move48.limit51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n0,b.p13,b.p16,b.p17,b.op3,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,mn,lo,jj,pay0,b.r6,jt,jo,ln,gate,lost,cc,band.cc]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n0,b.p16,b.p17,b.op3,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r1,b.r4,lo,jj,pay0,b.r6,b.r7,jt,jo,ln,gate,lost,c1,c3,band.cc]
  · cases bad with
    | full jn jt jo ln lm gate lost=>
      unfold Move48.limitCold51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n3,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,ri,mn,lo,jj,pay0,b.r6,jt,jo,ln,gate,lost,cc,band.cc,b.n0,b.n1,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r5,b.r7,le,band.cap,band.zn,jn,lm]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n3,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r1,b.r4,ri,lo,jj,pay0,b.r6,b.r7,jt,jo,ln,gate,lost,c1,c3,band.cc,b.n0,b.n1,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r2,b.r3,b.r5,le,band.cap,mn,band.zn,jn,lm,c2]
    | fold jn jt jo ln lm gn ge gate lost=>
      unfold Move48.limit51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n0,b.p13,b.p16,b.p17,b.op3,b.op1,b.bn,b.un,b.sn,b.ha,b.r0,b.r4,mn,lo,jj,pay0,b.r6,jt,jo,ln,gate,gn,ge,lost,cc,band.cc]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n0,b.p16,b.p17,b.op3,b.op1,b.bn,b.un,b.sn,b.ha,b.r0,b.r4,b.r5,lo,jj,pay0,b.r6,b.r7,jt,jo,ln,gate,gn,ge,lost,c1,c3,band.cc]
    | trim jn jt jo ln lm sm gate lost=>
      unfold Move48.limit51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n0,b.p13,b.p16,b.p17,b.op3,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,mn,lo,jj,pay0,b.r6,jt,jo,ln,gate,lost,cc,band.cc]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n0,b.p16,b.p17,b.op3,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,b.r5,lo,jj,pay0,b.r6,b.r7,jt,jo,ln,gate,lost,c1,c3,band.cc]
  · cases bad with
    | full jn jt jo ln lm gate lost=>
      unfold Move48.limitCold51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n3,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,ri,mn,lo,jj,pay0,b.r6,jt,jo,ln,gate,lost,cc,band.cc,b.n0,b.n1,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r5,b.r7,le,band.cap,band.zn,jn,lm]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n3,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r1,b.r4,ri,lo,jj,pay0,b.r6,b.r7,jt,jo,ln,gate,lost,c1,c3,band.cc,b.n0,b.n1,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r2,b.r3,b.r5,le,band.cap,mn,band.zn,jn,lm,c2]
    | fold jn jt jo ln lm gn ge gate lost=>
      unfold Move48.limit51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n0,b.p13,b.p16,b.p17,b.op3,b.op1,b.bn,b.un,b.sn,b.ha,b.r0,b.r4,mn,lo,jj,pay0,b.r6,jt,jo,ln,gate,gn,ge,lost,cc,band.cc]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n0,b.p16,b.p17,b.op3,b.op1,b.bn,b.un,b.sn,b.ha,b.r0,b.r4,b.r5,lo,jj,pay0,b.r6,b.r7,jt,jo,ln,gate,gn,ge,lost,c1,c3,band.cc]
    | trim jn jt jo ln lm sm gate lost=>
      unfold Move48.limit51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n0,b.p13,b.p16,b.p17,b.op3,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,mn,lo,jj,pay0,b.r6,jt,jo,ln,gate,lost,cc,band.cc]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n0,b.p16,b.p17,b.op3,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,b.r5,lo,jj,pay0,b.r6,b.r7,jt,jo,ln,gate,lost,c1,c3,band.cc]
  · cases bad with
    | full jn jt jo ln lm gate lost=>
      unfold Move48.limitCold51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n3,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,ri,mn,lo,jj,pay0,b.r6,jt,jo,ln,gate,lost,cc,band.cc,b.n0,b.n1,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r5,b.r7,le,band.cap,band.zn,jn,lm]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n3,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r1,b.r4,ri,lo,jj,pay0,b.r6,b.r7,jt,jo,ln,gate,lost,c1,c3,band.cc,b.n0,b.n1,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r2,b.r3,b.r5,le,band.cap,mn,band.zn,jn,lm,c2]
    | fold jn jt jo ln lm gn ge gate lost=>
      unfold Move48.limit51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n0,b.p13,b.p16,b.p17,b.op3,b.op1,b.bn,b.un,b.sn,b.ha,b.r0,b.r4,mn,lo,jj,pay0,b.r6,jt,jo,ln,gate,gn,ge,lost,cc,band.cc]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n0,b.p16,b.p17,b.op3,b.op1,b.bn,b.un,b.sn,b.ha,b.r0,b.r4,b.r5,lo,jj,pay0,b.r6,b.r7,jt,jo,ln,gate,gn,ge,lost,c1,c3,band.cc]
    | trim jn jt jo ln lm sm gate lost=>
      unfold Move48.limit51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n0,b.p13,b.p16,b.p17,b.op3,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,mn,lo,jj,pay0,b.r6,jt,jo,ln,gate,lost,cc,band.cc]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n0,b.p16,b.p17,b.op3,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,b.r5,lo,jj,pay0,b.r6,b.r7,jt,jo,ln,gate,lost,c1,c3,band.cc]
  · cases bad with
    | full jn jt jo ln lm gate lost=>
      unfold Move48.limitCold51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n3,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,ri,band.cap,mn,pay0,b.r6,jt,jo,ln,gate,lost,cc,band.cc,b.n0,b.n1,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r5,b.r7,le,band.zn,jn,lm]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n3,b.p16,b.p17,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,b.r5,ri,band.cap,pay0,b.r6,b.r7,jt,jo,ln,gate,lost,c1,c3,band.cc,b.n0,b.n1,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,le,mn,band.zn,jn,lm,c2]
    | fold jn jt jo ln lm gn ge gate lost=>
      unfold Move48.limit51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n0,b.p13,b.p16,b.p17,b.op3,b.op1,b.bn,b.un,b.sn,b.ha,b.r0,b.r4,band.cap,mn,pay0,b.r6,jt,jo,ln,gate,gn,ge,lost,cc,band.cc,b.n1,b.n3,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op2,b.en,b.tail,b.dn,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r5,b.r7,ri,le,band.zn,jn,lm]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n0,b.p16,b.p17,b.op3,b.op1,b.bn,b.un,b.sn,b.ha,b.r0,b.r4,b.r5,band.cap,pay0,b.r6,b.r7,jt,jo,ln,gate,gn,ge,lost,c1,c3,band.cc,b.n1,b.n3,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op2,b.en,b.tail,b.dn,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,ri,le,mn,band.zn,jn,lm,c2]
    | trim jn jt jo ln lm sm gate lost=>
      unfold Move48.limit51 at gate
      rcases m.roof.cut m.core.row with cc|⟨c1,c2,c3⟩
      · linarith only [b.n0,b.p13,b.p16,b.p17,b.op3,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,band.cap,mn,pay0,b.r6,jt,jo,ln,gate,lost,cc,band.cc,b.n1,b.n3,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op2,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r5,b.r7,ri,le,band.zn,jn,lm]
      unfold terminalSmall.Predicate33 at c1
      unfold terminalSmall.Predicate35 at c2
      linarith only [b.n0,b.p16,b.p17,b.op3,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,b.r5,band.cap,pay0,b.r6,b.r7,jt,jo,ln,gate,lost,c1,c3,band.cc,b.n1,b.n3,b.hz,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op2,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,ri,le,mn,band.zn,jn,lm,c2]

theorem capsF32x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2056287017,1020412571,-1155744724,381821927,579146208,-781455705,-181300702,0,152333158,1367008554,5256341,100889678,-388204982,5095393,33579135,0,8462954⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF32_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨1642166978,1254556343,-1183645439,379841236,604354199,-984195135,-167547406,0,166614342,0,5217667,101994597,-379192954,150,26459504,0,9111837⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF32_1x53⟩⟩
  norm_num [Line53.total] at pay1
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
    · linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.un,b.ht,b.ixn,ri,band.cap,jj,pay0,b.r6,c.f2,c.f3,c.f13,c.f14,c.f17,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.un,b.ht,b.ixn,ri,lo,jj,pay0,b.r6,c.f2,c.f3,c.f13,c.f14,c.f17,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.un,b.ht,b.ixn,ri,lo,jj,pay0,b.r6,c.f2,c.f3,c.f13,c.f14,c.f17,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.un,b.ht,b.ixn,ri,hi,jj,pay0,b.r6,c.f2,c.f3,c.f13,c.f14,c.f17,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.un,b.ht,b.ixn,ri,hi,jj,pay0,b.r6,c.f2,c.f3,c.f13,c.f14,c.f17,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,lo,pay1,b.r6,c.f3,c.f10,c.f18,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.un,b.ht,ri,mn,cut,band.cap,jj,pay0,c.f12,c.f14,c.f17,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ht,ri,mn,cut,lo,jj,pay0,c.f0,c.f6,c.f8,c.f14,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ht,ri,mn,cut,lo,jj,pay0,c.f0,c.f6,c.f8,c.f14,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.un,b.ht,ri,mn,cut,jj,zz,pay0,c.f6,c.f12,c.f14,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.un,b.ht,ri,mn,cut,jj,zz,pay0,c.f6,c.f12,c.f14,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.p17,b.dn,b.un,mn,cut,lo,pay1,c.f1,c.f7,c.f10,c.f17,band.cc,band.xx,fee]

theorem capsG32x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (guards:Guard53 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6))
    (w:Witness53 .g 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2066322605,1104199703,-1167966742,395937571,575200130,-936279440,-257721643,0,54765053,1738838437,5228845,66798727,-321647845,150,38431236,0,18658117⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG32_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨1896335130,1264223920,-1192548298,402171196,589447338,-978541688,-247053845,0,14019458,0,5230769,68151197,-304234722,150,28517443,2508253,20307390⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG32_1x53⟩⟩
  norm_num [Line53.total] at pay1
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    have guard:=(guards.1 rfl).1 cut
    rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
    · linarith only [b.n0,b.n3,b.p9,b.p13,b.p15,b.p16,b.bn,b.dn,b.un,b.ixn,mn,band.cap,jj,pay0,b.r6,b.r7,c.f2,c.f5,c.f10,c.f15,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p9,b.p13,b.p15,b.p16,b.bn,b.dn,b.un,b.ixn,mn,lo,jj,pay0,b.r6,c.f2,c.f5,c.f10,c.f18,band.cc,band.xx,fee,b.n0,b.n1,b.hz,b.p8,b.p10,b.p11,b.p12,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.en,b.tail,b.tn,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r7,ri,le,band.cap,band.zn]
    · linarith only [b.n3,b.p9,b.p13,b.p15,b.p16,b.bn,b.dn,b.un,b.ixn,mn,lo,jj,pay0,b.r6,b.r7,c.f2,c.f5,c.f10,c.f18,band.cc,band.xx,fee,b.n0,b.n1,b.hz,b.p8,b.p10,b.p11,b.p12,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.en,b.tail,b.tn,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,ri,le,band.cap,band.zn]
    · linarith only [b.n0,b.n3,b.p9,b.p13,b.p15,b.p16,b.bn,b.dn,b.un,b.ixn,mn,jj,zz,pay0,b.r6,b.r7,c.f2,c.f5,c.f10,c.f18,band.cc,band.xx,fee,b.n1,b.hz,b.p8,b.p10,b.p11,b.p12,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.en,b.tail,b.tn,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,ri,le,band.cap,band.zn]
    · linarith only [b.n0,b.n3,b.p9,b.p13,b.p15,b.p16,b.bn,b.dn,b.un,b.ixn,mn,jj,zz,pay0,b.r6,c.f2,c.f5,c.f10,c.f15,c.f18,band.cc,band.xx,fee,b.n1,b.hz,b.p8,b.p10,b.p11,b.p12,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.en,b.tail,b.tn,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r7,ri,le,band.cap,band.zn]
    · linarith only [b.hz,b.n0,b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,mn,lo,pay1,b.r6,c.f3,c.f9,c.f18,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    have guard:=(guards.1 rfl).2 cut
    rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.bn,b.dn,b.un,b.r0,mn,cut,band.cap,jj,pay0,c.f2,c.f5,c.f10,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.bn,b.dn,b.un,mn,lo,jj,pay0,c.f1,c.f4,c.f6,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.bn,b.dn,b.un,mn,lo,jj,pay0,c.f1,c.f4,c.f6,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.bn,b.dn,b.un,b.r0,mn,jj,zz,pay0,c.f2,c.f5,c.f10,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.bn,b.dn,b.un,b.r0,mn,cut,jj,zz,pay0,c.f2,c.f5,c.f10,band.cc,band.xx,fee,b.n0,b.n1,b.hz,b.p12,b.p14,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.en,b.tail,b.tn,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,ri,le,band.cap,band.zn]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p11,b.p15,b.p17,b.dn,b.un,ri,mn,lo,pay1,c.f1,c.f3,c.f4,c.f10,band.cc,band.xx,fee]

theorem capsP32x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2106543748,1211948398,-1201318179,441852707,557069428,-727276797,-313843597,0,77777168,1321426076,5244412,62198138,-277292548,43469527,19714031,11577314,27284106⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP32_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨2094609336,1174282020,-1190909699,437690740,552563159,-990253600,-322480711,0,52861735,0,5243909,45125392,-224041963,20934208,6145642,17139389,27313048⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP32_1x53⟩⟩
  norm_num [Line53.total] at pay1
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
    · linarith only [b.n3,b.p9,b.p13,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,band.cap,jj,pay0,b.r6,b.r7,c.f2,c.f3,c.f10,c.f12,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p9,b.p13,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,lo,jj,pay0,b.r6,b.r7,c.f2,c.f3,c.f4,c.f12,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p9,b.p13,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,lo,jj,pay0,b.r6,b.r7,c.f2,c.f3,c.f4,c.f12,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p13,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,hi,jj,pay0,b.r6,b.r7,c.f3,c.f4,c.f12,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p13,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,hi,jj,pay0,b.r6,b.r7,c.f3,c.f4,c.f12,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p13,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,lo,pay1,b.r6,c.f0,c.f2,c.f3,c.f4,c.f12,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
    · linarith only [b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.un,ri,mn,cut,band.cap,jj,pay0,c.f1,c.f4,c.f10,c.f12,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.p17,b.bn,b.dn,b.un,mn,lo,jj,pay0,c.f1,c.f2,c.f4,c.f8,c.f10,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.p17,b.bn,b.dn,b.un,mn,lo,jj,pay0,c.f1,c.f2,c.f4,c.f8,c.f10,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.un,mn,cut,jj,zz,pay0,c.f1,c.f4,c.f8,c.f10,c.f12,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.un,mn,cut,lo,jj,pay0,c.f1,c.f4,c.f8,c.f10,c.f12,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.un,ri,mn,cut,lo,pay1,c.f1,c.f2,c.f4,c.f8,c.f10,band.cc,band.xx,fee]
