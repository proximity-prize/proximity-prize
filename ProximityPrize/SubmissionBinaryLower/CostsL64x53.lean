import ProximityPrize.SubmissionBinaryLower.Faces53
import ProximityPrize.SubmissionBinaryLower.RatesL64x53

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}

theorem capsA64x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .a 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2079883421,1228480102,-1173462162,442635920,533087580,-975723200,-83831495,0,316239495,1187885821,5280513,56540342,-483340989,151795108,25963437,0,25299160⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA64_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨1289729926,978830679,-1155352520,461157982,499483714,-960641396,-102775583,0,241095766,0,5281657,107323215,-439495064,119612563,26171084,12940738,19935403⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA64_1x53⟩⟩
  norm_num [Line53.total] at pay1
  simp only [Fee53] at fee
  rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.short39,b.tn,b.un,b.ixn,ri,band.cap,ab,pay0,b.r7,c.f10,c.f17,c.f18,cc0,xx0,fee]
  · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.short39,b.tn,b.un,b.ixn,ri,band.cap,ab,pay0,b.r7,c.f10,c.f17,c.f18,cc0,band.xx,fee]
  · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.p17,b.short39,b.un,b.ixn,ri,band.cap,hi,zz,pay0,b.r6,c.f10,c.f17,c.f18,band.cc,band.xx,fee]
  · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.p17,b.short39,b.un,b.ixn,ri,mn,hi,jj,pay0,b.r6,c.f10,c.f17,c.f18,band.cc,band.xx,fee]
  · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.short39,b.un,b.ixn,ri,mn,lo,jj,pay0,b.r7,c.f10,c.f17,c.f18,band.cc,band.xx,fee]
  · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.un,b.ixn,ri,mn,lo,pay1,b.r7,c.f9,c.f12,c.f16,c.f17,band.cc,band.xx,fee]

theorem capsE64x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):False:=by
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2751788275,1366840823,-1462750691,679647319,536916096,-223998060,-702816498,22095511,189069882,36709158,5329838,0,150,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE64_0x53⟩⟩
  norm_num [Line53.total] at pay0
  rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  · linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,le,band.cap,ab,pay0,b.r7,c.f5,c.f8,cc0]
  · linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,le,band.cap,ab,pay0,b.r7,c.f5,c.f8,cc0]
  · linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,le,band.cap,mn,zz,pay0,b.r7,c.f5,c.f8,band.cc]
  · linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,le,mn,lo,jj,pay0,b.r7,c.f5,c.f8,band.cc]
  · linarith only [b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,le,mn,lo,jj,pay0,b.r7,c.f5,c.f8,band.cc]
  · linarith only [b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.short39,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,ri,band.cap,mn,pay0,b.r7,c.f5,c.f8,band.cc]

theorem capsF64x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2055566249,945366767,-1159883174,397224910,567189938,-964414548,-157335408,0,175797485,1311205088,5217794,175551095,-403845998,150,27712585,0,9766527⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF64_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨2064777628,947475495,-1160104662,397492687,567106617,-964599004,-156609405,0,161953223,0,5281357,143596122,-387231959,150,26272928,2899118,9307165⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF64_1x53⟩⟩
  norm_num [Line53.total] at pay1
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
    · linarith only [b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,band.cap,ab,pay0,b.r6,b.r7,c.f0,c.f7,c.f8,c.f14,c.f17,cc0,xx0,fee]
    · linarith only [b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,band.cap,ab,pay0,b.r6,b.r7,c.f0,c.f7,c.f8,c.f14,c.f17,cc0,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,band.cap,hi,zz,pay0,b.r6,c.f0,c.f2,c.f7,c.f8,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,hi,jj,pay0,b.r6,b.r7,c.f0,c.f2,c.f7,c.f8,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,lo,jj,pay0,b.r6,b.r7,c.f0,c.f2,c.f7,c.f8,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.un,b.ixn,ri,mn,lo,pay1,b.r6,c.f9,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p17,b.bn,b.dn,b.un,cut,band.cap,ab,pay0,c.f0,c.f7,c.f14,cc0,xx0,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p17,b.bn,b.dn,b.un,cut,band.cap,ab,pay0,c.f0,c.f7,c.f14,cc0,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.un,cut,band.cap,hi,zz,pay0,c.f0,c.f7,c.f8,c.f9,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.un,mn,hi,jj,pay0,c.f0,c.f7,c.f8,c.f9,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.p17,b.bn,b.un,mn,lo,jj,pay0,c.f0,c.f7,c.f8,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.un,ri,mn,cut,lo,pay1,c.f9,c.f16,c.f17,band.cc,band.xx,fee]

theorem capsG64x53 (m:Move48 x z ee db dt du ix sl back) (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back) (bad:Miss53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (guards:Guard53 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6))
    (w:Witness53 .g 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2021853774,867801583,-1125373564,376134316,559540749,-935674765,-249821242,0,35805986,1183446424,5257643,45894638,-293687546,150,26461843,775163,20612761⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG64_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨1444213772,973565515,-1170833015,393206199,580358116,-973564015,-249678863,0,18820711,0,5224816,149206027,-299731521,150,27359780,2247387,20693510⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG64_1x53⟩⟩
  norm_num [Line53.total] at pay1
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    have guard:=(guards.2.1 rfl).1 cut
    rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
    · linarith only [b.n0,b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,ri,mn,band.cap,ab,pay0,b.r6,b.r7,c.f5,c.f16,c.f18,cc0,xx0,fee]
    · linarith only [b.n0,b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,ri,band.cap,ab,zz,pay0,b.r6,b.r7,c.f5,c.f16,c.f18,cc0,band.xx,fee]
    · cases bad with
      | full jn jt jo ln lm gate lost=>
        unfold Move48.limitCold51 at gate
        linarith only [b.n0,b.n3,b.p9,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,band.cap,hi,zz,pay0,b.r6,jt,jo,ln,gate,lost,band.cc,band.xx,fee]
      | fold jn jt jo ln lm gn ge gate lost=>
        unfold Move48.limit51 at gate
        linarith only [b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.bn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,band.cap,hi,zz,pay0,b.r6,jt,jo,ln,gate,gn,lost,band.cc,band.xx,fee]
      | trim jn jt jo ln lm sm gate lost=>
        unfold Move48.limit51 at gate
        linarith only [b.n0,b.n1,b.p9,b.p15,b.p16,b.tight42,b.bn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,band.cap,hi,zz,pay0,b.r6,jo,ln,gate,sm,lost,band.cc,band.xx,fee]
    · cases bad with
      | full jn jt jo ln lm gate lost=>
        unfold Move48.limitCold51 at gate
        linarith only [b.n0,b.n3,b.p9,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,hi,jj,pay0,b.r6,jt,jo,ln,gate,lost,band.cc,band.xx,fee]
      | fold jn jt jo ln lm gn ge gate lost=>
        unfold Move48.limit51 at gate
        linarith only [b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.bn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,mn,hi,jj,pay0,b.r6,jt,jo,ln,gate,gn,lost,band.cc,band.xx,fee]
      | trim jn jt jo ln lm sm gate lost=>
        unfold Move48.limit51 at gate
        linarith only [b.n0,b.n1,b.p9,b.p15,b.p16,b.tight42,b.bn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,mn,hi,jj,pay0,b.r6,jo,ln,gate,sm,lost,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.un,b.ixn,ri,mn,lo,jj,pay0,b.r6,c.f11,c.f16,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n0,b.p9,b.p13,b.p15,b.p16,b.s,b.dn,b.un,b.ixn,ri,mn,guard,lo,pay1,b.r6,c.f1,c.f3,c.f7,c.f12,band.cc,band.xx,fee,b.n1,b.n3,b.hz,b.p8,b.p10,b.p11,b.p12,b.p14,b.p17,b.odd,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.tn,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r7,le,band.cap,band.zn]
  · rw [max_eq_right cut] at fee
    have guard:=(guards.2.1 rfl).2 cut
    rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
    · linarith only [b.n1,b.n3,b.p9,b.p10,b.p15,b.p17,b.short39,b.dn,b.tn,b.un,ri,mn,cut,band.cap,ab,pay0,c.f6,cc0,xx0,fee]
    · linarith only [b.n1,b.n3,b.p9,b.p10,b.p15,b.p17,b.short39,b.dn,b.tn,b.un,ri,cut,band.cap,ab,zz,pay0,c.f6,cc0,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,ri,cut,guard,band.cap,hi,zz,pay0,c.f6,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,ri,mn,cut,guard,hi,jj,pay0,c.f6,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,ri,mn,cut,guard,lo,jj,pay0,c.f6,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,ri,mn,cut,guard,lo,pay1,c.f2,c.f7,band.cc,band.xx,fee,b.n1,b.n3,b.hz,b.p12,b.p13,b.p14,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.tn,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,le,band.cap,band.zn]

theorem capsP64x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .p 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2034981359,932101252,-1140055064,417795740,530106155,-712042204,-286292703,0,62736011,924251820,5232105,34864782,-263673476,8361706,15265441,15743625,25896832⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP64_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨2022907719,851465630,-1129442467,416087932,522975737,-939063369,-298171547,0,55152520,0,5232265,35401005,-230797709,25439045,7785832,17996460,25517560⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP64_1x53⟩⟩
  norm_num [Line53.total] at pay1
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
    · linarith only [b.n3,b.p9,b.p13,b.p14,b.p15,b.p16,b.bn,b.dn,b.un,b.ixn,band.cap,ab,pay0,b.r6,b.r7,c.f2,c.f5,c.f7,c.f8,c.f14,c.f17,cc0,xx0,fee]
    · linarith only [b.n3,b.p9,b.p13,b.p14,b.p15,b.p16,b.bn,b.dn,b.un,b.ixn,band.cap,ab,pay0,b.r6,b.r7,c.f2,c.f5,c.f7,c.f8,c.f14,c.f17,cc0,band.xx,fee]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p14,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,band.cap,hi,pay0,b.r6,c.f6,c.f11,c.f15,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p14,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,hi,jj,pay0,b.r6,c.f6,c.f11,c.f15,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p14,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,lo,jj,pay0,b.r6,c.f7,c.f11,c.f14,c.f15,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p13,b.p14,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,lo,pay1,b.r6,c.f0,c.f7,c.f8,c.f11,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
    · linarith only [b.n3,b.p8,b.p9,b.p13,b.p15,b.p16,b.p17,b.bn,b.dn,b.un,mn,cut,band.cap,ab,pay0,c.f1,c.f4,c.f6,c.f8,c.f17,cc0,xx0,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.bn,b.dn,b.un,cut,band.cap,ab,zz,pay0,c.f1,c.f4,c.f6,c.f8,cc0,band.xx,fee]
    · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.tight42,b.bn,b.dn,b.un,cut,band.cap,hi,zz,pay0,c.f6,c.f7,c.f14,c.f15,band.cc,band.xx,fee]
    · linarith only [b.p8,b.p9,b.p10,b.p15,b.p17,b.tight42,b.bn,b.dn,b.un,mn,cut,hi,jj,pay0,c.f6,c.f7,c.f14,c.f15,band.cc,band.xx,fee]
    · linarith only [b.p8,b.p9,b.p10,b.p15,b.p17,b.tight42,b.bn,b.dn,b.un,mn,cut,lo,jj,pay0,c.f6,c.f7,c.f14,c.f15,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p15,b.p17,b.dn,b.un,ri,mn,cut,lo,pay1,c.f6,c.f11,c.f14,band.cc,band.xx,fee]
