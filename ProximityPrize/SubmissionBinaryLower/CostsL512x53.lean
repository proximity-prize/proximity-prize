import ProximityPrize.SubmissionBinaryLower.Faces53
import ProximityPrize.SubmissionBinaryLower.RatesL512x53

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}

theorem capsA512x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .a 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2096404509,1259367942,-1188071157,439776687,548113260,-987889647,-56466896,0,333186992,407382312,5279590,95030055,-513754695,159842413,28537298,0,26640378⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA512_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
  · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.bn,b.tn,b.un,b.ixn,ab,jj,pay0,b.r6,c.f1,c.f5,c.f10,c.f17,cc0,xx0,fee]
  · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.bn,b.tn,b.un,b.ixn,ab,jj,pay0,b.r6,c.f5,c.f10,c.f17,cc0,band.xx,fee]
  · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.un,b.ixn,mn,ab,jj,pay0,b.r7,c.f5,c.f10,c.f17,band.cc,band.xx,fee]
  · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.bn,b.dn,b.tn,b.un,b.ixn,ab,jj,pay0,b.r6,c.f5,c.f10,c.f17,band.cc,band.xx,fee]
  · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.bn,b.tn,b.un,b.ixn,band.cap,mn,lo,pay0,b.r6,c.f5,c.f10,c.f17,band.cc,band.xx,fee]

theorem capsE512x53 (m:Move48 x z ee db dt du ix sl back) (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back) (bad:Miss53 x db dt du ix back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):False:=by
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2187686805,1210283681,-1265535500,564707369,487695285,-812472590,-607660017,0,1002092039,125352381,5300789,33309253,813228,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE512_0x53⟩⟩
  norm_num [Line53.total] at pay0
  rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
  · cases bad with
    | full jn jt jo ln lm gate lost=>
      unfold Move48.limitCold51 at gate
      linarith only [b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r0,ri,ab,jj,pay0,b.r6,b.r7,jo,ln,gate,lost,cc0,b.n0,b.n1,b.hz,b.p8,b.p10,b.p11,b.p12,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r4,b.r5,le,band.cap,mn,band.zn,jn,jt,lm]
    | fold jn jt jo ln lm gn ge gate lost=>
      unfold Move48.limit51 at gate
      linarith only [b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.tight42,b.bn,b.un,b.sn,b.ha,b.r0,ab,jj,pay0,b.r6,b.r7,jn,ln,gate,gn,ge,lost,cc0]
    | trim jn jt jo ln lm sm gate lost=>
      unfold Move48.limit51 at gate
      linarith only [b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.tight42,b.bn,b.un,b.sn,b.ha,b.r0,ab,jj,pay0,b.r6,b.r7,jn,ln,gate,sm,lost,cc0]
  · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,ab,jj,pay0,b.r6,b.r7,c.f8,c.f12,cc0]
  · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,ab,jj,pay0,b.r6,b.r7,c.f8,c.f12,band.cc]
  · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,ab,jj,zz,pay0,b.r6,b.r7,c.f8,c.f12,band.cc]
  · cases bad with
    | full jn jt jo ln lm gate lost=>
      unfold Move48.limitCold51 at gate
      linarith only [b.n3,b.p9,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r0,ri,band.cap,mn,lo,pay0,b.r6,b.r7,jo,ln,gate,lost,band.cc,b.n0,b.n1,b.hz,b.p8,b.p10,b.p11,b.p12,b.p14,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.tn,b.si,b.ht,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r4,b.r5,le,band.zn,jn,jt,lm]
    | fold jn jt jo ln lm gn ge gate lost=>
      unfold Move48.limit51 at gate
      linarith only [b.n0,b.n1,b.p9,b.p13,b.p16,b.p17,b.tight42,b.bn,b.un,b.sn,b.ha,b.r0,band.cap,mn,lo,pay0,b.r6,b.r7,jn,ln,gate,gn,ge,lost,band.cc]
    | trim jn jt jo ln lm sm gate lost=>
      unfold Move48.limit51 at gate
      linarith only [b.n0,b.n1,b.p9,b.p13,b.p16,b.p17,b.tight42,b.bn,b.un,b.sn,b.ha,b.r0,band.cap,mn,lo,pay0,b.r6,b.r7,jn,ln,gate,sm,lost,band.cc]

theorem capsF512x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .f 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2080680091,1244286876,-1174166629,391600304,584709879,-976309884,-133409674,0,271898785,437202911,5280468,53126839,-429557117,150,29041418,0,10446387⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF512_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
    · linarith only [b.hz,b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.op1,b.tn,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f3,c.f10,c.f12,c.f17,c.f18,cc0,xx0,fee]
    · linarith only [b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.short39,b.tn,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f3,c.f10,c.f12,c.f17,c.f18,cc0,band.xx,fee]
    · linarith only [b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.short39,b.tn,b.un,b.ixn,ri,mn,ab,jj,pay0,b.r6,c.f3,c.f10,c.f12,c.f17,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.short39,b.tn,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f3,c.f10,c.f12,c.f17,c.f18,band.cc,band.xx,fee]
    · linarith only [b.hz,b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.tn,b.un,b.ixn,ri,mn,band.cap,lo,pay0,b.r6,c.f3,c.f10,c.f12,c.f17,c.f18,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.bn,b.un,b.ht,cut,ab,jj,pay0,c.f2,c.f6,c.f10,c.f17,cc0,xx0,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.un,b.ht,cut,ab,jj,pay0,c.f6,c.f10,c.f17,cc0,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p17,b.op1,b.bn,b.dn,b.un,b.ht,mn,cut,ab,jj,pay0,c.f6,c.f10,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,b.bn,b.dn,b.un,cut,ab,jj,pay0,c.f6,c.f10,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.un,b.ht,mn,cut,band.cap,lo,pay0,c.f2,c.f6,c.f10,c.f17,band.cc,band.xx,fee]

theorem capsG512x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .g 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2033595709,852715524,-1135261488,365137219,578035704,-943172624,-234037635,0,41040196,1504659671,5268183,91629973,-309147052,759512138,30266990,3790240,19634281⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG512_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨2032368601,869949026,-1131446544,378086704,562645971,-940732375,-235304764,0,41416862,0,5283168,58150045,-302360034,150,30121670,12576073,16104887⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG512_1x53⟩⟩
  norm_num [Line53.total] at pay1
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.short39,b.dn,b.un,b.ixn,ri,mn,ab,jj,pay0,b.r6,c.f11,c.f16,c.f18,cc0,xx0,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.short39,b.dn,b.un,b.ixn,ri,ab,jj,zz,pay0,b.r6,c.f11,c.f16,c.f18,cc0,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.short39,b.dn,b.un,b.ixn,ri,mn,ab,jj,pay0,b.r6,c.f11,c.f16,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.short39,b.dn,b.un,b.ixn,ri,ab,jj,zz,pay0,b.r6,c.f11,c.f16,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.dn,b.un,b.ixn,ri,mn,lo,pay1,b.r6,c.f5,c.f16,c.f18,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.un,ri,mn,ab,jj,pay0,c.f0,c.f1,c.f14,c.f16,c.f18,cc0,xx0,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.un,ri,ab,jj,zz,pay0,c.f0,c.f6,c.f14,c.f16,cc0,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.un,ri,mn,ab,jj,pay0,c.f0,c.f6,c.f14,c.f16,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.un,ri,ab,jj,zz,pay0,c.f0,c.f1,c.f6,c.f14,c.f16,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.un,ri,mn,cut,lo,pay1,c.f6,c.f16,c.f18,band.cc,band.xx,fee]

theorem capsP512x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .p 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2014478364,833073492,-1122474963,406861655,526399440,-933260796,-284345161,0,65727528,521179941,5228805,35292301,-252926354,45549377,10113083,20555816,25134455⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP512_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.dn,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f5,c.f11,c.f18,cc0,xx0,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.dn,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f5,c.f11,c.f16,cc0,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.dn,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f5,c.f11,c.f16,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p13,b.p14,b.p15,b.p16,b.dn,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f5,c.f6,c.f11,c.f16,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.un,b.ixn,ri,band.cap,lo,pay0,b.r6,c.f6,c.f11,c.f18,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,b.dn,b.un,ri,mn,cut,ab,jj,pay0,c.f6,c.f11,cc0,xx0,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,b.dn,b.un,ri,cut,ab,jj,zz,pay0,c.f6,c.f11,cc0,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p17,b.dn,b.un,ri,mn,cut,ab,jj,pay0,c.f6,c.f11,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,b.dn,b.un,ri,cut,ab,jj,pay0,c.f6,c.f7,c.f11,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,b.dn,b.un,ri,mn,cut,band.cap,lo,pay0,c.f6,c.f11,band.cc,band.xx,fee]
