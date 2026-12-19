import ProximityPrize.SubmissionBinaryLower.Faces53
import ProximityPrize.SubmissionBinaryLower.RatesL128x53

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}

theorem capsA128x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .a 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2085093439,1251714664,-1180657238,444277021,537459039,-495875492,-55707155,0,332202997,39773964,5259100,94630879,-510882500,159457589,28059764,0,26576240⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA128_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
  · linarith only [b.n0,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.s,b.cor,b.tn,b.un,b.ixn,band.cap,ab,pay0,b.r6,c.f9,c.f10,c.f17,cc0,xx0,fee]
  · linarith only [b.n0,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.s,b.cor,b.tn,b.un,b.ixn,ab,jj,pay0,b.r6,c.f9,c.f10,c.f17,cc0,band.xx,fee]
  · linarith only [b.n0,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.s,b.cor,b.tn,b.un,b.ixn,mn,ab,jj,pay0,b.r6,c.f9,c.f10,c.f17,band.cc,band.xx,fee]
  · linarith only [b.n0,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.s,b.cor,b.tn,b.un,b.ixn,mn,lo,jj,pay0,b.r6,c.f9,c.f10,c.f17,band.cc,band.xx,fee]
  · linarith only [b.n0,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.s,b.cor,b.tn,b.un,b.ixn,mn,lo,jj,pay0,b.r6,c.f9,c.f10,c.f17,band.cc,band.xx,fee]
  · linarith only [b.n0,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.s,b.cor,b.tn,b.un,b.ixn,band.cap,mn,lo,pay0,b.r6,c.f9,c.f10,c.f17,band.cc,band.xx,fee]

theorem capsE128x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):False:=by
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2192372159,1219824145,-1269320163,582142924,473398132,-782019350,-610158686,0,356336023,1161471140,5303556,29349529,150,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE128_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨2909306177,1744409073,-1634931580,737335688,622643580,-1126827830,-778301605,19541303,199178329,0,5329838,361349759,610816,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE128_1x53⟩⟩
  norm_num [Line53.total] at pay1
  rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
  · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,band.cap,jj,pay0,b.r6,b.r7,c.f8,c.f9,cc0]
  · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,ab,jj,pay0,b.r6,b.r7,c.f8,c.f9,cc0]
  · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,ab,jj,pay0,b.r6,b.r7,c.f8,c.f9,band.cc]
  · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,hi,jj,pay0,b.r6,b.r7,c.f8,c.f9,band.cc]
  · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,lo,jj,pay0,b.r6,b.r7,c.f8,c.f9,band.cc]
  · linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.dn,b.un,b.ht,b.ixn,ri,le,mn,lo,pay1,b.r6,b.r7,c.f9,band.cc]

theorem capsF128x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .f 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2069327552,1236537097,-1166670089,395786405,574300722,-390418128,-133341019,0,187553237,22455354,5260356,41350709,-426472632,150,28471014,0,10419625⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF128_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
    · linarith only [b.hz,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.short39,b.tight42,b.op3,b.bn,b.dn,b.tn,b.un,b.ixn,band.cap,ab,pay0,b.r6,c.f10,c.f18,cc0,xx0,fee]
    · linarith only [b.hz,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.short39,b.tight42,b.op3,b.bn,b.dn,b.tn,b.un,b.ixn,ab,jj,pay0,b.r6,c.f10,c.f18,cc0,band.xx,fee]
    · linarith only [b.hz,b.p8,b.p9,b.p10,b.p15,b.p16,b.short39,b.tight42,b.op3,b.bn,b.dn,b.tn,b.un,b.ixn,mn,ab,jj,pay0,b.r6,c.f10,c.f18,band.cc,band.xx,fee]
    · linarith only [b.hz,b.p8,b.p9,b.p10,b.p15,b.p16,b.short39,b.tight42,b.op3,b.bn,b.dn,b.tn,b.un,b.ixn,mn,lo,jj,pay0,b.r6,c.f10,c.f18,band.cc,band.xx,fee]
    · linarith only [b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.short39,b.bn,b.dn,b.tn,b.un,b.ixn,lo,jj,pay0,b.r6,c.f5,c.f10,band.cc,band.xx,fee,b.n0,b.n1,b.n3,b.hz,b.p8,b.p11,b.p12,b.p17,b.odd,b.s,b.tight42,b.cor,b.op3,b.op2,b.op1,b.en,b.tail,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r7,ri,le,band.cap,mn,band.zn]
    · linarith only [b.hz,b.p8,b.p9,b.p10,b.p15,b.p16,b.short39,b.tight42,b.op3,b.bn,b.dn,b.tn,b.un,b.ixn,mn,band.cap,lo,pay0,b.r6,c.f10,c.f18,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
    · linarith only [b.hz,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.s,b.op3,b.bn,b.dn,b.tn,b.un,b.r0,cut,band.cap,ab,pay0,c.f5,c.f10,cc0,xx0,fee]
    · linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.short39,b.bn,b.dn,b.tn,b.un,b.r0,cut,ab,jj,pay0,c.f5,c.f10,cc0,band.xx,fee,b.n0,b.n1,b.n3,b.hz,b.p12,b.p17,b.odd,b.s,b.tight42,b.cor,b.op3,b.op2,b.op1,b.en,b.tail,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,ri,le,band.cap,mn,band.zn]
    · linarith only [b.hz,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.s,b.op3,b.bn,b.dn,b.tn,b.un,b.r0,mn,cut,ab,jj,pay0,c.f5,c.f10,band.cc,band.xx,fee]
    · linarith only [b.hz,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.s,b.op3,b.bn,b.dn,b.tn,b.un,b.r0,mn,cut,lo,jj,pay0,c.f5,c.f10,band.cc,band.xx,fee]
    · linarith only [b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.short39,b.bn,b.dn,b.tn,b.un,mn,cut,lo,jj,pay0,c.f5,c.f10,band.cc,band.xx,fee,b.n0,b.n1,b.n3,b.hz,b.p12,b.p14,b.p17,b.odd,b.s,b.tight42,b.cor,b.op3,b.op2,b.op1,b.en,b.tail,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,ri,le,band.cap,band.zn]
    · linarith only [b.hz,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.s,b.op3,b.bn,b.dn,b.tn,b.un,mn,cut,band.cap,lo,pay0,c.f5,c.f10,band.cc,band.xx,fee,b.n0,b.n1,b.n3,b.p12,b.p14,b.p17,b.odd,b.short39,b.tight42,b.cor,b.op2,b.op1,b.en,b.tail,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,ri,le,band.zn]

theorem capsG128x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (guards:Guard53 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6))
    (w:Witness53 .g 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2024179120,917700063,-1132621171,371695222,570036286,-840468933,-237118918,0,24213590,1031359046,5215385,74676388,-307079392,26838108,30138412,2794443,19793619⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG128_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨2061841860,1030921680,-1164979561,386871212,581819473,-968690385,-240987809,0,19512327,0,5220818,111141778,-311161270,150,30181957,3639084,20116651⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG128_1x53⟩⟩
  norm_num [Line53.total] at pay1
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    have guard:=(guards.2.2 rfl).1 cut
    rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
    · linarith only [b.p9,b.p13,b.p15,b.p16,b.s,b.tight42,b.op3,b.dn,b.un,b.ht,b.ixn,mn,band.cap,jj,pay0,b.r6,b.r7,c.f2,c.f5,c.f10,c.f14,c.f18,cc0,xx0,fee]
    · linarith only [b.p9,b.p13,b.p15,b.p16,b.s,b.tight42,b.op3,b.dn,b.un,b.ht,b.ixn,ab,jj,zz,pay0,b.r6,b.r7,c.f2,c.f5,c.f10,c.f14,c.f18,cc0,band.xx,fee]
    · linarith only [b.p9,b.p10,b.p13,b.p15,b.p16,b.tight42,b.op3,b.bn,b.dn,b.un,b.ht,b.ixn,mn,ab,jj,pay0,b.r6,b.r7,c.f2,c.f5,c.f14,c.f18,band.cc,band.xx,fee]
    · linarith only [b.p9,b.p13,b.p15,b.p16,b.s,b.tight42,b.bn,b.dn,b.un,b.ixn,mn,hi,jj,pay0,b.r6,b.r7,c.f2,c.f5,c.f10,c.f14,c.f18,band.cc,band.xx,fee]
    · linarith only [b.p9,b.p10,b.p14,b.p15,b.p16,b.s,b.tight42,b.bn,b.dn,b.un,b.ixn,hi,jj,pay0,b.r6,c.f7,c.f10,c.f14,c.f15,c.f18,band.cc,band.xx,fee]
    · linarith only [b.p9,b.p13,b.p15,b.p16,b.s,b.op1,b.dn,b.un,b.ht,b.ixn,mn,guard,lo,pay1,b.r6,b.r7,c.f0,c.f3,c.f7,c.f12,c.f14,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    have guard:=(guards.2.2 rfl).2 cut
    rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.un,ri,mn,band.cap,jj,pay0,c.f6,c.f7,c.f14,c.f15,cc0,xx0,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.un,ri,ab,jj,zz,pay0,c.f1,c.f6,c.f14,c.f15,cc0,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.un,ri,mn,ab,jj,pay0,c.f1,c.f4,c.f6,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.un,ri,mn,hi,jj,pay0,c.f1,c.f6,c.f14,c.f15,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.bn,b.dn,b.un,ri,lo,jj,pay0,c.f0,c.f1,c.f4,c.f6,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.un,ri,mn,lo,pay1,c.f0,c.f1,c.f4,c.f14,band.cc,band.xx,fee]

theorem capsP128x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .p 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2022193747,850143970,-1128888412,409866178,528736071,-790455263,-299977050,0,60008243,1060733462,5231680,36782722,-242041502,204146854,7119993,21911449,24637890⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP128_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨2018055242,840880110,-1125431857,410660078,525063535,-935723312,-290306133,0,61181145,0,5230271,35351231,-242863463,18145871,9097082,19463516,25289268⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP128_1x53⟩⟩
  norm_num [Line53.total] at pay1
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
    · linarith only [b.n1,b.n3,b.p9,b.p13,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,mn,band.cap,jj,pay0,b.r6,b.r7,c.f7,c.f8,c.f11,c.f14,cc0,xx0,fee]
    · linarith only [b.n1,b.n3,b.p9,b.p13,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,ab,jj,zz,pay0,b.r6,b.r7,c.f7,c.f8,c.f11,c.f14,cc0,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p9,b.p13,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,mn,ab,jj,pay0,b.r6,b.r7,c.f7,c.f8,c.f11,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p9,b.p13,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,mn,hi,jj,pay0,b.r6,b.r7,c.f7,c.f8,c.f11,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p13,b.p14,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,hi,jj,pay0,b.r6,c.f7,c.f8,c.f11,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.un,b.ixn,ri,lo,pay1,b.r6,c.f6,c.f11,c.f18,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,mn,band.cap,jj,pay0,b.r7,c.f6,c.f11,c.f14,cc0,xx0,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p15,b.p17,b.dn,b.un,ri,cut,ab,jj,zz,pay0,c.f6,c.f11,c.f14,cc0,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,mn,ab,jj,pay0,b.r7,c.f6,c.f11,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p13,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,mn,hi,jj,pay0,b.r7,c.f6,c.f11,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p11,b.p14,b.p15,b.dn,b.un,ri,cut,lo,jj,pay0,c.f0,c.f6,c.f7,c.f11,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p15,b.p17,b.dn,b.un,ri,mn,cut,lo,pay1,c.f6,c.f11,c.f14,band.cc,band.xx,fee]
