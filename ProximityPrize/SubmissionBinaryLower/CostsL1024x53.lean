import ProximityPrize.SubmissionBinaryLower.Faces53
import ProximityPrize.SubmissionBinaryLower.RatesL1024x53

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}

theorem capsA1024x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .a 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2099446975,1262285928,-1190761498,407118321,583012156,-990130177,-83559347,0,444258680,179855454,5279420,52351879,-485400150,148046989,28856754,0,24674474⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA1024_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
  · linarith only [b.n1,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.short39,b.tight42,b.bn,b.tn,b.un,b.ixn,ab,jj,pay0,b.r6,c.f9,c.f10,c.f17,cc0,xx0,fee]
  · linarith only [b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.short39,b.tight42,b.bn,b.tn,b.un,b.ixn,band.cap,mn,lo,pay0,b.r6,c.f9,c.f10,c.f17,band.cc,band.xx,fee]

theorem capsE1024x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):False:=by
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2197617100,1216017321,-1270753431,561943935,494804239,-824852486,-610751783,0,1000683495,0,5329838,34724489,537163,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE1024_0x53⟩⟩
  norm_num [Line53.total] at pay0
  rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
  · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,ab,pay0,b.r6,b.r7,c.f8,c.f12,cc0]
  · linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,lo,pay0,b.r6,b.r7,c.f8,c.f12,band.cc]

theorem capsF1024x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .f 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2067766889,1053456560,-1162747956,400980601,565820053,-966800354,-147652910,0,291764089,240541952,5281190,102047373,-408342520,150,25231611,0,10258303⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF1024_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.p17,b.op1,b.un,b.ht,b.ixn,ri,ab,jj,pay0,b.r6,c.f14,c.f16,c.f17,c.f18,cc0,xx0,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.p17,b.op1,b.un,b.ht,b.ixn,ri,mn,band.cap,lo,pay0,b.r6,c.f14,c.f16,c.f17,c.f18,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.un,b.ht,ri,cut,ab,jj,pay0,c.f0,c.f6,c.f16,c.f17,cc0,xx0,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.un,b.ht,ri,mn,cut,band.cap,lo,pay0,c.f0,c.f6,c.f16,c.f17,band.cc,band.xx,fee]

theorem capsG1024x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .g 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2028898499,945171315,-1132044769,362951920,578301043,-941252663,-232824284,0,39419679,273704200,5253504,47597120,-307919222,150,29786633,3970880,19664533⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG1024_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.short39,b.dn,b.tn,b.un,b.ixn,ri,mn,ab,jj,pay0,b.r6,c.f5,c.f18,cc0,xx0,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.short39,b.dn,b.tn,b.un,b.ixn,ri,mn,band.cap,lo,pay0,b.r6,c.f5,c.f18,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.un,ri,mn,ab,jj,pay0,c.f1,c.f6,c.f10,c.f15,c.f18,cc0,xx0,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.un,ri,mn,band.cap,lo,pay0,c.f1,c.f6,c.f10,c.f15,c.f18,band.cc,band.xx,fee]

theorem capsP1024x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .p 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2013831633,831663390,-1121940545,406185946,526630083,-932815729,-283241651,0,65591168,317265565,5228538,35289909,-253841061,31122987,10282505,20731049,25109511⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP1024_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.dn,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f5,c.f11,c.f16,cc0,xx0,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.un,b.ixn,ri,band.cap,lo,pay0,b.r6,c.f6,c.f11,c.f18,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.un,ri,mn,cut,ab,jj,pay0,c.f6,c.f11,c.f14,cc0,xx0,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.un,ri,mn,cut,band.cap,lo,pay0,c.f6,c.f11,c.f14,band.cc,band.xx,fee]
