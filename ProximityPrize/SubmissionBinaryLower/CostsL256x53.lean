import ProximityPrize.SubmissionBinaryLower.Faces53
import ProximityPrize.SubmissionBinaryLower.RatesL256x53

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}

theorem capsA256x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .a 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2095940322,1108124147,-1187660693,438234309,549313802,-736773220,-58858462,0,328303484,246605341,5279616,179638223,-511552212,157495400,29453560,0,26249209⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA256_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f9,c.f13,c.f16,c.f17,cc0,xx0,fee]
  · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.p17,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f9,c.f13,c.f16,c.f17,cc0,band.xx,fee]
  · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.un,b.ixn,ri,mn,ab,jj,pay0,b.r7,c.f9,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
  · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.un,b.ixn,ri,mn,lo,jj,pay0,b.r7,c.f9,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
  · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.un,b.ixn,ri,mn,lo,jj,pay0,b.r7,c.f9,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
  · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.un,b.ixn,ri,mn,lo,jj,pay0,b.r7,c.f9,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
  · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.un,b.ixn,ri,band.cap,mn,lo,pay0,b.r6,c.f9,c.f13,c.f16,c.f17,band.cc,band.xx,fee]

theorem capsE256x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):False:=by
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2220862146,1364488083,-1293901369,577004057,499021841,-830733160,-621667909,0,167428425,583560737,5306776,32287384,150,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE256_0x53⟩⟩
  norm_num [Line53.total] at pay0
  rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  · linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,ab,jj,pay0,b.r6,b.r7,c.f8,c.f9,c.f12,cc0]
  · linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,ab,jj,pay0,b.r6,b.r7,c.f8,c.f9,c.f12,cc0]
  · linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,ab,jj,pay0,b.r6,b.r7,c.f8,c.f9,c.f12,band.cc]
  · linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,lo,jj,pay0,b.r6,b.r7,c.f8,c.f9,c.f12,band.cc]
  · linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,lo,jj,pay0,b.r6,b.r7,c.f8,c.f9,c.f12,band.cc]
  · linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,lo,jj,pay0,b.r6,b.r7,c.f9,c.f12,band.cc,b.n1,b.hz,b.p8,b.p10,b.p12,b.p14,b.p15,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.bn,b.en,b.tail,b.tn,b.sn,b.si,b.ha,b.hb,b.hm,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,le,band.cap,band.zn]
  · linarith only [b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,band.cap,mn,lo,pay0,b.r6,b.r7,c.f8,c.f9,c.f12,band.cc]

theorem capsF256x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .f 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2080268052,1000616212,-1173802277,391599054,584407695,-725190262,-134164714,0,185755438,316859382,5280491,176378643,-429276719,150,29936764,0,10317661⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF256_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.un,b.ht,b.ixn,ab,jj,pay0,b.r6,c.f0,c.f13,c.f16,c.f17,cc0,xx0,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.un,b.ht,b.ixn,ab,jj,pay0,b.r6,c.f0,c.f13,c.f16,c.f17,cc0,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.un,b.ht,b.ixn,mn,ab,jj,pay0,b.r6,c.f0,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ht,b.ixn,mn,lo,jj,pay0,b.r6,b.r7,c.f0,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ht,b.ixn,mn,lo,jj,pay0,b.r6,b.r7,c.f0,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.un,b.ht,b.ixn,mn,lo,jj,pay0,b.r6,b.r7,c.f0,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.un,b.ht,b.ixn,mn,band.cap,lo,pay0,b.r6,c.f0,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.un,ri,cut,ab,jj,pay0,c.f9,c.f13,c.f16,c.f17,cc0,xx0,fee]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.un,ri,cut,ab,jj,pay0,c.f9,c.f13,c.f16,c.f17,cc0,band.xx,fee]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.un,ri,mn,cut,ab,jj,pay0,c.f9,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.un,ri,mn,cut,lo,jj,pay0,c.f9,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.un,ri,mn,cut,lo,jj,pay0,c.f0,c.f9,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.un,ri,mn,cut,lo,jj,pay0,c.f0,c.f9,c.f13,c.f16,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p13,b.p15,b.p16,b.un,ri,mn,cut,band.cap,lo,pay0,c.f9,c.f13,c.f16,c.f17,band.cc,band.xx,fee]

theorem capsG256x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .g 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2026419947,868076161,-1133596006,368660136,573878317,-942538153,-236143794,0,39050815,1562914546,5223325,100800780,-307158952,39740637,29670603,3591724,19744614⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG256_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨1993730114,1001339608,-1180924445,382653989,599284139,-981937828,-245664495,0,40349049,0,5227101,174144171,-316595954,150,31046658,3073007,20536301⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG256_1x53⟩⟩
  norm_num [Line53.total] at pay1
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,ab,jj,pay0,b.r6,c.f11,c.f14,c.f16,c.f18,cc0,xx0,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,ab,jj,zz,pay0,b.r6,c.f11,c.f14,c.f16,c.f18,cc0,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,ab,jj,pay0,b.r6,c.f11,c.f14,c.f16,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,lo,jj,pay0,b.r6,c.f11,c.f14,c.f16,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,lo,jj,pay0,b.r6,c.f11,c.f14,c.f16,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,lo,jj,pay0,b.r6,c.f11,c.f14,c.f16,c.f18,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,lo,pay1,b.r6,c.f0,c.f3,c.f7,c.f12,c.f14,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.un,b.ht,ri,mn,ab,jj,pay0,c.f0,c.f7,c.f14,cc0,xx0,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.un,b.ht,ri,ab,jj,zz,pay0,c.f0,c.f7,c.f14,cc0,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.un,b.ht,ri,mn,ab,jj,pay0,c.f0,c.f7,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.un,b.ht,ri,mn,lo,jj,pay0,c.f0,c.f7,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.un,b.ht,ri,mn,lo,jj,pay0,c.f0,c.f7,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.un,b.ht,ri,mn,lo,jj,pay0,c.f0,c.f7,c.f14,band.cc,band.xx,fee]
    · linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.un,ri,mn,lo,pay1,c.f0,c.f7,c.f14,band.cc,band.xx,fee]

theorem capsP256x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .p 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2053900779,1026951139,-1156320481,421552813,539895006,-715418894,-291478146,0,51990398,390152165,5234802,34538271,-262889997,66457252,11556657,20360627,25930274⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP256_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
    · linarith only [b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.s,b.dn,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f2,c.f7,c.f8,c.f14,c.f15,cc0,xx0,fee]
    · linarith only [b.p8,b.p9,b.p10,b.p13,b.p14,b.p15,b.p16,b.s,b.dn,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f2,c.f7,c.f8,c.f14,c.f15,cc0,band.xx,fee]
    · linarith only [b.p8,b.p9,b.p13,b.p14,b.p15,b.p16,b.p17,b.s,b.dn,b.un,b.ixn,ri,ab,jj,pay0,b.r6,c.f2,c.f7,c.f8,c.f14,c.f15,band.cc,band.xx,fee]
    · linarith only [b.p8,b.p9,b.p13,b.p14,b.p15,b.p16,b.p17,b.s,b.dn,b.un,b.ixn,ri,lo,jj,pay0,b.r6,c.f2,c.f7,c.f8,c.f14,c.f15,band.cc,band.xx,fee]
    · linarith only [b.p8,b.p9,b.p13,b.p14,b.p15,b.p16,b.p17,b.s,b.dn,b.un,b.ixn,ri,lo,jj,pay0,b.r6,c.f2,c.f7,c.f8,c.f14,c.f15,band.cc,band.xx,fee]
    · linarith only [b.p8,b.p9,b.p13,b.p14,b.p15,b.p16,b.p17,b.dn,b.un,b.ixn,ri,lo,jj,pay0,b.r6,c.f2,c.f7,c.f8,c.f14,c.f15,band.cc,band.xx,fee,b.n0,b.n1,b.n3,b.hz,b.p10,b.p11,b.p12,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.tn,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r7,le,band.cap,mn,band.zn]
    · linarith only [b.p8,b.p9,b.p14,b.p15,b.p16,b.p17,b.s,b.dn,b.un,b.ixn,ri,band.cap,lo,pay0,b.r6,c.f4,c.f7,c.f11,c.f14,c.f15,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
    · linarith only [b.p8,b.p10,b.p11,b.p15,b.s,b.op3,b.dn,b.un,b.ht,mn,cut,ab,jj,pay0,c.f1,c.f2,c.f6,c.f14,c.f15,cc0,xx0,fee]
    · linarith only [b.p8,b.p10,b.p11,b.p15,b.s,b.dn,b.un,cut,ab,jj,zz,pay0,c.f0,c.f1,c.f2,c.f6,c.f14,c.f15,cc0,band.xx,fee]
    · linarith only [b.p8,b.p9,b.p10,b.p11,b.p15,b.s,b.dn,b.un,mn,cut,ab,jj,pay0,c.f1,c.f2,c.f4,c.f6,c.f15,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p17,b.bn,b.dn,b.un,mn,cut,lo,jj,pay0,c.f1,c.f2,c.f4,c.f6,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p17,b.bn,b.dn,b.un,mn,cut,lo,jj,pay0,c.f1,c.f4,c.f6,c.f17,band.cc,band.xx,fee]
    · linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p17,b.bn,b.dn,b.un,mn,cut,lo,jj,pay0,c.f1,c.f4,c.f6,c.f17,band.cc,band.xx,fee]
    · linarith only [b.p8,b.p10,b.p11,b.p15,b.s,b.op3,b.dn,b.un,b.ht,mn,cut,band.cap,lo,pay0,c.f1,c.f2,c.f6,c.f14,c.f15,band.cc,band.xx,fee]
