import ProximityPrize.SubmissionBinaryLower.Normal53
import ProximityPrize.SubmissionBinaryLower.RatesL32x53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 9500000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem capsA32x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2055566259,948478915,-1152278212,448236482,509844914,-958081096,-120201168,0,333098583,1720526243,5278483,112310567,-450455818,111033011,39201473,5355976,18505477⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA32_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨1911444350,1274296733,-1201522591,523735717,475387264,-999122681,-181031233,0,175841878,0,5224029,68793288,-369097422,57785372,28200566,37981786,9630871⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA32_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
 ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,band.cap,mn,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,jj,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,jj,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.p8,b.p9,b.p10,b.p15,b.p16,b.s,b.op2,b.un,b.ht,b.r0,b.r4,mn,lo,pay1,c.f1,c.f9,c.f21,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
theorem capsF32x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2050562160,947824792,-1151551422,406410916,551065206,-838193972,-163532131,0,210711251,1531210641,5248489,124465021,-405019992,150,40472945,0,8104279⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF32_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨1875143520,1310021864,-1236153096,426958451,600974385,-1027932535,-162486816,0,254784874,0,5228014,219243935,-408530411,150,29032440,947248,9730593⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF32_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,band.cap,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee,c.f0,c.f1,c.f9,c.f15,c.f22,c.f24,b.n0,b.n1,b.p8,b.p10,b.p14,b.tn,b.dn,b.bn,b.ixn,band.zn,band.cap,cut,hi]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee,c.f0,c.f1,c.f9,c.f15,c.f22,c.f24,b.n0,b.n1,b.p8,b.p10,b.p14,b.tn,b.dn,b.bn,b.ixn,band.zn,band.cap,cut,hi,zz]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,hi,jj,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,hi,jj,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,lo,pay1,c.f0,c.f1,c.f9,c.f24,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,band.cap,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee,c.f0,c.f1,c.f9,c.f15,c.f22,c.f24,b.n0,b.n1,b.p8,b.p14,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,band.cap,cut,hi]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee,c.f0,c.f1,c.f9,c.f15,c.f22,c.f24,b.n0,b.n1,b.p8,b.p14,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,band.cap,cut,hi,zz]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,hi,jj,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,jj,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,lo,pay1,c.f0,c.f1,c.f9,c.f24,b.r6,band.cc,band.xx,fee]
theorem capsG32x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (rg:Regular53 x db dt du ix back) (ri:wall1RowI x) (le:lossE x)
  (guards:Guard53 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6))
  (w:Witness53 .g 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2055901637,1024864149,-1162237774,402571600,563797309,-966368609,-247873600,0,49415613,1906642295,5200395,105308053,-329577481,150,43888545,0,17113718⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG32_0x53⟩⟩
 norm_num [Line53.total] at pay0
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  have guard:=(guards.1 rfl).1 cut
  rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,band.cap,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee,c.f0,c.f1,c.f13,c.f21,c.f22,c.f25,b.n0,b.n1,b.p8,b.p10,b.p14,b.tn,b.dn,b.bn,b.ixn,band.zn,band.cap,cut,guard,hi]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee,c.f0,c.f1,c.f13,c.f21,c.f22,c.f25,b.n0,b.n1,b.p8,b.p10,b.p14,b.tn,b.dn,b.bn,b.ixn,band.zn,band.cap,cut,guard,hi,zz]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,hi,jj,zz,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.bn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,mn,guard,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n0,b.p9,b.p15,b.p16,b.tight42,b.bn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,mn,guard,lo,c.f0,c.f1,c.f9,c.f24,b.r6]
 ·rw [max_eq_right cut] at fee
  have guard:=(guards.1 rfl).2 cut
  rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,band.cap,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,lo,jj,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee,c.f0,c.f1,c.f13,c.f21,c.f22,c.f25,b.n0,b.n1,b.p14,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,band.cap,cut,guard,hi]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,lo,jj,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee,c.f0,c.f1,c.f13,c.f21,c.f22,c.f25,b.n0,b.n1,b.p14,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,band.cap,cut,guard,hi,zz]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,jj,zz,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee,c.f0,c.f1,c.f13,c.f21,c.f22,c.f25,b.n0,b.n1,b.p14,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,band.cap,cut,guard,lo,hi]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.bn,b.un,b.r0,b.r4,mn,cut,guard,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n0,b.p8,b.p9,b.p10,b.p15,b.s,b.bn,b.un,b.r0,b.r4,ri,mn,guard,lo,c.f0,c.f1,c.f9,c.f24]
theorem capsP32x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2129248265,1168349272,-1220373794,479037630,535754120,-759615644,-311284217,0,75183637,1491481122,5250513,125882380,-289960351,59253110,23791274,20767416,22082194⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP32_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2116386784,1282637967,-1209462063,469870554,535857734,-1005727988,-317769951,0,32735135,0,5247282,36348114,-235522942,58362150,9474939,24256416,23543878⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP32_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r4,ri,band.cap,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r4,ri,lo,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r4,ri,lo,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r4,ri,hi,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r4,ri,hi,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.s,b.op2,b.un,b.ht,b.r0,b.r4,lo,pay1,c.f1,c.f9,c.f21,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,band.cap,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,lo,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,lo,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,jj,zz,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,jj,zz,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.p8,b.p9,b.p10,b.p15,b.p16,b.s,b.op2,b.un,b.ht,b.r0,b.r4,mn,lo,pay1,c.f1,c.f9,c.f21,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
