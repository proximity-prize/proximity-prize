import ProximityPrize.SubmissionBinaryLower.Normal53
import ProximityPrize.SubmissionBinaryLower.RatesL64x53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 9500000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem capsA64x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2075936827,1240091689,-1170298726,445960807,527128168,-973088674,-85151037,0,302824876,1337995387,5277264,41675087,-480772224,145356091,29345631,0,24225991⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA64_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨1334548073,975518522,-1150695182,465156115,491606926,-956762741,-106560459,0,222403791,0,5278590,91925846,-431976515,110900893,28831024,14143637,18483458⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA64_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
 ·linarith only [b.hz,b.p9,b.p10,b.p14,b.p15,b.p16,b.cor,b.un,b.r0,b.r3,b.r4,ri,band.cap,ab,pay0,c.f1,c.f21,c.f22,b.r6,cc0,xx0,fee,c.f0,c.f9,c.f13,c.f15,c.f24,c.f25,c.f26,b.n0,b.n1,b.n3,b.p8,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,mn,zz]
 ·linarith only [b.hz,b.p9,b.p10,b.p14,b.p15,b.p16,b.cor,b.un,b.r0,b.r3,b.r4,ri,band.cap,ab,pay0,c.f1,c.f21,c.f22,b.r6,cc0,band.xx,fee,c.f0,c.f9,c.f13,c.f15,c.f24,c.f25,c.f26,b.n0,b.n1,b.n3,b.p8,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,mn,zz]
 ·linarith only [b.hz,b.p9,b.p10,b.p15,b.p16,b.s,b.cor,b.un,b.r0,b.r3,b.r4,ri,band.cap,hi,zz,pay0,c.f1,c.f21,c.f22,b.r6,band.cc,band.xx,fee,c.f0,c.f9,c.f13,c.f15,c.f24,c.f25,c.f26,b.n0,b.n1,b.n3,b.p8,b.p14,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,mn,lo]
 ·linarith only [b.p9,b.p10,b.p15,b.p16,b.s,b.cor,b.tn,b.un,b.r0,b.r3,b.r4,ri,mn,hi,jj,pay0,c.f1,c.f21,c.f22,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.p9,b.p10,b.p15,b.p16,b.s,b.cor,b.tn,b.un,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f1,c.f21,c.f22,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,lo,pay1,c.f0,c.f1,c.f21,c.f25,b.r6,band.cc,band.xx,fee]
theorem capsF64x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2061718035,1085167494,-1157720287,402302480,560311105,-962613285,-154863025,0,246175079,1341884763,5278115,67574830,-404539770,150,30122939,0,9468273⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF64_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨1663937817,1005861182,-1180938687,411181885,570768104,-981949689,-147686407,0,252748514,0,5218838,211540999,-406099019,150,28967799,384090,9739498⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF64_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  ·linarith only [b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,band.cap,ab,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,band.cap,ab,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,band.cap,hi,zz,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,hi,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,lo,pay1,c.f0,c.f9,c.f24,b.r6,band.cc,band.xx,fee,c.f1,c.f13,c.f15,c.f21,c.f22,c.f25,c.f26,b.n1,b.p8,b.p14,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,band.cap,cut]
 ·rw [max_eq_right cut] at fee
  rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,band.cap,ab,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.un,b.r3,b.r4,ri,cut,band.cap,ab,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,cut,band.cap,hi,zz,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,hi,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,lo,pay1,c.f0,c.f9,c.f24,b.r6,band.cc,band.xx,fee,c.f1,c.f13,c.f15,c.f21,c.f22,c.f25,c.f26,b.n1,b.p8,b.p14,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,band.cap,cut]
theorem capsG64x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (rg:Regular53 x db dt du ix back) (ri:wall1RowI x) (le:lossE x)
  (guards:Guard53 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6))
  (w:Witness53 .g 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2023625470,894112780,-1124897950,384850382,550417586,-756091064,-240327244,0,28462609,1066181255,5273362,24131734,-302101184,150,30639655,786983,19686864⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG64_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨200404812,88705314,-111441812,38350604,54307294,-92657598,-23747158,0,2621423,110921052,521841,2532104,-29861999,150,2978318,136679,1948761⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG64_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  have guard:=(guards.2.1 rfl).1 cut
  rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,band.cap,ab,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,band.cap,ab,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.un,b.r0,ri,band.cap,hi,zz,pay0,c.f1,c.f13,c.f21,c.f22,rg.h64,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,hi,jj,pay1,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay1,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n0,b.p9,b.p15,b.p16,b.tight42,b.bn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,mn,guard,lo,c.f0,c.f1,c.f9,c.f24,b.r6]
 ·rw [max_eq_right cut] at fee
  have guard:=(guards.2.1 rfl).2 cut
  rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,band.cap,ab,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,band.cap,ab,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,cut,band.cap,hi,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,hi,jj,pay1,c.f0,c.f13,c.f21,c.f25,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay1,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n0,b.n3,b.p9,b.p10,b.p15,b.bn,b.un,b.r3,b.r4,ri,mn,guard,lo,c.f0,c.f1,c.f9,c.f24]
theorem capsP64x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2062379885,1031748469,-1163019052,446553303,520499194,-665619420,-317976269,0,66226326,868142194,5239710,26017546,-241658226,11890759,8156965,27240918,21217961⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP64_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2095247751,1150835305,-1191136763,456107320,534335680,-990442700,-318792270,0,60086697,0,5245746,49596470,-236997917,31103410,9117541,25666406,22139074⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP64_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  ·linarith only [b.p9,b.p14,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,band.cap,ab,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,cc0,xx0,fee]
  ·linarith only [b.p9,b.p14,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,band.cap,ab,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,cc0,band.xx,fee]
  ·linarith only [b.p9,b.p14,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,band.cap,hi,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.p9,b.p14,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,hi,jj,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.p9,b.p14,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,lo,jj,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r4,ri,lo,pay1,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  ·linarith only [b.p8,b.p9,b.p10,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.ht,b.r0,b.r4,cut,band.cap,ab,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,cc0,xx0,fee]
  ·linarith only [b.p8,b.p9,b.p10,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.ht,b.r0,b.r4,cut,band.cap,ab,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,cc0,band.xx,fee]
  ·linarith only [b.p8,b.p9,b.p10,b.p15,b.s,b.tight42,b.op3,b.un,b.ht,b.r0,b.r4,cut,band.cap,hi,zz,pay0,c.f9,c.f15,c.f24,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.p8,b.p9,b.p10,b.p15,b.s,b.tight42,b.op3,b.un,b.ht,b.r0,b.r4,mn,cut,hi,jj,pay0,c.f9,c.f15,c.f24,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.p8,b.p9,b.p10,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.ht,b.r0,b.r4,mn,lo,jj,pay0,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,lo,pay1,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
