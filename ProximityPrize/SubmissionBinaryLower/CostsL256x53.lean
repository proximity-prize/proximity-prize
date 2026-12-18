import ProximityPrize.SubmissionBinaryLower.Normal53
import ProximityPrize.SubmissionBinaryLower.RatesL256x53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 9500000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem capsA256x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2072444900,1207394396,-1175234171,452196479,525018434,-977214613,-67952248,0,444775442,425098297,5212434,115089367,-494187375,148258631,30885331,0,24709747⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA256_0x53⟩⟩
 norm_num [Line53.total] at pay0
 simp only [Fee53] at fee
 rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
 ·linarith only [b.p9,b.p10,b.p14,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.ht,b.r0,b.r3,b.r4,ab,jj,pay0,c.f13,c.f15,c.f25,c.f26,b.r6,cc0,xx0,fee]
 ·linarith only [b.p9,b.p10,b.p14,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.ht,b.r0,b.r3,b.r4,ab,jj,pay0,c.f13,c.f15,c.f25,c.f26,b.r6,cc0,band.xx,fee]
 ·linarith only [b.p9,b.p10,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.ht,b.r0,b.r3,b.r4,mn,ab,jj,pay0,c.f13,c.f15,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.p9,b.p10,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.ht,b.r0,b.r3,b.r4,mn,lo,jj,pay0,c.f13,c.f15,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.p9,b.p10,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.ht,b.r0,b.r3,b.r4,mn,lo,jj,pay0,c.f13,c.f15,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.hz,b.p9,b.p10,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.r0,b.r3,b.r4,mn,lo,jj,pay0,c.f13,c.f15,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.p9,b.p10,b.p15,b.p16,b.s,b.tight42,b.op3,b.un,b.ht,b.r0,b.r3,b.r4,band.cap,mn,lo,pay0,c.f13,c.f15,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
theorem capsE256x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)) : False:=by
 simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2191124518,1217553964,-1268155243,581904170,472680219,-785753882,-607095174,0,159606258,1780962135,5303061,29069377,150,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE256_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2171278518,1169804800,-1251064419,591354656,449004926,-748315289,-595026884,75,148607334,0,5300392,0,1461704,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE256_1x53⟩⟩
 norm_num [Line53.total] at pay1
 rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
 ·linarith only [b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,cc0]
 ·linarith only [b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,cc0]
 ·linarith only [b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,ri,mn,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,band.cc]
 ·linarith only [b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,ri,mn,lo,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,band.cc]
 ·linarith only [b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,ri,mn,lo,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,band.cc]
 ·linarith only [b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,ri,mn,lo,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,band.cc]
 ·linarith only [b.hz,b.n1,b.n3,b.p13,b.p16,b.p17,b.op1,b.tn,b.un,b.sn,b.ha,b.r0,b.r4,ri,mn,lo,pay1,c.f9,c.f15,c.f24,b.r7,band.cc]
theorem capsF256x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2066366397,1165609542,-1161832391,403537063,562501103,-966037866,-145111062,0,283426971,1604323418,5277837,42221639,-410602832,150,29363087,0,9771688⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF256_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2061596278,953111483,-1162471617,404665004,561905513,-966570217,-142659094,0,279292307,0,5238557,173776309,-409903552,150,30921102,0,9616325⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF256_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  ·linarith only [b.n3,b.p9,b.p14,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,b.r6,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p14,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,b.r6,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f1,c.f13,c.f21,c.f22,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f1,c.f13,c.f21,c.f22,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f1,c.f13,c.f21,c.f22,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,pay1,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.tn,b.un,b.r3,b.r4,ri,cut,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.tn,b.un,b.r3,b.r4,ri,cut,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.r3,b.r4,ri,mn,cut,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.r3,b.r4,ri,mn,cut,lo,jj,pay0,c.f1,c.f13,c.f21,c.f22,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.r3,b.r4,ri,mn,cut,lo,jj,pay0,c.f1,c.f13,c.f21,c.f22,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.r3,b.r4,ri,mn,cut,lo,jj,pay0,c.f1,c.f13,c.f21,c.f22,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,lo,pay1,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
theorem capsG256x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (rg:Regular53 x db dt du ix back) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2024247781,895921509,-1126516228,380256410,555619371,-935875481,-238999381,0,50584491,3088256273,5272282,29493566,-299274840,150,28566656,1707256,19987401⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG256_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2024000494,969110858,-1128482048,382725951,555537876,-938263527,-235000582,0,20143670,907417697,5246681,15423141,-303227059,150,31369688,3145869,18701206⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG256_1x53⟩⟩
 norm_num [Line53.total] at pay1
 have pay2:=prices ⟨2032449600,1016225550,-1138924830,387504915,559455715,-946960331,-236770840,0,19320297,0,5222484,34632085,-303065076,150,31672709,4189365,18381336⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG256_2x53⟩⟩
 norm_num [Line53.total] at pay2
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.un,b.ht,b.r0,mn,ab,jj,pay0,c.f13,c.f21,c.f22,c.f26,rg.h256,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,zz,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay1,c.f1,c.f13,c.f22,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay1,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,pay2,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.r3,b.r4,ri,ab,jj,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,lo,jj,pay1,c.f0,c.f13,c.f21,c.f25,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,lo,jj,pay1,c.f0,c.f13,c.f21,c.f25,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,lo,pay2,c.f1,c.f9,c.f15,c.f24,c.f26,band.cc,band.xx,fee]
theorem capsP256x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2022232859,849336269,-1128626271,428130825,510253112,-938383637,-294867160,0,68930385,3670301368,5233287,29222774,-244768313,74743424,9733848,21150397,23730314⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP256_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2056109443,1015814616,-1157658943,445442065,517120432,-962562197,-299601531,0,48564690,337771852,5238827,26625685,-251163541,64260199,11069127,26580426,21294451⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP256_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  ·linarith only [b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,cc0,xx0,fee]
  ·linarith only [b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,cc0,band.xx,fee]
  ·linarith only [b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,lo,jj,pay1,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee,c.f0,c.f13,c.f21,c.f22,c.f25,b.n0,b.n1,b.p8,b.p10,b.p14,b.tn,b.dn,b.bn,b.ixn,band.zn,mn,band.cap,cut,hi]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,lo,jj,pay1,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee,c.f0,c.f13,c.f21,c.f22,c.f25,b.n0,b.n1,b.p8,b.p10,b.p14,b.tn,b.dn,b.bn,b.ixn,band.zn,mn,band.cap,cut,hi]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,band.cap,lo,pay1,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee,c.f0,c.f13,c.f21,c.f22,c.f25,b.n0,b.n1,b.p8,b.p10,b.p14,b.tn,b.dn,b.bn,b.ixn,band.zn,mn,cut]
 ·rw [max_eq_right cut] at fee
  rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,cc0,xx0,fee]
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,cut,ab,jj,zz,pay0,c.f0,c.f9,c.f15,c.f24,cc0,band.xx,fee]
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,band.cc,band.xx,fee]
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,lo,jj,pay0,c.f0,c.f9,c.f15,c.f24,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,lo,jj,pay1,c.f1,c.f9,c.f15,c.f24,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,lo,jj,pay1,c.f1,c.f9,c.f15,c.f24,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,band.cap,lo,pay1,c.f1,c.f9,c.f15,c.f24,c.f26,band.cc,band.xx,fee]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
