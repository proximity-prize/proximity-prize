import ProximityPrize.SubmissionBinaryLower.Normal53
import ProximityPrize.SubmissionBinaryLower.RatesL512x53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 9500000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem capsA512x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2082430385,1142810029,-1176043155,450653057,527219907,-977872664,-68560380,0,449031143,1559604016,5276875,118221184,-494633803,151927154,30110334,0,24946175⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA512_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨1764326361,1248898618,-1178418589,421301708,558549530,-979850938,-92991503,0,416433012,0,5276715,42212665,-466411237,138873989,29974111,0,23145640⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA512_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
 ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,cc0,xx0,fee]
 ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,cc0,band.xx,fee]
 ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f0,c.f13,c.f21,c.f22,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.p9,b.p10,b.p15,b.p16,b.s,b.cor,b.tn,b.un,b.r0,b.r3,b.r4,ri,mn,lo,pay1,c.f1,c.f21,c.f22,b.r6,band.cc,band.xx,fee]
theorem capsE512x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)) : False:=by
 simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2183403383,1199544712,-1261596836,576352095,472770419,-787437125,-603612813,0,158103413,1870537086,5301324,22149866,150,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE512_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2881843801,915346041,-1453363317,680323304,528409659,-974260209,-692693658,31365282,175582711,0,5329838,0,1329978,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE512_1x53⟩⟩
 norm_num [Line53.total] at pay1
 rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
 ·linarith only [b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,cc0]
 ·linarith only [b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,cc0]
 ·linarith only [b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,ri,mn,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,band.cc]
 ·linarith only [b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,band.cc]
 ·linarith only [b.n1,b.p13,b.p16,b.p17,b.op3,b.op1,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,ri,mn,lo,pay1,c.f0,c.f9,c.f15,b.r6,b.r7,band.cc]
theorem capsF512x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2067288544,963693407,-1162650556,405870433,560847105,-966717238,-141088004,0,284936958,1705172067,5277781,149671863,-415151012,745482523,30348940,0,9791847⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF512_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2067921385,1067349192,-1163207987,406560986,560622784,-967183470,-139237873,0,284580018,0,5277743,97313879,-414600558,150,30364596,0,9809276⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF512_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.hz,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,pay1,c.f1,c.f13,c.f21,c.f22,b.r6,band.cc,band.xx,fee,c.f0,c.f9,c.f15,c.f24,c.f25,c.f26,b.n0,b.n1,b.p8,b.p10,b.p14,b.tn,b.dn,b.bn,b.ixn,band.zn,band.cap,cut]
 ·rw [max_eq_right cut] at fee
  rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,ab,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,cut,ab,jj,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,ab,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,cut,ab,jj,zz,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.hz,b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,lo,pay1,c.f1,c.f13,c.f21,c.f22,band.cc,band.xx,fee,c.f0,c.f9,c.f15,c.f24,c.f25,c.f26,b.n0,b.n1,b.p8,b.p14,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,band.cap]
theorem capsG512x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (rg:Regular53 x db dt du ix back) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2027604670,882746195,-1137294766,378694115,566146813,-944840629,-240417494,0,50000000000,6309992502,5208698,103185394,-302570286,150,29809510,582252,20176183⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG512_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2024939706,842532656,-1128638847,382399357,555995053,-938394110,-235002400,0,38546436,1876788220,5252342,76560766,-303385419,150,31317365,3281922,18696706⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG512_1x53⟩⟩
 norm_num [Line53.total] at pay1
 have pay2:=prices ⟨1568658642,1016746762,-1139850028,387039177,560691963,-947730840,-234974606,0,18292258,231373601,5329838,104272494,-306302418,150,31504128,3561205,18884496⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG512_2x53⟩⟩
 norm_num [Line53.total] at pay2
 have pay3:=prices ⟨1970619372,723253333,-1083751315,367149887,533861954,-901011541,-222535842,0,17214872,219361045,5229833,15253391,-292112674,150,30205007,3179382,18010449⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG512_3x53⟩⟩
 norm_num [Line53.total] at pay3
 have pay4:=prices ⟨2029603888,872150387,-1129310993,383546341,555407836,-938953877,-232463201,0,17818179,0,5280036,50836299,-303334703,150,31326903,3444617,18721721⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG512_4x53⟩⟩
 norm_num [Line53.total] at pay4
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
  ·linarith only [b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,cc0,xx0,fee]
  ·linarith only [b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,zz,pay1,c.f0,c.f13,c.f15,c.f21,b.r6,cc0,band.xx,fee]
  ·linarith only [b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,ab,jj,pay1,c.f0,c.f13,c.f15,c.f21,b.r6,band.cc,band.xx,fee]
  ·rcases rg.mid with alt|alt
   ·linarith only [b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay2,alt.f3,c.f0,b.r6,band.cc,band.xx,fee,c.f1,c.f9,c.f13,c.f15,c.f21,c.f22,c.f24,c.f25,c.f26,b.p8,b.p10,b.p14,b.tn,b.bn,b.ixn,band.zn,mn,band.cap,cut,zz]
   ·linarith only [b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay3,alt.f27,c.f0,c.f15,c.f24,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,pay4,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
  ·linarith only [b.n1,b.n3,b.p9,b.p10,b.p15,b.bn,b.un,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,cc0,xx0,fee]
  ·linarith only [b.n1,b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,cut,ab,jj,zz,pay1,c.f0,c.f13,c.f15,c.f21,cc0,band.xx,fee]
  ·linarith only [b.n1,b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,ab,jj,pay1,c.f0,c.f13,c.f15,c.f21,band.cc,band.xx,fee]
  ·rcases rg.mid with alt|alt
   ·linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.un,b.r0,b.r3,b.r4,ri,cut,ab,jj,zz,pay2,alt.f3,c.f0,band.cc,band.xx,fee]
   ·linarith only [b.n1,b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,cut,ab,jj,zz,pay3,alt.f27,c.f0,c.f15,c.f24,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,lo,pay4,c.f0,c.f13,c.f21,c.f25,c.f26,band.cc,band.xx,fee]
theorem capsP512x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2017454023,837780556,-1124504548,433091619,501859726,-934951045,-288585956,0,48699428,2035118143,5232718,22528823,-248426877,3126673,11349729,24404465,21635787⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP512_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2035064545,879463277,-1139555821,435229631,512256492,-947485823,-300720466,0,62490100,0,5235930,41886389,-240229089,40837791,8997573,27035294,20707654⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP512_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
  ·linarith only [b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,cc0,xx0,fee]
  ·linarith only [b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,cc0,band.xx,fee]
  ·linarith only [b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,lo,pay1,c.f0,c.f9,c.f15,c.f24,b.r6,band.cc,band.xx,fee,c.f1,c.f13,c.f21,c.f22,c.f25,c.f26,b.n0,b.p8,b.p10,b.p14,b.tn,b.dn,b.bn,b.ixn,band.zn,mn,band.cap,cut]
 ·rw [max_eq_right cut] at fee
  rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,cc0,xx0,fee]
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,cut,ab,jj,zz,pay0,c.f0,c.f9,c.f15,c.f24,cc0,band.xx,fee]
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,band.cc,band.xx,fee]
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.un,b.r0,b.r4,ri,cut,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,band.cc,band.xx,fee]
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,lo,pay1,c.f9,c.f15,c.f24,band.cc,band.xx,fee,c.f0,c.f1,c.f13,c.f21,c.f22,c.f25,c.f26,b.n0,b.p14,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,band.cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
