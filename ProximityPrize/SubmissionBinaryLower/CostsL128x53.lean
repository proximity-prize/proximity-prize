import ProximityPrize.SubmissionBinaryLower.Normal53
import ProximityPrize.SubmissionBinaryLower.RatesL128x53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 9500000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem capsA128x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2071273835,1244155143,-1174045173,447735102,528473932,-926852197,-75616745,0,443436196,963454923,5213894,90370425,-486967814,147812216,29359451,0,24635345⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA128_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨1566460244,1245996797,-1175701305,450366258,527237695,-977603653,-68814456,0,445685194,0,5275624,61492706,-488658553,148706024,29610415,0,24784313⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA128_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
 ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,band.cap,jj,pay0,c.f1,c.f21,c.f24,c.f25,c.f26,b.r6,cc0,xx0,fee]
 ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f1,c.f21,c.f24,c.f25,c.f26,b.r6,cc0,band.xx,fee]
 ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f1,c.f21,c.f24,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.n3,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,mn,hi,jj,pay0,c.f1,c.f21,c.f24,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r3,b.r4,ri,lo,jj,pay0,c.f1,c.f21,c.f24,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·linarith only [b.hz,b.n0,b.p9,b.p10,b.p15,b.p16,b.s,b.cor,b.op2,b.tn,b.un,b.r0,b.r3,b.r4,mn,lo,pay1,c.f1,c.f21,b.r6,band.cc,band.xx,fee]
theorem capsE128x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)) : False:=by
 simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2284822891,1133075936,-1284353782,603551574,464508378,-785074643,-615821580,4910424,163583508,1303790779,5308316,0,150,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE128_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2213644639,1367147413,-1287463454,591422471,479224271,-802855994,-613119344,0,153890457,0,5306849,7337683,2528524,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE128_1x53⟩⟩
 norm_num [Line53.total] at pay1
 rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
 ·linarith only [b.hz,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r4,ri,band.cap,ab,pay0,c.f9,c.f15,b.r7,cc0]
 ·linarith only [b.hz,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r4,ri,ab,jj,pay0,c.f9,c.f15,b.r7,cc0]
 ·linarith only [b.hz,b.n1,b.n3,b.p13,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r4,ri,mn,ab,jj,pay0,c.f9,c.f15,b.r7,band.cc]
 ·linarith only [b.hz,b.n1,b.n3,b.p13,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r4,ri,mn,hi,jj,pay0,c.f9,c.f15,b.r7,band.cc]
 ·linarith only [b.hz,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.sn,b.ha,b.r0,b.r4,ri,hi,jj,pay0,c.f9,c.f15,b.r7,band.cc]
 ·linarith only [b.n3,b.p9,b.p13,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,ri,le,mn,lo,pay1,c.f1,c.f9,c.f24,c.f26,b.r6,b.r7,band.cc]
theorem capsF128x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2065526516,1088301402,-1161089403,405781365,559638037,-918370446,-144405708,0,253792176,1125760162,5277887,80601904,-411865909,67716748,29757234,0,9761238⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF128_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2060633617,1234167245,-1164746505,401115333,567383442,-968498475,-146306652,0,248093640,0,5213281,53468091,-404606380,150,29966491,0,9586391⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF128_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
  ·linarith only [b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,band.cap,ab,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,hi,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,hi,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.p9,b.p15,b.p16,b.s,b.op2,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,mn,lo,pay1,c.f1,c.f9,c.f21,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,band.cap,ab,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,cut,ab,jj,zz,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,hi,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.un,b.r3,b.r4,ri,cut,lo,jj,pay0,c.f1,c.f13,c.f21,c.f22,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.p9,b.p10,b.p15,b.s,b.op2,b.un,b.ht,b.r3,b.r4,mn,cut,lo,pay1,c.f1,c.f9,c.f21,c.f24,c.f26,band.cc,band.xx,fee]
theorem capsG128x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (rg:Regular53 x db dt du ix back) (ri:wall1RowI x) (le:lossE x)
  (guards:Guard53 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6))
  (w:Witness53 .g 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨1350138787,1120761610,-1136390447,383073899,561777638,535896525,-241165989,0,50000000000,586242490,5324467,42299312,-303596048,150,30033604,752972,20133653⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG128_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨1020757203,892756351,-1132938865,380776139,561199349,-598622677,-240164799,0,50000000000,2101356502,5329838,19848138,-303079279,150,29934278,144619,20323163⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG128_1x53⟩⟩
 norm_num [Line53.total] at pay1
 have pay2:=prices ⟨928645093,893920016,-1132533605,381794686,559843299,-423217307,-240309917,0,50000000000,1742742845,5329838,17362689,-302595512,150,29944793,861353,20025827⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG128_2x53⟩⟩
 norm_num [Line53.total] at pay2
 have pay3:=prices ⟨2025169714,889532174,-1127010126,381003063,555507683,-936510446,-236715629,0,40100355,2032980620,5272307,35932834,-303019516,150,30614149,798457,19796412⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG128_3x53⟩⟩
 norm_num [Line53.total] at pay3
 have pay4:=prices ⟨2018595264,968316083,-1126969504,386381435,550622738,-937003873,-234478023,0,20726362,1141845141,5220881,22177621,-304824237,150,31806152,2766633,18811099⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG128_4x53⟩⟩
 norm_num [Line53.total] at pay4
 have pay5:=prices ⟨360276978,1500,-30726,-8437,24176,-15438,-8587,0,1933,0,19549,7945,271,150,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG128_5x53⟩⟩
 norm_num [Line53.total] at pay5
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  have guard:=(guards.2.2 rfl).1 cut
  rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
  ·rcases rg.tiny with alt|⟨alt,hot128⟩
   ·linarith only [b.n0,b.p9,b.p15,b.p16,b.s,b.tight42,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,mn,band.cap,ab,pay1,alt.f4,c.f1,c.f9,c.f24,b.r6,cc0,xx0,fee]
   ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.un,b.r0,ri,mn,band.cap,ab,pay0,alt.f4,c.f13,c.f21,hot128,cc0,xx0,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.un,b.ht,b.r0,ab,jj,zz,pay3,c.f13,c.f21,c.f25,c.f26,rg.h128,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,ab,jj,pay3,c.f1,c.f13,c.f21,c.f22,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,jj,pay4,c.f0,c.f13,c.f15,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,lo,jj,pay4,c.f0,c.f13,c.f15,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.p9,b.p15,b.p16,b.tight42,b.bn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,mn,guard,lo,pay5,c.f0,c.f1,c.f9,c.f24,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  have guard:=(guards.2.2 rfl).2 cut
  rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
  ·rcases rg.tiny with alt|⟨alt,hot128⟩
   ·linarith only [b.n0,b.p9,b.p10,b.p15,b.s,b.tight42,b.un,b.r3,b.r4,mn,cut,band.cap,ab,pay2,alt.f4,c.f1,c.f9,c.f24,cc0,xx0,fee]
   ·linarith only [b.n0,b.n3,b.p8,b.p9,b.p15,b.bn,b.un,b.r0,b.r3,b.r4,ri,mn,band.cap,ab,pay0,alt.f4,alt.f13,c.f0,c.f1,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.r3,b.r4,ri,ab,jj,zz,pay3,c.f0,c.f13,c.f21,c.f25,c.f26,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.r3,b.r4,ri,mn,ab,jj,pay3,c.f0,c.f13,c.f21,c.f25,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,lo,jj,pay4,c.f0,c.f13,c.f15,c.f25,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.un,b.r3,b.r4,ri,cut,lo,jj,pay4,c.f0,c.f13,c.f15,c.f25,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.p9,b.p10,b.p15,b.tight42,b.bn,b.un,b.r3,b.r4,mn,cut,guard,lo,pay5,c.f0,c.f1,c.f9,c.f24,band.cc,band.xx,fee]
theorem capsP128x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2097950738,1046983742,-1193415175,459975824,532362722,-992338246,-319441981,0,61393187,1490354941,5246515,106266769,-252620237,303745880,9279764,28060958,21886411⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP128_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2122803953,1163955695,-1214827333,465313780,544858849,-1010172329,-322426459,0,64857118,0,5249650,111751376,-250775109,42378688,10052931,27590665,22089494⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP128_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,band.cap,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,cc0,xx0,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,ab,jj,zz,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,ab,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,hi,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r4,ri,hi,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.un,b.r0,b.r4,ri,lo,pay1,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,band.cap,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,cc0,xx0,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,cut,ab,jj,zz,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,cc0,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.r0,b.r4,ri,mn,ab,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,b.r6,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,hi,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.un,b.r0,b.r4,ri,cut,lo,jj,pay0,c.f1,c.f9,c.f15,c.f24,c.f26,band.cc,band.xx,fee]
  ·linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,lo,pay1,c.f1,c.f9,c.f15,c.f24,c.f26,band.cc,band.xx,fee]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
