import ProximityPrize.SubmissionBinaryLower.Normal53
import ProximityPrize.SubmissionBinaryLower.RatesL1024x53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 9500000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem capsA1024x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2083298886,1247155502,-1176811461,452521269,525991545,-978512514,-65100778,0,451858163,183270215,5276824,42213535,-496898902,150672211,30094230,0,25112011⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA1024_0x53⟩⟩
 norm_num [Line53.total] at pay0
 simp only [Fee53] at fee
 rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
 ·linarith only [b.p9,b.p10,b.p14,b.p15,b.p16,b.s,b.cor,b.tn,b.un,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f1,c.f21,c.f22,b.r6,cc0,xx0,fee]
 ·linarith only [b.p9,b.p10,b.p15,b.p16,b.s,b.cor,b.tn,b.un,b.r0,b.r3,b.r4,ri,band.cap,mn,lo,pay0,c.f1,c.f21,c.f22,b.r6,band.cc,band.xx,fee]
theorem capsE1024x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)) : False:=by
 simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2166881977,1159762740,-1247372945,578474105,458802679,-764546444,-595167549,0,153061397,284628023,5299146,150,95507,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE1024_0x53⟩⟩
 norm_num [Line53.total] at pay0
 rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
 ·linarith only [b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,b.r4,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,cc0]
 ·linarith only [b.n1,b.n3,b.p13,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,b.r4,ri,band.cap,mn,lo,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,band.cc]
theorem capsF1024x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2068231059,1021648480,-1163481936,407713688,559698228,-967411616,-137517741,0,287224819,246318109,5277725,121351576,-417595325,150,30423618,0,9867181⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF1024_0x53⟩⟩
 norm_num [Line53.total] at pay0
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
  ·linarith only [b.n3,b.p9,b.p14,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,b.r6,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,band.cap,lo,pay0,c.f1,c.f13,c.f21,c.f22,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
  ·linarith only [b.n3,b.p9,b.p10,b.p14,b.p15,b.tn,b.un,b.r3,b.r4,ri,cut,ab,jj,pay0,c.f1,c.f13,c.f21,c.f22,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.r3,b.r4,ri,mn,cut,band.cap,lo,pay0,c.f1,c.f13,c.f21,c.f22,band.cc,band.xx,fee]
theorem capsG1024x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (rg:Regular53 x db dt du ix back) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2018327983,878328113,-1123314185,373131449,560852140,-933983289,-237539016,0,50000000000,11475209357,5248313,48264938,-298144640,150,28803653,739610,20079040⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG1024_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2029611418,872204353,-1129317655,383111731,555847994,-938959425,-232884012,0,18125956,0,5280035,50834274,-303553048,150,31200355,3543263,18724782⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG1024_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,pay1,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.tn,b.un,b.r3,b.r4,ri,mn,ab,jj,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,cc0,xx0,fee]
  ·linarith only [b.n3,b.p9,b.p10,b.p15,b.un,b.r3,b.r4,ri,mn,cut,lo,pay1,c.f0,c.f13,c.f21,c.f25,c.f26,band.cc,band.xx,fee]
theorem capsP1024x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2030087234,868608188,-1135443298,429297697,514763495,-944060893,-292956222,0,50000000000,12728945243,5233878,41869974,-248858942,1050476,10217628,20526607,24401460⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP1024_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have pay1:=prices ⟨2034585551,878418632,-1139160050,434653072,512503451,-947156223,-299978966,0,62948552,0,5235733,41884809,-241579397,41548392,9128025,27284295,20628467⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP1024_1x53⟩⟩
 norm_num [Line53.total] at pay1
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
  ·linarith only [b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,cc0,xx0,fee]
  ·linarith only [b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,lo,pay1,c.f0,c.f9,c.f15,c.f24,b.r6,band.cc,band.xx,fee,c.f1,c.f13,c.f21,c.f22,c.f25,c.f26,b.n0,b.p8,b.p10,b.p14,b.tn,b.dn,b.bn,b.ixn,band.zn,mn,band.cap,cut]
 ·rw [max_eq_right cut] at fee
  rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,ab,jj,pay0,c.f0,c.f9,c.f15,c.f24,cc0,xx0,fee]
  ·linarith only [b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,lo,pay1,c.f0,c.f9,c.f15,c.f24,band.cc,band.xx,fee]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
