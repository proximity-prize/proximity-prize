import ProximityPrize.SubmissionBinaryLower.Faces53
import ProximityPrize.SubmissionBinaryLower.RatesL2048x53

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}

theorem capsA2048x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .a 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨1545313469,1199227926,-1191156840,406779446,583680273,-990459420,-83080318,0,444592963,0,5279395,52859666,-486260921,148674864,28975743,0,24701171⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA2048_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
  linarith only [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.op1,b.tn,b.un,b.ixn,ri,mn,lo,pay0,b.r6,c.f9,c.f17,band.cc,band.xx,fee]

theorem capsE2048x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):False:=by
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2197532348,1215855195,-1270680251,560050662,496636567,-827635432,-611162165,0,998905499,0,5329838,35347695,378602,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE2048_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
  linarith only [b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.op1,b.dn,b.un,b.ht,b.ixn,ri,mn,lo,pay0,b.r6,b.r7,c.f8,c.f12,band.cc]

theorem capsF2048x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .f 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2086262218,1062596905,-1172957278,404174625,571128405,-975302730,-148788605,0,294502109,0,5329838,104140023,-412224841,2233877396,25458161,0,10355958⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF2048_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
    linarith only [b.n3,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.p17,b.op1,b.un,b.ht,b.ixn,ri,mn,lo,pay0,b.r6,c.f8,c.f14,c.f16,c.f17,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
    linarith only [b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.un,b.ht,ri,mn,cut,lo,pay0,c.f0,c.f6,c.f16,c.f17,band.cc,band.xx,fee]

theorem capsG2048x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .g 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2033100000,868810369,-1132093293,377058145,564213146,-941270991,-234995295,0,42152550,0,5283127,61513004,-303988758,2379911642,30246090,13047821,16006703⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG2048_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
    linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.un,b.ixn,ri,mn,lo,pay0,b.r6,c.f6,c.f11,c.f16,c.f18,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
    linarith only [b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.un,ri,mn,cut,lo,pay0,c.f6,c.f16,c.f18,band.cc,band.xx,fee]

theorem capsP2048x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
    (ri:wall1RowI x) (le:lossE x)
    (w:Witness53 .p 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0):False:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨1487064905,863188620,-1133637986,407666950,534890769,-942557419,-308591123,0,69439656,0,5232924,41862338,-232118470,626473,5795786,17398576,26169420⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP2048_0x53⟩⟩
  norm_num [Line53.total] at pay0
  simp only [Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw [max_eq_left cut] at fee
    have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
    linarith only [b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p15,b.p16,b.dn,b.un,b.ixn,ri,lo,pay0,b.r6,b.r7,c.f11,c.f12,c.f16,c.f18,band.cc,band.xx,fee]
  · rw [max_eq_right cut] at fee
    have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
    linarith only [b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.un,ri,mn,cut,lo,pay0,c.f6,c.f7,c.f11,band.cc,band.xx,fee]
