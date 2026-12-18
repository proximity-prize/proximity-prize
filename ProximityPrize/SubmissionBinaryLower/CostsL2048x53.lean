import ProximityPrize.SubmissionBinaryLower.Normal53
import ProximityPrize.SubmissionBinaryLower.RatesL2048x53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 9500000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
theorem capsA2048x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨1781053058,1249169256,-1178668114,421282744,558776299,-980058743,-92493628,0,417126737,0,5276698,42212530,-467935596,139571631,30114610,0,23176304⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateA2048_0x53⟩⟩
 norm_num [Line53.total] at pay0
 simp only [Fee53] at fee
 have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
 linarith only [b.p9,b.p10,b.p15,b.p16,b.s,b.cor,b.tn,b.un,b.r0,b.r3,b.r4,ri,mn,lo,pay0,c.f1,c.f21,c.f22,b.r6,band.cc,band.xx,fee]
theorem capsE2048x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)) : False:=by
 simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2165873320,1157563511,-1246539625,575731412,460851378,-768027336,-595128806,0,926275103,0,5298730,150,334988,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE2048_0x53⟩⟩
 norm_num [Line53.total] at pay0
 have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
 linarith only [b.n1,b.n3,b.p13,b.p16,b.p17,b.un,b.sn,b.ha,b.r0,b.r4,ri,mn,lo,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,b.r7,band.cc]
theorem capsF2048x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2087929064,1028646054,-1174316915,411245895,565189447,-976435043,-138725616,0,289640401,0,5329838,122345266,-421636642,2278083690,30737273,0,9965814⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateF2048_0x53⟩⟩
 norm_num [Line53.total] at pay0
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
  linarith only [b.n3,b.p9,b.p15,b.p16,b.tn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,pay0,c.f0,c.f13,c.f21,c.f22,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
  linarith only [b.n3,b.p8,b.p9,b.p15,b.tn,b.un,b.r0,b.r3,b.r4,ri,mn,cut,lo,pay0,c.f0,c.f13,c.f21,c.f22,band.cc,band.xx,fee]
theorem capsG2048x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (rg:Regular53 x db dt du ix back) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2029743554,873277778,-1129434547,382910111,556146962,-939056773,-232843516,0,18174304,0,5280027,50798747,-303964800,2346363914,31226293,3501703,18750568⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateG2048_0x53⟩⟩
 norm_num [Line53.total] at pay0
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
  linarith only [b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,mn,lo,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,b.r6,band.cc,band.xx,fee]
 ·rw [max_eq_right cut] at fee
  have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
  linarith only [b.n3,b.p8,b.p9,b.p15,b.un,b.r0,b.r3,b.r4,ri,mn,cut,lo,pay0,c.f0,c.f13,c.f21,c.f25,c.f26,band.cc,band.xx,fee]
theorem capsP2048x53 (b:Base53 x z ee db dt du ix sl back) (c:Faces53 x db dt du ix back)
  (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) 0) : False:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 have mn:=band.mn
 norm_num at mn
 have pay0:=prices ⟨2031963284,877979787,-1138993791,434399876,512618186,-947017761,-299678459,0,63141896,0,5235650,41884145,-242145269,770506,9136876,27420821,20602256⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_right (by decide)];exact ⟨rfl,rateP2048_0x53⟩⟩
 norm_num [Line53.total] at pay0
 simp only [Fee53] at fee
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
 ·rw [max_eq_left cut] at fee
  have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
  linarith only [b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,ri,lo,pay0,c.f0,c.f9,c.f15,c.f24,b.r6,band.cc,band.xx,fee,c.f1,c.f13,c.f21,c.f22,c.f25,c.f26,b.n0,b.n1,b.p8,b.p10,b.tn,b.dn,b.bn,b.ixn,band.zn,mn,band.cap,cut]
 ·rw [max_eq_right cut] at fee
  have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
  linarith only [b.n3,b.p8,b.p9,b.p10,b.p15,b.un,b.r0,b.r4,ri,mn,cut,lo,pay0,c.f0,c.f9,c.f15,c.f24,band.cc,band.xx,fee,c.f1,c.f13,c.f21,c.f22,c.f25,c.f26,b.n0,b.n1,b.p14,b.tn,b.dn,b.sn,b.bn,b.ixn,band.zn,band.cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
