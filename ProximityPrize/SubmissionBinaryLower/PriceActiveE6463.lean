import ProximityPrize.SubmissionBinaryLower.MoveDebitE64span0allxmov12863
import ProximityPrize.SubmissionBinaryLower.MoveDebitE64span0allxmov64eq63
import ProximityPrize.SubmissionBinaryLower.MoveDebitE64w00allxmov64eqc263
import ProximityPrize.SubmissionBinaryLower.MoveDebitE64w00allxmov64eqc363
import ProximityPrize.SubmissionBinaryLower.MoveDebitE64w00allxmov64eqc563
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteE64y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeE64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowIII x) (le:lossEven72 x)
 (w:Witness53 .even P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨2134684448,1864998440,-1743547347,695469029,747325351,-286468707,-846041884,28009386,248301374,0,20000000,65359571,663623,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p0 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p2:=prices ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y60p2 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨3187124529,2864833791,-3672172515,1070463536,1149485084,-440409474,-1300853990,52693436,381760859,0,29245924,66593449,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE64y61 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p3
  simp only[Fee53] at fee
  constructor
  · have casesP:P=64∨128≤P:=by unfold Levels53 at lev;omega
    rcases casesP with rfl|hp2
    · have mn2:=band.mn
      norm_num at mn2
      have debitE64span0allxmov64eq:=prices ⟨413645262461,270748499823,-283414833037,139692781416,97951398037,-78143339488,-135784905379,4729188413,34634783390,45796475179,0,30,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,debitE64span0allxmov64eq⟩⟩
      norm_num[Line53.total,Line53.offset] at debitE64span0allxmov64eq
      linarith only[b.p17,b.op3,b.dn,b.op1,b.p9,b.r0,b.n1,b.p8,b.sn,b.p13,b.p16,b.ha,b.un,b.ht,b.n0,band.cc,mn,b.s,band.cap,b.r7,debitE64span0allxmov64eq]
    · have pp2:128≤(P:ℚ):=by exact_mod_cast hp2
      have mn2:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp2,band.mn]
      have debitE64span0allxmov128:=prices ⟨325642831332,238488165406,-273736378931,131519721729,96272435827,-44124866317,-129941484398,0,32090811888,12034054456,0,30,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,debitE64span0allxmov128 hp2⟩⟩
      norm_num[Line53.total,Line53.offset] at debitE64span0allxmov128
      linarith only[b.p14,b.ha,b.r7,b.p16,b.p17,b.ht,b.n1,b.dn,mn2,b.n0,band.cap,b.n3,b.r6,b.un,b.p13,b.r0,still.r2,b.sn,endcross,debitE64span0allxmov128,band.cc,pp2]
  · linarith only[low,b.si,b.p17,b.p13,b.sn,short41b,b.r6,mn,b.n3,b.p11,ri,b.p9,b.p16,still.r2,pp]
  · intro db0 dt0 du0 ix0
    linarith only[b.n3,b.p11,b.cor,db0,p0,du0,b.n0,dt0,b.p17,ix0,b.p16,p2,mn,still.r2,band.cc,b.op1,b.p13,b.bn,b.r6,b.p9,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · have casesP:P=64∨128≤P:=by unfold Levels53 at lev;omega
    rcases casesP with rfl|hp2
    · have mn2:=band.mn
      norm_num at mn2
      have debitE64w00allxmov64eqc2:=prices ⟨1184181004443,928264145002,-1091728305725,361261630288,380496300596,-141207506506,-439876912006,18040243252,137995893776,499733771835,10830704991,92191416436,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,debitE64w00allxmov64eqc2⟩⟩
      norm_num[Line53.total,Line53.offset] at debitE64w00allxmov64eqc2
      have debitE64w00allxmov64eqc3:=prices ⟨969238889505,937442196928,-1059191413233,339463995010,393176813002,-701817938802,-431849872489,15507750263,131058937613,854887854323,11038743408,43082772575,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,debitE64w00allxmov64eqc3⟩⟩
      norm_num[Line53.total,Line53.offset] at debitE64w00allxmov64eqc3
      have debitE64w00allxmov64eqc5:=prices ⟨5000000002560,5000000002560,-4999999999980,2180696856157,1991899613971,-4020448477087,-2400433252710,256385646762,586757059377,0,21476804149,30,45342793115,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,debitE64w00allxmov64eqc5⟩⟩
      norm_num[Line53.total,Line53.offset] at debitE64w00allxmov64eqc5
      rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
      · linarith only[b.r6,failure,b.p11,b.un,b.p13,i0,i2,b.n0,debitE64w00allxmov64eqc2,b.dn,b.sn,lm,band.cap,b.p16,gn,endcross,b.ha,i1,still.r2,b.p17,b.n1,crs3,jn,b.n3,b.r0]
      · linarith only[still.r2,b.un,i1,b.r0,b.p13,jn,i2,b.dn,band.cap,endcross,b.r6,b.n0,b.p17,still.r0,crs3,i0,failure,lm,b.p16,gn,debitE64w00allxmov64eqc2,b.n1,b.n3,b.sn,b.ha]
      · linarith only[b.p11,b.r6,b.ha,debitE64w00allxmov64eqc2,b.bn,b.n1,b.p13,jn,b.p16,crs3,b.tn,still.r2,gn,band.cc,band.cap,failure,b.sn,b.dn,lm,b.n3,b.n0,b.p17,b.un,i1,i2]
      · linarith only[b.un,b.p16,b.p17,b.p11,b.tn,i2,still.r2,b.sn,jn,b.bn,b.p13,crs3,failure,band.cc,debitE64w00allxmov64eqc3,gn,b.n0,b.n3,mn,lm,b.r6,b.dn,b.n1,b.ha,b.cor]
      · linarith only[b.p13,mn,still.r2,b.r6,b.n0,lm,failure,gn,debitE64w00allxmov64eqc3,jn,b.p11,b.r0,b.sn,crs3,b.p17,b.n1,i2,b.un,band.cc,endcross,i0,b.ha,b.dn,b.p16,b.n3]
      · rcases band.long64 rfl with lowtail|high|mass
        · linarith only[i0,lowtail]
        · linarith only[debitE64w00allxmov64eqc5,b.hz,failure,b.p13,b.p11,b.dn,b.op1,mn,b.n0,b.sn,still.r2,b.p17,high,b.r6,b.ha,b.n1,b.s,b.p9,band.cc,b.p16,b.tn,lm,b.un,gn]
        · linarith only[mass,b.r0,b.dn,b.p9,i0,b.sn,lm,mn,b.ha,still.r2,band.cc,b.p13,failure,b.p16,b.n0,debitE64w00allxmov64eqc3,b.n3,b.r6,b.p17,endcross,b.n1,crs3,gn,jn,b.un]
    · have pp2:128≤(P:ℚ):=by exact_mod_cast hp2
      have mn2:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp2,band.mn]
      have prior:=prices ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE128y62 hp2⟩⟩
      norm_num[Line53.total,Line53.offset] at prior
      have debitE64span0allxmov128:=prices ⟨325642831332,238488165406,-273736378931,131519721729,96272435827,-44124866317,-129941484398,0,32090811888,12034054456,0,30,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,debitE64span0allxmov128 hp2⟩⟩
      norm_num[Line53.total,Line53.offset] at debitE64span0allxmov128
      linarith only[b.ha,b.sn,b.r6,prior,b.p17,b.n1,still.r2,band.cap,mn2,b.p16,b.p13,band.cc,b.r0,b.cor,b.n0,failure,b.dn,b.un,still.r0,p3,debitE64span0allxmov128,crs3,jn,gn,lm,pp2]
  · linarith only[p2,gn,b.bn,b.op1,b.cor,low,b.r0,b.dn,b.p16,b.tn,lm,mn,b.r7,b.un,b.ha,b.r6,jt,b.p13,b.n0,b.sn,failure,band.cc,b.r4,b.ht,pp]
  · linarith only[b.cor,b.p17,b.p16,lm,jt,b.r0,p3,b.ht,still.r2,b.r6,b.ha,b.dn,b.p13,endcross,b.n0,p2,gn,b.sn,b.r7,band.cc,jo,b.un,failure,mn,pp]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
