import ProximityPrize.SubmissionBinaryLower.MoveDebitP32w003x63
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceCaseP32y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeP32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨2133898588,1896037278,-1780097976,501017068,969570819,-890661866,-424659799,0,131395609,1744129015,26737958,272458410,-463987283,48412671,30984022,10584980,51383063⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP32y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨2124363327,1899217386,-1783106475,497818435,975245120,-1098460102,-463516496,0,94182594,0,26782970,247449941,-381360706,31747258,3592758,18977034,54369258⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP32y60p1⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨14072809312,9990687148,-23887214711,5840446282,6378281561,-3434276745,-3599992132,0,364867523,213579947,0,463051179,-3330401495,2120,261139767,112097999,324925093⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP32y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have q0:=prices ⟨633166,609261,-430329,129600,299828,-333739,-134512,0,35728,136351,10000,65644,-117724,0,112,4884,17104⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP32a62p0⟩
  norm_num[Line53.total,Line53.offset] at q0
  have debitP32w003x:=prices ⟨184935123240,111391951271,-255666196638,65697593585,67414029788,-133111622271,-41308156260,0,10648494597,184329030843,106980488,32630777921,-36182798679,297007914,2768669315,2601169779,2884102049⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitP32w003x⟩
  norm_num[Line53.total,Line53.offset] at debitP32w003x
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.n1,b.p10,b.n3,b.p11,b.p16,b.cor,b.p14,b.p9,band.xx,b.r6,b.ht,band.cap,b.dn,band.cc,fee,b.r0,b.un,b.r4,b.n0,endcross,b.p15,p2]
    · linarith only[b.cor,b.p16,b.n1,b.tn,band.cc,b.n3,short41b,b.p11,b.p9,b.r6,fee,b.un,b.p14,band.cap,b.p8,b.p10,b.dn,band.xx,p2,b.p15,b.si,b.sn]
    · intro db0 dt0 du0 ix0
      linarith only[short41b,b.r6,band.cap,b.n1,b.p16,b.p14,q0,db0,b.n3,du0,b.p8,dt0,band.xx,band.cc,p2,ix0,b.p11,b.p15,fee,p0,b.p9,b.p10]
    intro j l g jn jt jo ln lm gn gm failure
    refine ⟨?_,?_,?_⟩
    · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[b.hm,band.cc,b.ht,gn,still.r0,u0,gm,b.sn,low,b.n0,jn,i2,b.r0,band.cap,b.p14,fee,b.op1,b.n3,lm,band.xx,p0,b.p9,b.hb,b.r6,failure,b.p16,b.p15]
      · linarith only[jn,i0,b.n3,debitP32w003x,b.p16,b.p9,lm,gn,failure,b.tn,b.r0,gm,b.hb,band.xx,short41b,u0,b.p15,band.cc,b.r6,i2,fee,b.sn,b.p14,still.r0,b.hm,p0]
      · linarith only[debitP32w003x,short41b,band.xx,failure,b.r6,fee,u0,p0,b.r0,b.hb,b.p14,q0,b.sn,b.tn,i2,band.cc,lm,b.hm,b.p15,b.n3,b.p9,gm,jn,still.r0,gn,b.p16]
      · linarith only[debitP32w003x,still.r0,jo,fee,i0,b.p15,i2,b.hm,q0,b.hb,b.p14,gn,b.bn,b.p16,failure,b.r0,lm,band.cc,band.xx,u0,jn,b.p9,b.sn,b.tn,b.r6,gm]
      · linarith only[jo,b.hm,short41b,b.sn,u0,lm,band.xx,b.p9,q0,b.tn,b.p15,b.p14,debitP32w003x,fee,i2,still.r0,jn,b.hb,band.cc,gn,b.r0,gm,b.p16,failure,i0,b.r6]
      · rcases band.long32 rfl with lowtail|high|mass
        · linarith only[i0,lowtail]
        · linarith only[gn,low,lm,b.ha,high,jn,b.p15,b.sn,b.p11,gm,mn,b.op1,b.p10,b.p9,b.n0,b.p16,p1,fee,b.p17,u0,failure,band.xx,band.cc,still.r0,b.n3,b.ht]
        · linarith only[u0,b.hm,lm,b.r0,band.cc,i0,short41b,failure,debitP32w003x,still.r0,jn,b.p15,mass,b.dn,q0,b.r6,b.sn,b.p9,fee,b.p16,b.hb,gn,b.p14,b.tn,band.xx,jo]
    · linarith only[band.cap,band.xx,b.p11,b.p15,b.ha,short41b,b.un,lm,gn,fee,b.bn,b.r6,b.n0,low,b.hm,band.cc,b.sn,p1,b.dn,b.p10,b.r0,b.p16,jt,b.p14,p2,failure]
    · linarith only[b.bn,b.ht,lm,b.dn,b.hm,p1,b.p17,b.un,b.p16,b.sn,b.r6,jo,endcross,fee,band.xx,band.cap,jt,b.n0,b.p15,b.p11,b.p14,b.p10,gn,band.cc,p2,failure,b.ha]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[endcross,b.p15,b.p9,b.p11,b.n0,b.p8,b.p14,b.r4,b.ht,fee,band.cap,band.cc,b.dn,b.n1,b.un,band.xx,cut,b.p10,p2,b.n3,mn]
  · linarith only[band.xx,b.p8,b.n3,b.p10,b.dn,b.p15,band.cc,fee,b.tn,b.un,b.p9,cut,band.cap,mn,short41b,b.n1,p2,b.p11,b.p14]
  · intro db0 dt0 du0 ix0
    linarith only[band.cc,dt0,b.p8,band.cap,band.xx,q0,p0,cut,b.n1,b.p11,b.p9,b.p15,p2,mn,b.n3,fee,du0,short41b,db0,b.p10]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.dn,b.sn,cut,b.p11,b.hm,u0,b.op1,band.xx,lm,band.cc,b.p8,p0,i2,b.ht,b.n3,jn,band.cap,mn,fee,b.p10,b.p9,failure,debitP32w003x,gn,b.p15,low]
    · linarith only[b.tn,u0,jn,i2,b.p9,debitP32w003x,b.hm,b.p8,fee,band.cc,b.n3,b.p15,lm,b.dn,gn,cut,b.p11,b.p10,failure,mn,band.xx,short41b,b.sn,p0,i0]
    · linarith only[b.p15,mn,u0,b.p9,lm,debitP32w003x,band.cc,failure,cut,band.xx,jn,b.p8,p0,b.p10,q0,i2,short41b,gn,b.sn,b.dn,b.tn,fee,b.n3,b.p11,b.hm]
    · linarith only[failure,i2,b.p8,q0,debitP32w003x,gn,mn,b.p9,b.p15,u0,i0,fee,b.dn,b.tn,band.xx,b.hm,lm,b.n1,b.p10,b.sn,jn,cut,b.p11,band.cc,b.bn]
    · linarith only[i0,u0,b.p9,b.p8,b.p10,b.dn,failure,q0,gn,fee,debitP32w003x,i2,b.p11,band.xx,b.hm,jn,b.sn,b.n1,short41b,cut,mn,b.tn,lm,b.p15,band.cc]
    · rcases band.long32 rfl with lowtail|high|mass
      · linarith only[i0,lowtail]
      · linarith only[b.hm,b.n3,band.xx,b.p11,lm,gn,b.p8,fee,b.p9,high,failure,b.dn,low,cut,b.n0,u0,band.cc,b.sn,p1,b.ht,b.p15,b.op1,b.p10,mn,jn]
      · linarith only[fee,debitP32w003x,b.tn,mn,band.cc,b.hm,b.p10,jn,failure,gn,b.dn,b.p11,cut,b.p8,b.p15,lm,i0,b.n1,b.p9,short41b,band.xx,b.sn,u0,q0,mass]
  · linarith only[fee,mn,b.n0,jt,b.p10,b.ha,band.cc,band.cap,b.sn,short41b,p2,gn,b.dn,b.hm,b.p9,b.bn,debitP32w003x,cut,lm,band.xx,failure,low,b.un,b.p15]
  · linarith only[debitP32w003x,jt,b.sn,b.n0,band.cc,b.p10,fee,b.p15,endcross,b.un,b.p9,b.ht,lm,b.ha,b.bn,band.xx,p2,cut,b.hm,failure,b.dn,jo,band.cap,mn,gn]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
