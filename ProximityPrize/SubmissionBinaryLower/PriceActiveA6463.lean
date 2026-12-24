import ProximityPrize.SubmissionBinaryLower.MoveDebitA64w00allxmov12863
import ProximityPrize.SubmissionBinaryLower.MoveDebitA64w00allxmov64eqc263
import ProximityPrize.SubmissionBinaryLower.MoveDebitA64w00allxmov64eqc363
import ProximityPrize.SubmissionBinaryLower.MoveDebitA64w00allxmov64eqc563
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceSiteA64y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeA64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .a P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p1:=prices ⟨9274189124,8877626426,-9208833394,3741669314,3925624404,-3127236532,-797185610,0,2299136591,0,0,312698181,-3557734147,1103587684,199693090,0,183930928⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨9545786838,8433733026,-23118312391,5308550556,6250610999,-5343127533,-907481346,164452346,3818804589,109963657,48210493,960,-5630800773,1833028323,262059347,0,305504368⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y60p2 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨1684235600,1925738800,-1808694200,559830500,934628800,-805080000,0,0,558256100,0,27939306,182850500,-878285317,270492500,44542068,10535200,44568096⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA64y61 hp⟩
  norm_num[Line53.total,Line53.offset] at p3
  simp only[Fee53] at fee
  constructor
  · linarith only[b.n3,b.ha,b.si,b.p10,b.ht,b.p17,b.un,b.sn,b.n1,b.cor,b.n0,b.p15,b.hm,short41b,endcross,mn,band.cc,p1,fee,pp]
  · linarith only[b.p16,short41b,b.sn,b.un,b.p10,mn,b.p15,endcross,b.p11,b.r6,b.tn,fee,b.si,b.n1,b.cor,band.cc,p1,b.dn,b.hz,b.p8,b.p9,pp]
  · intro db0 dt0 du0 ix0
    linarith only[b.n3,b.p16,b.p11,mn,b.p9,crs3,band.cap,band.cc,p2,b.p8,b.p10,b.n0,p1,b.r6,b.p14,b.p15,band.xx,p3,fee,db0,dt0,du0,ix0,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · have casesP:P=64∨128≤P:=by unfold Levels53 at lev;omega
    rcases casesP with rfl|hp2
    · have mn2:=band.mn
      norm_num at mn2
      have debitA64w00allxmov64eqc3:=prices ⟨703265836426,703265836426,-705677819924,213627102032,369506950756,-583134051686,-8460807887,0,227634954185,441803202809,10609433668,197328575681,-334952278894,109264778010,15447583520,0,18210796335⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitA64w00allxmov64eqc3⟩
      norm_num[Line53.total,Line53.offset] at debitA64w00allxmov64eqc3
      have debitA64w00allxmov64eqc2:=prices ⟨901237139105,540818613119,-696557852077,208715559620,366913750597,-133734606958,-8461396586,0,218670124671,242165479301,10472983803,190095134423,-333032393872,104961659844,17657061119,0,17493609974⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitA64w00allxmov64eqc2⟩
      norm_num[Line53.total,Line53.offset] at debitA64w00allxmov64eqc2
      have debitA64w00allxmov64eqc5:=prices ⟨5000000002560,4071375376718,-4504554589487,1927943326274,1794179047521,-3722122372694,-739322438560,0,239525563539,0,21820789770,175809434864,-1339578696143,545209987122,112965026918,166437721493,27745962838⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitA64w00allxmov64eqc5⟩
      norm_num[Line53.total,Line53.offset] at debitA64w00allxmov64eqc5
      rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
      · linarith only[b.n1,b.p15,b.p10,b.p8,b.n0,b.tn,b.dn,b.n3,b.p9,b.ha,b.p11,b.p17,b.sn,u0,band.zn,band.cap,p3,fee,jn,gn,failure,debitA64w00allxmov64eqc3,i0,i2,i3]
      · linarith only[band.zn,b.tn,b.sn,b.ha,b.n1,b.n0,b.bn,b.p10,u0,band.cap,i2,fee,gn,failure,b.p17,b.p11,b.p8,b.p15,b.n3,i0,debitA64w00allxmov64eqc3,b.dn,jn,b.p9]
      · linarith only[b.op3,debitA64w00allxmov64eqc2,fee,b.p11,b.p17,b.p9,b.n0,gn,i2,b.hz,b.p15,b.dn,band.cap,b.p8,band.cc,u0,failure,b.tn,b.sn,b.n1,b.s,jn,b.p10,b.ha,i1]
      · linarith only[b.n1,b.n0,b.hb,endcross,still.r0,b.p9,band.cc,b.ht,p2,b.r0,b.p15,b.hm,debitA64w00allxmov64eqc3,lm,fee,b.p10,b.p16,u0,gn,jn,mn,b.sn,i2,gm,i1,failure]
      · linarith only[b.sn,b.p15,b.p8,b.n3,mn,band.cc,i0,failure,b.n0,b.p17,jn,b.n1,u0,gn,b.p10,fee,i2,b.dn,b.tn,debitA64w00allxmov64eqc3,b.p11,b.bn,b.ha,b.p9]
      · rcases band.long64 rfl with lowtail|high|mass
        · linarith only[i0,lowtail]
        · linarith only[b.p11,b.dn,b.en,b.p15,b.n1,b.hz,fee,failure,high,band.xx,b.tn,b.tail,b.p17,debitA64w00allxmov64eqc5,lm,b.n0,b.p8,gn,b.sn,b.p10,mn,b.ha,b.bn,band.cc,b.n3,b.un]
        · linarith only[mass,b.sn,b.n0,b.tn,b.p15,i0,b.n1,b.p9,jn,band.cc,u0,b.p8,b.bn,failure,b.p10,b.p17,gn,debitA64w00allxmov64eqc3,b.p11,mn,b.n3,b.ha,b.dn,fee]
    · have pp2:128≤(P:ℚ):=by exact_mod_cast hp2
      have mn2:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp2,band.mn]
      have debitA64w00allxmov128:=prices ⟨772112821119,686598192804,-721404242393,213195385423,382879804238,-323289909575,-220,0,220634796437,0,10844727066,93684167849,-351342149117,106619443296,18449681884,3664937851,17769907216⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitA64w00allxmov128 hp2⟩
      norm_num[Line53.total,Line53.offset] at debitA64w00allxmov128
      linarith only[endcross,fee,band.cc,gn,b.p9,b.p10,b.n0,b.p8,b.p11,b.sn,u0,failure,jn,b.dn,b.n3,b.tn,b.ha,debitA64w00allxmov128,b.p15,mn2,b.p17,b.cor,b.n1,band.xx,b.hz,pp2]
  · linarith only[lm,band.cc,b.n0,b.cor,b.p10,still.r0,short41b,b.un,p2,gn,fee,b.hm,band.cap,jt,b.hb,b.bn,b.p11,b.p15,b.tn,mn,b.op1,b.p16,low,b.sn,failure,b.ha,pp]
  · linarith only[b.p10,fee,still.r0,p2,b.hb,b.hm,b.p11,b.n0,gn,jt,jo,b.p15,b.bn,failure,b.p16,short41b,lm,b.un,b.ht,b.cor,b.sn,mn,endcross,band.cc,b.ha,band.cap,pp]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
