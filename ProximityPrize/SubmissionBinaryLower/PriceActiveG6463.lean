import ProximityPrize.SubmissionBinaryLower.MoveDebitG64w004x63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG64w005xlong63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG64wide0363
import ProximityPrize.SubmissionBinaryLower.MoveDebitG64wide1363
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeG64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,sw,band,fee,prices,alt,duo⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨2133898588,1896033670,-1780097976,430051462,1040536425,-467910251,-341509687,0,65698524,1166934870,26737958,349516270,-531931207,2120,49939122,25246297,28493106⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p0⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p2:=prices ⟨1928790603,1928790603,-1844812226,481256330,1042584353,-1523836443,-361173057,0,43948048,0,27706190,159649042,-514296099,2120,42384236,26244963,30115742⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p2⟩
  norm_num[Line53.total,Line53.offset] at p2
  have p3:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
  norm_num[Line53.total,Line53.offset] at p3
  have debitG64w005xlong:=prices ⟨773146855471,773146855471,-736972010724,180509204849,428376566570,-608885770317,-137665150345,0,29934464462,212116236050,11077646734,74605369014,-216489164905,0,18438257686,1448531445,15376726670⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG64w005xlong⟩
  norm_num[Line53.total,Line53.offset] at debitG64w005xlong
  have debitG64w004x:=prices ⟨788396709948,775834611113,-732160482319,174878514998,430047891359,-604926405256,-144725502222,0,34138147429,501285010771,11005658278,85372696679,-211318380279,0,16512785684,336757685,16028551633⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG64w004x⟩
  norm_num[Line53.total,Line53.offset] at debitG64w004x
  have debitG64wide03:=prices ⟨349716799716,349716799716,-338008432902,80027848247,199230658876,-279258506022,-59486734450,0,14363409062,195503888519,5080625251,34295253519,-104508552253,0,9638254910,1399845947,6861777220⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG64wide03⟩
  norm_num[Line53.total,Line53.offset] at debitG64wide03
  have debitG64wide13:=prices ⟨789310522135,779167696856,-731872162630,184640319211,420048831371,-604689149480,-136635578030,0,25473790158,741343675549,11001344537,85224798417,-221251783184,0,20201221934,12656737431,11386298151⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG64wide13⟩
  norm_num[Line53.total,Line53.offset] at debitG64wide13
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.n3,b.n0,b.un,b.dn,b.sn,b.p16,b.n1,b.cor,b.p17,b.p10,b.p15,b.p11,b.ht,b.ha,b.hb,endcross,mn,band.cap,band.cc,band.xx,p3,fee,still.r0]
    · linarith only[b.un,band.xx,fee,short41b,b.n1,band.cap,mn,b.r6,b.p16,b.cor,b.si,band.cc,b.sn,b.tn,b.dn,b.p15,b.p11,b.n3,b.p8,b.p10,p3,b.p9,b.op1]
    · intro db0 dt0 du0 ix0
      linarith only[b.r6,fee,band.cc,b.p10,band.cap,b.bn,b.n1,endcross,b.p9,b.p11,b.p15,p3,b.p8,b.n0,debitG64wide03,debitG64w005xlong,b.p16,mn,band.xx,db0,dt0,du0,ix0]
    intro j l g jn jt jo ln lm gn gm failure
    refine ⟨?_,?_,?_⟩
    · rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
      · linarith only[fee,p0,band.cap,b.ht,i0,u0,low,b.r6,b.p15,failure,i3,i2,b.dn,b.sn,b.ha,b.p11,b.n0,gn,b.p9,b.n3,jn,lm,b.p17,b.p10,i1,b.p16,b.op1]
      · linarith only[jn,b.p9,b.p11,fee,u0,low,i1,b.ht,b.sn,b.p16,failure,i2,b.n0,b.r6,lm,p0,gn,b.n3,b.p15,b.p17,band.xx,b.ha,b.op1,band.cap,b.dn,i0,b.p10]
      · linarith only[b.ht,gn,b.r4,u0,b.dn,low,p0,band.cap,b.p9,b.p16,b.p17,b.r6,failure,b.p15,b.n0,b.p10,b.r0,b.op1,b.n3,fee,band.cc,i2,jn,lm,i1,band.xx]
      · linarith only[b.sn,b.n1,b.p9,b.p17,b.bn,b.p11,b.r6,b.p10,b.ha,b.dn,b.p15,b.p16,b.n0,b.s,u0,mn,band.cc,band.xx,fee,debitG64w004x,debitG64wide03,jn,lm,gn,failure,i2]
      · linarith only[b.p11,b.hm,b.sn,b.n0,fee,b.tn,b.p15,mn,b.n3,b.p10,b.p16,i2,i0,short41b,b.p9,gn,failure,b.hb,lm,jn,b.n1,debitG64wide03,u0,band.xx,b.r6,band.cc]
      · rcases band.long64 rfl with lowtail|high|mass
        · linarith only[i0,lowtail]
        · linarith only[still.r0,p2,failure,b.p15,high,b.sn,mn,b.n3,b.hb,b.ha,gm,gn,b.p9,band.xx,b.tn,jn,lm,short41b,b.n1,b.r4,b.p11,u0,band.cc,fee,b.p16]
        · linarith only[b.hm,b.p17,short41b,debitG64wide03,u0,band.xx,mn,b.p9,i0,b.sn,band.cc,b.p15,b.tn,failure,b.n3,gn,b.p16,b.hb,b.r6,b.n0,mass,b.r0,fee,lm,b.n1,jn]
    · linarith only[p2,p3,b.n0,band.cc,b.hb,failure,lm,gn,b.op1,mn,short41b,b.sn,jt,b.p9,band.cap,b.r4,b.p15,b.dn,b.r6,band.xx,b.bn,low,b.p16,b.r0,b.ha,b.un,fee]
    · linarith only[b.ht,p3,fee,band.cap,b.n0,jt,b.p15,b.sn,lm,gn,b.p16,b.ha,jo,band.xx,endcross,b.bn,mn,p2,b.r4,band.cc,b.dn,b.r6,b.r0,failure,b.p9,b.hb,b.un]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[p3,fee,b.sn,b.ht,b.dn,band.cap,b.n0,cut,b.cor,endcross,mn,band.xx,b.p9,b.hm,b.p10,band.cc,b.p15,b.un,b.n3,b.ha,b.n1]
  · linarith only[b.p9,b.p11,fee,band.cc,short41b,mn,b.tn,p3,b.cor,b.p10,b.n3,cut,band.cap,b.op1,b.dn,b.p15,band.xx,b.n1,b.un,b.p8]
  · intro db0 dt0 du0 ix0
    rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    · linarith only[i2,dt0,debitG64wide13,b.p15,b.p8,i0,b.n3,db0,i3,p0,b.p10,fee,du0,i1,short41b,b.p11,b.op1,band.cap,b.p9,p3,cut]
    · linarith only[b.p11,b.p10,fee,p0,debitG64wide13,b.p15,db0,i0,short41b,cut,du0,b.n3,band.xx,b.p8,dt0,p3,b.p9,i1,i2,b.op1,band.cap]
    · linarith only[i2,band.xx,b.op1,p3,fee,low,b.p10,b.p15,du0,debitG64wide13,db0,i1,cut,band.cap,b.p8,p0,band.cc,b.p11,short41b,b.p9,dt0]
    · linarith only[debitG64wide13,b.p10,b.p15,i1,b.p11,dt0,band.cc,b.bn,du0,b.p8,band.xx,fee,i2,b.op1,debitG64wide03,p3,mn,b.p9,b.n0,db0,low]
    · linarith only[band.cc,db0,debitG64wide13,b.p10,fee,b.p8,i2,b.op1,b.n0,debitG64wide03,b.p11,band.xx,mn,dt0,b.bn,b.p9,i0,p3,b.p15,du0,low]
    · linarith only[fee,p3,b.p11,du0,band.cc,p2,b.p15,b.p9,b.p10,b.n0,db0,band.cap,endcross,dt0,band.xx,b.n1,cut,i0,b.bn,b.p8,mn]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    · linarith only[b.p15,jn,u0,b.n3,short41b,b.p8,ri,i1,i2,i3,i0,gn,b.dn,p0,failure,fee,b.p10,p3,b.si,band.cap,lm,b.ha,b.op1,b.p11,b.sn,b.ht]
    · linarith only[b.si,i2,short41b,band.cap,i1,b.dn,jn,i0,gn,b.n3,b.p8,failure,b.op1,p0,b.ht,band.xx,ri,b.p15,u0,b.p11,b.p10,fee,b.sn,lm,p3,b.ha]
    · linarith only[b.p11,ri,i2,u0,b.n3,b.p15,gm,b.p9,failure,i1,ln,gn,band.cap,short41b,jn,p3,b.p10,lm,b.hm,b.p8,p0,fee,band.cc,band.xx,b.op1,b.sn]
    · linarith only[b.sn,b.p9,band.xx,debitG64wide03,b.p8,low,b.dn,b.hz,failure,b.n0,gn,lm,debitG64wide13,b.p10,band.cc,b.op1,mn,jn,u0,i2,i1,b.r0,b.s,b.hb,b.p15,fee]
    · linarith only[band.cc,b.p15,b.n3,failure,b.dn,b.p11,debitG64wide13,jn,band.xx,i0,b.tn,u0,b.p8,debitG64wide03,b.p9,fee,b.ha,b.n0,b.n1,gn,mn,b.p10,b.bn,b.sn,i2]
    · rcases band.long64 rfl with lowtail|high|mass
      · linarith only[i0,lowtail]
      · linarith only[band.cc,b.ht,ri,b.n1,b.p11,jn,p2,mn,failure,gn,b.p9,b.sn,b.p8,lm,b.hm,fee,band.xx,b.p15,high,u0,b.p10,b.cor,short41b,endcross,gm]
      · linarith only[debitG64wide03,b.tn,b.n0,b.dn,b.p8,b.p11,band.cc,debitG64wide13,i0,fee,mass,mn,b.n1,failure,jn,b.ha,b.p15,b.p10,b.sn,b.bn,band.xx,b.n3,gn,u0,b.p9]
  · linarith only[b.r4,b.p15,band.xx,b.dn,b.ha,b.p9,b.n0,cut,b.hb,p3,gn,low,mn,fee,band.cc,lm,b.un,band.cap,short41b,jt,b.bn,b.op1,p2,b.sn,failure]
  · linarith only[b.n0,b.p9,band.xx,b.sn,b.p10,fee,b.un,band.cc,p3,b.dn,b.ht,p2,b.r4,jo,b.hb,endcross,mn,band.cap,cut,gn,b.bn,jt,failure,b.p15,lm]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
