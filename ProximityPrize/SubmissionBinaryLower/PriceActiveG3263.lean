import ProximityPrize.SubmissionBinaryLower.MoveDebitG32w000x63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG32wide0363
import ProximityPrize.SubmissionBinaryLower.MoveDebitG32wide1063
import ProximityPrize.SubmissionBinaryLower.MoveDebitG32wide13aux63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG32wide13psi63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG32wide13skip63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG32wide1563
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeG32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,duo⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
  have mn:=band.mn
  norm_num at mn
  have p4:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
  norm_num[Line53.total,Line53.offset] at p4
  have p5:=prices ⟨1954261800,1954261800,-1835678000,510480600,1006183000,-1516659600,-349069700,0,24184400,0,27595100,170567800,-507260150,0,45380500,21312700,29088900⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y61⟩
  norm_num[Line53.total,Line53.offset] at p5
  have p6:=prices ⟨5643263,5643263,-5622896,1441668,3363116,-3371433,-1101595,0,339421,8176175,100000,575000,-1851189,0,216450,13712,104917⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y62p6⟩
  norm_num[Line53.total,Line53.offset] at p6
  have p7:=prices ⟨5826126,5826126,-6570735,1880284,3574810,-5455094,-1346598,0,316768,7683664,100000,574967,-1921018,0,184546,56919,112453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y62p7⟩
  norm_num[Line53.total,Line53.offset] at p7
  have debitG32w000x:=prices ⟨112061577725,73472173762,-102069927175,31834143609,38925252138,-27136392192,-19200821109,0,2815364341,7411961145,0,3905559556,-20985102370,0,2066112539,358199764,1294005904⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG32w000x⟩
  norm_num[Line53.total,Line53.offset] at debitG32w000x
  have debitG32wide03:=prices ⟨765065944490,765065944490,-945872990790,180615023244,430368819121,-610983841263,-147695949559,0,35974809619,745912371063,11115793478,63452654467,-217529143998,0,20692635875,0,14973177856⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG32wide03⟩
  norm_num[Line53.total,Line53.offset] at debitG32wide03
  have debitG32wide15:=prices ⟨763740088593,763740088593,-726682236520,198895262608,401523142718,-600418404225,-143090902550,0,37192753485,691742796789,10923694623,87254825700,-213715569519,0,20451282433,8197421081,11924241861⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG32wide15⟩
  norm_num[Line53.total,Line53.offset] at debitG32wide15
  have debitG32wide10:=prices ⟨102474924537,75993168413,-112628487672,36943623158,38729035943,-33949176844,-21395039732,0,5634301988,109621834884,0,24435197061,-23088215410,0,3276312154,2284078785,347858961⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG32wide10⟩
  norm_num[Line53.total,Line53.offset] at debitG32wide10
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.ha,b.hm,b.p11,b.n0,b.dn,mn,b.p9,endcross,b.un,b.n3,b.p16,b.p10,b.sn,b.ht,b.n1,b.p15,band.cap,band.cc,band.xx,p4,fee,still.r0,debitG32w000x]
    · linarith only[b.p11,b.p16,b.tn,band.xx,b.si,band.cap,p4,b.dn,b.p9,mn,short41b,b.r6,b.n3,band.cc,debitG32wide10,b.p15,b.sn,b.p8,b.n1,fee,b.op1,b.p10,b.un]
    · intro db0 dt0 du0 ix0
      rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[fee,b.p8,ix0,dt0,b.p9,b.n1,debitG32wide10,du0,debitG32wide03,band.cc,db0,band.xx,band.cap,i2,b.r6,b.p15,mn,b.n0,b.p10,b.p11,p6,b.p16]
      · linarith only[b.n1,dt0,du0,b.p9,b.p8,i2,mn,b.p11,i0,b.p16,fee,debitG32wide10,band.cc,b.n0,db0,b.p10,band.xx,b.n3,ix0,debitG32wide03,b.p15,b.r6]
      · linarith only[b.r6,dt0,debitG32wide10,fee,mn,debitG32wide03,b.p11,b.p8,du0,band.cc,b.p16,db0,b.n0,b.n3,b.p15,ix0,i0,b.p9,b.p10,b.n1,i2,band.xx]
      · linarith only[b.p11,debitG32w000x,b.n1,mn,db0,fee,band.xx,i0,band.cc,b.n0,b.r6,b.p15,b.p8,dt0,b.p16,i2,ix0,debitG32wide03,du0,b.p10,b.n3,b.p9]
      · linarith only[du0,db0,b.p11,fee,b.n1,ix0,dt0,b.p10,mn,b.n3,i2,b.p9,band.xx,b.p8,band.cc,b.n0,i0,b.r6,debitG32w000x,debitG32wide03,b.p15,b.p16]
      · linarith only[b.p16,p4,fee,b.r6,band.cap,band.cc,b.p11,band.xx,p5,b.p10,b.bn,b.n0,mn,du0,b.p8,db0,ix0,b.p9,b.n3,b.p15,dt0,i0,b.op1]
    intro j l g jn jt jo ln lm gn gm failure
    refine ⟨?_,?_,?_⟩
    · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
      · linarith only[band.cc,ln,b.sn,b.p10,failure,b.p11,band.cap,fee,mn,b.dn,p6,lm,band.xx,b.n1,jn,b.p15,debitG32wide03,u0,b.p16,b.ha,debitG32wide10,still.r0,b.p9,b.p17,gn,i2]
      · linarith only[b.ha,band.xx,u0,b.sn,jn,mn,b.p16,b.tn,gn,b.n3,lm,p6,band.cc,fee,i2,i0,b.dn,debitG32wide03,still.r0,b.p17,b.p10,b.n1,b.p9,failure,b.p11,b.p15]
      · linarith only[p6,debitG32wide03,b.n3,b.hb,lm,jo,gn,failure,b.p16,b.tn,b.p15,band.xx,b.p10,mn,i0,jn,b.sn,b.dn,b.r6,band.cc,b.r4,fee,b.p9,b.r0,u0,i2]
      · linarith only[gn,fee,b.p10,jn,b.r6,b.r4,b.p9,debitG32wide03,b.dn,b.r0,i2,b.tn,b.bn,u0,jo,b.p15,i0,b.hb,failure,b.n3,lm,mn,b.sn,b.p16,band.cc]
      · linarith only[b.r0,b.dn,i0,u0,jo,b.p9,jn,debitG32wide03,i2,b.p15,b.tn,b.sn,b.bn,b.p10,gn,b.r6,lm,b.p16,b.r4,b.n3,mn,band.cc,b.hb,failure,fee]
      · rcases band.long32 rfl with lowtail|high|mass
        · linarith only[i0,lowtail]
        · linarith only[crs3,p5,b.n3,debitG32w000x,band.xx,b.p15,failure,b.sn,band.cc,mn,band.cap,b.hm,jn,gn,b.n1,b.r6,b.hb,b.p9,b.p16,p4,high,lm,b.p11,b.p10,b.dn,fee,u0]
        · linarith only[gn,b.p9,debitG32wide03,b.p10,short41b,b.n3,b.p16,mn,b.dn,jn,band.cc,b.n1,b.hb,b.hm,i0,b.r6,u0,b.tn,lm,fee,b.p11,mass,failure,b.p15,b.sn]
    · linarith only[fee,b.hb,lm,p4,b.op1,b.p15,b.r0,low,b.p11,mn,gn,b.sn,short41b,band.xx,b.bn,b.n0,p7,b.un,b.p16,band.cap,b.dn,b.ha,failure,band.cc,b.hm,b.r6,jt]
    · linarith only[endcross,b.p15,b.hb,band.cap,p4,b.sn,b.dn,b.un,jt,b.ht,band.cc,b.bn,band.xx,debitG32wide03,b.n0,lm,b.ha,b.p17,b.p16,fee,failure,b.r6,b.hm,b.p11,jo,gn,mn]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[fee,b.n3,endcross,band.xx,b.ht,band.cap,b.n0,b.n1,mn,debitG32w000x,b.sn,b.p15,b.ha,b.dn,cut,band.cc,b.un,b.p10,b.p9,b.hm,p4]
  · linarith only[b.n1,debitG32wide10,short41b,cut,b.p10,fee,band.xx,b.n3,p4,b.p11,b.dn,b.op1,b.p8,b.un,b.p9,mn,b.p15,band.cc,band.cap,b.tn]
  · intro db0 dt0 du0 ix0
    rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[du0,b.n0,b.p15,b.bn,p6,debitG32wide03,db0,b.n1,b.p9,dt0,b.p10,band.cap,fee,b.p8,band.cc,debitG32wide10,mn,band.xx,b.p11,i2]
    · linarith only[i0,i2,b.p15,band.cc,debitG32wide03,fee,b.n1,dt0,db0,b.bn,p7,debitG32wide10,b.p11,b.n0,du0,b.p10,b.p9,b.p8,mn,band.xx]
    · linarith only[p7,du0,b.p15,b.p8,dt0,debitG32wide10,b.p10,debitG32wide03,fee,b.p9,band.xx,band.cc,b.bn,db0,b.n1,b.n0,b.p11,mn,i0,i2]
    · linarith only[b.p11,i2,b.p9,b.p15,dt0,b.p10,b.n1,debitG32wide03,b.bn,db0,i0,band.cc,mn,b.n0,debitG32wide10,b.p8,debitG32wide15,fee,du0,band.xx]
    · linarith only[band.xx,debitG32wide15,b.p8,band.cc,mn,b.p11,fee,b.p10,du0,b.bn,dt0,debitG32wide10,b.p15,db0,debitG32wide03,i2,b.n0,i0,b.p9,b.n1]
    · linarith only[b.p10,mn,b.p15,i0,p4,dt0,cut,b.n3,p5,fee,band.xx,band.cc,b.op1,b.p9,du0,b.bn,db0,band.cap,b.p8,b.n0,b.p11]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.n0,b.hb,b.n1,b.p9,b.p10,b.sn,b.r0,b.p15,endcross,b.hz,b.dn,b.p17,b.p8,u0,mn,band.cc,band.xx,p6,p7,fee,debitG32wide10,jn,lm,gn,failure,i2]
    · linarith only[b.p10,b.sn,u0,b.p9,b.n0,b.hm,b.n3,b.p11,b.p8,mn,i0,i2,b.n1,failure,gn,jn,lm,debitG32wide10,band.xx,debitG32wide03,p7,fee,b.dn,band.cc,b.p15]
    · linarith only[b.p8,fee,p7,b.n0,band.cc,mn,debitG32wide03,b.hm,b.p10,band.xx,b.p11,b.p9,u0,b.n3,b.dn,debitG32wide10,jn,jo,b.p15,i2,failure,lm,b.sn,i0,gn]
    · cases sel with
      | psi =>
        simp only[MixFee62] at mfee
        rw[max_eq_right cut] at mfee
        have debitG32wide13psi:=duo ⟨471606958165,471606958165,-376826602879,118713711134,256556729912,-375270439945,-92087268166,0,23600070080,456448205917,6827472369,56185950704,-131152235885,0,12826051757,0,2618141105⟩ 9380793187 ⟨by decide,by decide,by decide,debitG32wide13psi⟩
        norm_num[Line53.total,Line53.offset] at debitG32wide13psi
        linarith only[u0,b.n1,b.ha,short41b,i0,i2,b.sn,b.dn,mn,band.cc,jn,debitG32wide03,b.hm,mfee,cut,b.p10,b.n0,debitG32wide13psi,b.p15,b.si,lm,fee,failure,gn]
      | aux =>
        simp only[MixFee62] at mfee
        have debitG32wide13aux:=duo ⟨510226511068,510226511068,-398636065669,149610137873,240250783705,-389860920477,-64176577873,0,20543299326,213786714627,7092894137,52477440043,-162262940068,17815559556,12926365824,8799207771,4402328310⟩ 2969259926 ⟨by decide,by decide,by decide,debitG32wide13aux⟩
        norm_num[Line53.total,Line53.offset] at debitG32wide13aux
        linarith only[mn,lm,b.p8,b.r0,b.p15,b.dn,debitG32wide03,band.cc,b.hb,b.p10,b.n0,short41b,b.s,fee,u0,b.sn,jn,band.xx,b.p9,cut,gn,failure,i0,i2,mfee,debitG32wide13aux]
      | skip =>
        have debitG32wide13skip:=duo ⟨268846890662,268846890662,-111523993048,63348389186,141460315768,-204808703853,-67039273259,0,20877788987,137769430834,3726167684,19046221685,-53047618145,0,0,6206305947,3825411168⟩ 0 ⟨by decide,by decide,by decide,debitG32wide13skip⟩
        norm_num[Line53.total,Line53.offset] at debitG32wide13skip
        linarith only[fee,band.cc,jn,debitG32wide03,b.dn,b.p15,u0,debitG32wide13skip,i2,b.ha,b.p10,band.xx,cut,i0,b.n1,b.sn,b.bn,b.tn,mn,b.hm,failure,gn,lm,b.si]
    · cases sel with
      | psi =>
        simp only[MixFee62] at mfee
        rw[max_eq_right cut] at mfee
        have debitG32wide13psi:=duo ⟨471606958165,471606958165,-376826602879,118713711134,256556729912,-375270439945,-92087268166,0,23600070080,456448205917,6827472369,56185950704,-131152235885,0,12826051757,0,2618141105⟩ 9380793187 ⟨by decide,by decide,by decide,debitG32wide13psi⟩
        norm_num[Line53.total,Line53.offset] at debitG32wide13psi
        linarith only[i0,mfee,b.dn,u0,i2,fee,debitG32wide03,b.sn,jn,failure,gn,cut,b.p15,b.si,b.p10,short41b,lm,b.hm,b.n1,b.ha,band.cc,b.n0,debitG32wide13psi,mn]
      | aux =>
        simp only[MixFee62] at mfee
        have debitG32wide13aux:=duo ⟨510226511068,510226511068,-398636065669,149610137873,240250783705,-389860920477,-64176577873,0,20543299326,213786714627,7092894137,52477440043,-162262940068,17815559556,12926365824,8799207771,4402328310⟩ 2969259926 ⟨by decide,by decide,by decide,debitG32wide13aux⟩
        norm_num[Line53.total,Line53.offset] at debitG32wide13aux
        linarith only[band.cc,b.p15,b.p8,i0,b.dn,b.sn,jn,b.bn,b.p11,gn,u0,b.p10,band.xx,b.n0,b.tn,b.n1,b.p9,failure,debitG32wide13aux,cut,fee,debitG32wide03,mfee,b.ha,mn,i2]
      | skip =>
        have debitG32wide13skip:=duo ⟨268846890662,268846890662,-111523993048,63348389186,141460315768,-204808703853,-67039273259,0,20877788987,137769430834,3726167684,19046221685,-53047618145,0,0,6206305947,3825411168⟩ 0 ⟨by decide,by decide,by decide,debitG32wide13skip⟩
        norm_num[Line53.total,Line53.offset] at debitG32wide13skip
        linarith only[b.tn,b.sn,fee,failure,b.p15,band.xx,b.dn,band.cc,gn,cut,b.ha,debitG32wide03,u0,b.hm,mn,lm,jn,i0,i2,debitG32wide13skip,b.bn,b.si,b.p10,b.n1]
    · rcases band.long32 rfl with lowtail|high|mass
      · linarith only[i0,lowtail]
      · linarith only[gn,failure,b.p10,high,b.p9,lm,p4,mn,debitG32w000x,u0,b.hm,b.n1,jn,cut,band.xx,b.n3,b.p15,b.dn,b.sn,band.cc,fee,p5,band.cap,crs3,b.si]
      · linarith only[b.n3,b.p11,band.cc,jn,debitG32wide03,band.xx,failure,b.n1,mass,b.p9,b.sn,u0,gn,mn,debitG32wide15,b.ha,b.bn,b.p15,b.tn,fee,i0,b.n0,b.p8,b.dn,b.p10]
  · linarith only[failure,p7,low,b.hm,b.ha,mn,band.cap,band.xx,fee,gn,b.bn,cut,b.p10,p4,b.op1,b.p15,b.un,b.hb,b.sn,lm,jt,short41b,band.cc,b.dn,b.n0]
  · linarith only[failure,lm,gn,b.p10,b.ht,b.p9,p4,cut,band.xx,b.bn,b.ha,b.n0,band.cc,b.un,b.hm,jo,jt,b.dn,mn,b.p15,fee,debitG32wide03,band.cap,b.sn,endcross]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
