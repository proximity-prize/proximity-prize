import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.StrongExtraG72
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60Part0N71
import ProximityPrize.SubmissionBinaryLower.EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.EarlySkip70
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_big_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_high_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_joint_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_range_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_big_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_high_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_range_01
import ProximityPrize.SubmissionBinaryLower.EarlyAux64
import ProximityPrize.SubmissionBinaryLower.Strong53

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 6400
/-- At height sixteen retain the second valuation from the same
    partition. The bounds on the motion are common to both applications. -/
theorem early60 {x:ℕ→ℚ} {z back:ℚ} (gate:StableGuard72 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (a:Early53 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) ∧
  EarlyWitness72 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z))
:Fits72 x z:=by
 obtain ⟨⟨mn,split⟩,sel,joint,cr,xr,sr,w2,band,wide,fee,_,mfee,duo⟩:=a
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 simp only[Fee53] at fee
 cases sel with
 | psi =>
  have s4_big_01:=duo ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ 259 ⟨by decide,by decide,by decide,charge65_s4_big_01⟩
  norm_num[Line53.total,Line53.offset] at s4_big_01
  have s4_high_01:=duo ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ 2694 ⟨by decide,by decide,by decide,charge65_s4_high_01⟩
  norm_num[Line53.total,Line53.offset] at s4_high_01
  have s4_joint_01:=duo ⟨100004,112854,-105947,36667,50895,-87551,-26021,0,5902,75113,0,99984,-26088,4,3129,0,1507⟩ 2 ⟨by decide,by decide,by decide,charge65_s4_joint_01⟩
  norm_num[Line53.total,Line53.offset] at s4_joint_01
  have s4_range_01:=duo ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ 2999 ⟨by decide,by decide,by decide,charge65_s4_range_01⟩
  norm_num[Line53.total,Line53.offset] at s4_range_01
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee mfee
   rcases wide with big|⟨slab,small|boundJ⟩
   ·exfalso
    linarith only[b.n3,b.p11,gate.cross15,big,s4_big_01,b.p14,band.xx,b.short39,b.p15,mfee,b.p16,b.p10,band.cap,gate.short41b,band.cc,b.p8,b.r0,b.p9,b.n0,fee]
   ·constructor
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cap,band.cc,mfee,s4_range_01,slab]
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,slab]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,mfee,h,s4_range_01,slab]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.cross15,fee,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,s4_range_01,slab]
    ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,band.xx,mfee,h,s4_high_01,s4_range_01,slab]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,mfee,h,s4_range_01,slab]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,mfee,h,s4_range_01,slab]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cap,band.cc,mfee,s4_range_01,slab]
    ·linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.cross15,fee,mn,band.cc,band.xx,mfee,h,s4_high_01,s4_joint_01,s4_range_01,slab]
    ·linarith only[b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r2,b.r3,gate.short41b,gate.cross15,fee,mn,band.cc,mfee,s4_range_01,slab,small]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,fee,mn,band.cc,band.xx,mfee,s4_high_01,slab,small]
    ·left
     linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.cross15,fee,mn,band.cc,band.xx,mfee,h,s4_high_01,s4_joint_01,s4_range_01,slab]
   ·constructor
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cap,band.cc,mfee,s4_range_01,boundJ]
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,mfee,s4_joint_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,s4_joint_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,mfee,s4_joint_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,mfee,s4_joint_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cap,band.cc,mfee,s4_range_01,boundJ]
    ·linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.cross15,fee,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,s4_joint_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cc,mfee,s4_joint_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,fee,mn,band.cc,band.xx,mfee,s4_high_01,s4_joint_01,boundJ]
    ·left
     linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.cross15,fee,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,s4_joint_01,s4_range_01,boundJ]
  ·rw[max_eq_right cut] at fee mfee
   rcases wide with big|⟨slab,small|boundJ⟩
   ·exfalso
    linarith only[b.n3,b.r0,b.p11,b.p16,band.xx,fee,b.n0,big,s4_range_01,band.cc,b.p15,mfee,gate.short41b,b.p10,mn,gate.cross13,s4_big_01,b.p9,b.p8,band.cap]
   ·constructor
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cap,band.cc,mfee,s4_range_01,slab]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,slab]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,mfee,h,s4_range_01,slab]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,s4_range_01,slab]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,mfee,h,s4_high_01,s4_range_01,slab]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,mfee,h,s4_range_01,slab]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,mfee,h,s4_range_01,slab]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cap,band.cc,mfee,s4_range_01,slab]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cc,band.xx,mfee,h,s4_high_01,s4_joint_01,s4_range_01,slab]
    ·linarith only[b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,gate.short41b,gate.cross15,fee,cut,mn,band.cc,mfee,s4_range_01,slab,small]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cc,band.xx,mfee,s4_high_01,slab,small]
    ·left
     linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cc,band.xx,mfee,h,s4_high_01,s4_joint_01,s4_range_01,slab]
   ·constructor
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cap,band.cc,mfee,s4_range_01,boundJ]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,mfee,s4_joint_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,s4_joint_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,mfee,s4_joint_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,mfee,s4_joint_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cap,band.cc,mfee,s4_range_01,boundJ]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,s4_joint_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cc,mfee,s4_joint_01,s4_range_01,boundJ]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cc,band.xx,mfee,s4_high_01,s4_joint_01,boundJ]
    ·left
     linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,mfee,s4_high_01,s4_joint_01,s4_range_01,boundJ]
 | aux =>
  have hearlyPrice70at111b0:=duo ⟨50000003000,50000003000,-47214168786,20573774918,18453357118,-39027116036,-5818416474,0,4707940323,5000,0,50000006000,-16147732412,2652531269,1562500000,541274433,182509688⟩ 442088528 ⟨by decide,by decide,by decide,earlyPrice70at111b0⟩
  norm_num[Line53.total,Line53.offset] at hearlyPrice70at111b0
  have hearlyPrice70at111b2:=duo ⟨50000003000,44618834747,-42135219031,17691346996,17138305903,-14208025933,-4784609235,0,7321016567,4418836085,0,50000006000,-16104647292,3713182846,1394338492,0,138260273⟩ 618863791 ⟨by decide,by decide,by decide,earlyPrice70at111b2⟩
  norm_num[Line53.total,Line53.offset] at hearlyPrice70at111b2
  have e7160x117z10:=duo ⟨10598995443,4799499222,-5082333272,1903621035,1827251388,-1750952677,-516506612,0,788762890,682317879,0,60000006000,-1718921110,397020723,149984257,7565531,11526881⟩ 66170104 ⟨by decide,by decide,by decide,pay71ScoreEarly60x117z10⟩
  norm_num[Line53.total,Line53.offset] at e7160x117z10
  have e7160x117z3:=duo ⟨28428476341,13714239670,-14909548853,5837151819,5658361580,-5622249210,-1589824253,0,2543382926,3403514939,0,60000006000,-5313880431,1283102802,428569896,1737991,42959569⟩ 213850450 ⟨by decide,by decide,by decide,pay71ScoreEarly60x117z3⟩
  norm_num[Line53.total,Line53.offset] at e7160x117z3
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee

   rcases (band.pair1671 rfl).1 with big|⟨slab,_⟩
   ·exfalso;linarith only[b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.short39,gate.short41b,gate.cross13,band.cap,band.cc,band.xx,fee,mfee,hearlyPrice70at111b0,big,b.p12,b.p13,b.p16,b.n1,b.n3,band.zn,cut,mn]
   ·constructor
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,slab,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.hz,b.n1,band.zn,cut]
    ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,slab,e7160x117z10,e7160x117z3,b.p12,b.p13,b.p14,b.p17,b.hz,b.n0,b.n1,b.n3,band.zn,cut]
    ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,slab,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.hz,b.n0,b.n1,band.zn,cut]
    ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,slab,e7160x117z10,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.hz,b.n0,b.n1,b.n3,band.zn,cut]
    ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,slab,e7160x117z10,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.hz,b.n0,b.n1,b.n3,band.zn,cut]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,mn,fee,mfee,slab,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.hz,b.n1,band.zn,cut]
    ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,slab,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.hz,b.n0,b.n1,band.zn,cut]
    ·rcases (band.pair1671 rfl).2 with alt|alt
     ·linarith only[mfee,e7160x117z3,b.p11,gate.short41b,b.p10,b.n0,b.p17,b.p8,alt,slab,b.n3,b.p9,mn,band.cc,band.xx,fee,b.p15]
     ·linarith only[gate.short41b,b.p8,band.xx,mfee,b.p11,alt,b.n3,fee,b.p9,b.p15,b.p10,e7160x117z3,b.n0,mn,b.s,band.cc,b.p17]
    ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,slab,e7160x117z10,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.hz,b.n0,b.n1,band.zn,band.cap,cut]
    ·linarith only[mfee,b.p8,b.n3,fee,e7160x117z3,b.n0,b.p9,b.p15,b.p10,b.p11,gate.short41b,slab,hearlyPrice70at111b0,band.xx,b.p16,b.r0,mn,band.cc]
    ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,slab,e7160x117z10,b.p12,b.p13,b.p14,b.p16,b.hz,b.n0,b.n3,band.zn,cut]
    ·left;linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,slab,e7160x117z10,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.hz,b.n0,b.n1,band.zn,band.cap,cut]
  ·rw[max_eq_right cut] at fee

   rcases (band.pair1671 rfl).1 with big|⟨slab,_⟩
   ·exfalso;linarith only[b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.short39,gate.short41b,gate.cross13,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b0,big,b.p12,b.p13,b.p14,b.p16,b.n1,b.n3,band.zn,cut]
   ·constructor
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,cut,slab,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n1,band.zn]
    ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,cut,slab,e7160x117z10,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n0,b.n1,b.n3,band.zn]
    ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,cut,slab,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n0,b.n1,band.zn]
    ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,cut,slab,e7160x117z10,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n0,b.n1,b.n3,band.zn]
    ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,cut,slab,e7160x117z10,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n0,b.n1,b.n3,band.zn]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,mn,fee,mfee,cut,slab,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n1,band.zn]
    ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,cut,slab,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n0,b.n1,band.zn]
    ·rcases (band.pair1671 rfl).2 with alt|alt
     ·linarith only[gate.short41b,mn,b.n3,alt,e7160x117z3,b.p10,b.p9,slab,fee,band.cc,b.n0,b.p11,band.xx,mfee,b.p15,cut,b.p8]
     ·linarith only[alt,cut,b.p9,b.p15,gate.short41b,mfee,band.xx,fee,b.n0,b.n3,b.p11,b.p10,b.s,b.p8,e7160x117z3,mn,band.cc]
    ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,cut,slab,e7160x117z10,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n0,b.n1,band.zn,band.cap]
    ·linarith only[cut,mfee,e7160x117z3,b.p8,fee,gate.short41b,b.p15,band.xx,b.n3,b.n0,mn,b.p11,b.p10,b.p9,slab,band.cc,hearlyPrice70at111b0]
    ·linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,cut,slab,e7160x117z10,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n0,b.n3,band.zn]
    ·left;linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,band.xx,mn,fee,mfee,hearlyPrice70at111b2,cut,slab,e7160x117z10,e7160x117z3,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n0,b.n1,band.zn,band.cap]
 | skip =>
  have hearlyPrice70at138:=duo ⟨29009684881,9504843941,-18409402256,5148463509,6732603666,-9398949219,-4356385431,0,1386122637,11775164454,0,50000006000,-2772239274,100,99008760,198017520,198017520⟩ 0 ⟨by decide,by decide,by decide,earlyPrice70at138⟩
  norm_num[Line53.total,Line53.offset] at hearlyPrice70at138
  have s6_big_01:=duo ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_big_01⟩
  norm_num[Line53.total,Line53.offset] at s6_big_01
  have s6_high_01:=duo ⟨100004,154080,-241506,52362,68400,20758,-47638,4,15805,4,0,131129,-24761,4,4,3128,1707⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_high_01⟩
  norm_num[Line53.total,Line53.offset] at s6_high_01
  have s6_joint_01:=duo ⟨100004,115766,-108671,38015,51805,-89810,-33952,0,10087,79630,0,98733,-19538,4,880,2250,1030⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_joint_01⟩
  norm_num[Line53.total,Line53.offset] at s6_joint_01
  have s6_range_01:=duo ⟨100004,100004,-194473,54170,70837,25004,-45830,4,14587,4,0,137496,-29163,3,1045,2085,2081⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_range_01⟩
  norm_num[Line53.total,Line53.offset] at s6_range_01
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   rcases (band.pair1671 rfl).1 with big|⟨slab,small|boundJ⟩
   ·exfalso
    linarith only[s6_big_01,b.p15,gate.cross13,band.cc,band.xx,big,b.p11,b.hz,mn,fee,b.s,b.p8,b.p16,gate.short41b,b.n0,b.r0,b.p9,band.cap,b.p10]
   ·constructor
    ·linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,band.cc,band.xx,mn,fee,hearlyPrice70at138,s6_joint_01,s6_range_01,slab,b.p8,b.p12,b.p13,b.p14,b.hz,b.n0,b.n1,band.zn,band.cap,cut,mfee]
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cc,band.xx,s6_high_01,slab,small]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,band.xx,s6_joint_01,s6_range_01,slab]
    ·linarith only[b.r0,small,hearlyPrice70at138,b.n3,b.p15,slab,b.p9,fee,band.xx,b.p8,b.p11,b.p16,b.p10,band.cc,b.hz,mn,s6_high_01,gate.cross15]
    ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cc,band.xx,s6_high_01,s6_joint_01,s6_range_01,slab,small]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,band.xx,s6_joint_01,s6_range_01,slab]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,band.xx,s6_joint_01,s6_range_01,slab]
    ·linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,band.cc,band.xx,mn,fee,hearlyPrice70at138,s6_joint_01,s6_range_01,slab,b.p8,b.p12,b.p13,b.p14,b.hz,b.n0,b.n1,band.zn,band.cap,cut,mfee]
    ·linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.cross15,fee,mn,band.cc,band.xx,s6_high_01,s6_joint_01,s6_range_01,slab,small]
    ·linarith only[b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r2,b.r3,gate.short41b,gate.cross15,fee,mn,band.cc,band.xx,s6_range_01,slab,small]
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cc,band.xx,s6_high_01,slab,small]
    ·left
     linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.cross15,fee,mn,band.cc,band.xx,s6_high_01,s6_joint_01,s6_range_01,slab,small]
   ·constructor
    ·linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,band.cc,band.xx,mn,fee,hearlyPrice70at138,s6_joint_01,s6_range_01,boundJ,b.p8,b.p12,b.p13,b.p14,b.hz,b.n0,b.n1,band.zn,band.cap,cut,mfee]
    ·linarith only[b.n0,b.p8,b.p9,b.p11,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,band.cc,band.xx,mn,fee,s6_high_01,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,band.xx,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cc,band.xx,mn,fee,hearlyPrice70at138,s6_joint_01,boundJ,b.p8,b.p12,b.p13,b.p14,b.hz,b.n3,band.zn,band.cap,cut,mfee]
    ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cc,band.xx,s6_high_01,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.cross15,fee,mn,band.cap,band.cc,band.xx,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cc,band.xx,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cc,band.xx,mn,fee,s6_joint_01,boundJ,hearlyPrice70at138]
    ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cc,band.xx,s6_high_01,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cc,band.xx,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[boundJ,gate.short41b,b.p16,b.p9,b.n1,mn,b.p11,fee,b.p15,hearlyPrice70at138,b.r0,s6_joint_01,b.p10,band.xx,b.p17,b.n0,band.cc]
    ·left
     linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,fee,mn,band.cc,band.xx,s6_high_01,s6_joint_01,s6_range_01,boundJ]
  ·rw[max_eq_right cut] at fee
   rcases (band.pair1671 rfl).1 with big|⟨slab,small|boundJ⟩
   ·exfalso
    linarith only[b.p15,mn,gate.cross15,b.n0,fee,b.p9,b.p11,b.hz,cut,band.xx,b.p8,gate.short41b,s6_big_01,b.p10,band.cap,gate.cross13,band.cc,big]
   ·constructor
    ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,band.xx,mn,fee,hearlyPrice70at138,s6_joint_01,s6_range_01,cut,slab,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n0,b.n1,band.zn,band.cap,mfee]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cc,band.xx,s6_high_01,slab,small]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,s6_joint_01,s6_range_01,slab]
    ·linarith only[b.p9,s6_high_01,b.p11,hearlyPrice70at138,gate.cross15,mn,band.cc,b.hz,b.p15,band.xx,b.p10,fee,b.p8,cut,small,b.n3,slab]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cc,band.xx,s6_high_01,s6_joint_01,s6_range_01,slab,small]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,s6_joint_01,s6_range_01,slab]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,s6_joint_01,s6_range_01,slab]
    ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,band.xx,mn,fee,hearlyPrice70at138,s6_joint_01,s6_range_01,cut,slab,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n0,b.n1,band.zn,band.cap,mfee]
    ·linarith only[b.n0,b.p8,b.p9,b.p11,b.p17,gate.cross15,fee,cut,mn,band.cc,band.xx,s6_high_01,s6_joint_01,s6_range_01,slab,small]
    ·linarith only[b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,gate.short41b,gate.cross15,fee,cut,mn,band.cc,band.xx,s6_range_01,slab,small]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cc,band.xx,s6_high_01,slab,small]
    ·left
     linarith only[b.n0,b.p8,b.p9,b.p11,b.p17,gate.cross15,fee,cut,mn,band.cc,band.xx,s6_high_01,s6_joint_01,s6_range_01,slab,small]
   ·constructor
    ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,band.xx,mn,fee,hearlyPrice70at138,s6_joint_01,s6_range_01,cut,boundJ,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n0,b.n1,band.zn,band.cap,mfee]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,band.xx,mn,fee,s6_high_01,s6_joint_01,s6_range_01,cut,boundJ]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,mn,fee,hearlyPrice70at138,s6_joint_01,cut,boundJ,b.p12,b.p13,b.p14,b.p16,b.p17,b.hz,b.n3,band.zn,band.cap,mfee]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cc,band.xx,s6_high_01,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,fee,cut,mn,band.cap,band.cc,band.xx,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cc,band.xx,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,mn,fee,s6_joint_01,cut,boundJ,hearlyPrice70at138]
    ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cc,band.xx,s6_high_01,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cc,band.xx,s6_joint_01,s6_range_01,boundJ]
    ·linarith only[cut,b.p15,b.p9,mn,hearlyPrice70at138,fee,gate.short41b,b.p11,s6_joint_01,band.xx,b.p10,b.n0,b.p8,b.n1,boundJ,band.cc]
    ·left
     linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,fee,cut,mn,band.cc,band.xx,s6_high_01,s6_joint_01,s6_range_01,boundJ]
