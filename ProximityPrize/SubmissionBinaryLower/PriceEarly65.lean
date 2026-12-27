import ProximityPrize.SubmissionBinaryLower.EarlyPsi72
import ProximityPrize.SubmissionBinaryLower.PriceEarly65Part0N71

import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_3_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 6400
/-- Pay the moving cut directly from the height-sixteen rows, using
    the range and variation bounds for the last two obligations. -/
theorem priceEarly65 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z)
 (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (a:Early53 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) ∧
  MixWitness62 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost)
 :Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.base53
 have b:=mv.core.plain53
 have dn:=mv.dn
 have tn:=mv.tn
 have un:2*dt≤2*dt+du:=by linarith only[mv.un]
 obtain ⟨⟨mn,split⟩,sel,joint,cr,xr,sr,w2,band,fee,_,mfee,_,jB72,j72,duo⟩:=a
 simp only[Fee53] at fee
 cases sel with
 | psi =>
  have psi72:=duo ⟨4158180365,3708783597,-3483441227,910822056,1967393006,-1552339566,-753687323,0,205291602,721773751,52364543,415283167,-993347641,10,119172177,0,57406570⟩ 0 ⟨by decide,by decide,by decide,earlyPsiPrice72⟩
  norm_num[Line53.total,Line53.offset] at psi72
  have s4_3_01:=duo ⟨100004,100004,-93671,27958,49621,-22425,-23227,0,6157,4,1811,20493,-23379,4,2563,0,442⟩ 1525 ⟨by decide,by decide,by decide,charge65_s4_3_01⟩
  norm_num[Line53.total,Line53.offset] at s4_3_01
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
   constructor
   ·linarith only[dn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,h,base.n3,base.p9,base.p10,base.p15,base.p16,base.p17,base.ht,base.r0,base.r4,base.r6,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,base.n3,base.p9,base.p10,base.p11,base.p15,base.p16,base.p17,base.ixn,base.r6,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0; left
    linarith only[dn,tn,un,fee,mfee,s4_3_01,s4_big_01,s4_high_01,s4_joint_01,s4_range_01,h,base.p9,base.p10,base.p11,base.p14,base.p15,base.p16,base.p17,base.ixn,base.r6,gate.cross15,band.cap,band.cc,band.xx]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·rcases (band.pair1671 rfl).1 with bound71|⟨bound71,_⟩
     ·exfalso;linarith only[base.n0,base.n3,base.p8,base.p9,base.p10,base.p14,base.p15,base.p16,base.p17,base.bn,base.dn,base.un,base.ht,base.r0,base.r6,fit65.range,gate.cross15,band.cap,band.cc,band.xx,fee,mfee,s4_big_01,jt,ln,gn,failure,bound71]
     ·left;linarith only[base.n0,base.p9,base.p15,base.p16,base.p17,base.sn,base.ht,base.hb,base.hm,base.r0,base.r6,gate.cross15,mn,bound,band.cc,band.xx,band.cap,fee,mfee,s4_high_01,s4_range_01,jn,ln0,gn,gd,failure,bound71,psi72]
    ·linarith only[dn,un,mn,fee,mfee,s4_3_01,s4_big_01,s4_range_01,h,jt,ln,gn,failure,base.n3,base.p10,base.p15,base.p16,base.sn,base.ha,base.ixn,base.r0,base.r4,base.r6,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
  ·rw[max_eq_right cut] at fee mfee
   constructor
   ·linarith only[dn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,cut,h,base.n3,base.p10,base.p15,base.sn,base.ht,base.ha,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,cut,base.n3,base.p9,base.p10,base.p15,base.sn,base.hm,base.ixn,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0; left
    linarith only[dn,tn,un,mn,fee,mfee,s4_3_01,s4_big_01,s4_high_01,s4_joint_01,s4_range_01,cut,h,base.p9,base.p10,base.p15,base.sn,base.hm,base.ixn,gate.cross15,band.cap,band.cc,band.xx]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·rcases (band.pair1671 rfl).1 with bound71|⟨bound71,_⟩
     ·exfalso;linarith only[base.n0,base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,base.p17,base.bn,base.dn,base.un,base.ht,base.r0,fit65.range,gate.cross15,band.cap,band.cc,band.xx,mn,fee,mfee,s4_big_01,jt,ln,gn,failure,bound71]
     ·left;linarith only[base.n0,base.p8,base.p9,base.p11,base.p15,base.sn,base.ht,base.hb,base.r4,gate.cross15,mn,bound,band.cc,band.xx,band.cap,fee,mfee,s4_high_01,s4_range_01,cut,jn,ln0,gn,gd,failure,bound71,psi72]
    ·linarith only[dn,un,mn,fee,mfee,s4_3_01,s4_big_01,s4_range_01,cut,h,jt,ln,gn,failure,base.n3,base.p10,base.p15,base.sn,base.ha,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
 | aux =>
  have hearlyPrice70at111b0:=duo ⟨50000003000,50000003000,-47214168786,20573774918,18453357118,-39027116036,-5818416474,0,4707940323,5000,0,50000006000,-16147732412,2652531269,1562500000,541274433,182509688⟩ 442088528 ⟨by decide,by decide,by decide,earlyPrice70at111b0⟩
  norm_num[Line53.total,Line53.offset] at hearlyPrice70at111b0
  have hearlyPrice70at111b2:=duo ⟨50000003000,44618834747,-42135219031,17691346996,17138305903,-14208025933,-4784609235,0,7321016567,4418836085,0,50000006000,-16104647292,3713182846,1394338492,0,138260273⟩ 618863791 ⟨by decide,by decide,by decide,earlyPrice70at111b2⟩
  norm_num[Line53.total,Line53.offset] at hearlyPrice70at111b2
  have hNew70:=duo ⟨40000003000,40000003000,-15311858380,11796949376,11414621424,-16788445200,-3020390824,4197111300,3828589635,5000,0,6000,-10798634612,1975361188,1250000000,0,95581988⟩ 329226848 ⟨by decide,by decide,by decide,cost70U16x68⟩
  norm_num[Line53.total,Line53.offset] at hNew70
  have row:=duo ⟨25004,25004,-23544,10341,9099,-5566,-3222,0,2978,0,0,22378,-8385,1582,781,247,64⟩ 263 ⟨by decide,by decide,by decide,earlyaux64⟩
  norm_num[Line53.total,Line53.offset] at row
  simp only[MixFee62] at mfee
  have new1170q0:=duo ⟨5000003000,4415238867,-4173774655,1772579655,1676839366,-3449403021,-502399959,0,657929541,2483575175,0,587221704,-1565568141,339949090,137976121,8603078,15331994⟩ 56658165 ⟨by decide,by decide,by decide,pay71ScoreEarly60x1170q0⟩
  norm_num[Line53.total,Line53.offset] at new1170q0
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   rcases band.joint16 rfl with ej|⟨ej,_⟩
   ·exfalso;linarith only[base.n0,base.p15,base.p17,base.sn,base.ha,base.ixn,base.r3,fit65.volume,gate.short63,gate.cross22,band.cc,band.xx,band.cap,dn,un,fee,mfee,hearlyPrice70at111b0,hNew70,cut,ej,fit65.variation,band.zn]
   ·constructor
    ·linarith only[base.n0,base.p9,base.p11,base.p15,base.p16,base.dn,base.un,base.sn,base.ht,base.ha,base.hb,base.hm,base.r6,gate.short41b,gate.cross15,mn,band.cc,band.xx,band.cap,fee,mfee,hNew70,new1170q0,ej]
    ·linarith only[base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,base.p17,base.dn,base.tn,base.un,fit65.range,gate.short41b,mn,band.cc,band.xx,band.cap,fee,mfee,new1170q0,ej]
    ·intro db0 dt0 du0 ix0; left
     linarith only[base.p8,base.p9,base.p10,base.p11,base.p15,base.p17,base.bn,base.dn,base.tn,base.un,fit65.range,fit65.variation,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,ej,new1170q0]
    ·intro j l g jn jt jo ln0 ln gn gd failure
     refine ⟨Or.inl ?_,?_⟩
     ·linarith only[base.n1,base.p8,base.p10,base.p15,base.p17,base.bn,base.un,base.sn,base.ha,base.ixn,base.r0,gate.short41b,gate.wr72,mn,band.cc,band.xx,band.cap,fee,mfee,new1170q0,ej,jn,ln,gn,gd,failure]
     ·linarith only[base.n3,base.p8,base.p15,base.p16,base.bn,base.dn,base.un,base.sn,base.ha,base.hb,base.r0,base.r4,base.r6,fit65.range,mn,band.cc,band.xx,band.cap,fee,mfee,new1170q0,ej,jt,ln0,ln,gn,failure]
  ·rw[max_eq_right cut] at fee
   rcases band.joint16 rfl with ej|⟨ej,_⟩
   ·exfalso;linarith only[base.n0,base.p15,base.sn,base.ha,base.ixn,base.r3,base.r4,fit65.volume,gate.short63,gate.cross22,band.cc,band.xx,band.cap,dn,un,fee,mfee,hearlyPrice70at111b0,hNew70,cut,ej,fit65.variation,band.mn]
   ·constructor
    ·linarith only[base.n0,base.p8,base.p10,base.p15,base.dn,base.un,base.sn,base.ht,base.ha,base.ixn,base.r0,gate.short41b,gate.cross15,mn,band.cc,band.xx,band.cap,fee,mfee,hNew70,new1170q0,cut,ej]
    ·linarith only[base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,base.dn,base.tn,base.un,fit65.range,gate.short41b,mn,band.cc,band.xx,band.cap,fee,mfee,new1170q0,cut,ej]
    ·intro db0 dt0 du0 ix0; left
     linarith only[base.p8,base.p9,base.p10,base.p11,base.p15,base.bn,base.dn,base.tn,base.un,fit65.range,fit65.variation,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,cut,ej,new1170q0]
    ·intro j l g jn jt jo ln0 ln gn gd failure
     refine ⟨Or.inl ?_,?_⟩
     ·linarith only[base.n1,base.p8,base.p9,base.p10,base.p11,base.p15,base.bn,base.un,base.sn,base.hm,gate.short41b,gate.wr72,mn,band.cc,band.xx,band.cap,fee,mfee,new1170q0,cut,ej,jn,ln,gn,gd,failure]
     ·linarith only[base.n3,base.p8,base.p11,base.p15,base.bn,base.dn,base.un,base.sn,base.ha,base.hb,base.hm,fit65.range,mn,band.cc,band.xx,band.cap,fee,mfee,new1170q0,cut,ej,jt,ln0,ln,gn,failure]
 | skip =>
  have s6_3_01:=duo ⟨100004,100004,-93671,25299,52280,-77568,-25783,0,8360,55147,1811,20544,-21221,4,1532,3,1676⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_3_01⟩
  norm_num[Line53.total,Line53.offset] at s6_3_01
  have s6_5_01:=duo ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_5_01⟩
  norm_num[Line53.total,Line53.offset] at s6_5_01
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
   constructor
   ·linarith only[dn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,h,base.n3,base.p8,base.p9,base.p10,base.p15,base.p16,base.sn,base.ht,base.ha,base.r0,b.r0,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,base.p16,base.ixn,base.r6,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0; left
    linarith only[dn,tn,un,mn,fee,s6_3_01,s6_5_01,s6_big_01,h,base.n0,base.p9,base.p10,base.p11,base.p15,base.p16,base.p17,base.ixn,base.r6,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·rcases band.joint16 rfl with ej|⟨ej,_⟩
     ·exfalso;linarith only[base.n3,base.p8,base.p9,base.p11,base.p15,base.p16,base.bn,base.dn,base.un,base.sn,base.ht,base.hb,base.ixn,base.r6,fit65.range,gate.cross15,band.cap,band.cc,band.xx,mn,fee,s6_big_01,jt,ln0,ln,gn,failure,ej]
     ·left;linarith only[base.n1,base.n3,base.p9,base.p10,base.p11,base.p15,base.p16,base.p17,base.r4,base.r6,gate.crossFour68,band.cap,band.cc,band.xx,bound,mn,fee,s6_3_01,s6_5_01,s6_joint_01,h,jn,ln0,gd,failure,ej]
    ·linarith only[dn,un,mn,fee,s6_3_01,s6_big_01,s6_range_01,h,jt,ln,gn,failure,base.n3,base.p15,base.p16,base.p17,base.sn,base.ha,base.hb,base.r0,base.r4,base.r6,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
  ·rw[max_eq_right cut] at fee
   constructor
   ·linarith only[dn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,cut,h,base.n3,base.p9,base.p10,base.p15,base.ht,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,cut,base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0; left
    linarith only[dn,tn,un,mn,fee,s6_3_01,s6_5_01,s6_big_01,cut,h,base.n0,base.p8,base.p9,base.p10,base.p11,base.p15,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·rcases band.joint16 rfl with ej|⟨ej,_⟩
     ·exfalso;linarith only[base.n3,base.p8,base.p9,base.p10,base.p15,base.bn,base.dn,base.un,base.ht,base.ixn,base.r0,fit65.range,gate.cross15,band.cap,band.cc,band.xx,mn,fee,s6_big_01,cut,jt,ln0,ln,gn,failure,ej]
     ·left;linarith only[base.n1,base.n3,base.p9,base.p10,base.p15,base.ixn,base.r4,gate.crossFour68,band.cap,band.cc,band.xx,bound,mn,fee,s6_3_01,s6_5_01,s6_joint_01,cut,h,jn,ln0,gd,failure,ej]
    ·linarith only[dn,un,mn,fee,s6_3_01,s6_big_01,s6_range_01,cut,h,jt,ln,gn,failure,base.n3,base.p15,base.sn,base.ha,base.hb,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
