import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_3_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_3_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 6400
/-- Retain the same height-sixteen partition when paying for the moving cut.
    The small-degree case pays the four obligations of Price60 separately. -/
theorem priceEarly65 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z)
 (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (a:Early53 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) ∧
  MixWitness62 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z))
 :Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.base53
 have b:=mv.core.plain53
 have dn:=mv.dn
 have tn:=mv.tn
 have un:2*dt≤2*dt+du:=by linarith only[mv.un]
 obtain ⟨⟨mn,split⟩,sel,joint,cr,xr,sr,w2,band,fee,_,mfee,duo⟩:=a
 simp only[Fee53] at fee
 cases sel with
 | psi =>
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
   rcases band.layer16 rfl with small|big|boundJ
   ·constructor
    ·linarith only[b.n3,b.p9,b.p10,b.p15,b.p16,b.p17,band.cap,band.cc,dn,un,mn,fee,mfee,h,base.ht,base.r0,base.r4,base.r6,small,gate.cross15,s4_joint_01,s4_range_01]
    ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,band.cap,band.cc,band.xx,dn,tn,un,mn,fee,mfee,base.ixn,base.r6,small,gate.short41b,gate.cross15,s4_high_01,s4_joint_01]
    ·intro db0 dt0 du0 ix0
     linarith only[b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,band.cap,band.cc,band.xx,dn,tn,un,mn,fee,mfee,h,base.ixn,base.r6,small,gate.cross15,s4_3_01,s4_high_01,s4_joint_01,s4_range_01]
    ·intro j l g jn jt jo ln0 ln gn gd failure
     refine ⟨?_,?_,?_⟩
     ·linarith only[b.n1,b.p10,b.p14,b.p15,b.p16,b.p17,band.cap,band.cc,band.xx,dn,fee,mfee,h,base.sn,base.ht,base.ha,base.ixn,base.r0,base.r6,bound,jn,gn,failure,small,gate.cross15,s4_3_01,s4_high_01,s4_joint_01,b.n0,b.n3,b.p8,b.p9,b.p11,b.r0,tn,un,mn,cut,base.hm,base.r4,jt,jo,ln0,ln,gd,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross18,s4_big_01,s4_range_01]
     ·linarith only[b.n3,b.p8,b.p10,b.p15,b.p16,band.cap,band.cc,dn,un,mn,fee,mfee,h,base.sn,base.ht,base.ha,base.ixn,base.r0,base.r6,jt,ln,gn,failure,small,gate.cross15,s4_3_01,s4_range_01]
     ·linarith only[b.p8,b.p10,b.p15,b.p16,band.cap,band.cc,band.xx,dn,un,mn,fee,mfee,h,base.sn,base.ht,base.ha,base.ixn,base.r0,base.r6,jt,ln,gn,failure,small,gate.cross15,s4_3_01,s4_high_01,s4_range_01]
   ·exfalso
    linarith only[b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,dn,tn,un,fee,mfee,big,gate.short41b,gate.short63,gate.cross15,s4_big_01,s4_high_01]
   ·exfalso
    linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,dn,tn,un,mn,fee,mfee,boundJ,gate.short41b,gate.cross15,s4_joint_01,s4_range_01]
  ·rw[max_eq_right cut] at fee mfee
   rcases band.layer16 rfl with small|big|boundJ
   ·constructor
    ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,dn,un,mn,fee,mfee,cut,h,base.ht,base.r4,small,gate.cross15,s4_joint_01,s4_range_01]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,band.cap,band.cc,band.xx,dn,tn,un,mn,fee,mfee,cut,base.sn,base.hm,base.ixn,small,gate.short41b,gate.cross15,s4_high_01,s4_joint_01]
    ·intro db0 dt0 du0 ix0
     linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,dn,tn,un,mn,fee,mfee,cut,h,small,gate.cross15,s4_3_01,s4_high_01,s4_joint_01,s4_range_01]
    ·intro j l g jn jt jo ln0 ln gn gd failure
     refine ⟨?_,?_,?_⟩
     ·linarith only[b.n1,b.p10,b.p15,band.cap,band.cc,band.xx,dn,mn,fee,mfee,cut,h,base.sn,base.ht,base.ha,base.hm,base.ixn,bound,jn,gn,failure,small,gate.cross15,s4_3_01,s4_high_01,s4_joint_01,b.n0,b.n3,b.p8,b.p9,b.p11,b.p14,b.p16,b.p17,b.r0,tn,un,base.r0,base.r4,base.r6,jt,jo,ln0,ln,gd,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross18,s4_big_01,s4_range_01]
     ·linarith only[b.n3,b.p10,b.p15,band.cap,band.cc,dn,un,mn,fee,mfee,cut,h,base.sn,base.ht,base.ha,base.hm,base.ixn,jt,ln,gn,failure,small,gate.cross15,s4_3_01,s4_range_01]
     ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,dn,un,mn,fee,mfee,cut,h,base.ht,base.r4,jt,ln,gn,failure,small,gate.cross15,s4_3_01,s4_high_01,s4_range_01]
   ·exfalso
    linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,dn,tn,un,mn,fee,mfee,big,gate.short41b,gate.short63,gate.cross15,s4_big_01,s4_high_01]
   ·exfalso
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,dn,tn,un,mn,fee,mfee,boundJ,gate.short41b,gate.cross15,s4_joint_01,s4_range_01]
 | aux =>
  have row:=duo ⟨25004,25004,-23544,10341,9099,-5566,-3222,0,2978,0,0,22378,-8385,1582,781,247,64⟩ 263 ⟨by decide,by decide,by decide,earlyaux64⟩
  norm_num[Line53.total,Line53.offset] at row
  simp only[MixFee62] at mfee
  exfalso
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,row]
  ·rw[max_eq_right cut] at fee
   linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.cor,b.op1,b.r0,mn,cut,h,dn,tn,un,band.cap,band.cc,band.xx,fee,mfee,row]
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
   rcases band.layer16 rfl with small|big|boundJ
   ·constructor
    ·linarith only[b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,dn,un,mn,fee,h,base.sn,base.ht,base.ha,base.r0,small,gate.cross15,s6_joint_01,s6_range_01]
    ·linarith only[b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,band.cap,band.cc,band.xx,dn,tn,un,mn,fee,base.ixn,base.r6,small,gate.short41b,gate.cross15,s6_high_01,s6_joint_01]
    ·intro db0 dt0 du0 ix0
     linarith only[b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,band.cap,band.cc,band.xx,dn,tn,un,mn,fee,h,base.ixn,base.r6,small,gate.cross15,s6_3_01,s6_5_01,s6_joint_01,s6_range_01]
    ·intro j l g jn jt jo ln0 ln gn gd failure
     refine ⟨?_,?_,?_⟩
     ·linarith only[b.n1,b.p10,b.p15,b.p16,b.p17,band.cap,band.cc,band.xx,dn,mn,fee,h,base.sn,base.ht,base.ha,base.ixn,base.r0,base.r6,bound,jn,gn,failure,small,gate.cross15,s6_3_01,s6_high_01,s6_joint_01,b.n0,b.n3,b.p8,b.p9,b.p11,b.p14,b.r0,tn,un,mfee,cut,base.hm,base.r4,jt,jo,ln0,ln,gd,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross18,s6_big_01,s6_range_01]
     ·linarith only[b.n3,b.p10,b.p15,b.p16,b.p17,band.cap,band.cc,band.xx,dn,un,mn,fee,h,base.sn,base.ht,base.ha,base.ixn,base.r0,base.r6,jt,ln,gn,failure,small,gate.cross15,s6_3_01,s6_range_01]
     ·linarith only[b.p10,b.p15,b.p16,band.cap,band.cc,band.xx,dn,un,mn,fee,h,base.sn,base.ht,base.ha,base.ixn,base.r0,base.r4,base.r6,jt,ln,gn,failure,small,gate.cross15,s6_3_01,s6_5_01,s6_high_01]
   ·exfalso
    linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,band.cc,band.xx,dn,tn,un,mn,fee,big,gate.short41b,gate.cross13,s6_big_01,s6_range_01]
   ·exfalso
    linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,dn,tn,un,mn,fee,boundJ,gate.short41b,gate.cross15,s6_high_01,s6_joint_01,s6_range_01]
  ·rw[max_eq_right cut] at fee
   rcases band.layer16 rfl with small|big|boundJ
   ·constructor
    ·linarith only[b.n3,b.p9,b.p10,b.p15,band.cap,band.cc,band.xx,dn,un,mn,fee,cut,h,base.ht,base.ixn,base.r4,small,gate.cross15,s6_joint_01,s6_range_01]
    ·linarith only[b.n1,b.p9,b.p10,b.p15,band.cap,band.cc,band.xx,dn,tn,un,mn,fee,cut,base.sn,base.hm,base.ixn,small,gate.short41b,gate.cross15,s6_high_01,s6_joint_01]
    ·intro db0 dt0 du0 ix0
     linarith only[b.p9,b.p10,b.p15,band.cap,band.cc,band.xx,dn,tn,un,mn,fee,cut,h,base.sn,base.hm,base.ixn,small,gate.cross15,s6_3_01,s6_5_01,s6_joint_01,s6_range_01]
    ·intro j l g jn jt jo ln0 ln gn gd failure
     refine ⟨?_,?_,?_⟩
     ·linarith only[b.n1,b.p9,b.p10,b.p15,band.cap,band.cc,band.xx,dn,mn,fee,cut,h,base.ht,base.ixn,base.r4,bound,jn,gn,failure,small,gate.cross15,s6_3_01,s6_high_01,s6_joint_01,b.n0,b.n3,b.p8,b.p11,b.p14,b.p16,b.p17,b.r0,tn,un,mfee,base.sn,base.ha,base.hm,base.r0,base.r6,jt,jo,ln0,ln,gd,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross18,s6_big_01,s6_range_01]
     ·linarith only[b.n3,b.p15,band.cap,band.cc,band.xx,dn,un,mn,fee,cut,h,base.sn,base.ht,base.ha,base.hb,base.ixn,base.r4,jt,ln,gn,failure,small,gate.cross15,s6_3_01,s6_range_01]
     ·linarith only[b.p10,b.p15,band.cap,band.cc,band.xx,dn,un,mn,fee,cut,h,base.sn,base.ht,base.ha,base.ixn,base.r4,jt,ln,gn,failure,small,gate.cross15,s6_3_01,s6_5_01,s6_high_01]
   ·exfalso
    linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,band.cap,band.cc,band.xx,dn,tn,un,mn,fee,big,gate.short41b,gate.cross13,s6_big_01,s6_range_01]
   ·exfalso
    linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,band.xx,dn,tn,un,mn,fee,boundJ,gate.short41b,gate.cross15,s6_high_01,s6_joint_01,s6_range_01]
