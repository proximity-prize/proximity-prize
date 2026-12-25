import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem sharpE1024r115:EvenRules53 1024 ⟨100000060,84093305,-79422687,28746107,36678636,40,-38843253,1082363,11578448,-688174902,1023184,4785292,681640,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.pay.pos
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,B,ur,yn,t]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,h.limit,av,yn,rb,lev,erz,az,t]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,h.limit,av,yn,cm,rb,lev,kz,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,hg,hw,un,uv,av,ue,yn,lev]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hi
  have F:=h.q.he.1
  have I:=h.pay.floor
  have J:=h.bi
  have K:=h.q.hp
  have M:=h.q.hv.1
  have N:=h.so
  have Q:=h.q.hc
  have R:=h.q.hs
  have S:=h.b0
  have U:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·rcases step53 e 0 with s1|s1
   ·rcases splitGap53 K (by decide) (12) with s2|s2
    ·linarith only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.w2,high.w5,ut,ay,lev,lm,la,s1,s2]
    ·rcases step53 a (0) with s3|s3
     ·rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.eq,ut,ay,lev,lm,la,s0,s1]
      ·linarith only[h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,ut,ay,lev,lm,la,lb,s1,s4,s41]
      ·linarith only[h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,ay,lev,lm,la,lb,s1,s4,s41]
      ·linarith only[h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,ay,cm,lev,lm,la,lb,s1,s41]
     ·rcases splitGap53 K (by decide) (13) with s4|s4
      ·linarith only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.w2,high.w5,ut,ay,lev,lm,la,s1,s4]
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.eq,ut,ay,lev,lm,la,s0,s1]
   ·rcases step53 i 0 with s2|s2
    ·rcases splitGap53 K (by decide) (12) with s3|s3
     ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.w2,high.w5,ut,ay,lev,lm,la,s3]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.eq,ut,ay,lev,la,s0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,high.eq,ut,ay,lev,la,s0,s2]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.mains60 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[h.q.he.2,h.q.hv.2,h.so,h.pay.pos,high.w2,high.w5,un,ay,cm,lev,lm,la,s0,s1,s21,s3]
     ·rcases step53 e 0 with s4|s4
      ·rcases splitGap53 K (by decide) (11) with s5|s5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
        ·rcases splitGap53 K (by decide) (10) with s7|s7
         ·linarith only[h.b0,h.so,h.pay.pos,high.w2,high.w5,un,ay,cm,lev,lm,la,s0,s2,s21,s4,s7]
         ·linarith only[h.b0,h.so,h.pay.pos,high.w2,high.w5,un,ay,cm,lev,lm,la,s0,s2,s21,s4,s5]
        ·linarith only[h.b0,h.so,h.pay.pos,high.w2,high.w5,un,ay,cm,lev,lm,la,s0,s2,s21,s4,s5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s6|s6
        ·rcases splitGap53 h.modT (by decide) (2) with s7|s7
         ·linarith only[h.q.hv.2,h.so,h.pay.pos,high.w2,high.w5,uv,ay,cm,lev,lm,la,s0,s1,s21,s4,s7]
         ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.floor,high.eq,high.w2,high.w5,un,ay,cm,lev,la,s0,s1,s21,s4]
        ·rcases splitGap53 K (by decide) (12) with s7|s7
         ·linarith only[h.b0,h.so,h.pay.pos,high.w2,high.w5,un,ay,cm,lev,lm,la,s0,s2,s21,s4,s7]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with s8|s8
          ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.floor,high.eq,high.w2,high.w5,un,ay,cm,lev,la,s0,s1,s21,s4]
          ·rcases splitGap53 h.modT (by decide) (2) with s9|s9
           ·linarith only[h.q.hv.2,h.so,h.pay.pos,high.w2,high.w5,uv,ay,cm,lev,lm,la,s0,s1,s21,s4,s9]
           ·linarith only[h.q.hv.2,h.bi,h.so,h.pay.floor,high.eq,high.w2,high.w5,un,ay,cm,lev,la,s0,s1,s21,s4]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.floor,high.eq,high.w2,high.w5,un,ay,cm,lev,s0,s1,s21,s31]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,yn,cm,lev,la,s0,s1,s22,s23]
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,ay,cm,lev,lm,s0,s1,s23,s3,s4]
      ·rcases step53 i 0 with s5|s5
       ·rcases splitGap53 K (by decide) (12) with s6|s6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s7|s7
         ·rcases splitGap53 K (by decide) (11) with s8|s8
          ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,ay,cm,lev,lm,la,s0,s8]
          ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,ay,cm,lev,lm,la,s0,s6]
         ·rcases step53 a (6) with s8|s8
          ·rcases splitGap53 K (by decide) (11) with s9|s9
           ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,ay,cm,lev,lm,la,s0,s9]
           ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,ay,cm,lev,lm,la,s0,s6]
          ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,ay,cm,lev,lm,la,s0,s6]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with s7|s7
         ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,high.eq,high.w5,ut,ay,cm,lev,lm,s0,s1,s23,s3,s5,s7]
         ·rcases step53 a (10) with s8|s8
          ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,high.eq,high.w5,ut,cm,lev,lm,s0,s1,s23,s3,s5,s7,s8]
          ·rcases splitGap53 K (by decide) (13) with s9|s9
           ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,ay,cm,lev,lm,la,s0,s9]
           ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,high.eq,high.w5,ut,ay,cm,lev,lm,s0,s1,s23,s3,s5]
       ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,high.eq,high.w5,ut,ay,cm,lev,lm,s0,s1,s21,s23,s3,s5]
     ·have s36:1≤e:=by have:=D;omega
      linarith only[h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,lev,s0,s1,s23,s3,s31]
    ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,high.w5,ut,yn,cm,lev,lm,la,s0,s1,s23]
    ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,high.w5,ut,yn,cm,lev,lm,la,s0,s1,s23]
   ·linarith only[h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,ut,ay,lev,lm,la,lb,s0,s11]
   ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,ay,lev,lm,la,s0,s1,s11]
   ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.w2,high.w5,ut,ay,cm,lev,lm,la,lb,s11]
