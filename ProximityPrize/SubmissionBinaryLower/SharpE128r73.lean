import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem sharpE128r73:EvenRules53 128 ⟨100000060,100000060,-131628441,43400578,52381230,-20778532,-56599482,1238420,17475769,0,1559709,7596042,100,0,0,0,0⟩:=by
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
  ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,B,un,yn,erz,kz]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,erz]
  ·linarith only[h.q.hc,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,un,yn,cm,erz,kz,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have cut0:k-r+w ≤ 0 ∨ 64 ≤ k-r+w :=by have := hb0; rw[lev] at this; omega
  rcases cut0 with cut0x0|cut0x0
  ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,hg,re,un,yn,rb,lev,cut0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,hg,hw,re,ut,yn,rb,lev,cut0x0]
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
    ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.w2,high.w5,un,yn,lev,lm,s1,s2]
    ·rcases step53 a (0) with s3|s3
     ·rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.src,high.eq,un,yn,lev,s0,s1]
      ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,un,yn,s1,s2,s41]
      ·linarith only[h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,un,yn,lev,s0,s1,s4,s41]
      ·linarith only[h.q.hc,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,un,yn,cm,s1,s2,s41]
     ·rcases splitGap53 K (by decide) (13) with s4|s4
      ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.w2,high.w5,un,yn,lev,lm,s1,s3,s4]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.eq,un,yn,lm,s0,s1,s3]
   ·rcases step53 i 0 with s2|s2
    ·rcases splitGap53 K (by decide) (12) with s3|s3
     ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.w2,high.w5,un,yn,lev,lm,la,s2,s3]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.eq,un,yn,lev,lm,la,s0,s2]
    ·have cut0:r-e ≤ 100 ∨ 102 ≤ r-e :=by have := h.q.hp; omega
     rcases cut0 with cut0x0|cut0x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.hi,high.eq,un,yn,lev,s0,cut0x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.hi,un,yn,lev,s0,s1,cut0x0]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.mains60 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[h.q.hv.2,h.b0,h.so,h.pay.pos,high.src,high.eq,high.w2,high.w5,un,ay,cm,lev,s0,s1,s21,s3]
     ·rcases step53 e 0 with s4|s4
      ·rcases splitGap53 K (by decide) (11) with s5|s5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
        ·rcases splitGap53 K (by decide) (10) with s7|s7
         ·linarith only[h.b0,h.so,h.pay.pos,high.w2,high.w5,un,yn,cm,lev,s0,s1,s2,s4,s7]
         ·linarith only[h.b0,h.so,h.pay.pos,high.w2,high.w5,un,yn,cm,lev,s0,s1,s2,s4,s5]
        ·linarith only[h.b0,h.so,h.pay.pos,high.w2,high.w5,un,cm,lev,s0,s1,s2,s4,s5,s6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s6|s6
        ·rcases splitGap53 h.modT (by decide) (2) with s7|s7
         ·linarith only[h.q.hv.2,h.pay.pos,high.src,high.eq,high.w2,high.w5,un,ay,cm,lev,s0,s1,s21,s6,s7]
         ·linarith only[h.q.hv.2,h.pay.floor,high.src,high.eq,high.w2,high.w5,un,yn,ay,cm,lev,s0,s1,s21,s4]
        ·rcases splitGap53 K (by decide) (12) with s7|s7
         ·linarith only[h.b0,h.so,h.pay.pos,high.w2,high.w5,un,cm,lev,s0,s1,s2,s4,s6,s7]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with s8|s8
          ·linarith only[h.q.hv.2,h.pay.floor,high.src,high.eq,high.w2,high.w5,un,cm,lev,s0,s1,s21,s31,s4,s6]
          ·rcases splitGap53 h.modT (by decide) (2) with s9|s9
           ·linarith only[h.q.hv.2,h.b0,h.so,h.pay.pos,high.src,high.eq,high.w2,high.w5,uv,ay,cm,lev,s0,s1,s21,s9]
           ·linarith only[h.q.hv.2,h.pay.floor,high.src,high.eq,high.w2,high.w5,un,ya,cm,lev,s0,s1,s21,s31,s8]
      ·have cut0:a-a%2 ≤ 2 ∨ 4 ≤ a-a%2 :=by omega
       rcases cut0 with cut0x0|cut0x0
       ·linarith only[h.q.hv.2,h.pay.floor,high.src,high.eq,high.w5,un,ay,cm,lev,lm,s0,s1,s21,s31,cut0x0]
       ·have cut1:T ≤ 38 ∨ 40 ≤ T :=by have := h.pay.pole.2.1; omega
        rcases cut1 with cut1x0|cut1x0
        ·linarith only[h.q.hv.2,h.pay.floor,high.src,high.w5,un,ya,cm,lev,lm,s0,s1,s21,s31,cut0x0,cut1x0]
        ·linarith only[h.q.hv.2,h.pay.floor,high.src,high.w2,high.w5,un,ya,cm,lev,lm,s0,s1,s31,cut0x0,cut1x0]
    ·linarith only[h.q.hv.2,h.pay.pos,h.pay.pole.1,high.eq,high.w2,high.w5,un,ay,cm,lev,s0,s1,s21,s22,s23]
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·linarith only[h.pay.pole.1,h.pay.floor,high.src,high.eq,high.w5,un,ay,cm,lev,s0,s1,s21,s23,s3,s4]
      ·rcases step53 i 0 with s5|s5
       ·rcases splitGap53 K (by decide) (12) with s6|s6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s7|s7
         ·rcases splitGap53 K (by decide) (11) with s8|s8
          ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,un,yn,cm,lev,s0,s1,s8]
          ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,un,yn,cm,lev,s0,s1,s6]
         ·rcases step53 a (6) with s8|s8
          ·rcases splitGap53 K (by decide) (11) with s9|s9
           ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,un,cm,lev,s0,s1,s7,s9]
           ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,un,cm,lev,s0,s1,s6,s7]
          ·linarith only[h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,un,cm,lev,s0,s1,s6,s7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with s7|s7
         ·linarith only[h.q.hv.2,h.pay.pole.1,high.src,high.w5,un,ay,cm,lev,lm,s0,s1,s23,s3,s5,s7]
         ·rcases step53 a (10) with s8|s8
          ·linarith only[h.q.hv.2,h.pay.pole.1,high.src,high.w5,un,ay,cm,lev,lm,s0,s1,s23,s3,s5,s8]
          ·rcases splitGap53 K (by decide) (13) with s9|s9
           ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,un,cm,lev,s0,s1,s7,s9]
           ·rcases h.highCash64 high with ⟨cut0x0,cut0x1⟩|cut0x0|⟨cut0x0,cut0x1,cut0x2,cut0x3⟩|⟨cut0x0,cut0x1,cut0x2,cut0x3⟩
            ·linarith only[h.q.hv.2,h.b0,h.so,h.pay.pos,high.src,high.eq,high.w2,high.w5,un,ay,cm,lev,s0,s1,s2,cut0x1]
            ·linarith only[h.q.he.2,h.pay.pos,h.pay.pole.1,high.eq,high.w2,high.w5,un,cm,lev,s0,s1,s23,s7,s8,cut0x0]
            ·linarith only[h.q.hv.2,h.pay.pos,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,un,ay,cm,lev,s0,s1,cut0x2,cut0x3]
            ·have cut1:r-e ≤ 102 ∨ 104 ≤ r-e :=by have := h.q.hp; omega
             rcases cut1 with cut1x0|cut1x0
             ·have cut2:a-a%2 ≤ 30 ∨ 32 ≤ a-a%2 :=by omega
              rcases cut2 with cut2x0|cut2x0
              ·have cut3:r-e ≤ 100 ∨ 102 ≤ r-e :=by have := h.q.hp; omega
               rcases cut3 with cut3x0|cut3x0
               ·linarith only[h.pay.pole.1,high.eq,high.w5,un,ay,cm,lev,s0,s1,s21,s3,s4,s5,cut0x3,cut3x0]
               ·linarith only[h.pay.pole.1,high.eq,high.w5,un,ay,cm,lev,s0,s1,s3,s4,s5,cut0x3,cut2x0,cut3x0]
              ·linarith only[h.q.he.2,h.pay.pole.1,high.eq,high.w5,un,ya,cm,lev,s0,s1,s3,s5,cut0x3,cut1x0,cut2x0]
             ·have cut2:a-a%2 ≤ 34 ∨ 36 ≤ a-a%2 :=by omega
              rcases cut2 with cut2x0|cut2x0
              ·linarith only[h.pay.pole.1,high.eq,high.w5,un,ay,cm,lev,s0,s1,s3,s4,s5,cut0x3,cut1x0,cut2x0]
              ·linarith only[h.pay.pole.1,h.pay.floor,high.eq,high.w5,un,ya,cm,lev,s0,s1,s21,s3,s4,s5,cut2x0]
       ·linarith only[h.q.he.2,h.pay.pole.1,h.pay.floor,high.eq,high.w5,un,ay,cm,lev,s0,s1,s21,s23,s3,s5]
     ·have s36:1≤e:=by have:=D;omega
      linarith only[h.q.he.2,h.q.hv.2,h.pay.pole.1,high.eq,high.w2,high.w5,un,ay,cm,lev,s0,s1,s23,s3,s31]
    ·linarith only[h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.src,high.eq,high.w2,high.w5,un,ay,cm,lev,s0,s1,s23]
    ·linarith only[h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,high.src,high.eq,high.w2,high.w5,un,ay,cm,lev,s0,s1,s23]
   ·linarith only[h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,un,yn,cm,lev,s0,s11]
   ·linarith only[h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.eq,high.w2,high.w5,un,yn,lev,lm,s1,s11]
   ·linarith only[h.q.he.2,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.w2,high.w5,un,yn,cm,lev,s0,s11]
