import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem sharpE32r1368:EvenRules53 32 ⟨100000060,54757726,-71807031,33133862,21967475,-6757626,-31765020,4898827,8428828,0,0,1200000090,100,0,0,0,0⟩:=by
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
  ·linarith only[h.q.hc,h.q.hs,h.bi,h.so,h.pay.pole.1,B,re,yn,ezr,erz,t]
  ·linarith only[h.q.hc,h.q.hr,h.q.hs,h.bi,h.so,h.pay.pole.1,h.limit,B,ur,yn,lev,erz,az,t]
  ·linarith only[h.q.hc,h.q.hs,h.bi,h.so,h.pay.pole.1,B,re,ue,yn,cm,erz,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have cut0:i ≤ 0 ∨ 1 ≤ i :=by omega
  rcases cut0 with cut0x0|cut0x0
  ·rcases h.vCases with cut1x0|⟨cut1x0,cut1x1,cut1x2,cut1x3,cut1x4,cut1x5⟩
   ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.ha,h.bi,h.so,h.pay.pole.1,h.limit,hg,hw,re,ue,yn,lev,cut1x0]
   ·have cut2:k-r+w ≤ 0 ∨ 16 ≤ k-r+w :=by have := hb0; rw[lev] at this; omega
    rcases cut2 with cut2x0|cut2x0
    ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,h.limit,hg,re,ue,yn,lev,cut1x1,cut2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hg,hw,re,ue,yn,lev,cut1x0,cut2x0]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.pay.pole.1,h.limit,hg,hw,re,ue,yn,lev,cut0x0]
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
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,ut,yn,lev,la,s0,s1,s2]
    ·rcases step53 a (0) with s3|s3
     ·rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
      ·have cut0:k-r+w ≤ 16 ∨ 32 ≤ k-r+w :=by have := hb0; rw[lev] at this; omega
       rcases cut0 with cut0x0|cut0x0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.pay.pole.1,high.hi,high.w5,ut,yn,lev,lm,la,cut0x0]
       ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.src,high.eq,ut,yn,cm,lev,s2,s3,s4,cut0x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,yn,lev,lm,la,s4,s41]
      ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,yn,lev,lm,la,s0,s4,s41]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.pay.pole.1,high.w5,ut,yn,lev,lm,la,s0,s41]
     ·rcases splitGap53 K (by decide) (13) with s4|s4
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,high.hi,high.src,high.eq,ut,yn,lev,s0,s1,s3,s4]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.bi,h.so,h.pay.pole.1,high.hi,ut,yn,lev,s0,s4]
   ·rcases step53 i 0 with s2|s2
    ·rcases splitGap53 K (by decide) (12) with s3|s3
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,h.pay.pole.1,high.hi,high.eq,ut,yn,ay,lev,la,s0,s2,s3]
     ·rcases h.bucket high.hi with cut0x0|⟨cut0x0,cut0x1⟩|⟨cut0x0,cut0x1⟩|⟨cut0x0,cut0x1⟩
      ·have cut1:a-a%2 ≤ 0 ∨ 2 ≤ a-a%2 :=by omega
       rcases cut1 with cut1x0|cut1x0
       ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,high.eq,ut,ay,cm,lev,s0,s1,s3,cut0x0,cut1x0]
       ·have cut2:a%2 ≤ 0 ∨ 1 ≤ a%2 :=by omega
        rcases cut2 with cut2x0|cut2x0
        ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,high.eq,ut,cm,lev,s0,s1,s3,cut0x0,cut1x0,cut2x0]
        ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,ut,lev,s0,s1,s3,cut1x0,cut2x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,yn,lev,lm,la,s1,cut0x0,cut0x1]
      ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,yn,lev,lm,la,s0,s1,cut0x0,cut0x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.pay.pole.1,high.w5,ut,ay,lm,la,s0,s1,cut0x1]
    ·have cut0:r-e ≤ 24 ∨ 26 ≤ r-e :=by have := h.q.hp; omega
     rcases cut0 with cut0x0|cut0x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,high.hi,high.eq,ut,yn,ay,lev,la,s0,cut0x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,high.hi,ut,ay,lev,lm,la,s0,s1,s2,cut0x0]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.mains60 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,ay,cm,lev,lm,la,s2]
     ·rcases step53 e 0 with s4|s4
      ·rcases splitGap53 K (by decide) (11) with s5|s5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
        ·rcases splitGap53 K (by decide) (10) with s7|s7
         ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,high.src,high.w2,high.w5,ut,yn,ay,lm,la,s2,s7]
         ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,high.src,high.w2,high.w5,ut,yn,ay,lm,la,s2,s5]
        ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,high.src,high.w2,high.w5,ut,yn,ay,lm,la,s2,s5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s6|s6
        ·rcases splitGap53 h.modT (by decide) (2) with s7|s7
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,yn,cm,lev,lm,la,s2]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,yn,cm,lev,lm,la,s2]
        ·rcases splitGap53 K (by decide) (12) with s7|s7
         ·linarith only[h.q.hc,h.bi,h.so,h.pay.pole.1,high.src,high.w2,high.w5,ut,yn,ay,lm,la,s2,s7]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with s8|s8
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,yn,cm,lev,lm,la,s2]
          ·rcases splitGap53 h.modT (by decide) (2) with s9|s9
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,ay,cm,lev,lm,la,s2]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,ay,cm,lev,lm,la,s2]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,ay,cm,lev,lm,la,s2,s4]
    ·rcases h.vCases with cut0x0|⟨cut0x0,cut0x1,cut0x2,cut0x3,cut0x4,cut0x5⟩
     ·have cut1:r-e ≤ 20 ∨ 22 ≤ r-e :=by have := h.q.hp; omega
      rcases cut1 with cut1x0|cut1x0
      ·linarith only[h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,yn,cm,lev,lm,s0,s1,s21,s22,cut1x0]
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,ut,yn,cm,lev,s0,s1,s21,s22,cut0x0,cut1x0]
     ·linarith only[h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,lev,s0,s1,s21,cut0x0,cut0x1]
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,lev,s0,s1,s21,s3,s4]
      ·rcases step53 i 0 with s5|s5
       ·rcases splitGap53 K (by decide) (12) with s6|s6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s7|s7
         ·rcases splitGap53 K (by decide) (11) with s8|s8
          ·linarith only[h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,lev,lm,s0,s1,s3,s4,s5]
          ·linarith only[h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,lev,s0,s1,s21,s3,s4,s8]
         ·rcases step53 a (6) with s8|s8
          ·rcases splitGap53 K (by decide) (11) with s9|s9
           ·linarith only[h.bi,h.pay.pole.1,high.src,high.w2,high.w5,ut,ya,cm,lev,lm,s0,s1,s3,s7,s9]
           ·linarith only[h.bi,h.so,h.pay.pole.1,high.src,high.w2,high.w5,ut,cm,s0,s1,s3,s4,s6,s7]
          ·linarith only[h.bi,h.so,h.pay.pole.1,high.src,high.w2,high.w5,ut,cm,s0,s1,s3,s4,s6,s7]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with s7|s7
         ·linarith only[h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,lev,s0,s1,s21,s3,s4,s6]
         ·rcases step53 a (10) with s8|s8
          ·linarith only[h.bi,h.so,h.pay.pole.1,high.src,high.w5,ut,ya,cm,lev,lm,s0,s1,s3,s4,s7]
          ·rcases splitGap53 K (by decide) (13) with s9|s9
           ·linarith only[h.bi,h.so,h.pay.pole.1,high.src,high.w5,ut,cm,lm,s0,s1,s21,s3,s7,s8,s9]
           ·linarith only[h.bi,h.so,h.pay.pole.1,high.w5,ut,cm,lev,lm,s0,s1,s21,s3,s4,s7,s8]
       ·linarith only[h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,lev,lm,s0,s1,s21,s3,s5]
     ·have s36:1≤e:=by have:=D;omega
      linarith only[h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,lev,s0,s1,s3,s31,s36]
    ·rcases h.vCases with cut0x0|⟨cut0x0,cut0x1,cut0x2,cut0x3,cut0x4,cut0x5⟩
     ·have cut1:r-e ≤ 22 ∨ 24 ≤ r-e :=by have := h.q.hp; omega
      rcases cut1 with cut1x0|cut1x0
      ·have cut2:i ≤ 0 ∨ 1 ≤ i :=by omega
       rcases cut2 with cut2x0|cut2x0
       ·linarith only[h.bi,h.pay.pole.1,high.src,high.eq,ut,ay,cm,lev,lm,s0,s1,s21,cut0x0,cut1x0,cut2x0]
       ·linarith only[h.bi,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,ut,ay,cm,lev,lm,s0,s1,cut0x0,cut2x0]
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,ut,ay,cm,lev,s0,s1,cut0x0,cut1x0]
     ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,lev,s0,s1,cut0x0,cut0x1]
    ·have cut0:r-e ≤ 22 ∨ 24 ≤ r-e :=by have := h.q.hp; omega
     rcases cut0 with cut0x0|cut0x0
     ·rcases h.vCases with cut1x0|⟨cut1x0,cut1x1,cut1x2,cut1x3,cut1x4,cut1x5⟩
      ·have cut2:i ≤ 0 ∨ 1 ≤ i :=by omega
       rcases cut2 with cut2x0|cut2x0
       ·linarith only[h.bi,h.pay.pole.1,high.src,high.eq,ut,ay,cm,lev,lm,s0,s1,s21,cut0x0,cut1x0,cut2x0]
       ·linarith only[h.bi,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,ut,ay,cm,lev,lm,s0,s1,cut1x0,cut2x0]
      ·linarith only[h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,lev,s0,s1,s21,cut0x0,cut1x0,cut1x1]
     ·rcases h.vCases with cut1x0|⟨cut1x0,cut1x1,cut1x2,cut1x3,cut1x4,cut1x5⟩
      ·linarith only[h.q.hi,h.bi,h.pay.pole.1,high.src,high.eq,high.w2,high.w5,ut,ay,cm,lev,s0,s1,cut0x0,cut1x0]
      ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,ut,ay,cm,lev,s0,s1,cut1x0,cut1x1]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,yn,lev,lm,la,s1,s11]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,high.w5,ut,yn,lev,lm,la,s1,s11]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.w2,high.w5,ut,yn,cm,lev,lm,la,s11]
