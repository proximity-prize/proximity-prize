import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rE32y60p0:EvenRules53 32 ⟨2176208868,1827798260,-1715544224,720123859,697343305,-354432695,-837189049,0,256915174,432896401,25772126,110690487,2120,0,0,0,0⟩:=by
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
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,D,A,un,yn,h.q.hc,erz,t,B]
  ·linarith only[lev,h.bi,h.q.hs,h.so,D,A,un,yn,h.q.hc,rb,erz,az,ar,t,B]
  ·linarith only[lev,h.bi,h.q.hs,h.so,D,A,un,yn,h.q.hc,rb,erz,az,ar,t,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[lev,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,h.q.hc,rb,hg,ie,hw,h.oddLimit]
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
    ·linarith only[lev,S,M,h.q.ha,F,N,B,A,un,Q,hg,high.eq,la,s0,s2]
    ·rcases step53 a (0) with s3|s3
     ·rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
      ·linarith only[lev,D,S,F,N,B,A,un,cm,ie,high.eq,s0,s2,s3,s4]
      ·linarith only[lev,D,F,R,N,B,A,un,high.w2,high.w5,lm,la,lb,s2,s41]
      ·linarith only[lev,D,F,R,N,B,A,un,high.w2,high.w5,lm,la,s0,s4,s41]
      ·linarith only[lev,F,R,N,B,A,un,cm,high.w2,high.w5,lm,la,lb,s0,s41]
     ·rcases splitGap53 K (by decide) (13) with s4|s4
      ·linarith only[lev,S,M,N,B,A,un,Q,hg,ie,high.eq,s0,s1,s3,s4]
      ·linarith only[lev,D,S,M,F,R,N,B,A,un,Q,hg,s0,s4]
   ·rcases step53 i 0 with s2|s2
    ·rcases splitGap53 K (by decide) (12) with s3|s3
     ·linarith only[lev,D,S,M,N,B,A,un,Q,hg,high.eq,la,s0,s1,s3]
     ·linarith only[lev,D,S,M,R,N,B,A,un,Q,high.w5,s0,s1,s3]
    ·linarith only[lev,S,M,N,B,A,un,Q,hg,high.eq,lm,la,s0,s1,s2]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.mains60 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[lev,D,J,F,N,B,un,cm,high.w2,high.w5,s0,s1,s2,s3]
     ·rcases step53 e 0 with s4|s4
      ·rcases splitGap53 K (by decide) (11) with s5|s5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
        ·rcases splitGap53 K (by decide) (10) with s7|s7
         ·linarith only[lev,J,h.q.ha,B,un,cm,ie,high.w2,high.w5,lm,s0,s1,s21,s4,s7]
         ·linarith only[lev,D,J,F,un,ay,cm,I,ie,high.eq,lm,s0,s1,s21,s6,s7]
        ·linarith only[lev,J,B,un,ya,Q,ie,high.eq,high.w5,lm,s0,s21,s31,s4,s5,s6]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s6|s6
        ·rcases splitGap53 h.modT (by decide) (2) with s7|s7
         ·linarith only[lev,D,J,F,uv,cm,I,ie,high.eq,high.w5,s0,s1,s21,s5,s7]
         ·linarith only[lev,D,J,F,un,ay,cm,I,ie,high.eq,high.w5,s0,s1,s5,s6,s7]
        ·rcases splitGap53 K (by decide) (12) with s7|s7
         ·linarith only[lev,J,B,un,ya,cm,ie,high.eq,high.w5,s0,s1,s21,s31,s4,s6,s7]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with s8|s8
          ·linarith only[lev,D,J,B,un,ay,cm,ie,high.eq,high.w5,s0,s1,s21,s31,s7,s8]
          ·rcases splitGap53 h.modT (by decide) (2) with s9|s9
           ·linarith only[lev,D,J,B,un,ya,cm,ie,high.w5,s0,s1,s21,s31,s7,s8,s9]
           ·linarith only[lev,D,J,B,un,cm,I,ie,high.eq,high.w5,s0,s1,s31,s7,s9]
      ·linarith only[lev,J,B,un,cm,ie,high.eq,high.w2,high.w5,lm,s0,s1,s21,s31,s4]
    ·linarith only[lev,D,J,A,un,cm,ie,high.eq,high.w2,high.w5,s0,s1,s21,s22,s23]
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·linarith only[lev,D,J,A,un,cm,I,high.eq,high.w5,s0,s1,s21,s23,s3,s4]
      ·rcases step53 i 0 with s5|s5
       ·rcases splitGap53 K (by decide) (12) with s6|s6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s7|s7
         ·rcases splitGap53 K (by decide) (11) with s8|s8
          ·linarith only[lev,J,B,A,un,cm,high.w5,lm,s0,s1,s23,s3,s4,s5,s8]
          ·linarith only[lev,J,B,A,un,ay,cm,high.eq,high.w5,s0,s1,s23,s3,s4,s7,s8]
         ·rcases step53 a (6) with s8|s8
          ·rcases splitGap53 K (by decide) (11) with s9|s9
           ·linarith only[lev,J,B,A,un,ya,cm,ie,high.w5,lm,s0,s1,s3,s5,s7,s9]
           ·linarith only[lev,J,A,un,cm,high.eq,high.w5,s0,s1,s23,s3,s4,s5,s8,s9]
          ·linarith only[lev,J,U,A,un,cm,high.eq,high.w5,s0,s1,s23,s3,s5,s6,s8]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with s7|s7
         ·linarith only[lev,J,B,A,un,ay,cm,I,high.eq,high.w5,s0,s1,s3,s4,s6,s7]
         ·rcases step53 a (10) with s8|s8
          ·linarith only[lev,D,J,A,un,cm,I,high.eq,high.w5,s0,s1,s3,s4,s6,s8]
          ·rcases splitGap53 K (by decide) (13) with s9|s9
           ·linarith only[lev,J,U,B,A,un,cm,high.eq,high.w5,s0,s1,s3,s5,s8,s9]
           ·linarith only[lev,J,B,A,un,cm,I,high.eq,high.w5,s0,s1,s3,s4,s5,s9]
       ·linarith only[lev,J,U,B,A,un,cm,high.w5,lm,s0,s1,s21,s23,s3,s5]
     ·have s36:1≤e:=by have:=D;omega
      linarith only[lev,J,B,A,un,cm,high.eq,high.w2,high.w5,s0,s1,s23,s3,s31,s36]
    ·linarith only[lev,D,J,B,A,un,cm,ie,high.eq,high.w2,high.w5,s0,s1,s23,s24]
    ·linarith only[lev,D,J,B,A,un,cm,ie,high.eq,high.w2,high.w5,s0,s1,s23,s24]
   ·linarith only[lev,D,F,R,N,B,A,un,high.w2,high.w5,lm,la,lb,s0,s11]
   ·linarith only[lev,D,S,h.q.ha,F,N,B,A,un,high.eq,high.w2,high.w5,lm,s1,s11]
   ·linarith only[lev,D,F,R,N,B,A,un,cm,high.w2,high.w5,lm,la,lb,s11]
theorem rE32y60p1:EvenRules53 32 ⟨2369294217,1913947999,-1795588002,760041308,723810389,-1200958026,-865252984,3623412,223239870,0,26172840,79303899,25022079,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,B,A,un,yn,h.q.hc,erz,t]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,B,A,un,ay,h.q.hc,erz,az,t]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,B,A,un,ay,h.q.hc,erz,az,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·linarith only[lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,h.q.hc,hg,s0]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,re,h.so,h.pay.pos,un,yn,h.q.hc,h.pay.floor,rb,hg,hw,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.bi
  have J:=h.so
  have K:=h.q.hi
  have M:=h.q.hv.2
  have N:=h.q.hp
  have Q:=h.q.hv.1
  have R:=h.b0
  have S:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·rcases step53 e 0 with s1|s1
   ·linarith only[lev,K,R,Q,J,A,B,un,ay,S,hg,high.eq,lm,la,s0,s1]
   ·rcases step53 i 0 with s2|s2
    ·rcases splitGap53 N (by decide) (12) with s3|s3
     ·linarith only[lev,R,Q,D,J,A,B,un,yn,ay,S,hg,high.eq,la,s0,s3]
     ·linarith only[lev,K,R,Q,D,J,A,B,un,ay,S,hg,high.eq,high.w5,s0,s3]
    ·linarith only[lev,R,Q,D,J,A,B,un,yn,ay,S,hg,high.eq,la,s0,s2]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.mains60 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[lev,D,J,A,un,ay,cm,high.w2,high.w5,lm,la,s0,s1,s2,s21,s3]
     ·rcases step53 e 0 with s4|s4
      ·linarith only[lev,I,A,un,yn,cm,F,high.eq,high.w2,high.w5,lm,s0,s1,s21,s31,s4]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s5|s5
       ·rcases step53 i 0 with s6|s6
        ·rcases splitGap53 h.modT (by decide) (2) with s7|s7
         ·linarith only[lev,I,D,A,av,yn,cm,high.eq,high.w2,high.w5,s0,s1,s21,s31,s6,s7]
         ·linarith only[lev,I,D,un,yn,ay,cm,F,high.eq,high.w5,lm,s0,s1,s31,s6,s7]
        ·rcases splitGap53 N (by decide) (10) with s7|s7
         ·linarith only[lev,I,D,A,un,yn,cm,high.eq,high.w2,high.w5,lm,s0,s1,s21,s6,s7]
         ·linarith only[lev,I,A,un,ay,cm,high.eq,high.w5,s0,s1,s21,s31,s4,s5,s6,s7]
       ·rcases splitGap53 h.modT (by decide) (2) with s6|s6
        ·rcases h.uCases with s7|⟨s70,s71,s72,s73,s74⟩
         ·linarith only[lev,I,M,D,A,ya,cm,high.w5,lm,s0,s1,s21,s31,s5,s6,s7]
         ·rcases splitGap53 h.modT (by decide) (1) with s8|s8
          ·linarith only[lev,I,M,D,A,ya,cm,high.w5,lm,s0,s1,s21,s31,s5,s70,s8]
          ·rcases step53 i 0 with s9|s9
           ·linarith only[lev,I,D,A,ya,cm,high.w5,lm,s0,s1,s21,s31,s5,s70,s8,s9]
           ·linarith only[lev,I,D,A,ya,cm,high.w2,high.w5,lm,s0,s1,s31,s5,s70,s8,s9]
        ·rcases step53 i 0 with s7|s7
         ·linarith only[lev,I,D,A,un,ya,cm,F,high.w5,lm,s0,s1,s31,s5,s6,s7]
         ·linarith only[lev,I,D,A,un,ya,cm,high.w2,high.w5,lm,s0,s1,s31,s5,s6,s7]
    ·linarith only[lev,I,M,h.q.ha,A,B,un,yn,cm,high.eq,high.w2,s0,s1,s21,s22,s23]
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·linarith only[lev,I,A,B,un,ay,cm,high.w2,high.w5,lm,s0,s1,s21,s23,s3,s4]
      ·rcases step53 i 0 with s5|s5
       ·rcases splitGap53 N (by decide) (12) with s6|s6
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s7|s7
         ·rcases splitGap53 N (by decide) (11) with s8|s8
          ·linarith only[lev,I,D,A,B,un,ay,cm,high.w5,lm,s0,s1,s23,s3,s5,s8]
          ·linarith only[lev,I,D,A,B,un,ay,cm,high.eq,high.w5,s0,s1,s23,s3,s7,s8]
         ·rcases step53 a (6) with s8|s8
          ·rcases splitGap53 N (by decide) (11) with s9|s9
           ·linarith only[lev,I,D,A,B,un,ya,cm,high.w5,lm,s0,s1,s3,s5,s7,s9]
           ·linarith only[lev,I,D,A,B,un,cm,high.eq,high.w5,s0,s1,s23,s3,s7,s8,s9]
          ·linarith only[lev,I,D,B,un,cm,high.eq,high.w5,s0,s1,s23,s3,s5,s6,s7,s8]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with s7|s7
         ·linarith only[lev,I,A,B,un,ay,cm,F,high.eq,high.w5,s0,s1,s3,s4,s6,s7]
         ·rcases step53 a (10) with s8|s8
          ·linarith only[lev,K,I,B,un,cm,F,high.eq,high.w5,s0,s1,s3,s4,s6,s7,s8]
          ·rcases splitGap53 N (by decide) (13) with s9|s9
           ·linarith only[lev,I,D,A,B,un,cm,high.eq,high.w5,s0,s1,s3,s5,s7,s8,s9]
           ·linarith only[lev,I,D,A,B,un,ay,cm,F,high.eq,high.w5,s0,s1,s3,s5,s9]
       ·linarith only[lev,I,D,A,B,un,ay,cm,high.w5,lm,s0,s1,s21,s23,s3,s5]
     ·have s36:1≤e:=by have:=K;omega
      linarith only[lev,I,D,A,B,un,ay,cm,high.eq,high.w2,high.w5,s0,s1,s23,s3,s31]
    ·linarith only[lev,I,M,J,A,B,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s23]
    ·linarith only[lev,I,M,J,A,B,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s23]
   ·linarith only[lev,R,D,J,A,B,un,ay,F,high.w2,high.w5,lm,la,lb,s0,s11]
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (7) with s2|s2
    ·linarith only[lev,K,R,D,J,A,B,un,ay,high.w2,high.w5,lm,la,s1,s11,s2]
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (8) with s3|s3
     ·linarith only[lev,K,R,D,J,A,B,un,ay,high.eq,high.w2,lm,la,s1,s11,s3]
     ·linarith only[lev,K,R,D,J,A,B,un,ay,cm,high.w2,high.w5,lm,la,s11,s3]
   ·linarith only[lev,R,D,J,A,B,un,ay,cm,F,high.w2,high.w5,lm,la,lb,s0,s11]
theorem rE32y60p2:EvenRules53 32 ⟨28788011155,18930558093,-31951037070,10621744958,8308796775,-7895739655,-10827504612,1268911596,2724471732,3897898953,0,960,2120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[lev,h.bi,h.q.hK,h.q.hr,h.q.hs,h.so,A,ue,yn,h.q.hc,erz,kwz]
  ·linarith only[lev,h.bi,re,h.q.hs,h.so,A,ue,yn,h.q.hc,erz,kwz,h.oddLimit]
  ·linarith only[lev,h.bi,re,h.q.hs,h.so,A,ue,yn,h.q.hc,erz,kwz,h.oddLimit]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hv.2
  have I:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·rcases step53 w (-1) with s1|s1
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-1) with s2|s2
    ·linarith only[lev,B,h.bi,F,h.so,A,un,ue,yn,D,hg,h.oddLimit,s0,s2]
    ·linarith only[lev,B,h.bi,F,h.so,A,un,ue,yn,D,hg,ie,s1,s2]
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·linarith only[lev,B,h.bi,I,h.so,A,un,ue,yn,D,hg,h.oddLimit,s0,s2]
    ·have s26:1≤e:=by have:=B;omega
     linarith only[lev,B,h.bi,I,re,h.so,A,ue,yn,D,hg,s0,s1,s23]
  ·linarith only[lev,B,h.bi,F,I,h.so,A,un,ue,yn,D,hg,hw,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.bi
  have F:=h.q.he.2
  have I:=h.vCases
  have J:=h.so
  have K:=h.q.hc
  have M:=h.q.hp
  have N:=h.q.hv.1
  have Q:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·rcases step53 e 0 with s1|s1
   ·linarith only[lev,B,h.b0,N,J,A,ut,yn,ay,K,hg,high.eq,la,s0,s1]
   ·rcases step53 i 0 with s2|s2
    ·rcases splitGap53 M (by decide) (12) with s3|s3
     ·linarith only[lev,B,h.b0,N,F,J,A,ut,ay,K,hg,high.eq,la,s0,s3]
     ·linarith only[lev,B,D,Q,J,A,uv,ay,K,hg,ie,high.w2,la,s0,s3]
    ·linarith only[lev,h.b0,N,J,A,ut,yn,ay,K,hg,high.eq,lm,la,s0,s2]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.mains60 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[lev,B,D,F,J,uv,ay,cm,high.w2,high.w5,lm,la,s0,s2,s3]
     ·linarith only[lev,D,h.q.he.1,av,ay,cm,ie,high.eq,high.w2,high.w5,lm,s0,s1,s2,s31]
    ·rcases I with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·rcases splitGap53 M (by decide) (10) with s5|s5
       ·linarith only[lev,D,A,ut,yn,cm,ie,high.w2,high.w5,la,s0,s1,s21,s4,s5]
       ·linarith only[lev,B,D,A,ut,yn,cm,high.eq,high.w2,s0,s1,s21,s22,s3,s5]
      ·linarith only[lev,D,A,ut,yn,ay,cm,ie,high.eq,high.w2,s0,s1,s21,s22,s4]
     ·have s36:1≤e:=by have:=B;omega
      linarith only[lev,D,A,ut,ay,cm,ie,high.eq,high.w2,s0,s1,s21,s22,s3,s36]
    ·rcases I with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·linarith only[lev,B,D,A,ut,yn,cm,high.w2,high.w5,s0,s1,s21,s3,s4]
      ·rcases step53 i 0 with s5|s5
       ·linarith only[lev,D,A,ut,yn,ay,cm,high.eq,high.w5,lm,s0,s1,s3,s4,s5]
       ·linarith only[lev,D,F,A,ut,yn,cm,high.w2,high.w5,s0,s1,s21,s3,s5]
     ·have s36:1≤e:=by have:=B;omega
      linarith only[lev,B,D,F,A,ut,ay,cm,high.eq,high.w2,high.w5,s0,s1,s3,s31]
    ·rcases I with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases splitGap53 M (by decide) (11) with s4|s4
      ·rcases step53 e 0 with s5|s5
       ·linarith only[lev,D,A,ut,ay,cm,ie,high.eq,lm,s0,s1,s21,s3,s4,s5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s6|s6
        ·rcases splitGap53 M (by decide) (10) with s7|s7
         ·linarith only[lev,D,Q,F,A,ut,yn,cm,high.eq,high.w2,high.w5,lm,s0,s1,s7]
         ·linarith only[lev,D,A,ut,ay,cm,ie,high.eq,high.w5,s0,s1,s3,s5,s6,s7]
        ·linarith only[lev,D,A,ut,ya,cm,ie,high.w2,high.w5,lm,s0,s1,s3,s5,s6]
      ·linarith only[lev,B,D,A,ut,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s3,s4]
     ·have s36:1≤e:=by have:=B;omega
      linarith only[lev,D,A,ut,ay,cm,high.eq,high.w2,high.w5,s0,s1,s22,s3,s31,s36]
    ·rcases I with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·rcases splitGap53 M (by decide) (11) with s5|s5
       ·linarith only[lev,D,A,ut,ay,cm,ie,high.eq,lm,s0,s1,s21,s3,s4,s5]
       ·linarith only[lev,B,D,A,ut,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s3,s5]
      ·rcases splitGap53 M (by decide) (10) with s5|s5
       ·linarith only[lev,D,Q,F,A,ut,yn,cm,high.eq,high.w2,high.w5,lm,s0,s1,s5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s6|s6
        ·linarith only[lev,D,A,ut,ay,cm,ie,high.eq,high.w5,s0,s1,s3,s4,s5,s6]
        ·linarith only[lev,D,A,ut,ya,cm,ie,high.w2,high.w5,lm,s0,s1,s3,s4,s6]
     ·have s36:1≤e:=by have:=B;omega
      linarith only[lev,D,A,ut,ay,cm,high.eq,high.w2,high.w5,s0,s1,s22,s3,s31,s36]
   ·linarith only[lev,B,D,F,J,A,ue,ay,K,high.w2,high.w5,lm,la,s0,s11]
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (7) with s2|s2
    ·linarith only[lev,B,D,F,J,A,uv,ay,high.w2,high.w5,lm,la,s1,s11,s2]
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (8) with s3|s3
     ·rcases I with s4|⟨s4,s41,s42,s43,s44,s45⟩
      ·linarith only[lev,B,D,J,A,ut,yn,ay,cm,high.eq,lm,la,s1,s2,s4]
      ·have s46:1≤e:=by have:=B;omega
       linarith only[lev,B,D,J,A,ut,ay,high.eq,high.w2,high.w5,la,s11,s2,s41,s43]
     ·linarith only[lev,B,D,F,J,A,uv,ay,cm,high.w2,high.w5,lm,la,s11,s3]
   ·linarith only[lev,B,D,F,J,A,uv,ay,K,cm,high.w2,high.w5,lm,la,s11]
theorem rE32y60p3:EvenRules53 32 ⟨13440243269,9279136093,-23096053620,6222109502,5325922668,-2766965455,-6699838619,485304092,1851649309,5992779035,36803891,960,2120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[lev,h.bi,h.q.hr,h.so,h.pay.pos,A,un,yn,h.q.hc,ezr,erz,kz,t]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.hr,h.q.he.1,h.so,h.pay.pos,A,un,yn,h.q.hc,erz,kz,t]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.hr,h.q.he.1,h.so,A,un,yn,h.q.hc,rb,erz,kz,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·linarith only[lev,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,h.q.hc,rb,hg,ie,h.oddLimit,s0]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hv.2,h.so,h.pay.pole.1,un,yn,h.q.hc,rb,hg,ie,hw,h.oddLimit,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hi
  have F:=h.q.he.1
  have I:=h.bi
  have J:=h.q.hc
  have K:=h.vCases
  have M:=h.so
  have N:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·rcases step53 e 0 with s1|s1
   ·rcases splitGap53 N (by decide) (12) with s2|s2
    ·linarith only[lev,h.b0,h.q.ha,F,M,B,A,un,yn,J,hg,ie,high.eq,la,s0,s2]
    ·rcases step53 a (0) with s3|s3
     ·linarith only[lev,D,h.b0,F,M,B,A,un,yn,J,cm,ie,high.eq,s0,s2,s3]
     ·linarith only[lev,D,h.b0,F,M,B,A,un,yn,J,hg,ie,high.eq,s0,s2,s3]
   ·linarith only[lev,D,h.b0,M,B,A,un,yn,J,hg,ie,high.eq,high.w2,la,s0,s1]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.mains60 high with ⟨s2,s21⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23⟩|⟨s2,s21,s22,s23,s24⟩|⟨s2,s21,s22,s23,s24⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[lev,I,F,M,B,un,ay,J,cm,ie,high.eq,high.w2,high.w5,s0,s2,s3]
     ·linarith only[lev,D,I,un,ay,cm,ie,high.eq,high.w2,high.w5,lm,s0,s1,s2,s21,s31]
    ·rcases K with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·rcases splitGap53 N (by decide) (10) with s5|s5
       ·linarith only[lev,I,h.q.ha,B,A,un,yn,cm,ie,high.w2,high.w5,s0,s1,s21,s4,s5]
       ·linarith only[lev,D,I,A,un,yn,cm,ie,high.eq,high.w2,s0,s1,s21,s23,s3,s5]
      ·linarith only[lev,I,B,A,un,yn,cm,ie,high.eq,high.w2,s0,s1,s21,s22,s23,s4]
     ·have s36:1≤e:=by have:=D;omega
      linarith only[lev,I,B,A,un,ay,cm,ie,high.eq,high.w2,s0,s1,s22,s23,s3,s36]
    ·rcases K with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·linarith only[lev,D,I,A,un,yn,ay,cm,high.w2,high.w5,s0,s1,s21,s23,s3,s4]
      ·rcases step53 i 0 with s5|s5
       ·linarith only[lev,I,A,un,yn,cm,high.eq,high.w2,high.w5,lm,s0,s1,s23,s3,s4,s5]
       ·linarith only[lev,I,h.q.he.2,A,un,yn,cm,high.w2,high.w5,lm,s0,s1,s21,s23,s3,s5]
     ·have s36:1≤e:=by have:=D;omega
      linarith only[lev,I,B,A,un,ay,cm,high.eq,high.w2,high.w5,s0,s1,s23,s3,s31,s36]
    ·rcases K with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases splitGap53 N (by decide) (11) with s4|s4
      ·linarith only[lev,D,I,A,un,ay,cm,ie,high.eq,lm,s0,s1,s21,s23,s3,s4]
      ·linarith only[lev,D,I,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s23,s3,s4]
     ·have s36:1≤e:=by have:=D;omega
      linarith only[lev,I,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s23,s3,s31,s36]
    ·rcases K with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·rcases splitGap53 N (by decide) (11) with s5|s5
       ·linarith only[lev,I,F,A,un,ay,cm,ie,high.eq,lm,s0,s1,s21,s23,s3,s5]
       ·linarith only[lev,I,F,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s23,s3,s5]
      ·linarith only[lev,I,A,un,ay,cm,ie,high.eq,high.w2,high.w5,lm,s0,s1,s23,s3,s4]
     ·have s36:1≤e:=by have:=D;omega
      linarith only[lev,I,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s23,s3,s31,s36]
   ·linarith only[lev,I,F,M,A,un,yn,ay,J,hg,ie,high.eq,high.w2,high.w5,lb,s11]
   ·linarith only[lev,D,I,F,M,B,A,un,yn,ay,ie,high.eq,high.w2,lm,s1,s11]
   ·linarith only[lev,I,F,M,B,A,un,yn,J,cm,h.pay.floor,ie,high.w2,high.w5,la,s11]
theorem rE32y62:EvenRules53 32 ⟨56024,38811,-55071,21518,24385,-31137,-27847,185,9791,64197,1000,6226,0,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-1) with s0h0|s0h0
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hK,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,lev,ez,erz,az,s0h0]
  ·rcases step53 e (0) with s1h0|s1h0
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,erz,kwz,s1h0]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,ez,erz,kz,az,s0h0,s1h0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0h0|s0h0
  ·rcases splitGap53 h.q.hp (by decide) (12) with s1h0|s1h0
   ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,yn,lev,hg,ie,high.eq,s0h0,s1h0]
   ·rcases step53 k (19) with s2h0|s2h0
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (1) with s3h0|s3h0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.ha,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,lev,hg,high.eq,high.w5,la,s3h0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4h0|s4h0
      ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,lev,ie,high.eq,s1h0,s2h0,s3h0,s4h0]
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,lev,hg,ie,high.eq,s0h0,s2h0,s4h0]
    ·rcases h.vCases with s3h0|⟨s3h0,s3h1,s3h2,s3h3,s3h4,s3h5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s4h0|s4h0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,lev,high.eq,s0h0,s2h0,s3h0,s4h0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ya,lev,hg,ie,high.eq,s0h0,s4h0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,lev,ie,high.eq,high.w5,s0h0,s1h0,s3h0,s3h1]
  ·rcases h.bucket hg with s1h0|⟨s1h0,s1h1⟩|⟨s1h0,s1h1⟩|⟨s1h0,s1h1⟩
   ·rcases h.vCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4,s2h5⟩
    ·rcases h.mains60 high with ⟨s3h0,s3h1⟩|⟨s3h0,s3h1,s3h2,s3h3⟩|⟨s3h0,s3h1,s3h2,s3h3⟩|⟨s3h0,s3h1,s3h2,s3h3,s3h4⟩|⟨s3h0,s3h1,s3h2,s3h3,s3h4⟩
     ·rcases step53 k (26) with s4h0|s4h0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pos,un,ay,lev,ie,high.eq,high.w5,lm,s0h0,s1h0,s3h1,s4h0]
      ·rcases splitGap53 h.modT (by decide) (2) with s5h0|s5h0
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pos,um,ay,lev,ie,high.eq,high.w5,s0h0,s1h0,s2h0,s3h1,s4h0,s5h0]
       ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (3) with s6h0|s6h0
        ·rcases splitGap53 h.q.hp (by decide) (12) with s7h0|s7h0
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.floor,un,ay,lev,high.eq,lm,s1h0,s2h0,s4h0,s5h0,s6h0,s7h0]
         ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pos,h.pay.floor,un,ay,lev,ie,high.eq,high.w5,s0h0,s1h0,s2h0,s5h0,s7h0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pos,un,ay,lev,ie,high.eq,high.w2,high.w5,s1h0,s5h0,s6h0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with s4h0|s4h0
      ·rcases step53 p (53) with s5h0|s5h0
       ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,un,yn,lev,high.eq,high.w2,s0h0,s1h0,s3h1,s3h2,s3h3,s5h0]
       ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,yn,lev,high.eq,high.w2,high.w5,s0h0,s1h0,s3h1,s3h2,s4h0,s5h0]
      ·rcases step53 p (79) with s5h0|s5h0
       ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,un,yn,lev,ie,high.eq,s0h0,s1h0,s2h0,s3h1,s3h3,s4h0,s5h0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,un,yn,lev,high.eq,high.w5,s0h0,s1h0,s2h0,s3h1,s4h0,s5h0]
     ·rcases step53 i (0) with s4h0|s4h0
      ·rcases step53 e (0) with s5h0|s5h0
       ·linarith only[h.q.hc,h.q.hi,h.q.hK,h.bi,h.pay.pos,h.pay.pole.1,h.limit,un,ay,lev,high.eq,high.w5,s1h0,s2h0,s3h1,s5h0]
       ·rcases step53 k (27) with s6h0|s6h0
        ·rcases step53 p (49) with s7h0|s7h0
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lev,high.eq,high.w5,s0h0,s1h0,s2h0,s3h3,s4h0,s5h0,s6h0,s7h0]
         ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,lev,high.eq,high.w5,lm,s0h0,s1h0,s2h0,s3h3,s4h0,s5h0,s7h0]
        ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (3) with s7h0|s7h0
         ·rcases splitGap53 h.q.hp (by decide) (13) with s8h0|s8h0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with s9h0|s9h0
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,lev,high.eq,s1h0,s2h0,s5h0,s6h0,s7h0,s9h0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,un,lev,high.eq,s1h0,s2h0,s5h0,s6h0,s7h0,s8h0,s9h0]
          ·linarith only[h.q.hc,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,un,ay,lev,high.eq,high.w5,s0h0,s1h0,s2h0,s4h0,s5h0,s8h0]
         ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,lev,high.eq,high.w5,la,s1h0,s2h0,s4h0,s5h0,s7h0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hK,h.bi,h.pay.pos,h.pay.pole.1,h.limit,un,ay,lev,high.eq,high.w5,s1h0,s2h0,s3h1,s4h0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,lev,ie,high.eq,high.w5,lm,s0h0,s1h0,s3h3]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ay,lev,ie,high.eq,high.w5,lm,s0h0,s1h0,s3h3]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,h.pay.floor,un,yn,lev,ie,high.eq,high.w2,s0h0,s1h0,s2h0,s2h1]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ay,lev,hg,high.eq,high.w5,la,s1h0,s1h1]
   ·linarith only[h.q.he.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,high.eq,high.w2,lm,la,s1h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,ay,cm,lev,high.eq,high.w5,la,s1h0]
theorem rE64y62:EvenRules53 64 ⟨56186,56186,-61019,24901,25701,-9890,-29787,0,8972,0,1000,3708,0,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,erz,kz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0h0|s0h0
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,un,hw,s0h0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hr,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,lev,hw,s0h0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0h0|s0h0
  ·rcases step53 r (50) with s1h0|s1h0
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lev,hg,high.eq,la,s0h0,s1h0]
   ·rcases step53 k (37) with s2h0|s2h0
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (1) with s3h0|s3h0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lev,high.eq,high.w5,la,s1h0,s3h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lev,s1h0,s2h0,s3h0]
    ·rcases step53 i (0) with s3h0|s3h0
     ·rcases splitGap53 h.q.hp (by decide) (25) with s4h0|s4h0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lev,hg,high.eq,la,s0h0,s3h0,s4h0]
      ·rcases step53 w (77) with s5h0|s5h0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lev,ie,s0h0,s4h0,s5h0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lev,s0h0,s3h0,s4h0,s5h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lev,s0h0,s1h0,s2h0,s3h0]
  ·rcases h.bucket hg with s1h0|⟨s1h0,s1h1⟩|⟨s1h0,s1h1⟩|⟨s1h0,s1h1⟩
   ·rcases h.vCases with s2h0|⟨s2h0,s2h1,s2h2,s2h3,s2h4,s2h5⟩
    ·rcases step53 k (52) with s3h0|s3h0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.pole.1,h.pay.floor,un,lev,ie,high.eq,high.w5,lm,s0h0,s1h0,s3h0]
     ·rcases h.mains60 high with ⟨s4h0,s4h1⟩|⟨s4h0,s4h1,s4h2,s4h3⟩|⟨s4h0,s4h1,s4h2,s4h3⟩|⟨s4h0,s4h1,s4h2,s4h3,s4h4⟩|⟨s4h0,s4h1,s4h2,s4h3,s4h4⟩
      ·rcases splitGap53 h.modT (by decide) (5) with s5h0|s5h0
       ·rcases step53 e (0) with s6h0|s6h0
        ·rcases splitGap53 h.q.hp (by decide) (22) with s7h0|s7h0
         ·linarith only[h.q.hc,h.pay.floor,un,lev,ie,high.eq,lm,s0h0,s1h0,s2h0,s3h0,s4h1,s6h0,s7h0]
         ·linarith only[h.q.hc,h.pay.floor,un,lev,ie,high.eq,high.w5,s0h0,s1h0,s2h0,s3h0,s4h1,s6h0,s7h0]
        ·rcases splitGap53 h.q.hp (by decide) (22) with s7h0|s7h0
         ·rcases step53 i (0) with s8h0|s8h0
          ·linarith only[h.q.hc,h.pay.floor,lev,high.eq,high.w5,lm,s0h0,s1h0,s2h0,s3h0,s4h1,s5h0,s6h0,s8h0]
          ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (3) with s9h0|s9h0
           ·rcases step53 T (21) with s10h0|s10h0
            ·rcases h.uCases with s11h0|⟨s11h0,s11h1,s11h2,s11h3,s11h4⟩
             ·linarith only[h.q.hc,h.q.he.2,lev,high.eq,high.w5,s1h0,s2h0,s3h0,s4h1,s5h0,s7h0,s8h0,s9h0,s11h0]
             ·linarith only[h.q.hc,h.q.he.2,h.pay.floor,lev,high.eq,s1h0,s2h0,s3h0,s4h1,s7h0,s8h0,s9h0,s10h0,s11h0]
            ·linarith only[h.q.hc,h.q.he.2,h.pay.floor,lev,high.eq,s1h0,s2h0,s3h0,s5h0,s7h0,s8h0,s9h0,s10h0]
           ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,lev,high.eq,lm,la,s1h0,s2h0,s6h0,s9h0]
         ·rcases step53 k (53) with s8h0|s8h0
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.pay.floor,lev,high.eq,high.w5,s0h0,s1h0,s4h1,s5h0,s6h0,s7h0,s8h0]
          ·linarith only[h.q.hc,h.b0,h.so,h.pay.pos,h.pay.floor,un,lev,high.eq,high.w2,high.w5,s1h0,s2h0,s4h1,s6h0,s8h0]
       ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (3) with s6h0|s6h0
        ·rcases splitGap53 h.q.hp (by decide) (22) with s7h0|s7h0
         ·rcases step53 i (0) with s8h0|s8h0
          ·linarith only[h.q.hc,h.q.he.1,h.pay.floor,un,lev,high.eq,high.w2,high.w5,lm,s0h0,s1h0,s2h0,s5h0,s8h0]
          ·linarith only[h.q.hc,h.q.he.2,h.pay.floor,un,lev,high.eq,lm,s1h0,s2h0,s3h0,s5h0,s6h0,s7h0,s8h0]
         ·linarith only[h.q.hc,h.q.hv.2,h.pay.pos,h.pay.floor,un,lev,ie,high.eq,high.w5,s0h0,s1h0,s2h0,s5h0,s7h0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.ha,h.q.hs,h.pay.pos,un,lev,high.eq,high.w5,s1h0,s2h0,s5h0,s6h0]
      ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,h.pay.floor,un,lev,high.eq,lm,s1h0,s2h0,s3h0,s4h1,s4h2,s4h3]
      ·rcases step53 i (0) with s5h0|s5h0
       ·rcases step53 k (55) with s6h0|s6h0
        ·rcases splitGap53 h.q.hp (by decide) (25) with s7h0|s7h0
         ·rcases step53 p (69) with s8h0|s8h0
          ·linarith only[h.q.hc,h.q.he.2,h.pay.pole.1,un,lev,high.eq,high.w5,s0h0,s1h0,s2h0,s4h3,s5h0,s7h0,s8h0]
          ·rcases step53 a (14) with s9h0|s9h0
           ·linarith only[h.q.hc,h.pay.pole.1,un,lev,high.eq,high.w5,s0h0,s1h0,s2h0,s4h1,s4h3,s5h0,s8h0,s9h0]
           ·linarith only[h.q.hc,h.pay.pole.1,un,lev,high.eq,high.w5,s0h0,s1h0,s2h0,s4h1,s5h0,s7h0,s8h0,s9h0]
         ·linarith only[h.q.hc,h.pay.pole.1,h.pay.floor,un,lev,high.eq,high.w5,s0h0,s1h0,s2h0,s4h1,s5h0,s6h0,s7h0]
        ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,h.pay.floor,un,lev,high.eq,high.w5,lm,s1h0,s2h0,s4h1,s6h0]
       ·linarith only[h.q.hc,h.q.he.2,h.pay.pos,h.pay.pole.1,h.limit,un,lev,high.eq,high.w5,s1h0,s2h0,s3h0,s4h1,s5h0]
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,lev,ie,high.eq,high.w5,lm,s1h0,s3h0,s4h3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.so,h.pay.pole.1,un,lev,ie,high.eq,high.w5,lm,s1h0,s3h0,s4h3]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.pay.pole.1,h.pay.floor,un,lev,high.eq,high.w2,high.w5,s0h0,s1h0,s2h0,s2h1]
   ·linarith only[h.q.he.2,h.q.hv.2,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,lev,high.eq,lm,la,s1h0,s1h1]
   ·rcases splitGap53 h.q.hp (by decide) (63) with s2h0|s2h0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,lev,high.eq,lm,la,s1h0,s2h0]
    ·linarith only[h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,lev,ie,high.eq,high.w2,lm,la,s1h0,s2h0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,cm,lev,high.eq,high.w5,la,s1h0]
theorem rE128y62 {P:ℤ} (hp:128≤P):EvenRules53 P ⟨6292,5756,-5553,1926,2648,-1078,-2722,69,880,0,100,434,0,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uk,yn,erz,kwz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0h0|s0h0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,ur,yn,s0h0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,re,uv,yn,lev,hw,s0h0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0h0|s0h0
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,uv,yn,lev,hg,high.eq,lm,la,s0h0]
  ·rcases h.bucket hg with s1h0|⟨s1h0,s1h1⟩|⟨s1h0,s1h1⟩|⟨s1h0,s1h1⟩
   ·rcases h.mains60 high with ⟨s2h0,s2h1⟩|⟨s2h0,s2h1,s2h2,s2h3⟩|⟨s2h0,s2h1,s2h2,s2h3⟩|⟨s2h0,s2h1,s2h2,s2h3,s2h4⟩|⟨s2h0,s2h1,s2h2,s2h3,s2h4⟩
    ·rcases h.vCases with s3h0|⟨s3h0,s3h1,s3h2,s3h3,s3h4,s3h5⟩
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.floor,un,yn,lev,ie,high.eq,high.w2,high.w5,lm,s0h0,s1h0,s2h1,s3h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,un,yn,high.eq,high.w2,s0h0,s1h0,s2h0,s2h1,s3h1,s3h4]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,ut,yn,lev,high.eq,high.w2,s0h0,s1h0,s2h2,s2h3]
    ·rcases h.vCases with s3h0|⟨s3h0,s3h1,s3h2,s3h3,s3h4,s3h5⟩
     ·rcases step53 i (0) with s4h0|s4h0
      ·rcases step53 e (0) with s5h0|s5h0
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w2,high.w5,s0h0,s1h0,s2h1,s2h3,s3h0,s5h0]
       ·rcases step53 p (141) with s6h0|s6h0
        ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,ut,ay,lev,high.eq,high.w5,s0h0,s1h0,s2h3,s3h0,s4h0,s5h0,s6h0]
        ·rcases step53 k (110) with s7h0|s7h0
         ·rcases splitGap53 h.q.hp (by decide) (50) with s8h0|s8h0
          ·rcases step53 k (109) with s9h0|s9h0
           ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,lev,high.eq,high.w5,s0h0,s1h0,s2h3,s3h0,s4h0,s8h0,s9h0]
           ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (8) with s10h0|s10h0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,s1h0,s2h3,s3h0,s6h0,s8h0,s9h0,s10h0]
            ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,lm,s0h0,s1h0,s2h3,s3h0,s4h0,s5h0,s6h0,s7h0,s10h0]
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,lev,high.eq,high.w5,s0h0,s1h0,s2h3,s3h0,s4h0,s5h0,s7h0,s8h0]
         ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (8) with s8h0|s8h0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,s1h0,s2h3,s3h0,s6h0,s7h0,s8h0]
          ·rcases step53 p (163) with s9h0|s9h0
           ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,s0h0,s1h0,s2h3,s3h0,s4h0,s5h0,s8h0,s9h0]
           ·rcases step53 k (124) with s10h0|s10h0
            ·rcases splitGap53 h.q.hp (by decide) (57) with s11h0|s11h0
             ·rcases step53 w (207) with s12h0|s12h0
              ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,s0h0,s1h0,s2h3,s3h0,s4h0,s8h0,s11h0,s12h0]
              ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,s0h0,s1h0,s2h3,s3h0,s4h0,s8h0,s11h0,s12h0]
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,s0h0,s1h0,s2h3,s3h0,s4h0,s5h0,s8h0,s10h0,s11h0]
            ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (9) with s11h0|s11h0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ay,high.eq,high.w5,s1h0,s2h3,s3h0,s9h0,s10h0,s11h0]
             ·rcases step53 p (185) with s12h0|s12h0
              ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,s0h0,s1h0,s2h3,s3h0,s4h0,s5h0,s11h0,s12h0]
              ·rcases splitGap53 (Int.emod_eq_zero_of_dvd h.hd) (by decide) (10) with s13h0|s13h0
               ·rcases splitGap53 h.q.hp (by decide) (64) with s14h0|s14h0
                ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,s0h0,s1h0,s2h3,s3h0,s4h0,s11h0,s12h0,s14h0]
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (21) with s15h0|s15h0
                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,s0h0,s1h0,s3h0,s5h0,s12h0,s13h0,s14h0,s15h0]
                 ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,ya,high.eq,high.w5,s0h0,s1h0,s3h0,s5h0,s10h0,s12h0,s13h0,s15h0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (23) with s14h0|s14h0
                ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w5,s0h0,s1h0,s2h3,s3h0,s4h0,s5h0,s13h0,s14h0]
                ·linarith only[h.q.hc,h.bi,h.pay.pole.1,h.pay.floor,ut,ya,high.eq,high.w5,lm,s0h0,s1h0,s2h3,s3h0,s4h0,s5h0,s14h0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,h.pay.floor,ut,ay,high.eq,high.w2,high.w5,s0h0,s1h0,s2h1,s2h3,s3h0,s4h0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,un,uv,yn,lev,high.eq,high.w2,high.w5,s0h0,s1h0,s2h3,s3h1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,lev,high.eq,high.w2,high.w5,s0h0,s1h0,s2h3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,h.pay.pole.1,ut,ay,lev,high.eq,high.w2,high.w5,s0h0,s1h0,s2h3]
   ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.limit,un,uv,ay,lev,high.w2,high.w5,lm,la,s1h0,s1h1]
   ·linarith only[h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,h.pay.floor,un,uv,yn,cm,lev,high.eq,high.w2,high.w5,s1h0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.pole.1,um,ay,cm,lev,high.w2,high.w5,lm,s1h0]
