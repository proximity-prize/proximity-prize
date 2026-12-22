import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rE64y60p0 {P:ℤ} (hp:64≤P):EvenRules53 P ⟨2134684448,1864998440,-1743547347,695469029,747325351,-286468707,-846041884,28009386,248301374,0,20000000,65359571,663623,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.pay.pos
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[lev,h.q.hi,h.b0,h.q.hs,h.so,D,A,un,yn,h.q.hc,erz,t,B]
  ·linarith only[lev,h.q.hs,h.so,D,A,un,yn,h.q.hc,rb,erz,kz,az,ar,t,B]
  ·linarith only[lev,h.q.hs,h.so,D,A,un,yn,h.q.hc,rb,erz,kz,az,ar,t,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hi
  have F:=h.q.he.2
  have I:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with s0|s0
  ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
   ·linarith only[lev,D,h.b0,F,h.so,B,A,un,ue,yn,I,rb,hg,hw,s1]
   ·have s16:1≤e:=by have:=D;omega
    linarith only[lev,D,h.b0,h.so,B,A,un,ue,yn,I,hg,hw,s0,s12,s13]
  ·rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
   ·linarith only[lev,D,h.bi,F,h.so,B,A,un,uv,yn,I,hg,hw,s0,s1]
   ·linarith only[lev,D,h.b0,h.q.ha,F,h.so,B,A,un,uv,yn,I,h.pay.floor,hg,hw,s1]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hi
  have F:=h.so
  have I:=h.q.hs
  have J:=h.b0
  have K:=h.bucket
  have M:=h.q.hv.1
  have N:=h.q.he.2
  have Q:=h.q.hc
  have R:=h.pay.floor
  have S:=h.q.hK
  have U:=h.bi
  have V:=h.q.hH
  have W:=h.q.hv.2
  have y0:=h.q.he.1
  have y1:=h.vCases
  have y2:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
  ·rcases evenDelta53 V hb0 with s1|s1|s1
   ·linarith only[lev,D,J,M,N,F,B,A,un,ay,Q,hg,high.eq,lm,la,s0,s1]
   ·rcases K hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[lev,D,U,F,B,un,ay,cm,ie,high.eq,high.w2,high.w5,s01,s1,s2,s3]
     ·rcases splitGap53 y2 (by decide) (22) with s4|s4
      ·rcases step53 e 0 with s5|s5
       ·linarith only[lev,U,un,ay,cm,R,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s5]
       ·rcases splitGap53 y2 (by decide) (21) with s6|s6
        ·linarith only[lev,U,W,un,ay,cm,R,ie,high.eq,high.w5,lm,s01,s1,s2,s31,s6]
        ·linarith only[lev,U,W,un,ay,cm,R,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s6]
      ·linarith only[lev,U,W,un,ay,cm,R,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s4]
    ·linarith only[lev,J,S,I,F,B,un,yn,high.w2,high.w5,lm,la,lb,s0,s2,s21]
    ·linarith only[lev,D,J,I,F,B,A,un,yn,high.w2,high.w5,lm,la,s0,s1,s2,s21]
    ·linarith only[lev,J,I,F,B,un,yn,cm,high.w2,high.w5,lm,la,lb,s0,s1,s21]
   ·rcases K hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,D,U,y0,F,B,un,yn,cm,high.w2,high.w5,lm,la,s0,s1,s2]
    ·linarith only[lev,J,S,I,F,B,un,yn,high.w2,high.w5,lm,la,lb,s0,s1,s21]
    ·linarith only[lev,D,J,h.q.ha,I,F,B,A,un,yn,high.w2,high.w5,lm,la,s0,s21]
    ·linarith only[lev,D,J,I,F,B,un,yn,cm,high.w2,high.w5,lm,la,lb,s0,s21]
  ·rcases evenDelta53 V hb0 with s1|s1|s1
   ·rcases step53 i 0 with s2|s2
    ·rcases splitGap53 y2 (by decide) (25) with s3|s3
     ·linarith only[lev,D,J,M,N,F,B,A,un,ay,Q,hg,high.eq,la,s1,s3]
     ·rcases step53 k (39) with s4|s4
      ·linarith only[lev,D,J,M,N,F,B,A,un,ay,Q,hg,high.eq,la,s1,s3,s4]
      ·rcases splitGap53 y2 (by decide) (26) with s5|s5
       ·linarith only[lev,D,J,M,N,F,B,A,un,ay,Q,hg,high.eq,la,s1,s4,s5]
       ·linarith only[lev,D,J,M,N,F,B,A,un,ay,Q,hg,high.eq,la,s02,s1,s5]
    ·linarith only[lev,D,J,M,N,F,B,A,un,ay,Q,hg,high.eq,la,s02,s1,s2]
   ·rcases K hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,D,U,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s01,s02,s03,s1,s2]
    ·linarith only[lev,J,I,F,B,A,un,yn,high.w2,high.w5,la,lb,s02,s03,s2,s21]
    ·linarith only[lev,J,I,F,B,A,un,yn,high.w2,high.w5,lm,la,s03,s1,s2,s21]
    ·linarith only[lev,J,I,F,B,A,un,yn,cm,high.w2,high.w5,la,s02,s03,s1,s21]
   ·rcases K hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,J,h.q.ha,F,B,A,un,yn,cm,high.w2,high.w5,lm,la,s03,s1,s2]
    ·linarith only[lev,J,I,F,B,A,un,yn,high.w2,high.w5,la,lb,s02,s03,s2,s21]
    ·rcases y1 with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,D,J,F,B,A,un,yn,high.eq,high.w2,lm,la,s02,s2,s21,s3]
     ·have s36:1≤e:=by have:=D;omega
      linarith only[lev,D,J,F,B,A,un,yn,high.w2,high.w5,lm,la,s02,s2,s21,s33]
    ·linarith only[lev,J,I,F,B,A,un,yn,cm,high.w2,high.w5,lm,la,s02,s03,s21]
  ·rcases evenDelta53 V hb0 with s1|s1|s1
   ·linarith only[lev,D,J,M,N,F,B,A,un,ay,Q,hg,high.eq,la,s02,s1]
   ·rcases K hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases y1 with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 i 0 with s4|s4
      ·linarith only[lev,U,A,un,ay,cm,ie,high.eq,high.w5,lm,s01,s03,s1,s2,s3,s4]
      ·linarith only[lev,U,N,A,un,ay,cm,high.eq,high.w5,lm,s01,s03,s1,s2,s3,s4]
     ·have s36:1≤e:=by have:=D;omega
      linarith only[lev,D,U,N,A,un,ay,cm,high.eq,high.w2,high.w5,s03,s1,s2,s3,s31]
    ·linarith only[lev,J,S,I,F,B,A,un,yn,high.w2,high.w5,lm,la,lb,s2,s21]
    ·linarith only[lev,D,J,I,F,B,A,un,yn,high.w2,high.w5,lm,la,s1,s2,s21]
    ·linarith only[lev,J,I,F,B,A,un,yn,cm,high.w2,high.w5,lm,la,lb,s1,s21]
   ·rcases K hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,D,F,B,A,un,yn,ay,cm,high.w2,high.w5,lm,la,s03,s1,s2]
    ·linarith only[lev,J,S,I,F,B,A,un,yn,high.w2,high.w5,lm,la,lb,s1,s21]
    ·rcases y1 with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,D,J,F,B,A,un,yn,high.eq,high.w2,high.w5,lm,la,s2,s21,s3]
     ·have s36:1≤e:=by have:=D;omega
      linarith only[lev,D,J,F,B,A,un,yn,ay,high.w2,high.w5,lm,la,s2,s21,s33]
    ·linarith only[lev,D,J,I,F,B,A,un,yn,cm,high.w2,high.w5,lm,la,lb,s21]
  ·rcases evenDelta53 V hb0 with s1|s1|s1
   ·linarith only[lev,D,J,M,F,B,A,un,ay,Q,hg,high.eq,lm,la,s02,s1]
   ·rcases K hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,D,U,F,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s03,s04,s1,s2]
    ·linarith only[lev,J,S,I,F,B,A,un,yn,high.w2,high.w5,lm,la,lb,s2,s21]
    ·linarith only[lev,J,I,F,B,A,un,yn,high.w2,high.w5,lm,la,s04,s1,s2,s21]
    ·linarith only[lev,J,I,F,B,A,un,yn,Q,cm,high.w2,high.w5,lm,la,s04,s21]
   ·rcases K hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,J,h.q.ha,F,B,A,un,yn,cm,high.w2,high.w5,lm,la,s04,s1,s2]
    ·linarith only[lev,J,S,I,F,B,A,un,yn,high.w2,high.w5,lm,la,lb,s1,s21]
    ·linarith only[lev,D,J,y0,F,B,A,un,yn,high.w2,high.w5,lm,la,s01,s2,s21]
    ·linarith only[lev,J,I,F,B,A,un,yn,Q,cm,high.w2,high.w5,lm,la,s04,s21]
  ·rcases evenDelta53 V hb0 with s1|s1|s1
   ·linarith only[lev,D,J,M,F,B,A,un,ay,Q,hg,high.eq,lm,la,s02,s1]
   ·rcases K hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,D,U,F,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s03,s04,s1,s2]
    ·linarith only[lev,J,S,I,F,B,A,un,yn,high.w2,high.w5,lm,la,lb,s2,s21]
    ·linarith only[lev,D,J,I,F,B,A,un,yn,high.w2,high.w5,lm,la,s1,s2,s21]
    ·linarith only[lev,J,I,F,B,A,un,yn,cm,high.w2,high.w5,lm,la,lb,s1,s21]
   ·rcases K hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,D,F,B,A,un,yn,ay,cm,high.w2,high.w5,lm,la,s04,s1,s2]
    ·linarith only[lev,J,S,I,F,B,A,un,yn,high.w2,high.w5,lm,la,lb,s1,s21]
    ·linarith only[lev,D,J,y0,F,B,A,un,yn,high.w2,high.w5,lm,la,s01,s2,s21]
    ·linarith only[lev,D,J,I,F,B,A,un,yn,cm,high.w2,high.w5,lm,la,lb,s21]
theorem rE64y60p1 {P:ℤ} (hp:64≤P):EvenRules53 P ⟨37235456310,29995201001,-27622395265,13415769279,9582693234,-3194230371,-13096344322,1001,3194230372,0,0,960,2120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,t,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,az,ar,t,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,az,ar,t,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with s0|s0
  ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
   ·linarith only[lev,B,h.bi,h.so,A,un,ue,yn,h.q.hc,hg,hw,h.oddLimit,s0,s1]
   ·have s16:1≤e:=by have:=B;omega
    linarith only[lev,B,h.bi,h.so,A,un,ue,yn,h.q.hc,hg,hw,s0,s12,s13]
  ·linarith only[lev,B,h.bi,h.q.he.2,h.so,A,un,uv,ue,yn,h.q.hc,hg,hw,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.1
  have F:=h.q.hs
  have I:=h.so
  have J:=h.oddLimit
  have K:=h.q.hc
  have M:=h.bucket
  have N:=h.bi
  have Q:=h.q.hv.1
  have R:=h.q.hH
  have S:=h.b0
  have U:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
  ·rcases evenDelta53 R hb0 with s1|s1|s1
   ·linarith only[lev,B,S,Q,h.q.ha,I,A,un,yn,K,hg,high.eq,lm,la,s1]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[lev,B,N,un,uv,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s2,s3]
     ·rcases splitGap53 h.q.hp (by decide) (22) with s4|s4
      ·linarith only[lev,B,N,un,ay,cm,ie,high.eq,high.w5,lm,s0,s1,s2,s31,s4]
      ·linarith only[lev,B,N,un,ay,cm,ie,high.eq,high.w2,high.w5,lm,s0,s1,s2,s31,s4]
    ·linarith only[lev,B,D,F,I,un,yn,high.w2,high.w5,lm,la,J,s0,s2,s21]
    ·linarith only[lev,B,D,F,I,un,yn,high.w2,high.w5,lm,la,s0,s1,s2,s21]
    ·linarith only[lev,B,D,F,I,un,yn,K,cm,high.w2,high.w5,lm,la,s0,s21]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,B,N,D,I,un,yn,cm,high.w2,high.w5,lm,la,s0,s1,s2]
    ·linarith only[lev,B,D,F,I,un,yn,high.w2,high.w5,lm,la,J,s0,s2,s21]
    ·linarith only[lev,B,S,h.q.ha,I,un,yn,high.eq,high.w2,high.w5,lm,la,s0,s2,s21]
    ·linarith only[lev,B,D,F,I,un,yn,K,cm,high.w2,high.w5,lm,la,s0,s21]
  ·rcases evenDelta53 R hb0 with s1|s1|s1
   ·linarith only[lev,B,S,Q,F,I,A,un,yn,K,hg,high.eq,lm,la,s1]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,B,N,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s01,s02,s1,s2]
    ·linarith only[lev,B,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s01,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,s1,s2,s21]
    ·linarith only[lev,B,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s01,s21]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,B,N,D,I,A,un,yn,cm,high.w2,high.w5,la,s01,s1,s2]
    ·linarith only[lev,B,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s01,s2,s21]
    ·linarith only[lev,B,S,I,A,un,yn,high.eq,high.w2,high.w5,lm,la,s01,s2,s21]
    ·linarith only[lev,B,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s01,s21]
  ·rcases evenDelta53 R hb0 with s1|s1|s1
   ·linarith only[lev,B,S,Q,F,I,A,un,yn,K,hg,high.eq,lm,la,s1]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases U with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,B,N,D,A,un,ay,cm,high.eq,high.w2,high.w5,s01,s1,s2,s3]
     ·have s36:1≤e:=by have:=B;omega
      linarith only[lev,B,N,I,A,un,ay,cm,high.eq,high.w2,high.w5,s1,s2,s31,s36]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,s1,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s21]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,B,N,D,I,A,un,yn,cm,high.w2,high.w5,lm,la,s1,s2]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s2,s21]
    ·linarith only[lev,B,S,I,A,un,yn,high.eq,high.w2,high.w5,lm,la,s01,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s21]
  ·rcases evenDelta53 R hb0 with s1|s1|s1
   ·linarith only[lev,B,S,Q,F,I,A,un,yn,K,hg,high.eq,lm,la,s1]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases U with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 e 0 with s4|s4
      ·rcases splitGap53 h.q.hp (by decide) (22) with s5|s5
       ·linarith only[lev,B,N,A,un,ay,cm,ie,high.eq,high.w5,lm,s1,s2,s3,s5]
       ·linarith only[lev,B,N,A,un,ay,cm,ie,high.eq,high.w2,high.w5,lm,s1,s2,s3,s5]
      ·linarith only[lev,B,N,I,A,un,ay,cm,high.w2,high.w5,la,s1,s2,s3,s4]
     ·have s36:1≤e:=by have:=B;omega
      linarith only[lev,B,N,I,A,un,ay,cm,high.eq,high.w2,high.w5,s1,s2,s31,s36]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,s1,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s21]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,B,N,D,I,A,un,yn,cm,high.w2,high.w5,lm,la,s1,s2]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s2,s21]
    ·linarith only[lev,B,D,I,A,un,yn,high.eq,high.w2,high.w5,lm,la,s01,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s21]
  ·rcases evenDelta53 R hb0 with s1|s1|s1
   ·linarith only[lev,B,S,Q,F,I,A,un,yn,K,hg,high.eq,lm,la,s1]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases U with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases splitGap53 h.q.hp (by decide) (22) with s4|s4
      ·linarith only[lev,B,N,A,un,ay,cm,ie,high.eq,high.w5,lm,s1,s2,s3,s4]
      ·linarith only[lev,B,N,A,un,ay,cm,ie,high.eq,high.w2,high.w5,lm,s1,s2,s3,s4]
     ·have s36:1≤e:=by have:=B;omega
      linarith only[lev,B,N,I,A,un,ay,cm,high.eq,high.w2,high.w5,s1,s2,s31,s36]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,s1,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s21]
   ·rcases M hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,B,N,D,I,A,un,yn,cm,high.w2,high.w5,lm,la,s1,s2]
    ·linarith only[lev,B,D,F,I,A,un,yn,high.w2,high.w5,lm,la,J,s2,s21]
    ·linarith only[lev,B,D,I,A,un,yn,high.eq,high.w2,high.w5,lm,la,s01,s2,s21]
    ·linarith only[lev,B,D,F,I,A,un,yn,K,cm,high.w2,high.w5,lm,la,s21]
theorem rE64y60p2 {P:ℤ} (hp:64≤P):EvenRules53 P ⟨13178993633,9279409746,-23098862985,6264242074,5285194778,-1845690659,-6709631641,193488184,1701811832,0,38243561,960,118381417,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[lev,h.bi,h.q.hr,D,h.so,B,A,un,yn,h.q.hc,ezr,kz,t]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.hr,D,h.so,B,A,un,yn,h.q.hc,rb,erz,t]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.hr,D,h.so,B,A,un,yn,h.q.hc,rb,erz,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hv.2
  have F:=h.q.he.2
  have I:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with s0|s0
  ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
   ·linarith only[lev,D,F,re,h.so,B,A,un,yn,I,rb,hg,hw,s0,s1]
   ·have s16:1≤e:=by have:=h.q.hi;omega
    linarith only[lev,h.b0,D,re,h.so,B,A,un,yn,I,hg,hw,s0,s12,s13]
  ·rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
   ·linarith only[lev,h.q.hi,h.bi,F,h.so,B,A,un,uv,yn,I,hg,hw,s0,s1]
   ·linarith only[lev,h.bi,D,h.q.ha,F,h.so,B,A,un,uv,yn,I,h.pay.floor,hg,hw,s1]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hv.2
  have F:=h.so
  have I:=h.q.hc
  have J:=h.q.he.2
  have K:=h.bi
  have M:=h.pay.floor
  have N:=h.bucket
  have Q:=h.q.hi
  have R:=h.b0
  have S:=h.vCases
  have U:=h.q.hH
  have V:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases h.mains60 high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
  ·rcases evenDelta53 U hb0 with s1|s1|s1
   ·linarith only[lev,R,D,F,B,un,yn,ay,I,hg,high.eq,high.w2,la,s0,s01,s1]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[lev,Q,K,D,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s01,s1,s2,s3]
     ·rcases splitGap53 V (by decide) (22) with s4|s4
      ·rcases step53 e 0 with s5|s5
       ·linarith only[lev,K,un,ay,cm,M,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s5]
       ·rcases splitGap53 V (by decide) (21) with s6|s6
        ·linarith only[lev,K,D,un,ay,cm,M,ie,high.eq,high.w5,lm,s01,s1,s2,s31,s6]
        ·linarith only[lev,K,D,un,ay,cm,M,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s6]
      ·linarith only[lev,K,D,un,ay,cm,M,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s4]
    ·linarith only[lev,K,D,J,F,B,un,ay,I,high.w2,high.w5,la,s0,s01,s2,s21]
    ·linarith only[lev,K,D,J,F,B,un,ay,high.w2,high.w5,la,s0,s01,s1,s2,s21]
    ·linarith only[lev,K,D,J,F,B,un,ay,I,cm,high.w2,high.w5,la,s0,s01,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,Q,K,D,J,F,un,ay,cm,M,high.eq,high.w2,high.w5,s01,s1,s2]
    ·linarith only[lev,K,D,J,F,B,un,ay,I,hg,high.w2,high.w5,la,s0,s01,s21]
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·linarith only[lev,K,D,J,F,B,un,ay,high.eq,high.w2,high.w5,s0,s01,s2,s21,s3]
     ·linarith only[lev,D,F,B,un,ay,ie,high.eq,high.w2,high.w5,lm,la,s0,s2,s21,s31]
    ·linarith only[lev,K,D,J,F,B,un,ay,I,cm,high.w2,high.w5,la,s0,s01,s21]
  ·rcases evenDelta53 U hb0 with s1|s1|s1
   ·rcases step53 i 0 with s2|s2
    ·rcases splitGap53 V (by decide) (25) with s3|s3
     ·linarith only[lev,R,D,J,F,B,A,un,yn,ay,I,hg,high.eq,la,s1,s3]
     ·rcases step53 k (39) with s4|s4
      ·linarith only[lev,R,D,F,B,A,un,yn,I,hg,ie,high.eq,high.w2,la,s1,s3,s4]
      ·rcases splitGap53 V (by decide) (26) with s5|s5
       ·rcases step53 k (40) with s6|s6
        ·linarith only[lev,R,D,F,B,A,un,yn,I,hg,ie,high.eq,la,s1,s2,s3,s6]
        ·linarith only[lev,Q,R,D,J,F,B,A,un,ay,I,hg,high.eq,la,s1,s5,s6]
       ·linarith only[lev,Q,R,D,F,B,A,un,yn,ay,I,M,hg,high.eq,la,s1,s5]
    ·linarith only[lev,R,D,J,F,B,A,un,yn,ay,I,hg,high.eq,la,s1,s2]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,Q,K,A,un,yn,cm,high.eq,high.w2,lm,s01,s02,s03,s1,s2,s3]
     ·have s36:1≤e:=by have:=Q;omega
      linarith only[lev,K,A,un,ay,cm,ie,high.eq,high.w2,s01,s02,s03,s1,s2,s3,s36]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,hg,high.eq,high.w2,la,s02,s03,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,high.eq,high.w2,la,s02,s03,s1,s2,s21]
    ·linarith only[lev,D,F,B,A,un,ay,I,cm,high.eq,high.w2,la,s02,s03,s1,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,K,F,B,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s02,s03,s1,s2]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,high.eq,high.w2,la,s02,s03,s2,s21]
    ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,K,F,B,A,un,yn,ay,ie,high.eq,high.w2,la,s02,s2,s21,s3]
     ·have s36:1≤e:=by have:=Q;omega
      linarith only[lev,Q,J,F,B,A,un,ay,high.eq,high.w2,la,s02,s2,s21,s31,s33]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,cm,high.eq,high.w2,la,s02,s03,s21]
  ·rcases evenDelta53 U hb0 with s1|s1|s1
   ·linarith only[lev,R,D,F,B,A,un,yn,ay,I,M,hg,high.eq,la,s02,s1]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases step53 i 0 with s4|s4
      ·linarith only[lev,K,A,un,yn,ay,cm,high.eq,high.w5,lm,s01,s03,s1,s2,s3,s4]
      ·linarith only[lev,K,J,A,un,yn,cm,high.w2,high.w5,lm,s01,s03,s1,s2,s3,s4]
     ·have s36:1≤e:=by have:=Q;omega
      linarith only[lev,K,D,J,A,un,ay,cm,high.eq,high.w2,high.w5,s03,s1,s2,s3,s31]
    ·linarith only[lev,K,D,J,F,B,A,un,ay,I,M,hg,high.w2,high.w5,la,s21]
    ·linarith only[lev,K,D,J,F,B,A,un,ay,M,high.w2,high.w5,la,s1,s2,s21]
    ·linarith only[lev,K,D,J,F,B,A,un,ay,I,M,high.w2,high.w5,la,s1,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,Q,K,D,J,F,A,un,ay,cm,M,high.eq,high.w2,high.w5,s1,s2]
    ·linarith only[lev,K,D,J,F,B,A,un,ay,I,M,high.w2,high.w5,la,s2,s21]
    ·rcases S with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,J,F,B,A,un,yn,high.eq,high.w2,high.w5,lm,la,s01,s2,s21,s3]
     ·have s36:1≤e:=by have:=Q;omega
      linarith only[lev,Q,J,F,B,A,un,ay,high.eq,high.w2,high.w5,la,s2,s21,s31,s33]
    ·linarith only[lev,K,D,J,F,B,A,un,ay,I,cm,M,high.w2,high.w5,la,s21]
  ·rcases evenDelta53 U hb0 with s1|s1|s1
   ·linarith only[lev,R,D,F,B,A,un,yn,I,hg,high.eq,high.w2,la,s01,s02,s1]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,Q,K,F,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s02,s03,s1,s2]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,high.w2,high.w5,la,s02,s03,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,high.w2,high.w5,la,s02,s03,s1,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,cm,high.w2,high.w5,la,s02,s03,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,K,D,F,B,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s03,s1,s2]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,high.w2,high.w5,la,s02,s03,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,ie,high.eq,high.w2,lm,s01,s02,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,cm,high.w2,high.w5,la,s02,s03,s21]
  ·rcases evenDelta53 U hb0 with s1|s1|s1
   ·linarith only[lev,R,D,F,B,A,un,yn,I,hg,high.eq,high.w2,la,s01,s02,s1]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,Q,K,F,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s02,s03,s1,s2]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,high.w2,high.w5,la,s02,s03,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,high.w2,high.w5,la,s02,s03,s1,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,cm,high.w2,high.w5,la,s02,s03,s21]
   ·rcases N hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·linarith only[lev,K,D,F,B,A,un,ay,cm,ie,high.eq,high.w2,high.w5,s03,s1,s2]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,high.w2,high.w5,la,s02,s03,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,ie,high.eq,high.w2,lm,s01,s02,s2,s21]
    ·linarith only[lev,K,D,F,B,A,un,ay,I,cm,high.w2,high.w5,la,s02,s03,s21]
