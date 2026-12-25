import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
section
theorem siteE128x0x60 {P:ℤ} (hp:128≤P):EvenRules53 P ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.bi
  have F:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
   ·rcases step53 e 0 with s1|s1
    ·rcases step53 w (0) with s2|s2
     ·linarith only[lev,D,re,F,A,un,yn,B,t,s0,s1,s2]
     ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
      ·linarith only[lev,D,h.q.hv.1,F,A,un,yn,B,ez,t,s1,s2,s3]
      ·linarith only[lev,D,F,A,un,yn,ay,B,ez,erz,az,s0,s1,s3]
    ·linarith only[lev,D,h.q.hv.1,F,A,un,yn,ay,B,ez,erz,az,t,s1]
   ·obtain ⟨s06,s07,s08,_⟩:=hz.hv s0
    linarith only[lev,D,re,F,A,un,yn,B,ez,erz,s03,s06,s07]
  ·linarith only[lev,D,h.q.hK,h.q.he.2,re,F,A,un,yn,B,ez,erz,t]
  ·linarith only[lev,D,h.q.hK,h.q.he.2,re,F,A,un,yn,B,ez,erz,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with s0|s0
  ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
   ·linarith only[lev,I,B,D,re,J,A,un,yn,F,hg,hw,s0,s1]
   ·have s16:1≤e:=by have:=h.q.hi;omega
    linarith only[lev,I,B,D,re,J,A,un,yn,F,hg,hw,s0,s13]
  ·rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
   ·linarith only[lev,I,B,D,J,A,un,uv,yn,F,hg,hw,s0,s1]
   ·rcases step53 k (3) with s2|s2
    ·linarith only[lev,I,B,D,re,J,A,un,yn,F,hg,hw,s1,s2]
    ·linarith only[lev,I,B,D,J,A,un,uv,yn,F,hg,hw,s1,s2]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.bi
  have I:=h.q.hc
  have J:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases evenDelta53 h.q.hH hb0 with s0|s0|s0
  ·linarith only[lev,F,h.q.hv.1,B,D,J,A,un,ay,I,hg,high.eq,lm,la,s0]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
     ·linarith only[lev,F,B,D,A,un,ay,cm,high.eq,high.w5,lm,s0,s1,s2,s3]
     ·linarith only[lev,F,B,D,A,un,ya,cm,high.w2,high.w5,lm,s0,s1,s2,s3]
    ·have s26:1≤e:=by have:=h.q.hi;omega
     linarith only[lev,F,B,D,A,un,ay,cm,high.eq,high.w2,high.w5,s0,s1,s2,s21]
   ·linarith only[lev,F,B,D,J,A,un,ay,I,hg,high.w2,high.w5,lm,la,s11]
   ·linarith only[lev,F,B,D,J,A,un,ay,high.w2,high.w5,lm,la,s0,s1,s11]
   ·linarith only[lev,F,B,D,J,A,un,ay,I,cm,high.w2,high.w5,lm,la,s11]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·linarith only[lev,F,B,D,J,A,un,ay,cm,high.eq,high.w2,high.w5,la,s0,s1]
   ·linarith only[lev,F,B,D,J,A,un,ay,I,high.w2,high.w5,lm,la,s1,s11]
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·linarith only[lev,F,B,D,J,A,un,ay,high.eq,high.w5,lm,la,s1,s11,s2]
    ·have s26:1≤e:=by have:=h.q.hi;omega
     linarith only[lev,F,B,D,A,un,ay,high.w2,high.w5,lm,la,s1,s11,s21,s23]
   ·linarith only[lev,F,B,D,J,A,un,ay,I,cm,high.w2,high.w5,lm,la,s11]
theorem siteE128x1x60 {P:ℤ} (hp:128≤P):EvenRules53 P ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,t,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,az,ar,t,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,az,ar,t,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with s0|s0
  ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
   ·linarith only[lev,F,h.bi,D,h.so,A,un,ue,h.q.hc,hg,hw,B,s0,s1]
   ·have s16:1≤e:=by have:=F;omega
    linarith only[lev,F,h.bi,D,h.so,A,un,ue,ya,h.q.hc,hg,hw,B,s0,s11]
  ·linarith only[lev,F,h.bi,D,h.so,A,un,uv,ue,h.q.hc,hg,hw,B,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.oddLimit
  have F:=h.q.he.1
  have I:=h.so
  have J:=h.q.hs
  have K:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases evenDelta53 h.q.hH hb0 with s0|s0|s0
  ·linarith only[lev,B,h.b0,h.q.hv.1,h.q.he.2,I,A,un,ya,h.q.hc,hg,high.eq,lm,la,s0]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·linarith only[lev,B,K,I,A,un,ya,cm,ie,high.eq,high.w5,lm,s0,s1,s2]
    ·have s26:1≤e:=by have:=B;omega
     linarith only[lev,B,K,I,A,un,ya,cm,high.eq,high.w2,high.w5,s0,s1,s21,s26]
   ·linarith only[lev,B,F,J,I,A,un,ya,high.w2,high.w5,lm,la,D,s1,s11]
   ·linarith only[lev,B,F,J,I,A,un,ya,high.w2,high.w5,lm,la,s0,s1,s11]
   ·linarith only[lev,B,F,J,I,A,un,ya,cm,high.w2,high.w5,lm,la,D,s11]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·linarith only[lev,B,K,I,A,un,uv,ya,cm,ie,high.w2,high.w5,lm,s0,s1]
   ·linarith only[lev,B,F,J,I,A,un,ya,high.w2,high.w5,lm,la,D,s1,s11]
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·linarith only[lev,B,K,I,A,un,ya,high.eq,high.w2,high.w5,lm,la,s1,s11,s2]
    ·have s26:1≤e:=by have:=B;omega
     linarith only[lev,B,K,I,A,un,ya,high.w2,high.w5,lm,la,s1,s11,s23,s26]
   ·linarith only[lev,B,F,J,I,A,un,ya,cm,high.w2,high.w5,lm,la,D,s11]
end
section
theorem siteA64x0x60:Rules53 .a 64 ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hL
  have F:=h.bi
  have I:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,F,re,h.so,A,un,B,h.cz,ezr,erz,kz,t,l,y]
  ·linarith only[lev,F,re,h.so,A,un,B,ez,ezr,erz,kz,t,l,qz,y]
  ·linarith only[lev,F,h.q.hv.2,h.q.hr,h.q.he.1,A,un,yn,B,h.cz,D,ezr,erz,t,y,h.oddLimit]
  ·linarith only[lev,I,F,A,un,B,D,ez,ezr,erz,kz,kwz,t,qz,y]
  ·linarith only[lev,F,h.q.hv.2,A,un,uv,yn,B,h.cz,D,ezr,erz,kz,t,y,h.oddLimit]
  ·linarith only[lev,I,F,h.so,A,ut,uv,B,h.cz,D,ez,kz,kwz,t,y]
  ·linarith only[lev,I,F,A,un,B,D,ez,ezr,erz,kz,kwz,t,qz,y]
  ·linarith only[lev,I,F,h.so,A,uv,B,h.cz,D,ez,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.q.hv.2
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,J,I,h.q.hK,B,K,A,un,uv,h.q.hc,cm,M,D,her,y,s0]
   ·linarith only[lev,F,J,h.q.ha,B,K,A,un,uv,ue,h.q.hc,cm,M,D,her,y,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,F,J,B,K,A,un,uv,ue,cm,M,D,her,t,y,s0]
   ·linarith only[lev,F,J,I,h.q.ha,B,K,A,uv,h.q.hc,cm,M,D,her,t,y,s0]
  ·linarith only[lev,F,J,B,re,K,A,un,uv,cm,M,D,gr,her,t,y]
  ·linarith only[lev,F,J,I,B,K,A,uv,ue,cm,M,D,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hi
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=K;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,Q,B,I,A,un,uv,N,J,hg,hs,rv,t,l,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,D,Q,B,re,I,A,uv,N,cm,J,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,D,B,I,A,un,uv,N,J,hg,hk,rv,lmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·linarith only[lev,F,B,re,I,A,ut,ue,cm,J,hk,l,y,g,s0,s1]
     ·rcases step53 i 0 with s2|s2
      ·linarith only[lev,F,B,re,I,A,ut,cm,J,hk,l,y,g,s0,s1,s2]
      ·linarith only[lev,F,B,re,I,A,ut,cm,J,hk,l,y,g,s0,s1,s2]
    ·have s06:1≤e:=by have:=K;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only[lev,K,F,B,I,A,ut,cm,J,hk,rv,l,y,g,s07,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·linarith only[lev,K,F,B,I,A,un,uv,cm,J,hk,l,y,g,s1,s3]
       ·linarith only[lev,F,D,B,I,A,uv,cm,J,hs,rv,l,y,g,s1,s3]
      ·linarith only[lev,K,F,D,B,I,A,uv,ya,cm,J,hk,l,y,g,s01,s1,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,D,Q,B,I,A,uv,N,cm,J,hs,rv,hL,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,F,D,B,I,A,un,uv,cm,J,hk,rv,lmu,g,y,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,g,y,s1,s11,s2]
     ·linarith only[lev,F,D,B,I,A,uv,ue,J,hk,rv,hL,g,y,s1,s11,s21]
     ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
      ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
       ·linarith only[lev,F,B,re,I,A,ut,uv,ue,J,hk,y,s1,s11,s2,s21,s4]
       ·have s46:1≤e:=by have:=K;omega
        have s47:=hv s4
        linarith only[lev,K,F,B,I,A,ut,J,hk,rv,y,s1,s11,s2,s21,s3,s47]
      ·linarith only[lev,K,F,B,I,A,un,uv,J,hk,rv,y,s1,s11,s2,s21,s3]
     ·linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,hL,y,s1,s11,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.cz
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.ha
  have N:=h.q.hi
  have Q:=h.q.hp
  have R:=h.so
  have S:=h.b0
  have U:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,S,D,M,B,A,uv,I,F,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,S,D,M,B,A,uv,I,F,J,hg,high.eq,hw,high.w2,la,y,t]
   ·linarith only[lev,S,D,M,B,A,uv,I,F,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,D,M,B,re,A,uv,I,F,J,hg,high.eq,hw,high.w2,la,y,t]
   ·linarith only[lev,D,B,re,R,A,uv,I,cm,F,J,high.eq,hw,high.w2,la,y,h.limit]
   ·rcases splitGap53 Q (by decide) (22) with s0|s0
    ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases splitGap53 Q (by decide) (21) with s3|s3
       ·linarith only[lev,S,D,B,A,ut,av,I,F,J,hg,high.eq,la,y,t,s1,s3]
       ·linarith only[lev,S,B,R,A,ut,uv,I,cm,F,J,high.eq,la,y,t,s1,s3]
      ·linarith only[lev,S,D,B,R,A,ut,ya,I,F,J,hg,high.eq,la,y,t,s1,s2]
     ·have s16:1≤e:=by have:=N;omega
      linarith only[lev,S,D,B,A,uv,I,F,J,hg,high.eq,la,y,t,s0,s11,s13]
    ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,D,B,R,A,uv,I,cm,F,J,high.eq,lm,la,y,t,s0,s1]
     ·have s16:1≤e:=by have:=N;omega
      linarith only[lev,N,K,D,R,A,uv,cm,F,J,high.eq,la,g,y,t,s0,s11]
   ·rcases U with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 Q (by decide) (20) with s1|s1
     ·linarith only[lev,K,D,M,B,A,ut,cm,F,high.w2,high.w5,lm,g,y,t,l,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 i 0 with s3|s3
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·linarith only[lev,K,D,A,ut,cm,F,high.w2,high.w5,la,g,y,t,l,s0,s4,s5]
         ·linarith only[lev,N,K,A,ut,cm,F,high.eq,lm,g,y,t,l,s0,s1,s4,s5]
        ·linarith only[lev,K,B,A,ut,cm,F,high.eq,high.w5,lm,g,y,t,l,s0,s3,s4]
       ·linarith only[lev,K,A,ut,ay,cm,F,ie,high.eq,lm,g,y,t,l,s0,s1,s2,s3]
      ·rcases splitGap53 Q (by decide) (21) with s3|s3
       ·linarith only[lev,K,D,B,A,ut,ya,cm,F,high.eq,high.w5,lm,y,t,l,s0,s2,s3]
       ·linarith only[lev,K,D,B,A,ut,cm,F,high.w2,high.w5,g,y,t,l,s0,s3]
    ·have s06:1≤e:=by have:=N;omega
     rcases splitGap53 Q (by decide) (21) with s1|s1
     ·linarith only[lev,K,D,B,A,ut,cm,F,high.eq,high.w2,g,y,t,l,s0,s01,s1]
     ·linarith only[lev,N,K,B,A,un,uv,cm,F,high.eq,high.w2,g,y,t,l,s01,s1]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,K,D,B,A,ut,uv,av,cm,F,J,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,K,D,M,B,A,uv,I,cm,F,J,high.eq,high.w2,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,D,B,R,A,uv,ue,I,F,J,hg,high.eq,hw,high.w2,la,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,D,B,R,A,uv,ue,I,F,J,high.eq,hw,high.w2,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,B,re,R,A,uv,I,F,J,hg,high.eq,hw,high.w2,la,cg,y]
theorem siteA64x1x60:Rules53 .a 64 ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  have N:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only[lev,F,J,K,A,ue,yn,D,M,ezr,erz,kwz,l,y,B]
  ·linarith only[lev,F,J,K,A,ue,yn,D,cm,ezr,erz,kz,l,qz,y,B]
  ·linarith only[lev,F,J,h.q.he.1,A,uv,ur,yn,D,M,I,ezr,erz,t,y,B]
  ·linarith only[lev,F,J,K,A,ue,yn,D,I,ezr,erz,kz,t,qz,y,B]
  ·linarith only[lev,F,J,h.q.he.1,K,A,uv,ur,yn,D,M,I,erz,t,y,B]
  ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with s1|s1
    ·linarith only[lev,N,K,A,ut,uk,D,M,I,ez,kz,kwz,t,y,B,s1]
    ·linarith only[lev,F,J,K,A,ut,uv,D,M,I,kz,t,y,B,s0,s1]
   ·obtain ⟨s06,s07,s08,_⟩:=hz.hv s0
    linarith only[lev,F,J,K,A,ya,D,M,I,ezr,kz,kwz,t,y,B,s01,s06]
  ·linarith only[lev,F,J,N,A,ue,D,I,ez,erz,kz,t,qz,y,B]
  ·linarith only[lev,F,N,K,A,uv,D,M,I,ez,ezr,kz,kwz,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[lev,D,h.bi,h.q.hK,I,N,A,un,uv,M,cm,J,F,her,y,B,s0]
   ·linarith only[lev,D,Q,h.q.ha,N,A,un,uv,ya,M,cm,J,F,her,t,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,Q,I,N,A,un,uv,M,cm,J,F,her,t,y,B,s0]
   ·linarith only[lev,D,Q,K,h.q.ha,N,A,uv,ya,M,cm,J,F,her,j,y,B,s0]
  ·rcases hf with s0|s0
   ·linarith only[lev,D,Q,I,N,A,un,uv,cm,J,F,her,t,l,y,B,s0]
   ·linarith only[lev,D,Q,K,h.q.ha,N,A,uv,ya,cm,J,ef,her,t,l,y,B,s0]
  ·linarith only[lev,D,h.bi,K,I,A,uv,cm,J,F,hw,ef,gr,her,t,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,Q,D,J,A,uv,ue,ya,N,K,hg,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,F,I,D,J,A,uv,ue,N,K,hg,hk,rv,lmu,t,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,Q,D,J,A,uv,ue,ya,N,K,hg,hs,rv,t,l,y,s0]
    ·linarith only[lev,F,I,D,J,A,uv,ue,N,K,hg,hk,rv,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,Q,D,J,A,uv,ue,ya,N,cm,K,hs,rv,lmu,t,y,s0]
    ·linarith only[lev,I,h.q.hv.2,D,J,A,un,uv,N,K,hg,hk,rv,lmu,t,y,B,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,I,re,J,A,ue,cm,K,hk,rv,hL,l,y,g,B,s0]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,K,hk,rv,l,y,g,B,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[lev,F,I,Q,D,J,A,uv,ue,ya,N,K,hs,rv,hL,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[lev,F,I,D,J,A,un,uv,cm,K,hk,rv,lmu,g,y,B,s0,s1]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[lev,F,I,D,J,A,uv,ue,cm,K,hk,rv,g,y,B,s0,s1,s2]
     ·linarith only[lev,F,I,D,J,A,uv,ue,K,hk,rv,hL,g,y,B,s0,s1,s21]
     ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
      ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
       ·linarith only[lev,I,D,re,J,A,un,ue,K,hk,y,B,s0,s1,s11,s2,s21,s4]
       ·have s46:1≤e:=by have:=F;omega
        have s47:=hv s4
        linarith only[lev,F,I,D,J,A,ue,ya,K,hk,rv,y,B,s1,s11,s2,s21,s41,s47]
      ·linarith only[lev,F,I,D,J,A,uv,ue,K,hk,rv,y,B,s1,s11,s2,s21,s3]
     ·linarith only[lev,F,I,D,J,A,uv,ue,cm,K,hk,rv,hL,y,B,s0,s1,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.cz
  have I:=h.q.hL
  have J:=h.q.hc
  have K:=h.b0
  have M:=h.oddLimit
  have N:=h.so
  have Q:=h.bi
  have R:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,D,K,B,A,uv,ue,ya,J,F,hg,high.eq,high.w2,lm,la,y,t,l]
   ·linarith only[lev,D,K,B,N,A,ut,uv,ya,J,F,I,hg,high.eq,lm,la,y,t]
   ·linarith only[lev,D,K,B,N,A,ut,uv,ya,J,F,hg,high.eq,lm,la,y,t,l]
   ·linarith only[lev,D,K,B,A,uv,ue,ya,J,F,I,hg,high.eq,high.w2,lm,la,y,M]
   ·linarith only[lev,D,K,B,A,uv,ue,ya,J,cm,F,high.eq,high.w2,lm,la,y,l,M]
   ·rcases splitGap53 R (by decide) (22) with s0|s0
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases splitGap53 R (by decide) (21) with s3|s3
       ·linarith only[lev,K,h.q.hv.1,h.q.ha,B,N,A,ut,ya,J,F,I,hg,high.eq,la,y,t,s3]
       ·linarith only[lev,D,K,N,A,ut,ya,J,F,I,hg,high.eq,la,y,t,s1,s2,s3]
      ·linarith only[lev,K,h.q.hv.1,B,N,A,ut,ya,J,F,I,hg,high.eq,lm,la,y,t,s2]
     ·have s16:1≤e:=by have:=D;omega
      linarith only[lev,K,B,N,A,ut,ya,J,F,I,hg,high.eq,lm,la,y,t,s11,s13]
    ·linarith only[lev,D,K,N,A,ut,uv,ya,J,cm,F,I,high.eq,high.w2,lm,la,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 R (by decide) (20) with s1|s1
     ·linarith only[lev,D,Q,h.q.ha,B,A,av,ya,cm,F,high.w2,high.w5,lm,g,y,t,l,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 i 0 with s3|s3
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·rcases splitGap53 R (by decide) (21) with s6|s6
          ·linarith only[lev,D,Q,h.q.ha,A,ut,ya,cm,F,high.w2,high.w5,lm,g,y,t,l,s5,s6]
          ·linarith only[lev,D,Q,A,ut,ya,cm,F,high.w2,high.w5,lm,g,y,t,l,s2,s5,s6]
         ·linarith only[lev,D,Q,A,ut,cm,F,high.eq,lm,g,y,t,l,s0,s1,s2,s4,s5]
        ·linarith only[lev,D,Q,B,A,ut,cm,F,high.eq,high.w5,lm,g,y,t,l,s0,s2,s4]
       ·linarith only[lev,Q,B,A,ut,ya,cm,F,high.w2,high.w5,lm,g,y,t,l,s1,s2,s3]
      ·linarith only[lev,D,Q,B,A,ut,ya,cm,F,high.eq,high.w5,lm,g,y,t,l,s0,s2]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,Q,B,A,ut,ya,cm,F,high.w2,high.w5,lm,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,K,B,A,ut,uv,ya,cm,F,I,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,D,K,B,A,uv,av,ya,J,cm,F,I,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[lev,D,K,B,N,A,uv,ue,F,I,high.eq,hw,high.w2,la,g,cg,y,M]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[lev,D,K,B,N,A,uv,ue,F,I,high.eq,high.w2,lm,la,g,cg,y,M]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[lev,D,K,B,N,A,uv,ue,cm,F,I,high.eq,hw,high.w2,la,cg,y,M]
end
section
theorem siteE64x0x60:EvenRules53 64 ⟨483223508,166051726,-462289094,139969942,103175996,-108719589,-138795598,19867225,33361410,0,0,5000000000,767165,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
   ·rcases step53 e 0 with s1|s1
    ·rcases step53 w (0) with s2|s2
     ·linarith only[lev,F,re,I,A,yn,B,ezr,erz,s0,s1,s2]
     ·linarith only[lev,F,h.q.hv.1,re,I,A,ut,yn,B,ez,t,s1,s2]
    ·linarith only[lev,F,h.q.hv.1,re,I,A,ut,yn,B,ez,erz,t,s1]
   ·obtain ⟨s06,s07,s08,_⟩:=hz.hv s0
    linarith only[lev,F,D,I,A,yn,B,ez,ezr,erz,s02,s03,s07]
  ·linarith only[lev,F,D,re,I,A,ut,yn,ay,B,ez,erz,az,t]
  ·linarith only[lev,F,D,re,I,A,yn,ay,B,ez,ezr,erz,az,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hc
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.so
  have K:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·rcases step53 w (0) with s1|s1
   ·rcases step53 w (-1) with s2|s2
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-1) with s3|s3
     ·linarith only[lev,I,F,B,re,J,A,un,uv,yn,D,hg,s0,s3]
     ·linarith only[lev,K,I,J,A,un,uv,ue,yn,D,hg,ie,s2,s3]
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,I,F,B,re,J,A,ut,yn,D,hg,s0,s1,s3]
     ·have s36:1≤e:=by have:=K;omega
      rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
      ·linarith only[lev,I,F,B,J,A,ut,yn,D,hg,s0,s2,s33,s4]
      ·linarith only[lev,I,F,B,J,A,un,uv,yn,D,hg,s0,s2,s4]
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·rcases step53 w (1) with s3|s3
     ·rcases step53 i 0 with s4|s4
      ·linarith only[lev,I,B,re,J,A,ut,yn,D,hg,s0,s1,s2,s4]
      ·linarith only[lev,I,B,re,J,A,ut,yn,D,hg,s0,s2,s3,s4]
     ·linarith only[lev,I,F,B,re,J,A,ut,yn,D,hg,s0,s2,s3]
    ·have s26:1≤e:=by have:=K;omega
     linarith only[lev,I,F,B,re,J,A,ut,yn,D,hg,s0,s1,s23]
  ·linarith only[lev,K,I,F,B,J,A,un,ue,yn,D,hg,hw,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.bi
  have I:=h.q.hc
  have J:=h.so
  have K:=h.q.hi
  have M:=h.vCases
  have N:=h.q.hH
  have Q:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=N;omega) (2) with s0|s0
  ·rcases splitGap53 Q (by decide) (25) with s1|s1
   ·linarith only[lev,F,h.q.hv.1,B,D,A,ut,yn,ay,I,hg,high.eq,la,s0,s1]
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases M with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·linarith only[lev,F,B,D,J,A,uv,ay,I,high.w2,high.w5,la,s0,s1,s3]
     ·have s36:1≤e:=by have:=K;omega
      rcases splitMultiple53 hb0 (by have:=N;omega) (1) with s4|s4
      ·linarith only[lev,F,B,A,uv,ue,ay,I,high.w2,high.w5,la,h.limit,s1,s31,s4]
      ·linarith only[lev,K,F,B,J,A,uv,ay,cm,ie,high.eq,s1,s2,s31,s4]
    ·linarith only[lev,F,B,D,J,A,uv,ay,I,high.w2,high.w5,la,s0,s1,s21]
    ·linarith only[lev,F,B,D,J,A,uv,ay,I,high.w2,high.w5,la,s0,s1,s21]
    ·linarith only[lev,F,B,D,J,A,uv,ay,I,high.w2,high.w5,la,s0,s1,s21]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases M with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·rcases splitGap53 Q (by decide) (21) with s3|s3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
      ·rcases splitGap53 Q (by decide) (20) with s5|s5
       ·linarith only[lev,F,B,h.q.ha,D,A,ut,yn,cm,high.w2,high.w5,lm,s0,s1,s5]
       ·rcases step53 e 0 with s6|s6
        ·linarith only[lev,F,B,A,ut,yn,cm,ie,high.w2,high.w5,s0,s1,s3,s6]
        ·rcases step53 i 0 with s7|s7
         ·linarith only[lev,F,D,A,ut,yn,cm,high.eq,high.w5,lm,s0,s1,s2,s3,s7]
         ·linarith only[lev,F,A,ut,ay,cm,high.eq,lm,s0,s1,s2,s4,s5,s6,s7]
      ·linarith only[lev,F,B,D,A,ut,ya,I,cm,high.w5,lm,s0,s2,s3,s4]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s4|s4
      ·rcases step53 e 0 with s5|s5
       ·linarith only[lev,F,A,ut,ay,cm,ie,high.eq,high.w2,high.w5,s0,s1,s2,s3,s5]
       ·linarith only[lev,F,A,ut,ay,cm,ie,high.eq,high.w5,s0,s1,s2,s3,s4,s5]
      ·linarith only[lev,F,B,A,ut,ya,cm,ie,high.w2,high.w5,lm,s0,s1,s2,s4]
    ·have s26:1≤e:=by have:=K;omega
     linarith only[lev,F,B,D,A,ut,ay,cm,high.eq,high.w2,high.w5,s0,s1,s2,s21]
   ·linarith only[lev,F,B,D,J,A,uv,ay,I,high.w2,high.w5,lm,la,s0,s11]
   ·rcases splitMultiple53 hb0 (by have:=N;omega) (8) with s2|s2
    ·rcases splitGap53 Q (by decide) (63) with s3|s3
     ·linarith only[lev,F,B,D,A,ut,yn,high.eq,high.w2,high.w5,lm,la,s1,s11,s3]
     ·rcases M with s4|⟨s4,s41,s42,s43,s44,s45⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
       ·rcases step53 e 0 with s6|s6
        ·linarith only[lev,F,J,A,ut,yn,ay,ie,high.eq,high.w2,lm,s11,s2,s3,s6]
        ·linarith only[lev,K,F,J,A,ut,ay,cm,high.eq,s1,s2,s3,s4,s5,s6]
       ·rcases step53 a (2) with s6|s6
        ·rcases step53 i 0 with s7|s7
         ·linarith only[lev,F,D,J,A,ut,ya,high.eq,lm,s11,s2,s3,s4,s5,s7]
         ·linarith only[lev,F,J,A,ut,cm,ie,high.eq,s1,s2,s3,s4,s5,s6,s7]
        ·linarith only[lev,F,B,D,J,A,ut,high.eq,s1,s11,s2,s3,s4,s5,s6]
      ·have s46:1≤e:=by have:=K;omega
       rcases splitMultiple53 hb0 (by have:=N;omega) (7) with s5|s5
       ·linarith only[lev,F,B,D,A,uv,ay,I,high.w2,high.w5,la,s11,s3,s41,s5]
       ·linarith only[lev,K,F,D,A,ut,ay,cm,high.eq,high.w2,s1,s4,s41,s43,s5]
    ·linarith only[lev,F,B,D,J,A,uv,ay,cm,high.w2,high.w5,lm,la,s11,s2]
   ·linarith only[lev,F,B,D,J,A,uv,ay,I,cm,high.w2,high.w5,lm,la,s11]
theorem siteE64x1x60:EvenRules53 64 ⟨1005517523,676406247,-717060416,356120739,240905212,-95763555,-339661358,-22444583,82296805,0,0,5000000000,20,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,t,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,az,ar,t,B]
  ·linarith only[lev,h.q.hi,h.bi,h.q.hs,h.so,A,un,yn,h.q.hc,erz,az,ar,t,B]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·rcases step53 w (0) with s1|s1
   ·linarith only[lev,h.q.hi,h.bi,D,h.so,A,un,ue,h.q.hc,hg,hw,B,s0,s1]
   ·linarith only[lev,h.q.hi,h.bi,h.q.hv.1,D,h.so,A,un,ue,h.q.hc,hg,B,s0,s1]
  ·linarith only[lev,h.q.hi,h.bi,D,h.so,A,un,uv,ue,h.q.hc,hg,hw,B,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.1
  have F:=h.so
  have I:=h.bi
  have J:=h.q.hv.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·rcases splitGap53 h.q.hp (by decide) (25) with s1|s1
   ·linarith only[lev,B,h.b0,J,h.q.he.2,F,A,un,ya,h.q.hc,hg,high.eq,la,s0,s1]
   ·linarith only[lev,B,I,J,D,F,A,un,ya,h.q.hc,hg,high.eq,lm,s0,s1]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·linarith only[lev,B,I,F,A,un,ya,cm,ie,high.eq,high.w5,lm,s0,s1,s2]
    ·have s26:1≤e:=by have:=B;omega
     linarith only[lev,B,I,F,A,un,ya,cm,high.eq,high.w2,high.w5,s0,s1,s21,s26]
   ·linarith only[lev,B,I,D,F,A,un,ya,high.w2,high.w5,lm,la,h.oddLimit,s0,s11]
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (8) with s2|s2
    ·rcases splitGap53 h.q.hp (by decide) (63) with s3|s3
     ·linarith only[lev,B,I,D,F,A,un,ya,high.w2,high.w5,lm,la,s1,s11,s3]
     ·linarith only[lev,B,I,J,F,A,un,ya,high.eq,high.w5,lm,la,s11,s2,s3]
    ·linarith only[lev,B,I,D,F,A,un,ya,cm,high.w2,high.w5,lm,la,s11,s2]
   ·linarith only[lev,B,I,D,F,A,un,ya,cm,high.w2,high.w5,lm,la,h.oddLimit,s11]
