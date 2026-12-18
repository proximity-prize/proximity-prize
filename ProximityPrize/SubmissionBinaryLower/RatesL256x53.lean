import ProximityPrize.SubmissionBinaryLower.Fork53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 18000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rateA256_0x53:Rules53 .a 256 ⟨2072444900,1207394396,-1175234171,452196479,525018434,-977214613,-67952248,0,444775442,425098297,5212434,115089367,-494187375,148258631,30885331,0,24709747⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only [Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
  ·linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,ez,ezr,erz,kwz,t,l,qz,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,re,ut,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.bi,h.pay.pos,ut,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
   ·rcases step53 p (818) with s1|s1
    ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,erz,az,t,y,s0,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.ha,re,h.pay.pole.1,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,s0,s1]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.q.hL,erz,t,qz,y]
  ·linarith only [lev,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.cz,h.q.hL,erz,az,t,y]
  ·rcases splitGap53 h.q.hp (by decide) (31) with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s0]
   ·rcases h.fix with s1|⟨s1,s11,s12⟩
    ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.so,uv,av,uk,h.q.hc,h.cz,h.q.hL,ez,t,y,s0,s1,s11,s12]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ue,h.q.hc,rb,h.q.hL,ezr,kz,kwz,t,qz,y]
  ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,ezr,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only [Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,her,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,her,y,s0]
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,ef,her,lf,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,her,t,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,ef,gr,her,lf,t,l,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1 <;> [have :=hv t;skip] <;> omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only [Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,t,l,y,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,lmu,t,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hk,lmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only [lev,h.q.hi,h.bi,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hk,rv,l,y,g,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.cz,hk,rv,l,y,g,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,hL,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,lmu,g,y,s0,s1]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,h.cz,hk,g,y,s0,s1,s11,s2]
     ·have s26:1≤e:=by have:=h.q.hi;omega
      have s27:=hv s2
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,cm,h.cz,hk,rv,g,y,s1,s11,s27]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.q.hs,h.pay.pos,ut,av,ue,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,y]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,high.eq,lm,la,y,l]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
     ·rcases step53 i 0 with s2|s2
      ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1,s2]
      ·linarith only [lev,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s2]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,high.eq,la,y,t,s0,s1,s2]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s1,s21,s26]
    ·rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
     ·rcases splitGap53 h.q.hp (by decide) (89) with s2|s2
      ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,h.q.hc,cm,h.cz,h.q.hL,high.eq,la,y,t,s0,s02,s1,s2]
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s12]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,high.eq,la,lb,y,t,l,s0]
    ·rcases splitGap53 h.q.hp (by decide) (84) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.pay.floor,h.cz,high.w2,lm,g,y,t,l,s0,s1]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases h.direct hg with s3|⟨s3,s31⟩|s3|s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,high.eq,la,lb,y,t,l,s1,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s1,s3,s31]
       ·linarith only [lev,h.bi,h.q.ha,h.pay.pole.1,av,cm,h.pay.floor,h.cz,high.eq,lm,g,y,t,l,s0,s1,s2,s3]
       ·linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s1,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s1,s3]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,high.w2,lm,g,y,t,l,s0,s1,s2,s21]
    ·linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y7,eq7]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,hw,lm,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,h.q.hL,hw,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.eq,lm,la,cg,y]
theorem rateE256_0x53:EvenRules53 256 ⟨2191124518,1217553964,-1268155243,581904170,472680219,-785753882,-607095174,0,159606258,1780962135,5303061,29069377,150,0,0,0,0⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0 ∨ H≤2*(k-r+w) ∨ 2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,erz,t]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,h.pay.floor,erz,az,t]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,h.pay.floor,erz,az,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,rb,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·rcases step53 e 0 with s1|s1
   ·rcases splitGap53 h.q.hp (by decide) (102) with s2|s2
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,la,s0,s2]
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w5,s0,s2]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,lm,la,s0,s1]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.mid hg with s2|s2|s2|s2
    ·linarith only [lev,h.bi,h.q.hK,h.q.hr,h.q.he.1,h.so,un,h.q.hc,h.pay.floor,high.w2,high.w5,la,lb,s0,s2]
    ·rcases h.direct hg with s3|⟨s3,s31⟩|s3|s3|s3
     ·linarith only [lev,h.bi,h.q.hK,h.q.hr,h.q.he.1,h.so,un,h.q.hc,h.pay.floor,high.w2,high.w5,la,lb,s0,s3]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,un,cm,ie,high.eq,high.w2,high.w5,s0,s1,s2,s3,s31]
     ·linarith only [lev,h.bi,h.q.ha,h.pay.pos,h.pay.pole.1,un,cm,h.pay.floor,ie,high.w2,high.w5,s0,s1,s2,s3]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,un,cm,ie,high.eq,high.w2,high.w5,s0,s1,s2,s3]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,un,cm,h.pay.floor,ie,high.w2,lm,s0,s1,s2,s3]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,un,cm,h.pay.floor,ie,high.eq,high.w2,high.w5,s0,s1,s2]
    ·rcases h.direct hg with s3|⟨s3,s31⟩|s3|s3|s3
     ·linarith only [lev,h.bi,h.q.hK,h.q.hr,h.q.he.1,h.so,un,h.q.hc,h.pay.floor,high.w2,high.w5,la,lb,s0,s3]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,un,cm,h.pay.floor,ie,high.eq,high.w2,high.w5,s0,s1,s2,s31]
     ·linarith only [lev,h.q.hi,h.bi,un,cm,h.pay.floor,ie,high.eq,high.w2,high.w5,lm,s0,s1,s2,s3]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,un,cm,h.pay.floor,ie,high.w2,high.w5,s0,s1,s2,s3]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,un,cm,ie,high.eq,high.w2,high.w5,lm,s0,s1,s2,s3]
   ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w2,high.w5,lm,la,lb,s0,s11]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,high.eq,high.w2,high.w5,lm,la,s1,s11]
   ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,cm,h.pay.floor,high.w2,high.w5,lm,la,lb,s11]
theorem rateE256_1x53:EvenRules53 256 ⟨2171278518,1169804800,-1251064419,591354656,449004926,-748315289,-595026884,75,148607334,0,5300392,0,1461704,0,0,0,0⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0 ∨ H≤2*(k-r+w) ∨ 2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,erz,t]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,h.pay.floor,erz,az,t]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,h.pay.floor,erz,az,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·rcases step53 w (0) with s1|s1
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,h.q.hc,hg,hw,s0,s1]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,hg,s0,s1]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,re,h.q.hs,h.so,un,yn,h.q.hc,h.pay.floor,rb,hg,hw,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·rcases splitGap53 h.q.hp (by decide) (102) with s1|s1
   ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,hg,high.eq,la,s0,s1]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,high.w5,la,s0,s1]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pole.1,un,ay,cm,h.pay.floor,high.eq,high.w2,high.w5,s0,s1]
   ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,un,ay,h.q.hc,h.pay.floor,high.w2,high.w5,lm,la,lb,s0,s11]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,high.eq,high.w2,high.w5,lm,la,s1,s11]
   ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,cm,h.pay.floor,high.w5,lm,la,s0,s11]
theorem rateF256_0x53:Rules53 .f 256 ⟨2066366397,1165609542,-1161832391,403537063,562501103,-966037866,-145111062,0,283426971,1604323418,5277837,42221639,-410602832,150,29363087,0,9771688⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,um,ur,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,ezr,erz,az,t,y]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,ut,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,gr,lf,y,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ie,her,lf,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,gr,her,lf,t,y]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,hg,gr,lf,a1,l,y]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ef,gr,lf,a1,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1 <;> [have :=hv t;skip] <;> omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only [Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,ut,av,uk,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,lmu,t,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,uk,ur,h.q.hc,h.pay.floor,rb,h.cz,hg,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,uk,ur,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,t,l,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,uk,ur,h.q.hc,h.pay.floor,rb,h.cz,hg,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,uk,ur,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,av,uk,h.q.hc,h.pay.floor,h.cz,hg,hk,lmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,uk,ur,h.q.hc,h.pay.floor,rb,h.cz,hs,hL,lmu,g,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,cm,rb,h.cz,hk,rv,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,uk,ur,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,lb,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,lb,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,ur,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,lb,y,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,lb,y,l]
   ·rcases splitGap53 h.q.hp (by decide) (89) with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,s0,s22]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,uv,ur,h.q.hc,h.pay.floor,h.cz,high.eq,high.w2,la,lb,y,t,l,s0]
    ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,uv,ur,h.q.hc,h.pay.floor,h.cz,high.eq,high.w2,la,lb,y,t,l,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,g,y,t,l,s11]
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.pay.pole.1,un,av,cm,h.pay.floor,h.cz,high.eq,high.w2,g,y,t,l,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,g,y,t,l,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,g,y,t,l,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,cm,h.pay.floor,h.cz,ie,high.w2,high.w5,lm,g,y,t,l,s0]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y7,eq7]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,high.w2,lm,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ur,h.pay.floor,h.cz,h.q.hL,hg,high.eq,high.w2,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,uv,ur,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.eq,lm,la,lb,cg,y]
theorem rateF256_1x53:Rules53 .f 256 ⟨2061596278,953111483,-1162471617,404665004,561905513,-966570217,-142659094,0,279292307,0,5238557,173776309,-409903552,150,30921102,0,9616325⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
  ·linarith only [lev,h.bi,h.q.hv.1,re,um,ut,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,az,ar,t,y]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,her,y,x]
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,h.q.hL,hg,her,lf,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,t,y]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,ef,gr,her,lf,a1,l,y]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,lf,a1,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1 <;> [have :=hv t;skip] <;> omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only [Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,t,l,y,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,hk,rv,lmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,cm,h.cz,hk,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,hL,g,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,cm,h.cz,hk,rv,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,l]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,h.q.hL,high.eq,la,g,y,t,s1]
    ·rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s12]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,high.eq,high.w2,la,lb,y,t,l,s0]
    ·rcases splitGap53 h.q.hp (by decide) (84) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.pay.floor,h.cz,high.w2,lm,g,y,t,l,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,un,av,cm,h.pay.floor,h.cz,high.eq,high.w2,g,y,t,l,s0,s1]
    ·linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y7,eq7]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,high.w2,lm,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,high.w2,lm,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.eq,high.w2,lm,la,lb,cg,y]
theorem rateG256_0x53:Rules53 .g 256 ⟨2024247781,895921509,-1126516228,380256410,555619371,-935875481,-238999381,0,50584491,3088256273,5272282,29493566,-299274840,150,28566656,1707256,19987401⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.cz,erz,t,l,x,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,re,ut,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.bi,re,h.pay.pos,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
   ·rcases step53 p (767) with s1|s1
    ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,ut,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s0,s1]
    ·rcases step53 i 0 with s2|s2
     ·rcases step53 p (818) with s3|s3
      ·linarith only [lev,h.bi,h.q.hv.1,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s0,s2,s3]
      ·linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,re,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s3]
     ·linarith only [lev,h.bi,h.q.hv.1,re,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,t,y,s1,s2]
  ·linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y]
  ·linarith only [lev,h.bi,h.q.he.2,re,h.q.hs,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,gr,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ie,ef,her,lf,y,x,s0]
    ·rcases splitGap53 h.q.hp (by decide) (140) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,t,y,x,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,h.q.hc,cm,h.cz,h.q.hL,ie,t,y,x,s0,s1]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,uv,av,uk,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only [z2,y]
    linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,ef,gr,lf,y2,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,uv,av,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,ef,gr,her,lf,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,hw,ef,gr,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1 <;> [have :=hv t;skip] <;> omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only [Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,h.q.hL,hs,rv,hX,lmu,y,g,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,lmu,xmu,t,y,g,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,l,x,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,ie,hs,y,s0]
   ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hs,rv,hL,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,uk,ur,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,hw,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (115) with s0|s0
    ·rcases step53 e 0 with s1|s1
     ·linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,la,y,t,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s1]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
      ·rcases step53 a (2) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1,s3]
       ·rcases splitGap53 h.q.hp (by decide) (116) with s4|s4
        ·linarith only [lev,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s1,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,high.eq,y,t,s3,s4]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1,s2,s4]
        ·rcases splitGap53 h.modT (by decide) (0) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ya,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,y,t,s0,s1,s2,s4,s5]
         ·rcases step53 a (2) with s6|s6
          ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s2,s5,s6]
          ·rcases splitGap53 h.q.hp (by decide) (116) with s7|s7
           ·linarith only [lev,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s2,s5,s6,s7]
           ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,uv,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,la,y,t,s5,s6,s7]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2,s3]
      ·rcases splitGap53 h.q.hp (by decide) (116) with s3|s3
       ·rcases step53 e 0 with s4|s4
        ·linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s22,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,y,t,s0,s4]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,uv,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,high.eq,y,t,s1,s22,s3]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
   ·rcases splitGap53 h.q.hp (by decide) (89) with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s22]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,ur,h.q.hc,h.cz,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y,t,l,s0]
    ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,ur,h.q.hc,h.cz,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y,t,l,s1]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s11]
     ·linarith only [lev,h.bi,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s1]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s1]
     ·rcases splitGap53 h.q.hp (by decide) (85) with s2|s2
      ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,h.cz,h.q.hX,hg,ie,high.w2,lm,y,t,l,s0,s1,s2]
      ·rcases h.fix with s3|⟨s3,s31,s32⟩
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.eq,lm,g,y,t,l,s0,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s1,s32]
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0]
    ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,ur,h.q.hc,h.cz,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y,t,l,s1]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s11]
     ·linarith only [lev,h.bi,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0,s1]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with s3|s3
       ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,h.cz,h.q.hX,hg,ie,high.w2,high.w5,lm,y,t,l,s1,s3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s4|s4
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,h.q.hX,ie,high.eq,high.w5,g,y,t,l,s0,s2,s3,s5]
         ·rcases step53 a (2) with s6|s6
          ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.eq,high.w5,g,y,t,l,s0,s2,s3,s6]
          ·rcases splitGap53 h.q.hp (by decide) (86) with s7|s7
           ·rcases h.vCases with s8|⟨s8,s81,s82,s83,s84,s85⟩
            ·rcases step53 e 0 with s9|s9
             ·linarith only [lev,h.bi,h.q.hv.1,ut,h.q.hc,h.cz,h.q.hX,hg,ie,high.eq,lm,y,t,l,s1,s2,s6,s7,s9]
             ·linarith only [lev,h.bi,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0,s7,s9]
            ·have s86:1≤e:=by have:=h.q.hi;omega
             linarith only [lev,h.bi,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0,s7,s86]
           ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0,s2,s7]
        ·rcases splitGap53 h.q.hp (by decide) (86) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ya,cm,h.cz,h.q.hX,ie,high.w5,lm,g,y,t,l,s0,s2,s4,s5]
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0,s2,s5]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s1,s22]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.direct hg with s0|⟨s0,s01⟩|s0|s0|s0
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y7,eq7,s0]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
     ·rcases h.mid hg with s1|s1|s1|s1
      ·linarith only [lev,h.bi,h.pay.pos,uv,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y7,eq7,s0,s1]
      ·rcases splitGap53 h.q.hp (by decide) (84) with s2|s2
       ·linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0,s2]
       ·rcases h.fix with s3|⟨s3,s31,s32⟩
        ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
         ·linarith only [lev,h.bi,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,g,y7,eq7,s0,s1,s2,s3,s4]
         ·have s46:1≤e:=by have:=h.q.hi;omega
          linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,lm,g,y7,eq7,s0,s1,s4,s45]
        ·linarith only [lev,h.bi,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s0,s32]
      ·linarith only [lev,h.bi,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·linarith only [lev,h.bi,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,cg,y]
theorem rateG256_1x53:Rules53 .g 256 ⟨2024000494,969110858,-1128482048,382725951,555537876,-938263527,-235000582,0,20143670,907417697,5246681,15423141,-303227059,150,31369688,3145869,18701206⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,erz,t,l,x,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,re,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s0]
   ·rcases splitGap53 h.modT (by decide) (28) with s1|s1
    ·linarith only [lev,h.bi,h.q.hv.1,re,ur,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s01,s1]
    ·linarith only [lev,h.bi,h.q.hv.1,re,ur,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s1]
   ·rcases step53 p (818) with s1|s1
    ·rcases step53 i 0 with s2|s2
     ·linarith only [lev,h.bi,h.q.hv.1,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s0,s1,s2]
     ·linarith only [lev,h.bi,h.q.hv.1,re,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s0,s2]
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pole.1,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s1]
  ·linarith only [lev,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.bi,h.q.he.2,re,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.so,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,her,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pole.1,ut,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,gr,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ie,ef,her,lf,y,x,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,her,t,y,x,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,uv,ur,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,ef,gr,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only [z2,y]
    linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,ef,gr,lf,y2,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,uv,av,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,ef,gr,her,lf,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,ef,gr,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1 <;> [have :=hv t;skip] <;> omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only [Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.so,h.pay.pos,uv,uk,ur,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.ha,h.so,h.pay.pos,uv,ur,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.so,h.pay.pos,ur,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.ha,h.so,h.pay.pos,uv,ur,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hK,h.q.hr,h.q.ha,h.so,ur,ue,cm,h.pay.floor,rb,h.cz,h.q.hL,hs,rv,hX,lmu,y,g,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.so,h.pay.pos,ur,ue,cm,h.pay.floor,rb,h.cz,hs,rv,lmu,xmu,t,y,g,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,l,x,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.q.he.2,h.so,h.pay.pos,uv,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,hg,hs,y,s0]
   ·linarith only [lev,h.bi,h.q.ha,h.so,h.pay.pos,uk,ur,ue,h.q.hc,h.pay.floor,rb,h.cz,hs,rv,hL,hX,lmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,uk,ur,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (115) with s0|s0
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases step53 e 0 with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0,s2]
      ·rcases splitGap53 h.q.hp (by decide) (114) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s1,s2,s3]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases step53 e 0 with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0,s1,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s22]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,y,t,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s3]
       ·rcases step53 e 0 with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,ya,cm,h.cz,h.q.hL,high.eq,y,t,x,s0,s1,s2,s3,s4]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s1,s21,s26]
    ·rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
     ·rcases step53 e 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (89) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s2,s3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s3,s4]
      ·rcases splitGap53 h.q.hp (by decide) (89) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.q.hc,cm,h.cz,h.q.hL,high.eq,la,y,t,x,s01,s02,s1,s2,s3]
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s12]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,lm,la,lb,y,t,l,s0]
    ·rcases splitGap53 h.q.hp (by decide) (84) with s1|s1
     ·linarith only [lev,h.bi,h.q.hv.2,h.q.ha,ut,av,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,lm,g,y,t,l,s0,s1]
     ·rcases h.direct hg with s2|⟨s2,s21⟩|s2|s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,lm,la,lb,y,t,l,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s21]
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·linarith only [lev,h.bi,h.q.ha,h.pay.pole.1,av,cm,h.pay.floor,h.cz,h.q.hX,high.eq,lm,g,y,t,l,s0,s1,s2,s3]
       ·have s36:1≤e:=by have:=h.q.hi;omega
        linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,lm,g,y,t,l,s0,s2,s3,s35]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s2]
    ·linarith only [lev,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s12]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mid hg with s0|s0|s0|s0
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s11]
      ·rcases splitGap53 h.q.hp (by decide) (84) with s2|s2
       ·linarith only [lev,h.bi,h.q.hv.2,h.q.ha,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,lm,g,y7,eq7,s0,s2]
       ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
        ·linarith only [lev,h.bi,h.q.ha,h.pay.pole.1,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,g,y7,eq7,s0,s1,s2,s3]
        ·have s36:1≤e:=by have:=h.q.hi;omega
         linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,lm,g,y7,eq7,s0,s1,s3,s35]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s1]
     ·linarith only [lev,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s0]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,uv,av,h.pay.floor,h.cz,h.q.hX,high.eq,lm,la,g,cg,y,s0,s02]
   ·rcases h.mid hg with s1|s1|s1|s1
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,cg,y,s0,s1]
    ·rcases h.direct hg with s2|⟨s2,s21⟩|s2|s2|s2
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,cg,y,s0,s2]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,cg,y,s0,s21]
     ·linarith only [lev,h.bi,h.q.ha,ut,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,cg,y,s0,s1,s2]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,cg,y,s0,s2]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,cg,y,s0,s2]
    ·linarith only [lev,h.bi,h.q.he.1,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,cg,y,s0,s1]
    ·rcases h.direct hg with s2|⟨s2,s21⟩|s2|s2|s2
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,cg,y,s0,s2]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,cg,y,s0,s1,s21]
     ·rcases h.fix with s3|⟨s3,s31,s32⟩
      ·linarith only [lev,h.bi,h.pay.pos,uv,av,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,cg,y,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.bi,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,cg,y,s0,s1,s2,s32]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,cg,y,s0,s1,s2]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,cg,y,s0,s1,s2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.pay.floor,h.cz,high.w2,high.w5,lm,la,lb,g,cg,y,s02,s03]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,g,cg,y]
theorem rateG256_2x53:Rules53 .g 256 ⟨2032449600,1016225550,-1138924830,387504915,559455715,-946960331,-236770840,0,19320297,0,5222484,34632085,-303065076,150,31672709,4189365,18381336⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,erz,t,l,x,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,re,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,re,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s0]
  ·linarith only [lev,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,erz,az,t,y]
  ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,uv,ue,cm,h.pay.floor,h.cz,h.q.hL,ef,her,lf,t,y,x,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,her,t,y,x,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,t,y,x]
  ·rcases (show (4*(k-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only [z2,y]
    linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,z2,y2,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,uv,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,uv,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.so,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1 <;> [have :=hv t;skip] <;> omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only [Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,lmu,xmu,t,l,y,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hs,rv,hL,lmu,x,y,g,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,cm,rb,h.cz,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,rb,h.cz,hs,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.cz,hs,rv,l,x,y,g,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,hs,y,s0]
   ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,um,ut,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,high.eq,la,g,y,t,x,s0,s1,s2]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,h.q.hL,high.eq,la,g,y,t,x,s1,s21]
    ·rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
     ·rcases splitGap53 h.q.hp (by decide) (89) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,high.eq,la,y,t,x,s0,s02,s1,s2]
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s12]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,high.eq,lm,la,lb,y,t,l,s0]
    ·rcases splitGap53 h.q.hp (by decide) (84) with s1|s1
     ·linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,lm,g,y,t,l,s0,s1]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,av,cm,h.pay.floor,h.cz,h.q.hX,high.eq,lm,g,y,t,l,s0,s1,s2]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,g,y,t,l,s0,s2,s25]
    ·linarith only [lev,h.bi,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,y7,eq7]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,um,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,av,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0,s02]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,um,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.pay.floor,h.cz,high.w5,lm,la,g,cg,y,s02,s03]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,cg,y]
theorem rateP256_0x53:Rules53 .p 256 ⟨2022232859,849336269,-1128626271,428130825,510253112,-938383637,-294867160,0,68930385,3670301368,5233287,29222774,-244768313,74743424,9733848,21150397,23730314⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only [Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,uk,ue,h.q.hc,h.cz,ezr,erz,t,l,x,y]
  ·linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,ez,erz,kwz,l,x,qz,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,h.q.hr,re,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.bi,re,h.pay.pos,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
   ·rcases step53 p (767) with s1|s1
    ·linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s0,s1]
    ·rcases step53 i 0 with s2|s2
     ·linarith only [lev,h.bi,h.q.hv.1,re,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s1,s2]
     ·linarith only [lev,h.bi,h.q.hv.1,re,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,t,y,s1,s2]
  ·linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,h.q.hL,h.q.hX,ez,erz,kwz,qz,y]
  ·linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y]
  ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ez,ezr,kwz,t,x,y]
  ·linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,h.q.hL,h.q.hX,ez,erz,kwz,qz,y]
  ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only [Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,uk,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,her,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,gr,lf,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,j,y]
  ·rcases hf with s0|s0
   ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,h.cz,h.q.hX,hg,ie,ef,her,lf,l,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hX,ie,ef,gr,her,l,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,ef,gr,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1 <;> [have :=hv t;skip] <;> omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only [Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,rv,hX,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,h.cz,hg,ie,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,hX,lmu,xmu,y,g,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,l,x,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.hK,h.q.ha,h.q.he.1,h.q.hs,h.so,h.pay.pos,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,ie,hs,y,s0]
   ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,h.q.hc,rb,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,hg,high.eq,lm,la,lb,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t]
   ·rcases splitGap53 h.q.hp (by decide) (102) with s0|s0
    ·linarith only [lev,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,hg,ie,high.eq,la,y,t,l,x,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,ie,high.eq,g,y,t,l,x,s0,s1]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,ie,high.eq,g,y,t,l,x,s0,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,y,t,l,x,s0,s22]
   ·rcases splitGap53 h.q.hp (by decide) (89) with s0|s0
    ·linarith only [lev,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,x,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
      ·rcases splitGap53 h.q.hp (by decide) (90) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s3]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s22]
   ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mid hg with s0|s0|s0|s0
     ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y7,eq7,s1]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s11]
      ·rcases splitGap53 h.q.hp (by decide) (84) with s2|s2
       ·linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s1,s2]
       ·rcases h.fix with s3|⟨s3,s31,s32⟩
        ·linarith only [lev,h.bi,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,g,y7,eq7,s0,s1,s2,s3]
        ·linarith only [lev,h.bi,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s1,s32]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s1]
      ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,la,y7,eq7,s0,s1]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s11]
      ·linarith only [lev,h.bi,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s1]
    ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,ur,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,cg,y]
theorem rateP256_1x53:Rules53 .p 256 ⟨2056109443,1015814616,-1157658943,445442065,517120432,-962562197,-299601531,0,48564690,337771852,5238827,26625685,-251163541,64260199,11069127,26580426,21294451⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only [Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,erz,t,l,x,y]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,erz,kwz,l,x,qz,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,re,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.bi,h.q.he.2,h.pay.pos,um,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,ut,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s0]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
  ·linarith only [lev,h.bi,h.q.he.2,re,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ez,ezr,kwz,t,x,y]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
  ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only [Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.ha,h.q.he.2,h.so,uv,uk,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,her,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,her,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,j,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,t,l,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1 <;> [have :=hv t;skip] <;> omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only [Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,hg,hs,xmu,t,l,y,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,re,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,lmu,xmu,x,y,g,s0]
    ·linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,rb,h.cz,hs,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hs,rv,l,x,y,g,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,hs,hX,y,s0]
   ·linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,ut,uv,uk,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t]
   ·rcases splitGap53 h.q.hp (by decide) (102) with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,cm,h.cz,high.eq,lm,la,y,t,l,x,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,cm,h.cz,h.q.hL,high.eq,la,g,y,t,x,s0,s1]
    ·rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
     ·rcases splitGap53 h.q.hp (by decide) (89) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,high.eq,la,y,t,x,s0,s02,s1,s2]
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s12]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mid hg with s0|s0|s0|s0
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,y7,eq7,s0]
     ·linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·linarith only [lev,h.bi,h.q.he.2,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,um,ut,uv,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,um,ut,uv,h.cz,h.q.hX,high.eq,lm,la,g,cg,y,s0,s02]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
   ·rcases h.fix with s1|⟨s1,s11,s12⟩
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,high.eq,lm,la,g,cg,y,s0,s02,s03,s1,s2]
     ·have s26:1≤e:=by have:=h.q.hi;omega
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,h.cz,high.eq,high.w2,lm,la,g,cg,y,s02,s03,s21,s23,s25]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,av,cm,h.cz,high.eq,lm,la,g,y,s0,s02,s03,s1,s11]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
