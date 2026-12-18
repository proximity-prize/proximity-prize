import ProximityPrize.SubmissionBinaryLower.Fork53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 18000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rateA32_0x53:Rules53 .a 32 ⟨2055566259,948478915,-1152278212,448236482,509844914,-958081096,-120201168,0,333098583,1720526243,5278483,112310567,-450455818,111033011,39201473,5355976,18505477⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only [Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,x,y]
  ·linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,ez,ezr,erz,kwz,t,l,x,qz,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·rcases step53 i 0 with s1|s1
    ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,t,y,s0,s1]
    ·linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,t,y,s1]
   ·linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s0,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s0]
  ·linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,rb,h.q.hL,h.q.hX,ez,ezr,erz,kwz,t,qz,y]
  ·linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,kwz,t,y]
  ·rcases splitGap53 h.q.hp (by decide) (3) with s0|s0
   ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,t,x,y,s0]
   ·rcases h.fix with s1|⟨s1,s11,s12⟩
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with s3|s3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
       ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,ay,h.q.hc,h.cz,h.q.hL,ez,az,t,x,y,s0,s1,s2,s4]
       ·rcases step53 w (0) with s5|s5
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,t,x,y,s0,s1,s2,s5]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,t,x,y,s0,s1,s5]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,ar,t,x,y,s0,s1,s2,s3]
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.cz,h.q.hL,kz,kwz,x,y,s0,s26]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,av,uk,h.q.hc,h.cz,h.q.hL,t,x,y,s0,s1,s11,s12]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.q.hL,h.q.hX,ezr,kwz,t,qz,y]
  ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only [Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pole.1,uk,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,gr,her,t,y,s0]
  ·rcases hf with s0|s0
   ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,lf,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,gr,her,j,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,gr,lf,t,l,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,gr,lf,t,y]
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
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,rv,hX,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hg,hs,xmu,t,l,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,cm,rb,h.cz,ie,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,h.q.hc,rb,h.cz,hg,ie,hk,lmu,xmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,cm,rb,h.cz,rv,l,x,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hs,hL,hX,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,cm,rb,h.cz,ie,rv,lmu,xmu,g,y,s0,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,cm,rb,h.cz,hk,rv,xmu,g,y,s0,s1]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ur,h.q.hc,h.cz,hg,high.eq,lm,la,lb,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,ur,h.q.hc,cm,h.pay.floor,h.cz,high.eq,lm,la,lb,y,l,x]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with s1|s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,x,s1,s3]
       ·rcases splitGap53 h.q.hp (by decide) (10) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s3,s4]
        ·rcases h.vCases with s5|⟨s5,s51,s52,s53,s54,s55⟩
         ·linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s3,s4,s5]
         ·have s56:1≤e:=by have:=h.q.hi;omega
          linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s3,s4,s53]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s3]
       ·rcases step53 a (2) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s4]
        ·rcases splitGap53 h.q.hp (by decide) (12) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s4,s5]
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,h.q.hc,cm,h.cz,h.q.hL,high.eq,high.w2,lm,y,x,s4,s5]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,ya,h.q.hc,h.cz,h.q.hL,high.eq,y,t,x,s0,s1,s2]
    ·rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,x,s0,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s02,s1,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
     ·rcases splitGap53 h.q.hp (by decide) (12) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s12,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,uv,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,x,s0,s12,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,uv,av,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,y,x,s0,s12,s2]
   ·rcases h.direct hg with s0|⟨s0,s01⟩|s0|s0|s0
    ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,uv,av,ur,h.q.hc,h.cz,h.q.hX,ie,high.eq,la,lb,y,t,l,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s01]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s0,s1]
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·rcases h.mid hg with s3|s3|s3|s3
       ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,uv,av,ur,h.q.hc,h.cz,h.q.hX,high.eq,la,lb,y,t,l,s1,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.eq,lm,g,y,t,l,s0,s1,s2,s3]
       ·linarith only [lev,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.eq,high.w2,lm,g,y,t,l,s0,s1,s2,s3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,h.q.hX,ie,high.eq,lm,g,y,t,l,s1,s2,s3,s4]
        ·rcases h.vCases with s5|⟨s5,s51,s52,s53,s54,s55⟩
         ·rcases splitGap53 h.q.hp (by decide) (11) with s6|s6
          ·linarith only [lev,h.bi,ut,ya,h.q.hc,cm,h.cz,h.q.hX,ie,high.w5,lm,y,t,l,s0,s2,s3,s4,s5,s6]
          ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,cm,h.cz,h.q.hX,ie,high.w2,high.w5,g,y,t,l,s2,s6]
         ·have s56:1≤e:=by have:=h.q.hi;omega
          linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s51,s56]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s2,s22]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,lb,cg,y]
theorem rateA32_1x53:Rules53 .a 32 ⟨1911444350,1274296733,-1201522591,523735717,475387264,-999122681,-181031233,0,175841878,0,5224029,68793288,-369097422,57785372,28200566,37981786,9630871⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only [Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,erz,t,l,x,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,erz,t,l,x,qz,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pos,ut,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pole.1,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.q.hL,h.q.hX,erz,t,qz,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,erz,t,y]
  ·rcases splitGap53 h.q.hp (by decide) (3) with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,t,x,y,s0]
   ·rcases h.fix with s1|⟨s1,s11,s12⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,ay,h.q.hc,h.cz,h.q.hL,ez,az,t,x,y,s0,s1,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with s3|s3
      ·rcases step53 w (0) with s4|s4
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,ez,t,x,y,s0,s1,s4]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,t,x,y,s0,s1,s4]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,ez,ar,t,x,y,s0,s1,s3]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,av,uk,h.q.hc,h.cz,h.q.hL,t,x,y,s0,s1,s11,s12]
  ·rcases splitGap53 h.q.hp (by decide) (3) with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.q.hL,h.q.hX,ez,kwz,t,qz,y,s0]
   ·rcases h.fix with s1|⟨s1,s11,s12⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.q.hL,h.q.hX,ez,t,qz,y,s0,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,av,uk,h.q.hc,h.q.hL,h.q.hX,t,qz,y,s0,s1,s11,s12]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only [Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,her,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ut,av,uk,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,her,y,s0]
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,ef,her,lf,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,her,t,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,t,l,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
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
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,uk,ue,h.q.hc,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hk,hX,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.cz,hg,hs,xmu,t,l,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hk,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,av,ue,h.q.hc,h.cz,hg,hs,lmu,xmu,x,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hk,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s1|s1
     ·rcases step53 w (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hk,l,x,y,g,s0,s2]
      ·rcases h.fix with s3|⟨s3,s31,s32⟩
       ·rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
        ·linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,cm,h.cz,hk,hs,l,x,y,g,s2,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hk,l,x,y,g,s0,s2,s4]
       ·rcases h.uCases with s4|⟨s40,s41,s42,s43,s44⟩
        ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ue,cm,h.cz,hs,l,x,y,g,s2,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ue,cm,h.cz,hk,l,x,y,g,s0,s32,s40,s42,s44]
     ·rcases step53 w (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,h.cz,hk,l,x,y,g,s0,s1,s2]
      ·rcases h.fix with s3|⟨s3,s31,s32⟩
       ·rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
        ·linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,cm,h.cz,hk,hs,l,x,y,g,s2,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,h.cz,hk,l,x,y,g,s0,s1,s2,s4]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,un,ue,ya,cm,h.pay.floor,rb,h.cz,l,x,y,g,s1,s2,s32]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,hk,l,x,y,g,s07,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.pay.floor,h.cz,hk,rv,l,x,y,g,s01,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,cm,h.pay.floor,h.cz,hs,hL,hX,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.pay.floor,rb,h.cz,hk,lmu,xmu,g,y,s0,s1]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s3|s3
      ·rcases step53 w (0) with s4|s4
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,h.cz,hk,xmu,g,y,s1,s11,s2,s4]
       ·rcases h.fix with s5|⟨s5,s51,s52⟩
        ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,ue,cm,h.cz,hs,xmu,g,y,s1,s11,s4,s5]
        ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,ue,cm,h.cz,hs,xmu,g,y,s1,s11,s4,s5]
      ·rcases step53 w (0) with s4|s4
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,un,ue,ya,cm,h.pay.floor,h.cz,hk,xmu,g,y,s1,s11,s2,s3,s4]
       ·rcases h.fix with s5|⟨s5,s51,s52⟩
        ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,ue,cm,h.cz,hs,xmu,g,y,s1,s11,s4,s5]
        ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,un,ue,ya,cm,h.pay.floor,rb,h.cz,xmu,g,y,s0,s1,s3,s4,s52]
     ·have s26:1≤e:=by have:=h.q.hi;omega
      have s27:=hv s2
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,ue,cm,h.cz,hk,rv,xmu,g,y,s1,s11,s27]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,uk,ue,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,um,ut,uv,ue,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,lm,la,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases h.mid hg with s1|s1|s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hX,high.eq,lm,la,lb,y,t,l,s1]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases step53 i 0 with s3|s3
       ·rcases splitGap53 h.q.hp (by decide) (10) with s4|s4
        ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.pay.floor,h.cz,h.q.hX,high.eq,g,y,t,l,s1,s2,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,lm,g,y,t,l,s1,s2,s4]
       ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,av,cm,h.cz,h.q.hX,high.w2,lm,la,g,y,t,l,s1,s3]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,g,y,t,l,s1,s2,s21,s25]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases step53 i 0 with s3|s3
       ·linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.eq,high.w2,lm,g,y,t,l,s1,s2,s3]
       ·linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s2,s3]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s1,s2,s21,s25]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases step53 i 0 with s3|s3
       ·rcases splitGap53 h.q.hp (by decide) (10) with s4|s4
        ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,y,t,l,s1,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.w5,lm,g,y,t,l,s0,s1,s2,s4]
       ·linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s2,s3]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s1,s2,s21,s25]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s02]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,cg,y]
theorem rateF32_0x53:Rules53 .f 32 ⟨2050562160,947824792,-1151551422,406410916,551065206,-838193972,-163532131,0,210711251,1531210641,5248489,124465021,-405019992,150,40472945,0,8104279⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·rcases step53 i 0 with s1|s1
    ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,erz,az,t,y,s0,s1]
    ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pos,ut,ur,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,s1]
   ·linarith only [lev,h.bi,h.q.hr,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,ut,ur,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s0]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (3) with s0|s0
   ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s0]
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s1|s1
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ezr,kwz,y,s1]
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,y,s0,s1,s2,s3]
      ·obtain ⟨s36,s37,s38,_⟩:=hz.hv s3
       linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.cz,h.q.hL,kz,kwz,y,s0,s36]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,av,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s0,s1,s2,s22]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,h.q.hc,h.cz,h.q.hL,hg,gr,lf,y,x]
   ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,ie,gr,her,lf,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.cz,h.q.hL,ie,gr,her,t,y]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,hg,gr,lf,a1,l,y]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,gr,lf,a1,y]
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
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hg,hs,t,l,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,h.q.hc,rb,h.cz,hg,ie,hk,lmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,av,ur,h.q.hc,rb,h.cz,hs,hL,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,cm,rb,h.cz,ie,rv,lmu,g,y,s0,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,cm,rb,h.cz,hs,rv,g,y,s0,s1]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ur,h.q.hc,h.cz,hg,high.eq,lm,la,lb,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,lb,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,lb,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (14) with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,la,y,t,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,av,h.q.hc,h.cz,hg,high.eq,high.w2,lm,la,y,t,l]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with s1|s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,s1,s3]
       ·rcases splitGap53 h.q.hp (by decide) (10) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s3,s4]
        ·rcases h.vCases with s5|⟨s5,s51,s52,s53,s54,s55⟩
         ·linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s3,s4,s5]
         ·have s56:1≤e:=by have:=h.q.hi;omega
          linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s3,s4,s53]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s0,s1,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
      ·rcases step53 a (2) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s0,s1,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,ya,h.q.hc,h.cz,h.q.hL,high.eq,lm,y,t,s1,s2]
    ·rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,s0,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s0,s02,s1,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s2]
     ·rcases splitGap53 h.q.hp (by decide) (12) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s12,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,y,s0,s12,s2]
   ·rcases h.direct hg with s0|⟨s0,s01⟩|s0|s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pole.1,uv,ur,h.q.hc,h.cz,ie,high.eq,high.w2,la,lb,y,t,l,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s01]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·rcases splitGap53 h.q.hp (by decide) (10) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s1]
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·rcases h.mid hg with s3|s3|s3|s3
       ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,h.cz,ie,high.eq,lm,la,lb,y,t,l,s1,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,ie,high.w2,lm,g,y,t,l,s0,s1,s2,s3]
       ·linarith only [lev,h.bi,h.q.he.1,ut,cm,h.cz,ie,high.eq,high.w2,lm,g,y,t,l,s0,s1,s2,s3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,ie,high.eq,lm,g,y,t,l,s1,s2,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,ut,ya,cm,h.cz,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s2,s3,s4]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s2,s22]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.cz,h.q.hL,ie,high.eq,high.w2,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,ur,h.cz,h.q.hL,ie,high.eq,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,lb,cg,y]
theorem rateF32_1x53:Rules53 .f 32 ⟨1875143520,1310021864,-1236153096,426958451,600974385,-1027932535,-162486816,0,254784874,0,5228014,219243935,-408530411,150,29032440,947248,9730593⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,x,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pole.1,ut,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,erz,az,t,y,s0,s01]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pole.1,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (3) with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,kwz,low,y,s0]
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s1|s1
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,kwz,y,s1]
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,kz,y,s0,s1,s3]
      ·obtain ⟨s36,s37,s38,_⟩:=hz.hv s3
       linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,kz,kwz,y,s0,s36]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,av,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,kwz,y,s0,s1,s2,s22]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,her,lf,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,t,y]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,a1,l,y]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,a1,y]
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
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,av,ue,h.q.hc,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,hX,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,xmu,t,l,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,xmu,t,y,s0]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,hg,hk,lmu,xmu,t,y,s0,s1,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,hk,lmu,xmu,y,g,s0,s1,s3]
      ·rcases splitGap53 h.q.hp (by decide) (7) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,uv,h.q.hc,h.cz,hg,hk,lmu,xmu,t,y,s0,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,ut,uv,av,uk,cm,h.cz,hk,lmu,xmu,y,g,s0,s2,s22,s3]
     ·have s16:1≤e:=by have:=h.q.hi;omega
      have s17:=hv s1
      rcases splitGap53 h.q.hp (by decide) (7) with s2|s2
      ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.cz,hg,hk,lmu,xmu,t,y,s0,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,hk,lmu,l,x,y,g,s0,s2]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s1|s1
     ·rcases step53 w (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hk,l,x,y,g,s0,s2]
      ·linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,hk,hs,l,x,y,g,s2]
     ·rcases step53 w (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,h.cz,hk,l,x,y,g,s0,s1,s2]
      ·linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,hk,hs,l,x,y,g,s2]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,hk,rv,l,x,y,g,s07,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.pay.floor,h.cz,hk,rv,l,x,y,g,s01,s1]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,hL,hX,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,lmu,xmu,g,y,s0,s1]
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s3|s3
      ·rcases step53 w (0) with s4|s4
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,h.cz,hk,xmu,g,y,s1,s11,s2,s4]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,cm,h.cz,hs,xmu,g,y,s1,s11,s4]
      ·rcases step53 w (0) with s4|s4
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,un,ue,ya,cm,h.pay.floor,h.cz,hk,xmu,g,y,s1,s11,s2,s3,s4]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,cm,h.cz,hs,xmu,g,y,s1,s11,s4]
     ·have s26:1≤e:=by have:=h.q.hi;omega
      have s27:=hv s2
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,cm,h.cz,hk,rv,xmu,g,y,s1,s11,s27]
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
   ·linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,lm,la,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,l,x]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s1|s1
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
      ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s2]
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,ay,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s1,s2,s3]
       ·have s36:1≤e:=by have:=h.q.hi;omega
        linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s2,s31]
     ·linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,uv,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases h.mid hg with s1|s1|s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,h.cz,h.q.hX,high.eq,high.w2,la,lb,y,t,l,s1]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.pay.floor,h.cz,h.q.hX,high.eq,lm,g,y,t,l,s1,s2]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,g,y,t,l,s1,s2,s21]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases step53 i 0 with s3|s3
       ·linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,av,cm,h.cz,h.q.hX,high.eq,high.w2,lm,g,y,t,l,s1,s3]
       ·linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s3]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s1,s2,s21]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases step53 i 0 with s3|s3
       ·rcases splitGap53 h.q.hp (by decide) (10) with s4|s4
        ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,h.q.hc,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,y,t,l,s1,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s1,s2,s4]
       ·linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s3]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s1,s2,s21,s25]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0,s02]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,y7,eq7]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.cz,h.q.hL,h.q.hX,hw,high.w2,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,hw,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,lb,cg,y]
theorem rateG32_0x53:Rules53 .g 32 ⟨2055901637,1024864149,-1162237774,402571600,563797309,-966368609,-247873600,0,49415613,1906642295,5200395,105308053,-329577481,150,43888545,0,17113718⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,erz,t,l,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·rcases step53 i 0 with s1|s1
    ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,erz,az,t,y,s0,s1]
    ·linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ur,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,s1]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,erz,t,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.cz,h.q.hL,ezr,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ie,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,h.q.hc,h.cz,h.q.hL,hg,her,lf,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,hg,ie,ef,lf,y,s0]
    ·rcases splitGap53 h.q.hp (by decide) (17) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,t,y,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,gr,t,y,s0,s1]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,ef,gr,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only [z2,y]
    linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,hg,ef,gr,lf,y2,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,gr,her,lf,z3,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,ef,gr,her,lf,t,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,uv,h.q.hc,h.cz,h.q.hL,hg,ie,hw,ef,gr,lf,t,y]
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
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,l,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,cm,rb,h.cz,h.q.hL,hs,rv,lmu,y,g,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,h.q.hL,hg,hs,hL,y,s0]
   ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hs,rv,hL,lmu,g,y,s0]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uk,ur,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,hw,la,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (14) with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s0,s1]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (11) with s0|s0
    ·rcases step53 e 0 with s1|s1
     ·linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,s0,s1]
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s1,s2]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s3]
       ·rcases step53 a (2) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s4]
        ·rcases splitGap53 h.q.hp (by decide) (12) with s5|s5
         ·rcases step53 e 0 with s6|s6
          ·linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,s1,s4,s5,s6]
          ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,y,t,s0,s4,s6]
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,cm,h.cz,h.q.hL,high.eq,high.w2,lm,y,t,s4,s5]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s0,s1,s2]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s2,s4]
        ·rcases splitGap53 h.modT (by decide) (0) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ya,cm,h.cz,h.q.hL,ie,high.eq,y,t,s0,s1,s2,s4,s5]
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ya,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s2,s4,s5]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,high.eq,lm,y,t,s0,s1,s12,s2,s3]
      ·rcases splitGap53 h.q.hp (by decide) (12) with s3|s3
       ·rcases step53 e 0 with s4|s4
        ·linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,s22,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,y,t,s0,s1,s22,s4]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,uv,av,cm,h.cz,h.q.hL,high.eq,lm,y,t,s1,s22,s3]
   ·rcases h.direct hg with s0|⟨s0,s01⟩|s0|s0|s0
    ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,h.cz,ie,high.eq,lm,la,lb,y,t,l,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s01]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·rcases h.mid hg with s1|s1|s1|s1
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,h.cz,ie,high.eq,lm,la,lb,y,t,l,s1]
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,cm,h.cz,ie,high.eq,lm,g,y,t,l,s0,s1,s2]
     ·linarith only [lev,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,ut,av,cm,h.cz,ie,high.eq,lm,g,y,t,l,s0,s1]
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s4]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,high.eq,lm,g,y,t,l,s1,s2,s3,s4,s5]
         ·rcases splitGap53 h.q.hp (by decide) (11) with s6|s6
          ·linarith only [lev,h.q.hi,h.bi,ut,ya,cm,h.cz,ie,high.w5,lm,g,y,t,l,s1,s2,s3,s5,s6]
          ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,cm,h.cz,ie,high.w2,high.w5,g,y,t,l,s2,s6]
       ·have s36:1≤e:=by have:=h.q.hi;omega
        linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s31,s36]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s2,s22]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.direct hg with s0|⟨s0,s01⟩|s0|s0|s0
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,ie,high.eq,high.w2,lm,la,lb,y7,eq7,s0]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,g,y7,eq7,s0,s01]
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.pay.pos,ut,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y7,eq7,s0]
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with s1|s1
      ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·rcases h.mid hg with s2|s2|s2|s2
       ·linarith only [lev,h.bi,h.q.he.1,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,la,lb,y7,eq7,s1,s2]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,cm,h.cz,h.q.hL,ie,high.w2,lm,g,y7,eq7,s0,s1,s2]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,g,y7,eq7,s0,s2]
       ·rcases h.fix with s3|⟨s3,s31,s32⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,lm,g,y7,eq7,s1,s2,s3,s4]
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ya,cm,h.cz,h.q.hL,ie,high.eq,high.w5,lm,g,y7,eq7,s2,s3,s4]
        ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,g,y7,eq7,s2,s32]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.cz,h.q.hL,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,ur,h.pay.floor,h.cz,high.w2,lm,la,lb,g,cg,y,s02]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,high.eq,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.cz,high.eq,high.w2,lm,la,cg,y,s0,s02]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,high.w2,lm,la,lb,cg,y]
theorem rateP32_0x53:Rules53 .p 32 ⟨2129248265,1168349272,-1220373794,479037630,535754120,-759615644,-311284217,0,75183637,1491481122,5250513,125882380,-289960351,59253110,23791274,20767416,22082194⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only [Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,erz,kwz,t,l,x,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,erz,kwz,l,x,qz,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·rcases step53 i 0 with s1|s1
    ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.pay.pos,ut,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s1]
    ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s1]
   ·linarith only [lev,h.bi,h.q.hr,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.q.he.1,h.pay.pole.1,ut,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
  ·linarith only [lev,h.bi,h.q.hr,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,ezr,kwz,t,x,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only [Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pole.1,uk,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,av,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,gr,her,lf,y,s0]
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,ef,gr,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,uv,av,h.q.hc,h.cz,h.q.hL,h.q.hX,gr,her,j,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.cz,h.q.hX,hg,ie,ef,gr,l,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,hw,ef,gr,t,y]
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
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,h.q.hc,rb,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,hX,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,xmu,l,y,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hK,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,hX,lmu,xmu,y,g,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,l,x,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,hL,hX,g,y,s0]
   ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,uk,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (14) with s0|s0
    ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,la,g,y,t,s0]
   ·rcases splitGap53 h.q.hp (by decide) (12) with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 a (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,ie,high.eq,g,y,t,l,x,s0,s3]
       ·rcases splitGap53 h.q.hp (by decide) (13) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,hg,high.eq,y,t,l,x,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,cm,h.cz,high.eq,lm,la,y,t,l,x,s4]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,ya,h.q.hc,h.cz,hg,high.eq,y,t,l,x,s0,s2]
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,high.eq,la,g,y,t,l,x,s0,s1]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with s1|s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,x,s1,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s2]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s1,s3]
       ·rcases step53 a (2) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s1,s4]
        ·rcases splitGap53 h.q.hp (by decide) (12) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s4,s5]
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,h.q.hL,high.eq,high.w2,lm,y,t,x,s4,s5]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s2]
    ·rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,x,s0,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s1,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
     ·rcases splitGap53 h.q.hp (by decide) (12) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s12,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,uv,av,cm,h.cz,h.q.hL,high.eq,lm,y,t,x,s0,s12,s2]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mid hg with s0|s0|s0|s0
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s1,s11]
      ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.pay.pos,h.pay.pole.1,ut,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pole.1,ut,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,g,y7,eq7,s0,s1]
      ·rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
       ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pole.1,ut,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s1,s2]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,lm,g,y7,eq7,s0,s1,s2]
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,y7,eq7,s0,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s0,s1,s11]
      ·linarith only [lev,h.q.hi,h.bi,h.so,ut,uv,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s0,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·rcases h.fix with s2|⟨s2,s21,s22⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with s3|s3
        ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s0,s1,s3]
        ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
         ·linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,g,y7,eq7,s0,s2,s3,s4]
         ·have s46:1≤e:=by have:=h.q.hi;omega
          linarith only [lev,h.q.hi,h.bi,h.so,ut,uv,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s0,s46]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s0,s2,s22]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,h.cz,h.q.hX,high.w2,high.w5,lm,la,lb,g,cg,y,s02]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,h.cz,high.eq,high.w2,high.w5,lm,la,g,cg,y,s02,s03]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,cg,y]
theorem rateP32_1x53:Rules53 .p 32 ⟨2116386784,1282637967,-1209462063,469870554,535857734,-1005727988,-317769951,0,32735135,0,5247282,36348114,-235522942,58362150,9474939,24256416,23543878⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only [Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,erz,t,l,x,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,ue,cm,h.pay.floor,rb,h.cz,erz,kwz,az,l,x,qz,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pos,ut,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s0]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,ezr,kwz,t,x,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
   ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,kz,kwz,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,kwz,y,s0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only [Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.ha,h.q.he.2,h.so,uv,uk,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,her,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,av,uk,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,her,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hL,h.q.hX,ef,gr,her,j,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hX,ef,gr,her,t,l,y]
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
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,hX,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,hg,hs,xmu,t,l,y,s0]
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,re,h.q.hs,h.so,h.pay.pos,ue,cm,rb,h.cz,hs,lmu,xmu,x,y,g,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,re,h.so,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,rb,h.cz,hs,l,x,y,g,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hs,rv,l,x,y,g,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,uk,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,hg,hs,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,un,ue,h.q.hc,h.pay.floor,rb,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mid hg with s0|s0|s0|s0
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,y7,eq7,s0]
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,un,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,g,y7,eq7,s0]
     ·linarith only [lev,h.bi,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s0]
     ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
      ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·have s16:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,h.q.he.2,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,g,y7,eq7,s0,s1,s11,s14,s15]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,um,ut,uv,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.cz,h.q.hX,high.eq,lm,la,g,cg,y,s0,s02]
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w5,lm,g,cg,y,s0,s1]
    ·have s16:1≤e:=by have:=h.q.hi;omega
     linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,g,cg,y,s0,s1,s11,s13,s15]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.cz,high.w2,high.w5,lm,la,g,cg,y,s02,s03]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
