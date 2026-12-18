import ProximityPrize.SubmissionBinaryLower.Fork53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 18000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rateA128_0x53:Rules53 .a 128 ⟨2071273835,1244155143,-1174045173,447735102,528473932,-926852197,-75616745,0,443436196,963454923,5213894,90370425,-486967814,147812216,29359451,0,24635345⟩ := by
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
   ·linarith only [lev,h.bi,h.pay.pos,ut,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,az,t,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.q.hL,erz,t,qz,y]
  ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.cz,h.q.hL,erz,az,t,y]
  ·rcases splitGap53 h.q.hp (by decide) (15) with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kz,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.q.hL,ezr,kz,kwz,t,qz,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ezr,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only [Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.cz,h.q.hL,ie,her,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,gr,her,lf,y,s0]
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,hg,ie,her,lf,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,gr,her,lf,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,hg,gr,lf,t,l,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ef,gr,lf,t,y]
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
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,ut,av,uk,h.q.hc,rb,h.cz,hg,hs,lmu,t,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,hs,t,l,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,h.q.hc,rb,h.cz,hg,hk,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,cm,rb,h.cz,hs,rv,lmu,t,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,cm,rb,h.cz,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hs,hL,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,cm,rb,h.cz,hk,rv,lmu,g,y,s0,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,cm,rb,h.cz,hk,rv,g,y,s0,s1]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,uk,ur,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,lb,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,lb,y]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,ur,h.q.hc,cm,h.cz,high.eq,lm,la,lb,y,l]
   ·rcases splitGap53 h.q.hp (by decide) (44) with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 a (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s0,s1,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s2]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,y,t,s0,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,s0,s22]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pole.1,uv,ur,h.q.hc,h.cz,high.eq,high.w2,la,lb,y,t,l,s0]
    ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pole.1,uv,ur,h.q.hc,h.cz,high.eq,high.w2,la,lb,y,t,l,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s1,s11]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.pay.pole.1,av,h.q.hc,cm,h.pay.floor,h.cz,high.w2,lm,y,t,l,s0,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.pay.floor,h.cz,high.w2,lm,g,y,t,l,s0,s1,s2,s3]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.pay.floor,h.cz,high.w2,lm,g,y,t,l,s0,s1,s2,s25]
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,g,y,t,l,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,g,y,t,l,s0]
    ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pole.1,uv,ur,h.q.hc,h.cz,high.eq,high.w2,la,y,t,l,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s11]
     ·linarith only [lev,h.q.hi,h.bi,ut,uv,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,cm,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s22]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y7,eq7]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,hg,high.eq,high.w2,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,hg,high.eq,high.w2,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,lb,cg,y]
theorem rateA128_1x53:Rules53 .a 128 ⟨1566460244,1245996797,-1175701305,450366258,527237695,-977603653,-68814456,0,445685194,0,5275624,61492706,-488658553,148706024,29610415,0,24784313⟩ := by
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
   ·linarith only [lev,h.q.hi,h.bi,ut,ur,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,erz,az,ar,t,y,s01]
   ·linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ut,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,az,t,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.q.hL,erz,t,qz,y]
  ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.cz,h.q.hL,erz,az,t,y]
  ·rcases splitGap53 h.q.hp (by decide) (15) with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s0]
   ·rcases h.fix with s1|⟨s1,s11,s12⟩
    ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,av,uk,h.q.hc,h.cz,h.q.hL,ez,t,y,s0,s1,s11,s12]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.q.hL,ezr,kz,kwz,t,qz,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ezr,kwz,t,y]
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
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,ef,gr,her,lf,t,l,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,lf,t,y]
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
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,t,l,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hk,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,lmu,t,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hg,hk,lmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s1|s1
     ·rcases step53 w (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,h.cz,hk,l,y,g,s0,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,cm,h.cz,hs,l,y,g,s2]
     ·rcases step53 w (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,h.cz,hk,l,y,g,s0,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,cm,h.cz,hs,l,y,g,s2]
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
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s3|s3
      ·rcases step53 w (0) with s4|s4
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,h.cz,hk,g,y,s1,s11,s2,s4]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hs,g,y,s0,s1,s11,s2,s4]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,h.cz,hk,g,y,s0,s1,s11,s2,s3]
     ·have s26:1≤e:=by have:=h.q.hi;omega
      have s27:=hv s2
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,ue,cm,h.cz,hk,rv,g,y,s1,s11,s27]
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
   ·linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,ut,uv,av,uk,ue,h.q.hc,h.cz,hg,high.eq,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.q.hs,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
   ·linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,y]
   ·linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,high.eq,lm,la,y,t,l]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
     ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
     ·linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pos,um,ut,uv,h.q.hc,cm,h.cz,h.q.hL,high.eq,la,y,t,s1]
    ·rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
     ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s0,s1]
     ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s12]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,cm,h.cz,high.eq,la,lb,y,t,l,s0]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.pay.floor,h.cz,high.eq,g,y,t,l,s0,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,high.w2,lm,g,y,t,l,s0,s1,s2]
     ·have s16:1≤e:=by have:=h.q.hi;omega
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.pay.floor,h.cz,high.eq,high.w2,g,y,t,l,s0,s1,s11,s15]
    ·linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y7,eq7]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.pay.floor,h.cz,h.q.hL,hg,high.eq,hw,high.w2,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.cz,h.q.hL,high.eq,hw,high.w2,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.b0,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.cz,h.q.hL,high.eq,hw,high.w2,la,lb,cg,y]
theorem rateE128_0x53:EvenRules53 128 ⟨2284822891,1133075936,-1284353782,603551574,464508378,-785074643,-615821580,4910424,163583508,1303790779,5308316,0,150,0,0,0,0⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0 ∨ H≤2*(k-r+w) ∨ 2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·rcases step53 e 0 with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,erz,s0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s1|s1
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,erz,az,t,s0,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,erz,t,s1]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,h.pay.floor,erz,az,t]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,h.pay.floor,erz,az,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,rb,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·rcases splitGap53 h.q.hp (by decide) (51) with s1|s1
   ·rcases step53 e 0 with s2|s2
    ·linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,hg,ie,high.eq,la,s0,s1,s2]
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,hg,high.eq,lm,la,s0,s2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
    ·rcases h.bucket hg with s3|⟨s3,s31⟩|⟨s3,s31⟩|⟨s3,s31⟩
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,high.eq,s0,s1,s2,s3]
     ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,yn,h.q.hc,h.pay.floor,high.w2,high.w5,lm,la,lb,s1,s31]
     ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,yn,h.pay.floor,high.w2,high.w5,lm,la,lb,s0,s3,s31]
     ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,yn,h.q.hc,cm,h.pay.floor,high.w2,high.w5,lm,la,lb,s31]
    ·rcases step53 a (2) with s3|s3
     ·rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
      ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (1) with s5|s5
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,un,h.q.hc,high.w5,lm,la,lb,s1,s2,s5]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,cm,ie,high.eq,s1,s2,s3,s4,s5]
      ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,h.q.hc,h.pay.floor,high.w2,high.w5,lm,la,lb,s1,s2,s41]
      ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,h.pay.floor,high.w2,high.w5,lm,la,lb,s0,s2,s4,s41]
      ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,h.q.hc,cm,h.pay.floor,high.w2,high.w5,lm,la,lb,s2,s41]
     ·rcases splitGap53 h.q.hp (by decide) (52) with s4|s4
      ·rcases step53 e 0 with s5|s5
       ·linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,ie,high.eq,s0,s2,s3,s4,s5]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,high.eq,s0,s1,s2,s5]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,high.eq,s0,s2,s4]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.mid hg with s2|s2|s2|s2
    ·linarith only [lev,h.bi,h.q.hK,h.q.hr,h.q.he.1,h.so,h.pay.pos,un,yn,h.q.hc,h.pay.floor,high.w5,la,lb,s0,s2]
    ·rcases h.direct hg with s3|⟨s3,s31⟩|s3|s3|s3
     ·linarith only [lev,h.bi,h.q.hK,h.q.hr,h.q.he.1,h.so,h.pay.pos,un,yn,h.q.hc,h.pay.floor,high.w5,la,lb,s0,s3]
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,un,yn,cm,h.pay.floor,ie,high.w2,high.w5,lm,s0,s1,s2,s31]
     ·linarith only [lev,h.bi,h.q.ha,h.pay.pos,h.pay.pole.1,un,yn,cm,h.pay.floor,ie,high.w2,high.w5,s0,s1,s2,s3]
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,un,yn,cm,ie,high.w2,high.w5,s0,s1,s2,s3]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,un,ay,cm,h.pay.floor,ie,high.w2,lm,s0,s1,s2,s3]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,un,ay,cm,h.pay.floor,ie,high.eq,high.w2,high.w5,s0,s1,s2]
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
      ·rcases splitGap53 h.q.hp (by decide) (43) with s5|s5
       ·linarith only [lev,h.q.hi,h.bi,un,ay,cm,ie,high.eq,high.w5,lm,s0,s1,s2,s3,s4,s5]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s6|s6
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,un,ay,cm,ie,high.eq,high.w5,s0,s1,s2,s3,s5,s6]
        ·rcases splitGap53 h.q.hp (by decide) (44) with s7|s7
         ·linarith only [lev,h.bi,un,ya,cm,ie,high.w2,high.w5,lm,s0,s1,s2,s3,s4,s6,s7]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with s8|s8
          ·linarith only [lev,h.q.hi,h.bi,un,ay,cm,ie,high.eq,high.w5,s0,s1,s2,s3,s4,s7,s8]
          ·rcases step53 a (8) with s9|s9
           ·linarith only [lev,h.q.hi,h.bi,un,cm,ie,high.eq,high.w5,s0,s1,s2,s3,s4,s7,s8,s9]
           ·rcases splitGap53 h.q.hp (by decide) (45) with s10|s10
            ·linarith only [lev,h.q.hi,h.bi,un,cm,ie,high.eq,high.w5,s0,s1,s2,s3,s4,s8,s9,s10]
            ·linarith only [lev,h.q.hi,h.bi,un,cm,ie,high.w5,lm,s0,s1,s2,s3,s4,s8,s9,s10]
      ·have s46:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.bi,un,ay,cm,h.pay.floor,ie,high.eq,high.w2,high.w5,s0,s1,s2,s3,s41,s46]
     ·rcases splitGap53 h.q.hp (by decide) (43) with s4|s4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
       ·rcases splitGap53 h.q.hp (by decide) (42) with s6|s6
        ·linarith only [lev,h.bi,h.q.ha,h.pay.pos,un,yn,cm,h.pay.floor,ie,high.w2,high.w5,lm,s0,s1,s32,s6]
        ·linarith only [lev,h.q.hi,h.bi,un,ay,cm,h.pay.floor,ie,high.eq,lm,s0,s1,s31,s32,s5,s6]
       ·linarith only [lev,h.bi,un,ya,cm,h.pay.floor,ie,high.eq,high.w5,lm,s0,s1,s31,s32,s4,s5]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s5|s5
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,un,ay,cm,h.pay.floor,ie,high.eq,high.w5,s0,s1,s32,s4,s5]
       ·rcases splitGap53 h.q.hp (by decide) (44) with s6|s6
        ·linarith only [lev,h.bi,un,ya,cm,h.pay.floor,ie,high.w2,high.w5,lm,s0,s1,s31,s32,s5,s6]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with s7|s7
         ·linarith only [lev,h.q.hi,h.bi,un,ay,cm,h.pay.floor,ie,high.eq,high.w5,s0,s1,s31,s32,s6,s7]
         ·rcases splitGap53 h.modT (by decide) (9) with s8|s8
          ·linarith only [lev,h.q.hi,h.bi,un,ya,cm,h.pay.floor,ie,high.w5,s0,s1,s31,s32,s6,s7,s8]
          ·linarith only [lev,h.q.hi,h.bi,un,ya,cm,h.pay.floor,ie,high.eq,high.w5,s0,s1,s31,s6,s7,s8]
   ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,yn,h.q.hc,h.pay.floor,high.w2,high.w5,lm,la,lb,s0,s11]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,high.eq,high.w2,high.w5,lm,la,s1,s11]
   ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,yn,h.q.hc,cm,h.pay.floor,high.w2,high.w5,lm,la,lb,s11]
theorem rateE128_1x53:EvenRules53 128 ⟨2213644639,1367147413,-1287463454,591422471,479224271,-802855994,-613119344,0,153890457,0,5306849,7337683,2528524,0,0,0,0⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0 ∨ H≤2*(k-r+w) ∨ 2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,erz,t]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,un,h.q.hc,h.pay.floor,erz,az,t]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,un,h.q.hc,h.pay.floor,erz,az,t]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·rcases step53 w (0) with s1|s1
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,hg,s0,s1,s2]
    ·have s26:1≤e:=by have:=h.q.hi;omega
     linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,hw,s0,s23]
   ·rcases splitGap53 h.q.hp (by decide) (0) with s2|s2
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,s0,s1,s2]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,rb,hg,hw,s0,s2]
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.so,un,ue,h.q.hc,h.pay.floor,rb,hg,hw,s0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,lm,la,s0]
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.mid hg with s2|s2|s2|s2
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,un,h.q.hc,h.pay.floor,high.w2,high.w5,lm,la,lb,s0,s2]
    ·linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.pay.pole.1,un,cm,h.pay.floor,high.w2,high.w5,lm,s0,s1,s2]
    ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pole.1,un,cm,h.pay.floor,high.eq,high.w2,high.w5,s0,s1,s2]
    ·rcases h.fix with s3|⟨s3,s31,s32⟩
     ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
      ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,un,cm,high.eq,high.w2,high.w5,lm,s0,s1,s2,s3,s4]
      ·have s46:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,un,cm,high.eq,high.w2,high.w5,s0,s1,s2,s3,s4,s41]
     ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,un,cm,h.pay.floor,high.eq,high.w2,high.w5,lm,s0,s1,s31,s32]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,un,h.q.hc,h.pay.floor,high.w2,high.w5,lm,la,lb,s0,s11]
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (8) with s2|s2
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (7) with s4|s4
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,un,h.pay.floor,high.w5,lm,la,s1,s11,s3,s4]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,cm,high.eq,lm,la,s1,s3,s4]
     ·have s36:1≤e:=by have:=h.q.hi;omega
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,un,high.w2,high.w5,lm,la,s1,s11,s31,s33]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,un,cm,h.pay.floor,high.w2,high.w5,lm,la,s11,s2]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,un,h.q.hc,cm,h.pay.floor,high.w2,high.w5,lm,la,lb,s11]
theorem rateF128_0x53:Rules53 .f 128 ⟨2065526516,1088301402,-1161089403,405781365,559638037,-918370446,-144405708,0,253792176,1125760162,5277887,80601904,-411865909,67716748,29757234,0,9761238⟩ := by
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
   ·linarith only [lev,h.bi,h.q.hv.1,re,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.bi,h.q.hr,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s0]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (15) with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s0]
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s1|s1
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,y,s0,s1]
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,y,s0,s1,s2]
     ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,av,uk,h.q.hc,h.cz,h.q.hL,ez,y,s0,s1,s2,s21,s22]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,ut,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,her,lf,y,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,hg,ie,her,lf,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,gr,t,y]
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
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,hs,t,l,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,hg,hk,lmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hs,hL,lmu,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,cm,rb,h.cz,rv,lmu,g,y,s0,s1]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,uk,ur,h.q.hc,h.cz,hg,high.eq,lm,la,lb,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,lb,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,ur,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,lb,y,l]
   ·rcases splitGap53 h.q.hp (by decide) (57) with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,lb,y,l]
   ·rcases splitGap53 h.q.hp (by decide) (44) with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·rcases step53 a (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s4]
        ·rcases splitGap53 h.q.hp (by decide) (45) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,s1,s4,s5]
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,s5]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s3]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,s0,s25,s26]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,s0,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,la,y,t,s0,s22]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pole.1,uv,ur,h.q.hc,h.cz,high.eq,high.w2,la,lb,y,t,l,s0]
    ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pole.1,uv,ur,h.q.hc,h.cz,high.eq,high.w2,la,lb,y,t,l,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s1,s11]
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.pay.pole.1,av,cm,h.pay.floor,h.cz,high.w2,lm,g,y,t,l,s0,s1,s2]
      ·have s26:1≤e:=by have:=h.q.hi;omega
       linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.pay.floor,h.cz,high.w2,lm,g,y,t,l,s0,s1,s2,s21]
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,g,y,t,l,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s1]
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.pay.floor,h.cz,ie,high.w2,high.w5,lm,g,y,t,l,s0]
    ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,uv,ur,h.q.hc,h.cz,high.eq,high.w2,la,lb,y,t,l,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s11]
     ·linarith only [lev,h.q.hi,h.bi,ut,uv,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,cm,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s22]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y7,eq7]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ur,h.q.hc,h.cz,h.q.hL,hg,high.eq,high.w2,lm,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.cz,h.q.hL,high.eq,high.w2,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,lb,cg,y]
theorem rateF128_1x53:Rules53 .f 128 ⟨2060633617,1234167245,-1164746505,401115333,567383442,-968498475,-146306652,0,248093640,0,5213281,53468091,-404606380,150,29966491,0,9586391⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,h.q.hv.1,re,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,ut,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pole.1,ut,ur,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s0]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (15) with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,y,s0]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.cz,h.q.hL,hg,her,lf,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,t,y]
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
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,ut,av,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,t,l,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hk,lmu,t,y,s0]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hk,l,y,g,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.cz,hk,rv,l,y,g,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,hL,g,y,s0]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,lmu,g,y,s0,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,cm,h.cz,hk,rv,g,y,s1,s11]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,um,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,l]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,y,t,s1]
    ·rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s12]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,h.cz,high.eq,high.w2,la,lb,y,t,l,s0]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.pay.floor,h.cz,high.eq,lm,g,y,t,l,s0,s1]
     ·have s16:1≤e:=by have:=h.q.hi;omega
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.pay.floor,h.cz,high.eq,high.w2,g,y,t,l,s0,s1,s11,s15]
    ·linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y7,eq7]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.cz,h.q.hL,hw,high.w2,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,h.q.hL,hw,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.eq,lm,la,lb,cg,y]
theorem rateG128_0x53:Rules53 .g 128 ⟨1350138787,1120761610,-1136390447,383073899,561777638,535896525,-241165989,0,50000000000,586242490,5324467,42299312,-303596048,150,30033604,752972,20133653⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,h.cz,ezr,erz,kwz,l,x,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.hr,h.q.he.1,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.pay.pos,ur,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.q.he.1,h.pay.pole.1,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0]
  ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ezr,kz,kwz,t,y]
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
   ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,av,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ie,ef,lf,y,x,s0]
    ·rcases splitGap53 h.q.hp (by decide) (70) with s1|s1
     ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,t,y,x,s0,s1]
     ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ut,av,h.q.hc,h.cz,h.q.hL,gr,t,y,x,s0,s1]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only [z2,y]
    linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,y2,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,hw,ef,gr,her,lf,t,y]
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
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,av,uk,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,uv,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hK,h.q.hr,h.q.ha,h.q.he.1,h.so,uk,ur,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.ha,h.q.he.1,h.so,ur,h.q.hc,cm,h.pay.floor,rb,h.cz,hs,rv,lmu,l,x,y,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,ur,h.q.hc,cm,h.pay.floor,rb,h.cz,hs,rv,lmu,xmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,h.q.hc,cm,rb,h.cz,hs,rv,l,x,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,um,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,hs,y,s0]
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
   ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,h.q.hc,h.cz,hg,high.eq,lb,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,hw,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (57) with s0|s0
    ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,y,t,s0,s1,s2]
      ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ay,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,y,t,s0,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s22]
   ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,lm,y,t,l,x]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
     ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·rcases step53 a (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,y,t,x,s1,s4]
        ·rcases splitGap53 h.q.hp (by decide) (45) with s5|s5
         ·rcases step53 e 0 with s6|s6
          ·linarith only [lev,h.b0,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s2,s4,s5,s6]
          ·linarith only [lev,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,la,y,t,x,s1,s6]
         ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,y,t,x,s4,s5]
       ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s2,s3]
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·rcases splitGap53 h.modT (by decide) (0) with s5|s5
         ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,cm,h.cz,h.q.hL,high.eq,y,t,x,s1,s2,s3,s5]
         ·rcases step53 a (0) with s6|s6
          ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,y,t,x,s1,s3,s5,s6]
          ·rcases splitGap53 h.q.hp (by decide) (45) with s7|s7
           ·linarith only [lev,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s3,s5,s6,s7]
           ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,y,t,x,s5,s6,s7]
        ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s2,s3,s4]
       ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s32]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     linarith only [lev,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,y,t,x,s01,s03,s06]
   ·rcases h.direct hg with s0|⟨s0,s01⟩|s0|s0|s0
    ·linarith only [lev,h.q.hi,h.q.he.1,h.so,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,la,lb,y,t,l,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s01]
    ·linarith only [lev,h.q.hi,h.bi,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,y,t,l,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,cm,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s0,s1]
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·rcases h.mid hg with s3|s3|s3|s3
       ·linarith only [lev,h.q.hi,h.q.he.1,h.so,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,la,lb,y,t,l,s3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·rcases step53 p (243) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,h.q.hc,cm,h.cz,h.q.hX,ie,high.eq,y,t,l,s0,s1,s2,s3,s5]
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,h.q.hc,cm,h.cz,h.q.hX,ie,high.w2,y,t,l,s1,s2,s3,s5]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ya,h.q.hc,cm,h.cz,h.q.hX,ie,high.w2,lm,y,t,l,s0,s2,s3,s4]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s0,s3]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,h.q.hc,cm,h.cz,h.q.hX,ie,high.eq,lm,y,t,l,s1,s2,s3,s4]
        ·rcases splitGap53 h.q.hp (by decide) (43) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,ut,ya,h.q.hc,h.cz,h.q.hX,ie,high.eq,high.w2,high.w5,lm,y,t,l,s2,s3,s4,s5]
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,h.q.hc,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,y,t,l,s2,s3,s5]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s0,s22]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mid hg with s0|s0|s0|s0
     ·linarith only [lev,h.q.hi,h.q.he.1,h.so,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,la,lb,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.q.hi,h.q.he.1,h.so,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,la,lb,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,y7,eq7,s11]
      ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
       ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.pay.pole.1,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,lm,y7,eq7,s0,s1,s2]
       ·have s26:1≤e:=by have:=h.q.hi;omega
        linarith only [lev,h.q.hi,h.bi,ut,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,lm,y7,eq7,s0,s1,s2,s21]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,y7,eq7,s1]
      ·rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
       ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,high.w2,lm,y7,eq7,s0,s1,s2]
       ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,high.w2,lm,y7,eq7,s0,s1,s2]
     ·linarith only [lev,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,y7,eq7,s0]
     ·rcases splitGap53 h.q.hp (by decide) (42) with s1|s1
      ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,y7,eq7,s0,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,y7,eq7,s0,s1]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.q.hi,h.q.he.1,h.so,uk,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,high.eq,high.w2,lm,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.q.hi,h.q.he.1,h.so,uk,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,high.eq,high.w2,lm,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.q.he.1,h.so,uk,ur,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,cg,y]
theorem rateG128_1x53:Rules53 .g 128 ⟨1020757203,892756351,-1132938865,380776139,561199349,-598622677,-240164799,0,50000000000,2101356502,5329838,19848138,-303079279,150,29934278,144619,20323163⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.bi,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,x,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,h.q.hv.2,re,ut,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.he.1,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s0]
  ·linarith only [lev,h.bi,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.bi,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,kz,kwz,t,y]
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
   ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,av,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only [lev,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ie,ef,her,lf,y,x,s0]
    ·rcases splitGap53 h.q.hp (by decide) (70) with s1|s1
     ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,t,y,x,s0,s1]
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,t,y,x,s0,s1,s2]
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,cm,h.cz,h.q.hL,ie,t,y,x,s0,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,t,y,x,s0,s1,s32]
   ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,ef,gr,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only [z2,y]
    linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,h.q.hc,h.cz,h.q.hX,ef,gr,her,lf,y2,l]
   ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,uv,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
  ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,ef,gr,her,lf,y]
  ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,ef,gr,her,lf,t,y]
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
    ·linarith only [lev,h.q.ha,h.q.he.1,h.so,h.pay.pos,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,hX,lmu,t,y,s0]
    ·linarith only [lev,h.q.he.1,h.so,h.pay.pos,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.ha,h.q.he.1,h.so,h.pay.pos,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only [lev,h.q.he.1,h.so,h.pay.pos,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,uk,ur,h.q.hc,cm,h.pay.floor,rb,h.cz,hs,rv,lmu,l,x,y,s0]
    ·linarith only [lev,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,uk,ur,h.q.hc,cm,h.pay.floor,rb,h.cz,hs,rv,lmu,xmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,h.q.hc,cm,rb,h.cz,hs,rv,l,x,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.hK,h.q.ha,h.q.he.1,h.q.hs,h.so,h.pay.pos,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,ie,hs,y,s0]
   ·linarith only [lev,h.q.he.1,h.so,h.pay.pos,uv,uk,ur,h.q.hc,rb,h.cz,ie,hs,rv,hL,hX,lmu,g,y,s0]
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
   ·linarith only [lev,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,av,uk,h.q.hc,h.cz,hg,high.eq,lb,y,t,l,x]
   ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,hw,la,y,t,x]
   ·linarith only [lev,h.b0,h.q.ha,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with s1|s1
     ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,y,t,s0,s1,s2]
      ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2]
    ·rcases splitGap53 h.q.hp (by decide) (57) with s1|s1
     ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s0,s1]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ay,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,y,t,s0,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s1,s22]
   ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,lm,y,t,l,x]
   ·rcases splitGap53 h.q.hp (by decide) (44) with s0|s0
    ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 a (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,y,t,x,s0,s3]
       ·rcases step53 e 0 with s4|s4
        ·rcases splitGap53 h.q.hp (by decide) (45) with s5|s5
         ·linarith only [lev,h.b0,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s1,s3,s4,s5]
         ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,y,t,x,s3,s5]
        ·linarith only [lev,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,la,y,t,x,s0,s4]
      ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·rcases splitGap53 h.modT (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,cm,h.cz,h.q.hL,high.eq,y,t,x,s0,s1,s2,s4]
        ·rcases step53 a (0) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,y,t,x,s0,s2,s4,s5]
         ·rcases splitGap53 h.q.hp (by decide) (45) with s6|s6
          ·rcases step53 e 0 with s7|s7
           ·linarith only [lev,h.b0,h.q.hv.1,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s2,s4,s5,s6,s7]
           ·linarith only [lev,h.q.hi,h.b0,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,la,y,t,x,s0,s4,s7]
          ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,y,t,x,s4,s5,s6]
       ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s22]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.q.ha,h.q.he.1,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,la,lb,y,t,l,s0]
    ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
     ·linarith only [lev,h.q.ha,h.q.he.1,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,la,lb,y,t,l,s1]
     ·rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
      ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,lm,y,t,l,s0,s11,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,lm,y,t,l,s0,s11,s2]
     ·linarith only [lev,h.bi,h.pay.pos,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,y,t,l,s1]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s1]
     ·rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
      ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,cm,h.cz,h.q.hX,ie,high.w2,lm,y,t,l,s0,s1,s2]
      ·rcases h.fix with s3|⟨s3,s31,s32⟩
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,h.q.hc,cm,h.cz,h.q.hX,ie,high.eq,lm,y,t,l,s0,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,h.q.hc,cm,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s0,s1,s32]
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,lm,y,t,l,s0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with s1|s1
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,lm,y,t,l,s0,s1]
     ·rcases h.direct hg with s2|⟨s2,s21⟩|s2|s2|s2
      ·linarith only [lev,h.q.ha,h.q.he.1,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,la,y,t,l,s0,s2]
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.eq,high.w2,lm,y,t,l,s1,s21,s3]
       ·rcases splitGap53 h.q.hp (by decide) (43) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w5,lm,y,t,l,s21,s32,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,y,t,l,s21,s32,s4]
      ·linarith only [lev,h.bi,h.pay.pos,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,y,t,l,s0,s2]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,cm,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s0,s2]
      ·rcases h.fix with s3|⟨s3,s31,s32⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,h.q.hc,cm,h.cz,h.q.hX,ie,high.eq,lm,y,t,l,s0,s1,s3,s4]
        ·rcases splitGap53 h.q.hp (by decide) (43) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ya,h.q.hc,cm,h.cz,h.q.hX,ie,high.w5,lm,y,t,l,s0,s3,s4,s5]
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,h.q.hc,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,y,t,l,s0,s3,s5]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,h.q.hc,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,y,t,l,s2,s32]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mid hg with s0|s0|s0|s0
     ·linarith only [lev,h.q.ha,h.q.he.1,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,la,lb,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.q.ha,h.q.he.1,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,la,lb,y7,eq7,s1]
      ·linarith only [lev,h.bi,h.q.he.1,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,y7,eq7,s0,s11]
      ·linarith only [lev,h.bi,h.q.ha,ut,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,y7,eq7,s0,s1]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,y7,eq7,s1]
      ·rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
       ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,high.w2,lm,y7,eq7,s0,s1,s2]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,lm,y7,eq7,s0,s1,s2]
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.q.ha,h.q.he.1,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,la,lb,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,y7,eq7,s11]
      ·linarith only [lev,h.bi,h.pay.pos,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,y7,eq7,s0,s1]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,y7,eq7,s0,s1]
      ·rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
       ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,y7,eq7,s0,s1,s2]
       ·rcases h.fix with s3|⟨s3,s31,s32⟩
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,y7,eq7,s0,s2,s3]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,y7,eq7,s0,s1,s32]
    ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.q.he.1,h.so,h.pay.pos,uk,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,high.eq,high.w2,lm,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.q.he.1,h.so,h.pay.pos,uk,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,high.eq,high.w2,lm,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.he.1,h.so,h.pay.pos,uk,ur,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,cg,y]
theorem rateG128_2x53:Rules53 .g 128 ⟨928645093,893920016,-1132533605,381794686,559843299,-423217307,-240309917,0,50000000000,1742742845,5329838,17362689,-302595512,150,29944793,861353,20025827⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hr,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,h.cz,erz,kz,kwz,l,x,y]
  ·rcases h.noGPay with s0|⟨s0,s01⟩|s0
   ·linarith only [lev,h.bi,h.q.hv.2,re,ut,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.he.1,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.he.1,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s0]
  ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,kz,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.hr,h.q.ha,h.q.he.1,h.so,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,av,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only [lev,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ie,ef,her,lf,y,x,s0]
    ·rcases splitGap53 h.q.hp (by decide) (70) with s1|s1
     ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,t,y,x,s0,s1]
     ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,av,h.q.hc,h.cz,h.q.hL,gr,t,y,x,s0,s1]
   ·linarith only [lev,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,ef,gr,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only [z2,y]
    linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,h.q.hc,h.cz,h.q.hX,ef,gr,her,lf,y2,l]
   ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,uv,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
  ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,ef,gr,her,lf,y]
  ·linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.1,h.so,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,ef,gr,her,lf,t,y]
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
    ·linarith only [lev,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,uv,uk,h.q.hc,rb,h.cz,hg,ie,hs,rv,hX,lmu,t,y,s0]
    ·linarith only [lev,h.b0,h.q.he.1,h.so,h.pay.pos,uv,uk,h.q.hc,rb,h.cz,hg,ie,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,uv,uk,h.q.hc,rb,h.cz,hg,ie,hs,rv,lmu,xmu,t,y,s0]
    ·linarith only [lev,h.b0,h.q.he.1,h.so,h.pay.pos,uv,uk,h.q.hc,rb,h.cz,hg,ie,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.b0,h.q.hK,h.q.ha,h.q.he.1,h.so,h.pay.pos,uk,h.q.hc,cm,h.pay.floor,rb,h.cz,hs,rv,lmu,l,x,y,s0]
    ·linarith only [lev,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,rb,h.cz,hs,rv,lmu,xmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,h.q.hc,cm,rb,h.cz,hs,rv,l,x,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.b0,h.q.hK,h.q.ha,h.q.he.1,h.q.hs,h.so,uv,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,hg,ie,hs,y,s0]
   ·linarith only [lev,h.b0,h.q.he.1,h.so,h.pay.pos,uv,uk,h.q.hc,rb,h.cz,ie,hs,rv,hL,hX,lmu,g,y,s0]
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
   ·linarith only [lev,h.b0,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,h.q.hc,h.cz,hg,high.eq,lm,lb,y,t,l,x]
   ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,hw,y,t,x]
   ·linarith only [lev,h.b0,h.q.ha,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with s1|s1
     ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,y,t,s0,s1,s2]
      ·linarith only [lev,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s0,s1,s2]
    ·rcases splitGap53 h.q.hp (by decide) (57) with s1|s1
     ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s0,s1]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,ay,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,y,t,s0,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s1,s22]
   ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,lm,y,t,l,x]
   ·rcases splitGap53 h.q.hp (by decide) (44) with s0|s0
    ·linarith only [lev,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 a (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,y,t,x,s0,s3]
       ·rcases step53 e 0 with s4|s4
        ·rcases splitGap53 h.q.hp (by decide) (45) with s5|s5
         ·linarith only [lev,h.b0,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s1,s3,s4,s5]
         ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,y,t,x,s3,s5]
        ·linarith only [lev,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,la,y,t,x,s0,s4]
      ·linarith only [lev,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s0,s1,s2]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·rcases splitGap53 h.modT (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,cm,h.cz,h.q.hL,high.eq,y,t,x,s0,s1,s2,s4]
        ·rcases step53 a (0) with s5|s5
         ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,y,t,x,s0,s2,s4,s5]
         ·rcases splitGap53 h.q.hp (by decide) (45) with s6|s6
          ·rcases step53 e 0 with s7|s7
           ·linarith only [lev,h.b0,h.q.hv.1,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s2,s4,s5,s6,s7]
           ·linarith only [lev,h.q.hi,h.b0,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,la,y,t,x,s0,s4,s7]
          ·linarith only [lev,h.q.hi,h.b0,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,lm,y,t,x,s4,s5,s6]
       ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s22]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.q.ha,h.q.he.1,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,la,lb,y,t,l,s0]
    ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
     ·linarith only [lev,h.q.ha,h.q.he.1,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,la,lb,y,t,l,s1]
     ·rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
      ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,lm,y,t,l,s0,s11,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,lm,y,t,l,s0,s11,s2]
     ·linarith only [lev,h.bi,h.pay.pos,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,y,t,l,s1]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s1]
     ·rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
      ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,cm,h.cz,h.q.hX,ie,high.w2,lm,y,t,l,s0,s1,s2]
      ·rcases h.fix with s3|⟨s3,s31,s32⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·rcases step53 p (243) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,h.q.hc,cm,h.cz,h.q.hX,ie,high.eq,y,t,l,s0,s1,s2,s3,s5]
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,h.q.hc,cm,h.cz,h.q.hX,ie,high.w2,y,t,l,s0,s2,s3,s5]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ya,h.q.hc,cm,h.cz,h.q.hX,ie,high.w2,lm,y,t,l,s0,s1,s3,s4]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,h.q.hc,cm,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s0,s1,s32]
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,lm,y,t,l,s0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with s1|s1
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,lm,y,t,l,s0,s1]
     ·rcases h.direct hg with s2|⟨s2,s21⟩|s2|s2|s2
      ·linarith only [lev,h.q.ha,h.q.he.1,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,la,y,t,l,s0,s2]
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ay,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.eq,lm,y,t,l,s1,s21,s3,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ya,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.eq,high.w5,lm,y,t,l,s21,s3,s4]
       ·rcases splitGap53 h.q.hp (by decide) (43) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w5,lm,y,t,l,s21,s32,s4]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,y,t,l,s21,s32,s4]
      ·linarith only [lev,h.bi,h.pay.pos,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,y,t,l,s0,s2]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,cm,h.cz,h.q.hX,high.w2,high.w5,lm,y,t,l,s0,s2]
      ·rcases h.fix with s3|⟨s3,s31,s32⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,h.q.hc,cm,h.cz,h.q.hX,ie,high.eq,lm,y,t,l,s0,s1,s3,s4]
        ·rcases splitGap53 h.q.hp (by decide) (43) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,ut,ya,h.q.hc,h.cz,h.q.hX,ie,high.eq,high.w2,high.w5,lm,y,t,l,s0,s3,s4,s5]
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,h.q.hc,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,y,t,l,s0,s3,s5]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,av,h.q.hc,cm,h.cz,h.q.hX,ie,high.eq,high.w2,high.w5,lm,y,t,l,s1,s2,s32]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mid hg with s0|s0|s0|s0
     ·linarith only [lev,h.q.ha,h.q.he.1,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,la,lb,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.q.ha,h.q.he.1,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,la,lb,y7,eq7,s1]
      ·linarith only [lev,h.bi,h.q.he.1,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,y7,eq7,s0,s11]
      ·linarith only [lev,h.bi,h.q.ha,ut,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,y7,eq7,s0,s1]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,y7,eq7,s0,s1]
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.q.ha,h.q.he.1,h.pay.pos,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,la,lb,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,y7,eq7,s11]
      ·linarith only [lev,h.bi,h.pay.pos,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,y7,eq7,s0,s1]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,y7,eq7,s0,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,y7,eq7,s1]
    ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.q.hK,h.q.he.1,h.so,h.pay.pos,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,high.eq,hw,high.w2,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.q.hK,h.q.he.1,h.so,h.pay.pos,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,high.eq,hw,high.w2,la,lb,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hK,h.q.ha,h.q.he.1,h.so,h.pay.pos,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,la,lb,cg,y]
theorem rateG128_3x53:Rules53 .g 128 ⟨2025169714,889532174,-1127010126,381003063,555507683,-936510446,-236715629,0,40100355,2032980620,5272307,35932834,-303019516,150,30614149,798457,19796412⟩ := by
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
   ·linarith only [lev,h.bi,h.q.hv.2,re,ut,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.bi,re,h.pay.pos,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hr,re,ut,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s0]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,h.cz,h.q.hL,hg,ie,ef,her,lf,y,x,s0]
    ·rcases splitGap53 h.q.hp (by decide) (70) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,t,y,x,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,gr,t,y,x,s0,s1]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only [z2,y]
    linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,ef,gr,lf,y2,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,uv,av,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ef,gr,lf,z3,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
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
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2]
    ·rcases splitGap53 h.q.hp (by decide) (57) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0,s1]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s1,s22]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
   ·rcases splitGap53 h.q.hp (by decide) (44) with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·rcases step53 a (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s4]
        ·rcases step53 e 0 with s5|s5
         ·rcases splitGap53 h.q.hp (by decide) (45) with s6|s6
          ·linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s1,s4,s5,s6]
          ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s6]
         ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s0,s5]
       ·have s36:1≤e:=by have:=h.q.hi;omega
        linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s0,s35,s36]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·rcases splitGap53 h.modT (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,high.eq,la,y,t,x,s0,s1,s2,s4]
        ·rcases step53 a (0) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s2,s4,s5]
         ·rcases splitGap53 h.q.hp (by decide) (45) with s6|s6
          ·linarith only [lev,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s2,s4,s5,s6]
          ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s4,s6]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s22]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,ur,h.q.hc,h.cz,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y,t,l,s0]
    ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,ur,h.q.hc,h.cz,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y,t,l,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s11]
     ·linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s1]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s1]
     ·rcases splitGap53 h.q.hp (by decide) (42) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,cm,h.cz,h.q.hX,ie,high.w2,lm,g,y,t,l,s0,s1,s2]
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with s1|s1
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,av,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·rcases h.direct hg with s2|⟨s2,s21⟩|s2|s2|s2
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hX,ie,high.eq,lm,la,lb,y,t,l,s1,s2]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s21]
      ·linarith only [lev,h.bi,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0,s2]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s2]
      ·rcases h.fix with s3|⟨s3,s31,s32⟩
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.eq,high.w2,lm,g,y,t,l,s0,s1,s3]
       ·linarith only [lev,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s2,s32]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mid hg with s0|s0|s0|s0
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y7,eq7,s1]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s11]
      ·linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,cg,y]
theorem rateG128_4x53:Rules53 .g 128 ⟨2018595264,968316083,-1126969504,386381435,550622738,-937003873,-234478023,0,20726362,1141845141,5220881,22177621,-304824237,150,31806152,2766633,18811099⟩ := by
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
   ·linarith only [lev,h.bi,h.q.hv.2,re,ut,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,re,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s0]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ie,ef,her,lf,y,x,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,her,t,y,x,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,uv,av,uk,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,lf,y,x]
  ·rcases (show (4*(k-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only [z2,y]
    linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,ef,gr,lf,y2,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,uv,av,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ef,gr,lf,z3,y]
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
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,uv,uk,ur,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,uv,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,uk,ur,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,lmu,xmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hK,h.q.hr,h.q.ha,h.q.he.1,h.so,ur,cm,h.pay.floor,rb,h.cz,h.q.hL,hs,rv,hX,lmu,y,g,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,ur,cm,h.pay.floor,rb,h.cz,hs,rv,lmu,xmu,t,y,g,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,l,x,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.hK,h.q.ha,h.q.he.1,h.so,h.pay.pos,uv,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,hg,ie,hs,y,s0]
   ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,uk,ur,h.q.hc,h.pay.floor,rb,h.cz,hs,rv,hL,hX,lmu,g,y,s0]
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
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2]
    ·rcases splitGap53 h.q.hp (by decide) (57) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0,s1]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s1,s22]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
     ·rcases h.fix with s2|⟨s2,s21,s22⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·rcases step53 a (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s1,s4]
        ·rcases step53 e 0 with s5|s5
         ·rcases splitGap53 h.q.hp (by decide) (45) with s6|s6
          ·linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s2,s4,s5,s6]
          ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s6]
         ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s1,s5]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s2,s3]
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·rcases splitGap53 h.modT (by decide) (0) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,high.eq,la,y,t,x,s1,s2,s3,s5]
         ·rcases step53 a (0) with s6|s6
          ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s1,s3,s5,s6]
          ·rcases splitGap53 h.q.hp (by decide) (45) with s7|s7
           ·rcases step53 e 0 with s8|s8
            ·linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s3,s5,s6,s7,s8]
            ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,uv,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s1,s3,s5,s8]
           ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s5,s7]
        ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s2,s3,s4]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s32]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s03,s05,s06]
   ·rcases h.mid hg with s0|s0|s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,lm,la,lb,y,t,l,s0]
    ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,lm,la,lb,y,t,l,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s11]
     ·linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s1]
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0]
    ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,lm,la,lb,y,t,l,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s11]
     ·linarith only [lev,h.q.hi,h.bi,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,ut,uv,av,cm,h.cz,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s1]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mid hg with s0|s0|s0|s0
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s11]
      ·linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s1]
     ·linarith only [lev,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.cz,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
   ·rcases h.mid hg with s1|s1|s1|s1
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,cg,y,s0,s1]
    ·rcases h.direct hg with s2|⟨s2,s21⟩|s2|s2|s2
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,cg,y,s0,s2]
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,lm,g,cg,y,s0,s1,s21]
     ·linarith only [lev,h.bi,h.q.ha,h.pay.pos,ut,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,lm,g,cg,y,s0,s1,s2]
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,lm,g,cg,y,s0,s1,s2]
     ·rcases splitGap53 h.q.hp (by decide) (85) with s3|s3
      ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,lm,g,cg,y,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,h.cz,h.q.hL,h.q.hX,ie,high.w2,lm,g,cg,y,s0,s1,s2,s3]
    ·linarith only [lev,h.bi,h.q.ha,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1]
    ·rcases h.direct hg with s2|⟨s2,s21⟩|s2|s2|s2
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,ur,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,cg,y,s0,s2]
     ·rcases h.fix with s3|⟨s3,s31,s32⟩
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,cg,y,s0,s21,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s21,s31]
     ·rcases h.fix with s3|⟨s3,s31,s32⟩
      ·linarith only [lev,h.bi,ut,av,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.pay.pos,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,cg,y,s0,s2,s32]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,cg,y,s0,s1,s2]
     ·rcases splitGap53 h.q.hp (by decide) (85) with s3|s3
      ·linarith only [lev,h.bi,h.q.ha,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s2,s3]
      ·rcases h.fix with s4|⟨s4,s41,s42⟩
       ·rcases h.vCases with s5|⟨s5,s51,s52,s53,s54,s55⟩
        ·linarith only [lev,h.q.hi,h.bi,ut,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,cg,y,s0,s1,s3,s4,s5]
        ·have s56:1≤e:=by have:=h.q.hi;omega
         linarith only [lev,h.bi,h.pay.pos,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,cg,y,s0,s1,s2,s4,s55,s56]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,av,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,cg,y,s0,s2,s3,s42]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.pay.floor,h.cz,high.w2,high.w5,lm,la,lb,g,cg,y,s02,s03]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,g,cg,y]
theorem rateG128_5x53:Rules53 .g 128 ⟨360276978,1500,-30726,-8437,24176,-15438,-8587,0,1933,0,19549,7945,271,150,0,0,0⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.q.hr,re,h.pay.pos,h.pay.pole.1,un,h.q.hc,h.cz,ezr,erz,t]
  ·linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,re,h.pay.pos,ut,h.q.hc,h.pay.floor,rb,h.cz,ez,az,ar,t]
  ·linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.pay.pos,ut,h.q.hc,h.pay.floor,rb,h.cz,ez,az,ar,t]
  ·linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.pay.pos,ut,h.q.hc,h.pay.floor,rb,h.cz,ez,az,ar,t]
  ·linarith only [lev,h.bi,h.q.hv.2,h.q.hr,re,h.pay.pos,h.pay.pole.1,h.q.hc,cm,rb,h.cz,ezr,erz,t]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,ef,her,lf,t]
  ·rcases h.far1 hg fx t with x|x
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,ef,her,lf,t]
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,ef,her,lf,t]
  ·rcases (show (4*(k-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by linarith only [z2,y]
    linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,ef,her,lf,z2]
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,ef,her,lf,j]
  ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,ef,her,lf,j]
  ·linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.he.2,re,h.pay.pos,ut,h.q.hc,h.pay.floor,h.cz,hg,hw,her,lf]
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
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,hs,rv]
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,hs,rv]
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,hs,rv]
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,hs,rv]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,hs,rv]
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
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,re,h.pay.pos,h.pay.pole.1,uv,h.q.hc,h.cz,hg,high.w2,high.w5,lb,t]
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,re,h.pay.pos,h.pay.pole.1,uv,h.q.hc,h.cz,hg,high.eq,high.w2,lb,t]
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,re,h.pay.pos,h.pay.pole.1,uv,h.q.hc,h.cz,hg,high.eq,high.w2,lb,t]
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,re,h.pay.pos,h.pay.pole.1,uv,h.q.hc,h.cz,hg,high.eq,high.w2,lb,t]
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,re,h.pay.pos,h.pay.pole.1,uv,h.q.hc,h.cz,hg,high.eq,high.w2,lm,t]
   ·linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,av,h.q.hc,h.cz,hg,high.eq,high.w2,la,t]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.pos,h.pay.pole.1,ut,cm,h.pay.floor,h.cz,ie,high.w5,lm,g,t]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,cm,h.pay.floor,h.cz,high.w5,lm,g,eq7]
    ·linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,cm,h.pay.floor,h.cz,high.w5,lm,g,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.he.2,re,h.pay.pos,ut,h.pay.floor,h.cz,high.w5,lm,lb,g,cg]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.he.2,re,h.pay.pos,ut,h.pay.floor,h.cz,high.w5,lm,lb,g,cg]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.he.2,re,h.pay.pos,ut,cm,h.pay.floor,h.cz,high.w5,lm,lb,cg]
theorem rateP128_0x53:Rules53 .p 128 ⟨2097950738,1046983742,-1193415175,459975824,532362722,-992338246,-319441981,0,61393187,1490354941,5246515,106266769,-252620237,303745880,9279764,28060958,21886411⟩ := by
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
   ·linarith only [lev,h.bi,h.q.hv.2,re,ut,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s0]
   ·linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
   ·linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s0]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,h.q.hL,h.q.hX,erz,kwz,qz,y]
  ·linarith only [lev,h.bi,h.q.he.2,re,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
  ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ez,ezr,kwz,t,x,y]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,h.q.hL,h.q.hX,erz,kwz,qz,y]
  ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,kwz,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only [Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pole.1,uk,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,her,lf,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,gr,her,lf,y,s0]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ef,gr,j,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,ef,gr,lf,l,y]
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
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,xmu,l,y,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,cm,rb,h.cz,hs,hX,lmu,xmu,y,g,s0]
    ·linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,l,x,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,hs,hX,y,s0]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,hg,high.eq,lm,la,lb,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
   ·rcases splitGap53 h.q.hp (by decide) (57) with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.eq,la,y,t,s0,s1]
   ·rcases splitGap53 h.q.hp (by decide) (51) with s0|s0
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases step53 e 0 with s2|s2
      ·linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,ie,high.eq,la,y,t,l,x,s0,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x,s2]
     ·rcases step53 e 0 with s2|s2
      ·linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,av,h.q.hc,h.cz,hg,ie,high.eq,la,y,t,l,x,s0,s1,s2]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x,s2]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,ie,high.eq,g,y,t,l,x,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,high.eq,la,g,y,t,l,x,s0,s1]
   ·rcases splitGap53 h.q.hp (by decide) (44) with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 a (0) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s3]
       ·rcases splitGap53 h.q.hp (by decide) (45) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,y,t,x,s1,s3,s4,s5]
         ·linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s5]
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,la,y,t,x,s4]
      ·rcases splitGap53 h.q.hp (by decide) (45) with s3|s3
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s1,s2,s3]
       ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,la,y,t,x,s3]
     ·rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·rcases splitGap53 h.modT (by decide) (0) with s4|s4
        ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,high.eq,la,y,t,x,s0,s1,s2,s4]
        ·rcases step53 a (0) with s5|s5
         ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s2,s4,s5]
         ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s2,s4,s5]
       ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2,s3]
      ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s22]
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mid hg with s0|s0|s0|s0
     ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y7,eq7,s0]
     ·rcases h.direct hg with s1|⟨s1,s11⟩|s1|s1|s1
      ·linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,lm,la,lb,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s1,s11]
      ·linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,g,y7,eq7,s1]
      ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s1]
     ·linarith only [lev,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0]
     ·linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,h.cz,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,high.eq,high.w2,high.w5,lm,la,g,cg,y,s02,s03]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,cg,y]
theorem rateP128_1x53:Rules53 .p 128 ⟨2122803953,1163955695,-1214827333,465313780,544858849,-1010172329,-322426459,0,64857118,0,5249650,111751376,-250775109,42378688,10052931,27590665,22089494⟩ := by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num [Level53] at lev
  simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only [Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,erz,t,l,x,y]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,rb,erz,kwz,l,x,qz,y]
  ·linarith only [lev,h.bi,h.q.hv.1,re,ut,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y]
  ·linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
  ·linarith only [lev,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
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
  ·linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,gr,her,y]
  ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,j,y]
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
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.cz,hg,hs,hX,lmu,t,y,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,hg,hs,xmu,t,l,y,s0]
    ·linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
   ·rcases nu with s0|s0
    ·linarith only [lev,h.bi,h.q.ha,h.q.he.2,re,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,lmu,xmu,x,y,g,s0]
    ·linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,rb,h.cz,hs,rv,l,x,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,hs,hX,y,s0]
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
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t]
   ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with s1|s1
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s1]
    ·rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s1]
     ·linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s12]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mid hg with s0|s0|s0|s0
     ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,y7,eq7,s0]
     ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,un,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,g,y7,eq7,s0]
     ·linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s0]
     ·linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s0]
    ·linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,cg,y,s0]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,ue,h.pay.floor,h.cz,high.w5,lm,la,g,cg,y,s02,s03]
   ·linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,cg,y,s0]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only [Mode53.spec,gSpec45,pSpec45] at y
   linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,cg,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
