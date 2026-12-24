import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem debitG256w01allxmov512eqc0:Rules53 .g 512 ⟨768943101841,743849217439,-758278712177,176280913541,433696290932,-609977203372,-124370783464,0,5000000000005,476701538465,11097490971,76756206414,-233385979680,0,23101998645,15899965957,10364231938⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·have rk:b-i≤k:=by
    have h1:=h.q.hv
    have h2:=h.q.hr
    have h3:=h.bi
    have h4:=h.so
    clear * - t h1 h2 h3 h4
    omega
   linarith only[y,h.bi,erz,ezr,ut,A,re,t,x,l,h.q.hi,h.q.hr,h.q.hc,h.pay.pos]
  ·rcases h.zeros60 with ⟨pp0,pp1⟩|⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩
   ·linarith only[h.q.hv.1,h.q.hr,h.q.hL,um,h.q.hc,h.q.he.1,lev,h.bi,erz,t,h.q.hv.2,y,h.q.ha,h.q.hX,pp1,h.pay.floor]
   ·linarith only[pp0,h.q.hc,t,h.q.hX,y,h.q.hL,h.bi,h.q.hi,pp1,re,um,rb,h.limit,h.q.hv.2,h.q.he.2,lev]
   ·linarith only[h.q.hv.1,h.q.hc,h.q.hL,h.limit,h.q.he.1,h.bi,y,t,erz,pp3,h.q.hX,um,A,lev,h.q.hr,h.q.hi]
   ·linarith only[h.q.hi,h.q.he.2,erz,h.q.hL,h.q.hc,h.q.hv.2,A,t,h.bi,pp3,h.limit,h.q.hX,y,re,lev,um]
   ·linarith only[h.q.he.2,pp3,h.q.hc,pp0,erz,t,y,h.q.hL,h.q.hv.1,ut,h.q.ha,h.q.hv.2,az,h.q.hX,lev,h.bi]
   ·linarith only[pp3,A,h.q.hX,un,ez,t,h.q.he.2,y,h.q.hc,h.bi,h.limit,ezr,h.q.hi,rb,h.q.hL,lev]
   ·linarith only[h.limit,h.q.hi,re,t,y,h.q.hX,h.q.hv.2,ut,h.q.he.2,h.bi,erz,h.q.hL,pp0,pp3,h.q.hc,lev]
  ·linarith only[h.pay.pos,um,h.q.hv.2,h.q.hr,erz,h.bi,h.q.hX,h.q.hc,h.q.hv.1,h.q.hL,y,h.q.he.2,t,rb,lev]
  ·linarith only[y,erz,h.pay.pos,h.q.hr,h.q.hX,h.bi,t,h.q.hv.1,rb,h.q.hc,h.q.hL,um,h.q.hv.2,h.q.he.2,lev]
  ·linarith only[kwz,A,y,um,h.q.hc,h.pay.pos,t,h.q.hv.2,h.q.hi,h.b0,h.so,h.q.he.2,h.q.hL,h.q.hX,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,hi,y⟩|⟨t,hi,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·linarith only[h.q.hK,y,hg,h.q.hX,h.q.hv.2,h.so,h.q.hc,A,h.q.hL,h.bi,s0,h.q.hi,h.pay.pos,um,h.q.he.2,lev]
   ·linarith only[h.q.hL,h.q.hX,um,t,y,h.q.hi,A,h.q.hv.2,h.q.ha,h.q.hc,h.so,h.pay.pos,h.q.he.2,h.b0,hg,lev,s0]
  ·rcases hf with s0|s0
   ·linarith only[A,h.q.hL,h.b0,y,h.so,hg,h.q.hc,um,h.q.hX,h.q.he.2,h.q.hi,s0,t,h.q.hv.2,h.pay.pos,lev]
   ·linarith only[t,y,h.q.he.2,um,A,h.b0,h.q.ha,h.pay.pos,h.q.hv.2,h.q.hX,h.so,hg,h.q.hi,s0,h.q.hc,h.q.hL,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hi,h.q.hL,h.q.hX,y,h.pay.pos,h.q.hc,h.b0,s0,hg,um,A,t,h.q.he.2,h.q.hv.2,h.so,lev]
   ·linarith only[h.q.hc,A,h.q.hL,h.q.hX,gr,h.q.he.2,h.pay.pos,s0,y,h.q.hi,um,h.q.hv.2,h.q.ha,h.so,hg,h.b0,lev]
  ·rcases hf with s0|s0
   ·linarith only[A,h.q.he.2,um,s0,t,h.q.hL,h.bi,h.q.hX,hw,y,h.pay.floor,h.q.hc,h.q.hi,hg,h.q.hv.2,h.q.ha,lev]
   ·linarith only[hg,gr,h.q.hv.2,h.pay.floor,h.bi,h.q.hX,y,t,h.q.ha,h.q.hc,um,A,h.q.hi,hw,h.q.he.2,h.q.hL,lev]
  ·rcases hf with s0|s0
   ·linarith only[h.q.hv.2,hg,um,t,hw,h.q.hL,y,h.q.hc,h.pay.floor,h.q.ha,h.q.hi,A,s0,h.q.he.2,h.q.hX,h.bi,lev]
   ·linarith only[A,y,h.q.hi,gr,hg,h.q.hc,h.q.ha,h.bi,h.q.he.2,t,hw,h.q.hv.2,h.pay.floor,um,h.q.hX,h.q.hL,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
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
    ·linarith only[A,hg,s0,t,um,h.b0,h.q.he.2,lmu,y,h.q.hv.2,h.so,h.q.hi,xmu,h.pay.pos,h.q.ha,hk,h.q.hc,lev]
    ·linarith only[xmu,s0,h.q.hc,lmu,h.so,h.q.hi,h.q.hv.2,y,h.b0,hg,hk,A,um,h.q.he.2,h.pay.pos,t,lev]
   ·rcases nu with s0|s0
    ·linarith only[xmu,hg,h.pay.pos,A,y,hk,t,um,h.q.ha,h.q.hv.2,h.b0,l,s0,h.q.he.2,h.so,lev,h.q.hc,h.q.hi]
    ·linarith only[h.q.he.2,h.q.hc,h.q.hv.2,s0,l,hk,A,h.pay.pos,y,hg,um,xmu,h.so,h.b0,h.q.hi,t,lev]
   ·rcases nu with s0|s0
    ·linarith only[h.q.he.2,lmu,h.so,h.b0,h.q.hc,h.q.hv.2,xmu,s0,h.q.hi,h.pay.pos,h.q.ha,A,hk,um,t,hg,y,lev]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[h.q.hc,hk,A,s0,lmu,h.pay.pos,h.q.hi,um,s1,y,h.b0,h.so,h.q.he.2,xmu,t,hg,lev]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[hg,t,y,h.q.hc,lmu,h.b0,hk,h.q.he.2,A,h.pay.pos,h.so,s0,xmu,s15,s1,h.q.hi,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[hk,uk,l,h.q.hr,y,re,h.pay.pos,ut,s0,h.so,g,h.q.hi,h.b0,x,h.q.hc,lev]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[s0,h.q.hc,l,h.so,s07,h.b0,s05,y,h.q.hi,h.pay.pos,h.q.he.2,x,g,A,hk,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·linarith only[hk,h.so,hL,re,h.q.hv.2,h.q.hi,g,h.q.hX,cm,y,h.q.ha,h.pay.pos,h.b0,av,ut,s0,ie,lev]
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·linarith only[s0,hk,um,g,cm,h.pay.pos,h.so,lmu,y,h.q.he.2,s1,h.q.hi,h.q.hv.2,xmu,h.b0,A,lev]
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·linarith only[s2,g,lev]
     ·linarith only[h.so,xmu,y,h.q.hr,h.pay.pos,s1,um,h.b0,h.q.hi,A,s0,re,hk,g,s21,h.q.hv.2,lev]
     ·linarith only[h.q.hv.2,xmu,re,h.pay.pos,um,h.so,A,h.q.hr,hk,s2,s0,h.q.hi,y,h.b0,cm,s1,lev]
     ·linarith only[s2,h.q.hr,xmu,A,hk,re,um,h.q.hv.2,s0,h.pay.pos,h.so,s21,s1,h.b0,h.q.hi,y,lev]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.oddLimit
  have K:=h.so
  have M:=h.q.hc
  have N:=h.b0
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
   ·linarith only[h.q.hv.2,t,h.so,h.b0,high.eq,h.q.ha,h.q.hv.1,hg,hw,lev]
   ·linarith only[h.q.hv.1,hg,t,h.q.ha,high.eq,h.so,hw,h.q.hv.2,h.b0,lev]
   ·linarith only[h.b0,h.q.ha,high.eq,hw,h.so,hg,h.q.hX,h.q.hc,t,A,l,um,h.q.hv.1,h.pay.pos,y,h.q.he.2,lev]
   ·linarith only[ut,h.pay.pos,h.q.hX,h.so,h.b0,t,h.q.hi,high.eq,h.q.hc,y,av,hg,h.q.hv.1,h.q.ha,la,h.q.hL,lev]
   ·linarith only[l,h.so,h.q.hX,h.q.hc,um,A,y,h.q.hv.2,h.q.he.2,hg,h.q.ha,high.eq,h.q.hi,h.b0,t,h.pay.pos,lev]
   ·linarith only[hg,high.eq,h.b0,h.q.hi,h.q.ha,x,h.so,h.q.hc,h.q.hv.1,t,av,y,h.q.hL,la,ut,h.pay.pos,lev]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[t,l,h.q.hv.1,pp1,g,y,h.q.hc,h.q.he.2,high.w5,h.pay.floor,h.q.hX,high.eq,h.bi,av,lev,ie,high.w2]
     ·linarith only[h.q.hi,s0,t,g,high.eq,h.q.hX,y,pp0,h.q.ha,ut,h.bi,pp3,high.w2,l,h.q.hc,lm,lev]
     ·linarith only[ut,high.eq,h.q.he.2,h.q.ha,pp3,g,l,lm,y,h.q.hc,pp0,h.q.hi,h.q.hX,s0,t,lev,h.bi]
     ·linarith only[h.q.hv.2,high.eq,t,s0,um,l,h.q.hX,g,A,h.q.ha,pp3,y,h.q.hc,h.q.he.1,lm,lev,h.bi]
     ·linarith only[lm,h.bi,h.q.hv.2,high.eq,h.q.hc,h.q.hX,s0,um,h.q.ha,A,t,pp3,g,y,h.q.he.1,lev,l]
    ·have s06:1≤e:=by have:=D;omega
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[pp0,s04]
     ·linarith only[h.bi,s0,s01,h.q.hi,h.q.hX,pp3,y,high.w2,l,h.q.hc,t,high.eq,lev,A,h.q.he.2,s05,g]
     ·linarith only[high.w2,s0,h.q.hi,s01,h.q.he.2,pp2]
     ·linarith only[h.q.hv.2,pp1,s0,s06,high.w2,s01]
     ·linarith only[h.q.hv.2,high.w2,pp1,s0,s01,s06]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨pp0,pp1⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3⟩|⟨pp0,pp1,pp2,pp3,pp4⟩|⟨pp0,pp1,pp2,pp3,pp4⟩
     ·linarith only[high.eq,lev,h.bi,t,h.pay.pos,h.q.hv.1,pp1,h.q.hL,h.q.hc,um,g,h.q.he.2,h.q.hX,h.q.hi,y7,high.w2,high.w5]
     ·linarith only[high.w2,h.q.hL,h.q.he.2,h.q.hc,high.eq,h.q.hi,ut,h.q.hv.1,t,pp0,h.bi,y7,g,pp3,lev,h.q.hX,high.w5]
     ·linarith only[h.q.hX,high.eq,um,pp3,t,lm,h.q.hi,g,h.q.hL,h.q.hv.2,y7,h.bi,h.q.ha,h.q.hc,A,lev,h.q.he.2]
     ·linarith only[h.bi,pp3,lm,h.q.hv.1,h.q.hc,um,pp1,h.q.he.1,y,A,g,t,h.q.hX,high.eq,lev,h.q.hL,h.q.hv.2]
     ·linarith only[lm,h.q.he.1,h.bi,h.q.hL,high.eq,h.q.hc,h.q.hX,A,h.q.hv.1,pp1,y,g,h.q.hv.2,um,t,pp3,lev]
    ·linarith only[high.eq,h.bi,h.q.hX,y,ge8,h.q.hL,um,g,h.q.hv.1,h.q.hv.2,ut,h.q.he.2,h.q.hc,h.pay.floor,high.w5,lev,high.w2]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.pay.pos,h.q.he.2,high.eq,um,g,y,A,cg,h.q.ha,high.w2,h.q.hL,h.so,h.q.hv.1,h.q.hX,h.q.hi,h.b0,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.q.hX,h.so,cm,h.q.hi,high.eq,A,y,h.q.ha,high.w2,um,h.pay.pos,h.q.he.2,g,h.q.hv.1,h.b0,h.q.hL,lev]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[cg,um,h.pay.pos,g,h.q.ha,h.b0,h.q.hv.1,y,h.q.hX,h.q.he.2,h.q.hi,h.q.hL,h.so,high.eq,high.w2,A,lev]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
