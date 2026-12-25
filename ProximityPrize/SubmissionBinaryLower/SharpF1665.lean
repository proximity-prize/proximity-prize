import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem sharpF1665:Rules53 .f 16 ⟨100000060,50000060,-46935781,16979032,21810888,-11830279,-7621578,4,4851989,0,0,45884455,-15361564,10,1818756,0,269555⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.oddLimit
  have J:=h.cz
  have K:=h.bi
  have M:=h.q.hr
  have N:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,I,J,ue,yn,ezr,erz,kwz,l,y]
  ·rcases h.zeros60 with ⟨s0x,s0x1⟩|⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,I,J,av,yn,lev,ezr,erz,y,s0x]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,I,J,ut,yn,ay,lev,erz,t,y,s0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.limit,I,J,ur,yn,lev,erz,az,t,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.limit,I,J,ur,yn,lev,erz,az,t,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.limit,I,J,ur,yn,lev,erz,az,t,y]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,I,J,ur,yn,ay,lev,erz,az,t,y]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,I,J,uv,av,yn,lev,erz,y,s1x]
    ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
     ·rcases step53 e 0 with s3x|s3x
      ·rcases step53 w (-1) with s4x|s4x
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,h.limit,I,J,ur,yn,lev,erz,az,t,y,s4x]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.limit,I,J,ur,yn,lev,erz,az,t,y]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,I,J,ur,yn,lev,ezr,erz,t,y,s3x]
     ·obtain ⟨s2x6,s2x7,s2x8,_⟩:=hz.hv s2x
      linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,I,J,ur,yn,erz,az,t,y,s2x7]
   ·rcases h.noGPay with s1x|⟨s1x,s1x1⟩|s1x
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,I,J,ur,yn,ay,lev,erz,az,t,y]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,h.limit,I,J,uv,av,yn,lev,erz,y,s1x]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,h.limit,I,J,ur,yn,lev,erz,az,t,y]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   rcases splitGap53 h.q.hp (by decide) (3) with s0x|s0x
   ·have cut0:r-e≤2 ∨ 4≤r-e:=by have := h.q.hp; omega
    rcases cut0 with cut0|cut0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,J,ut,yn,lev,kz,kwz,y,low,cut0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,J,ut,yn,ez,ezr,kz,kwz,y,low,cut0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,J,ut,yn,lev,ez,ezr,kz,kwz,y,s0x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hi
  have J:=h.q.hL
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,uv,av,ue,yn,lev,her,t,y,x]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,h.limit,un,uv,ue,yn,lev,her,t,y,x]
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,h.limit,un,uv,ue,yn,cm,lev,gr,her,t,y]
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,h.limit,uv,ue,yn,cm,lev,gr,her,y,a1]
   ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pole.1,h.limit,un,uv,ue,yn,cm,lev,gr,her,t,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hi
  have N:=h.b0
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
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,hg,hs,J,ut,av,ue,yn,lev,lmu,t,y,s0x]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hg,hk,J,ut,ue,yn,lev,rv,lmu,t,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,hg,hs,J,av,ue,yn,lev,rv,t,l,y,s0x]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hg,hk,J,ut,ue,yn,lev,rv,t,l,y,s0x]
   ·rcases nu with s0x|s0x
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,hg,hs,J,av,ue,yn,lev,rv,lmu,t,y,s0x]
    ·have cut0:a%2≤0 ∨ 1≤a%2:=by omega
     rcases cut0 with cut0|cut0
     ·have cut1:r-e≤6 ∨ 8≤r-e:=by have := h.q.hp; omega
      rcases cut1 with cut1|cut1
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hg,hk,J,ut,uv,av,lev,lmu,t,y,s0x,cut0,cut1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,hg,hk,J,ut,uv,av,lev,rv,lmu,t,y,s0x,cut0,cut1]
     ·have cut1:r-e≤6 ∨ 8≤r-e:=by have := h.q.hp; omega
      rcases cut1 with cut1|cut1
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hg,hk,J,ut,uv,av,ay,lev,lmu,t,y,s0x,cut1]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,hg,hk,J,ut,uv,av,ay,lev,rv,lmu,t,y,s0x,cut1]
   ·linarith only[h.q.hi,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pole.1,h.limit,hk,J,ur,ue,yn,cm,lev,rv,g,l,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0x|s0x
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.pay.pole.1,hs,hL,J,av,ue,yn,lev,rv,lmu,g,y,s0x]
   ·rcases nearDiv53 nuq with s1x|⟨s1x,s1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hk,J,ut,uv,av,ay,cm,lev,rv,lmu,g,y,s0x,s1x]
    ·rcases h.bucket hg with s2x|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩|⟨s2x,s2x1⟩
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,hk,J,ut,ur,ue,yn,cm,rv,g,y,s0x,s1x,s2x]
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,hk,hL,J,ut,ue,yn,rv,lmu,g,y,s0x,s1x,s2x1]
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,hk,J,ut,ur,ue,yn,rv,lmu,y,s0x,s1x,s2x,s2x1]
     ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,hk,J,ut,ue,yn,cm,rv,lmu,y,s0x,s1x,s2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.he.1
  have D:=h.q.hi
  have F:=h.pay.pole.1
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.hc
  have M:=h.q.ha
  have N:=h.b0
  have Q:=h.so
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
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,high.hi,high.eq,J,ut,av,yn,lev,lm,la,hw,t,l,y]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pole.1,high.hi,high.eq,high.w2,J,ut,av,yn,lev,lm,la,hw,t,y]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,high.hi,high.eq,high.w2,J,ut,av,yn,lev,lm,la,hw,t,l,y]
   ·have cut0:r-e≤14 ∨ 16≤r-e:=by have := h.q.hp; omega
    rcases cut0 with cut0|cut0
    ·have cut1:e≤0 ∨ 1≤e:=by omega
     rcases cut1 with cut1|cut1
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,la,t,y,cut0,cut1]
     ·have cut2:r-e≤12 ∨ 14≤r-e:=by have := h.q.hp; omega
      rcases cut2 with cut2|cut2
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,la,t,y,cut1,cut2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,la,t,y,cut1,cut2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,la,t,y,cut0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.hi,high.eq,high.w2,J,ut,av,yn,lev,lm,la,t,l,y]
   ·rcases splitGap53 h.q.hp (by decide) (10) with s0x|s0x
    ·have cut0:r-e≤10 ∨ 12≤r-e:=by have := h.q.hp; omega
     rcases cut0 with cut0|cut0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,high.hi,high.eq,J,ut,yn,lev,la,t,y,cut0]
     ·have cut1:v≤0 ∨ 1≤v:=by omega
      rcases cut1 with cut1|cut1
      ·have cut2:a-a%2≤0 ∨ 2≤a-a%2:=by omega
       rcases cut2 with cut2|cut2
       ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,J,ut,ay,cm,lev,g,t,y,cut0,cut1,cut2]
       ·have cut3:e≤0 ∨ 1≤e:=by omega
        rcases cut3 with cut3|cut3
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,J,ut,ya,lev,t,y,cut0,cut2,cut3]
        ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,J,ut,ya,cm,lev,g,t,y,cut0,cut1,cut2,cut3]
      ·have cut2:a-a%2≤0 ∨ 2≤a-a%2:=by omega
       rcases cut2 with cut2|cut2
       ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,high.src,high.eq,J,ut,ay,cm,lev,g,t,y,cut0,cut1,cut2]
       ·have cut3:r-e≤12 ∨ 14≤r-e:=by have := h.q.hp; omega
        rcases cut3 with cut3|cut3
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,high.hi,high.eq,J,ut,ya,lev,t,y,cut1,cut2,cut3]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,av,lev,la,t,y,cut2,cut3]
    ·rcases step53 e 0 with s1x|s1x
     ·rcases splitGap53 h.q.hp (by decide) (11) with s2x|s2x
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,yn,lev,lm,la,t,y,s0x]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,yn,cm,lev,lm,la,y,s2x]
     ·rcases h.vCases with s2x|⟨s2x,s2x1,s2x2,s2x3,s2x4,s2x5⟩
      ·rcases h.mains60 high with ⟨s3x,s3x1⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩|⟨s3x,s3x1,s3x2,s3x3,s3x4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pole.1,high.hw,high.eq,high.w2,J,ut,av,yn,lev,lm,la,t,y,s3x]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,ay,lev,lm,la,t,y,s0x,s1x]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,ay,lev,lm,la,t,y,s0x,s1x]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,ay,lev,lm,la,t,y,s0x,s1x]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,ay,lev,lm,la,t,y,s0x,s1x]
      ·have s2x6:1≤e:=by have:=D;omega
       rcases splitGap53 h.q.hp (by decide) (11) with s3x|s3x
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,yn,lev,lm,la,t,y,s0x,s1x]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.pay.pole.1,high.eq,high.w2,J,ut,yn,lev,lm,la,t,y,s1x,s3x]
   ·rcases h.mains60 high with ⟨s0x,s0x1⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩|⟨s0x,s0x1,s0x2,s0x3,s0x4⟩
    ·linarith only[h.q.hc,h.q.hi,h.bi,high.eq,high.w2,J,ut,av,yn,cm,lev,lm,la,hw,t,l,y,s0x]
    ·have cut0:v≤0 ∨ 1≤v:=by omega
     rcases cut0 with cut0|cut0
     ·have cut1:e≤0 ∨ 1≤e:=by omega
      rcases cut1 with cut1|cut1
      ·have cut2:r-e≤10 ∨ 12≤r-e:=by have := h.q.hp; omega
       rcases cut2 with cut2|cut2
       ·linarith only[h.q.hi,h.q.ha,h.bi,h.pay.pole.1,high.eq,high.w2,J,ut,yn,cm,lev,lm,g,t,l,y,cut1,cut2]
       ·linarith only[h.q.hi,h.bi,h.pay.pole.1,high.w2,high.w5,J,ut,av,yn,cm,lev,lm,g,t,l,y,cut1,cut2]
      ·linarith only[h.q.hi,h.q.ha,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,J,av,yn,cm,lev,g,t,l,y,s0x2,cut1]
     ·linarith only[h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,J,ut,av,yn,cm,lev,g,t,l,y,s0x2,cut0]
    ·have cut0:v≤0 ∨ 1≤v:=by omega
     rcases cut0 with cut0|cut0
     ·have cut1:r-e≤8 ∨ 10≤r-e:=by have := h.q.hp; omega
      rcases cut1 with cut1|cut1
      ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,high.w2,high.w5,J,av,yn,cm,lev,lm,g,t,l,y,cut1]
      ·have cut2:e≤0 ∨ 1≤e:=by omega
       rcases cut2 with cut2|cut2
       ·linarith only[h.q.hi,h.bi,h.pay.pole.1,high.w2,high.w5,J,ut,av,yn,cm,lev,lm,g,t,l,y,s0x1,cut2]
       ·linarith only[h.q.hi,h.bi,h.pay.pole.1,high.eq,J,ut,av,yn,cm,lev,lm,g,t,l,y,cut0,cut1,cut2]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.w2,high.w5,J,ut,av,yn,cm,lev,lm,g,t,l,y,cut0]
    ·linarith only[h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,J,ut,ay,cm,lev,lm,g,t,l,y,s0x1,s0x2]
    ·linarith only[h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,high.w5,J,ut,ay,cm,lev,lm,g,t,l,y,s0x1,s0x2]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.w2,high.w5,J,ut,av,yn,cm,lev,lm,la,g,t,y7]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.w2,high.w5,J,ut,av,yn,cm,lev,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   linarith only[h.q.hL,h.q.hi,h.bi,h.pay.pole.1,high.hw,high.w2,J,ut,av,ur,ue,yn,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.hw,high.eq,high.w2,J,ut,av,yn,lm,la,hw,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hi,h.bi,h.pay.pole.1,high.hw,high.w2,J,ut,av,ur,ue,yn,cm,lm,la,cg,y]
