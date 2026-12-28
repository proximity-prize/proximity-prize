import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBFd {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨5811179299,3000,-9467915623,3613606071,4211120463,-7824726135,-1401172256,0,1320990659,5282444377,0,50000000200,-3016563635,10,203728184,0,73388370⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨U,V,um,I,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩,C,D,g,E,F,j,N,_,_,t,l,K,_,_,m,_,_,_,x,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by have :=ubV hb0 (by omega) (-1);omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.ucJ with ⟨B,A⟩|⟨B,A⟩|⟨B,A,J,Q⟩|⟨B,A,J,Q⟩|⟨B,A,J,Q⟩|⟨B,A,J,Q⟩|⟨B,A,J,Q⟩
   ·linarith only[C,F,E,N,D,U,ez,ezr,erz,t0,l0,y0,B]
   ·obtain O|O:=step53 e 0
    ·obtain S|S:=step53 k (-1)
     ·linarith only[C,F,l,m,N,D,K,I,t0,l0,y0,O,S]
     ·rcases h.vCases with R|⟨R,W,n,o,s,d⟩
      ·linarith only[C,m,x,E,D,K,I,t0,l0,y0,O,S,R]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv R
       linarith only[C,j,E,D,K,t0,l0,y0,A,O,R,W,d,vr]
    ·linarith only[C,F,E,D,K,U,I,ez,erz,t0,l0,y0,O]
   ·linarith only[C,F,E,N,D,K,I,ez,erz,t0,l0,y0,A,J]
   ·linarith only[C,F,E,N,D,K,I,ez,erz,t0,l0,y0,A,J]
   ·linarith only[C,F,E,N,D,K,I,ez,erz,t0,l0,y0,A,J]
   ·linarith only[C,F,E,N,D,K,I,ez,erz,t0,l0,y0,A,J]
   ·linarith only[C,F,E,N,D,K,I,ez,erz,t0,l0,y0,A,J]
  ·linarith only[C,g,t,F,l,E,D,U,V,I,hmin,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   obtain B|B:=ubV hwke (by decide) (-1);linarith only[F,ez,kwz,B];linarith only[C,g,j,F,E,N,D,V,I,hmin,ez,tf,y0,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨d,D,g,E,j,U,l,m,n,o,s,t,V,x⟩,O,F,I,J,K,_,N,Q,_,_,R,_,_,_,_,_,W,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,B⟩|⟨C,B⟩;rcases hf with S|S;rcases more (by omega) with A|A;linarith only[O,I,Q,K,R,J,N,F,D,E,U,hmin,hg,B,S,A];linarith only[O,I,Q,K,R,J,N,F,D,E,hmin,hg,C,B,A];rcases more (by omega) with A|A;linarith only[O,I,Q,K,R,W,J,N,F,D,E,hmin,hg,C,B,A];linarith only[O,I,Q,K,J,N,F,D,E,hmin,hg,ie,C,B,A];linarith only[I,K,R,J,N,F,D,E,V,hmin,ie,gr,her,C,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨l,E,um,F,uv,av,t,ur,ue,yn,ya,ay,W,rb⟩,S,B,_,C,Q,_,I,O,_,_,N,B0,_,_,C0,_,s,_,D0,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain R|R:=h.step hg
  ·specialize eqn R
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨K,U⟩|⟨K,U,d,V⟩|⟨K,U,d,V⟩|⟨K,U,d⟩
   ·rcases nu with A|A;linarith only[S,O,Q,N,s,C,I,B,E,F,hmin,hg,hk,hL,K,U,A];linarith only[S,O,Q,N,C,I,B,E,F,hmin,hg,hk,hL,K,U,A]
   ·rcases nu with A|A;linarith only[S,O,Q,N,s,C,I,B,E,F,hmin,hg,hk,K,U,V,A];linarith only[S,O,Q,N,C,I,B,E,F,hmin,hg,hk,K,U,V,A]
   ·rcases nu with A|A;linarith only[S,O,Q,N,s,C,I,B,E,F,hmin,hg,hk,lmu,K,V,A];obtain D|D:=step53 w 42;linarith only[S,O,N,C,I,B,E,F,hmin,hg,hk,lmu,K,V,A,D];obtain J|J:=h.byH74 8;linarith only[S,O,Q,N,C,I,B,E,F,hk,R,U,V,D,J];linarith only[S,O,Q,N,C,I,B,E,F,hg,hk,lmu,K,V,A,J]
   ·obtain A|A:=step53 w 1
    ·rcases h.vCases with D|⟨D,g,E0,F0,G0,x⟩
     ·obtain J|J:=step53 e 0;linarith only[S,C0,D0,C,B,E,F,t,hmin,ie,R,K,d,D,J];linarith only[S,C,I,B,l,E,F,hmin,hk,R,K,d,A,D,J]
     ·have vr:=hv D
      linarith only[S,O,N,C,I,B,B0,hmin,hk,R,K,d,D,x,vr]
    ·linarith only[S,O,Q,N,C,I,B,E,F,hmin,hk,R,K,d,A]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with A|A
   ·linarith only[O,Q,s,C,I,B,l,E,F,W,hmin,ie,hk,lmu,R,y,A]
   ·rcases uca nuq with D|⟨D,g⟩
    ·linarith only[O,Q,N,C,I,B,E,F,W,hmin,hk,lmu,R,y,A,D]
    ·rcases h.bucket hg with J|⟨J,m⟩|⟨J,m⟩|⟨J,m⟩
     ·linarith only[hmin,R,J]
     ·linarith only[Q,N,C,I,B,l,E,F,hmin,ie,hk,R,y,D,g,m]
     ·obtain n|n:=step53 w 1
      ·rcases h.vCases with j|⟨j,H0,I0,J0,K0,A0⟩
       ·obtain o|o:=step53 e 0;linarith only[C0,D0,C,B,E,F,t,W,hmin,ie,y,A,D,J,j,o];linarith only[C,I,B,l,E,F,W,hmin,hk,y,D,g,J,n,j,o]
       ·have vr:=hv j
        linarith only[O,N,C,I,B,B0,W,hmin,hk,y,D,g,J,j,A0,vr]
      ·linarith only[O,Q,N,C,I,B,E,F,W,hmin,hk,y,D,g,J,n]
     ·linarith only[Q,N,C,I,B,l,E,F,W,hmin,ie,hk,y,D,g,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨⟨o,C,s,D,t,x,uk,ur,ue,yn,ya,ay,n,rb⟩,N,I,O,Q,B,_,V,R,_,_,K,_,m,_,_,_,S,_,_,_⟩:=h.udq
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,U⟩|⟨E,U⟩|⟨E,U⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨A,F,J,l⟩|⟨A,F,J⟩|⟨A,F,J⟩|⟨A,F⟩|⟨A,F,J,l⟩|⟨A,F,J⟩|⟨A,F,J,_⟩|⟨A,F⟩
   ·linarith only[B,K,S,m,V,hmin,hg,hw,high.eq,A]
   ·linarith only[B,K,S,m,V,hmin,hg,hw,high.eq,A]
   ·linarith only[N,B,K,V,I,C,D,hmin,hg,ie,la,hw,high.eq,A,F,J]
   ·linarith only[N,O,B,K,S,Q,I,C,D,hmin,hg,ie,la,high.eq,A,F]
   ·linarith only[N,B,K,S,Q,I,C,D,hmin,hg,ie,la,high.eq,A,F,l]
   ·obtain W|W:=ubV hgre (by decide) (-5);obtain d|d:=ubV hrp (by decide) (-20);obtain g|g:=h.byH74 8;linarith only[high.eq,E,W,d,g];obtain j|j:=ubV htri (by decide) 6;linarith only[N,O,R,B,K,S,I,C,D,hg,la,high.eq,A,J,g,j];linarith only[N,O,R,B,Q,V,I,C,D,hg,ie,la,high.eq,A,J,j];linarith only[N,O,R,B,Q,V,I,C,D,hmin,hg,ie,A,J,d];linarith only[N,O,R,B,S,I,C,D,hmin,hg,ie,la,high.eq,A,J,W]
   ·linarith only[N,R,B,K,Q,I,C,D,hmin,lm,high.eq,high.w2,E,A,F,J]
   ·rcases se E A with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[N,O,R,B,K,Q,I,C,D,hmin,lm,high.eq,high.w2,E,A,y7]
    ·linarith only[N,O,R,B,K,Q,I,C,D,hmin,lm,high.eq,high.w2,E,F,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,R,B,K,S,Q,I,C,D,hmin,lm,la,high.eq,E,U,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,R,B,K,S,Q,I,C,D,n,hmin,lm,la,high.eq,E,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[O,R,B,K,S,Q,I,C,D,hmin,lm,la,high.eq,E,U,y]

theorem uDNd {P:ℤ} (hp:128≤P):Rules53 .f P ⟨222552560,109817879,-415363707,93639859,114042044,-96854764,-36799570,0,35389610,27503659,0,5000000000,-80476446,20,5283145,0,1996190⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.bi,h.q.hr,h.q.he.1,h.so,A,un,h.q.hc,h.cz,ezr,erz,kz,l,y]
  ·linarith only[lev,h.bi,h.q.hv.2,h.q.hr,h.q.he.1,A,un,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,t,y,h.oddLimit]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.bi,h.q.hv.2,h.so,A,ut,uv,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,I,F,h.q.ha,h.q.he.2,J,A,un,uv,ue,h.q.hc,K,D,hg,her,y,x]
   ·linarith only[lev,I,F,J,A,un,uv,ue,yn,h.q.hc,K,D,hg,her,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1;linarith only[lev,h.q.hi,I,J,A,un,uv,yn,cm,K,D,ie,gr,her,t,y,B];linarith only[lev,h.q.hi,I,J,A,un,uv,ue,yn,cm,K,D,gr,her,a1,y,B];linarith only[lev,h.q.hi,I,F,J,A,uv,ue,yn,cm,K,D,gr,her,a1,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩;rcases nu with s0|s0;linarith only[lev,F,D,N,B,I,A,un,uv,K,J,hg,hs,rv,lmu,t,y,s0];linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hk,rv,lmu,t,y,s0];rcases nu with s0|s0;linarith only[lev,F,D,N,B,re,I,A,uv,K,J,hg,hs,rv,t,l,y,s0];linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hk,rv,t,l,y,s0];rcases nu with s0|s0;linarith only[lev,F,D,N,B,re,I,A,uv,K,J,hg,hs,rv,lmu,t,y,s0];linarith only[lev,F,D,B,I,A,un,uv,K,J,hg,hk,rv,lmu,t,y,s0];linarith only[lev,h.q.hi,F,B,I,A,ut,uv,ue,cm,J,hk,rv,l,y,g]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,F,D,N,B,I,A,uv,ue,K,J,hs,rv,hL,lmu,g,y,s0];rcases uca nuq with s1|⟨s1,s11⟩;linarith only[lev,F,D,B,I,A,un,uv,cm,J,hk,rv,lmu,g,y,s0,s1];rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩;linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,g,y,s1,s11,s2];linarith only[lev,F,D,B,I,A,uv,ue,J,hk,rv,hL,g,y,s1,s11,s21];linarith only[lev,h.q.hi,F,B,I,A,ut,uv,ue,J,hk,rv,y,s1,s11,s2,s21];linarith only[lev,F,B,re,I,A,uv,ue,cm,J,hk,rv,hL,y,s1,s11,s21]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.bi
  have M:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,K,B,D,M,A,uv,F,J,hg,high.eq,hw,high.w2,la,y,t,l]
   ·linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,K,B,D,M,A,uv,F,J,hg,high.eq,hw,high.w2,la,y,l,h.limit]
   ·linarith only[lev,h.q.hi,h.b0,B,h.q.ha,D,A,uv,F,J,I,hg,high.eq,high.w2,la,y,t]
   ·linarith only[lev,K,B,D,M,A,uv,F,J,hg,high.eq,hw,high.w2,la,y,l,h.limit]
   ·linarith only[lev,h.q.hi,h.b0,B,h.q.ha,D,A,uv,av,F,J,I,hg,high.eq,la,y,t]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,K,B,D,A,ut,cm,J,high.eq,high.w2,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=h.q.hi;omega
     linarith only[lev,K,B,D,A,ut,cm,J,high.eq,high.w2,high.w5,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,K,B,D,M,A,uv,cm,J,I,high.eq,high.w2,lm,la,g,y7,eq7]
    ·linarith only[lev,K,B,D,M,A,uv,cm,J,I,high.eq,high.w2,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   linarith only[lev,K,B,D,M,A,uv,F,J,I,high.eq,high.w2,lm,la,g,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,cg,y]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,K,B,D,M,A,uv,F,J,I,hg,high.eq,high.w2,lm,la,cg,y]
theorem uAH4 {P:ℤ} (hp:128≤P):Rules53 .f P ⟨1157167750,948365992,-1139038592,268940348,679425483,-699341690,-284528530,-124512051,94860364,378838858,0,5000000000,-240733175,33044278,24924383,0,4701189⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·linarith only[lev,h.q.hi,h.bi,A,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y,B]
  ·linarith only[lev,h.q.hi,h.bi,A,un,ue,yn,h.q.hc,h.cz,h.q.hL,ezr,erz,kwz,t,y,B]
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   linarith only[lev,h.q.hi,h.bi,h.q.he.2,h.so,A,h.q.hc,h.cz,h.q.hL,ez,ezr,erz,kwz,low,y,B]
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
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·linarith only[lev,D,I,h.q.ha,M,A,un,uv,ue,ya,cm,J,F,ef,her,y,x,B]
   ·linarith only[lev,D,I,h.q.he.2,M,A,un,uv,ue,cm,J,F,gr,her,y,x,B]
  ·rcases hp with a1|⟨a1,l⟩|a1;rcases hf with s0|s0;linarith only[lev,D,I,M,A,un,uv,ue,cm,J,F,ef,her,a1,y,B,s0];linarith only[lev,D,I,K,h.q.ha,M,A,uv,ya,cm,J,F,ef,her,a1,y,B,s0];rcases hf with s0|s0;linarith only[lev,D,I,M,A,un,uv,ue,cm,J,F,ef,her,a1,y,B,s0];linarith only[lev,D,I,K,h.q.ha,M,A,uv,ya,cm,J,ef,her,a1,l,y,B,s0];linarith only[lev,D,I,K,h.q.he.2,A,uv,cm,J,F,hw,ef,gr,her,a1,y,B]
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
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain g|g:=h.step hg
  ·specialize eqn g
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0;linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,t,y,s0];linarith only[lev,F,I,D,J,A,uv,ue,N,K,hg,hs,rv,lmu,t,y,B,s0]
   ·rcases nu with s0|s0;linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,K,hg,hs,rv,t,l,y,s0];linarith only[lev,F,I,D,J,A,un,uv,N,K,hg,hs,rv,t,l,y,B,s0]
   ·rcases nu with s0|s0
    ·linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,K,hg,hs,rv,lmu,t,y,s0]
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·linarith only[lev,I,h.q.hv.2,D,J,A,ut,N,K,hg,hk,hs,lmu,t,y,B,s0,s1]
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      linarith only[lev,F,I,D,J,A,uv,ya,N,K,hg,hs,rv,lmu,t,y,B,s0,s11]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,F,I,re,J,A,ue,cm,K,hs,rv,hL,l,y,g,B,s0]
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     linarith only[lev,F,I,D,J,A,ue,ya,cm,K,hs,rv,l,y,g,B,s01,s07]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s0|s0;linarith only[lev,F,I,Q,D,J,A,un,ue,ya,N,K,hs,rv,hL,lmu,g,y,s0];rcases uca nuq with s1|⟨s1,s11⟩;linarith only[lev,F,I,D,J,A,un,uv,cm,K,hs,rv,lmu,g,y,B,s0,s1];rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩;linarith only[lev,F,I,D,J,A,uv,ue,cm,K,hs,rv,g,y,B,s0,s1,s2];linarith only[lev,F,I,D,J,A,uv,ue,K,hs,rv,hL,g,y,B,s0,s1,s21];linarith only[lev,F,I,D,J,A,uv,ue,K,hs,rv,hL,y,B,s0,s1,s2,s21];linarith only[lev,F,I,D,J,A,uv,ue,cm,K,hs,rv,hL,y,B,s0,s1,s21]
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
  have lev:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,hg,high.w2,lm,la,y,t,l,J]
   ·linarith only[lev,D,N,B,K,A,uv,ue,ya,M,I,F,hg,high.w2,lm,la,y,t]
   ·linarith only[lev,D,N,B,K,A,uv,ue,ya,M,I,hg,high.w2,high.w5,lm,la,y,l]
   ·linarith only[lev,D,N,B,K,A,uv,ya,M,I,F,hg,high.eq,high.w2,lm,la,y,t]
   ·linarith only[lev,D,N,B,K,A,uv,ue,ya,M,I,hg,high.w2,high.w5,lm,la,y,l]
   ·linarith only[lev,D,N,h.q.hv.1,B,K,A,ut,ya,M,I,F,hg,high.eq,lm,la,y,t]
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·linarith only[lev,D,h.bi,h.q.ha,B,A,av,ya,cm,I,high.eq,high.w5,lm,g,y,t,l,s0]
    ·have s06:1≤e:=by have:=D;omega
     linarith only[lev,D,h.bi,B,A,ut,ya,cm,I,high.w2,high.w5,lm,g,y,t,l,s0,s01]
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lev,D,h.bi,B,K,A,uv,ya,cm,I,F,high.w2,high.w5,lm,la,g,y7,eq7]
    ·linarith only[lev,D,h.bi,B,K,A,uv,ya,cm,I,F,high.w2,high.w5,lm,la,g,y,ge8]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb2 g
   linarith only[lev,D,B,K,A,uv,ue,ya,I,F,high.w2,high.w5,lm,la,g,cg,y,J]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have top:=hb3 g
   linarith only[lev,D,B,K,A,uv,ue,ya,I,F,high.w2,high.w5,lm,la,g,cg,y,J]
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[lev,D,B,K,A,uv,ue,ya,cm,I,F,high.w2,high.w5,lm,la,cg,y,J]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
