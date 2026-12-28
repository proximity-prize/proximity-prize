import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
section ProofsLedger65_s4_big_01
namespace ProximityPrize.SubmissionBinaryLower
private def Y2:FQ.R:=.eq QJW W3d
private def Y3:FQ.R:=.le Qhe W2V




















private abbrev JP:List FQ.C:=[⟨[XeA,Xdt],[1,1]⟩]
private theorem Jw:FQ.allOk 1 JP=true:=by decide +kernel
private abbrev JQ:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QbV,XdK,Vb8],[1,1,1]⟩]
private theorem Jx:FQ.allOk 2 JQ=true:=by decide +kernel
private abbrev JX:List FQ.C:=[⟨[Qc3,Y2,QDF,.le XH0 Q5,Y3],[4,1,4,4,4]⟩]
private theorem J2:FQ.allOk 4 JX=true:=by decide +kernel
private abbrev JY:List FQ.C:=[⟨[Qj,Qk,WaQ,Qdx,Zh,Qb2],[4,1,1,1,3,2]⟩,⟨[Qj,Qp,Qk,WaQ,XdL,WxF],[7,3,1,1,1,2]⟩]
private theorem Jy:FQ.allOk 5 JY=true:=by decide +kernel
private abbrev JZ:List FQ.C:=[⟨[Qk,QvV,QLb,VbQ,Wxv],[4,4,4,1,4]⟩]
private theorem J3:FQ.allOk 6 JZ=true:=by decide +kernel
private abbrev J0:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,QLh,Qf9,QiQ,Xdj],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,QLh,Qf9,QiQ,Xdk],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,QLh,QiQ,Zuf,ZSS],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qd4,QEL,Qtp,W0z,WOo,WP,QhH,ZeF],[14,4,12,8,(-3),6,6,12]⟩,⟨[Qd4,QEL,Qtp,W0z,Zvs,WP,QhH,XfD],[14,4,12,8,3,6,6,12]⟩]
private theorem Jr:FQ.allOk 8 J0=true:=by decide +kernel
private abbrev J1:List FQ.C:=[⟨[We,Qj,Qp,QM,Qk,QcZ,WaW,Qmo,XEc,Vcf],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[We,Qj,QM,Qk,WaW,QGk,Qmo,Zc6,Zh,WPJ],[8,8,4,4,12,2,(-6),1,8,10]⟩]
private theorem Jz:FQ.allOk 9 J1=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBb6:MixRules62 .psi 16 ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ 259:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.q.hi
  have d4:=h.q.hv.1
  have d5:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨U,l,a7,b8⟩|⟨U,l⟩|⟨U,l⟩|⟨U,l⟩|⟨U,l⟩
  ·rcases uqn (mix) U (by decide) with ⟨I,O,B,a6⟩|⟨I,O,B,a6,b9⟩;linarith only[d2,d3,d4,h.b0,h.so,h.cz,un,ut,yn,ezr,erz,U,l,a7,b8,a6];linarith only[d2,d3,d4,h.b0,h.so,un,ut,yn,ezr,erz,U,l,a7,b8,a6,b9]
  ·rcases uhz (mix) U (by decide) with ⟨I,O⟩|⟨I,O,B⟩;linarith only[d2,d5,h.q.hX,d3,d4,h.q.hr,h.cz,re,un,ut,yn,erz,U,l,O];linarith only[d2,d5,h.q.hX,d3,d4,h.q.hr,re,un,ut,yn,erz,U,l,O,B]
  ·obtain ⟨I,O⟩:=ugc (mix) U (by decide)
   linarith only[d2,d5,h.q.hX,d3,d4,h.q.hr,h.cz,re,un,ut,yn,erz,U,l,O]
  ·obtain ⟨I,O⟩:=ugT (mix) U (by decide)
   linarith only[d2,d5,h.q.hX,d3,d4,h.q.hr,h.cz,re,un,ut,yn,erz,U,l,O]
  ·rcases uqo (mix) U (by decide) with ⟨I,O,B⟩|⟨I,O,B⟩|⟨I,O⟩;obtain D|D:=h.byR74 1;exact jLb fun A=>FQ.f6 J3 0 d4 ez kwz U D;linarith only[d2,d5,h.q.he.2,d3,h.b0,h.so,h.cz,un,ut,ay,ez,az,l,I,O,B,D];linarith only[d2,d5,h.q.hX,h.q.he.2,d3,h.b0,h.so,un,ut,yn,ez,kwz,U,l,O,B];linarith only[d2,d5,h.q.hX,h.q.he.2,d3,h.b0,h.so,h.cz,un,ut,yn,ez,kwz,l,I,O]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.q.hi
  have d4:=h.cz
  have d5:=h.q.hL
  have d6:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨U,l⟩|⟨U,l⟩|⟨U,l,a7⟩|⟨U,l,a7⟩|⟨U,l⟩
  ·rcases ulh (ucN mix hp) U (by decide) with ⟨I,O⟩|⟨I,O,B⟩;rcases hf with D|D;linarith only[d5,d6,d2,d3,h.q.hK,h.b0,h.so,d4,un,ut,uv,yn,cm,hg,l,O,D];linarith only[d5,d6,d2,d3,h.q.hv.1,h.q.ha,h.b0,h.so,d4,un,ut,yn,cm,hg,U,l,O,D];rcases hf with D|D;linarith only[d5,d6,d2,d3,h.b0,h.so,d4,un,ut,uv,yn,cm,hg,l,I,B,D];linarith only[d5,d6,d2,d3,h.q.hv.1,h.q.ha,h.b0,h.so,d4,un,ut,yn,cm,hg,U,l,B,D]
  ·rcases h.far1 hg more U with I|I
   ·obtain ⟨D,a3,a8⟩:=uet (ucN mix hp) U (by decide)
    rcases hf with J|J;linarith only[d5,d2,d3,h.b0,h.so,d4,un,ut,uv,yn,cm,hg,U,l,I,a8,J];linarith only[d5,d2,d3,h.q.hv.1,h.q.ha,h.b0,h.so,d4,un,ut,yn,cm,hg,U,l,I,a8,J]
   ·rcases h.bucket hg with D|⟨D,a3⟩|⟨D,a3⟩|⟨D,a3⟩
    ·exact jLb fun A=>FQ.f1 Jw 0 I D
    ·obtain ⟨J,Q,V⟩:=uet (ucN mix hp) U (by decide)
     linarith only[d5,d6,d2,d3,h.b0,h.so,d4,un,ut,uv,yn,gr,U,l,I,a3,V]
    ·obtain ⟨J,Q,V⟩:=uet (ucN mix hp) U (by decide)
     linarith only[d5,d6,d2,d3,h.b0,h.so,d4,un,ut,uv,yn,gr,U,l,D,a3,V]
    ·rcases hf with J|J
     ·obtain ⟨N,a9,b1⟩:=uet (ucN mix hp) U (by decide)
      linarith only[d5,d6,d2,d3,h.b0,h.so,d4,un,ut,uv,yn,U,l,D,a3,J,b1]
     ·obtain ⟨N,a9,b1⟩:=uet (ucN mix hp) U (by decide)
      linarith only[d5,d6,d2,d3,h.q.hv.1,h.q.ha,h.b0,h.so,d4,un,ut,yn,U,l,D,a3,J,b1]
  ·rcases umh (ucN mix hp) U (by decide) with ⟨I,O,B⟩|⟨I,O⟩;linarith only[d6,d2,d3,h.b0,h.so,d4,un,ut,uv,yn,cm,gr,her,U,a7,O,B];linarith only[d5,d6,d2,d3,d4,un,ut,uv,yn,cm,gr,her,hw,a7,I,O]
  ·obtain ⟨I,O⟩:=uqh (ucN mix hp) U (by decide)
   linarith only[d5,d6,d2,d3,d4,un,ut,uv,yn,cm,gr,her,hw,U,a7,O]
  ·obtain ⟨I,O⟩:=uqi (ucN mix hp) U (by decide)
   linarith only[d5,d6,d2,d3,d4,un,ut,uv,yn,cm,gr,her,hw,U,l,O]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.cz
  have d4:=h.q.hi
  have d5:=h.b0
  have d6:=h.so
  have d7:=h.q.hc
  have d8:=h.q.ha
  have d9:=h.q.hv.1
  have e0:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn2 K
   simp only[ubq,psiSpec] at eqn2
   specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨F,S⟩,eqn2⟩|⟨⟨F,S,W,a4⟩,eqn2⟩|⟨⟨F,S,W,a4⟩,eqn2⟩|⟨⟨F,S,W⟩,eqn2⟩
   ·obtain I|I:=nu2
    ·rcases nu with D|D
     ·obtain ⟨J,Q⟩:=eqn2
      linarith only[d7,d2,d4,d9,d8,d5,d6,d3,un,ut,yn,hg,hs,hL,hX,S,I,J,Q]
     ·obtain ⟨J,Q⟩:=eqn2
      linarith only[d7,d2,d4,d5,d6,d3,un,ut,uv,yn,hg,hs,hL,hX,F,S,D,Q]
    ·rcases nu with D|D
     ·obtain ⟨J,Q⟩:=eqn2
      linarith only[d7,d2,d4,d5,d6,d3,un,ut,uv,yn,hg,hs,hL,hX,S,I,J,Q]
     ·obtain ⟨J,Q⟩:=eqn2
      linarith only[d7,d2,d4,d5,d6,d3,un,ut,uv,yn,hg,hs,hL,hX,S,I,J,Q]
   ·obtain I|I:=nu2
    ·rcases nu with D|D
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d7,d2,d4,d9,d8,d5,d6,d3,un,ut,yn,hg,hs,S,W,a4,I,J,s]
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d7,d2,d4,d5,d6,d3,un,ut,uv,yn,hg,hs,F,S,W,a4,D,s]
    ·rcases nu with D|D
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d7,d2,d4,d5,d6,d3,un,ut,uv,yn,hg,hs,S,W,a4,I,J,s]
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d7,d2,d4,d5,d6,d3,un,ut,uv,yn,hg,hs,S,W,a4,I,J,s]
   ·obtain I|I:=nu2
    ·rcases nu with D|D
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d7,d2,d4,d9,d8,d5,d6,d3,un,ut,yn,hg,hs,S,W,a4,I,J,s]
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d7,d2,d4,d9,d8,d5,d6,d3,un,ut,yn,hg,hs,S,W,a4,I,J,s]
    ·rcases nu with D|D
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d7,d2,d4,d9,d8,d5,d6,d3,un,ut,yn,hg,hs,F,S,W,a4,D,s]
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d7,d2,d4,d5,d6,d3,un,ut,uv,yn,hg,hs,S,W,a4,I,J,s]
   ·obtain I|I:=nu2
    ·rcases nu with D|D
     ·obtain ⟨J,Q,V⟩:=eqn2
      linarith only[d7,d2,d4,d8,d5,d6,d3,re,un,ut,av,yn,hg,hk,lmu2,xmu2,W,I,V]
     ·obtain ⟨J,Q,V⟩:=eqn2
      linarith only[d7,d2,d4,d8,d5,d6,d3,re,un,ut,av,yn,hg,hk,lmu2,xmu2,W,I,V]
    ·rcases nu with D|D
     ·obtain ⟨J,Q,V⟩:=eqn2
      linarith only[d7,d2,d4,d8,d5,d6,d3,re,un,ut,av,yn,hg,hk,lmu,xmu,W,D,V]
     ·obtain ⟨J,Q,V⟩:=eqn2
      rcases h.vCases with N|⟨N,a9,b1,b7,c0,b2⟩
      ·rcases uca nuq2 with j|⟨j,b3⟩;linarith only[d7,d2,d4,d5,d6,d3,un,ut,yn,hk,K,F,S,W,I,V,N,j];rcases uca nuq with o|⟨o,c1⟩;linarith only[d7,d2,d4,d5,d6,d3,un,ut,yn,hk,K,F,S,W,D,V,N,o];obtain a1|a1:=step53 w 0;linarith only[d7,d4,h.q.hr,d3,re,un,ut,yn,hk,K,F,S,W,V,N,a1];obtain a0|a0:=step53 i 0;obtain a2|a2:=step53 k 0;exact jLb fun A=>FQ.f5 Jy 0 d9 d5 d6 a1 a0 a2;linarith only[d7,d2,d4,d3,un,ut,yn,hk,K,F,S,W,V,N,a1,a2];linarith only[d7,d2,d5,d6,d3,re,un,ut,yn,hk,K,F,S,W,V,N,a0]
      ·have vr:=hv N
       rcases uca nuq2 with j|⟨j,b3⟩;linarith only[d7,d2,d4,d5,d6,d3,e0,yn,hk,K,F,S,W,I,V,N,b2,j];rcases uca nuq with o|⟨o,c1⟩;linarith only[d7,d2,d4,d5,d6,d3,e0,yn,hk,K,F,S,W,D,V,N,b2,o];obtain a1|a1:=h.byR74 0;exact jLb fun A=>FQ.f2 Jx 0 d2 vr a1;linarith only[d7,d2,d4,d5,d6,d3,e0,yn,hk,K,F,S,W,V,N,b2,a1]
  ·have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain I|I:=nu2
   ·rcases nu with D|D;linarith only[d2,d4,d9,d8,d5,d6,d3,un,ut,yn,cm,hk,hL,hX,lmu2,K,y2,y,I,D];linarith only[d2,d4,d8,d5,d6,d3,re,un,ut,av,yn,cm,hk,lmu2,xmu2,K,y2,y,I,D]
   ·rcases nu with D|D
    ·linarith only[d2,d4,d9,d8,d5,d6,d3,re,un,ut,yn,cm,hk,lmu,xmu,K,y2,y,I,D]
    ·rcases h.bucket hg with J|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩
     ·exact jLb fun A=>FQ.f1 Jw 0 K J
     ·rcases h.vCases with N|⟨N,a9,b1,b7,c0,b2⟩
      ·rcases uca nuq2 with j|⟨j,b3⟩;linarith only[d2,d4,d5,d6,d3,un,ut,yn,hs,lmu2,xmu2,K,y2,y,I,D,Q,N,j];linarith only[d2,d4,d5,d6,d3,un,ut,ue,yn,hk,xmu2,K,y2,y,D,Q,N,j,b3]
      ·have vr:=hv N
       rcases uca nuq2 with j|⟨j,b3⟩;linarith only[d2,d4,d5,d6,d3,e0,yn,hk,lmu2,xmu2,K,y2,y,I,D,Q,N,b2,j];linarith only[d2,d4,d5,d6,d3,e0,yn,hk,xmu2,K,y2,y,D,Q,N,b2,vr,j,b3]
     ·linarith only[d2,d4,d5,d6,d3,re,un,ut,yn,hs,rv,lmu2,xmu2,y2,y,I,D,J,Q]
     ·linarith only[d2,d4,d5,d6,d3,re,un,ut,yn,hs,rv,lmu2,xmu2,y2,y,I,D,J,Q]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.he.2
  have d3:=h.cz
  have d4:=h.q.hX
  have d5:=h.q.hL
  have d6:=h.q.hc
  have d7:=h.q.hi
  have d8:=h.pay.pole.1
  have d9:=h.b0
  have e0:=h.q.ha
  have e1:=h.so
  have e2:=h.q.hv.1
  have e3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a5⟩|⟨K,a5⟩|⟨K,a5⟩
  ·have extra:=mainY K
   simp only[Main,ubq,psiSpec] at extra
   specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,S,W,a4⟩|⟨F,S,W⟩|⟨F,S,W⟩|⟨F,S⟩|⟨F,S,W,a4⟩|⟨F,S,W⟩|⟨F,S,W,_⟩|⟨F,S⟩
   ·exact jLb fun A=>FQ.f8 Jr 0 e2 e3 e0 d9 e1 hg hw high.eq F
   ·exact jLb fun A=>FQ.f8 Jr 1 e2 e3 e0 d9 e1 hg hw high.eq F
   ·obtain ⟨I,O,B⟩:=uqj (extra) F (by decide)
    linarith only[d6,d4,d2,e2,d9,e1,d3,un,ut,yn,hg,ie,la,high.eq,F,S,W,B]
   ·obtain ⟨I,O⟩:=uqk (extra) F (by decide)
    obtain D|D:=h.byR74 6;exact jLb fun A=>FQ.f9 Jz 0 d2 e2 e3 e0 d9 e1 hg high.eq F D;linarith only[d6,d5,d4,d2,e2,d9,e1,d3,un,ut,yn,hg,la,high.eq,F,S,O,D]
   ·obtain ⟨I,O,B,a6⟩:=uql (extra) F (by decide)
    linarith only[d6,d2,e2,d9,e1,d3,un,ut,yn,hg,ie,la,high.eq,F,S,W,a4,a6]
   ·obtain ⟨I,O,B⟩:=uqm (extra) F (by decide)
    obtain D|D:=step53 r 10;exact jLb fun A=>FQ.f8 Jr 2 e2 e3 e0 d9 e1 hg high.eq F D;obtain J|J:=step53 w 21;obtain N|N:=step53 i 0;obtain j|j:=h.byR74 5;exact jLb fun A=>FQ.f9 Jz 1 d2 e2 e0 d9 hg la high.eq F N j;rcases h.vCases with o|⟨o,c1,c6,c7,c8,c4⟩;linarith only[d6,d5,h.q.he.1,d7,d3,un,ut,yn,K,F,S,W,B,J,j,o];linarith only[d6,d5,d7,d3,d8,yn,ie,high.eq,K,F,S,W,B,j,o,c1,c4];linarith only[d6,d5,d2,e3,d3,un,ut,yn,K,F,S,W,B,D,J,N];obtain N|N:=step53 k 9;exact jLb fun A=>FQ.f5 Jy 1 e2 e3 d9 e1 J N;obtain j|j:=h.byR74 5;exact jLb fun A=>FQ.f4 J2 0 d2 F J N j;linarith only[d6,d5,d2,d7,d9,e1,d3,un,ut,ay,high.eq,K,F,S,W,B,J,j]
   ·obtain ⟨I,O,B,_⟩:=uiO (extra) F (by decide)
    rcases h.vCases with D|⟨D,a3,a8,c2,c3,b4⟩;rcases h.ubv high with ⟨J,Q⟩|⟨J,Q,V,s⟩|⟨J,Q,V,s⟩|⟨J,Q,V,s,b5⟩|⟨J,Q,V,s,b5⟩;linarith only[d6,d4,d2,d7,e0,d3,av,yn,lm,high.eq,K,F,S,W,B,D,J];obtain N|N:=step53 k 13;linarith only[d6,d4,e0,d3,d8,ut,yn,lm,high.eq,K,F,S,W,B,D,V,N];linarith only[d6,d4,d2,d7,e0,d3,d8,ut,yn,hg,high.eq,F,S,W,B,D,N];obtain N|N:=step53 k 13;exact jLb fun A=>FQ.f8 Jr 3 d2 lm high.eq K F D Q N;linarith only[d6,d4,d2,d7,e0,d3,d8,ut,yn,hg,high.eq,F,S,W,B,D,N];linarith only[d6,d4,d2,e3,d3,d8,ut,ay,lm,high.eq,K,F,S,W,B,D,Q];linarith only[d6,d4,d2,e3,d3,d8,ut,ay,lm,high.eq,K,F,S,W,B,D,Q];linarith only[d6,d4,d2,d7,d3,d8,yn,high.eq,high.w2,K,F,S,W,B,D,a3,b4]
   ·rcases se K F with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨I,O⟩:=ued (extra) F (by decide)
     rcases h.vCases with D|⟨D,a3,a8,c2,c3,b4⟩;rcases h.ubv high with ⟨J,Q⟩|⟨J,Q,V,s⟩|⟨J,Q,V,s⟩|⟨J,Q,V,s,b5⟩|⟨J,Q,V,s,b5⟩;linarith only[d6,d5,d4,d2,d7,e0,d3,av,yn,lm,high.eq,K,F,y7,O,D,J];obtain N|N:=step53 k 17;linarith only[d6,d5,d4,e0,d3,d8,ut,yn,lm,high.eq,K,F,y7,O,D,V,N];linarith only[d6,d5,d4,d2,d7,e0,d3,d8,ut,yn,hg,high.eq,eq7,y7,O,D,N];obtain N|N:=step53 k 17;exact jLb fun A=>FQ.f8 Jr 4 d2 lm high.eq K F D Q N;linarith only[d6,d5,d4,d2,d7,e0,d3,d8,ut,yn,hg,high.eq,eq7,y7,O,D,N];linarith only[d6,d5,d4,d2,e3,d3,d8,ut,ay,lm,high.eq,K,F,y7,O,D,Q];linarith only[d6,d5,d4,d2,e3,d3,d8,ut,ay,lm,high.eq,K,F,y7,O,D,Q];linarith only[d6,d5,d4,d2,d7,d3,d8,yn,high.eq,high.w2,K,F,y7,O,D,a3,b4]
    ·obtain ⟨I,O⟩:=ued (extra) F (by decide)
     linarith only[d6,d5,d4,d2,d7,d3,un,ut,av,yn,lm,high.eq,high.w2,K,S,ge8,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with I|⟨I,O,B,a6,b9,b6⟩;rcases hb2 K with D|⟨D,a3⟩|D;linarith only[d5,d4,d2,e2,e3,d9,e1,d3,un,ut,yn,la,high.eq,K,a5,y,y2,D];linarith only[d4,d2,e2,e3,d9,e1,d3,un,ut,yn,la,high.eq,K,a5,y,y2,D,a3];obtain J|J:=step53 r 21;linarith only[d5,d4,d2,e2,e0,d3,un,ut,yn,lm,high.w2,K,a5,y,y2,D,J];obtain N|N:=h.byR74 10;exact jLb fun A=>FQ.f2 Jx 1 d2 J N;linarith only[d5,d4,d2,d7,d3,un,ut,ay,high.eq,high.w5,K,a5,y,y2,I,D,N];rcases hb2 K with D|⟨D,a3⟩|D;linarith only[d5,d4,d2,d7,d9,e1,d3,d8,yn,high.eq,K,a5,y,y2,I,O,b6,D];linarith only[d4,d2,d7,d9,e1,d3,d8,yn,high.eq,K,a5,y,y2,I,O,b6,D,a3];linarith only[d5,d4,d2,d7,d3,d8,yn,high.eq,high.w2,K,a5,y,y2,I,O,b6,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with I|⟨I,O,B,a6,b9,b6⟩;rcases hb3 K with D|⟨D,a3,a8⟩|D;linarith only[d5,d4,d2,e2,e3,d9,e1,d3,un,ut,yn,la,high.eq,K,a5,y,y2,D];linarith only[d2,e2,e0,d9,d3,un,ut,yn,lm,la,high.eq,K,a5,y,y2,D,a3,a8];linarith only[d5,d4,d2,d7,e0,d3,un,ut,yn,lm,high.eq,K,a5,y,y2,I,D];rcases hb3 K with D|⟨D,a3,a8⟩|D;linarith only[d5,d4,d2,d7,d9,e1,d3,d8,yn,high.eq,K,a5,y,y2,I,O,b6,D];linarith only[d2,d7,d3,d8,yn,high.eq,high.w2,K,a5,y,y2,I,O,b6,D,a3,a8];linarith only[d5,d4,d2,d7,d3,d8,yn,high.eq,high.w2,K,a5,y,y2,I,O,b6,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[d5,d4,d2,d7,d9,d3,un,ut,av,yn,lm,la,high.eq,high.w2,K,a5,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLedger65_s4_big_01

section ProofsLedger65_s4_range_01
namespace ProximityPrize.SubmissionBinaryLower


















private def YQ:FQ.R:=.eq QtR QUJ

private abbrev JA:List FQ.C:=[⟨[XeA,Xdt],[1,1]⟩]
private theorem JN:FQ.allOk 1 JA=true:=by decide +kernel
private abbrev JB:List FQ.C:=[⟨[.le Q5 QkT,Qa3,.le Zx3 WN],[1,1,1]⟩,⟨[QbV,VrW,Xfa],[1,1,1]⟩]
private theorem Jp:FQ.allOk 2 JB=true:=by decide +kernel
private abbrev JI:List FQ.C:=[⟨[Wz,XFk,WES,Vro,Vsp,Vuc],[4,8,(-4),1,4,8]⟩]
private theorem JO:FQ.allOk 5 JI=true:=by decide +kernel
private abbrev JJ:List FQ.C:=[⟨[Qk,QvV,QLb,VbQ,Wxv],[4,4,4,1,4]⟩,⟨[Qk,QvV,QLb,Vtt,ZSA],[4,4,4,1,4]⟩,⟨[Qc3,ZRx,QRv,.eq QJW QPQ,ZH,QnH,.le Qhe Zgc],[10,12,(-6),1,(-6),2,10]⟩,⟨[Qc3,ZRx,QRv,Y2,Y3,ZH,QnH],[10,12,(-6),1,10,(-6),2]⟩]
private theorem Ju:FQ.allOk 6 JJ=true:=by decide +kernel
private abbrev JK:List FQ.C:=[⟨[Qa,Qew,.le (.add QJ Q1) QW,Qhj,ZQC,Qax,Vd,.le ZUM Qid],[2,2,1,1,2,(-2),1,2]⟩,⟨[We,Qj,Qp,Qk,QcZ,Zc6,WPJ,Vmz],[4,14,6,2,2,1,4,6]⟩,⟨[Qk,Xe,Qi,Wfe,QkY,Qhj,ZuY,VoW],[3,3,5,6,1,(-1),1,9]⟩,⟨[Qk,Qew,QkY,Qhj,ZQC,Qo8,VoX,Qb2],[3,3,1,3,2,3,3,2]⟩,⟨[Qk,Xe,Wkz,Wfe,Qew,Zdl,Zve,.le QJ Qqo],[3,2,3,4,1,1,3,6]⟩]
private theorem Jj:FQ.allOk 7 JK=true:=by decide +kernel
private abbrev JL:List FQ.C:=[⟨[Qj,Qp,Qo,Qk,Qb8,QLh,Qf9,QiQ,Xdj],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,QLh,Qf9,QiQ,Xdk],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,QLh,QiQ,Vrx,VuA],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,QLh,QiQ,Zuf,ZSS],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qd4,QEL,Qtp,W0z,WOo,WP,QhH,ZeF],[14,4,12,8,(-3),6,6,12]⟩,⟨[Qk,QWQ,Qew,QA7,Qsj,Qk9,Wbn],[3,1,3,1,2,2,1]⟩,⟨[Xo,Qk,Xe,QUs,QA7,Qsj,XFx,Qo8,.le Qid W2V],[3,3,3,1,1,2,1,2,4]⟩,⟨[Qk,Qgw,QEL,Qtp,W0z,WOo,ZeF,Qg3],[12,12,4,12,8,(-3),12,8]⟩,⟨[Qd4,QEL,Qtp,W0z,Zvs,WP,QhH,XfD],[14,4,12,8,3,6,6,12]⟩,⟨[Qk,Qgw,QEL,Qtp,W0z,Zvs,XfD,Qg3],[12,12,4,12,8,3,12,8]⟩]
private theorem Jh:FQ.allOk 8 JL=true:=by decide +kernel
private abbrev JM:List FQ.C:=[⟨[We,Qj,Qp,QM,Qk,QcZ,WaW,Qmo,XEc,Vcf],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[We,Qj,Qp,QM,Qk,QcZ,WaW,Qmo,YQ,WPJ],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,QM,Qk,QcZ,WaW,Qnk,Qmo,YQ,.le Zx3 WD,Vuz],[14,6,2,2,12,6,(-6),1,6,16]⟩,⟨[We,Qj,QM,Qk,WaW,QGk,Qmo,Zc6,WPJ,Zh],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem Jv:FQ.allOk 9 JM=true:=by decide +kernel
private abbrev JC:List FQ.C:=[⟨[Qw,Qk,Wbo,WaW,Qgw,QsG,WOo,ZSk,ZdY,Vu1,XGJ],[19,21,45,80,21,(-40),(-10),1,45,1,100]⟩,⟨[Qw,Qk,Wbo,WaW,Qgw,QsG,Zvs,ZSk,ZdY,VuZ,XGJ],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem Js:FQ.allOk 10 JC=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBb8:MixRules62 .psi 16 ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ 2999:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.q.hc
  have d3:=h.q.hi
  have d4:=h.q.hv.1
  have d5:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨U,l,a7,b8⟩|⟨U,l⟩|⟨U,l⟩|⟨U,l⟩|⟨U,l⟩
  ·rcases uqn (mix) U (by decide) with ⟨I,O,B,a6⟩|⟨I,O,B,a6,b9⟩;linarith only[d2,d3,d4,h.q.hK,h.cz,un,ut,yn,ezr,erz,U,l,b8,a6];linarith only[d2,d3,d4,h.q.hK,un,ut,yn,ezr,erz,U,l,b8,a6,b9]
  ·rcases uhz (mix) U (by decide) with ⟨I,O⟩|⟨I,O,B⟩;linarith only[d2,d5,h.q.he.1,d3,d4,h.cz,un,ut,yn,ezr,erz,U,l,O];linarith only[d2,d5,h.q.he.1,d3,d4,un,ut,yn,ezr,erz,U,l,O,B]
  ·obtain ⟨I,O⟩:=ugc (mix) U (by decide)
   linarith only[d2,d5,d3,d4,h.q.hr,h.cz,un,ut,yn,ezr,erz,U,l,O]
  ·obtain ⟨I,O⟩:=ugT (mix) U (by decide)
   linarith only[d2,d5,d3,d4,h.q.hr,h.cz,un,ut,yn,ezr,erz,U,l,O]
  ·rcases uqo (mix) U (by decide) with ⟨I,O,B⟩|⟨I,O,B⟩|⟨I,O⟩;obtain D|D:=h.byR74 1;exact jLb fun A=>FQ.f6 Ju 0 d4 ez kwz U D;linarith only[d2,d5,d3,h.b0,h.so,h.cz,un,ut,yn,ez,kz,U,l,B,D];linarith only[d2,d5,h.q.he.2,h.q.hK,un,ut,yn,ez,kz,kwz,U,l,O,B];obtain D|D:=h.byR74 3;exact jLb fun A=>FQ.f6 Ju 1 d4 ez kwz I D;linarith only[d2,d5,h.q.he.2,d3,h.b0,h.so,h.cz,un,ut,yn,ez,kz,l,O,D]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.cz
  have d3:=h.q.hL
  have d4:=h.b0
  have d6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨U,l⟩|⟨U,l⟩|⟨U,l,a7⟩|⟨U,l,a7⟩|⟨U,l⟩
  ·rcases ulh (ucN mix hp) U (by decide) with ⟨I,O⟩|⟨I,O,B⟩;rcases hf with D|D;linarith only[d3,d6,h.q.hK,d4,h.so,d2,un,ut,uv,yn,cm,hg,ie,l,O,D];linarith only[d3,d6,h.q.hv.1,h.q.ha,d4,h.so,d2,un,ut,yn,cm,hg,ie,U,l,O,D];rcases hf with D|D;linarith only[d3,d6,d4,h.so,d2,un,ut,uv,yn,cm,hg,ie,U,l,B,D];linarith only[d3,d6,h.q.hv.1,h.q.ha,d4,h.so,d2,un,ut,yn,cm,hg,ie,U,l,B,D]
  ·rcases h.far1 hg more U with I|I
   ·obtain ⟨D,a3,a8⟩:=uet (ucN mix hp) U (by decide)
    rcases hf with J|J;linarith only[d3,d6,d4,h.so,d2,un,ut,uv,yn,cm,hg,ie,U,l,a8,J];linarith only[d3,h.q.hv.1,h.q.hv.2,h.q.ha,d4,h.so,d2,un,ut,yn,cm,hg,ie,U,l,a8,J]
   ·rcases h.bucket hg with D|⟨D,a3⟩|⟨D,a3⟩|⟨D,a3⟩
    ·exact jLb fun A=>FQ.f1 JN 0 I D
    ·obtain ⟨J,Q,V⟩:=uet (ucN mix hp) U (by decide)
     linarith only[d3,h.q.hi,d4,h.so,d2,un,ut,uv,yn,ie,gr,U,l,I,a3,V]
    ·obtain ⟨J,Q,V⟩:=uet (ucN mix hp) U (by decide)
     linarith only[d3,h.q.hi,d4,h.so,d2,un,ut,uv,yn,ie,gr,U,l,D,a3,V]
    ·rcases hf with J|J
     ·obtain ⟨N,a9,b1⟩:=uet (ucN mix hp) U (by decide)
      linarith only[d3,d6,d4,h.so,d2,un,ut,uv,yn,ie,U,l,D,a3,J,b1]
     ·obtain ⟨N,a9,b1⟩:=uet (ucN mix hp) U (by decide)
      linarith only[d3,d6,h.q.hv.1,h.q.ha,d4,h.so,d2,un,ut,yn,ie,U,l,D,a3,J,b1]
  ·rcases umh (ucN mix hp) U (by decide) with ⟨I,O,B⟩|⟨I,O⟩;rcases hf with D|D;linarith only[d6,d4,h.so,d2,un,ut,uv,yn,cm,hg,ie,a7,I,O,B,D];linarith only[h.q.hi,d4,d2,un,ut,av,yn,cm,hg,ie,ef,gr,U,a7,O,B,D];linarith only[d3,h.q.hi,d2,un,ut,uv,yn,cm,ie,gr,her,hw,a7,I,O]
  ·obtain ⟨I,O⟩:=uqh (ucN mix hp) U (by decide)
   linarith only[d3,h.q.hi,d2,un,ut,uv,yn,cm,ie,gr,her,hw,U,a7,O]
  ·obtain ⟨I,O⟩:=uqi (ucN mix hp) U (by decide)
   linarith only[d3,h.q.hi,d2,un,ut,uv,yn,cm,ie,gr,her,hw,U,l,O]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.b0
  have d3:=h.so
  have d4:=h.cz
  have d5:=h.q.hc
  have d6:=h.q.he.2
  have d7:=h.q.ha
  have d8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain K|K:=h.step hg
  ·specialize eqn2 K
   simp only[ubq,psiSpec] at eqn2
   specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨F,S⟩,eqn2⟩|⟨⟨F,S,W,a4⟩,eqn2⟩|⟨⟨F,S,W,a4⟩,eqn2⟩|⟨⟨F,S,W⟩,eqn2⟩
   ·obtain I|I:=nu2
    ·rcases nu with D|D
     ·obtain ⟨J,Q⟩:=eqn2
      linarith only[d5,d6,d8,d7,d2,d3,d4,un,ut,yn,hg,ie,hs,hL,S,I,J,Q]
     ·obtain ⟨J,Q⟩:=eqn2
      linarith only[d5,d6,d2,d3,d4,un,ut,uv,yn,hg,ie,hs,hL,F,S,D,Q]
    ·rcases nu with D|D
     ·obtain ⟨J,Q⟩:=eqn2
      linarith only[d5,d6,d2,d3,d4,un,ut,uv,yn,hg,ie,hs,hL,S,I,J,Q]
     ·obtain ⟨J,Q⟩:=eqn2
      linarith only[d5,d6,d2,d3,d4,un,ut,uv,yn,hg,ie,hs,hL,S,I,J,Q]
   ·obtain I|I:=nu2
    ·rcases nu with D|D
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d5,d6,d8,d7,d2,d3,d4,un,ut,yn,hg,ie,hs,S,a4,I,J,s]
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d5,d6,d2,d3,d4,un,ut,uv,yn,hg,ie,hs,F,S,a4,D,s]
    ·rcases nu with D|D
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d5,d6,d2,d3,d4,un,ut,uv,yn,hg,ie,hs,S,a4,I,J,s]
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d5,d6,d2,d3,d4,un,ut,uv,yn,hg,ie,hs,S,a4,I,J,s]
   ·obtain I|I:=nu2
    ·rcases nu with D|D
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d5,d6,d8,d7,d2,d3,d4,un,ut,yn,hg,ie,hs,S,a4,I,J,s]
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d5,d6,d8,d7,d2,d3,d4,un,ut,yn,hg,ie,hs,S,a4,I,J,s]
    ·rcases nu with D|D
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d5,d6,d8,d7,d2,d3,d4,un,ut,yn,hg,ie,hs,F,S,a4,D,s]
     ·obtain ⟨J,Q,V,s⟩:=eqn2
      linarith only[d5,d6,d2,d3,d4,un,ut,uv,yn,hg,ie,hs,S,a4,I,J,s]
   ·obtain I|I:=nu2
    ·rcases nu with D|D
     ·obtain ⟨J,Q,V⟩:=eqn2
      linarith only[d5,h.q.hi,d7,h.q.hK,d2,d3,d4,un,ut,yn,ie,hs,rv,lmu2,K,W,I,V]
     ·obtain ⟨J,Q,V⟩:=eqn2
      linarith only[d5,h.q.hi,d7,h.q.hK,d2,d3,d4,un,ut,yn,ie,hs,rv,lmu2,K,W,I,V]
    ·rcases nu with D|D
     ·obtain ⟨J,Q,V⟩:=eqn2
      linarith only[d5,h.q.hi,d7,h.q.hK,d2,d3,d4,un,ut,yn,ie,hs,rv,lmu,K,W,D,V]
     ·obtain ⟨J,Q,V⟩:=eqn2
      linarith only[d5,h.q.hi,h.q.hK,d2,d3,d4,un,ut,yn,ie,hs,rv,K,F,W,V]
  ·have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain I|I:=nu2;rcases nu with D|D;linarith only[d6,d8,d7,d2,d3,d4,un,ut,yn,cm,ie,hs,hL,lmu2,K,y2,y,I,D];linarith only[d8,h.q.hv.2,d7,d2,d3,d4,un,ut,yn,cm,ie,hs,lmu2,lmu,K,y2,y,I,D];rcases nu with D|D;linarith only[d7,h.q.hs,d2,d3,d4,re,un,ut,yn,cm,ie,hs,rv,lmu,K,y2,y,I,D];linarith only[h.q.hi,h.q.hs,d2,d3,d4,un,ut,yn,cm,ie,hs,rv,lmu2,K,y2,y,I,D]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d2:=h.cz
  have d3:=h.q.hv.1
  have d4:=h.q.hc
  have d5:=h.pay.pole.1
  have d6:=h.q.hL
  have d7:=h.q.hi
  have d8:=h.b0
  have d9:=h.q.he.1
  have e0:=h.q.hv.2
  have e1:=h.so
  have e2:=h.q.he.2
  have e3:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,a5⟩|⟨K,a5⟩|⟨K,a5⟩
  ·have extra:=mainY K
   simp only[Main,ubq,psiSpec] at extra
   specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,S,W,a4⟩|⟨F,S,W⟩|⟨F,S,W⟩|⟨F,S⟩|⟨F,S,W,a4⟩|⟨F,S,W⟩|⟨F,S,W,_⟩|⟨F,S⟩
   ·exact jLb fun A=>FQ.f8 Jh 0 d3 e0 e3 d8 e1 hg hw high.eq F
   ·exact jLb fun A=>FQ.f8 Jh 1 d3 e0 e3 d8 e1 hg hw high.eq F
   ·obtain ⟨I,O,B⟩:=uqj (extra) F (by decide)
    obtain D|D:=step53 r 15;exact jLb fun A=>FQ.f8 Jh 2 d3 e0 e3 d8 e1 hg high.eq F D;linarith only[d4,e0,d8,e1,d2,un,ut,yn,ie,hw,K,F,S,W,B,D]
   ·obtain ⟨I,O⟩:=uqk (extra) F (by decide)
    obtain D|D:=h.byR74 6;exact jLb fun A=>FQ.f9 Jv 0 e2 d3 e0 e3 d8 e1 hg high.eq F D;obtain J|J:=step53 k 8;linarith only[d4,d6,d3,d8,e1,d2,un,ut,ay,ie,high.eq,K,F,S,O,D,J];rcases h.vCases with N|⟨N,a9,b1,b7,c0,b2⟩;obtain j|j:=step53 r 14;exact jLb fun A=>FQ.f5 JO 0 e3 hg high.eq F J j;obtain o|o:=h.byR74 7;linarith only[d4,d6,d7,d2,un,ut,yn,K,F,S,O,J,N,j,o];linarith only[d4,d6,d9,d7,d8,e1,d2,un,ut,ay,high.eq,K,F,S,O,N,o];obtain j|j:=h.byR74 7;exact jLb fun A=>FQ.f6 Ju 2 e2 hg high.eq F a9 b7 j;exact jLb fun A=>FQ.f7 Jj 0 d7 ie hw high.eq K N a9 j
   ·obtain ⟨I,O,B,a6⟩:=uql (extra) F (by decide)
    obtain D|D:=h.byR74 5;exact jLb fun A=>FQ.f9 Jv 1 e2 d3 e0 e3 d8 e1 hg high.eq F D;obtain J|J:=step53 r 12;exact jLb fun A=>FQ.f9 Jv 2 d3 e3 d8 e1 hg ie high.eq F D J;rcases h.vCases with N|⟨N,a9,b1,b7,c0,b2⟩;obtain j|j:=h.byR74 6;linarith only[d4,d8,e1,d2,un,ut,yn,la,high.eq,K,F,S,a4,a6,J,N,j];linarith only[d4,d9,d7,d8,e1,d2,un,ut,ay,high.eq,K,F,S,a4,a6,N,j];linarith only[d4,e0,d8,e1,d2,d5,yn,hg,ie,high.eq,F,S,a4,a6,N,a9,b2]
   ·obtain ⟨I,O,B⟩:=uqm (extra) F (by decide)
    obtain D|D:=step53 r 10;exact jLb fun A=>FQ.f8 Jh 3 d3 e0 e3 d8 e1 hg high.eq F D;obtain J|J:=h.byR74 5;rcases h.vCases with N|⟨N,a9,b1,b7,c0,b2⟩;obtain j|j:=step53 w 21;obtain o|o:=step53 i 0;exact jLb fun A=>FQ.f9 Jv 3 e2 d3 e3 d8 hg la high.eq F J o;linarith only[d4,d6,d2,un,ut,yn,K,W,I,B,D,J,N,j,o];exact jLb fun A=>FQ.f7 Jj 1 e2 d3 e0 d8 e1 F J j;exact jLb fun A=>FQ.f6 Ju 3 e2 hg high.eq F J a9 b7;obtain N|N:=step53 k 10;linarith only[d4,d6,d3,d8,e1,d2,un,ut,ay,ie,high.eq,K,F,W,B,J,N];rcases h.vCases with j|⟨j,b3,c9,d0,d1,c5⟩;linarith only[d4,d6,d9,d7,d2,un,ut,yn,K,F,W,B,J,N,j];linarith only[d4,d6,d7,d2,d5,yn,ie,high.eq,K,F,W,B,J,j,b3,c5]
   ·obtain ⟨I,O,B,_⟩:=uiO (extra) F (by decide)
    rcases h.vCases with D|⟨D,a3,a8,c2,c3,b4⟩;rcases h.ubv high with ⟨J,Q⟩|⟨J,Q,V,s⟩|⟨J,Q,V,s⟩|⟨J,Q,V,s,b5⟩|⟨J,Q,V,s,b5⟩;linarith only[d4,d9,d2,av,yn,ie,lm,high.eq,high.w2,K,F,S,W,B,D,J];obtain N|N:=h.byR74 5;obtain j|j:=step53 r 10;exact jLb fun A=>FQ.f7 Jj 2 d3 e0 e3 hg lm high.eq Q j;linarith only[d4,e3,d2,d5,ut,yn,high.eq,K,F,S,W,B,D,V,N,j];linarith only[d4,d9,d7,d2,d5,ut,ay,high.eq,K,F,S,W,B,D,Q,N];obtain N|N:=step53 k 13;exact jLb fun A=>FQ.f8 Jh 4 e2 lm high.eq K F D Q N;linarith only[d4,d7,e3,d2,d5,ut,yn,hg,high.eq,F,S,W,B,D,V,N];obtain N|N:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 Jh 5 d3 ay ie lm high.eq Q N;obtain j|j:=step53 p 71;obtain o|o:=step53 w 22;exact jLb fun A=>FQ.f10 Js 0 d9 d3 ya hg ie high.eq F s N j o;obtain a1|a1:=step53 r 12;obtain a0|a0:=step53 e 0;exact jLb fun A=>FQ.f7 Jj 3 d3 ie lm high.eq K o a1 a0;obtain a2|a2:=h.byR74 5;exact jLb fun A=>FQ.f8 Jh 6 e2 d3 e0 ya lm high.eq N o a2;exact jLb fun A=>FQ.f2 Jp 0 a1 a0 a2;obtain a0|a0:=h.byR74 6;linarith only[d4,d2,d5,ut,ay,high.eq,high.w5,K,F,S,W,B,D,V,a1,a0];linarith only[d4,d9,d7,d2,d5,ut,ay,high.eq,high.w5,K,F,S,W,B,D,a0];obtain o|o:=step53 r 11;exact jLb fun A=>FQ.f7 Jj 4 d3 e0 ya hg ie lm N o;obtain a1|a1:=step53 k 13;obtain a0|a0:=step53 e 0;exact jLb fun A=>FQ.f8 Jh 7 d3 ie lm high.eq K F a1 a0;obtain a2|a2:=h.byR74 5;exact jLb fun A=>FQ.f2 Jp 1 e2 o a2;linarith only[d4,d2,d5,ut,ay,high.eq,high.w5,K,F,S,W,B,D,V,a0,a2];linarith only[d4,d9,d7,d2,d5,ut,ay,hg,high.eq,F,S,W,B,D,Q,a1];obtain N|N:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 Jh 5 d3 ay ie lm high.eq Q N;obtain j|j:=step53 p 71;obtain o|o:=step53 w 22;exact jLb fun A=>FQ.f10 Js 0 d9 d3 ya hg ie high.eq F s N j o;obtain a1|a1:=step53 r 12;obtain a0|a0:=step53 e 0;exact jLb fun A=>FQ.f7 Jj 3 d3 ie lm high.eq K o a1 a0;obtain a2|a2:=h.byR74 5;exact jLb fun A=>FQ.f8 Jh 6 e2 d3 e0 ya lm high.eq N o a2;exact jLb fun A=>FQ.f2 Jp 0 a1 a0 a2;obtain a0|a0:=h.byR74 6;linarith only[d4,d2,d5,ut,ay,high.eq,high.w5,K,F,S,W,B,D,V,a1,a0];linarith only[d4,d9,d7,d2,d5,ut,ay,high.eq,high.w5,K,F,S,W,B,D,a0];obtain o|o:=step53 r 11;exact jLb fun A=>FQ.f7 Jj 4 d3 e0 ya hg ie lm N o;obtain a1|a1:=step53 k 13;obtain a0|a0:=step53 e 0;exact jLb fun A=>FQ.f8 Jh 7 d3 ie lm high.eq K F a1 a0;obtain a2|a2:=h.byR74 5;exact jLb fun A=>FQ.f2 Jp 1 e2 o a2;linarith only[d4,d2,d5,ut,ay,high.eq,high.w5,K,F,S,W,B,D,V,a0,a2];linarith only[d4,d9,d7,d2,d5,ut,ay,hg,high.eq,F,S,W,B,D,Q,a1];linarith only[d4,d7,d2,d5,yn,ie,high.eq,high.w2,K,F,S,W,B,D,a3,b4]
   ·rcases se K F with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨I,O⟩:=ued (extra) F (by decide)
     rcases h.vCases with D|⟨D,a3,a8,c2,c3,b4⟩;rcases h.ubv high with ⟨J,Q⟩|⟨J,Q,V,s⟩|⟨J,Q,V,s⟩|⟨J,Q,V,s,b5⟩|⟨J,Q,V,s,b5⟩;linarith only[d4,d6,d9,d2,av,yn,ie,lm,high.eq,high.w2,K,F,y7,O,D,J];obtain N|N:=h.byR74 5;obtain j|j:=step53 r 10;exact jLb fun A=>FQ.f7 Jj 2 d3 e0 e3 hg lm high.eq Q j;linarith only[d6,e3,d2,d5,ut,yn,cm,high.eq,K,F,y7,O,D,V,N,j];linarith only[d4,d6,d9,d7,d2,d5,ut,ay,high.eq,K,F,y7,O,D,Q,N];obtain N|N:=step53 k 17;exact jLb fun A=>FQ.f8 Jh 8 e2 lm high.eq K F D Q N;linarith only[d4,d6,d7,e3,d2,d5,ut,yn,hg,high.eq,eq7,y7,O,D,V,N];obtain N|N:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 Jh 5 d3 ay ie lm high.eq Q N;obtain j|j:=step53 p 231;obtain o|o:=step53 w 22;exact jLb fun A=>FQ.f10 Js 1 d9 d3 ya hg ie high.eq F s N j o;obtain a1|a1:=step53 r 12;obtain a0|a0:=step53 e 0;exact jLb fun A=>FQ.f7 Jj 3 d3 ie lm high.eq K o a1 a0;obtain a2|a2:=h.byR74 5;exact jLb fun A=>FQ.f8 Jh 6 e2 d3 e0 ya lm high.eq N o a2;exact jLb fun A=>FQ.f2 Jp 0 a1 a0 a2;obtain a0|a0:=h.byR74 6;linarith only[d4,d6,d2,d5,ut,ay,high.eq,high.w5,K,F,y7,O,D,V,a1,a0];linarith only[d4,d6,d9,d7,d2,d5,ut,ay,high.eq,high.w5,K,F,y7,O,D,a0];obtain o|o:=step53 r 11;exact jLb fun A=>FQ.f7 Jj 4 d3 e0 ya hg ie lm N o;obtain a1|a1:=step53 k 17;obtain a0|a0:=step53 e 0;exact jLb fun A=>FQ.f8 Jh 9 d3 ie lm high.eq K F a1 a0;obtain a2|a2:=h.byR74 5;exact jLb fun A=>FQ.f2 Jp 1 e2 o a2;linarith only[d4,d6,d2,d5,ut,ay,high.eq,high.w5,K,F,y7,O,D,V,a0,a2];linarith only[d4,d6,d9,d7,d2,d5,ut,ay,hg,high.eq,eq7,y7,O,D,Q,a1];obtain N|N:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 Jh 5 d3 ay ie lm high.eq Q N;obtain j|j:=step53 p 231;obtain o|o:=step53 w 22;exact jLb fun A=>FQ.f10 Js 1 d9 d3 ya hg ie high.eq F s N j o;obtain a1|a1:=step53 r 12;obtain a0|a0:=step53 e 0;exact jLb fun A=>FQ.f7 Jj 3 d3 ie lm high.eq K o a1 a0;obtain a2|a2:=h.byR74 5;exact jLb fun A=>FQ.f8 Jh 6 e2 d3 e0 ya lm high.eq N o a2;exact jLb fun A=>FQ.f2 Jp 0 a1 a0 a2;obtain a0|a0:=h.byR74 6;linarith only[d4,d6,d2,d5,ut,ay,high.eq,high.w5,K,F,y7,O,D,V,a1,a0];linarith only[d4,d6,d9,d7,d2,d5,ut,ay,high.eq,high.w5,K,F,y7,O,D,a0];obtain o|o:=step53 r 11;exact jLb fun A=>FQ.f7 Jj 4 d3 e0 ya hg ie lm N o;obtain a1|a1:=step53 k 17;obtain a0|a0:=step53 e 0;exact jLb fun A=>FQ.f8 Jh 9 d3 ie lm high.eq K F a1 a0;obtain a2|a2:=h.byR74 5;exact jLb fun A=>FQ.f2 Jp 1 e2 o a2;linarith only[d4,d6,d2,d5,ut,ay,high.eq,high.w5,K,F,y7,O,D,V,a0,a2];linarith only[d4,d6,d9,d7,d2,d5,ut,ay,hg,high.eq,eq7,y7,O,D,Q,a1];linarith only[d4,d6,d7,d2,d5,yn,ie,high.eq,high.w2,K,F,y7,O,D,a3,b4]
    ·obtain ⟨I,O⟩:=ued (extra) F (by decide)
     linarith only[d4,d6,d7,d2,un,ut,ay,ie,lm,high.eq,high.w2,high.w5,K,S,ge8,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[d6,d7,d3,d8,e1,d2,un,ut,yn,ie,lm,la,high.w2,K,a5,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 K with I|⟨I,O,B⟩|I;linarith only[d6,e2,d3,d8,e1,d2,un,ut,yn,ie,la,high.eq,K,a5,y,y2,I];linarith only[d9,d7,d8,e1,d2,un,ut,yn,ie,lm,la,K,a5,y,y2,I,O];linarith only[d6,d7,d2,un,ut,ay,ie,lm,high.eq,high.w2,high.w5,K,a5,y,y2,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[d6,d7,d3,e3,d8,e1,d2,un,ut,yn,cm,ie,lm,high.w2,a5,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLedger65_s4_range_01
