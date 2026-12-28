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
section ProofsPointG32Psi63
namespace ProximityPrize.SubmissionBinaryLower



















private def YC:FQ.R:=.le W2x QpY
private def YO:FQ.R:=.eq QQ Qkb
private def YP:FQ.R:=.le WqS QJ
private abbrev J4:List FQ.C:=[⟨[Wa4,QY6],[1,1]⟩,⟨[Zh,Vi],[1,1]⟩]
private theorem JB:FQ.allOk 1 J4=true:=by decide +kernel
private abbrev J5:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QbV,XdK,Vb8],[1,1,1]⟩]
private theorem JG:FQ.allOk 2 J5=true:=by decide +kernel
private abbrev Be:List FQ.C:=[⟨[Wz,WjT,Xdx,ZuX,Xet,ZSE],[2,(-1),(-2),1,1,4]⟩,⟨[WES,Xdx,.le W2x QiB,.le Q5 Wk4,Qb2,Vsg],[4,8,1,4,4,8]⟩]
private theorem JH:FQ.allOk 5 Be=true:=by decide +kernel
private abbrev Bf:List FQ.C:=[⟨[Xo,Qw,QwE,QlY,WP,Qgt,XGu],[7,6,8,2,3,3,12]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Xo,Qk,Xe,Qw,QlY,Zum,Wbk],[5,3,3,3,1,(-4),6]⟩]
private theorem Jt:FQ.allOk 6 Bf=true:=by decide +kernel
private abbrev Bg:List FQ.C:=[⟨[Xo,QkY,Qhj,ZQD,WP,Qgt,XdU,Qqn],[13,2,6,4,3,3,6,6]⟩,⟨[Xo,Qi,QkY,Qhj,Qdm,ZQD,Qgt,WkG],[29,24,7,(-3),3,(-34),12,51]⟩]
private theorem JI:FQ.allOk 7 Bg=true:=by decide +kernel
private abbrev Bh:List FQ.C:=[⟨[Qw,Xe,W0j,Wks,Wku,XGN,Qax,QRw,QCl],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[Qk,QvV,W0j,Wks,XdJ,Qdx,W1S,QD],[93,93,(-10),1,15,98,3,60]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQq],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQr],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qd4,QEL,Qtp,Var,WP,YC,QhH,Vup],[14,4,12,8,6,3,6,12]⟩]
private theorem Jy:FQ.allOk 8 Bh=true:=by decide +kernel
private abbrev Bi:List FQ.C:=[⟨[We,Qj,Qp,QM,Qk,QcZ,Q6i,Qmo,WEJ,W1D],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,QM,Qk,QcZ,Q6i,Qnk,Qmo,WEJ,WxG,XFA],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[Qd4,WeT,YO,WP,YC,XeZ,Xe7,YP,.le QF QbD,VcS],[168,(-44),(-88),84,9,4,4,124,8,164]⟩,⟨[Qd4,WeT,YO,WP,YC,XeZ,Xe7,YP,VcS,.le QF QkI],[168,(-44),(-88),84,9,4,4,124,164,8]⟩]
private theorem JC:FQ.allOk 9 Bi=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCXd:MixRules62 .psi 32 ⟨17773454,17773354,-16694470,4527347,9266448,-13793195,-3155729,0,143519,50,250950,1618444,-4647349,20,410616,0,166709⟩ 250758:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.hc
  have d9:=h.q.hL
  have e0:=h.cz
  have e1:=h.bi
  have e2:=h.q.hv.1
  have e3:=h.q.hi
  have e4:=h.pay.pole.1
  have e5:=h.pay.pos
  have e6:=h.q.he.1
  have e7:=h.q.he.2
  have e8:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,Q,b2,c1⟩|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩
  ·rcases uqn (mix) J (by decide) with ⟨I,N,W,a2⟩|⟨I,N,W,a2,b6⟩;linarith only[d8,e3,e2,h.q.hs,h.so,e0,e5,e4,un,ezr,erz,J,Q,c1,a2];linarith only[d8,e3,e2,h.q.hs,h.so,e5,e4,un,ezr,erz,J,Q,c1,a2,b6]
  ·rcases uhz (mix) J (by decide) with ⟨I,N⟩|⟨I,N,W⟩
   ·rcases h.noGPay with F|⟨F,a0⟩|F
    ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩;linarith only[d8,d9,e6,e2,e8,e1,e0,e5,un,ezr,erz,J,Q,N,F,K];linarith only[d8,d9,e2,h.q.hv.2,h.so,e0,h.limit,e5,ut,ez,J,Q,N,F,D,K];linarith only[d8,d9,e6,e2,h.q.hr,e1,e0,h.limit,ut,erz,J,Q,N,F,D,S];linarith only[d8,d9,e2,e1,e0,h.limit,e4,un,ez,ezr,erz,J,Q,N,F,S];linarith only[d8,d9,e2,h.q.hr,e1,e0,re,ut,erz,J,Q,N,F,D,l,S];linarith only[d8,d9,e2,e1,e0,h.limit,e4,un,ez,ezr,erz,J,Q,N,F,S];linarith only[d8,d9,e2,e1,e0,h.limit,e4,un,ez,ezr,erz,J,Q,N,F,S]
    ·linarith only[d8,d9,e6,e2,e8,e1,e0,e5,h.pay.floor,un,ezr,erz,J,Q,N,a0]
    ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩
     ·linarith only[d8,d9,e6,e2,e8,e1,e0,av,ez,ezr,erz,J,Q,N,F,K]
     ·linarith only[d8,d9,e7,e3,e1,e0,h.limit,e4,un,ez,ezr,J,Q,N,F,K]
     ·linarith only[d8,d9,e6,e3,e2,h.q.hr,e1,e0,h.limit,ut,erz,J,Q,N,D,S]
     ·linarith only[d8,d9,e7,e3,e2,e1,e0,h.limit,e4,un,ezr,erz,J,Q,N,S]
     ·linarith only[d8,d9,e3,e2,e8,e1,e0,re,ut,erz,J,Q,N,D,l,S]
     ·obtain O|O:=step53 p 62
      ·rcases h.vCases with B|⟨B,a3,a8,b3,c4,c5⟩
       ·obtain o|o:=step53 w 0;linarith only[d8,d9,h.q.hr,e1,e0,re,ut,J,Q,N,F,D,S,O,B,o];obtain a1|a1:=step53 e 0;linarith only[d8,d9,h.q.hv.2,e1,e0,h.limit,ut,J,Q,N,D,S,O,B,o,a1];linarith only[d8,d9,e2,e1,e0,ut,ez,erz,J,Q,N,F,D,S,O,a1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv B
        exact jLb fun A=>FQ.f8 Jy 0 e6 h.q.hv.2 J F S O B a3 vr
      ·obtain B|B:=step53 a 2;obtain o|o:=ubS (ubj a) (by decide) 0;linarith only[d8,d9,e3,e2,h.q.hr,e1,e0,e4,un,ay,ezr,erz,J,Q,N,S,o];linarith only[d8,d9,e3,e1,e0,e4,h.oddLimit,re,un,ezr,erz,J,Q,N,S,B,o];obtain o|o:=step53 e 0;linarith only[d8,d9,e1,e0,h.limit,ut,erz,J,Q,N,F,D,S,O,B,o];obtain a1|a1:=step53 p 88;obtain a9|a9:=step53 w 0;exact jLb fun A=>FQ.f8 Jy 1 e2 ez J F B o a1 a9;linarith only[d8,d9,e2,e1,e0,ut,ez,erz,J,Q,N,F,D,S,o,a9];linarith only[d8,d9,e3,e1,e0,re,ut,ez,erz,J,Q,N,D,o,a1]
     ·obtain O|O:=step53 k 8;linarith only[d8,d9,e2,e1,e0,h.limit,e4,un,ez,ezr,erz,J,Q,N,S,O];obtain B|B:=step53 p 87;obtain o|o:=step53 a 2;linarith only[d8,d9,e2,e1,e0,e4,un,ezr,J,Q,N,F,S,O,B,o];linarith only[d8,d9,e7,e1,e0,ut,ez,erz,J,Q,N,F,D,O,B,o];obtain o|o:=step53 a 2;linarith only[d8,d9,e3,e2,e1,e0,e4,un,ezr,J,Q,N,F,S,O,o];obtain a1|a1:=step53 p 88;obtain a9|a9:=step53 r 1;linarith only[d8,d9,e1,e0,e4,un,ez,ezr,J,Q,N,F,O,o,a1,a9];linarith only[d8,d9,e7,e3,e1,e0,ut,ez,erz,J,Q,N,D,B,a9];linarith only[d8,d9,e7,e3,e2,e1,e0,e4,un,ezr,erz,Q,N,O,a1]
   ·linarith only[d8,d9,e6,e2,e8,e1,e5,e4,h.pay.floor,un,ezr,erz,J,Q,N,W]
  ·obtain ⟨I,N⟩:=ugc (mix) J (by decide)
   rcases h.noGPay with F|⟨F,a0⟩|F;linarith only[d8,d9,e6,e2,e1,e0,e5,um,ut,ez,az,hz.hw,J,Q,N,F];linarith only[d8,d9,e2,e8,e1,e0,h.pay.floor,un,ez,ezr,erz,hz.hw,J,Q,N,a0];linarith only[d8,d9,e2,e8,e1,e0,ut,av,ez,ezr,erz,hz.hw,J,Q,N,F]
  ·obtain ⟨I,N⟩:=ugT (mix) J (by decide)
   linarith only[d8,d9,e6,e2,e1,e0,h.pay.floor,um,rb,ez,ezr,erz,az,J,Q,N]
  ·rcases uqo (mix) J (by decide) with ⟨I,N,W⟩|⟨I,N,W⟩|⟨I,N⟩;linarith only[d8,d9,e7,e3,h.so,e0,e5,ut,uk,ez,kz,kwz,J,Q,W];linarith only[d8,d9,e7,e3,h.so,e5,ut,uk,ez,kz,kwz,J,Q,N,W];linarith only[d8,d9,e7,e3,h.so,e0,e5,ut,uk,ez,kz,kwz,Q,I,N]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.he.2
  have d9:=h.q.hi
  have e0:=h.cz
  have e1:=h.q.hL
  have e2:=h.b0
  have e3:=h.so
  have e4:=h.pay.pos
  have e5:=h.q.hv.2
  have e6:=h.pay.pole.1
  have e7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,Q⟩|⟨J,Q⟩|⟨J,Q,b2⟩|⟨J,Q,b2⟩|⟨J,Q⟩
  ·rcases hf with I|I;rcases ulh (ucN mix hp) J (by decide) with ⟨F,a0⟩|⟨F,a0,a7⟩;linarith only[e1,d8,d9,e5,e2,e3,e0,e4,e6,un,uk,cm,hg,Q,I,a0];linarith only[e1,d8,d9,e2,e3,e0,e4,e6,un,uv,cm,hg,Q,I,F,a7];rcases ulh (ucN mix hp) J (by decide) with ⟨F,a0⟩|⟨F,a0,a7⟩;linarith only[e1,d8,d9,e7,e2,e3,e0,e4,e6,un,av,cm,hg,J,Q,I,a0];linarith only[e1,d8,d9,e7,e2,e3,e0,e4,ut,av,yn,ya,cm,hg,J,Q,I,a7]
  ·rcases h.far1 hg more J with I|I
   ·obtain ⟨F,a0,a7⟩:=uet (ucN mix hp) J (by decide)
    rcases hf with D|D;linarith only[e1,d8,d9,e2,e3,e0,e4,e6,un,uv,cm,hg,J,Q,a7,D];linarith only[e1,d8,d9,e7,e2,e3,e0,e4,un,ut,av,cm,hg,J,Q,a7,D]
   ·rcases hf with F|F
    ·rcases h.bucket hg with D|⟨D,K⟩|⟨D,K⟩|⟨D,K⟩
     ·exact jLb fun A=>FQ.f1 JB 0 I D
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e1,d8,d9,e5,e2,e3,e0,e4,ut,uv,J,Q,I,F,K,a5]
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e1,d8,d9,e5,e2,e3,e0,e4,ut,uv,J,Q,F,D,K,a5]
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e1,d8,d9,e2,e3,e0,e4,e6,un,uv,J,Q,F,D,K,a5]
    ·rcases h.bucket hg with D|⟨D,K⟩|⟨D,K⟩|⟨D,K⟩
     ·exact jLb fun A=>FQ.f1 JB 0 I D
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e1,d8,d9,e7,e2,e3,e0,e4,e6,un,av,J,Q,I,F,K,a5]
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e1,d8,d9,e7,e2,e3,e0,e4,e6,un,av,J,Q,F,D,K,a5]
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e1,d8,d9,e7,h.q.ha,e2,e3,e0,e4,ut,av,J,Q,F,D,K,a5]
  ·rcases umh (ucN mix hp) J (by decide) with ⟨I,N,W⟩|⟨I,N⟩;linarith only[d8,d9,e5,e2,e3,e0,e4,ut,uv,cm,gr,her,J,b2,N,W];linarith only[e1,d8,d9,e5,h.bi,e0,h.pay.floor,ut,uv,av,cm,gr,her,hw,b2,I,N]
  ·obtain ⟨I,N⟩:=uqh (ucN mix hp) J (by decide)
   linarith only[e1,d8,d9,e5,h.bi,e0,h.pay.floor,ut,uv,av,cm,gr,her,hw,J,b2,N]
  ·obtain ⟨I,N⟩:=uqi (ucN mix hp) J (by decide)
   linarith only[e1,d8,d9,e5,h.bi,e0,h.pay.floor,ut,uv,av,cm,gr,her,hw,J,Q,N]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.he.2
  have d9:=h.cz
  have e0:=h.pay.pos
  have e1:=h.so
  have e2:=h.q.hi
  have e3:=h.q.hc
  have e4:=h.pay.pole.1
  have e5:=h.q.ha
  have e6:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain V|V:=h.step hg
  ·specialize eqn2 V
   simp only[ubq,psiSpec] at eqn2
   specialize eqn V
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨U,j⟩,eqn2⟩|⟨⟨U,j,s,a6⟩,eqn2⟩|⟨⟨U,j,s,a6⟩,eqn2⟩|⟨⟨U,j,s⟩,eqn2⟩
   ·obtain I|I:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,K⟩:=eqn2
      linarith only[e3,d8,e2,e6,e5,e1,d9,e0,ut,av,hg,hk,hs,hL,j,I,D,K]
     ·obtain ⟨D,K⟩:=eqn2
      linarith only[e3,d8,e2,e1,d9,e0,e4,un,uv,hg,hk,hs,hL,U,j,F,K]
    ·rcases nu with F|F
     ·obtain ⟨D,K⟩:=eqn2
      linarith only[e3,d8,e2,e1,d9,e0,e4,un,uv,hg,hk,hs,hL,j,I,D,K]
     ·obtain ⟨D,K⟩:=eqn2
      linarith only[e3,d8,e2,e1,d9,e0,e4,un,uv,hg,hk,hs,hL,j,I,D,K]
   ·obtain I|I:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e3,d8,e2,e6,e5,e1,d9,e0,ut,av,hg,hk,hs,j,a6,I,D,S]
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e3,d8,e2,e1,d9,e0,e4,un,uv,hg,hk,hs,U,j,a6,F,S]
    ·rcases nu with F|F
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e3,d8,e2,e1,d9,e0,e4,un,uv,hg,hk,hs,j,a6,I,D,S]
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e3,d8,e2,e1,d9,e0,e4,un,uv,hg,hk,hs,j,a6,I,D,S]
   ·obtain I|I:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e3,d8,e2,e6,e5,e1,d9,e0,ut,av,hg,hk,hs,j,a6,I,D,S]
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e3,d8,e2,e6,e5,e1,d9,e0,ut,av,hg,hk,hs,j,a6,I,D,S]
    ·rcases nu with F|F
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e3,d8,e2,e6,e5,e1,d9,e0,ut,av,hg,hk,hs,U,j,a6,F,S]
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e3,d8,e2,e1,d9,e0,e4,un,uv,hg,hk,hs,j,a6,I,D,S]
   ·obtain I|I:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,K,l⟩:=eqn2
      linarith only[e3,d8,e2,e1,d9,e0,re,un,ut,av,hk,hs,rv,lmu2,V,s,I,l]
     ·obtain ⟨D,K,l⟩:=eqn2
      linarith only[e3,d8,e2,e1,d9,e0,re,un,ut,av,hk,hs,rv,lmu2,V,s,I,l]
    ·rcases nu with F|F
     ·obtain ⟨D,K,l⟩:=eqn2
      linarith only[e3,d8,e2,e1,d9,e0,re,un,ut,av,hk,hs,rv,lmu,V,s,F,l]
     ·obtain ⟨D,K,l⟩:=eqn2
      rcases h.vCases with O|⟨O,a4,a5,c7,c8,c2⟩
      ·obtain B|B:=step53 k 0;rcases h.uCases with o|⟨o,b7,d2,c9,d3⟩;obtain a1|a1:=step53 i 0;linarith only[e3,e6,h.b0,e1,d9,e0,e4,un,ue,hk,V,U,s,l,B,a1];linarith only[e3,d8,e1,d9,e0,e4,re,hk,hs,V,U,s,l,O,o,a1];linarith only[e3,d8,h.bi,d9,e0,uk,hk,V,U,s,l,O,B,o,b7,c9];linarith only[e3,d8,e2,h.bi,d9,e0,re,ut,ue,hk,V,U,s,l,O,B]
      ·have vr:=hv O
       rcases uca nuq2 with B|⟨B,a3⟩;linarith only[e3,d8,e2,h.b0,e1,d9,e0,e4,hs,V,U,s,I,l,O,c2,B];obtain o|o:=h.byR74 0;exact jLb fun A=>FQ.f2 JG 0 d8 vr o;linarith only[e3,d8,e2,h.b0,e1,d9,e0,e4,hs,V,U,s,l,O,c2,o]
  ·have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain I|I:=nu2;rcases nu with F|F;linarith only[d8,e2,e6,e5,e1,d9,e0,ut,av,cm,hk,hs,hL,lmu2,V,y2,y,I,F];linarith only[d8,e2,e5,e1,d9,e0,re,un,ut,av,cm,hk,hs,lmu2,V,y2,y,I,F];rcases nu with F|F;linarith only[d8,e2,e5,e1,d9,e0,re,un,ut,av,cm,hk,hs,lmu,V,y2,y,I,F];linarith only[d8,e2,e1,d9,e0,ut,uv,ue,cm,hk,hs,rv,lmu2,V,y2,y,I,F]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.he.2
  have d9:=h.cz
  have e0:=h.q.hL
  have e1:=h.bi
  have e2:=h.q.hi
  have e3:=h.q.hc
  have e4:=h.pay.pos
  have e5:=h.q.ha
  have e6:=h.b0
  have e7:=h.q.hv.1
  have e8:=h.so
  have e9:=h.q.hv.2
  have f0:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,b1⟩|⟨V,b1⟩|⟨V,b1⟩
  ·have extra:=mainY V
   simp only[Main,ubq,psiSpec] at extra
   specialize one V
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨U,j,s,a6⟩|⟨U,j,s⟩|⟨U,j,s⟩|⟨U,j⟩|⟨U,j,s,a6⟩|⟨U,j,s⟩|⟨U,j,s,_⟩|⟨U,j⟩
   ·exact jLb fun A=>FQ.f8 Jy 2 e7 e9 e5 e6 e8 hg hw high.eq U
   ·exact jLb fun A=>FQ.f8 Jy 3 e7 e9 e5 e6 e8 hg hw high.eq U
   ·obtain ⟨I,N,W⟩:=uqj (extra) U (by decide)
    linarith only[e3,d8,e7,e6,e8,d9,e4,ut,av,hg,la,hw,high.eq,U,j,s,W]
   ·obtain ⟨I,N⟩:=uqk (extra) U (by decide)
    rcases h.uCases with F|⟨F,a0,a7,b4,b8⟩;linarith only[e3,e0,d8,e2,e7,e5,e6,d9,e4,f0,hg,la,high.eq,U,j,N,F];linarith only[e3,e0,d8,e2,e7,e6,e8,d9,e4,um,hg,high.eq,U,j,N,a0,a7]
   ·obtain ⟨I,N,W,a2⟩:=uql (extra) U (by decide)
    linarith only[e3,d8,e2,e7,e6,e8,d9,e4,ut,av,hg,la,high.eq,U,j,a6,a2]
   ·obtain ⟨I,N,W⟩:=uqm (extra) U (by decide)
    rcases h.uCases with F|⟨F,a0,a7,b4,b8⟩;obtain D|D:=step53 r 22;obtain O|O:=h.byR74 10;exact jLb fun A=>FQ.f9 JC 0 d8 e7 e9 e5 e6 e8 hg high.eq U O;exact jLb fun A=>FQ.f9 JC 1 e7 e5 e6 e8 hg ie high.eq U D O;rcases h.vCases with O|⟨O,a4,a5,c7,c8,c2⟩;linarith only[e3,e0,d8,e2,e6,e8,d9,e4,f0,V,U,s,W,F,D,O];linarith only[e3,e0,d8,e2,e6,e8,d9,e4,f0,hg,high.eq,U,s,W,F,O,a4];linarith only[e3,e0,d8,e2,e7,e6,e8,d9,e4,um,hg,high.eq,U,s,W,a0,a7]
   ·obtain ⟨I,N,W,_⟩:=uiO (extra) U (by decide)
    rcases h.vCases with F|⟨F,a0,a7,b4,b8,c6⟩;rcases h.ubv high with ⟨D,K⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S,b5⟩|⟨D,K,l,S,b5⟩;linarith only[e3,d8,e5,e1,d9,e4,h.pay.floor,av,lm,high.eq,V,U,j,s,W,F,K];obtain O|O:=step53 p 53;linarith only[e3,d8,e7,e9,e1,d9,ut,high.eq,V,U,j,s,W,D,K,S,O];obtain B|B:=step53 b 0;obtain o|o:=step53 i 0;linarith only[e3,e5,d9,ut,lm,high.eq,V,U,j,s,W,F,D,l,S,B,o];linarith only[e3,d8,e5,d9,ut,lm,high.eq,V,U,j,s,W,F,D,O,B,o];linarith only[e3,d8,e5,e1,d9,ut,lm,high.eq,V,U,j,s,W,F,D,O,B];obtain O|O:=step53 r 21;exact jLb fun A=>FQ.f6 Jt 0 d8 e5 hg lm F K O;obtain B|B:=h.byR74 10;exact jLb fun A=>FQ.f2 JG 1 d8 O B;linarith only[e3,d8,e2,e1,d9,ut,lm,high.w5,V,U,j,s,W,F,D,S,B];linarith only[e3,e9,e1,d9,ut,ie,lm,high.eq,V,U,j,s,W,F,D,K,S];linarith only[e3,e9,e1,d9,ut,ie,lm,high.eq,V,U,j,s,W,F,D,K,S];rcases h.ubv high with ⟨D,K⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S,b5⟩|⟨D,K,l,S,b5⟩;exact jLb fun A=>FQ.f1 JB 1 b8 D;linarith only[e3,d8,e2,e1,d9,f0,high.eq,high.w2,V,U,j,s,W,F,a0,c6,S];exact jLb fun A=>FQ.f6 Jt 1 d8 e2 high.w2 F a0 l;exact jLb fun A=>FQ.f6 Jt 2 ie high.w2 F a0 K;exact jLb fun A=>FQ.f6 Jt 2 ie high.w2 F a0 K
   ·rcases se V U with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨I,N⟩|⟨I,N,W,a2⟩|⟨I,N,W,a2⟩|⟨I,N,W,a2,b6⟩|⟨I,N,W,a2,b6⟩
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e3,e0,d8,e1,d9,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,V,U,y7,N,a0]
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e3,e0,d8,e7,e5,e1,d9,ut,high.eq,high.w2,V,U,y7,I,W,a2,a0]
     ·rcases h.vCases with F|⟨F,a0,a7,b4,b8,c6⟩
      ·obtain ⟨D,K⟩:=ued (extra) U (by decide)
       linarith only[e3,e0,d8,e2,e1,d9,ut,yn,ya,lm,high.eq,V,U,y7,I,a2,F,K]
      ·exact jLb fun A=>FQ.f6 Jt 3 d8 e2 high.w2 W F a0
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e3,e0,e9,e1,d9,ut,ie,lm,high.eq,V,U,y7,I,N,W,a2,a0]
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e3,e0,d8,e1,d9,ut,ie,lm,high.eq,V,U,y7,I,N,W,a2,a0]
    ·rcases h.ubv high with ⟨I,N⟩|⟨I,N,W,a2⟩|⟨I,N,W,a2⟩|⟨I,N,W,a2,b6⟩|⟨I,N,W,a2,b6⟩
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e3,e0,d8,e1,d9,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,V,j,ge8,N,a0]
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e3,e0,d8,e7,e5,e1,d9,ut,high.eq,high.w2,V,j,ge8,I,W,a2,a0]
     ·rcases h.vCases with F|⟨F,a0,a7,b4,b8,c6⟩
      ·obtain ⟨D,K⟩:=ued (extra) U (by decide)
       linarith only[e3,e0,d8,e2,e5,e1,d9,ut,lm,high.eq,V,j,ge8,I,a2,F,K]
      ·exact jLb fun A=>FQ.f6 Jt 3 d8 e2 high.w2 W F a0
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e3,e0,d8,e1,d9,ut,ie,lm,high.eq,V,j,ge8,I,N,W,a2,a0]
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e3,e0,e9,e1,d9,ut,ie,lm,high.eq,V,j,ge8,I,N,W,a2,a0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with I|⟨I,N,W,a2,b6,d0⟩;rcases hb2 V with F|⟨F,a0⟩|F;linarith only[e0,d8,e2,e7,e6,e8,d9,e4,ut,av,la,high.eq,V,b1,y,y2,F];linarith only[d8,e2,e7,e6,e8,d9,e4,ut,av,la,high.eq,V,b1,y,y2,F,a0];rcases h.ubv high with ⟨D,K⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S,b5⟩|⟨D,K,l,S,b5⟩;obtain O|O:=step53 k 45;linarith only[e0,d8,e5,e1,d9,e4,av,lm,high.eq,V,b1,y,y2,I,F,K,O];linarith only[e0,d8,e2,e5,e1,d9,e4,av,lm,high.eq,V,b1,y,y2,I,K,O];obtain O|O:=h.byR74 20;exact jLb fun A=>FQ.f6 Jt 4 d8 e7 e9 e5 lm V O;obtain B|B:=step53 k 45;obtain o|o:=step53 a 0;obtain a1|a1:=step53 r 42;exact jLb fun A=>FQ.f5 JH 0 e5 high.eq V K O a1;exact jLb fun A=>FQ.f5 JH 1 high.eq V F B o a1;linarith only[e0,e1,d9,e4,ut,high.eq,V,b1,y,y2,I,F,D,K,l,B,o];obtain o|o:=step53 p 34;linarith only[e0,d8,e1,d9,ut,high.eq,V,b1,y,y2,I,F,D,l,S,B,o];linarith only[e0,d8,e2,e5,e1,d9,ut,V,b1,y,y2,I,D,l,O,B,o];obtain O|O:=step53 k 45;exact jLb fun A=>FQ.f8 Jy 4 d8 lm high.eq V I F K O;obtain B|B:=step53 p 32;obtain o|o:=step53 w 85;exact jLb fun A=>FQ.f9 JC 2 d8 high.eq V I F l S O B o;obtain a1|a1:=h.byR74 21;exact jLb fun A=>FQ.f7 JI 0 d8 lm high.eq V I K o a1;linarith only[e0,d8,e2,e1,d9,e4,ut,high.w5,V,b1,y,y2,I,D,O,a1];obtain o|o:=step53 r 42;exact jLb fun A=>FQ.f7 JI 1 d8 e5 lm high.eq high.w2 V K o;obtain a1|a1:=step53 w 85;obtain a9|a9:=step53 p 34;exact jLb fun A=>FQ.f9 JC 3 d8 high.eq V I F l S O a1 a9;linarith only[e0,d8,e2,e1,d9,ut,V,b1,y,y2,I,D,O,o,a1,a9];linarith only[e0,d8,e2,e1,d9,ut,lm,high.eq,V,b1,y,y2,I,D,O,B,a1];linarith only[e0,e9,e1,d9,ut,ie,lm,high.eq,V,b1,y,y2,I,F,D,K,S];linarith only[e0,e9,e1,d9,ut,ie,lm,high.eq,V,b1,y,y2,I,F,D,K,S];rcases hb2 V with F|⟨F,a0⟩|F;linarith only[e0,d8,e2,e6,e8,d9,e4,f0,high.eq,V,b1,y,y2,I,N,d0,F];linarith only[d8,e2,e6,e8,d9,e4,f0,high.eq,V,b1,y,y2,I,N,d0,F,a0];rcases h.ubv high with ⟨D,K⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S,b5⟩|⟨D,K,l,S,b5⟩;exact jLb fun A=>FQ.f1 JB 1 b6 D;linarith only[e0,d8,e2,e1,d9,f0,high.eq,high.w2,V,b1,y,y2,I,N,d0,F,S];exact jLb fun A=>FQ.f6 Jt 1 d8 e2 high.w2 I N l;exact jLb fun A=>FQ.f6 Jt 2 ie high.w2 I N K;exact jLb fun A=>FQ.f6 Jt 2 ie high.w2 I N K
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 V with I|⟨I,N,W⟩|I;linarith only[e0,d8,e2,e7,e6,e8,d9,e4,ut,av,la,high.eq,V,b1,y,y2,I];linarith only[d8,e2,e7,e6,d9,e4,ut,av,lm,la,high.eq,V,b1,y,y2,I,N];linarith only[e0,d8,e1,d9,e4,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,V,b1,y,y2,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[e0,d8,e2,e6,d9,e4,un,ut,av,lm,la,high.eq,high.w2,V,b1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPointG32Psi63

section ProofsPointG32Aux63
namespace ProximityPrize.SubmissionBinaryLower



















private def YF:FQ.R:=.le WN Qr1

private def YK:FQ.R:=.eq Qqq Qkb
private abbrev JJ:List FQ.C:=[⟨[Vi,Zh],[1,1]⟩,⟨[Wa4,QY6],[1,1]⟩,⟨[Zh,Vi],[1,1]⟩]
private theorem Ju:FQ.allOk 1 JJ=true:=by decide +kernel
private abbrev JK:List FQ.C:=[⟨[Zh,Qtw,QGC],[2,1,1]⟩,⟨[QbV,.le WQg Q5,YF],[1,1,1]⟩,⟨[QbV,Vi,Qgx],[1,1,1]⟩,⟨[QbV,Vsa,VtJ],[1,1,1]⟩]
private theorem Jx:FQ.allOk 2 JK=true:=by decide +kernel
private abbrev JY:List FQ.C:=[⟨[QbV,ZdU,.le QJ Q5,.le ZTv QNv,.le QbK QH,YF],[2,2,1,1,1,2]⟩,⟨[ZdU,QyT,ZRa,Qkr,QmO,.le QI QFd],[12,1,6,(-6),2,10]⟩,⟨[Qj,Qk,WaQ,Qdx,Zh,Qb2],[4,1,1,1,3,2]⟩]
private theorem Jz:FQ.allOk 5 JY=true:=by decide +kernel
private abbrev JZ:List FQ.C:=[⟨[Qk,QvV,QLb,Vtv,ZSA],[4,4,4,1,4]⟩,⟨[Qc3,QwE,QRv,X96,W1x,ZH,QnH],[10,12,(-6),1,10,(-6),2]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩]
private theorem Jv:FQ.allOk 6 JZ=true:=by decide +kernel
private abbrev J0:List FQ.C:=[⟨[Qj,Qp,Qk,QcZ,Qnk,Wj5,.eq QtR Qkb,.le XKn WD],[14,4,2,2,2,6,1,2]⟩]
private theorem J3:FQ.allOk 7 J0=true:=by decide +kernel
private abbrev J1:List FQ.C:=[⟨[Qw,Xe,W0j,Wks,Wku,XGN,Qax,QRw,QCl],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[Qk,QvV,W0j,Wks,XdJ,Qdx,W1S,QD],[93,93,(-10),1,15,98,3,60]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQq],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,Qf9,QiQ,ZQr],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qud,QiQ,YK,.le QW QnK],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,Qp,Qk,Qb8,Qud,Qf9,QiQ,YK,WO2],[14,6,2,2,2,5,(-1),1,1]⟩]
private theorem Js:FQ.allOk 8 J1=true:=by decide +kernel
private abbrev J2:List FQ.C:=[⟨[We,Qj,Qp,QM,Qk,QcZ,Q6i,Qmo,WEJ,W1D],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qj,QM,Qk,QcZ,Q6i,Qnk,Qmo,WEJ,WxG,XFA],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[Xe,Qgw,WeT,WET,.eq QpY ZgA,.le (.sub (.sub (.sub (.sub (.add Xi5 Zf3) QlH) QnK) WQV) (.mul 20 (.sub Zwz Q9))) V5,VnA,.le QF (.k 79),Qax,QRw],[2,40,40,80,(-10),1,40,2,(-42),30]⟩]
private theorem JA:FQ.allOk 9 J2=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCXb:MixRules62 .aux 32 ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ 310753:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.hc
  have d9:=h.b0
  have e0:=h.q.hL
  have e1:=h.cz
  have e2:=h.pay.pole.1
  have e3:=h.q.hi
  have e4:=h.pay.pos
  have e5:=h.q.hv.1
  have e6:=h.q.he.2
  have e8:=h.q.hr
  have e9:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,Q,b2,c1⟩|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩
  ·rcases uqn (mix) J (by decide) with ⟨I,N,W,a2⟩|⟨I,N,W,a2,b6⟩;linarith only[d8,e3,d9,h.so,e1,e4,e2,un,ue,ezr,erz,J,Q,c1,a2];linarith only[d8,e3,d9,h.so,e4,e2,un,ue,ezr,erz,J,Q,c1,a2,b6]
  ·rcases uhz (mix) J (by decide) with ⟨I,N⟩|⟨I,N,W⟩
   ·rcases h.noGPay with F|⟨F,a0⟩|F
    ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩;linarith only[d8,e0,e9,e5,e8,d9,e1,e4,av,ezr,erz,J,Q,N,F,K];linarith only[d8,e0,e9,e5,d9,e1,h.limit,e4,ut,ez,J,Q,N,F,D,K];linarith only[d8,e0,e9,e5,e8,d9,e1,h.limit,ut,erz,J,Q,N,F,D,S];linarith only[d8,e0,d9,e1,h.limit,e2,re,ut,ez,ezr,erz,J,Q,N,F,S];linarith only[d8,e0,e5,e8,d9,e1,e2,ut,ezr,erz,J,Q,N,F,l,S];linarith only[d8,e0,d9,e1,h.limit,e2,re,ut,ez,ezr,erz,J,Q,N,F,S];linarith only[d8,e0,d9,e1,h.limit,e2,re,ut,ez,ezr,erz,J,Q,N,F,S]
    ·linarith only[d8,e0,e9,e5,e8,d9,e1,e4,h.pay.floor,av,ezr,erz,J,Q,N,a0]
    ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩
     ·linarith only[d8,e0,e9,e5,e8,d9,e1,av,ez,ezr,erz,J,Q,N,F,K]
     ·linarith only[d8,e0,e6,e3,d9,e1,h.limit,e2,un,ez,ezr,J,Q,N,F,K]
     ·linarith only[d8,e0,e9,e3,e5,e8,d9,e1,h.limit,ut,erz,J,Q,N,D,S]
     ·linarith only[d8,e0,e3,d9,e1,h.limit,e2,un,ue,ez,ezr,erz,J,Q,N,S]
     ·linarith only[d8,e0,e5,h.q.ha,d9,e1,re,ut,ue,erz,J,Q,N,D,l,S]
     ·obtain O|O:=ubS (ubj a) (by decide) 0
      ·linarith only[d8,e0,e3,e8,d9,e1,e2,un,ue,ay,ezr,J,Q,N,F,S,O]
      ·obtain B|B:=step53 p 62
       ·rcases h.vCases with o|⟨o,b7,d2,c9,d3,d4⟩
        ·obtain a1|a1:=step53 r 0;linarith only[d8,e0,d9,e1,h.oddLimit,re,ut,ar,J,Q,N,F,D,S,O,o,a1];linarith only[d8,e0,e5,d9,e1,ut,ez,erz,J,Q,N,F,D,S,B,a1]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
         exact jLb fun A=>FQ.f8 Js 0 e9 h.q.hv.2 J F S B o b7 vr
       ·obtain o|o:=step53 a 2;linarith only[d8,e0,d9,e1,e2,h.oddLimit,un,ue,ez,ezr,J,Q,N,F,S,O,o];obtain a1|a1:=step53 e 0;linarith only[d8,e0,d9,e1,h.limit,ut,erz,J,Q,N,F,D,S,B,o,a1];obtain a9|a9:=step53 p 88;obtain b9|b9:=step53 w 0;exact jLb fun A=>FQ.f8 Js 1 e5 ez J F o a1 a9 b9;linarith only[d8,e0,e5,d9,e1,ut,ez,erz,J,Q,N,F,D,S,a1,b9];linarith only[d8,e0,e3,d9,e1,re,ut,ez,erz,J,Q,N,D,a1,a9]
     ·obtain O|O:=step53 a 2;linarith only[d8,e0,e3,d9,e1,h.limit,e2,un,ue,ezr,erz,J,Q,N,S,O];obtain B|B:=step53 k 8;linarith only[d8,e0,e5,d9,e1,h.limit,ut,ez,erz,J,Q,N,D,S,O,B];obtain o|o:=step53 p 88;obtain a1|a1:=step53 w 0;linarith only[d8,e0,d9,e1,e2,un,ez,ezr,J,Q,N,F,O,B,o,a1];linarith only[d8,e0,e6,e3,d9,e1,ut,erz,J,Q,N,F,D,S,B,a1];linarith only[d8,e0,e3,d9,e1,h.limit,e2,ut,ez,ezr,erz,Q,N,O,B,o]
   ·linarith only[d8,e0,e5,e8,d9,e2,h.pay.floor,un,av,rb,ezr,erz,J,Q,N,W]
  ·obtain ⟨I,N⟩:=ugc (mix) J (by decide)
   linarith only[d8,e0,e5,d9,e1,h.pay.floor,ut,rb,ez,ezr,erz,az,hz.hw,J,Q,N]
  ·obtain ⟨I,N⟩:=ugT (mix) J (by decide)
   linarith only[d8,e0,e5,d9,e1,um,ut,rb,ez,ezr,erz,hz.hw,J,Q,N]
  ·rcases uqo (mix) J (by decide) with ⟨I,N,W⟩|⟨I,N,W⟩|⟨I,N⟩
   ·obtain F|F:=h.byR74 3
    ·exact jLb fun A=>FQ.f6 Jv 0 e5 ez kwz J F
    ·rcases h.vCases with D|⟨D,K,l,S,b5,c0⟩
     ·rcases h.uCases with O|⟨O,a4,a5,c7,c8⟩;rcases h.ucJ with ⟨B,a3⟩|⟨B,a3⟩|⟨B,a3,a8,b3⟩|⟨B,a3,a8,b3⟩|⟨B,a3,a8,b3⟩|⟨B,a3,a8,b3⟩|⟨B,a3,a8,b3⟩;linarith only[d8,e0,e6,e3,d9,h.so,e1,e4,Q,I,W,F,D,O,B];obtain o|o:=ubS (ubj a) (by decide) 0;obtain a1|a1:=step53 r 8;linarith only[d8,e0,e3,h.q.hK,d9,e1,e4,e2,J,Q,W,F,D,O,a1];linarith only[d8,e0,e6,e3,d9,e1,e4,e2,ay,Q,I,W,D,O,a3,o,a1];obtain a1|a1:=step53 w 0;linarith only[d8,e0,e3,h.q.hK,d9,e1,e4,e2,Q,I,W,F,D,O,a1];linarith only[d8,e0,e6,e5,d9,h.so,e1,e4,e2,ez,J,Q,W,O,a1];linarith only[d8,e0,e6,e3,d9,h.so,e1,e4,e2,J,Q,W,D,O,a3,a8];linarith only[d8,e0,e6,e3,d9,h.so,e1,e4,e2,J,Q,W,D,O,a3,a8];linarith only[d8,e0,e6,e3,d9,h.so,e1,e4,e2,J,Q,W,D,O,a3,a8];linarith only[d8,e0,e6,e3,d9,h.so,e1,e2,J,Q,W,D,O,a3,a8,b3];linarith only[d8,e0,e6,e3,d9,h.so,e1,e2,J,Q,W,D,O,a3,a8,b3];rcases h.fix with B|⟨B,a3,a8⟩;exact jLb fun A=>FQ.f1 Ju 0 a4 B;linarith only[d8,e0,e6,e3,d9,e1,e4,uk,J,Q,W,F,D,O,a5,a8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
      rcases h.neg hz with O|⟨O,a4⟩;linarith only[d8,e0,e3,d9,e1,e4,e2,J,Q,W,D,S,c0,ve,O];linarith only[d8,e0,e3,d9,e1,e4,e2,kz,J,Q,W,D,c0,ve,a4]
   ·linarith only[d8,e0,e6,e3,d9,e4,ut,uk,ez,kz,kwz,J,Q,N,W]
   ·linarith only[d8,e0,e6,e3,d9,e1,e4,ut,uk,ez,kz,kwz,Q,I,N]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.b0
  have d9:=h.cz
  have e0:=h.q.hi
  have e1:=h.q.hL
  have e2:=h.pay.pos
  have e3:=h.so
  have e4:=h.q.he.1
  have e5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,Q⟩|⟨J,Q⟩|⟨J,Q,b2⟩|⟨J,Q,b2⟩|⟨J,Q⟩
  ·rcases hf with I|I;rcases ulh (ucN mix hp) J (by decide) with ⟨F,a0⟩|⟨F,a0,a7⟩;linarith only[e1,e0,h.q.hK,d8,e3,d9,e2,ut,uv,uk,cm,hg,ie,Q,I,a0];linarith only[e1,e4,e0,d8,e3,d9,e2,ut,uv,cm,hg,ie,Q,I,F,a7];rcases ulh (ucN mix hp) J (by decide) with ⟨F,a0⟩|⟨F,a0,a7⟩;linarith only[e1,e4,e0,e5,d8,e3,d9,e2,h.pay.pole.1,un,av,cm,hg,J,Q,I,a0];linarith only[e1,e4,e0,e5,d8,e3,d9,e2,h.pay.pole.1,un,av,cm,hg,J,Q,I,a7]
  ·rcases h.far1 hg more J with I|I
   ·obtain ⟨F,a0,a7⟩:=uet (ucN mix hp) J (by decide)
    rcases hf with D|D;linarith only[e1,e4,e0,d8,e3,d9,e2,ut,uv,cm,hg,ie,J,Q,a7,D];obtain O|O:=h.byR74 17;linarith only[e1,e5,h.q.ha,d8,e3,d9,e2,ut,av,cm,hg,ie,J,Q,a7,D,O];linarith only[e1,e4,e0,h.q.ha,d8,e3,d9,e2,ut,av,cm,ie,J,Q,a7,D,O]
   ·rcases hf with F|F
    ·rcases h.bucket hg with D|⟨D,K⟩|⟨D,K⟩|⟨D,K⟩
     ·exact jLb fun A=>FQ.f1 Ju 1 I D
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e1,e4,e0,d8,e3,d9,e2,ut,uv,ie,J,Q,I,F,K,a5]
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e1,e4,e0,d8,e3,d9,e2,ut,uv,ie,J,Q,F,D,K,a5]
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e1,e4,e0,d8,e3,d9,e2,ut,uv,ie,J,Q,F,D,K,a5]
    ·rcases h.bucket hg with D|⟨D,K⟩|⟨D,K⟩|⟨D,K⟩
     ·exact jLb fun A=>FQ.f1 Ju 1 I D
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e1,e4,e0,e5,h.q.ha,d8,e3,d9,e2,ut,av,J,Q,I,F,K,a5]
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e1,e4,e0,e5,h.q.ha,d8,e3,d9,e2,ut,av,J,Q,F,D,K,a5]
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e1,e4,e0,e5,h.q.ha,d8,e3,d9,e2,ut,av,J,Q,F,D,K,a5]
  ·rcases umh (ucN mix hp) J (by decide) with ⟨I,N,W⟩|⟨I,N⟩;rcases hf with F|F;linarith only[e4,e0,d8,e3,d9,e2,ut,uv,cm,hg,ie,J,b2,N,W,F];linarith only[e4,e0,d8,d9,e2,ut,av,cm,hg,ie,ef,gr,J,b2,N,W,F];linarith only[e1,e0,d8,d9,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,b2,I,N]
  ·obtain ⟨I,N⟩:=uqh (ucN mix hp) J (by decide)
   linarith only[e1,e0,d8,d9,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,J,b2,N]
  ·obtain ⟨I,N⟩:=uqi (ucN mix hp) J (by decide)
   linarith only[e1,e0,d8,d9,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,J,Q,N]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.b0
  have d9:=h.cz
  have e0:=h.pay.pos
  have e1:=h.q.he.1
  have e2:=h.q.hi
  have e3:=h.so
  have e4:=h.q.hc
  have e5:=h.pay.pole.1
  have e6:=h.q.ha
  have e7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain V|V:=h.step hg
  ·specialize eqn2 V
   simp only[ubq,auxSpec] at eqn2
   specialize eqn V
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨U,j⟩,eqn2⟩|⟨⟨U,j,s,a6⟩,eqn2⟩|⟨⟨U,j,s,a6⟩,eqn2⟩|⟨⟨U,j,s⟩,eqn2⟩
   ·obtain I|I:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,K⟩:=eqn2
      linarith only[e4,e1,e2,e7,e6,d8,e3,d9,e0,e5,av,hg,hk,hL,j,I,D,K]
     ·obtain ⟨D,K⟩:=eqn2
      linarith only[e4,e1,e2,d8,e3,d9,e0,ut,uv,hg,ie,hk,hL,U,j,F,K]
    ·rcases nu with F|F
     ·obtain ⟨D,K⟩:=eqn2
      linarith only[e4,e1,e2,d8,e3,d9,e0,ut,uv,hg,ie,hk,hL,j,I,D,K]
     ·obtain ⟨D,K⟩:=eqn2
      linarith only[e4,e1,e2,d8,e3,d9,e0,um,ut,hg,ie,hk,hL,j,I,D,K]
   ·obtain I|I:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e4,e1,e2,e7,e6,d8,e3,d9,e0,e5,av,hg,hk,j,a6,I,D,S]
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e4,e1,e2,d8,e3,d9,e0,ut,uv,hg,ie,hk,U,j,a6,F,S]
    ·rcases nu with F|F
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e4,e1,e2,d8,e3,d9,e0,ut,uv,hg,ie,hk,j,a6,I,D,S]
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e4,e1,e2,d8,e3,d9,e0,um,ut,hg,ie,hk,j,a6,I,D,S]
   ·obtain I|I:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e4,e1,e2,e7,e6,d8,e3,d9,e0,e5,av,hg,hk,j,a6,I,D,S]
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e4,e1,e2,e7,e6,d8,e3,d9,e0,e5,av,hg,hk,j,a6,I,D,S]
    ·rcases nu with F|F
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e4,e1,e2,e7,e6,d8,e3,d9,e0,e5,av,hg,hk,U,j,a6,F,S]
     ·obtain ⟨D,K,l,S⟩:=eqn2
      obtain O|O:=step53 w 10
      ·rcases h.fix with B|⟨B,a3,a8⟩
       ·rcases h.vCases with o|⟨o,b7,d2,c9,d3,d4⟩
        ·linarith only[e4,e1,e2,d8,d9,e0,ut,hg,hk,j,a6,I,D,S,O,B,o]
        ·have vr:=hv o
         linarith only[e4,e2,d8,e3,d9,e0,e5,hg,ie,hk,U,j,a6,F,S,o,d4]
       ·linarith only[e4,e1,d8,d9,e0,um,av,hg,ie,hk,j,a6,I,D,S,O,a3,a8]
      ·obtain B|B:=step53 k 5;linarith only[e4,e7,d8,e3,d9,e0,um,ut,ie,hs,V,j,a6,S,O,B];linarith only[e4,e1,e2,d8,d9,e0,ut,uv,ie,hk,V,j,a6,S,O,B]
   ·obtain I|I:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,K,l⟩:=eqn2
      linarith only[e4,e1,e2,e6,d8,e3,d9,e0,e5,un,ur,ie,hk,lmu2,V,s,I,l]
     ·obtain ⟨D,K,l⟩:=eqn2
      linarith only[e4,e1,e2,e6,d8,e3,d9,e0,e5,un,ur,ie,hk,lmu2,V,s,I,l]
    ·rcases nu with F|F
     ·obtain ⟨D,K,l⟩:=eqn2
      linarith only[e4,e1,e2,e6,d8,e3,d9,e0,e5,un,ur,ie,hk,lmu,V,s,F,l]
     ·obtain ⟨D,K,l⟩:=eqn2
      linarith only[e4,e1,e2,d8,e3,d9,e0,e5,un,ur,ie,hk,V,U,s,l]
  ·have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain I|I:=nu2;rcases nu with F|F;linarith only[e1,e2,e7,e6,h.q.hs,d8,e3,d9,e0,e5,av,cm,hs,lmu2,V,y2,y,I,F];linarith only[e1,e2,h.q.hs,d8,e3,d9,e0,e5,un,av,cm,hs,rv,lmu2,V,y2,y,I,F];rcases nu with F|F;linarith only[e1,e2,d8,e3,d9,e0,e5,un,av,ur,cm,ie,hs,lmu,V,y2,y,I,F];rcases h.bucket hg with D|⟨D,K⟩|⟨D,K⟩|⟨D,K⟩;exact jLb fun A=>FQ.f1 Ju 1 V D;linarith only[e1,e2,d8,e3,d9,e0,e5,un,ur,ie,hk,lmu2,V,y2,y,I,F,K];rcases uca nuq2 with O|⟨O,a4⟩;linarith only[e1,e2,d8,d9,e0,um,ut,ie,hk,hs,lmu2,y2,y,I,F,D,K,O];linarith only[e1,e2,h.q.hr,d8,e3,d9,e0,e5,ur,ie,hk,y2,y,F,D,K,O,a4];linarith only[e1,e2,d8,e3,d9,e0,e5,un,ur,cm,ie,hk,lmu2,y2,y,I,F,K]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.b0
  have d9:=h.cz
  have e0:=h.q.hc
  have e1:=h.q.hv.1
  have e2:=h.q.he.1
  have e3:=h.q.hL
  have e4:=h.q.hi
  have e5:=h.so
  have e6:=h.pay.pos
  have e7:=h.q.ha
  have e8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,b1⟩|⟨V,b1⟩|⟨V,b1⟩
  ·have extra:=mainY V
   simp only[Main,ubq,auxSpec] at extra
   specialize one V
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨U,j,s,a6⟩|⟨U,j,s⟩|⟨U,j,s⟩|⟨U,j⟩|⟨U,j,s,a6⟩|⟨U,j,s⟩|⟨U,j,s,_⟩|⟨U,j⟩
   ·exact jLb fun A=>FQ.f8 Js 2 e1 h.q.hv.2 e7 d8 e5 hg hw high.eq U
   ·exact jLb fun A=>FQ.f8 Js 3 e1 h.q.hv.2 e7 d8 e5 hg hw high.eq U
   ·obtain ⟨I,N,W⟩:=uqj (extra) U (by decide)
    linarith only[e0,e1,e7,d8,e5,d9,e6,e8,av,hg,ie,hw,high.eq,U,j,s,W]
   ·obtain ⟨I,N⟩:=uqk (extra) U (by decide)
    linarith only[e0,e3,e2,e4,e1,e7,d8,e5,d9,e6,e8,av,hg,high.eq,U,j,N]
   ·obtain ⟨I,N,W,a2⟩:=uql (extra) U (by decide)
    linarith only[e0,e2,e4,e1,e7,d8,e5,d9,e6,e8,av,hg,high.eq,U,j,a6,a2]
   ·obtain ⟨I,N,W⟩:=uqm (extra) U (by decide)
    obtain F|F:=step53 r 22;obtain D|D:=h.byR74 10;exact jLb fun A=>FQ.f9 JA 0 h.q.he.2 e1 h.q.hv.2 e7 d8 e5 hg high.eq U D;exact jLb fun A=>FQ.f9 JA 1 e1 e7 d8 e5 hg ie high.eq U F D;rcases h.uCases with D|⟨D,K,l,S,b5⟩;obtain O|O:=h.byR74 11;rcases h.vCases with B|⟨B,a3,a8,b3,c4,c5⟩;linarith only[e0,e3,e4,d8,e5,d9,e6,e8,V,U,s,W,F,D,O,B];exact jLb fun A=>FQ.f6 Jv 1 h.q.he.2 hg high.eq U O a3 b3;obtain B|B:=step53 w 42;linarith only[e0,e3,e2,e4,d8,d9,e6,e8,ie,V,U,s,W,D,O,B];linarith only[e0,e3,e2,e1,d8,e5,d9,e6,e8,ie,V,U,s,W,D,B];obtain O|O:=step53 k 21;linarith only[e0,e3,e1,d8,e5,d9,e6,um,hg,ie,high.eq,U,s,W,K,l,O];linarith only[e0,e3,e2,e4,d8,d9,e6,uv,high.eq,V,U,s,W,D,K,l,O]
   ·obtain ⟨I,N,W,_⟩:=uiO (extra) U (by decide)
    rcases h.ubv high with ⟨F,a0⟩|⟨F,a0,a7,b4⟩|⟨F,a0,a7,b4⟩|⟨F,a0,a7,b4,b8⟩|⟨F,a0,a7,b4,b8⟩;obtain D|D:=h.byR74 10;linarith only[e0,h.q.he.2,e1,d8,d9,e6,un,av,lm,high.w2,V,U,j,s,W,a0,D];linarith only[e0,e2,e4,d8,d9,h.pay.floor,av,ie,lm,high.eq,V,U,j,s,W,a0,D];obtain D|D:=h.byR74 10;linarith only[e0,e1,e7,d8,d9,ut,ie,high.eq,high.w2,V,U,j,s,W,F,b4,D];obtain O|O:=step53 p 79;rcases h.vCases with B|⟨B,a3,a8,b3,c4,c5⟩;linarith only[e0,d8,d9,ut,ie,high.eq,V,U,j,s,W,F,a0,b4,D,O,B];exact jLb fun A=>FQ.f9 JA 2 h.q.hv.2 ie high.eq V U b4 D O B a3;linarith only[e0,e2,e4,d8,d9,ut,ie,high.eq,V,U,j,s,W,F,a0,D,O];rcases h.vCases with D|⟨D,K,l,S,b5,c0⟩;linarith only[e0,e4,e7,d8,d9,ut,lm,high.eq,V,U,j,s,W,F,a0,b4,D];exact jLb fun A=>FQ.f6 Jv 2 h.q.he.2 e4 high.w2 a7 D K;linarith only[e0,e2,e1,d8,d9,ut,ie,lm,high.eq,V,U,j,s,W,F,a0,b4];linarith only[e0,e2,e1,d8,d9,ut,ie,lm,high.eq,V,U,j,s,W,F,a0,b4]
   ·rcases se V U with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨I,N⟩:=ued (extra) U (by decide)
     linarith only[e0,e3,e2,e1,d8,d9,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,V,U,y7,N]
    ·rcases h.ubv high with ⟨I,N⟩|⟨I,N,W,a2⟩|⟨I,N,W,a2⟩|⟨I,N,W,a2,b6⟩|⟨I,N,W,a2,b6⟩
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e0,e3,e2,e4,d8,d9,h.pay.floor,av,ie,lm,high.eq,high.w2,V,j,ge8,N,a0]
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e0,e3,e2,e4,e1,d8,d9,ut,high.eq,high.w2,V,j,ge8,I,N,a2,a0]
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e0,e3,e4,d8,d9,ut,ie,lm,high.w2,high.w5,V,j,ge8,I,N,a2,a0]
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e0,e3,e2,e1,d8,d9,ut,ie,lm,high.eq,V,j,ge8,I,N,a2,a0]
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e0,e3,e2,e1,d8,d9,ut,ie,lm,high.eq,V,j,ge8,I,N,a2,a0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e3,e2,e4,d8,e5,d9,e6,e8,av,lm,la,high.eq,high.w2,V,b1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e3,e2,e4,d8,e5,d9,e6,e8,av,lm,la,high.eq,high.w2,V,b1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e3,e2,e4,e1,d8,d9,e6,e8,ut,av,la,high.eq,high.w2,V,b1,y,y2]
theorem uCXc:MixRules62 .aux 32 ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ 199265:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.hc
  have d9:=h.b0
  have e0:=h.q.hL
  have e1:=h.cz
  have e2:=h.q.hX
  have e3:=h.q.hi
  have e4:=h.pay.pole.1
  have e5:=h.pay.pos
  have e6:=h.q.hv.1
  have e7:=h.q.he.2
  have e9:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,Q,b2,c1⟩|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩
  ·rcases uqn (mix) J (by decide) with ⟨I,N,W,a2⟩|⟨I,N,W,a2,b6⟩;linarith only[d8,e3,d9,h.so,e1,e5,e4,un,ue,ezr,erz,J,Q,b2,c1,a2];linarith only[d8,e3,d9,h.so,e5,e4,un,ue,ezr,erz,J,Q,b2,c1,a2,b6]
  ·rcases uhz (mix) J (by decide) with ⟨I,N⟩|⟨I,N,W⟩
   ·rcases h.noGPay with F|⟨F,a0⟩|F
    ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩;linarith only[d8,e0,e2,e9,e6,h.q.hr,d9,e1,e5,av,ezr,erz,J,Q,N,F,K];linarith only[d8,e0,e2,e9,e6,d9,e1,h.limit,e5,ut,ez,J,Q,N,F,D,K];linarith only[d8,e0,e2,e9,e6,h.q.hr,d9,e1,h.limit,ut,erz,J,Q,N,F,D,S];linarith only[d8,e0,e2,d9,e1,h.limit,re,ut,ez,ezr,erz,J,Q,N,F,D,S];linarith only[d8,e0,e2,e6,h.q.hr,d9,e1,ut,ezr,erz,J,Q,N,F,D,l,S];linarith only[d8,e0,e2,d9,e1,h.limit,e4,re,ut,ez,ezr,erz,J,Q,N,F,S];linarith only[d8,e0,e2,d9,e1,h.limit,re,ut,ez,ezr,erz,J,Q,N,F,D,S]
    ·linarith only[d8,e0,e2,e6,d9,e1,e5,h.pay.floor,un,av,ezr,erz,hz.hw,J,Q,N,a0]
    ·rcases h.ucJ with ⟨D,K⟩|⟨D,K⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩
     ·linarith only[d8,e0,e2,e6,d9,e1,un,av,ez,ezr,erz,hz.hw,J,Q,N,F,K]
     ·linarith only[d8,e0,e2,e7,e3,d9,e1,h.limit,e4,un,ez,ezr,J,Q,N,F,K]
     ·linarith only[d8,e0,e2,e9,e3,e6,h.q.hr,d9,e1,h.limit,ut,erz,J,Q,N,D,S]
     ·linarith only[d8,e0,e2,e3,d9,e1,h.limit,e4,un,ue,ez,ezr,erz,J,Q,N,S]
     ·linarith only[d8,e0,e2,e6,h.q.ha,d9,e1,re,ut,ue,erz,J,Q,N,D,l,S]
     ·obtain O|O:=step53 p 62
      ·rcases h.vCases with B|⟨B,a3,a8,b3,c4,c5⟩
       ·obtain o|o:=step53 r 0;linarith only[d8,e0,e2,d9,e1,h.limit,re,ut,J,Q,N,F,D,S,O,B,o];obtain a1|a1:=step53 e 0;linarith only[d8,e0,e2,d9,e1,h.limit,ut,J,Q,N,F,D,S,O,B,o,a1];linarith only[d8,e0,e2,e6,d9,e1,ut,ez,erz,J,Q,N,F,D,S,O,a1]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv B
        exact jLb fun A=>FQ.f8 Js 0 e9 h.q.hv.2 J F S O B a3 vr
      ·obtain B|B:=step53 a 2;obtain o|o:=ubS (ubj a) (by decide) 0;linarith only[d8,e0,e2,e3,h.q.hr,d9,e1,e4,un,ue,ay,ezr,erz,J,Q,N,S,o];linarith only[d8,e0,e2,e3,d9,e1,e4,h.oddLimit,un,ez,ezr,erz,J,Q,N,S,B,o];obtain o|o:=step53 e 0;linarith only[d8,e0,e2,d9,e1,h.limit,ut,erz,J,Q,N,F,D,S,O,B,o];obtain a1|a1:=step53 p 88;obtain a9|a9:=step53 w 0;exact jLb fun A=>FQ.f8 Js 1 e6 ez J F B o a1 a9;linarith only[d8,e0,e2,e6,d9,e1,ut,ez,erz,J,Q,N,F,D,S,o,a9];linarith only[d8,e0,e2,e3,d9,e1,re,ut,ez,erz,J,Q,N,D,o,a1]
     ·obtain O|O:=step53 k 8;linarith only[d8,e0,e2,d9,e1,h.limit,re,ut,ez,ezr,erz,J,Q,N,D,S,O];obtain B|B:=step53 p 87;obtain o|o:=step53 a 2;linarith only[d8,e0,e2,e6,d9,e1,e4,un,ezr,J,Q,N,F,S,O,B,o];linarith only[d8,e0,e2,e7,d9,e1,ut,ez,erz,J,Q,N,F,D,O,B,o];obtain o|o:=step53 a 2;linarith only[d8,e0,e2,e3,d9,e1,e4,un,ue,ezr,J,Q,N,F,S,O,o];obtain a1|a1:=step53 p 88;obtain a9|a9:=step53 r 1;linarith only[d8,e0,e2,d9,e1,e4,un,ez,ezr,J,Q,N,F,O,o,a1,a9];linarith only[d8,e0,e2,e7,e3,d9,e1,ut,ez,erz,J,Q,N,D,B,a9];linarith only[d8,e0,e2,e7,e3,d9,e1,h.limit,ut,ezr,erz,J,Q,N,D,o,a1]
   ·linarith only[d8,e0,e2,e6,d9,e5,e4,h.pay.floor,un,av,ezr,erz,hz.hw,J,Q,N,W]
  ·obtain ⟨I,N⟩:=ugc (mix) J (by decide)
   linarith only[d8,e0,e2,e6,d9,e1,h.pay.floor,ut,rb,ez,ezr,erz,az,hz.hw,J,Q,N]
  ·obtain ⟨I,N⟩:=ugT (mix) J (by decide)
   linarith only[d8,e0,e2,e6,d9,e1,h.pay.floor,um,rb,ez,ezr,erz,az,hz.hw,J,Q,N]
  ·rcases uqo (mix) J (by decide) with ⟨I,N,W⟩|⟨I,N,W⟩|⟨I,N⟩
   ·obtain F|F:=h.byR74 3
    ·exact jLb fun A=>FQ.f6 Jv 0 e6 ez kwz J F
    ·rcases h.vCases with D|⟨D,K,l,S,b5,c0⟩
     ·rcases h.uCases with O|⟨O,a4,a5,c7,c8⟩;rcases h.ucJ with ⟨B,a3⟩|⟨B,a3⟩|⟨B,a3,a8,b3⟩|⟨B,a3,a8,b3⟩|⟨B,a3,a8,b3⟩|⟨B,a3,a8,b3⟩|⟨B,a3,a8,b3⟩;obtain o|o:=h.byT74 0;exact jLb fun A=>FQ.f2 Jx 0 O B o;linarith only[d8,e0,e7,e3,d9,h.so,e1,e5,Q,I,N,W,F,D,O,o];obtain o|o:=ubS (ubj a) (by decide) 0;obtain a1|a1:=step53 r 8;linarith only[d8,e0,e3,h.q.hK,d9,e1,e5,e4,Q,N,W,F,D,O,a1];linarith only[d8,e0,e7,e3,d9,e1,e5,e4,ay,Q,I,N,W,D,O,a3,o,a1];obtain a1|a1:=step53 w 0;linarith only[d8,e0,e3,d9,e1,e5,e4,kwz,Q,I,N,W,F,D,O,a1];linarith only[d8,e0,e7,e6,d9,h.so,e1,e5,e4,ez,J,Q,N,W,O,a1];linarith only[d8,e0,e7,e3,d9,h.so,e1,e5,e4,J,Q,N,W,D,O,a3,a8];linarith only[d8,e0,e7,e3,d9,h.so,e1,e5,e4,J,Q,N,W,D,O,a3,a8];linarith only[d8,e0,e7,e3,d9,h.so,e1,e5,e4,J,Q,N,W,D,O,a3,a8];linarith only[d8,e0,e7,e3,d9,h.so,e1,e4,J,Q,N,W,D,O,a3,a8,b3];linarith only[d8,e0,e7,e3,d9,h.so,e1,e4,J,Q,N,W,D,O,a3,a8,b3];rcases h.fix with B|⟨B,a3,a8⟩;exact jLb fun A=>FQ.f1 Ju 0 a4 B;obtain o|o:=h.byT74 0;linarith only[d8,e0,e7,d9,e1,uk,ez,J,Q,N,W,F,D,O,a5,a8,o];linarith only[d8,e0,e7,e3,d9,e1,e5,uk,Q,N,W,F,D,O,o]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
      rcases h.neg hz with O|⟨O,a4⟩;linarith only[d8,e0,e3,d9,e1,e5,e4,J,Q,N,W,D,S,c0,ve,O];linarith only[d8,e0,e3,d9,e1,e5,e4,kz,J,Q,N,W,D,c0,ve,a4]
   ·linarith only[d8,e0,e2,e7,e3,d9,h.so,e5,ut,uk,ez,kwz,J,Q,N,W]
   ·linarith only[d8,e0,e2,e7,e3,d9,e1,e5,ut,uk,ez,kz,kwz,Q,I,N]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.q.he.2
  have d9:=h.b0
  have e0:=h.cz
  have e1:=h.pay.pole.1
  have e2:=h.q.hX
  have e3:=h.q.hi
  have e4:=h.pay.pos
  have e5:=h.so
  have e6:=h.q.hL
  have e7:=h.q.hv.1
  have e8:=h.q.hv.2
  have e9:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,Q⟩|⟨J,Q⟩|⟨J,Q,b2⟩|⟨J,Q,b2⟩|⟨J,Q⟩
  ·rcases hf with I|I;rcases ulh (ucN mix hp) J (by decide) with ⟨F,a0⟩|⟨F,a0,a7⟩;linarith only[e6,e2,d8,e3,e8,d9,e0,e4,e1,un,uk,cm,hg,Q,I,a0];linarith only[e6,e2,d8,e3,e8,d9,e5,e0,e4,e1,uv,cm,hg,Q,I,F,a7];rcases ulh (ucN mix hp) J (by decide) with ⟨F,a0⟩|⟨F,a0,a7⟩;obtain D|D:=step53 r 38;linarith only[e6,e2,d8,e7,e9,d9,e5,e0,e4,e1,av,cm,hg,J,Q,I,a0,D];linarith only[e6,e2,d8,e3,e7,e9,d9,e5,e0,e4,e1,av,cm,hg,Q,I,a0,D];obtain D|D:=step53 r 38;linarith only[e6,e2,d8,e7,e9,d9,e5,e0,e4,e1,av,cm,hg,J,Q,I,a7,D];linarith only[e6,e2,d8,e3,d9,e5,e0,e4,e1,un,av,cm,hg,Q,I,F,a7,D]
  ·rcases h.far1 hg more J with I|I
   ·obtain ⟨F,a0,a7⟩:=uet (ucN mix hp) J (by decide)
    rcases hf with D|D;linarith only[e6,d8,e3,e8,d9,e5,e0,e4,e1,uv,cm,hg,J,Q,I,a7,D];linarith only[e6,d8,e3,e7,e9,d9,e5,e0,e4,e1,av,cm,hg,J,Q,I,a7,D]
   ·rcases hf with F|F
    ·rcases h.bucket hg with D|⟨D,K⟩|⟨D,K⟩|⟨D,K⟩
     ·exact jLb fun A=>FQ.f1 Ju 1 I D
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e6,e2,d8,e3,e8,d9,e5,e0,e4,e1,uv,J,Q,I,F,K,a5]
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e6,e2,d8,e3,e8,d9,e5,e0,e4,e1,uv,J,Q,F,D,K,a5]
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e6,e2,d8,e3,e8,d9,e5,e0,e4,e1,uv,J,Q,F,D,K,a5]
    ·rcases h.bucket hg with D|⟨D,K⟩|⟨D,K⟩|⟨D,K⟩
     ·exact jLb fun A=>FQ.f1 Ju 1 I D
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e6,e2,d8,e3,e7,e9,d9,e5,e0,e4,e1,av,J,Q,I,F,K,a5]
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e6,e2,d8,e3,e7,e9,d9,e5,e0,e4,e1,av,J,Q,F,D,K,a5]
     ·obtain ⟨O,a4,a5⟩:=uet (ucN mix hp) J (by decide)
      linarith only[e6,e2,d8,e3,e7,e9,d9,e5,e0,e4,e1,av,J,Q,F,D,K,a5]
  ·rcases umh (ucN mix hp) J (by decide) with ⟨I,N,W⟩|⟨I,N⟩;rcases hf with F|F;linarith only[e2,d8,e3,e8,d9,e5,e0,e4,e1,uv,cm,hg,J,b2,N,W,F];rcases h.vCases with D|⟨D,K,l,S,b5,c0⟩;rcases h.bucket hg with O|⟨O,a4⟩|⟨O,a4⟩|⟨O,a4⟩;rcases h.uCases with B|⟨B,a3,a8,b3,c4⟩;obtain o|o:=step53 k 16;linarith only[h.q.hc,e2,e7,d9,e5,e0,e4,e1,ef,her,J,b2,N,W,O,B,o];linarith only[h.q.hc,e2,d8,e3,d9,e0,e4,e1,her,b2,N,W,D,O,B,o];obtain o|o:=h.byR74 16;exact jLb fun A=>FQ.f5 Jz 0 d8 hg hw F a8 o;linarith only[h.q.hc,e2,d8,e3,d9,e0,e4,um,ef,J,b2,N,W,D,O,a3,o];linarith only[e2,d8,e3,e7,e9,d9,e5,e0,e4,e1,av,b2,I,N,W,F,O,a4];linarith only[e2,d8,e3,e7,e9,d9,e5,e0,e4,e1,av,b2,I,N,W,F,O,a4];linarith only[e2,d8,e3,e7,e9,d9,e5,e0,e4,e1,av,b2,I,N,W,F,O,a4];obtain O|O:=step53 r 33;exact jLb fun A=>FQ.f5 Jz 1 hg I F K S O;rcases h.bucket hg with B|⟨B,a3⟩|⟨B,a3⟩|⟨B,a3⟩;obtain o|o:=h.byR74 16;exact jLb fun A=>FQ.f2 Jx 1 d8 O o;linarith only[h.q.hc,e2,d8,e3,d9,e5,e0,e4,e1,J,b2,N,W,D,c0,B,o];linarith only[e2,d8,e3,d9,e5,e0,e4,e1,b2,I,N,W,F,D,K,c0,B,a3];linarith only[e2,d8,e3,d9,e5,e0,e4,e1,b2,I,N,W,F,D,K,c0,B,a3];linarith only[e2,d8,e3,d9,e5,e0,e4,e1,b2,I,N,W,F,D,K,c0,B,a3];linarith only[e6,e2,d8,e3,e8,d9,e0,e1,h.pay.floor,uv,av,cm,gr,her,hw,b2,I,N]
  ·obtain ⟨I,N⟩:=uqh (ucN mix hp) J (by decide)
   linarith only[e6,e2,d8,e3,e8,d9,e0,e1,h.pay.floor,uv,av,cm,gr,her,hw,J,b2,N]
  ·obtain ⟨I,N⟩:=uqi (ucN mix hp) J (by decide)
   linarith only[e6,e2,d8,e3,e8,d9,e0,e1,h.pay.floor,uv,av,cm,gr,her,hw,J,Q,N]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.b0
  have d9:=h.q.he.2
  have e0:=h.cz
  have e1:=h.pay.pos
  have e2:=h.q.hi
  have e3:=h.so
  have e4:=h.pay.pole.1
  have e5:=h.q.hc
  have e6:=h.q.ha
  have e7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain V|V:=h.step hg
  ·specialize eqn2 V
   simp only[ubq,auxSpec] at eqn2
   specialize eqn V
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨U,j⟩,eqn2⟩|⟨⟨U,j,s,a6⟩,eqn2⟩|⟨⟨U,j,s,a6⟩,eqn2⟩|⟨⟨U,j,s⟩,eqn2⟩
   ·obtain I|I:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,K⟩:=eqn2
      linarith only[e5,d9,e2,e7,e6,d8,e3,e0,e1,e4,av,hg,hs,hL,hX,j,I,D,K]
     ·obtain ⟨D,K⟩:=eqn2
      linarith only[e5,d9,e2,d8,e3,e0,e1,e4,un,uv,hg,hk,hL,hX,U,j,F,K]
    ·rcases nu with F|F
     ·obtain ⟨D,K⟩:=eqn2
      linarith only[e5,d9,e2,d8,e3,e0,e1,e4,un,uv,hg,hk,hL,hX,j,I,D,K]
     ·obtain ⟨D,K⟩:=eqn2
      linarith only[e5,d9,e2,d8,e3,e0,e1,e4,un,uv,hg,hk,hL,hX,j,I,D,K]
   ·obtain I|I:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e5,d9,e2,e7,e6,d8,e3,e0,e1,e4,av,hg,hs,j,s,a6,I,D,S]
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e5,d9,e2,d8,e3,e0,e1,e4,un,uv,hg,hk,U,j,s,a6,F,S]
    ·rcases nu with F|F
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e5,d9,e2,d8,e3,e0,e1,e4,un,uv,hg,hk,j,s,a6,I,D,S]
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e5,d9,e2,d8,e3,e0,e1,e4,un,uv,hg,hk,j,s,a6,I,D,S]
   ·obtain I|I:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e5,d9,e2,e7,e6,d8,e3,e0,e1,e4,av,hg,hs,j,s,a6,I,D,S]
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e5,d9,e2,e7,e6,d8,e3,e0,e1,e4,av,hg,hs,j,s,a6,I,D,S]
    ·rcases nu with F|F
     ·obtain ⟨D,K,l,S⟩:=eqn2
      linarith only[e5,d9,e2,e7,e6,d8,e3,e0,e1,e4,av,hg,hs,U,j,s,a6,F,S]
     ·obtain ⟨D,K,l,S⟩:=eqn2
      obtain O|O:=h.byR74 7;linarith only[e5,d9,h.q.hv.2,d8,e3,e0,e1,ut,uv,hg,hk,j,s,a6,I,D,S,O];linarith only[e5,d9,e2,h.q.hv.2,d8,e3,e0,e1,e4,uv,hk,V,j,s,a6,S,O]
   ·obtain I|I:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,K,l⟩:=eqn2
      linarith only[e5,d9,e2,e6,d8,e3,e0,e1,e4,re,un,av,hs,lmu2,xmu2,V,s,I,l]
     ·obtain ⟨D,K,l⟩:=eqn2
      linarith only[e5,d9,e2,e6,d8,e3,e0,e1,e4,re,un,av,hs,lmu2,xmu2,V,s,I,l]
    ·rcases nu with F|F
     ·obtain ⟨D,K,l⟩:=eqn2
      linarith only[e5,d9,e2,e6,d8,e3,e0,e1,e4,re,un,av,hs,lmu,xmu,V,s,F,l]
     ·obtain ⟨D,K,l⟩:=eqn2
      rcases h.vCases with O|⟨O,a4,a5,c7,c8,c2⟩
      ·rcases uca nuq2 with B|⟨B,a3⟩;linarith only[e5,d9,e2,d8,e3,e0,e1,um,ut,hk,V,U,j,s,I,l,O,B];rcases uca nuq with o|⟨o,b7⟩;linarith only[e5,d9,e2,d8,e3,e0,e1,um,ut,hk,V,U,j,s,F,l,O,o];obtain a1|a1:=step53 w 0;linarith only[e5,e2,d8,e0,e1,e4,un,uk,ue,hk,V,U,j,s,l,O,a1];rcases h.uCases with a9|⟨a9,d1,d5,d6,d7⟩;obtain b9|b9:=step53 i 0;obtain c3|c3:=step53 k 0;exact jLb fun A=>FQ.f5 Jz 2 e7 d8 e3 a1 b9 c3;linarith only[e5,d9,e2,d8,e0,e1,e4,hk,V,U,j,s,l,O,a1,a9,c3];linarith only[e5,d9,d8,e3,e0,e1,e4,re,hk,V,U,j,s,l,O,a9,b9];linarith only[e5,d9,e2,d8,e0,e1,uk,ur,hk,V,U,j,s,l,O,a9,d1]
      ·have vr:=hv O
       rcases uca nuq2 with B|⟨B,a3⟩;linarith only[e5,d9,e2,d8,e3,e0,e1,e4,hk,V,U,j,s,I,l,O,c2,B];rcases uca nuq with o|⟨o,b7⟩;linarith only[e5,d9,e2,d8,e3,e0,e1,e4,hk,V,U,j,s,F,l,O,c2,o];obtain a1|a1:=h.byR74 0;exact jLb fun A=>FQ.f2 Jx 2 d9 vr a1;linarith only[e5,d9,e2,d8,e3,e0,e1,e4,hk,V,U,j,s,l,O,c2,a1]
  ·have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain I|I:=nu2
   ·rcases nu with F|F;linarith only[d9,e2,e7,e6,d8,e3,e0,e1,e4,av,cm,hs,hL,lmu2,xmu2,V,y2,y,I,F];linarith only[d9,e2,e7,e6,d8,e3,e0,e1,e4,re,av,cm,hk,lmu2,xmu2,V,y2,y,I,F]
   ·rcases nu with F|F
    ·linarith only[d9,e2,e7,e6,d8,e3,e0,e1,e4,av,ue,cm,hk,lmu,xmu,V,y2,y,I,F]
    ·rcases h.bucket hg with D|⟨D,K⟩|⟨D,K⟩|⟨D,K⟩
     ·exact jLb fun A=>FQ.f1 Ju 1 V D
     ·rcases uca nuq2 with O|⟨O,a4⟩;linarith only[d9,e2,d8,e0,e1,e4,un,uv,hk,hs,lmu2,xmu2,V,y2,y,I,F,K,O];linarith only[d9,e2,d8,e3,e0,e1,e4,ut,ue,hk,rv,xmu2,V,y2,y,F,K,O,a4]
     ·rcases uca nuq2 with O|⟨O,a4⟩
      ·linarith only[d9,e2,d8,e0,e1,e4,un,uv,hk,hs,lmu2,xmu2,y2,y,I,F,D,K,O]
      ·rcases h.vCases with B|⟨B,a3,a8,b3,c4,c5⟩
       ·rcases uca nuq with o|⟨o,b7⟩;linarith only[d9,e2,d8,e3,e0,e1,um,ut,hk,xmu2,y2,y,F,D,K,O,a4,B,o];obtain a1|a1:=step53 w 0;linarith only[e2,d8,e0,e1,e4,un,uk,ue,hk,xmu,y2,y,D,K,O,a4,B,b7,a1];rcases h.uCases with a9|⟨a9,d1,d5,d6,d7⟩;obtain b9|b9:=step53 i 0;obtain c3|c3:=step53 k 0;exact jLb fun A=>FQ.f5 Jz 2 e7 d8 e3 a1 b9 c3;linarith only[d9,e2,d8,e0,e1,e4,hk,xmu,y2,y,D,K,O,a4,B,b7,a1,a9,c3];linarith only[d9,d8,e3,e0,e1,e4,re,hk,xmu,y2,y,D,K,O,a4,B,b7,a9,b9];linarith only[d9,e2,d8,e0,e1,uk,ur,hk,xmu,y2,y,D,K,O,a4,B,b7,a9,d1]
       ·have vr:=hv B
        rcases uca nuq with o|⟨o,b7⟩;linarith only[d9,e2,d8,e3,e0,e1,e4,hk,xmu2,y2,y,F,D,K,O,a4,B,c5,o];obtain a1|a1:=h.byR74 0;exact jLb fun A=>FQ.f2 Jx 2 d9 vr a1;linarith only[d9,e2,d8,e3,e0,e1,e4,hk,xmu,y2,y,D,K,O,a4,B,c5,b7,a1]
     ·linarith only[d9,e2,d8,e3,e0,e1,ut,uv,ue,cm,hk,rv,lmu2,xmu2,y2,y,I,F,K]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d8:=h.b0
  have d9:=h.q.he.2
  have e0:=h.cz
  have e1:=h.q.hc
  have e2:=h.q.hX
  have e3:=h.q.hv.1
  have e4:=h.so
  have e5:=h.q.hL
  have e6:=h.q.hv.2
  have e7:=h.q.hi
  have e8:=h.pay.pos
  have e9:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,b1⟩|⟨V,b1⟩|⟨V,b1⟩
  ·have extra:=mainY V
   simp only[Main,ubq,auxSpec] at extra
   specialize one V
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨U,j,s,a6⟩|⟨U,j,s⟩|⟨U,j,s⟩|⟨U,j⟩|⟨U,j,s,a6⟩|⟨U,j,s⟩|⟨U,j,s,_⟩|⟨U,j⟩
   ·exact jLb fun A=>FQ.f8 Js 2 e3 e6 e9 d8 e4 hg hw high.eq U
   ·exact jLb fun A=>FQ.f8 Js 3 e3 e6 e9 d8 e4 hg hw high.eq U
   ·obtain ⟨I,N,W⟩:=uqj (extra) U (by decide)
    rcases h.uCases with F|⟨F,a0,a7,b4,b8⟩;obtain D|D:=step53 r 31;exact jLb fun A=>FQ.f8 Js 4 e3 e6 e9 d8 e4 hg high.eq U D;obtain O|O:=h.byR74 15;exact jLb fun A=>FQ.f2 Jx 3 d9 D O;exact jLb fun A=>FQ.f7 J3 0 e3 e6 d8 e4 ie hw U O;exact jLb fun A=>FQ.f8 Js 5 e3 e6 d8 e4 hg hw high.eq U a7
   ·obtain ⟨I,N⟩:=uqk (extra) U (by decide)
    linarith only[e1,e5,e2,d9,e7,e3,d8,e4,e0,e8,ut,av,hg,la,high.eq,U,j,N]
   ·obtain ⟨I,N,W,a2⟩:=uql (extra) U (by decide)
    linarith only[e1,d9,e7,e3,d8,e4,e0,e8,ut,av,hg,la,high.eq,U,j,s,a6,a2]
   ·obtain ⟨I,N,W⟩:=uqm (extra) U (by decide)
    rcases h.uCases with F|⟨F,a0,a7,b4,b8⟩;obtain D|D:=h.byR74 10;exact jLb fun A=>FQ.f9 JA 0 d9 e3 e6 e9 d8 e4 hg high.eq U D;rcases h.vCases with O|⟨O,a4,a5,c7,c8,c2⟩;linarith only[e1,e5,d9,e7,d8,e0,e8,h.pay.pole.1,hg,la,high.eq,U,j,s,W,F,D,O];linarith only[e1,e5,d9,e7,d8,e4,e0,e8,h.pay.pole.1,hg,high.eq,U,j,s,W,F,O,a4];linarith only[e1,e5,d9,e7,e3,d8,e4,e0,e8,um,hg,high.eq,U,j,s,W,a0,a7]
   ·obtain ⟨I,N,W,_⟩:=uiO (extra) U (by decide)
    rcases h.vCases with F|⟨F,a0,a7,b4,b8,c6⟩;rcases h.ubv high with ⟨D,K⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S,b5⟩|⟨D,K,l,S,b5⟩;obtain O|O:=step53 w 42;linarith only[e1,e2,d9,e7,e9,d8,e0,h.pay.floor,av,hg,high.eq,U,j,s,W,F,K,O];rcases h.uCases with B|⟨B,a3,a8,b3,c4⟩;obtain o|o:=h.byR74 10;obtain a1|a1:=h.byT74 2;linarith only[e1,e2,d9,e3,e6,d8,e0,high.eq,high.w2,V,U,j,s,W,K,B,o,a1];linarith only[e1,e2,d9,e3,d8,e0,e8,high.w2,V,U,j,s,W,O,B,o,a1];linarith only[e1,e2,d9,d8,e0,e8,h.pay.floor,high.eq,high.w5,V,U,j,s,W,F,K,B,o];obtain o|o:=h.byT74 2;linarith only[e1,e2,d9,d8,e0,e8,um,lm,high.eq,V,U,j,s,W,F,K,a8,o];linarith only[e1,e2,d9,d8,e0,e8,h.pay.floor,um,lm,high.eq,V,U,j,s,W,F,a8,o];obtain O|O:=step53 p 53;linarith only[e1,e2,e3,e6,d8,e0,ut,high.eq,V,U,j,s,W,D,K,l,S,O];obtain B|B:=step53 i 0;linarith only[e1,e2,e9,d8,e0,ut,lm,high.eq,V,U,j,s,W,F,D,l,S,B];linarith only[e1,e2,d9,e3,d8,e0,ut,high.eq,high.w2,V,U,j,s,W,D,K,O,B];linarith only[e1,e2,d9,e9,d8,e0,ut,lm,high.eq,V,U,j,s,W,F,D,K,S];linarith only[e1,e2,e3,e6,d8,e0,ut,ie,lm,high.eq,V,U,j,s,W,D,K,S];linarith only[e1,e2,e3,e6,d8,e0,ut,ie,lm,high.eq,V,U,j,s,W,D,K,S];rcases h.ubv high with ⟨D,K⟩|⟨D,K,l,S⟩|⟨D,K,l,S⟩|⟨D,K,l,S,b5⟩|⟨D,K,l,S,b5⟩;exact jLb fun A=>FQ.f1 Ju 2 b8 D;linarith only[e1,e2,d9,e7,d8,e0,h.pay.pole.1,high.eq,high.w2,V,U,j,s,W,F,a0,c6,S];exact jLb fun A=>FQ.f6 Jv 3 d9 e7 high.w2 F a0 l;exact jLb fun A=>FQ.f6 Jv 4 ie high.w2 F a0 K;exact jLb fun A=>FQ.f6 Jv 4 ie high.w2 F a0 K
   ·rcases se V U with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨I,N⟩:=ued (extra) U (by decide)
     linarith only[e1,e5,e2,d9,e6,d8,e0,h.pay.floor,ut,uv,av,lm,high.eq,high.w2,V,U,y7,N]
    ·rcases h.ubv high with ⟨I,N⟩|⟨I,N,W,a2⟩|⟨I,N,W,a2⟩|⟨I,N,W,a2,b6⟩|⟨I,N,W,a2,b6⟩
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e1,e5,e2,d9,e6,d8,e0,h.pay.floor,uv,av,lm,high.eq,high.w2,V,j,ge8,N,a0]
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e1,e5,e2,d9,e3,e9,d8,e0,ut,high.eq,high.w2,V,j,ge8,I,W,a2,a0]
     ·rcases h.vCases with F|⟨F,a0,a7,b4,b8,c6⟩
      ·obtain ⟨D,K⟩:=ued (extra) U (by decide)
       linarith only[e1,e5,e2,d9,e9,d8,e0,ut,lm,high.eq,V,j,ge8,I,N,a2,F,K]
      ·exact jLb fun A=>FQ.f6 Jv 2 d9 e7 high.w2 W F a0
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e1,e5,e2,d9,e3,d8,e0,ut,ie,lm,high.eq,V,j,ge8,I,N,a2,a0]
     ·obtain ⟨F,a0⟩:=ued (extra) U (by decide)
      linarith only[e1,e5,e2,d9,e3,d8,e0,ut,ie,lm,high.eq,V,j,ge8,I,N,a2,a0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e5,e2,d9,e7,d8,e4,e0,e8,ut,av,lm,la,high.eq,high.w2,V,b1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e5,e2,d9,e7,d8,e4,e0,e8,ut,av,lm,la,high.eq,high.w2,V,b1,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e5,e2,d9,e7,d8,e4,e0,e8,ut,av,lm,la,high.eq,high.w2,V,b1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPointG32Aux63
