import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
private theorem jLb {a b:ℤ} (u:a<b→False):b≤a:=Int.not_lt.mp u
section ProofsStableF6463
namespace ProximityPrize.SubmissionBinaryLower
private abbrev UX:List FQ.C:=[⟨[QNf,QJl],[1,1]⟩,⟨[Zh,Vi],[1,1]⟩]
private theorem UA:FQ.allOk 1 UX=true:=by decide +kernel
private abbrev UY:List FQ.C:=[⟨[QbV,Vi,Qgx],[1,1,1]⟩]
private theorem Uz:FQ.allOk 2 UY=true:=by decide +kernel
private abbrev U3:List FQ.C:=[⟨[Xo,Qb,QZw,Qr,Qa3],[3,2,1,1,2]⟩]
private theorem Rb:FQ.allOk 4 U3=true:=by decide +kernel
private abbrev U4:List FQ.C:=[⟨[Wz,QmE,WjT,ZuX,Xet,ZSE],[2,2,(-1),1,1,4]⟩]
private theorem Rc:FQ.allOk 5 U4=true:=by decide +kernel
private abbrev U5:List FQ.C:=[⟨[Qk,QvV,QLb,Vtw,Xfj],[4,4,4,1,4]⟩,⟨[Qk,Zei,ZeJ,Qgw,Zdh,We,ZeG],[6,1,6,6,(-7),5,11]⟩,⟨[Xo,Qk,Xe,Qw,Qtx,QlY,Wbk],[5,3,3,3,4,1,6]⟩,⟨[Xo,Qa,Qdm,Qll,Qax,Vd],[2,1,1,1,(-3),1]⟩,⟨[Xo,Qa,Qdm,Qax,Vd,Qll],[2,1,1,(-3),1,1]⟩,⟨[Qew,Qdm,Qax,Vd,Qk9],[1,1,(-5),1,1]⟩]
private theorem Uv:FQ.allOk 6 U5=true:=by decide +kernel
private abbrev U6:List FQ.C:=[⟨[Qk,Xe,Qi,QdO,QkY,Qhj,ZuY,WkG],[3,3,5,6,1,(-1),1,9]⟩,⟨[Xo,Xe,QdO,Qhj,Qdm,Qax,Vd,Qqn],[3,1,2,(-1),1,(-5),(-1),3]⟩]
private theorem UF:FQ.allOk 7 U6=true:=by decide +kernel
private abbrev U7:List FQ.C:=[⟨[Qj,Qp,Qk,Qb8,QdO,XEq,Vpi,VtH,WxF],[16,8,2,2,4,(-2),1,1,6]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qsn,Qf9,QiQ,Zc3],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qsn,Qf9,QiQ,Zc4],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Qj,Qp,Qo,Qk,Qb8,Qsn,QiQ,XEb,WqE],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Qk,VcQ,Qew,QkY,Qhj,Qk9,VoG],[3,1,3,1,2,2,1]⟩,⟨[Qk,Xe,Qgw,QEL,Qtp,QJn,WwC,ZSN],[12,8,4,4,12,8,(-3),12]⟩,⟨[Qd4,QEL,Qtp,QJn,WwC,WP,QhH,QJL],[14,4,12,8,(-3),6,6,12]⟩]
private theorem Ut:FQ.allOk 8 U7=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDd3:Rules53 .f 64 ⟨100000360,350,-93793538,35526298,42053771,-25297564,-15340958,0,12954346,50,0,150000500,-28028758,0,1609579,0,719683⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g1:=h.q.hc
  have g3:=h.q.hv.1
  have g5:=h.q.hv.2
  have g7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.ucJ with ⟨D,j⟩|⟨D,j⟩|⟨D,j,a2,b2⟩|⟨D,j,a2,b2⟩|⟨D,j,a2,b2⟩|⟨D,j,a2,b2⟩|⟨D,j,a2,b2⟩
   ·linarith only[g1,h.q.he.1,g3,h.q.hr,h.bi,h.so,ez,ezr,t0,l0,y0,D]
   ·obtain I|I:=step53 k (-1)
    ·linarith only[g1,g3,g5,h.q.hr,h.so,g7,ut,ez,t0,l0,y0,I]
    ·rcases h.vCases with F|⟨F,V,a4,b3,c1,b6⟩
     ·linarith only[g1,h.q.hi,h.q.hr,h.bi,g7,re,ut,t0,l0,y0,I,F]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      linarith only[g1,h.q.hi,h.bi,g7,t0,l0,y0,j,F,V,b6,ve,vr]
   ·linarith only[g1,g3,g5,h.bi,h.so,g7,ut,ez,t0,l0,y0,j,a2]
   ·linarith only[g1,g3,g5,h.bi,h.so,g7,ut,ez,t0,l0,y0,j,a2]
   ·linarith only[g1,g3,g5,h.bi,h.so,g7,ut,ez,t0,l0,y0,j,a2]
   ·linarith only[g1,g3,g5,h.bi,h.so,g7,ut,ez,t0,l0,y0,j,a2]
   ·linarith only[g1,g3,g5,h.bi,h.so,g7,ut,ez,t0,l0,y0,j,a2]
  ·linarith only[g1,h.q.hL,g3,g5,h.q.hr,h.bi,un,ut,ezr,hz.hw,t0,y0]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   obtain D|D:=h.byR74 7;exact jLb fun A=>FQ.f6 Uv 0 g3 ez kwz tf D;obtain I|I:=ubV hb0 (by decide) (-2);linarith only[g1,h.q.hL,g5,h.bi,un,ut,uk,ez,kz,kwz,y0,I];linarith only[g1,h.q.hL,h.q.he.1,g3,g5,h.bi,h.so,un,ut,y0,D,I]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g2:=h.q.hv.1
  have g3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨a9,a6⟩|⟨a9,a6⟩;rcases hf with D|D;rcases more (by omega) with I|I;linarith only[h.q.hL,h.q.he.2,g2,g3,h.bi,h.so,un,ut,yn,ya,cm,hg,a6,D,I];linarith only[h.q.hL,h.q.he.2,g2,g3,h.bi,h.so,un,ut,cm,hg,a9,a6,I];rcases more (by omega) with I|I;linarith only[h.q.hL,h.q.he.2,g2,g3,h.q.ha,h.bi,h.so,un,ut,cm,hg,a9,a6,I];linarith only[h.q.hL,h.q.he.2,g2,g3,h.bi,h.so,un,ut,cm,hg,a9,a6,I];linarith only[h.q.hL,g2,g3,h.bi,h.so,un,ut,cm,ie,gr,her,a9,a6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g1:=h.bi
  have g2:=h.q.he.2
  have g3:=h.so
  have g5:=h.q.hv.1
  have g6:=h.q.hv.2
  have g7:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain S|S:=h.step hg
  ·specialize eqn S
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨N,Q⟩|⟨N,Q,U,s⟩|⟨N,Q,U,s⟩|⟨N,Q,U⟩
   ·rcases nu with D|D;linarith only[g7,g2,g5,g6,h.q.ha,g1,g3,un,ut,hg,hk,hL,N,Q,D];linarith only[g7,g2,g5,g6,g1,g3,un,ut,hg,hk,hL,N,Q,D]
   ·rcases nu with D|D;linarith only[g7,g2,g5,g6,h.q.ha,g1,g3,un,ut,hg,hk,N,Q,s,D];linarith only[g7,g2,g5,g6,g1,g3,un,ut,hg,hk,N,Q,s,D]
   ·rcases nu with D|D
    ·linarith only[g7,g2,g5,g6,h.q.ha,g1,g3,un,ut,hg,hk,N,Q,s,D]
    ·obtain I|I:=step53 k 9
     ·exact jLb fun A=>FQ.f8 Ut 0 g5 g6 h.b0 g3 hg hk N D I
     ·rcases h.vCases with F|⟨F,V,a4,b3,c1,b6⟩
      ·linarith only[g7,g2,g6,g1,un,ut,hg,hk,N,Q,s,D,I,F]
      ·have vr:=hv F
       linarith only[g7,g2,g6,g1,g3,h.pay.pole.1,hg,hk,N,Q,s,D,F,b6]
   ·obtain D|D:=step53 w 1
    ·rcases h.vCases with I|⟨I,O,B,a3,b7,c3⟩
     ·obtain F|F:=step53 k (-1);exact jLb fun A=>FQ.f6 Uv 1 g5 h.q.hs re ie hk D F;linarith only[g7,h.q.hr,g1,re,un,ut,hk,hs,S,N,U,I,F]
     ·have vr:=hv I
      linarith only[g7,g2,g6,g1,g3,h.pay.pole.1,hk,S,N,U,I,c3,vr]
    ·linarith only[g7,g2,g5,g1,g3,un,ut,ie,hk,S,N,U,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[g2,g5,h.q.ha,g1,g3,re,un,ut,cm,ie,hk,lmu,S,y,D]
   ·rcases uca nuq with I|⟨I,O⟩
    ·linarith only[g2,g5,g6,g1,g3,un,ut,cm,hk,lmu,S,y,D,I]
    ·rcases h.bucket hg with F|⟨F,V⟩|⟨F,V⟩|⟨F,V⟩
     ·exact jLb fun A=>FQ.f1 UA 0 S F
     ·linarith only[g2,g5,g1,g3,re,un,ut,ie,hk,S,y,I,O,V]
     ·obtain J|J:=step53 w 1
      ·rcases h.vCases with K|⟨K,b4,e4,e5,e6,c5⟩
       ·obtain W|W:=step53 k (-1);exact jLb fun A=>FQ.f6 Uv 1 g5 h.q.hs re ie hk J W;linarith only[h.q.hr,g1,re,un,ut,hk,hs,y,I,O,F,V,K,W]
       ·have vr:=hv K
        linarith only[g2,g6,g1,g3,h.pay.pole.1,hk,y,I,O,F,V,K,c5,vr]
      ·linarith only[g2,g5,g1,g3,un,ut,ie,hk,y,I,O,F,V,J]
     ·linarith only[g2,g5,g1,g3,re,un,ut,cm,ie,hk,y,I,O,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g1:=h.q.hv.1
  have g2:=h.q.hv.2
  have g3:=h.bi
  have g5:=h.q.he.2
  have g6:=h.q.hc
  have g7:=h.q.ha
  have g8:=h.q.hL
  have h0:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with S|⟨S,b1⟩|⟨S,b1⟩|⟨S,b1⟩
  ·specialize one S
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨N,Q,U,s⟩|⟨N,Q,U⟩|⟨N,Q,U⟩|⟨N,Q⟩|⟨N,Q,U,s⟩|⟨N,Q,U⟩|⟨N,Q,U,_⟩|⟨N,Q⟩
   ·exact jLb fun A=>FQ.f8 Ut 1 g1 g2 g7 h.b0 h.so hg hw high.eq N
   ·exact jLb fun A=>FQ.f8 Ut 2 g1 g2 g7 h.b0 h.so hg hw high.eq N
   ·linarith only[g6,g1,g2,h.so,un,ut,hg,ie,la,hw,high.eq,N,Q,U]
   ·linarith only[g6,g8,g1,g2,g7,g3,un,ut,hg,ie,la,high.eq,N,Q]
   ·linarith only[g6,g1,g2,g7,g3,un,ut,hg,ie,la,high.eq,N,Q,s]
   ·obtain D|D:=step53 r 44;exact jLb fun A=>FQ.f8 Ut 3 g1 g2 g7 h.b0 h.so hg high.eq N D;linarith only[g6,g8,g5,g1,g2,g3,h.so,un,ut,S,N,U,D]
   ·rcases h.ubv high with ⟨D,j⟩|⟨D,j,a2,b2⟩|⟨D,j,a2,b2⟩|⟨D,j,a2,b2,b8⟩|⟨D,j,a2,b2,b8⟩;linarith only[g6,g5,g1,g2,g3,av,lm,high.eq,high.w2,S,N,Q,U,D];obtain I|I:=h.byR74 20;exact jLb fun A=>FQ.f6 Uv 2 g5 g1 g2 g7 hg lm I;rcases h.vCases with F|⟨F,V,a4,b3,c1,b6⟩;obtain J|J:=step53 r 42;exact jLb fun A=>FQ.f5 Rc 0 g7 hg high.eq j I J;linarith only[g6,g5,g3,h0,ut,high.eq,S,N,Q,U,j,a2,F,J];linarith only[g6,g5,g2,g3,h0,high.eq,high.w2,S,N,Q,U,F,V,b6];rcases h.vCases with I|⟨I,O,B,a3,b7,c3⟩;obtain F|F:=step53 b 0;linarith only[g6,g5,h.q.hi,g7,h0,ut,lm,high.eq,S,N,Q,U,I,F];exact jLb fun A=>FQ.f4 Rb 0 g5 g3 j I F;exact jLb fun A=>FQ.f6 Uv 3 g5 h.q.hi high.w2 a2 I O;obtain I|I:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 Ut 4 g1 ay ie lm high.eq j I;obtain F|F:=step53 k 52;exact jLb fun A=>FQ.f8 Ut 5 g1 g2 ie lm high.eq S N F;linarith only[g6,g3,h0,ut,hg,ie,lm,high.eq,N,Q,U,j,a2,F];obtain I|I:=ubS (ubj a) (by decide) 0;exact jLb fun A=>FQ.f8 Ut 4 g1 ay ie lm high.eq j I;obtain F|F:=step53 k 52;exact jLb fun A=>FQ.f8 Ut 5 g1 g2 ie lm high.eq S N F;linarith only[g6,g3,h0,ut,hg,ie,lm,high.eq,N,Q,U,j,a2,F]
   ·rcases se S N with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[g6,g8,g5,g1,g2,g3,un,ut,lm,high.eq,high.w2,S,N,y7]
    ·linarith only[g6,g8,g5,g1,g2,g3,un,ut,lm,high.eq,high.w2,S,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g8,g5,g1,g2,g3,un,ut,lm,la,high.eq,high.w2,S,b1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g8,g5,g1,g2,g3,un,ut,lm,la,high.eq,high.w2,S,b1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g8,g5,g1,g2,g7,g3,un,ut,lm,la,high.eq,S,b1,y]
theorem uDd4:Rules53 .f 64 ⟨313513874,156757107,-245700146,54133908,68716764,-122850073,-22681936,0,20827349,81661753,0,150000500,-47191225,0,3119778,0,1157072⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,re,un,ut,ezr,erz,t0,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   obtain D|D:=h.byR74 7;exact jLb fun A=>FQ.f6 Uv 0 h.q.hv.1 ez kwz tf D;obtain I|I:=ubV hb0 (by decide) (-2);linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,un,ut,uk,ez,kz,kwz,y0,I];rcases h.neg hz with F|⟨F,V⟩;linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,un,ut,ez,y0,D,I,F];linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,un,ut,ez,tf,y0,D,F,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨a9,a6⟩|⟨a9,a6⟩;rcases hf with D|D;rcases more (by omega) with I|I;linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,cm,hg,a6,D,I];linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,cm,hg,a9,a6,I];rcases more (by omega) with I|I;linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,cm,hg,a9,a6,I];linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,cm,hg,a9,a6,I];linarith only[h.q.hL,h.q.hi,h.bi,h.so,un,ut,uv,cm,ie,gr,her,a9,a6]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g1:=h.bi
  have g2:=h.q.hi
  have g3:=h.so
  have g5:=h.q.he.2
  have g6:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain S|S:=h.step hg
  ·specialize eqn S
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨N,Q⟩|⟨N,Q,U,s⟩|⟨N,Q,U,s⟩|⟨N,Q,U⟩
   ·rcases nu with D|D;linarith only[g6,g5,g2,g1,g3,un,ut,uv,av,hg,hk,hL,N,Q,D];linarith only[g6,g5,g2,g1,g3,un,ut,uv,hg,hk,hL,N,Q,D]
   ·rcases nu with D|D;linarith only[g6,g5,g2,g1,g3,un,ut,uv,av,hg,hk,N,Q,s,D];linarith only[g6,g5,g2,g1,g3,un,ut,uv,hg,hk,N,Q,s,D]
   ·rcases nu with D|D;linarith only[g6,g5,g2,g1,g3,un,ut,uv,av,hg,hk,N,Q,s,D];obtain I|I:=h.byR74 15;linarith only[g6,g5,h.q.hv.2,g1,g3,un,ut,hg,hk,N,Q,s,D,I];linarith only[g6,g2,g1,g3,un,ut,uv,ie,hk,S,Q,s,I]
   ·rcases h.vCases with D|⟨D,j,a2,b2,b8,a5⟩
    ·linarith only[g6,g2,h.q.hr,h.q.hs,g1,un,ut,ue,hk,S,N,U,D]
    ·have vr:=hv D
     obtain I|I:=h.byR74 0;exact jLb fun A=>FQ.f2 Uz 0 g5 vr I;linarith only[g6,g2,g1,g3,h.pay.pole.1,ie,hk,S,N,U,D,a5,I]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[g5,g2,g1,g3,un,ut,uv,av,cm,hs,rv,lmu,S,y,D]
   ·rcases uca nuq with I|⟨I,O⟩
    ·linarith only[g5,g2,g1,g3,un,ut,uv,cm,hk,lmu,S,y,D,I]
    ·rcases h.bucket hg with F|⟨F,V⟩|⟨F,V⟩|⟨F,V⟩
     ·exact jLb fun A=>FQ.f1 UA 0 S F
     ·linarith only[g5,g2,g1,g3,re,un,ut,hk,rv,S,y,I,O,V]
     ·rcases h.vCases with J|⟨J,o,b9,c0,c4,c2⟩
      ·linarith only[g2,h.q.hr,h.q.hs,g1,un,ut,ue,hk,y,I,O,F,V,J]
      ·have vr:=hv J
       obtain K|K:=h.byR74 0;exact jLb fun A=>FQ.f2 Uz 0 g5 vr K;linarith only[g2,g1,g3,h.pay.pole.1,ie,hk,y,I,O,F,V,J,c2,K]
     ·linarith only[g5,g2,g1,g3,un,ut,ue,cm,hk,rv,y,I,O,V]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g1:=h.bi
  have g2:=h.q.hc
  have g3:=h.q.hi
  have g5:=h.q.he.2
  have g7:=h.q.hL
  have g8:=h.q.ha
  have g9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with S|⟨S,b1⟩|⟨S,b1⟩|⟨S,b1⟩
  ·specialize one S
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨N,Q,U,s⟩|⟨N,Q,U⟩|⟨N,Q,U⟩|⟨N,Q⟩|⟨N,Q,U,s⟩|⟨N,Q,U⟩|⟨N,Q,U,_⟩|⟨N,Q⟩
   ·exact jLb fun A=>FQ.f8 Ut 1 h.q.hv.1 h.q.hv.2 g8 h.b0 h.so hg hw high.eq N
   ·exact jLb fun A=>FQ.f8 Ut 2 h.q.hv.1 h.q.hv.2 g8 h.b0 h.so hg hw high.eq N
   ·linarith only[g2,h.q.hv.1,g8,h.so,un,ut,hg,ie,la,hw,high.eq,N,Q,U]
   ·linarith only[g2,g7,g5,g3,g1,h.so,un,ut,uv,av,hg,high.eq,N,Q]
   ·linarith only[g2,g5,g3,g1,h.so,un,ut,uv,av,hg,high.eq,N,Q,s]
   ·obtain D|D:=h.byR74 22;linarith only[g2,g7,g5,g3,g1,un,ut,av,hg,la,high.eq,N,U,D];rcases h.vCases with I|⟨I,O,B,a3,b7,c3⟩;linarith only[g2,g7,h.q.he.1,g3,g1,h.so,un,ut,S,N,U,D,I];linarith only[g2,g7,g3,g1,g9,ie,high.eq,S,N,U,D,I,O,c3]
   ·rcases h.vCases with D|⟨D,j,a2,b2,b8,a5⟩;rcases h.ubv high with ⟨I,O⟩|⟨I,O,B,a3⟩|⟨I,O,B,a3⟩|⟨I,O,B,a3,b7⟩|⟨I,O,B,a3,b7⟩;linarith only[g2,g5,g3,g8,g1,av,lm,high.eq,S,N,Q,U,D,I];obtain F|F:=step53 k 53;obtain J|J:=step53 r 42;exact jLb fun A=>FQ.f7 UF 0 h.q.hv.1 h.q.hv.2 g8 hg lm high.eq O J;linarith only[g2,g1,g9,ut,high.eq,S,N,Q,U,D,O,B,F,J];linarith only[g2,g5,g3,g8,g1,g9,ut,high.eq,S,N,Q,U,D,F];obtain F|F:=step53 k 53;exact jLb fun A=>FQ.f8 Ut 6 g5 lm high.eq S N D O F;linarith only[g2,g5,g3,g8,g1,g9,ut,high.eq,S,N,Q,U,D,F];linarith only[g2,h.q.he.1,g1,g9,ut,ie,lm,high.eq,S,N,Q,U,D,O];linarith only[g2,h.q.he.1,g1,g9,ut,ie,lm,high.eq,S,N,Q,U,D,O];rcases h.ubv high with ⟨I,O⟩|⟨I,O,B,a3⟩|⟨I,O,B,a3⟩|⟨I,O,B,a3,b7⟩|⟨I,O,B,a3,b7⟩;exact jLb fun A=>FQ.f1 UA 1 b8 I;obtain F|F:=h.byR74 21;exact jLb fun A=>FQ.f7 UF 1 g5 h.q.hv.2 hg high.eq high.w2 D j F;linarith only[g2,g3,g1,g9,ie,high.eq,S,N,Q,U,D,j,a5,F];exact jLb fun A=>FQ.f6 Uv 4 g5 g3 high.w2 D j B;exact jLb fun A=>FQ.f6 Uv 5 ie high.w2 D j O;exact jLb fun A=>FQ.f6 Uv 5 ie high.w2 D j O
   ·rcases se S N with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[g2,g7,g5,g3,g1,un,ut,uv,high.w2,high.w5,S,N,y7]
    ·linarith only[g2,g7,g5,g3,g1,un,ut,uv,high.w2,high.w5,S,Q,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g7,g5,g3,g1,h.so,un,ut,uv,av,high.eq,high.w2,S,b1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g7,g5,g3,g1,h.so,un,ut,uv,av,high.eq,high.w2,S,b1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[g7,g5,g3,g1,h.so,un,ut,uv,av,high.eq,high.w2,S,b1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsStableF6463

section ProofsStationaryE256Bound64
namespace ProximityPrize.SubmissionBinaryLower
private def YV:FQ.R:=.le (.mulr Q3 3) Q0e
private def YC:FQ.R:=.eq Q3 Qe6
private def YB:FQ.R:=.le (.add Xj1 Qje) QsX
private def Jj:FQ.R:=.le QAh (.sub ZVY QJ)




private abbrev UO:List FQ.C:=[⟨[QbV,QmO,ZRb,Vof],[2,1,3,2]⟩,⟨[QbV,ZRb,QmO,Vof],[2,3,1,2]⟩]
private theorem UD:FQ.allOk 3 UO=true:=by decide +kernel
private abbrev UP:List FQ.C:=[⟨[Xo,Qb,Qr,QZw,Qa3],[3,2,1,1,2]⟩]
private theorem UW:FQ.allOk 4 UP=true:=by decide +kernel
private abbrev UQ:List FQ.C:=[⟨[Qd4,Qj,Qp,Qk,Qb8,VrV,.le (.sub XI8 QW) Qi4],[2,7,3,1,1,3,2]⟩,⟨[QbV,Wz,QK4,ZuX,XdA,.le Zyt WbB,VcO],[8,4,1,2,2,3,2]⟩,⟨[QK4,YC,.le (.mul 4 W15) WbB,YB,VcO],[1,2,3,2,6]⟩,⟨[QK4,YC,YB,.le (.mul 4 (.add (.k 136) Q1)) WbB,VcP],[1,2,2,3,6]⟩,⟨[QK4,YC,YB,.le (.mul 4 Xgr) WbB,VuG],[1,2,2,3,6]⟩,⟨[QK4,YC,YB,.le (.mul 4 (.add (.k 152) Q1)) WbB,.le QW W2N],[1,2,2,3,6]⟩,⟨[QK4,YC,YB,.le (.mul 4 (.add (.k 160) Q1)) WbB,.le QW WQX],[1,2,2,3,6]⟩,⟨[QK4,YC,YB,.le (.mul 4 (.add (.k 168) Q1)) WbB,.le QW ZxU],[1,2,2,3,6]⟩,⟨[QK4,YC,YB,.le (.mul 4 XHP) WbB,.le QW Xib],[1,2,2,3,6]⟩,⟨[QK4,YC,YB,.le (.mul 4 XHR) WbB,.le QW ZUF],[1,2,2,3,6]⟩,⟨[QK4,YC,YB,.le (.mul 4 (.add (.k 200) Q1)) WbB,.le QW (.mul 16 QnZ)],[1,2,2,3,6]⟩,⟨[QK4,YC,YB,.le (.mul 4 (.add (.k 208) Q1)) WbB,.le QW (.mul 16 QFc)],[1,2,2,3,6]⟩,⟨[QbV,QK4,XdA,.le QD3 XMv,.le (.mul 4 WqS) WbB,VcP],[4,3,2,2,3,2]⟩,⟨[Qk,QM9,WqF,QK4,Wkq,.le QAh XMv,.le QJ (.k 342)],[4,8,8,(-3),3,1,6]⟩]
private theorem Us:FQ.allOk 6 UQ=true:=by decide +kernel
private abbrev UR:List FQ.C:=[⟨[Qc3,Qw,QT5,ZRp,YV,WaE,.le Zyt W2f,.le WqO ZVk],[8,12,3,6,2,6,5,4]⟩,⟨[Qk,Xe,Qew,QkY,Qhj,Qk9,Vb3],[6,2,4,2,3,3,1]⟩,⟨[Qj,QT5,YV,WaE,.le QD3 (.sub ZVY QJ),.le (.mul 4 WqS) W2f,.le WqO (.mul 4 (.k 58))],[4,9,2,6,6,5,4]⟩,⟨[Qj,QT5,YV,WaE,Jj,.le Wle Q3,.le WqO (.mul 4 (.k 57))],[16,6,3,4,4,5,6]⟩,⟨[Qj,QT5,YV,WaE,Jj,.le XME (.mul 2 (.neg (.k 48))),.le WqO (.mul 4 (.k 61))],[2,2,1,3,3,5,2]⟩,⟨[Qc3,WPY,QT5,ZH,QnH,.le Q0e (.mulr Q3 2),.le WRe W2f,.le WqO (.mul 4 (.k 40))],[2,2,(-1),(-6),2,1,3,2]⟩]
private theorem Ux:FQ.allOk 7 UR=true:=by decide +kernel


private abbrev UT:List FQ.C:=[⟨[Qk,Xe,Qgw,QDD,QsG,QZQ,QHP,.le Wrn Q9,.le QJ (.k 239)],[6,4,2,2,6,3,4,5,6]⟩]
private theorem UE:FQ.allOk 9 UT=true:=by decide +kernel






end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uDds {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g1:=h.q.hc
  have g3:=h.pay.pole.1
  have g5:=h.q.hv.2
  have g7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with D|D|D
  ·rcases h.ucJ with ⟨I,O⟩|⟨I,O⟩|⟨I,O,B,a3⟩|⟨I,O,B,a3⟩|⟨I,O,B,a3⟩|⟨I,O,B,a3⟩|⟨I,O,B,a3⟩
   ·linarith only[g1,g7,g5,h.q.hr,h.bi,h.so,yn,ez,ezr,D,I]
   ·obtain F|F:=step53 k (-1)
    ·linarith only[g1,g7,g5,h.q.hr,h.so,g3,ut,yn,ez,D,F]
    ·rcases h.vCases with J|⟨J,o,b9,c0,c4,c2⟩
     ·obtain K|K:=step53 e 0;obtain W|W:=step53 b 0;linarith only[g1,h.q.he.1,h.q.hi,h.so,g3,ut,yn,erz,F,J,W];linarith only[g1,h.bi,g3,ut,yn,ay,D,O,F,J,K,W];linarith only[g1,g7,h.bi,g3,ut,yn,ay,ez,erz,D,O,K]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv J
      linarith only[g1,h.q.hi,h.bi,g3,yn,D,O,J,o,c2,ve,vr]
   ·linarith only[g1,g5,h.bi,h.so,g3,ut,yn,ay,ez,D,O,B]
   ·linarith only[g1,g5,h.bi,h.so,g3,ut,yn,ay,ez,D,O,B]
   ·linarith only[g1,g5,h.bi,h.so,g3,ut,yn,ay,ez,D,O,B]
   ·linarith only[g1,g5,h.bi,h.so,g3,ut,yn,ay,ez,D,O,B]
   ·linarith only[g1,g5,h.bi,h.so,g3,ut,yn,ay,ez,D,O,B]
  ·linarith only[g1,h.q.he.1,g7,g5,h.bi,un,ut,yn,ay,hmin,erz,az,D]
  ·linarith only[g1,g7,g5,h.bi,h.so,un,ut,yn,hmin,ez,kwz,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g1:=h.q.hc
  have g5:=h.q.he.2
  have g6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain D|D:=ubV hb0 (by omega) 0;obtain I|I:=step53 w 1;rcases h.vCases with F|⟨F,V,a4,b3,c1,b6⟩;obtain J|J:=ubV hb0 (by omega) (-1);linarith only[g1,g5,g6,h.q.hK,h.bi,h.so,un,ut,yn,hmin,hg,F,J];obtain K|K:=step53 e 0;linarith only[g1,h.bi,h.so,un,ut,uk,yn,hmin,hg,ie,D,F,K];obtain W|W:=step53 b 0;linarith only[g1,h.q.hi,h.so,re,un,ut,yn,hmin,hg,D,F,K,W];linarith only[g1,h.bi,re,un,ut,yn,hmin,hg,I,F,J,K,W];obtain J|J:=step53 w (-1);obtain K|K:=ubV hb0 (by omega) (-1);linarith only[g1,g5,g6,h.bi,h.so,h.pay.pole.1,un,uk,yn,hmin,hg,F,K];linarith only[g1,g5,h.q.hi,h.bi,h.pay.pole.1,yn,hmin,hg,F,a4,b6,J,K];obtain K|K:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f3 UD 0 g5 b3 J K;linarith only[g1,g6,h.bi,h.so,h.pay.pole.1,yn,hmin,hg,ie,D,F,b6,K];obtain F|F:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f6 Us 0 g5 h.q.hv.1 g6 h.b0 h.so I F;linarith only[g1,h.q.hv.1,g6,h.bi,h.so,un,ut,yn,hmin,hg,ie,D,F];linarith only[g1,g5,g6,h.bi,h.so,un,ut,uv,yn,hmin,hg,hw,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g1:=h.bi
  have g2:=h.pay.pole.1
  have g3:=h.q.hv.2
  have g5:=h.so
  have g6:=h.q.he.2
  have g7:=h.q.hc
  have g8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with D|⟨D,j,a2,b2,b8,a5⟩
  ·rcases h.ubv high.toHigh53 with ⟨I,O⟩|⟨I,O,B,a3⟩|⟨I,O,B,a3⟩|⟨I,O,B,a3,b7⟩|⟨I,O,B,a3,b7⟩
   ·rcases h.uCases with F|⟨F,V,a4,b3,c1⟩;obtain J|J:=ubV hb0 (by omega) 2;linarith only[g7,g8,g3,g1,g5,yn,hmin,hg,ie,la,high.eq,I,F,J];rcases h.bucket hg with K|⟨K,b4⟩|⟨K,b4⟩|⟨K,b4⟩;linarith only[g7,g3,g1,yn,ay,hmin,ie,lm,high.eq,D,I,F,J,K];linarith only[g3,g1,g5,yn,hmin,ie,lm,la,high.eq,D,I,F,K,b4];linarith only[g3,g1,g5,yn,cm,hmin,ie,lm,la,high.eq,D,I,F,K];linarith only[g3,g1,g5,yn,cm,hmin,ie,lm,la,high.eq,D,I,F,b4];obtain J|J:=ubV hb0 (by omega) 2;linarith only[g7,g6,g8,g3,g1,g5,um,ay,hmin,hg,high.eq,I,a4,J];rcases h.bucket hg with K|⟨K,b4⟩|⟨K,b4⟩|⟨K,b4⟩;linarith only[g7,g3,g1,um,ay,hmin,ie,lm,high.eq,D,I,a4,J,K];linarith only[g6,g3,g1,g5,um,ay,hmin,lm,high.eq,D,I,a4,K,b4];linarith only[g6,g3,g1,g5,um,ay,cm,hmin,lm,high.eq,D,I,a4,K];linarith only[g6,g3,g1,g5,um,ay,cm,hmin,lm,high.eq,D,I,a4,b4]
   ·obtain F|F:=ubV hb0 (by omega) 2;linarith only[g7,g8,g3,g1,g5,g2,ut,yn,hmin,hg,ie,la,high.eq,F];rcases h.bucket hg with J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩;obtain K|K:=ubV hgap (by decide) 43;linarith only[g7,g6,g1,g2,ut,yn,hmin,high.eq,D,O,B,F,J,K];obtain W|W:=ubV hkpe (by decide) 54;exact jLb fun A=>FQ.f7 Ux 0 g6 h.q.ha high.eq O F J K W;obtain l|l:=h.byH74 16;exact jLb fun A=>FQ.f6 Us 1 g6 h.q.ha high.eq O J K l;linarith only[g7,g6,g3,g1,g2,ut,yn,high.eq,high.w2,D,O,F,J,l];linarith only[g6,g3,g1,g5,g2,ut,ay,hmin,la,high.eq,D,O,J,o];obtain K|K:=ubV hb0 (by omega) 7;linarith only[g8,g3,g1,g5,g2,ut,yn,cm,hmin,ie,la,high.eq,J,K];obtain W|W:=ubV hgap (by decide) 128;linarith only[g1,g5,g2,ut,ay,cm,hmin,high.eq,D,O,B,J,K,W];obtain l|l:=ubV hgre (by decide) 1;obtain a0|a0:=h.byH74 16;exact jLb fun A=>FQ.f6 Us 2 high.eq J W l a0;obtain a1|a1:=ubV hgap (by decide) 136;linarith only[g1,g5,g2,ut,ay,cm,high.eq,D,O,B,J,K,a0,a1];obtain a7|a7:=h.byH74 17;exact jLb fun A=>FQ.f6 Us 3 high.eq J l a1 a7;obtain a8|a8:=ubV hgap (by decide) 144;linarith only[g1,g5,g2,ut,ay,cm,high.eq,D,O,B,J,K,a7,a8];obtain b5|b5:=h.byH74 18;exact jLb fun A=>FQ.f6 Us 4 high.eq J l a8 b5;obtain c6|c6:=ubV hgap (by decide) 152;linarith only[g1,g5,g2,ut,ay,cm,high.eq,D,O,B,J,K,b5,c6];obtain c7|c7:=h.byH74 19;exact jLb fun A=>FQ.f6 Us 5 high.eq J l c6 c7;obtain c8|c8:=ubV hgap (by decide) 160;linarith only[g1,g5,g2,ut,ay,cm,high.eq,D,O,B,J,K,c7,c8];obtain c9|c9:=h.byH74 20;exact jLb fun A=>FQ.f6 Us 6 high.eq J l c8 c9;obtain d0|d0:=ubV hgap (by decide) 168;linarith only[g1,g5,g2,ut,ay,cm,high.eq,D,O,B,J,K,c9,d0];obtain d1|d1:=h.byH74 21;exact jLb fun A=>FQ.f6 Us 7 high.eq J l d0 d1;obtain d2|d2:=ubV hgap (by decide) 176;linarith only[g1,g5,g2,ut,ay,cm,high.eq,D,O,B,J,K,d1,d2];obtain d3|d3:=h.byH74 22;exact jLb fun A=>FQ.f6 Us 8 high.eq J l d2 d3;obtain d4|d4:=ubV hgap (by decide) 184;linarith only[g1,g5,g2,ut,ay,cm,high.eq,D,O,B,J,K,d3,d4];obtain d5|d5:=h.byH74 23;exact jLb fun A=>FQ.f6 Us 9 high.eq J l d4 d5;obtain d6|d6:=ubV hkpe (by decide) 192;linarith only[g8,h.q.ha,g1,g2,ut,yn,cm,ie,la,high.eq,O,J,d5,d6];obtain d7|d7:=h.byH74 24;linarith only[g6,g1,g2,ut,ay,high.eq,D,O,B,J,o,K,d6,d7];obtain d8|d8:=ubV hgap (by decide) 200;linarith only[g1,g5,g2,ut,ay,cm,high.eq,D,O,B,J,K,d7,d8];obtain d9|d9:=h.byH74 25;exact jLb fun A=>FQ.f6 Us 10 high.eq J l d8 d9;obtain e0|e0:=ubV hgap (by decide) 208;linarith only[g1,g5,g2,ut,ay,cm,high.eq,D,O,B,J,K,d9,e0];obtain e1|e1:=h.byH74 26;exact jLb fun A=>FQ.f6 Us 11 high.eq J l e0 e1;obtain e2|e2:=ubV hkpe (by decide) 216;linarith only[g8,h.q.ha,g1,g2,ut,yn,cm,ie,la,high.eq,O,J,e1,e2];obtain e3|e3:=h.byH74 27;linarith only[g6,g1,g2,ut,ay,high.eq,D,O,B,J,o,K,e2,e3];linarith only[g3,g1,g2,ut,yn,cm,high.eq,D,O,B,J,K,l,e3];obtain a0|a0:=ubV hb0 (by omega) 8;linarith only[g6,g8,g3,h.q.ha,g2,ut,yn,cm,la,high.eq,J,W,l,a0];linarith only[g3,h.q.ha,g1,g2,ut,yn,cm,lm,high.eq,D,B,J,W,a0];linarith only[g6,g3,g1,g5,g2,ut,yn,cm,hmin,la,high.eq,D,O,o]
   ·obtain F|F:=ubV hb0 (by omega) 2;linarith only[g7,g6,h.q.hi,g8,g1,g5,g2,ut,ay,hmin,hg,high.eq,B,F];rcases h.bucket hg with J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩;linarith only[g7,g6,g1,g2,ut,yn,ay,hmin,lm,high.eq,D,O,F,J];linarith only[g6,g1,g5,g2,ut,yn,hmin,lm,la,high.eq,D,O,J,o];obtain K|K:=ubV hb0 (by omega) 7;linarith only[g6,h.q.hi,g8,g1,g5,g2,ut,ay,cm,hmin,high.eq,B,J,K];obtain W|W:=step53 b 0;linarith only[h.q.hi,g2,ut,yn,ay,cm,hmin,lm,high.eq,D,O,J,K,W];exact jLb fun A=>FQ.f4 UW 0 g6 g1 D O W;linarith only[g6,g1,g5,g2,ut,yn,cm,hmin,lm,la,high.eq,D,O,o]
   ·obtain F|F:=ubV hb0 (by omega) 2;linarith only[g7,g8,g3,g5,g2,ut,ay,hmin,hg,ie,hw,high.eq,O,F];rcases h.bucket hg with J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩;obtain K|K:=ubV htri (by decide) 0;exact jLb fun A=>FQ.f7 Ux 1 g8 g3 ie lm high.eq O K;obtain W|W:=ubV hkpe (by decide) 54;linarith only[g7,g1,g2,ut,ay,hmin,ie,lm,high.eq,D,F,J,K,W];obtain l|l:=h.byH74 16;linarith only[g7,g3,g1,g2,ut,ay,ie,high.eq,high.w5,D,F,J,W,l];obtain a0|a0:=ubV hgap (by decide) 45;obtain a1|a1:=ubS (ubj a) (by decide) 1;linarith only[g7,g1,g2,ut,ay,ie,lm,high.eq,D,F,J,l,a0,a1];linarith only[g7,g3,g1,g2,ut,ya,ie,lm,high.w5,D,F,J,l,a1];obtain a1|a1:=ubV hkpe (by decide) 58;exact jLb fun A=>FQ.f7 Ux 2 h.q.he.1 high.eq F J K a0 a1;obtain a7|a7:=h.byH74 17;exact jLb fun A=>FQ.f6 Us 12 g6 high.eq J K a0 a7;obtain a8|a8:=step53 k 239;exact jLb fun A=>FQ.f9 UE 0 g8 g3 ie lm high.eq F J a7 a8;obtain b5|b5:=h.byH74 18;linarith only[g7,g3,g1,g2,ut,ay,ie,lm,high.eq,D,J,K,a8,b5];linarith only[g7,g3,g1,g2,ut,ay,ie,lm,high.eq,D,F,J,K,b5];linarith only[g8,g3,g1,g5,g2,ut,ay,hmin,ie,lm,high.eq,O,J,o];obtain K|K:=ubV hb0 (by omega) 8;linarith only[g8,g3,g1,g5,g2,ut,ay,cm,hmin,ie,high.eq,O,J,K];linarith only[g3,g1,g2,ut,ay,cm,hmin,ie,lm,high.eq,D,O,J,K];linarith only[g8,g3,g1,g5,g2,ut,ay,cm,hmin,ie,lm,high.eq,O,o]
   ·obtain F|F:=ubV hb0 (by omega) 2;linarith only[g7,g8,g3,g5,g2,ut,ay,hmin,hg,ie,hw,high.eq,O,F];rcases h.bucket hg with J|⟨J,o⟩|⟨J,o⟩|⟨J,o⟩;obtain K|K:=ubV htri (by decide) 0;exact jLb fun A=>FQ.f7 Ux 1 g8 g3 ie lm high.eq O K;obtain W|W:=ubV hkpe (by decide) 54;linarith only[g7,g1,g2,ut,ay,hmin,ie,lm,high.eq,D,F,J,K,W];obtain l|l:=h.byH74 16;linarith only[g7,g3,g1,g2,ut,ay,ie,high.eq,high.w5,D,F,J,W,l];obtain a0|a0:=ubV hgap (by decide) 45;obtain a1|a1:=ubS (ubj a) (by decide) 1;linarith only[g7,g1,g2,ut,ay,ie,lm,high.eq,D,F,J,l,a0,a1];linarith only[g7,g3,g1,g2,ut,ya,ie,lm,high.w5,D,F,J,l,a1];obtain a1|a1:=ubV hkpe (by decide) 58;exact jLb fun A=>FQ.f7 Ux 2 h.q.he.1 high.eq F J K a0 a1;obtain a7|a7:=h.byH74 17;exact jLb fun A=>FQ.f6 Us 12 g6 high.eq J K a0 a7;obtain a8|a8:=step53 k 239;exact jLb fun A=>FQ.f9 UE 0 g8 g3 ie lm high.eq F J a7 a8;obtain b5|b5:=h.byH74 18;linarith only[g7,g3,g1,g2,ut,ay,ie,lm,high.eq,D,J,K,a8,b5];linarith only[g7,g3,g1,g2,ut,ay,ie,lm,high.eq,D,F,J,K,b5];linarith only[g8,g3,g1,g5,g2,ut,ay,hmin,ie,lm,high.eq,O,J,o];obtain K|K:=ubV hb0 (by omega) 8;linarith only[g8,g3,g1,g5,g2,ut,ay,cm,hmin,ie,high.eq,O,J,K];linarith only[g3,g1,g2,ut,ay,cm,hmin,ie,lm,high.eq,D,O,J,K];linarith only[g8,g3,g1,g5,g2,ut,ay,cm,hmin,ie,lm,high.eq,O,o]
  ·obtain I|I:=ubV hb0 (by omega) 2;linarith only[g7,g6,g3,g1,g5,g2,yn,hmin,hg,high.eq,D,j,a5,I];rcases h.bucket hg with F|⟨F,V⟩|⟨F,V⟩|⟨F,V⟩;linarith only[g7,g6,g3,g1,g2,ay,hmin,high.eq,high.w2,D,j,a5,I,F];linarith only[g6,g3,g1,g5,g2,yn,ay,hmin,high.eq,high.w2,D,a5,F,V];linarith only[g6,g3,g1,g5,g2,yn,ay,cm,hmin,high.eq,high.w2,D,a5,F];linarith only[g6,g3,g1,g5,g2,yn,cm,hmin,high.eq,high.w2,D,j,a5,V]
theorem uDdr {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,un,ut,yn,erz,kz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain D|D:=ubV hb0 (by omega) 0;obtain I|I:=step53 w (-1);obtain F|F:=ubV hb0 (by omega) (-1);linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,un,ut,uv,yn,hmin,hg,F];linarith only[h.q.hc,h.q.hi,h.bi,un,ut,uv,ue,yn,hmin,hg,ie,I,F];rcases h.vCases with F|⟨F,V,a4,b3,c1,b6⟩;linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,un,ut,ue,yn,hmin,hg,D,F];obtain J|J:=ubV hwke (by decide) 0;exact jLb fun A=>FQ.f3 UD 1 h.q.he.2 I b3 J;linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hmin,hg,ie,D,F,b6,J];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hmin,hg,hw,D]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have g1:=h.bi
  have g2:=h.q.hi
  have g3:=h.pay.pole.1
  have g5:=h.q.hc
  have g6:=h.q.he.1
  have g8:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with D|⟨D,j,a2,b2,b8,a5⟩;obtain I|I:=ubV hb0 (by omega) 2;linarith only[g5,g2,g1,h.so,un,ut,yn,ya,hmin,hg,la,high.eq,D,I];rcases h.bucket hg with F|⟨F,V⟩|⟨F,V⟩|⟨F,V⟩;rcases h.ubv high.toHigh53 with ⟨J,o⟩|⟨J,o,b9,c0⟩|⟨J,o,b9,c0⟩|⟨J,o,b9,c0,c4⟩|⟨J,o,b9,c0,c4⟩;linarith only[g5,g6,g2,g1,av,yn,ay,hmin,lm,high.eq,D,I,F,J];linarith only[g5,g2,g1,g3,ut,yn,hmin,lm,high.eq,high.w2,D,I,F,o];linarith only[g5,g2,g1,g3,ut,yn,ay,hmin,lm,high.eq,D,I,F,o];obtain K|K:=ubV htri (by decide) 1;linarith only[g5,g1,g3,ut,ay,hmin,ie,lm,high.eq,D,I,F,o,K];obtain W|W:=step53 w 342;exact jLb fun A=>FQ.f6 Us 13 g6 hmin hg high.eq o K W;obtain l|l:=h.byH74 16;linarith only[g5,g6,g2,g1,g3,ut,ay,lm,high.eq,D,I,F,W,l];obtain a0|a0:=ubV hkpe (by decide) 57;exact jLb fun A=>FQ.f7 Ux 3 g6 high.eq I F K l a0;obtain a1|a1:=h.byH74 17;linarith only[g5,g6,g2,g1,g3,ut,ay,high.eq,high.w5,D,I,F,a0,a1];obtain a7|a7:=ubV hrp (by decide) (-48);obtain a8|a8:=ubV hkpe (by decide) 61;exact jLb fun A=>FQ.f7 Ux 4 g6 high.eq I F K a7 a8;linarith only[g5,g6,g2,g1,g3,ut,ay,lm,high.eq,D,I,F,K,a8];linarith only[g5,g6,g2,g1,g3,ut,ay,high.eq,high.w5,D,I,F,a1,a7];obtain K|K:=ubV htri (by decide) 1;linarith only[g5,g1,g3,ut,ay,hmin,ie,lm,high.eq,D,I,F,o,K];obtain W|W:=step53 w 342;exact jLb fun A=>FQ.f6 Us 13 g6 hmin hg high.eq o K W;obtain l|l:=h.byH74 16;linarith only[g5,g6,g2,g1,g3,ut,ay,lm,high.eq,D,I,F,W,l];obtain a0|a0:=ubV hkpe (by decide) 57;exact jLb fun A=>FQ.f7 Ux 3 g6 high.eq I F K l a0;obtain a1|a1:=h.byH74 17;linarith only[g5,g6,g2,g1,g3,ut,ay,high.eq,high.w5,D,I,F,a0,a1];obtain a7|a7:=ubV hrp (by decide) (-48);obtain a8|a8:=ubV hkpe (by decide) 61;exact jLb fun A=>FQ.f7 Ux 4 g6 high.eq I F K a7 a8;linarith only[g5,g6,g2,g1,g3,ut,ay,lm,high.eq,D,I,F,K,a8];linarith only[g5,g6,g2,g1,g3,ut,ay,high.eq,high.w5,D,I,F,a1,a7];linarith only[g2,g1,h.so,un,ut,yn,hmin,lm,la,high.eq,high.w2,D,F,V];linarith only[g2,g1,h.so,un,ut,yn,cm,hmin,lm,la,high.eq,high.w2,D,F];linarith only[g2,g1,h.so,un,ut,yn,ya,cm,hmin,lm,la,high.eq,D,V];obtain I|I:=ubV hb0 (by omega) 2;obtain F|F:=ubV hgap (by decide) 25;linarith only[g5,g2,g1,h.so,g3,yn,hmin,hg,ie,high.eq,D,j,a5,F];obtain J|J:=ubV hkpe (by decide) 40;exact jLb fun A=>FQ.f7 Ux 5 g8 hg high.eq j b2 I F J;linarith only[g5,g8,g2,g1,h.so,g3,yn,hg,high.eq,D,j,a5,I,J];rcases h.bucket hg with F|⟨F,V⟩|⟨F,V⟩|⟨F,V⟩;linarith only[g5,g8,g2,g1,g3,ay,hmin,high.eq,high.w2,D,j,a5,I,F];linarith only[g8,g2,g1,h.so,g3,yn,ay,hmin,high.eq,high.w2,D,a5,F,V];obtain J|J:=ubV hb0 (by omega) 7;linarith only[g8,g2,g1,h.so,g3,yn,cm,hmin,high.eq,D,j,a5,F,J];linarith only[g8,g2,g1,g3,ay,cm,hmin,high.eq,high.w2,D,j,a5,F,J];linarith only[g8,g2,g1,h.so,g3,yn,cm,hmin,high.eq,high.w2,D,j,a5,V]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsStationaryE256Bound64
