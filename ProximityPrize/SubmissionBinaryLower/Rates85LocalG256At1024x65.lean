import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s4_joint_01
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueShort70
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row1_72315
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row2_72046
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TZThree66
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
open AP73
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open FQ
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBWq:MixRules62 .skip 1024 ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have B:=h.q.hc
  have D:=h.q.hX
  have E:=h.pay.pole.1
  have F:=h.q.hv.1
  have J:=h.bi
  have M:=h.cz
  have R:=h.limit
  have S:=h.q.hi
  have U:=h.q.he.2
  have f:=h.q.he.1
  have m:=h.q.hv.2
  have n:=h.pay.floor
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,C,o,s⟩|⟨A,C⟩|⟨A,C⟩|⟨A,C⟩|⟨A,C⟩
  ·linarith only[ζ,B,S,F,h.q.hs,J,M,h.pay.pos,E,un,ezr,erz,A,o,s]
  ·rcases h.noGPay with W|⟨W,t⟩|W
   ·linarith only[f,F,m,h.b0,h.so,az,hz.hw,A,W]
   ·linarith only[ζ,B,D,f,F,m,h.q.hr,J,M,n,av,ezr,erz,A,C,t]
   ·rcases h.ucJ with ⟨P,Q⟩|⟨P,Q⟩|⟨P,Q,d,G⟩|⟨P,Q,d,G⟩|⟨P,Q,d,G⟩|⟨P,Q,d,G⟩|⟨P,Q,d,G⟩
    ·linarith only[ζ,B,D,f,F,m,h.q.hr,J,M,av,ezr,erz,A,C,W,Q]
    ·linarith only[ζ,B,D,U,S,J,M,R,E,un,ez,ezr,A,C,W,Q]
    ·linarith only[ζ,B,D,f,S,F,h.q.hr,J,M,R,ut,erz,A,C,P,G]
    ·linarith only[ζ,B,D,U,F,J,M,E,h.oddLimit,un,ay,ez,ezr,erz,A,C,G]
    ·linarith only[ζ,B,D,F,h.q.hr,J,M,ut,ue,ezr,erz,A,C,P,d,G]
    ·obtain g|g:=step53 p 5019
     ·rcases h.vCases with V|⟨V,x,A0,A1,A2,y⟩
      ·rcases h.neg hz with j|⟨j,A3⟩;obtain l|l:=step53 a 3;linarith only[ζ,B,D,J,M,R,ut,ez,A,C,P,G,g,V,j,l];linarith only[ζ,B,D,U,S,J,M,R,ut,erz,A,C,P,G,V,l];linarith only[ζ,B,D,U,J,M,R,E,ut,ue,ez,A,C,G,V,j]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
       linarith only[ζ,B,D,S,J,M,E,A,C,G,g,V,x,y,ve,vr]
     ·linarith only[ζ,B,D,S,F,J,M,R,E,un,ezr,erz,A,C,G,g]
    ·linarith only[ζ,B,D,U,S,J,M,R,E,un,ez,ezr,erz,A,C,G]
  ·linarith only[ζ,B,D,F,J,M,n,um,rb,ez,ezr,erz,az,hz.hw,A,C]
  ·linarith only[ζ,B,D,f,F,m,J,M,n,um,rb,ezr,erz,az,A,C]
  ·linarith only[ζ,B,D,U,S,J,M,h.pay.pos,ut,uk,ez,kz,kwz,A,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have C:=h.q.he.2
  have D:=h.q.hv.2
  have E:=h.q.hX
  have F:=h.q.hi
  have P:=h.pay.pos
  have Q:=h.cz
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,J⟩|⟨A,B,J⟩|⟨A,B⟩;rcases hf with M|M;linarith only[ζ,E,C,F,D,h.q.hK,h.b0,h.so,Q,P,ut,uv,cm,hg,B,M];linarith only[ζ,E,C,F,h.q.hv.1,h.q.ha,h.b0,h.so,Q,P,h.pay.pole.1,av,cm,hg,A,B,M];linarith only[ζ,E,C,F,D,h.b0,h.so,Q,P,ut,uv,cm,gr,her,A,B];linarith only[ζ,E,C,F,D,h.b0,h.so,Q,P,ut,uv,cm,gr,her,A,J];linarith only[ζ,E,C,F,D,h.bi,Q,h.pay.floor,ut,uv,av,cm,gr,her,hw,A,J];linarith only[ζ,E,C,F,D,h.bi,Q,h.pay.floor,ut,uv,av,cm,gr,her,hw,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pos
  have B:=h.q.he.2
  have D:=h.pay.pole.1
  have E:=h.q.hc
  have P:=h.q.hi
  have U:=h.cz
  have W:=h.q.hv.1
  have d:=h.bi
  have n:=h.q.ha
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨R,J⟩|⟨R,J,F,V⟩|⟨R,J,F,V⟩|⟨R,J,F⟩
   ·rcases nu with C|C;linarith only[ζ,E,B,P,W,n,d,U,A,D,av,hg,hk,hs,hX,R,J,C];linarith only[ζ,E,B,P,h.q.hv.2,d,U,A,ut,uv,hg,hk,hs,hX,R,J,C]
   ·rcases nu with C|C;linarith only[ζ,E,B,P,W,n,d,U,A,D,av,hg,hk,hs,R,F,V,C];linarith only[ζ,E,B,P,h.q.hv.2,d,U,A,ut,uv,hg,hk,hs,R,F,V,C]
   ·rcases nu with C|C;linarith only[ζ,E,B,P,W,n,d,U,A,D,av,hg,hk,hs,R,F,V,C];linarith only[ζ,E,B,P,h.q.hv.2,d,U,A,ut,uv,hg,hk,hs,R,F,V,C]
   ·rcases h.vCases with C|⟨C,o,s,x,A0,j⟩
    ·obtain S|S:=step53 k 0;rcases h.uCases with f|⟨f,l,A1,m,A2⟩;obtain g|g:=step53 i 0;linarith only[ζ,E,W,h.b0,h.so,U,A,D,un,ue,hk,Q,J,F,S,g];linarith only[ζ,E,B,h.b0,h.so,U,A,D,re,hk,Q,J,F,C,f,g];linarith only[ζ,E,B,d,U,A,uk,hk,Q,J,F,C,S,f,l,m];linarith only[ζ,E,B,P,d,U,A,re,ut,ue,hk,Q,J,F,C,S]
    ·have vr:=hv C
     obtain S|S:=h.byR74 0;linarith only[B,vr,S];linarith only[ζ,E,B,P,h.b0,h.so,U,A,D,hs,Q,J,F,C,j,S]
  ·have y:=rest (by clear * - Q;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C;linarith only[ζ,B,P,W,n,d,U,A,D,re,av,cm,hk,hs,xmu,Q,y,C];linarith only[ζ,B,P,d,U,A,D,ut,ue,cm,hk,hs,rv,xmu,Q,y,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=high.eq
  have B:=h.q.he.2
  have D:=h.q.hv.1
  have E:=h.q.hX
  have F:=h.pay.pos
  have M:=h.pay.pole.1
  have P:=h.q.hc
  have R:=h.cz
  have S:=h.q.hv.2
  have V:=h.q.hi
  have n:=h.pay.floor
  have t:=h.bi
  have A3:=h.q.ha
  have A4:=h.b0
  have A5:=high.w2
  have A7:=h.so
  have B3:=high.w5
  have B4:=h.q.he.1
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with C|⟨C,A0⟩|⟨C,A0⟩|⟨C,A0⟩
  ·have extra:=mainY C
   simp only[Main,ubq,skipSpec] at extra
   specialize one C
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨U,A1,A6,B5⟩|⟨U,A1,A6⟩|⟨U,A1,A6⟩|⟨U,A1⟩|⟨U,A1,A6,B5⟩|⟨U,A1,A6⟩|⟨U,A1,A6,_⟩|⟨U,A1⟩
   ·linarith only[D,S,A3,A4,A7,hg,hw,A,U]
   ·linarith only[D,S,A3,A4,A7,hg,hw,A,U]
   ·linarith only[ζ,P,E,B,D,A4,A7,R,F,ut,av,hg,la,hw,A,U,A6]
   ·rcases h.uCases with J|⟨J,j,m,x,B2⟩;obtain Q|Q:=h.byR74 460;linarith only[ζ,P,E,B,D,A3,A4,A7,R,F,M,hg,A,U,A1,J,Q];linarith only[ζ,P,E,B,V,A4,A7,R,F,M,un,uv,C,U,A1,Q];linarith only[ζ,P,E,B,V,D,A4,A7,R,F,um,hg,A,U,A1,j,m]
   ·rcases h.uCases with J|⟨J,j,m,x,B2⟩;obtain Q|Q:=step53 r 819;linarith only[ζ,P,B,D,A3,A4,R,F,M,hg,la,A,U,A6,B5,J,Q];linarith only[ζ,P,B,V,A4,R,F,M,av,hg,la,A,U,A6,B5,J,Q];linarith only[ζ,P,B,V,D,A4,A7,R,F,um,hg,A,U,A6,B5,j,m]
   ·linarith only[ζ,P,B,V,D,A4,A7,R,F,ut,av,hg,la,A,U,A1,A6]
   ·clear * - U extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se C U with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨J,j⟩|⟨J,j,m,x⟩|⟨J,j,m,x⟩|⟨J,j,m,x,B2⟩|⟨J,j,m,x,B2⟩
     ·rcases h.vCases with Q|⟨Q,B6,B8,C2,B9,C5⟩
      ·obtain f|f:=h.byR74 340
       ·linarith only[B,D,S,A3,hg,lm,f]
       ·rcases h.uCases with l|⟨l,C0,C3,C6,C7⟩
        ·obtain W|W:=step53 T 760
         ·obtain g|g:=step53 p 3351
          ·obtain d|d:=step53 a 1
           ·linarith only[D,un,ie,lm,A,C,U,j,f,W,g,d]
           ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with o|o
            ·linarith only[ay,d,o]
            ·obtain s|s:=step53 k 1108;linarith only[D,S,ie,lm,A,C,U,s];linarith only[ζ,P,E,B,t,R,un,A,B3,C,eq7,y7,j,Q,W,g,s]
          ·obtain d|d:=step53 w 1366;obtain o|o:=step53 k 1108;linarith only[D,ie,lm,A,C,U,f,d,o];obtain s|s:=step53 b 0;obtain A2|A2:=step53 i 0;obtain A9|A9:=step53 p 3406;obtain A8|A8:=step53 k 1109;linarith only[B4,lm,A,C,U,A2,A8];linarith only[B4,un,A,C,eq7,j,W,d,A9,A8];obtain A8|A8:=step53 k 1109;linarith only[B4,lm,A,C,U,A2,A8];linarith only[ζ,P,E,B,V,A3,R,C,eq7,y7,j,Q,f,l,W,s,A8];linarith only[ζ,P,E,B,R,A,C,y7,j,Q,f,l,W,d,o,s,A2];linarith only[ζ,P,E,B,t,R,A,C,y7,j,Q,f,l,W,d,o,s];obtain o|o:=h.byR74 341;linarith only[B,D,S,lm,A,C,d,o];linarith only[ζ,P,E,t,R,n,ie,A,B3,C,U,y7,j,Q,l,g,o]
         ·obtain g|g:=step53 k 1108;linarith only[D,S,ie,lm,A,C,U,g];obtain d|d:=step53 p 3355;obtain o|o:=step53 b 0;obtain s|s:=step53 i 0;linarith only[B4,n,A,B3,C,U,g,d,s];obtain A2|A2:=h.byT74 190;linarith only[l,W,A2];linarith only[ζ,P,E,B,R,n,A,C,eq7,y7,Q,f,l,g,o,s,A2];obtain s|s:=h.byT74 190;linarith only[l,W,s];linarith only[ζ,P,E,B,t,R,n,A,C,eq7,y7,Q,f,l,g,o,s];obtain o|o:=step53 b 0;obtain s|s:=step53 i 0;obtain A2|A2:=h.byT74 190;linarith only[l,W,A2];obtain A9|A9:=step53 k 1109;linarith only[B4,lm,A,C,U,s,A9];linarith only[ζ,P,E,B,V,A3,R,n,hg,A,eq7,y7,Q,l,o,A2,A9];obtain A2|A2:=h.byT74 190;linarith only[l,W,A2];linarith only[ζ,P,E,B,R,C,eq7,y7,Q,f,l,g,d,o,s,A2];obtain s|s:=h.byT74 190;linarith only[l,W,s];linarith only[ζ,P,E,B,t,R,C,eq7,y7,Q,f,l,g,d,o,s]
        ·obtain W|W:=h.byR74 341;linarith only[B,D,S,hg,lm,C3,W];obtain g|g:=step53 T 760;obtain d|d:=h.byT74 189;linarith only[ζ,P,E,t,R,um,ie,lm,A,B3,C,U,y7,j,Q,W,d];linarith only[l,g,d];obtain d|d:=h.byT74 189;linarith only[um,g,d];linarith only[ζ,P,E,B,S,t,R,n,um,A,B3,C,U,y7,Q,W,d]
      ·linarith only[J,B9]
     ·obtain Q|Q:=h.byR74 340;linarith only[B,D,S,A3,hg,lm,Q];rcases h.vCases with f|⟨f,C8,D2,D3,D4,C9⟩;obtain l|l:=step53 k 1109;obtain W|W:=step53 a 0;obtain g|g:=step53 r 682;linarith only[A3,hg,A,j,Q,g];linarith only[A,C,U,l,W,g];linarith only[ζ,P,E,S,t,R,ut,A,C,U,y7,J,j,m,x,f,W];linarith only[ζ,P,E,B,V,A3,t,R,ut,A,C,eq7,y7,J,x,f,l];linarith only[ζ,P,E,B,V,t,R,M,A,A5,C,U,y7,x,f,C8,C9]
     ·rcases h.vCases with Q|⟨Q,B6,B8,C2,B9,C5⟩;obtain f|f:=step53 k 1109;linarith only[B,lm,A,C,U,j,Q,f];linarith only[ζ,P,E,B,V,A3,t,R,ut,A,C,eq7,y7,J,x,Q,f];linarith only[B,V,A5,m,Q,B6]
     ·linarith only[ζ,P,E,S,t,R,ut,ie,lm,A,C,U,y7,J,j,m,x]
     ·linarith only[ζ,P,E,S,t,R,ut,ie,lm,A,C,U,y7,J,j,m,x]
    ·rcases h.ubv high with ⟨J,j⟩|⟨J,j,m,x⟩|⟨J,j,m,x⟩|⟨J,j,m,x,B2⟩|⟨J,j,m,x,B2⟩;linarith only[ζ,P,E,B,S,t,R,n,uv,av,lm,A,A5,C,A1,ge8,j];linarith only[ζ,P,E,D,S,A3,t,R,ut,A,A5,C,A1,ge8,J,m,x];linarith only[ζ,P,E,B,V,t,R,M,ut,uv,A,A5,B3,C,A1,ge8,x];linarith only[ζ,P,E,S,t,R,ut,ie,lm,A,C,A1,ge8,J,j,m,x];linarith only[ζ,P,E,B,t,R,ut,ie,lm,A,C,A1,ge8,J,j,m,x]
  ·have y:=rest (by clear * - C;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 C with J|⟨J,j⟩|J;linarith only[ζ,E,B,V,D,A4,A7,R,F,ut,av,la,A,C,A0,y,J];linarith only[ζ,E,B,V,D,A4,A7,R,F,ut,av,la,A,C,A0,y,J];linarith only[ζ,E,B,S,t,R,M,n,ut,av,lm,A,A5,C,A0,y,J]
  ·have y:=rest (by clear * - C;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 C with J|⟨J,j,m⟩|J
   ·linarith only[ζ,E,B,V,D,A4,A7,R,F,ut,av,la,A,C,A0,y,J]
   ·rcases h.uCases with Q|⟨Q,B6,B8,C2,B9⟩
    ·obtain f|f:=h.byR74 1023
     ·linarith only[B,D,S,A3,lm,C,f]
     ·rcases h.vCases with l|⟨l,C0,C3,C6,C7,D5⟩
      ·rcases h.ueM high with ⟨W,B1⟩|W|⟨W,B1,C4,D0⟩|⟨W,B1,C4,D0⟩
       ·obtain g|g:=h.byT74 0;linarith only[Q,W,g];linarith only[ζ,B,V,t,R,F,lm,A,C,A0,y,J,m,Q,f,l,g]
       ·rcases h.ubv high with ⟨g,B0⟩|⟨g,B0,B7,C1⟩|⟨g,B0,B7,C1⟩|⟨g,B0,B7,C1,D1⟩|⟨g,B0,B7,C1,D1⟩;linarith only[ζ,V,t,R,F,lm,A,C,A0,y,J,m,Q,f,l,W,g];obtain d|d:=step53 r 2048;linarith only[ζ,V,D,t,R,F,M,A5,C,A0,y,J,m,Q,f,d];linarith only[ζ,B,V,t,R,F,M,A,C,A0,y,J,m,Q,l,W,d];obtain d|d:=step53 w 4096;linarith only[ζ,V,t,R,F,M,A,C,A0,y,J,m,Q,f,l,B7,d];linarith only[D,A4,A7,A,C,J,f,W,B0,d];linarith only[D,ie,lm,A,W,B0];linarith only[D,ie,lm,A,W,B0]
       ·linarith only[ζ,V,A4,A7,R,F,M,A,C,A0,y,J,m,Q,l,B1,C4]
       ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with g|g
        ·linarith only[ay,B1,g]
        ·obtain d|d:=step53 k 2048;obtain o|o:=step53 i 0;linarith only[D,A4,A7,A,C,J,B1,d,o];linarith only[ζ,B,A4,A7,R,F,M,C,A0,y,J,m,Q,f,l,o];linarith only[ζ,B,V,t,R,F,M,A,C,A0,y,J,m,Q,l,B1,d]
      ·obtain W|W:=h.byR74 1024;linarith only[B,S,A,A5,C,l,C0,W];linarith only[ζ,V,t,R,M,n,ie,A,C,A0,y,J,m,Q,l,C0,W]
    ·obtain f|f:=h.byR74 1024;linarith only[B,D,S,lm,C,B8,f];linarith only[ζ,B,V,A4,A7,R,F,uv,C,A0,y,J,m,Q,B6,f]
   ·linarith only[ζ,E,B,S,t,R,M,n,ut,av,lm,A,A5,C,A0,y,J]
  ·have y:=rest (by clear * - C;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,E,B,V,A4,R,F,un,ut,av,cm,lm,la,A,A5,A0,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
