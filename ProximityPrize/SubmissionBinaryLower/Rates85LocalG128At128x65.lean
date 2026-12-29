import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85CompatibleRows67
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
theorem uBWo:MixRules62 .skip 128 ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have C:=h.q.hc
  have D:=h.q.hL
  have E:=h.q.hX
  have G:=h.pay.pole.1
  have J:=h.q.hi
  have P:=h.bi
  have Q:=h.cz
  have V:=h.q.hv.1
  have f:=h.limit
  have g:=h.q.he.1
  have j:=h.q.he.2
  have l:=h.pay.floor
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,B,m,n⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  ·linarith only[ζ,C,J,P,Q,h.pay.pos,G,un,ue,ezr,erz,kwz,A,B,m,n]
  ·rcases h.fix with R|⟨R,x,o⟩
   ·rcases h.ucJ with ⟨S,M⟩|⟨S,M⟩|⟨S,M,W,F⟩|⟨S,M,W,F⟩|⟨S,M,W,F⟩|⟨S,M,W,F⟩|⟨S,M,W,F⟩
    ·linarith only[R,S]
    ·linarith only[ζ,C,D,E,J,P,Q,f,ut,uv,rb,ez,ezr,A,B,R,M]
    ·linarith only[ζ,C,D,E,g,J,V,h.q.hr,P,Q,f,ut,erz,A,B,R,F]
    ·linarith only[ζ,C,D,E,j,J,V,P,Q,f,G,un,ezr,erz,A,B,F]
    ·linarith only[ζ,C,D,E,V,h.q.ha,P,Q,re,ut,ue,erz,A,B,R,W,F]
    ·rcases h.vCases with d|⟨d,s,y,A0,A1,t⟩
     ·rcases h.zero66 with U|U|U|U;linarith only[R,U];linarith only[M,U];linarith only[ζ,C,D,E,J,h.q.hr,P,Q,f,ut,erz,A,B,R,F,d,U];linarith only[ζ,C,D,E,j,J,P,Q,G,ut,ue,erz,A,B,F,d,U]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
      linarith only[ζ,C,D,E,J,P,Q,G,A,B,F,d,s,t,ve,vr,vw]
    ·linarith only[ζ,C,D,E,j,J,P,Q,f,G,un,ez,ezr,erz,A,B,F]
   ·linarith only[ζ,C,D,E,g,V,h.q.hv.2,h.q.hr,P,Q,l,av,ezr,erz,A,B,o]
  ·linarith only[ζ,C,D,E,g,V,P,Q,l,um,rb,ez,ezr,erz,az,A,B]
  ·linarith only[ζ,C,D,E,g,V,P,Q,l,um,rb,ez,ezr,erz,az,A,B]
  ·linarith only[ζ,C,D,E,j,J,P,Q,h.pay.pos,ut,uk,ez,kz,kwz,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have D:=h.pay.pole.1
  have E:=h.pay.pos
  have F:=h.q.hL
  have J:=h.q.hX
  have M:=h.q.hi
  have Q:=h.cz
  have R:=h.q.hv.2
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B,P⟩|⟨A,B⟩;rcases hf with C|C;linarith only[ζ,F,J,M,R,h.b0,h.so,Q,E,D,uv,uk,cm,hg,ie,B,C];linarith only[ζ,F,J,h.q.he.1,M,h.q.hv.1,h.q.ha,h.b0,h.so,Q,E,D,av,cm,hg,A,B,C];rcases hf with C|C;linarith only[ζ,F,J,M,h.b0,h.so,Q,E,D,ut,uv,cm,hg,ie,A,B,C];linarith only[ζ,F,J,h.q.he.1,M,h.q.hv.1,h.q.ha,h.b0,h.so,Q,E,D,av,cm,hg,A,B,C];linarith only[ζ,F,J,M,h.b0,h.so,Q,E,ut,uv,cm,hg,ie,gr,her,A,P];linarith only[ζ,F,J,M,R,h.bi,Q,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,A,P];linarith only[ζ,F,J,M,R,h.bi,Q,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have F:=h.q.hi
  have P:=h.q.he.1
  have S:=h.q.hc
  have U:=h.b0
  have V:=h.so
  have W:=h.cz
  have d:=h.q.hv.1
  have f:=h.q.ha
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,E⟩|⟨D,E,J,R⟩|⟨D,E,J,R⟩|⟨D,E,J⟩;rcases nu with C|C;linarith only[ζ,S,P,F,d,f,U,V,W,B,A,av,hg,hs,hL,hX,D,E,C];linarith only[ζ,S,F,U,V,W,B,A,ut,uv,hg,ie,hs,hL,hX,D,E,C];rcases nu with C|C;linarith only[ζ,S,P,F,d,f,U,V,W,B,A,av,hg,hs,D,E,J,R,C];linarith only[ζ,S,F,U,V,W,B,A,ut,uv,hg,ie,hs,D,E,J,R,C];rcases nu with C|C;linarith only[ζ,S,P,F,d,f,U,V,W,B,A,av,hg,hs,D,E,J,R,C];linarith only[ζ,S,F,U,V,W,B,A,ut,uv,hg,ie,hs,D,E,J,R,C];linarith only[ζ,S,P,F,U,V,W,B,A,un,ur,hs,rv,Q,D,E,J]
  ·have y:=rest (by clear * - Q;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C;linarith only[ζ,P,F,d,f,U,V,W,B,A,av,cm,hs,hL,hX,xmu,Q,y,C];linarith only[ζ,P,F,U,V,W,B,A,ur,cm,ie,hs,rv,lmu,xmu,Q,y,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=high.eq
  have B:=h.q.hc
  have C:=h.q.hL
  have D:=h.q.he.1
  have E:=h.pay.pole.1
  have J:=h.q.hX
  have M:=h.q.hi
  have P:=h.q.hv.1
  have Q:=h.pay.pos
  have W:=h.cz
  have j:=h.bi
  have l:=h.pay.floor
  have m:=h.b0
  have o:=h.q.ha
  have A0:=h.so
  have A1:=high.w2
  have A2:=h.q.he.2
  have A3:=h.q.hv.2
  have B8:=high.w5
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,A8⟩|⟨V,A8⟩|⟨V,A8⟩
  ·have extra:=mainY V
   simp only[Main,ubq,skipSpec] at extra
   specialize one V
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,f,s,B0⟩|⟨F,f,s⟩|⟨F,f,s⟩|⟨F,f⟩|⟨F,f,s,B0⟩|⟨F,f,s⟩|⟨F,f,s,_⟩|⟨F,f⟩
   ·linarith only[P,A3,o,m,A0,hg,hw,A,F]
   ·linarith only[P,A3,o,m,A0,hg,hw,A,F]
   ·linarith only[ζ,B,J,P,o,m,A0,W,Q,E,av,hg,ie,hw,A,F,f,s]
   ·obtain U|U:=h.byR74 57;obtain R|R:=step53 k 69;linarith only[P,A3,o,m,A0,hg,A,F,R];obtain S|S:=step53 i 0;linarith only[A2,P,o,m,hg,la,A,F,U,S];linarith only[ζ,B,C,J,A3,o,j,W,Q,ut,av,hg,ie,A,F,f,R,S];rcases h.uCases with R|⟨R,A6,B1,B2,B3⟩;rcases h.ueM high with ⟨S,A7⟩|S|⟨S,A7,A9,B5⟩|⟨S,A7,A9,B5⟩;linarith only[ζ,B,C,J,D,M,m,A0,W,Q,ie,V,F,f,U,R,S];linarith only[ζ,B,C,J,D,M,j,W,Q,E,ie,A,V,F,f,U,R,S];linarith only[ζ,B,C,J,D,M,m,A0,W,Q,E,hg,ie,A,F,f,R,A7];linarith only[A2,P,A3,m,A0,hg,hw,A,F,A9];linarith only[ζ,B,C,J,D,M,m,A0,W,Q,um,uv,hg,A,F,f,A6,B1]
   ·obtain U|U:=step53 r 102;obtain R|R:=h.byR74 50;linarith only[A2,P,A3,o,m,A0,hg,A,F,R];linarith only[P,o,m,A0,hg,ie,A,F,U,R];rcases h.vCases with R|⟨R,A6,B1,B2,B3,B4⟩;rcases h.uCases with S|⟨S,A7,A9,B5,B9⟩;obtain g|g:=h.byR74 51;linarith only[ζ,B,M,m,W,Q,E,hg,la,A,F,f,s,B0,U,R,S,g];linarith only[ζ,B,D,M,m,A0,W,Q,E,V,F,f,s,B0,R,S,g];linarith only[ζ,B,D,M,m,A0,W,Q,um,hg,A,F,f,s,B0,R,A7,A9];obtain S|S:=h.byR74 51;linarith only[A2,hg,A,F,A6,B2,S];linarith only[ζ,B,M,j,W,E,l,ie,A,V,F,f,s,B0,R,A6,B4,S]
   ·obtain U|U:=step53 r 89;linarith only[ζ,B,C,P,o,m,A0,W,Q,E,av,hg,ie,A,F,f,s,U];rcases h.vCases with R|⟨R,A6,B1,B2,B3,B4⟩;rcases h.uCases with S|⟨S,A7,A9,B5,B9⟩;obtain g|g:=step53 a 0;linarith only[ζ,B,C,D,M,j,W,Q,E,A,V,F,f,s,U,R,S,g];obtain t|t:=step53 k 83;obtain x|x:=step53 e 0;linarith only[P,m,A0,ie,F,U,t,x];linarith only[ζ,B,C,P,m,A0,W,Q,E,V,F,f,s,U,S,t,x];linarith only[ζ,B,C,D,M,j,W,Q,E,hg,A,F,f,s,R,S,g,t];linarith only[ζ,B,C,D,M,m,A0,W,Q,um,hg,A,F,f,s,R,A7,A9];linarith only[ζ,B,C,M,m,A0,W,Q,E,hg,ie,A,F,f,s,R,A6,B4]
   ·clear * - F extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se V F with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨U,d⟩|⟨U,d,A5,n⟩|⟨U,d,A5,n⟩|⟨U,d,A5,n,B6⟩|⟨U,d,A5,n,B6⟩
     ·rcases h.vCases with R|⟨R,A6,B1,B2,B3,B4⟩
      ·obtain S|S:=h.byR74 42
       ·obtain g|g:=h.byT74 24;linarith only[ζ,B,C,J,A2,P,j,W,av,ie,lm,A1,V,F,y7,d,S,g];linarith only[ζ,B,C,J,A2,P,j,W,l,av,ie,lm,A1,V,F,y7,S,g]
       ·rcases h.uCases with g|⟨g,C3,C1,C4,C5⟩
        ·obtain t|t:=step53 T 96
         ·obtain x|x:=step53 p 398
          ·obtain A4|A4:=step53 a 1
           ·linarith only[D,un,A,V,F,d,S,t,x,A4]
           ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with C0|C0
            ·linarith only[ay,A4,C0]
            ·obtain B7|B7:=step53 k 138;linarith only[ζ,B,C,J,P,j,W,ie,A,B8,V,F,y7,d,S,g,t,B7];linarith only[ζ,B,C,J,D,M,j,W,A,V,eq7,y7,d,R,t,x,B7]
          ·obtain A4|A4:=step53 k 138;linarith only[ζ,B,C,J,P,j,W,ie,A,B8,V,F,y7,d,S,g,x,A4];linarith only[ζ,B,C,J,D,M,j,W,A,V,eq7,y7,d,R,S,g,t,A4]
         ·obtain x|x:=step53 k 138;linarith only[ζ,B,C,J,P,j,W,l,ie,A,B8,V,F,y7,S,g,t,x];obtain A4|A4:=h.byT74 24;linarith only[g,t,A4];linarith only[ζ,B,C,J,D,M,j,W,l,A,V,eq7,y7,R,S,g,x,A4]
        ·obtain t|t:=h.byR74 43;obtain x|x:=step53 r 86;linarith only[P,hg,ie,lm,S,C1,x];linarith only[ζ,B,C,J,A3,j,W,l,um,lm,A,V,F,y7,d,R,t,x];linarith only[ζ,B,C,J,D,j,W,l,um,ie,A,B8,V,F,y7,d,R,t]
      ·linarith only[U,B3]
     ·obtain R|R:=h.byR74 42;linarith only[ζ,B,C,J,A2,P,A3,o,j,W,ut,A1,V,F,y7,U,n,R];rcases h.vCases with S|⟨S,A7,A9,B5,B9,C2⟩;obtain g|g:=step53 p 1039;linarith only[ζ,B,C,J,j,W,ut,ie,A,V,F,y7,U,d,n,R,S,g];linarith only[ζ,B,C,J,D,M,j,W,ut,A,V,F,y7,U,d,R,S,g];linarith only[ζ,B,C,J,M,j,W,E,ie,A,V,F,y7,n,R,S,A7,C2]
     ·rcases h.vCases with R|⟨R,A6,B1,B2,B3,B4⟩;obtain S|S:=h.byR74 42;linarith only[A2,o,hg,lm,d,R,S];linarith only[ζ,B,C,J,M,j,W,ut,lm,A,V,F,y7,U,d,n,R,S];linarith only[A2,M,A1,A5,R,A6]
     ·linarith only[ζ,B,C,J,D,M,j,W,ut,ie,lm,A,V,F,y7,U,d,n]
     ·linarith only[ζ,B,C,J,D,M,j,W,ut,ie,lm,A,V,F,y7,U,d,n]
    ·rcases h.ubv high with ⟨U,d⟩|⟨U,d,A5,n⟩|⟨U,d,A5,n⟩|⟨U,d,A5,n,B6⟩|⟨U,d,A5,n,B6⟩;linarith only[ζ,B,C,J,M,j,W,l,uv,av,ie,lm,A,A1,V,f,ge8,d];linarith only[ζ,B,C,J,D,M,P,j,W,ut,A,A1,V,f,ge8,U,d,n];linarith only[ζ,B,C,J,M,j,W,ut,uv,ie,A,A1,B8,V,f,ge8,U,n];linarith only[ζ,B,C,J,D,M,j,W,ut,ie,lm,A,V,f,ge8,U,d,n];linarith only[ζ,B,C,J,D,M,j,W,ut,ie,lm,A,V,f,ge8,U,d,n]
  ·have y:=rest (by clear * - V;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,C,J,D,M,P,o,m,A0,W,Q,E,av,lm,A1,V,A8,y]
  ·have y:=rest (by clear * - V;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 V with U|⟨U,d,A5⟩|U;linarith only[ζ,C,J,D,M,P,o,m,A0,W,Q,E,av,A,V,A8,y,U];linarith only[ζ,D,M,m,A0,W,Q,E,un,av,lm,A1,V,A8,y,U,d,A5];linarith only[ζ,C,J,D,M,j,W,l,ut,av,ie,lm,A,A1,V,A8,y,U]
  ·have y:=rest (by clear * - V;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,C,J,D,M,P,o,m,A0,W,Q,E,av,cm,lm,A1,A8,y]
theorem uBWp:MixRules62 .psi 128 ⟨1834375331,1834375331,-1723441011,397118013,1026657666,-1423759679,-273962957,0,25136404,5000,25902847,81593331,-558558463,100,55141914,0,8105292⟩ 44174863:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.hi
  have E:=h.q.hL
  have P:=h.limit
  have Q:=h.q.he.1
  have S:=h.cz
  have U:=h.q.hr
  have V:=h.pay.pole.1
  have l:=h.q.he.2
  have x:=h.pay.pos
  have A0:=h.q.ha
  have A1:=h.pay.floor
  have A2:=hz.hw
  have A5:=h.q.hv.2
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,G,A7,A4⟩|⟨B,G⟩|⟨B,G⟩|⟨B,G⟩|⟨B,G⟩
  ·rcases uqn (mix) B (by decide) with ⟨F,n,s,A3⟩|⟨F,n,s,A3,A6⟩;linarith only[ζ,C,D,S,x,V,un,ue,ezr,erz,kwz,B,G,A4,A3];linarith only[ζ,C,D,x,V,un,ue,ezr,erz,kwz,B,G,A4,A3,A6]
  ·rcases h.fix with F|⟨F,n,s⟩;rcases uhz (mix) B (by decide) with ⟨d,J⟩|⟨d,J,j⟩;rcases h.ucJ with ⟨f,M⟩|⟨f,M⟩|⟨f,M,o,m⟩|⟨f,M,o,m⟩|⟨f,M,o,m⟩|⟨f,M,o,m⟩|⟨f,M,o,m⟩;linarith only[F,f];linarith only[ζ,C,E,D,S,P,ut,uv,rb,ez,ezr,B,G,F,J,M];linarith only[ζ,C,E,Q,D,A,U,S,P,ut,erz,B,G,F,J,m];rcases h.zero66 with W|W|W|W;linarith only[F,W];linarith only[M,W];rcases h.zero67 with R|R|R|⟨R,y⟩|R|R|R;linarith only[F,R];linarith only[M,R];linarith only[ζ,C,E,Q,D,U,S,P,ut,erz,A2,B,G,F,J,R];linarith only[ζ,C,E,D,A,U,S,P,ut,erz,B,G,F,J,W,y];linarith only[ζ,C,E,D,A,U,S,ut,erz,B,G,F,J,m,W,R];linarith only[ζ,C,E,D,A,U,S,P,ut,erz,B,G,F,J,W,R];linarith only[ζ,C,E,Q,D,A,U,S,P,ut,erz,B,G,F,J,R];rcases h.zero67 with R|R|R|⟨R,y⟩|R|R|R;linarith only[F,R];linarith only[M,R];linarith only[ζ,C,E,Q,D,A,U,S,ut,erz,B,G,F,J,W,R];linarith only[ζ,C,E,Q,D,A,S,V,un,ezr,erz,B,G,J,W,y];linarith only[ζ,C,E,D,A,U,A0,S,ut,erz,B,G,F,J,m,R];linarith only[ζ,C,E,Q,D,A,S,V,un,ezr,erz,B,G,J,W,R];linarith only[ζ,C,E,Q,D,A,U,S,ut,erz,B,G,F,J,W,R];linarith only[ζ,C,E,D,A,A0,S,re,ut,erz,B,G,F,J,o,m];rcases h.noGPay with W|⟨W,t⟩|W;linarith only[Q,A,A5,h.b0,h.so,az,A2,B,W];linarith only[F,W];rcases h.zero67 with R|R|R|⟨R,y⟩|R|R|R;linarith only[F,R];linarith only[M,R];linarith only[ζ,C,E,Q,D,A,U,S,P,ut,erz,B,G,F,J,R];linarith only[ζ,C,E,D,A,U,S,P,ut,ue,erz,B,G,F,J,y];linarith only[ζ,C,E,D,A,U,S,ut,erz,A2,B,G,F,J,m,R];linarith only[ζ,C,E,D,A,U,S,P,ut,ue,erz,B,G,F,J,R];linarith only[ζ,C,E,Q,D,A,U,S,P,ut,erz,B,G,F,J,R];rcases h.zero67 with W|W|W|⟨W,t⟩|W|W|W;linarith only[F,W];linarith only[M,W];linarith only[ζ,C,E,Q,D,A,U,S,P,ut,erz,B,G,F,J,W];linarith only[ζ,C,E,D,A,U,S,P,ut,ue,erz,B,G,F,J,t];linarith only[ζ,C,E,Q,D,A,U,S,ut,erz,B,G,F,J,m,W];linarith only[ζ,C,E,D,A,U,S,P,ut,ue,erz,B,G,F,J,W];linarith only[ζ,C,E,Q,D,A,U,S,P,ut,erz,B,G,F,J,W];linarith only[ζ,C,E,A,A5,U,ut,rb,ez,erz,B,G,F,J,j];rcases h.cash67 with d|⟨d,J⟩;linarith only[F,d];rcases uhz (mix) B (by decide) with ⟨f,M⟩|⟨f,M,o⟩;linarith only[ζ,C,E,Q,D,A,U,A0,S,A1,ur,erz,B,G,J,M];linarith only[ζ,C,E,Q,D,A,U,A0,A1,ur,erz,B,G,J,M,o]
  ·rcases h.noGPay with F|⟨F,n⟩|F
   ·linarith only[Q,A,A5,h.b0,h.so,az,A2,B,F]
   ·rcases h.cash67 with d|⟨d,J⟩
    ·linarith only[F,d]
    ·obtain ⟨f,M⟩:=ugc (mix) B (by decide)
     linarith only[ζ,C,E,D,U,S,A1,ur,ue,erz,az,A2,B,G,J,M]
   ·rcases h.ucJ with ⟨d,J⟩|⟨d,J⟩|⟨d,J,j,g⟩|⟨d,J,j,g⟩|⟨d,J,j,g⟩|⟨d,J,j,g⟩|⟨d,J,j,g⟩
    ·rcases h.cash67 with f|⟨f,M⟩
     ·linarith only[d,f]
     ·obtain ⟨W,t⟩:=ugc (mix) B (by decide)
      linarith only[ζ,C,E,D,A,S,re,ur,erz,az,A2,B,G,F,M,t]
    ·obtain ⟨f,M⟩:=ugc (mix) B (by decide)
     linarith only[ζ,C,E,l,D,S,P,V,un,ez,ezr,B,G,F,J,M]
    ·obtain ⟨f,M⟩:=ugc (mix) B (by decide)
     linarith only[ζ,C,E,Q,D,A,U,S,P,ut,erz,B,G,d,g,M]
    ·obtain ⟨f,M⟩:=ugc (mix) B (by decide)
     linarith only[ζ,C,E,l,D,A,S,P,V,un,ezr,erz,B,G,g,M]
    ·obtain ⟨f,M⟩:=ugc (mix) B (by decide)
     linarith only[ζ,C,E,A,A0,S,re,ut,ue,erz,B,G,d,j,g,M]
    ·obtain ⟨f,M⟩:=ugc (mix) B (by decide)
     linarith only[ζ,C,E,l,D,S,P,V,un,ez,ezr,B,G,F,g,M]
    ·obtain ⟨f,M⟩:=ugc (mix) B (by decide)
     linarith only[ζ,C,E,l,D,S,P,V,un,ez,ezr,erz,B,G,g,M]
  ·rcases h.noGPay with F|⟨F,n⟩|F
   ·linarith only[Q,A,A5,h.b0,h.so,az,A2,B,F]
   ·rcases h.cash67 with d|⟨d,J⟩
    ·linarith only[F,d]
    ·obtain ⟨f,M⟩:=ugT (mix) B (by decide)
     linarith only[ζ,C,E,Q,D,A,U,A0,S,A1,ur,erz,B,G,J,M]
   ·rcases h.ucJ with ⟨d,J⟩|⟨d,J⟩|⟨d,J,j,g⟩|⟨d,J,j,g⟩|⟨d,J,j,g⟩|⟨d,J,j,g⟩|⟨d,J,j,g⟩
    ·rcases h.cash67 with f|⟨f,M⟩
     ·linarith only[d,f]
     ·obtain ⟨W,t⟩:=ugT (mix) B (by decide)
      linarith only[ζ,C,E,Q,D,A,A0,S,ur,erz,az,B,G,F,M,t]
    ·obtain ⟨f,M⟩:=ugT (mix) B (by decide)
     linarith only[ζ,C,E,l,D,S,P,V,un,ez,ezr,B,G,F,J,M]
    ·obtain ⟨f,M⟩:=ugT (mix) B (by decide)
     linarith only[ζ,C,E,D,A,S,P,ut,ezr,erz,A2,B,G,d,g,M]
    ·obtain ⟨f,M⟩:=ugT (mix) B (by decide)
     linarith only[ζ,C,E,l,D,A,S,P,V,un,ezr,erz,B,G,g,M]
    ·obtain ⟨f,M⟩:=ugT (mix) B (by decide)
     linarith only[ζ,C,E,D,A,U,S,re,ut,erz,B,G,d,j,g,M]
    ·obtain ⟨f,M⟩:=ugT (mix) B (by decide)
     linarith only[ζ,C,E,l,D,S,P,V,un,ez,ezr,B,G,F,g,M]
    ·obtain ⟨f,M⟩:=ugT (mix) B (by decide)
     linarith only[ζ,C,E,l,D,S,P,V,un,ez,ezr,erz,B,G,g,M]
  ·rcases uqo (mix) B (by decide) with ⟨F,n,s⟩|⟨F,n,s⟩|⟨F,n⟩;linarith only[ζ,C,E,D,S,x,ut,uv,uk,ez,kz,kwz,B,G,s];linarith only[ζ,C,E,D,x,ut,uv,uk,ez,kz,kwz,B,G,n,s];linarith only[ζ,C,E,D,S,x,ut,uv,uk,ez,kz,kwz,G,F,n]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have B:=h.q.he.2
  have C:=h.pay.pos
  have E:=h.q.hi
  have F:=h.q.hL
  have P:=h.pay.pole.1
  have R:=h.q.hv.2
  have W:=h.cz
  have d:=h.b0
  have f:=h.so
  have g:=h.q.hv.1
  have s:=h.q.ha
  have x:=h.pay.floor
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,M⟩|⟨A,M⟩|⟨A,M,o⟩|⟨A,M,o⟩|⟨A,M⟩
  ·rcases hf with D|D;rcases ulh (ucN mix hp) A (by decide) with ⟨J,V⟩|⟨J,V,j⟩;linarith only[ζ,F,B,E,R,d,f,W,C,P,ut,uk,cm,hg,M,D,V];linarith only[ζ,F,B,E,R,d,f,W,C,ut,uv,cm,hg,M,D,J,j];rcases ulh (ucN mix hp) A (by decide) with ⟨J,V⟩|⟨J,V,j⟩;linarith only[ζ,F,B,E,g,s,d,f,W,C,P,av,cm,hg,A,M,D,V];linarith only[ζ,F,B,E,g,s,d,f,W,C,P,av,cm,hg,A,M,D,j]
  ·rcases hf with D|D
   ·rcases h.far1 hg more A with J|J
    ·obtain ⟨Q,S,t⟩:=uet (ucN mix hp) A (by decide)
     linarith only[ζ,F,B,E,R,d,f,W,C,ut,uv,cm,hg,A,M,D,t]
    ·rcases h.bucket hg with Q|⟨Q,S⟩|⟨Q,S⟩|⟨Q,S⟩
     ·linarith only[J,Q]
     ·obtain ⟨l,m,U⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,F,B,E,R,d,f,W,C,ut,uv,A,M,D,J,S,U]
     ·obtain ⟨l,m,U⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,F,B,E,R,d,f,W,C,ut,uv,A,M,D,Q,S,U]
     ·obtain ⟨l,m,U⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,F,B,E,d,f,W,C,ut,uv,ie,A,M,D,Q,S,U]
   ·rcases h.far1 hg more A with J|J
    ·obtain ⟨Q,S,t⟩:=uet (ucN mix hp) A (by decide)
     linarith only[ζ,F,B,E,g,s,d,f,W,C,P,av,cm,hg,A,M,D,t]
    ·rcases h.bucket hg with Q|⟨Q,S⟩|⟨Q,S⟩|⟨Q,S⟩
     ·linarith only[J,Q]
     ·obtain ⟨l,m,U⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,F,B,E,g,s,d,f,W,C,P,av,A,M,D,J,S,U]
     ·obtain ⟨l,m,U⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,F,B,E,g,s,d,f,W,C,P,av,A,M,D,Q,S,U]
     ·obtain ⟨l,m,U⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,F,B,E,g,s,d,f,W,C,P,av,A,M,D,Q,S,U]
  ·rcases id hp with D|⟨D,n⟩|D;linarith only[A,D];rcases umh (ucN mix hp) A (by decide) with ⟨J,V,j⟩|⟨J,V⟩;linarith only[ζ,B,E,R,d,f,W,C,ut,uv,cm,gr,her,A,o,n,j];linarith only[D,J];rcases umh (ucN mix hp) A (by decide) with ⟨J,V,j⟩|⟨J,V⟩;linarith only[D,J];linarith only[ζ,F,B,E,R,W,x,ut,uv,av,cm,gr,her,hw,o,D,V]
  ·obtain ⟨D,n⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[ζ,F,B,E,R,W,x,ut,uv,av,cm,gr,her,hw,A,o,n]
  ·obtain ⟨D,n⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[ζ,F,B,E,R,W,x,ut,uv,av,cm,gr,her,hw,A,M,n]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have D:=h.q.hi
  have J:=h.q.hc
  have S:=h.cz
  have V:=h.b0
  have W:=h.so
  have m:=h.q.hv.1
  have A4:=h.q.ha
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain U|U:=h.step hg
  ·specialize eqn2 U
   simp only[ubq,psiSpec] at eqn2
   specialize eqn U
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨j,f⟩,eqn2⟩|⟨⟨j,f,n,x⟩,eqn2⟩|⟨⟨j,f,n,x⟩,eqn2⟩|⟨⟨j,f,n⟩,eqn2⟩
   ·obtain Q|Q:=nu2
    ·rcases nu with P|P
     ·obtain ⟨E,o⟩:=eqn2
      linarith only[ζ,J,C,D,m,A4,V,W,S,B,A,av,hg,hs,hL,f,Q,E,o]
     ·obtain ⟨E,o⟩:=eqn2
      linarith only[ζ,J,C,D,V,W,S,B,A,un,uv,hg,hs,hL,j,f,P,o]
    ·rcases uca nuq2 with P|⟨P,s⟩
     ·rcases nu with E|E
      ·obtain ⟨F,g⟩:=eqn2
       linarith only[ζ,J,C,D,V,W,S,B,A,un,uv,hg,hs,hL,f,Q,F,g]
      ·obtain ⟨F,g⟩:=eqn2
       linarith only[ζ,J,C,D,V,W,S,B,A,un,uv,hg,hs,hL,f,Q,F,g]
     ·rcases nu with E|E
      ·obtain ⟨F,g⟩:=eqn2
       linarith only[hg,s,F]
      ·obtain ⟨F,g⟩:=eqn2
       linarith only[hg,s,F]
   ·obtain Q|Q:=nu2
    ·rcases nu with P|P
     ·obtain ⟨E,o,d,A2⟩:=eqn2
      linarith only[ζ,J,C,D,m,A4,V,W,S,B,A,av,hg,hs,f,x,Q,E,A2]
     ·obtain ⟨E,o,d,A2⟩:=eqn2
      linarith only[ζ,J,C,D,V,W,S,B,A,un,uv,hg,hs,j,f,x,P,A2]
    ·rcases uca nuq2 with P|⟨P,s⟩
     ·rcases nu with E|E
      ·obtain ⟨F,g,A0,l⟩:=eqn2
       linarith only[ζ,J,C,D,V,W,S,B,A,un,uv,hg,hs,f,x,Q,F,l]
      ·obtain ⟨F,g,A0,l⟩:=eqn2
       linarith only[ζ,J,C,D,V,W,S,B,A,un,uv,hg,hs,f,x,Q,F,l]
     ·rcases nu with E|E
      ·obtain ⟨F,g,A0,l⟩:=eqn2
       linarith only[hg,s,F]
      ·obtain ⟨F,g,A0,l⟩:=eqn2
       linarith only[hg,s,F]
   ·obtain Q|Q:=nu2
    ·rcases nu with P|P
     ·obtain ⟨E,o,d,A2⟩:=eqn2
      linarith only[ζ,J,C,D,m,A4,V,W,S,B,A,av,hg,hs,f,x,Q,E,A2]
     ·obtain ⟨E,o,d,A2⟩:=eqn2
      linarith only[ζ,J,C,D,m,A4,V,W,S,B,A,av,hg,hs,f,x,Q,E,A2]
    ·rcases uca nuq2 with P|⟨P,s⟩
     ·rcases nu with E|E
      ·obtain ⟨F,g,A0,l⟩:=eqn2
       linarith only[ζ,J,C,D,m,A4,V,W,S,B,A,av,hg,hs,j,f,x,E,l]
      ·obtain ⟨F,g,A0,l⟩:=eqn2
       linarith only[ζ,J,C,D,V,W,S,B,A,un,uv,hs,U,f,x,Q,P,l]
     ·rcases nu with E|E
      ·obtain ⟨F,g,A0,l⟩:=eqn2
       linarith only[hg,s,F]
      ·obtain ⟨F,g,A0,l⟩:=eqn2
       linarith only[hg,s,F]
   ·obtain Q|Q:=nu2
    ·rcases nu with P|P
     ·obtain ⟨E,o,d⟩:=eqn2
      linarith only[ζ,J,C,D,V,W,S,B,A,un,av,ue,hs,rv,lmu2,U,n,Q,d]
     ·obtain ⟨E,o,d⟩:=eqn2
      linarith only[ζ,J,C,D,V,W,S,B,A,un,av,ue,hs,rv,lmu2,U,n,Q,d]
    ·rcases nu with P|P
     ·obtain ⟨E,o,d⟩:=eqn2
      linarith only[ζ,J,C,D,V,W,S,B,A,un,av,ue,hs,rv,lmu,U,n,P,d]
     ·obtain ⟨E,o,d⟩:=eqn2
      rcases h.vCases with F|⟨F,g,A0,l,A8,A6⟩
      ·obtain A3|A3:=step53 w 0;linarith only[ζ,J,D,S,B,A,re,uk,ue,hk,U,j,n,d,F,A3];rcases h.uCases with A1|⟨A1,A7,A9,B0,B1⟩;obtain A5|A5:=step53 i 0;linarith only[ζ,J,C,m,V,W,S,B,A,hs,U,j,n,d,A3,A1,A5];linarith only[ζ,J,C,V,W,S,B,A,re,hs,U,j,n,d,F,A1,A5];linarith only[ζ,J,C,D,S,B,uk,ur,hk,U,j,n,d,F,A1,A7]
      ·have vr:=hv F
       rcases uca nuq2 with A3|⟨A3,B2⟩;linarith only[ζ,J,C,D,V,W,S,B,A,hs,U,j,n,Q,d,F,A6,A3];obtain A1|A1:=h.byR74 0;linarith only[C,vr,A1];linarith only[ζ,J,C,D,V,W,S,B,A,hs,U,j,n,d,F,A6,A1]
  ·have y2:=rest2 (by clear * - U;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear * - U;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain Q|Q:=nu2;rcases nu with P|P;linarith only[ζ,C,D,m,A4,V,W,S,B,A,av,cm,hs,hL,lmu2,U,y2,y,Q,P];linarith only[ζ,C,D,m,A4,V,W,S,B,A,av,cm,hs,lmu2,lmu,U,y2,y,Q,P];rcases uca nuq2 with P|⟨P,s⟩;rcases nu with E|E;linarith only[ζ,C,D,h.q.hv.2,V,W,S,B,A,un,av,cm,hs,lmu,U,y2,y,Q,P,E];linarith only[ζ,C,D,V,W,S,B,A,un,uv,cm,hs,lmu2,U,y2,y,Q,P,E];rcases nu with E|E;linarith only[ζ,C,D,V,W,S,B,A,un,av,ue,cm,hs,rv,lmu,U,y2,y,s,E];linarith only[ζ,C,D,V,W,S,B,ut,uv,ue,cm,hs,rv,U,y2,y,P,s,E]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.q.he.2
  have B:=high.eq
  have J:=h.q.hv.1
  have M:=h.q.hL
  have P:=h.q.hi
  have R:=h.q.hc
  have S:=h.cz
  have V:=h.pay.pos
  have o:=high.w2
  have s:=h.q.hv.2
  have t:=h.q.ha
  have x:=h.pay.pole.1
  have A4:=h.b0
  have A7:=h.so
  have A8:=h.pay.floor
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,A0⟩|⟨F,A0⟩|⟨F,A0⟩
  ·have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,g,A1,B9⟩|⟨C,g,A1⟩|⟨C,g,A1⟩|⟨C,g⟩|⟨C,g,A1,B9⟩|⟨C,g,A1⟩|⟨C,g,A1,_⟩|⟨C,g⟩
   ·linarith only[J,s,t,A4,A7,hg,hw,B,C]
   ·linarith only[J,s,t,A4,A7,hg,hw,B,C]
   ·obtain ⟨D,U,m⟩:=uqj (extra) C (by decide)
    linarith only[ζ,R,A,J,A4,A7,S,V,ut,av,hg,la,hw,B,C,g,A1,m]
   ·obtain ⟨D,U⟩:=uqk (extra) C (by decide)
    rcases h.uCases with E|⟨E,W,A2,B1,A9⟩
    ·obtain Q|Q:=step53 r 115
     ·obtain d|d:=step53 i 0
      ·linarith only[J,t,A4,A7,hg,B,C,Q,d]
      ·obtain f|f:=step53 r 114
       ·linarith only[J,s,t,A4,A7,hg,B,C,f]
       ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with n|n
        ·obtain A5|A5:=step53 a 0;linarith only[ζ,R,M,A,S,V,x,un,av,B,F,g,D,U,d,f,A5];linarith only[J,s,A4,A7,hg,B,C,Q,A5]
        ·linarith only[J,s,A4,A7,ya,hg,B,C,Q,n]
     ·rcases h.vCases with d|⟨d,B0,C4,C0,C5,C1⟩;rcases h.ueM high with ⟨f,B5⟩|f|⟨f,B5,C2,C6⟩|⟨f,B5,C2,C6⟩;obtain n|n:=h.byR74 57;linarith only[A,Q,n];linarith only[ζ,R,M,A,P,A4,A7,S,V,F,C,g,U,E,d,f,n];obtain n|n:=h.byR74 57;linarith only[A,Q,n];linarith only[ζ,R,M,h.q.he.1,P,S,V,x,B,F,C,g,U,E,d,f,n];linarith only[ζ,R,M,A,P,A4,A7,S,V,x,hg,B,C,g,U,E,d,B5];linarith only[A,J,s,A4,A7,hg,hw,B,C,C2];obtain f|f:=step53 r 116;linarith only[hg,B,C,B0,C0,f];linarith only[ζ,R,M,A,P,S,V,x,B,F,C,g,U,E,d,B0,f]
    ·linarith only[ζ,R,M,A,P,A4,A7,S,V,um,uv,hg,B,C,g,U,W,A2]
   ·obtain ⟨D,U,m,l⟩:=uql (extra) C (by decide)
    linarith only[ζ,R,A,P,J,A4,A7,S,V,ut,av,hg,la,B,C,g,B9,l]
   ·obtain ⟨D,U,m⟩:=uqm (extra) C (by decide)
    rcases h.uCases with E|⟨E,W,A2,B1,A9⟩;obtain Q|Q:=h.byR74 44;linarith only[ζ,R,M,A,J,t,A4,S,V,x,hg,la,B,C,A1,m,E,Q];linarith only[ζ,R,M,A,P,A4,S,V,x,av,hg,la,B,C,A1,m,E,Q];linarith only[ζ,R,M,A,P,A4,A7,S,V,um,uv,hg,B,C,A1,m,W,A2]
   ·rcases h.ubv high with ⟨D,U⟩|⟨D,U,m,l⟩|⟨D,U,m,l⟩|⟨D,U,m,l,B2⟩|⟨D,U,m,l,B2⟩
    ·rcases h.cash67 with E|⟨E,W⟩
     ·linarith only[D,E]
     ·obtain ⟨Q,j,A3,_⟩:=uiO (extra) C (by decide)
      linarith only[ζ,R,A,P,S,A8,uv,av,lm,B,o,F,C,g,A1,W,A3]
    ·obtain ⟨E,W,A2,_⟩:=uiO (extra) C (by decide)
     obtain Q|Q:=step53 p 373;linarith only[ζ,R,J,s,S,ut,B,F,C,g,A1,D,U,m,l,A2,Q];rcases h.vCases with d|⟨d,B0,C4,C0,C5,C1⟩;obtain f|f:=step53 i 0;linarith only[ζ,R,t,S,ut,lm,B,F,C,g,A1,D,m,l,A2,d,f];linarith only[ζ,R,A,t,S,ut,lm,B,F,C,g,A1,D,A2,Q,d,f];linarith only[ζ,R,A,P,S,x,B,o,F,C,g,A1,l,A2,d,B0,C1]
    ·rcases h.vCases with E|⟨E,W,A2,B1,A9,B3⟩
     ·obtain ⟨Q,j,A3,_⟩:=uiO (extra) C (by decide)
      obtain d|d:=step53 r 85;linarith only[A,t,hg,lm,U,E,d];obtain f|f:=h.byR74 42;linarith only[A,d,f];linarith only[ζ,R,A,P,S,ut,lm,high.w5,F,C,g,A1,D,l,E,A3,f]
     ·linarith only[A,P,o,m,E,W]
    ·obtain ⟨E,W,A2,_⟩:=uiO (extra) C (by decide)
     linarith only[ζ,R,A,J,S,ut,ie,lm,B,F,C,g,A1,D,U,l,A2]
    ·obtain ⟨E,W,A2,_⟩:=uiO (extra) C (by decide)
     linarith only[ζ,R,J,s,S,ut,ie,lm,B,F,C,g,A1,D,U,l,A2]
   ·rcases se F C with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,U⟩|⟨D,U,m,l⟩|⟨D,U,m,l⟩|⟨D,U,m,l,B2⟩|⟨D,U,m,l,B2⟩
     ·rcases h.cash67 with E|⟨E,W⟩
      ·linarith only[D,E]
      ·obtain ⟨Q,j⟩:=ued (extra) C (by decide)
       linarith only[ζ,R,M,A,P,S,A8,uv,av,lm,B,o,F,C,y7,W,j]
     ·obtain ⟨E,W⟩:=ued (extra) C (by decide)
      linarith only[ζ,R,M,A,J,t,S,ut,B,o,F,C,y7,D,m,l,W]
     ·rcases h.vCases with E|⟨E,W,A2,B1,A9,B3⟩
      ·obtain ⟨Q,j⟩:=ued (extra) C (by decide)
       linarith only[ζ,R,M,A,P,t,S,ut,lm,B,F,C,y7,D,l,E,j]
      ·linarith only[A,P,o,m,E,W]
     ·obtain ⟨E,W⟩:=ued (extra) C (by decide)
      linarith only[ζ,R,M,J,s,S,ut,ie,lm,B,F,C,y7,D,U,l,W]
     ·obtain ⟨E,W⟩:=ued (extra) C (by decide)
      linarith only[ζ,R,M,A,J,S,ut,ie,lm,B,F,C,y7,D,U,l,W]
    ·rcases h.ubv high with ⟨D,U⟩|⟨D,U,m,l⟩|⟨D,U,m,l⟩|⟨D,U,m,l,B2⟩|⟨D,U,m,l,B2⟩
     ·rcases h.cash67 with E|⟨E,W⟩
      ·linarith only[D,E]
      ·obtain ⟨Q,j⟩:=ued (extra) C (by decide)
       linarith only[ζ,R,M,A,P,S,A8,uv,av,lm,B,o,F,g,ge8,W,j]
     ·obtain ⟨E,W⟩:=ued (extra) C (by decide)
      linarith only[ζ,R,M,A,J,t,S,ut,B,o,F,g,ge8,D,m,l,W]
     ·rcases h.vCases with E|⟨E,W,A2,B1,A9,B3⟩
      ·obtain ⟨Q,j⟩:=ued (extra) C (by decide)
       linarith only[ζ,R,M,A,P,t,S,ut,lm,B,F,g,ge8,D,l,E,j]
      ·linarith only[A,P,o,m,E,W]
     ·obtain ⟨E,W⟩:=ued (extra) C (by decide)
      linarith only[ζ,R,M,A,J,S,ut,ie,lm,B,F,g,ge8,D,U,l,W]
     ·obtain ⟨E,W⟩:=ued (extra) C (by decide)
      linarith only[ζ,R,M,A,J,S,ut,ie,lm,B,F,g,ge8,D,U,l,W]
  ·have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 F with D|⟨D,U⟩|D;linarith only[ζ,M,A,P,J,A4,A7,S,V,ut,av,la,B,F,A0,y,y2,D];linarith only[ζ,A,P,J,A4,A7,S,V,ut,av,la,B,F,A0,y,y2,D,U];rcases h.vCases with E|⟨E,W,A2,B1,A9,B3⟩;rcases h.ubv high with ⟨Q,j⟩|⟨Q,j,A3,A6⟩|⟨Q,j,A3,A6⟩|⟨Q,j,A3,A6,B6⟩|⟨Q,j,A3,A6,B6⟩;rcases h.cash67 with d|⟨d,B0⟩;linarith only[Q,d];linarith only[ζ,M,A,P,t,S,A8,av,lm,B,F,A0,y,y2,D,E,B0];obtain d|d:=h.byR74 84;linarith only[A,J,s,t,lm,F,d];obtain f|f:=step53 k 181;obtain n|n:=step53 i 0;linarith only[t,lm,B,F,D,j,f,n];linarith only[ζ,M,A,S,ut,B,F,A0,y,y2,D,E,Q,j,A6,d,n];obtain n|n:=step53 p 194;linarith only[ζ,M,A,S,ut,B,F,A0,y,y2,D,E,Q,A3,A6,f,n];linarith only[ζ,M,A,P,t,S,ut,B,F,A0,y,y2,E,Q,A3,f,n];obtain d|d:=step53 k 181;linarith only[A,lm,B,F,D,E,j,d];obtain f|f:=step53 p 192;obtain n|n:=step53 w 341;linarith only[A,B,F,D,E,A3,A6,d,f,n];rcases h.ueM high with ⟨A5,B4⟩|A5|⟨A5,B4,C3,B7⟩|⟨A5,B4,C3,B7⟩;linarith only[Q,A5];linarith only[A,lm,B,F,E,j,n,A5];linarith only[ζ,M,A,S,ut,B,F,A0,y,y2,D,E,Q,d,B4,C3,B7];linarith only[ζ,M,A,P,S,ut,lm,B,F,A0,y,y2,E,Q,d,B4,B7];obtain n|n:=step53 r 170;linarith only[A,t,lm,B,o,F,j,n];obtain A5|A5:=step53 w 341;obtain B8|B8:=step53 p 194;linarith only[A,B,F,D,E,A3,A6,d,A5,B8];linarith only[ζ,M,A,P,S,ut,F,A0,y,y2,E,Q,d,n,A5,B8];linarith only[ζ,M,A,P,S,ut,lm,B,F,A0,y,y2,E,Q,d,f,A5];linarith only[ζ,M,J,s,S,ut,ie,lm,B,F,A0,y,y2,D,Q,j,A6];linarith only[ζ,M,J,s,S,ut,ie,lm,B,F,A0,y,y2,D,Q,j,A6];rcases h.ubv high with ⟨Q,j⟩|⟨Q,j,A3,A6⟩|⟨Q,j,A3,A6⟩|⟨Q,j,A3,A6,B6⟩|⟨Q,j,A3,A6,B6⟩;linarith only[A9,Q];linarith only[ζ,M,A,P,S,x,B,o,F,A0,y,y2,D,E,W,B3,A6];linarith only[A,P,o,E,W,A3];linarith only[ie,o,E,W,j];linarith only[ie,o,E,W,j]
  ·have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 F with D|⟨D,U,m⟩|D;linarith only[ζ,M,A,P,J,A4,A7,S,V,ut,av,la,B,F,A0,y,y2,D];linarith only[ζ,A,P,A4,A7,S,V,ut,av,lm,la,B,F,A0,y,y2,D,U];linarith only[ζ,M,A,s,S,A8,ut,uv,av,lm,B,o,F,A0,y,y2,D]
  ·have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   linarith only[ζ,M,A,P,A4,A7,S,V,ut,av,lm,la,B,o,F,A0,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
