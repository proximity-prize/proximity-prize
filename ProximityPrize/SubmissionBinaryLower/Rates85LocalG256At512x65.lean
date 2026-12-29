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
theorem uBWv:MixRules62 .skip 512 ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have B:=h.pay.pole.1
  have C:=h.q.hc
  have E:=h.q.hX
  have F:=h.q.hv.1
  have J:=h.bi
  have M:=h.cz
  have Q:=h.limit
  have S:=h.q.hi
  have d:=h.q.he.2
  have l:=h.pay.floor
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,D,m,n⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩|⟨A,D⟩
  ·linarith only[ζ,C,S,F,h.q.hs,J,M,h.pay.pos,B,un,ezr,erz,A,m,n]
  ·rcases h.noGPay with V|⟨V,o⟩|V
   ·linarith only[h.q.he.1,F,h.q.hv.2,h.b0,h.so,az,hz.hw,A,V]
   ·linarith only[ζ,C,E,F,J,M,l,re,ez,ezr,erz,az,hz.hw,A,D,o]
   ·rcases h.ucJ with ⟨P,R⟩|⟨P,R⟩|⟨P,R,W,G⟩|⟨P,R,W,G⟩|⟨P,R,W,G⟩|⟨P,R,W,G⟩|⟨P,R,W,G⟩
    ·linarith only[ζ,C,E,F,J,M,un,ez,ezr,erz,az,hz.hw,A,D,V,R]
    ·linarith only[ζ,C,E,d,S,J,M,Q,B,un,ez,ezr,A,D,V,R]
    ·linarith only[ζ,C,E,h.q.he.1,S,F,h.q.hr,J,M,Q,ut,erz,A,D,P,G]
    ·linarith only[ζ,C,E,d,S,F,J,M,Q,B,un,ezr,erz,A,D,G]
    ·linarith only[ζ,C,E,F,h.q.hr,J,M,re,ut,ue,erz,A,D,P,W,G]
    ·obtain f|f:=step53 p 2459
     ·rcases h.vCases with U|⟨U,s,x,y,A0,t⟩
      ·rcases h.neg hz with g|⟨g,A1⟩;obtain j|j:=step53 a 3;linarith only[ζ,C,E,J,M,Q,ut,ez,A,D,P,G,f,U,g,j];linarith only[ζ,C,E,d,S,J,M,Q,ut,erz,A,D,P,G,U,j];linarith only[ζ,C,E,d,J,M,Q,B,ut,ue,ez,A,D,G,U,g]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
       linarith only[ζ,C,E,S,J,M,B,A,D,G,f,U,s,t,ve,vr]
     ·linarith only[ζ,C,E,S,F,J,M,Q,B,un,ezr,erz,A,D,G,f]
    ·linarith only[ζ,C,E,d,J,M,Q,B,h.oddLimit,un,ay,ez,ezr,erz,A,D,G]
  ·linarith only[ζ,C,E,F,J,M,l,um,rb,ez,ezr,erz,az,hz.hw,A,D]
  ·linarith only[ζ,C,E,h.q.he.1,F,J,M,l,um,rb,ez,ezr,erz,az,A,D]
  ·linarith only[ζ,C,E,S,J,M,h.pay.pos,B,un,uk,ez,kz,kwz,A,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have C:=h.q.hX
  have D:=h.q.hi
  have J:=h.pay.pos
  have M:=h.cz
  have P:=h.q.hv.2
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,E⟩|⟨A,B,E⟩|⟨A,B⟩;rcases hf with F|F;linarith only[ζ,C,D,P,h.b0,h.so,M,J,h.pay.pole.1,ut,uk,cm,hg,ie,B,F];linarith only[ζ,C,h.q.he.1,D,h.q.hv.1,h.q.ha,h.b0,h.so,M,J,h.pay.pole.1,av,cm,hg,A,B,F];linarith only[ζ,C,D,h.b0,h.so,M,J,ut,uv,cm,hg,ie,gr,her,A,B];linarith only[ζ,C,D,h.b0,M,J,ut,uv,cm,hg,ie,ef,gr,her,A,E];linarith only[ζ,C,D,P,h.bi,M,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,A,E];linarith only[ζ,C,D,P,h.bi,M,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have J:=h.q.he.1
  have S:=h.q.hc
  have U:=h.bi
  have V:=h.cz
  have W:=h.q.hv.1
  have d:=h.q.ha
  have f:=h.q.hv.2
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,P⟩|⟨D,P,F,R⟩|⟨D,P,F,R⟩|⟨D,P,F⟩;rcases nu with B|B;linarith only[ζ,S,J,E,W,d,U,V,A,C,av,hg,hk,hs,hX,D,P,B];linarith only[ζ,S,E,f,U,V,A,ut,uv,hg,ie,hk,hs,hX,D,P,B];rcases nu with B|B;linarith only[ζ,S,J,E,W,d,U,V,A,C,av,hg,hk,hs,D,F,R,B];linarith only[ζ,S,E,f,U,V,A,ut,uv,hg,ie,hk,hs,D,F,R,B];rcases nu with B|B;linarith only[ζ,S,J,E,W,d,U,V,A,C,av,hg,hk,hs,D,F,R,B];linarith only[ζ,S,E,f,U,V,A,ut,uv,hg,ie,hk,hs,D,F,R,B];linarith only[ζ,S,J,E,h.q.hs,U,V,A,C,uk,ur,hs,rv,Q,P,F]
  ·have y:=rest (by clear * - Q;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B;linarith only[ζ,J,E,W,d,U,V,A,C,av,cm,hk,hs,hX,xmu,Q,y,B];linarith only[ζ,J,E,U,V,A,C,ut,uk,cm,hk,hs,rv,xmu,Q,y,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.q.hi
  have F:=h.q.hX
  have J:=h.q.he.1
  have P:=h.pay.pos
  have S:=h.cz
  have W:=h.pay.pole.1
  have f:=h.pay.floor
  have j:=h.bi
  have n:=high.w2
  have o:=h.b0
  have x:=h.so
  have A1:=h.q.he.2
  have A4:=h.q.hv.2
  have A6:=h.q.ha
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with Q|⟨Q,A0⟩|⟨Q,A0⟩|⟨Q,A0⟩
  ·have extra:=mainY Q
   simp only[Main,ubq,skipSpec] at extra
   specialize one Q
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨M,g,l,A2⟩|⟨M,g,l⟩|⟨M,g,l⟩|⟨M,g⟩|⟨M,g,l,A2⟩|⟨M,g,l⟩|⟨M,g,l,_⟩|⟨M,g⟩
   ·linarith only[B,A4,A6,o,x,hg,hw,A,M]
   ·linarith only[B,A4,A6,o,x,hg,hw,A,M]
   ·linarith only[ζ,C,F,B,o,x,S,P,ut,av,hg,ie,la,hw,A,M,l]
   ·obtain D|D:=h.byR74 230;obtain R|R:=step53 r 460;linarith only[B,A4,A6,o,x,hg,A,M,R];linarith only[ζ,C,F,E,B,o,S,P,ut,av,hg,la,A,M,g,D,R];linarith only[ζ,C,F,J,E,o,x,S,P,ut,av,ie,A,Q,M,g,D]
   ·obtain D|D:=step53 r 409;linarith only[ζ,C,B,o,S,P,W,un,av,hg,ie,la,A,M,l,A2,D];rcases h.vCases with R|⟨R,A5,B4,B5,A9,A7⟩;rcases h.uCases with U|⟨U,A8,B0,B7,B8⟩;obtain d|d:=step53 a 0;linarith only[ζ,C,J,E,j,S,P,W,A,Q,M,l,A2,D,R,U,d];obtain s|s:=step53 k 307;linarith only[ζ,C,B,o,x,S,P,W,ie,Q,M,l,A2,D,U,s];linarith only[ζ,C,J,E,j,S,P,W,hg,A,M,l,A2,R,U,d,s];linarith only[ζ,C,J,E,B,o,x,S,P,um,hg,A,M,l,A2,A8,B0];linarith only[ζ,C,E,o,x,S,P,W,hg,ie,A,M,l,A2,R,A5,A7]
   ·obtain D|D:=step53 r 358;obtain R|R:=h.byR74 178;linarith only[A1,B,A4,A6,o,x,hg,A,M,R];linarith only[B,A6,o,x,hg,ie,A,M,D,R];rcases h.vCases with R|⟨R,A5,B4,B5,A9,A7⟩;rcases h.uCases with U|⟨U,A8,B0,B7,B8⟩;obtain d|d:=h.byR74 179;linarith only[ζ,C,E,o,S,P,W,hg,la,A,M,g,l,D,R,U,d];linarith only[ζ,C,J,E,o,x,S,P,W,Q,M,g,l,R,U,d];linarith only[ζ,C,J,E,B,o,x,S,P,um,hg,A,M,g,l,A8,B0];linarith only[ζ,C,E,o,x,S,P,W,hg,ie,A,M,g,l,R,A5,A7]
   ·clear * - M extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se Q M with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,V⟩|⟨D,V,t,m⟩|⟨D,V,t,m⟩|⟨D,V,t,m,B6⟩|⟨D,V,t,m,B6⟩;rcases h.vCases with R|⟨R,A5,B4,B5,A9,A7⟩;obtain U|U:=h.byR74 170;obtain d|d:=h.byT74 95;linarith only[ζ,C,F,A1,B,j,S,av,ie,lm,n,Q,M,y7,V,U,d];linarith only[ζ,C,F,A1,B,j,S,f,av,ie,lm,n,Q,M,y7,U,d];rcases h.uCases with d|⟨d,B1,B2,B3,C0⟩;obtain s|s:=step53 k 554;linarith only[ζ,C,F,B,j,S,f,ie,A,high.w5,Q,M,y7,V,U,d,s];obtain A3|A3:=h.byT74 95;linarith only[ζ,C,F,J,E,j,S,A,Q,eq7,y7,V,R,U,d,s,A3];linarith only[ζ,C,F,J,E,j,S,f,A,Q,eq7,y7,R,U,d,s,A3];obtain s|s:=h.byR74 171;obtain A3|A3:=step53 r 342;linarith only[B,hg,ie,lm,U,B2,A3];linarith only[ζ,C,F,A4,j,S,f,um,lm,A,Q,M,y7,V,R,s,A3];linarith only[ζ,C,F,J,j,S,f,um,ie,A,high.w5,Q,M,y7,V,R,s];linarith only[D,A9];obtain R|R:=h.byR74 170;obtain U|U:=step53 p 4213;linarith only[A1,B,A4,A,Q,M,V,m,R,U];linarith only[ζ,C,F,A1,B,A6,j,S,ut,hg,lm,n,M,y7,D,R,U];rcases h.vCases with U|⟨U,A8,B0,B7,B8,B9⟩;obtain d|d:=step53 p 4239;linarith only[ζ,C,F,j,S,ut,ie,A,Q,M,y7,D,V,m,R,U,d];linarith only[ζ,C,F,J,E,j,S,ut,A,Q,M,y7,D,V,R,U,d];linarith only[ζ,C,F,E,j,S,W,ie,A,Q,M,y7,m,R,U,A8,B9];rcases h.vCases with R|⟨R,A5,B4,B5,A9,A7⟩;obtain U|U:=h.byR74 170;linarith only[A1,A6,hg,lm,V,R,U];rcases h.ueM high with ⟨d,B1⟩|d|⟨d,B1,B2,B3⟩|⟨d,B1,B2,B3⟩;linarith only[D,d];linarith only[E,A,Q,V,t,R,U,d];linarith only[ζ,C,F,E,j,S,ut,A,Q,M,y7,D,V,R,B1,B2,B3];linarith only[ζ,C,F,E,j,S,ut,lm,A,Q,M,y7,D,V,R,U,B3];linarith only[A1,E,n,t,R,A5];linarith only[ζ,C,F,J,E,j,S,ut,ie,lm,A,Q,M,y7,D,V,m];linarith only[ζ,C,F,J,E,j,S,ut,ie,lm,A,Q,M,y7,D,V,m]
    ·rcases h.ubv high with ⟨D,V⟩|⟨D,V,t,m⟩|⟨D,V,t,m⟩|⟨D,V,t,m,B6⟩|⟨D,V,t,m,B6⟩;linarith only[ζ,C,F,E,j,S,f,uv,av,ie,lm,A,n,Q,g,ge8,V];linarith only[ζ,C,F,E,B,j,S,ut,lm,A,n,Q,g,ge8,D,V,m];linarith only[ζ,C,F,E,j,S,ut,uv,ie,A,n,high.w5,Q,g,ge8,D,m];linarith only[ζ,C,F,J,E,j,S,ut,ie,lm,A,Q,g,ge8,D,V,m];linarith only[ζ,C,F,J,E,j,S,ut,ie,lm,A,Q,g,ge8,D,V,m]
  ·have y:=rest (by clear * - Q;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 Q with D|⟨D,V⟩|D;linarith only[ζ,F,J,E,B,o,x,S,P,ut,av,la,A,Q,A0,y,D];linarith only[ζ,F,J,E,B,o,x,S,P,ut,av,la,A,Q,A0,y,D];linarith only[ζ,F,J,B,j,S,f,ut,av,ie,lm,A,n,Q,A0,y,D]
  ·have y:=rest (by clear * - Q;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 Q with D|⟨D,V,t⟩|D;linarith only[ζ,F,J,E,B,o,x,S,P,ut,av,la,A,Q,A0,y,D];linarith only[ζ,J,E,S,P,W,ut,av,lm,la,A,n,Q,A0,y,D,t];linarith only[ζ,F,J,B,j,S,f,ut,av,ie,lm,A,n,Q,A0,y,D]
  ·have y:=rest (by clear * - Q;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,F,J,E,B,o,S,P,ut,av,cm,lm,la,A,n,A0,y]
theorem uBWu:MixRules62 .psi 512 ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.hL
  have F:=h.q.hi
  have M:=h.pay.pole.1
  have P:=h.b0
  have Q:=h.limit
  have S:=h.cz
  have U:=h.q.he.1
  have d:=h.q.hr
  have l:=h.q.he.2
  have t:=hz.hw
  have x:=h.q.ha
  have y:=h.pay.pos
  have A1:=h.pay.floor
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,J,A7,A4⟩|⟨A,J⟩|⟨A,J⟩|⟨A,J⟩|⟨A,J⟩
  ·rcases uqn (mix) A (by decide) with ⟨g,s,A0,A2⟩|⟨g,s,A0,A2,A5⟩;linarith only[ζ,C,F,P,S,y,M,un,ue,ezr,erz,kwz,A,J,A4,A2];linarith only[ζ,C,F,P,y,M,un,ue,ezr,erz,kwz,A,J,A4,A2,A5]
  ·rcases h.noGPay with g|⟨g,s⟩|g;linarith only[U,B,h.q.hv.2,P,h.so,az,t,A,g];rcases h.cash67 with G|⟨G,V⟩;linarith only[g,G];rcases uhz (mix) A (by decide) with ⟨W,E⟩|⟨W,E,n⟩;linarith only[ζ,C,D,U,B,d,x,P,S,A1,ur,ezr,erz,A,J,V,E];linarith only[ζ,C,D,U,B,d,x,P,A1,ur,ezr,erz,A,J,V,E,n];rcases h.ucJ with ⟨G,V⟩|⟨G,V⟩|⟨G,V,m,f⟩|⟨G,V,m,f⟩|⟨G,V,m,f⟩|⟨G,V,m,f⟩|⟨G,V,m,f⟩;rcases h.cash67 with W|⟨W,E⟩;linarith only[G,W];rcases uhz (mix) A (by decide) with ⟨R,o⟩|⟨R,o,A6⟩;linarith only[ζ,C,D,B,d,P,S,ur,ezr,erz,az,t,A,J,g,E,o];linarith only[ζ,C,D,B,d,P,ur,ezr,erz,az,t,A,J,g,E,o,A6];rcases uhz (mix) A (by decide) with ⟨W,E⟩|⟨W,E,n⟩;linarith only[ζ,C,D,l,F,P,S,Q,M,un,ez,ezr,A,J,g,V,E];linarith only[ζ,C,D,l,F,P,Q,M,un,ez,ezr,A,J,g,V,E,n];rcases uhz (mix) A (by decide) with ⟨W,E⟩|⟨W,E,n⟩;linarith only[ζ,C,D,U,F,B,P,S,Q,ut,ezr,erz,A,J,G,f,E];linarith only[ζ,C,D,U,F,B,P,Q,ut,ezr,erz,A,J,G,f,E,n];rcases uhz (mix) A (by decide) with ⟨W,E⟩|⟨W,E,n⟩;rcases h.zero66 with R|R|R|R;linarith only[G,R];linarith only[V,R];rcases h.zero67 with j|j|j|⟨j,A3⟩|j|j|j;linarith only[G,j];linarith only[V,j];linarith only[ζ,C,D,U,F,d,P,S,Q,ut,erz,t,A,J,G,E,j];linarith only[ζ,C,D,F,B,d,P,S,Q,ut,erz,A,J,G,E,R,A3];linarith only[ζ,C,D,F,B,d,P,S,ut,erz,A,J,G,f,E,R,j];linarith only[ζ,C,D,F,B,d,P,S,Q,ut,erz,A,J,G,E,R,j];linarith only[ζ,C,D,F,B,d,P,S,Q,ut,erz,A,J,G,E,R,j];rcases h.zero67 with j|j|j|⟨j,A3⟩|j|j|j;linarith only[G,j];linarith only[V,j];linarith only[ζ,C,D,U,F,P,S,ut,ezr,erz,t,A,J,G,E,R,j];linarith only[ζ,C,D,U,F,B,P,S,M,un,ezr,erz,A,J,E,R,A3];linarith only[ζ,C,D,U,F,B,P,S,M,un,ezr,erz,A,J,f,E,j];linarith only[ζ,C,D,U,F,B,P,S,M,un,ezr,erz,A,J,E,R,j];linarith only[ζ,C,D,F,B,d,P,S,ut,ue,erz,A,J,G,E,R,j];linarith only[ζ,C,D,l,F,B,P,Q,M,un,ezr,erz,A,J,f,E,n];rcases uhz (mix) A (by decide) with ⟨W,E⟩|⟨W,E,n⟩;linarith only[ζ,C,D,B,x,P,S,re,ut,ue,erz,A,J,G,m,f,E];linarith only[ζ,C,D,B,x,P,re,ut,ue,erz,A,J,G,m,f,E,n];rcases uhz (mix) A (by decide) with ⟨W,E⟩|⟨W,E,n⟩;rcases h.zero67 with R|R|R|⟨R,o⟩|R|R|R;linarith only[G,R];linarith only[V,R];linarith only[ζ,C,D,U,F,B,d,P,S,Q,ut,erz,A,J,G,E,R];linarith only[ζ,C,D,F,B,d,P,S,Q,ut,ue,erz,A,J,G,E,o];linarith only[ζ,C,D,F,B,d,P,S,ut,erz,t,A,J,G,f,E,R];linarith only[ζ,C,D,F,B,d,P,S,Q,ut,ue,erz,A,J,G,E,R];linarith only[ζ,C,D,F,B,d,P,S,Q,ut,ue,erz,A,J,G,E,R];linarith only[ζ,C,D,l,F,P,Q,M,un,ez,ezr,A,J,g,f,E,n];rcases uhz (mix) A (by decide) with ⟨W,E⟩|⟨W,E,n⟩;rcases h.zero67 with R|R|R|⟨R,o⟩|R|R|R;linarith only[G,R];linarith only[V,R];linarith only[ζ,C,D,U,F,B,d,P,S,Q,ut,erz,A,J,G,E,R];linarith only[ζ,C,D,F,B,d,P,S,Q,ut,ue,erz,A,J,G,E,o];linarith only[ζ,C,D,F,B,d,P,S,ut,erz,t,A,J,G,f,E,R];linarith only[ζ,C,D,F,B,d,P,S,Q,ut,ue,erz,A,J,G,E,R];linarith only[ζ,C,D,F,B,d,P,S,Q,ut,ue,erz,A,J,G,E,R];linarith only[ζ,C,D,l,F,P,Q,M,un,ez,ezr,erz,A,J,f,E,n]
  ·rcases h.noGPay with g|⟨g,s⟩|g
   ·linarith only[U,B,h.q.hv.2,P,h.so,az,t,A,g]
   ·rcases h.cash67 with G|⟨G,V⟩
    ·linarith only[g,G]
    ·obtain ⟨W,E⟩:=ugc (mix) A (by decide)
     linarith only[ζ,C,D,U,B,d,x,P,S,A1,ur,ezr,erz,A,J,V,E]
   ·rcases h.ucJ with ⟨G,V⟩|⟨G,V⟩|⟨G,V,m,f⟩|⟨G,V,m,f⟩|⟨G,V,m,f⟩|⟨G,V,m,f⟩|⟨G,V,m,f⟩
    ·rcases h.cash67 with W|⟨W,E⟩
     ·linarith only[G,W]
     ·obtain ⟨R,o⟩:=ugc (mix) A (by decide)
      linarith only[ζ,C,D,B,d,P,S,ur,ezr,erz,az,t,A,J,g,E,o]
    ·obtain ⟨W,E⟩:=ugc (mix) A (by decide)
     linarith only[ζ,C,D,l,F,P,S,Q,M,un,ez,ezr,A,J,g,V,E]
    ·obtain ⟨W,E⟩:=ugc (mix) A (by decide)
     linarith only[ζ,C,D,U,F,B,P,S,Q,ut,ezr,erz,A,J,G,f,E]
    ·obtain ⟨W,E⟩:=ugc (mix) A (by decide)
     linarith only[ζ,C,D,l,F,B,P,S,Q,M,un,ezr,erz,A,J,f,E]
    ·obtain ⟨W,E⟩:=ugc (mix) A (by decide)
     linarith only[ζ,C,D,B,x,P,S,re,ut,ue,erz,A,J,G,m,f,E]
    ·obtain ⟨W,E⟩:=ugc (mix) A (by decide)
     linarith only[ζ,C,D,l,F,P,S,Q,M,un,ez,ezr,A,J,g,f,E]
    ·obtain ⟨W,E⟩:=ugc (mix) A (by decide)
     linarith only[ζ,C,D,l,F,P,S,Q,M,un,ez,ezr,erz,A,J,f,E]
  ·rcases h.noGPay with g|⟨g,s⟩|g
   ·linarith only[U,B,h.q.hv.2,P,h.so,az,t,A,g]
   ·rcases h.cash67 with G|⟨G,V⟩
    ·linarith only[g,G]
    ·obtain ⟨W,E⟩:=ugT (mix) A (by decide)
     linarith only[ζ,C,D,U,B,d,x,P,S,A1,av,ur,erz,A,J,V,E]
   ·rcases h.ucJ with ⟨G,V⟩|⟨G,V⟩|⟨G,V,m,f⟩|⟨G,V,m,f⟩|⟨G,V,m,f⟩|⟨G,V,m,f⟩|⟨G,V,m,f⟩
    ·rcases h.cash67 with W|⟨W,E⟩
     ·linarith only[G,W]
     ·obtain ⟨R,o⟩:=ugT (mix) A (by decide)
      linarith only[ζ,C,D,U,B,d,x,P,S,av,ur,erz,A,J,g,E,o]
    ·obtain ⟨W,E⟩:=ugT (mix) A (by decide)
     linarith only[ζ,C,D,l,F,P,S,Q,M,un,ez,ezr,A,J,g,V,E]
    ·obtain ⟨W,E⟩:=ugT (mix) A (by decide)
     linarith only[ζ,C,D,U,F,B,P,S,Q,ut,ezr,erz,A,J,G,f,E]
    ·obtain ⟨W,E⟩:=ugT (mix) A (by decide)
     linarith only[ζ,C,D,l,F,B,P,S,Q,M,un,ezr,erz,A,J,f,E]
    ·obtain ⟨W,E⟩:=ugT (mix) A (by decide)
     linarith only[ζ,C,D,F,B,d,P,S,re,ut,erz,A,J,G,m,f,E]
    ·obtain ⟨W,E⟩:=ugT (mix) A (by decide)
     linarith only[ζ,C,D,l,F,P,S,Q,M,un,ez,ezr,A,J,g,f,E]
    ·obtain ⟨W,E⟩:=ugT (mix) A (by decide)
     linarith only[ζ,C,D,l,F,P,S,Q,M,un,ez,ezr,erz,A,J,f,E]
  ·rcases uqo (mix) A (by decide) with ⟨g,s,A0⟩|⟨g,s,A0⟩|⟨g,s⟩;linarith only[ζ,C,D,F,P,S,y,ut,uv,uk,ez,kz,kwz,A,J,A0];linarith only[ζ,C,D,F,P,y,ut,uv,uk,ez,kz,kwz,A,J,s,A0];linarith only[ζ,C,D,F,P,S,y,ut,uv,uk,ez,kz,kwz,J,g,s]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have B:=h.pay.pos
  have D:=h.q.he.1
  have E:=h.q.hL
  have F:=h.q.hi
  have R:=h.pay.pole.1
  have U:=h.b0
  have V:=h.cz
  have W:=h.pay.floor
  have g:=h.q.ha
  have j:=h.q.hv.1
  have m:=h.so
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,J⟩|⟨A,J⟩|⟨A,J,t⟩|⟨A,J,t⟩|⟨A,J⟩
  ·rcases hf with C|C;rcases ulh (ucN mix hp) A (by decide) with ⟨P,S⟩|⟨P,S,l⟩;rcases h.fix with M|⟨M,Q,n⟩;obtain f|f:=h.byR74 511;linarith only[ζ,E,h.q.he.2,g,h.q.hK,U,V,W,ut,cm,hg,ie,lf,J,C,S,M,f];linarith only[ζ,E,F,h.q.hK,U,V,W,ut,uv,av,cm,ie,lf,J,C,S,M,f];linarith only[ζ,E,D,g,h.q.hK,U,V,B,W,uk,cm,hg,ie,J,C,S,Q,n];linarith only[ζ,E,D,F,U,m,V,B,um,ut,cm,hg,ie,J,C,P,l];rcases ulh (ucN mix hp) A (by decide) with ⟨P,S⟩|⟨P,S,l⟩;linarith only[ζ,E,D,F,j,g,U,m,V,B,R,av,cm,hg,A,J,C,S];linarith only[ζ,E,D,F,j,g,U,m,V,B,R,av,cm,hg,A,J,C,l]
  ·rcases hf with C|C
   ·rcases h.far1 hg more A with P|P
    ·obtain ⟨M,Q,n⟩:=uet (ucN mix hp) A (by decide)
     linarith only[ζ,E,D,F,U,m,V,B,um,ut,cm,hg,ie,A,J,C,n]
    ·rcases h.bucket hg with M|⟨M,Q⟩|⟨M,Q⟩|⟨M,Q⟩
     ·linarith only[P,M]
     ·obtain ⟨f,o,d⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,E,D,F,U,m,V,B,um,ut,ie,A,J,C,P,Q,d]
     ·obtain ⟨f,o,d⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,E,D,F,U,m,V,B,um,ut,ie,A,J,C,M,Q,d]
     ·obtain ⟨f,o,d⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,E,D,F,U,m,V,B,um,ut,ie,A,J,C,M,Q,d]
   ·rcases h.far1 hg more A with P|P
    ·obtain ⟨M,Q,n⟩:=uet (ucN mix hp) A (by decide)
     linarith only[ζ,E,D,F,j,g,U,m,V,B,R,av,cm,hg,A,J,C,n]
    ·rcases h.bucket hg with M|⟨M,Q⟩|⟨M,Q⟩|⟨M,Q⟩
     ·linarith only[P,M]
     ·obtain ⟨f,o,d⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,E,D,F,j,g,U,m,V,B,R,av,A,J,C,P,Q,d]
     ·obtain ⟨f,o,d⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,E,D,F,j,g,U,m,V,B,R,av,A,J,C,M,Q,d]
     ·obtain ⟨f,o,d⟩:=uet (ucN mix hp) A (by decide)
      linarith only[ζ,E,D,F,j,g,U,m,V,B,R,av,A,J,C,M,Q,d]
  ·rcases id hp with C|⟨C,s⟩|C;linarith only[A,C];rcases umh (ucN mix hp) A (by decide) with ⟨P,S,l⟩|⟨P,S⟩;linarith only[ζ,D,F,U,m,V,B,um,ut,cm,hg,ie,gr,A,t,s,l];linarith only[C,P];rcases umh (ucN mix hp) A (by decide) with ⟨P,S,l⟩|⟨P,S⟩;linarith only[C,P];linarith only[ζ,E,F,U,V,W,um,ut,uv,av,cm,hg,ie,gr,hw,t,C,S]
  ·obtain ⟨C,s⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[ζ,E,F,U,V,W,um,ut,uv,av,cm,ie,gr,her,hw,A,t,s]
  ·obtain ⟨C,s⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[ζ,E,F,U,V,W,um,ut,uv,av,cm,ie,gr,her,hw,A,J,s]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have Q:=h.q.hc
  have S:=h.b0
  have U:=h.so
  have V:=h.cz
  have l:=h.q.ha
  have s:=h.q.hv.1
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain f|f:=h.step hg
  ·specialize eqn2 f
   simp only[ubq,psiSpec] at eqn2
   specialize eqn f
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨A0,W⟩,eqn2⟩|⟨⟨A0,W,A1,o⟩,eqn2⟩|⟨⟨A0,W,A1,o⟩,eqn2⟩|⟨⟨A0,W,A1⟩,eqn2⟩
   ·obtain J|J:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,j⟩:=eqn2
      linarith only[ζ,Q,B,E,s,l,S,U,V,A,C,av,hg,hs,hL,W,J,D,j]
     ·obtain ⟨D,j⟩:=eqn2
      linarith only[ζ,Q,B,E,S,U,V,A,um,ut,hg,ie,hs,hL,A0,W,F,j]
    ·rcases uca nuq2 with F|⟨F,m⟩
     ·rcases nu with D|D
      ·obtain ⟨P,d⟩:=eqn2
       linarith only[ζ,Q,B,E,S,U,V,A,um,ut,hg,ie,hs,hL,W,J,P,d]
      ·obtain ⟨P,d⟩:=eqn2
       linarith only[ζ,Q,B,E,S,U,V,A,um,ut,hg,ie,hs,hL,W,J,P,d]
     ·rcases nu with D|D
      ·obtain ⟨P,d⟩:=eqn2
       linarith only[hg,m,P]
      ·obtain ⟨P,d⟩:=eqn2
       linarith only[hg,m,P]
   ·obtain J|J:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,j,n,A2⟩:=eqn2
      linarith only[ζ,Q,B,E,s,l,S,U,V,A,C,av,hg,hs,W,o,J,D,A2]
     ·obtain ⟨D,j,n,A2⟩:=eqn2
      linarith only[ζ,Q,B,E,S,U,V,A,um,ut,hg,ie,hs,A0,W,o,F,A2]
    ·rcases uca nuq2 with F|⟨F,m⟩
     ·rcases nu with D|D
      ·obtain ⟨P,d,x,g⟩:=eqn2
       linarith only[ζ,Q,B,E,S,U,V,A,um,ut,hg,ie,hs,W,o,J,P,g]
      ·obtain ⟨P,d,x,g⟩:=eqn2
       linarith only[ζ,Q,B,E,S,U,V,A,um,ut,hg,ie,hs,W,o,J,P,g]
     ·rcases nu with D|D
      ·obtain ⟨P,d,x,g⟩:=eqn2
       linarith only[hg,m,P]
      ·obtain ⟨P,d,x,g⟩:=eqn2
       linarith only[hg,m,P]
   ·obtain J|J:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,j,n,A2⟩:=eqn2
      linarith only[ζ,Q,B,E,s,l,S,U,V,A,C,av,hg,hs,W,o,J,D,A2]
     ·rcases uca nuq2 with D|⟨D,j⟩
      ·obtain ⟨P,d,x,g⟩:=eqn2
       linarith only[ζ,Q,B,E,s,l,S,U,V,A,C,av,hg,hs,W,o,J,D,g]
      ·obtain ⟨P,d,x,g⟩:=eqn2
       linarith only[hg,j,P]
    ·rcases uca nuq2 with F|⟨F,m⟩
     ·rcases nu with D|D
      ·obtain ⟨P,d,x,g⟩:=eqn2
       linarith only[ζ,Q,B,E,s,l,S,U,V,A,C,av,hg,hs,A0,W,o,D,g]
      ·obtain ⟨P,d,x,g⟩:=eqn2
       linarith only[ζ,Q,B,E,S,U,V,A,um,ut,ie,hs,f,W,o,J,F,g]
     ·rcases nu with D|D
      ·obtain ⟨P,d,x,g⟩:=eqn2
       linarith only[hg,m,P]
      ·obtain ⟨P,d,x,g⟩:=eqn2
       linarith only[hg,m,P]
   ·obtain J|J:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,j,n⟩:=eqn2
      linarith only[ζ,Q,B,E,l,S,U,V,A,C,un,ur,ie,hs,lmu2,f,A1,J,n]
     ·obtain ⟨D,j,n⟩:=eqn2
      linarith only[ζ,Q,B,E,l,S,U,V,A,C,un,ur,ie,hs,lmu2,f,A1,J,n]
    ·rcases nu with F|F
     ·obtain ⟨D,j,n⟩:=eqn2
      linarith only[ζ,Q,B,E,l,S,U,V,A,C,un,ur,ie,hs,lmu,f,A1,F,n]
     ·obtain ⟨D,j,n⟩:=eqn2
      linarith only[ζ,Q,B,E,h.q.hr,S,U,V,A,C,ur,ie,hs,f,A0,A1,n]
  ·have y2:=rest2 (by clear * - f;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear * - f;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain J|J:=nu2;rcases nu with F|F;linarith only[ζ,B,E,s,l,S,U,V,A,C,av,cm,hs,hL,lmu2,f,y2,y,J,F];linarith only[ζ,B,E,S,U,V,A,C,un,av,ur,cm,ie,hs,lmu2,f,y2,y,J,F];rcases uca nuq2 with F|⟨F,m⟩;rcases nu with D|D;linarith only[ζ,B,E,s,l,S,U,V,A,C,av,cm,hs,lmu2,lmu,f,y2,y,J,D];linarith only[ζ,B,E,S,U,V,A,um,ut,cm,ie,hs,lmu2,f,y2,y,J,F,D];rcases nu with D|D;linarith only[ζ,B,E,l,S,U,V,A,C,av,uk,ur,cm,hs,lmu,f,y2,y,m,D];linarith only[ζ,B,E,S,U,V,A,C,ut,ue,cm,ie,hs,f,y2,y,J,F,D]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=high.eq
  have B:=h.q.he.1
  have D:=h.q.hv.1
  have F:=h.q.hc
  have M:=h.b0
  have P:=h.q.hi
  have R:=h.cz
  have U:=h.q.hL
  have W:=h.pay.pos
  have f:=h.pay.pole.1
  have o:=high.w2
  have t:=h.pay.floor
  have A0:=h.so
  have A8:=h.q.ha
  have A9:=high.w5
  have B6:=h.q.hv.2
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with E|⟨E,A2⟩|⟨E,A2⟩|⟨E,A2⟩
  ·have extra:=mainY E
   simp only[Main,ubq,psiSpec] at extra
   specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,d,l,B5⟩|⟨C,d,l⟩|⟨C,d,l⟩|⟨C,d⟩|⟨C,d,l,B5⟩|⟨C,d,l⟩|⟨C,d,l,_⟩|⟨C,d⟩
   ·linarith only[D,B6,A8,M,A0,hg,hw,A,C]
   ·linarith only[D,B6,A8,M,A0,hg,hw,A,C]
   ·obtain ⟨J,V,s⟩:=uqj (extra) C (by decide)
    linarith only[ζ,F,D,M,A0,R,W,f,av,hg,ie,la,hw,A,C,d,l,s]
   ·obtain ⟨J,V⟩:=uqk (extra) C (by decide)
    obtain S|S:=h.byR74 230;obtain g|g:=step53 r 460;linarith only[D,B6,A8,M,A0,hg,A,C,g];linarith only[ζ,F,U,D,M,A0,R,W,ut,av,hg,la,A,C,d,V,S,g];rcases h.uCases with g|⟨g,A1,x,B7,B8⟩;linarith only[ζ,F,U,B,P,M,A0,R,W,f,ie,E,C,d,V,S,g];obtain j|j:=step53 r 462;linarith only[D,M,A0,hg,ie,A,C,S,x,j];linarith only[ζ,F,U,B,P,M,A0,R,W,uv,E,C,d,V,g,A1,j]
   ·obtain ⟨J,V,s,m⟩:=uql (extra) C (by decide)
    linarith only[ζ,F,B,P,D,M,A0,R,W,f,av,hg,la,A,C,d,B5,m]
   ·obtain ⟨J,V,s⟩:=uqm (extra) C (by decide)
    obtain S|S:=step53 r 358;obtain g|g:=h.byR74 178;linarith only[h.q.he.2,D,B6,A8,M,A0,hg,A,C,g];linarith only[D,A8,M,A0,hg,ie,A,C,S,g];rcases h.uCases with g|⟨g,A1,x,B7,B8⟩;obtain j|j:=h.byR74 179;rcases h.vCases with n|⟨n,B2,B3,B9,C0,C3⟩;linarith only[ζ,F,U,P,M,A0,R,W,f,E,C,l,s,S,g,j,n];linarith only[h.q.he.2,hg,A,C,j,B2,B9];obtain n|n:=step53 w 666;linarith only[ζ,F,U,B,P,M,R,W,f,ie,E,C,l,s,g,j,n];linarith only[ζ,F,U,B,D,M,A0,R,W,f,ie,E,C,l,s,g,n];obtain j|j:=step53 k 333;obtain n|n:=step53 e 0;linarith only[D,M,A0,hg,ie,A,C,x,j,n];linarith only[ζ,F,U,D,M,A0,R,W,um,hg,A,C,l,s,A1,x,j,n];rcases h.fix with n|⟨n,B2,B3⟩;linarith only[A1,n];rcases h.cash67 with A3|⟨A3,C1⟩;linarith only[A1,A3];obtain A4|A4:=step53 r 360;linarith only[hg,A,C,x,j,A4];linarith only[ζ,F,U,B,P,M,R,W,um,A,E,C,l,s,j,B2,C1,A4]
   ·rcases h.ubv high with ⟨J,V⟩|⟨J,V,s,m⟩|⟨J,V,s,m⟩|⟨J,V,s,m,B1⟩|⟨J,V,s,m,B1⟩
    ·rcases h.cash67 with S|⟨S,Q⟩
     ·linarith only[J,S]
     ·obtain ⟨g,A1,x,_⟩:=uiO (extra) C (by decide)
      obtain j|j:=h.byR74 170
      ·linarith only[ζ,F,D,A8,M,R,t,av,ie,lm,o,E,C,d,l,Q,x,j]
      ·rcases h.uCases with n|⟨n,B2,B3,B9,C0⟩
       ·obtain A3|A3:=h.byT74 170
        ·obtain A4|A4:=step53 p 658
         ·obtain A6|A6:=step53 a 1
          ·linarith only[B,P,un,A,E,C,Q,j,A3,A4,A6]
          ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with A7|A7
           ·linarith only[ay,A6,A7]
           ·obtain B4|B4:=step53 k 426;linarith only[D,un,ie,lm,A,A9,E,C,Q,A3,A4,B4];linarith only[ζ,F,B,P,M,R,ie,A,E,C,d,l,Q,x,n,A3,A4,B4]
         ·obtain A6|A6:=step53 k 426;linarith only[ζ,F,D,M,R,ie,A,A9,E,C,d,l,Q,x,j,n,A3,A6];linarith only[ζ,F,B,P,M,R,ie,A,E,C,d,l,Q,x,j,n,A3,A6]
        ·obtain A4|A4:=step53 k 426;linarith only[ζ,F,D,M,R,t,ie,A,A9,E,C,d,l,Q,x,j,n,A4];obtain A6|A6:=step53 T 686;obtain A7|A7:=h.byT74 171;linarith only[ζ,F,B,P,M,R,ie,A,E,C,d,l,Q,x,j,n,A4,A7];linarith only[un,A6,A7];obtain A7|A7:=h.byT74 171;linarith only[n,A6,A7];linarith only[ζ,F,B,P,M,R,t,ie,A,E,C,d,l,x,j,n,A4,A7]
       ·obtain A3|A3:=h.byR74 171;linarith only[ζ,F,M,R,t,uv,ie,lm,A,E,C,d,l,Q,x,n,B3,A3];linarith only[ζ,F,B,P,M,R,t,uv,A,A9,E,C,d,l,Q,x,n,A3]
    ·obtain ⟨S,Q,A5,_⟩:=uiO (extra) C (by decide)
     obtain g|g:=h.byR74 170;linarith only[ζ,F,D,A8,M,R,ut,ie,A,o,E,C,d,l,J,m,A5,g];obtain j|j:=step53 p 1679;linarith only[ζ,F,P,M,R,ut,ie,A,E,C,d,l,J,V,m,A5,g,j];linarith only[ζ,F,B,P,M,R,ut,ie,A,E,C,d,l,J,V,A5,g,j]
    ·obtain ⟨S,Q,A5,_⟩:=uiO (extra) C (by decide)
     rcases h.vCases with g|⟨g,A1,x,B7,B8,C4⟩;linarith only[ζ,F,P,A8,M,R,ut,lm,A,E,C,d,l,J,V,m,A5,g];linarith only[h.q.he.2,P,o,s,g,A1]
    ·obtain ⟨S,Q,A5,_⟩:=uiO (extra) C (by decide)
     linarith only[ζ,F,B,D,M,R,ut,ie,lm,A,E,C,d,l,J,V,m,A5]
    ·obtain ⟨S,Q,A5,_⟩:=uiO (extra) C (by decide)
     linarith only[ζ,F,B,D,M,R,ut,ie,lm,A,E,C,d,l,J,V,m,A5]
   ·rcases se E C with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨J,V⟩|⟨J,V,s,m⟩|⟨J,V,s,m⟩|⟨J,V,s,m,B1⟩|⟨J,V,s,m,B1⟩
     ·rcases h.cash67 with S|⟨S,Q⟩
      ·linarith only[J,S]
      ·obtain ⟨g,A1⟩:=ued (extra) C (by decide)
       linarith only[ζ,F,U,B,P,M,R,t,av,ie,lm,A,o,E,C,y7,Q,A1]
     ·obtain ⟨S,Q⟩:=ued (extra) C (by decide)
      linarith only[ζ,F,U,B,P,D,M,R,ut,A,o,E,C,y7,J,V,m,Q]
     ·obtain ⟨S,Q⟩:=ued (extra) C (by decide)
      linarith only[ζ,F,U,P,M,R,ut,ie,lm,o,A9,E,C,y7,J,V,m,Q]
     ·obtain ⟨S,Q⟩:=ued (extra) C (by decide)
      linarith only[ζ,F,U,B,D,M,R,ut,ie,lm,A,E,C,y7,J,V,m,Q]
     ·obtain ⟨S,Q⟩:=ued (extra) C (by decide)
      linarith only[ζ,F,U,B,D,M,R,ut,ie,lm,A,E,C,y7,J,V,m,Q]
    ·rcases h.ubv high with ⟨J,V⟩|⟨J,V,s,m⟩|⟨J,V,s,m⟩|⟨J,V,s,m,B1⟩|⟨J,V,s,m,B1⟩
     ·rcases h.cash67 with S|⟨S,Q⟩
      ·linarith only[J,S]
      ·obtain ⟨g,A1⟩:=ued (extra) C (by decide)
       linarith only[ζ,F,U,B,P,M,R,t,av,ie,lm,A,o,E,d,ge8,Q,A1]
     ·obtain ⟨S,Q⟩:=ued (extra) C (by decide)
      linarith only[ζ,F,U,B,P,D,M,R,ut,A,o,E,d,ge8,J,V,m,Q]
     ·obtain ⟨S,Q⟩:=ued (extra) C (by decide)
      linarith only[ζ,F,U,P,M,R,ut,ie,lm,o,A9,E,d,ge8,J,V,m,Q]
     ·obtain ⟨S,Q⟩:=ued (extra) C (by decide)
      linarith only[ζ,F,U,B,D,M,R,ut,ie,lm,A,E,d,ge8,J,V,m,Q]
     ·obtain ⟨S,Q⟩:=ued (extra) C (by decide)
      linarith only[ζ,F,U,B,D,M,R,ut,ie,lm,A,E,d,ge8,J,V,m,Q]
  ·have y:=rest (by clear * - E;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - E;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 E with J|⟨J,V⟩|J;linarith only[ζ,U,B,P,D,A8,M,A0,R,W,f,av,A,E,A2,y,y2,J];linarith only[ζ,B,P,D,M,A0,R,W,f,av,la,A,E,A2,y,y2,J,V];rcases h.ubv high with ⟨S,Q⟩|⟨S,Q,A5,B0⟩|⟨S,Q,A5,B0⟩|⟨S,Q,A5,B0,C2⟩|⟨S,Q,A5,B0,C2⟩;rcases h.cash67 with g|⟨g,A1⟩;linarith only[S,g];linarith only[ζ,U,B,P,M,R,t,av,ie,lm,A,o,E,A2,y,y2,J,A1];linarith only[ζ,U,B,P,D,M,R,ut,A,o,E,A2,y,y2,J,S,Q,B0];linarith only[ζ,U,P,M,R,ut,ie,lm,o,A9,E,A2,y,y2,J,S,Q,B0];linarith only[ζ,U,B,D,M,R,ut,ie,lm,A,E,A2,y,y2,J,S,Q,B0];linarith only[ζ,U,B,D,M,R,ut,ie,lm,A,E,A2,y,y2,J,S,Q,B0]
  ·have y:=rest (by clear * - E;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - E;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 E with J|⟨J,V,s⟩|J;linarith only[ζ,U,B,P,D,M,A0,R,W,f,av,la,A,E,A2,y,y2,J];linarith only[ζ,B,P,M,A0,R,W,f,av,lm,la,o,E,A2,y,y2,J,V];linarith only[ζ,U,B,P,M,R,t,ut,av,ie,lm,A,o,E,A2,y,y2,J]
  ·have y:=rest (by clear * - E;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - E;omega)
   simp only[ubq,psiSpec] at y2
   linarith only[ζ,U,B,P,M,A0,R,W,f,av,lm,la,A,o,E,A2,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
