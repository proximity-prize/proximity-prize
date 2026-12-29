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
@[reducible] private noncomputable def c3:List FQ.C:=[pc73 [wNl,wNm,xNO] [1,500000,500000],pc73 [xNO,wNp,wNq] [1,1,1],pc73 [xNO,wDW,wDX] [1,1,1],pc73 [xNO,wDX,wDW] [1,1,1]]
private theorem k3:FQ.allOk 4 c3=true:=by decide +kernel















end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open FQ
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBWr:MixRules62 .skip 2048 ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have B:=h.q.hv.1
  have D:=h.q.hc
  have F:=h.pay.pole.1
  have G:=h.q.hL
  have J:=h.q.hX
  have Q:=h.q.hi
  have S:=h.bi
  have U:=h.cz
  have W:=h.q.he.2
  have d:=h.limit
  have f:=h.q.he.1
  have j:=hz.hw
  have l:=h.pay.floor
  have t:=h.q.hv.2
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨A,C,m,n⟩|⟨A,C⟩|⟨A,C⟩|⟨A,C⟩|⟨A,C⟩;linarith only[ζ,D,Q,B,h.q.hs,S,U,h.pay.pos,F,un,ezr,erz,A,C,m,n];rcases h.noGPay with M|⟨M,o⟩|M;linarith only[lev,f,B,t,h.b0,h.so,az,j,A,M];rcases h.cash67 with E|⟨E,P⟩;linarith only[M,E];linarith only[ζ,lev,D,G,J,Q,B,S,U,l,un,ezr,erz,az,j,A,C,P];rcases h.ucJ with ⟨E,P⟩|⟨E,P⟩|⟨E,P,V,R⟩|⟨E,P,V,R⟩|⟨E,P,V,R⟩|⟨E,P,V,R⟩|⟨E,P,V,R⟩;rcases h.cash67 with g|⟨g,s⟩;linarith only[E,g];linarith only[ζ,lev,D,G,J,Q,B,S,U,un,ezr,erz,az,j,A,C,M,s];linarith only[ζ,lev,D,G,J,W,Q,S,U,d,F,un,ez,ezr,A,C,M,P];linarith only[ζ,lev,D,G,J,f,Q,B,h.q.hr,S,U,d,ut,erz,A,C,E,R];linarith only[ζ,lev,D,G,J,W,Q,B,S,U,d,F,un,ezr,erz,A,C,R];linarith only[ζ,lev,D,G,J,B,h.q.ha,S,U,ut,ue,ezr,erz,A,C,E,V,R];linarith only[ζ,lev,D,G,J,W,Q,S,U,d,F,un,ez,ezr,erz,A,C,R];linarith only[ζ,lev,D,G,J,W,Q,S,U,d,F,un,ez,ezr,erz,A,C,R];rcases h.noGPay with M|⟨M,o⟩|M;linarith only[lev,f,B,t,h.b0,h.so,az,j,A,M];rcases h.cash67 with E|⟨E,P⟩;linarith only[M,E];linarith only[ζ,lev,D,G,J,Q,B,S,U,l,un,ezr,erz,az,j,A,C,P];linarith only[ζ,lev,D,G,J,B,S,U,F,un,ez,ezr,erz,az,j,A,C,M];linarith only[ζ,lev,D,G,J,f,B,t,h.q.hr,S,U,l,av,rb,ezr,erz,A,C];linarith only[ζ,lev,D,G,J,W,Q,S,U,h.pay.pos,ut,uk,ez,kz,kwz,A,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  have up67:0≤0*(k+i)+500000*G:=by exact Int.not_lt.mp fun ζ=>f4 k3 0 ζ hg lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have C:=h.pay.pole.1
  have D:=h.q.hL
  have E:=h.q.hX
  have F:=h.q.hi
  have P:=h.pay.pos
  have Q:=h.q.he.2
  have R:=h.cz
  have S:=h.q.hv.2
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,J⟩|⟨A,B,J⟩|⟨A,B⟩;rcases hf with M|M;linarith only[ζ,lev,D,E,Q,F,S,h.b0,h.so,R,P,C,uv,uk,cm,hg,B,M];linarith only[ζ,lev,D,E,Q,F,h.q.hv.1,h.q.ha,h.b0,h.so,R,P,C,av,cm,hg,A,B,M];linarith only[ζ,lev,D,E,F,h.b0,h.so,R,P,ut,uv,cm,hg,ie,gr,her,A,B];linarith only[ζ,lev,D,E,F,h.b0,R,P,ut,uv,cm,hg,ie,ef,gr,her,A,J];linarith only[ζ,lev,D,E,Q,F,S,h.bi,R,C,h.pay.floor,uv,av,cm,gr,her,hw,A,J];linarith only[ζ,lev,D,E,Q,F,S,h.bi,R,C,h.pay.floor,uv,av,cm,gr,her,hw,A,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  have up67:0≤0*(k+i)+500000*G:=by exact Int.not_lt.mp fun ζ=>f4 k3 0 ζ hg lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have F:=h.q.he.2
  have J:=h.q.hi
  have S:=h.q.hc
  have U:=h.cz
  have V:=h.q.hv.1
  have W:=h.bi
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,E⟩|⟨D,E,P,R⟩|⟨D,E,P,R⟩|⟨D,E,P⟩;rcases nu with C|C;linarith only[ζ,lev,S,F,J,V,W,U,B,A,un,av,hg,hk,hs,hL,hX,D,E,C];linarith only[ζ,lev,S,F,J,W,U,B,A,un,uv,hg,hk,hs,hL,hX,D,E,C];rcases nu with C|C;linarith only[ζ,lev,S,F,J,V,W,U,B,A,un,av,hg,hk,hs,D,E,P,R,C];linarith only[ζ,lev,S,F,J,W,U,B,A,un,uv,hg,hk,hs,D,E,P,R,C];rcases nu with C|C;linarith only[ζ,lev,S,F,J,V,W,U,B,A,un,av,hg,hk,hs,D,E,P,R,C];linarith only[ζ,lev,S,F,J,W,U,B,A,un,uv,hg,hk,hs,D,E,P,R,C];linarith only[ζ,lev,S,J,W,U,B,A,ut,uk,ue,hk,hs,rv,Q,D,E,P]
  ·have y:=rest (by clear * - Q lev;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C;linarith only[ζ,lev,F,J,V,h.q.ha,h.b0,h.so,U,B,A,av,cm,hk,hL,hX,xmu,Q,y,C];linarith only[ζ,lev,J,h.b0,h.so,U,B,ut,uv,ur,ue,cm,hk,rv,lmu,xmu,Q,y,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  have up67:0≤0*(k+i)+500000*G:=by exact Int.not_lt.mp fun ζ=>f4 k3 0 ζ high.hi lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=high.eq
  have B:=h.q.he.2
  have D:=h.q.hv.1
  have E:=h.q.hL
  have F:=h.pay.pole.1
  have J:=h.q.hc
  have M:=h.q.hX
  have P:=h.q.hi
  have R:=h.pay.pos
  have V:=h.cz
  have d:=high.w2
  have f:=h.pay.floor
  have l:=h.q.ha
  have m:=h.b0
  have o:=h.so
  have A0:=h.bi
  have A1:=h.q.hv.2
  have A5:=h.q.he.1
  have A7:=high.hi
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with U|⟨U,A3⟩|⟨U,A3⟩|⟨U,A3⟩
  ·have extra:=mainY U
   simp only[Main,ubq,skipSpec] at extra
   specialize one U
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨Q,W,t,B2⟩|⟨Q,W,t⟩|⟨Q,W,t⟩|⟨Q,W⟩|⟨Q,W,t,B2⟩|⟨Q,W,t⟩|⟨Q,W,t,_⟩|⟨Q,W⟩
   ·linarith only[lev,D,A1,l,m,o,hg,hw,A,Q]
   ·linarith only[lev,D,A1,l,m,o,hg,hw,A,Q]
   ·linarith only[ζ,lev,J,M,D,m,o,V,R,F,av,hg,ie,la,hw,A,Q,W,t]
   ·obtain C|C:=h.byR74 921;rcases h.uCases with S|⟨S,j,A4,A9,B0⟩;obtain g|g:=step53 k 1125;linarith only[lev,D,A1,l,m,o,hg,A,Q,g];obtain x|x:=step53 i 0;linarith only[lev,B,D,l,m,hg,la,A,Q,C,x];linarith only[ζ,D,m,o,V,R,F,A7,J,E,M,B,l,A,Q,W,S,g,x];linarith only[lev,B,D,A1,m,o,hg,A,Q,C,A4];rcases h.uCases with S|⟨S,j,A4,A9,B0⟩;rcases h.vCases with g|⟨g,A8,B4,B5,B3,B6⟩;linarith only[ζ,J,B,D,l,R,F,A7,A,E,M,P,m,o,V,Q,W,C,S];linarith only[ζ,E,M,B,P,m,o,A,J,V,R,F,U,Q,W,C,S,g,A8];linarith only[ζ,B,P,D,m,V,R,A7,J,E,M,o,um,A,Q,W,C,j,A4]
   ·obtain C|C:=step53 r 1638;obtain S|S:=h.byR74 818;linarith only[lev,B,D,A1,l,m,o,hg,A,Q,S];linarith only[lev,D,l,m,o,hg,ie,A,Q,C,S];rcases h.uCases with S|⟨S,j,A4,A9,B0⟩;rcases h.vCases with g|⟨g,A8,B4,B5,B3,B6⟩;linarith only[ζ,J,B,D,l,m,R,A7,A,P,o,V,F,Q,W,t,B2,C,S];linarith only[ζ,o,R,F,high.hw,A,J,B,P,m,V,hg,Q,W,t,B2,S,g,A8];linarith only[ζ,P,m,V,R,A7,high.hw,J,B,D,o,um,A,Q,W,t,B2,j,A4]
   ·obtain C|C:=step53 r 1433;linarith only[ζ,lev,J,E,D,m,V,R,F,un,av,hg,ie,la,A,Q,W,t,C];rcases h.uCases with S|⟨S,j,A4,A9,B0⟩;rcases h.vCases with g|⟨g,A8,B4,B5,B3,B6⟩;obtain x|x:=h.byR74 716;linarith only[B,C,x];linarith only[ζ,J,B,D,l,m,R,A7,A,E,P,o,V,F,Q,W,t,S,x];linarith only[ζ,P,o,F,A,d,J,E,B,m,V,R,hg,Q,W,t,S,g,A8];linarith only[ζ,P,V,R,A7,high.hw,J,E,B,D,m,o,um,A,Q,W,t,j,A4]
   ·clear * - Q extra lev
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se U Q with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨C,n⟩|⟨C,n,A2,s⟩|⟨C,n,A2,s⟩|⟨C,n,A2,s,B7⟩|⟨C,n,A2,s,B7⟩;rcases h.cash67 with S|⟨S,j⟩;linarith only[C,S];rcases h.vCases with g|⟨g,A8,B4,B5,B3,B6⟩;obtain x|x:=h.byR74 682;obtain A6|A6:=h.byT74 1710;linarith only[ζ,lev,J,E,M,B,D,l,A0,V,av,hg,A,d,Q,y7,j,x,A6];linarith only[ζ,lev,J,E,M,B,D,A1,A0,V,f,av,A,d,U,Q,y7,x,A6];rcases h.uCases with A6|⟨A6,C1,B9,C2,C3⟩;obtain B1|B1:=h.byT74 1706;linarith only[ζ,A5,P,l,V,f,A,d,J,E,M,A0,lm,U,Q,y7,j,x,A6];obtain B8|B8:=step53 k 2218;linarith only[ζ,lev,J,E,M,D,A0,V,f,ie,A,high.w5,U,Q,y7,j,x,A6,B8];linarith only[ζ,J,A5,D,d,high.w5,E,M,P,A0,V,f,A,U,eq7,y7,j,A6,B8];obtain B1|B1:=h.byR74 683;linarith only[ζ,lev,J,E,M,A0,V,f,um,ie,lm,A,U,Q,y7,j,g,B9,B1];linarith only[ζ,A5,P,A0,A,E,M,V,f,U,y7,j,g,B1,av,cm,lm,eq7,B9];linarith only[C,B3];rcases h.vCases with S|⟨S,j,A4,A9,B0,C0⟩;linarith only[ζ,lev,J,E,M,P,l,A0,V,ut,lm,A,d,U,Q,y7,C,s,S];linarith only[ζ,lev,J,E,M,B,P,A0,V,F,A,d,U,Q,y7,s,S,j,C0];rcases h.vCases with S|⟨S,j,A4,A9,B0,C0⟩;obtain g|g:=step53 r 1365;linarith only[lev,B,l,hg,lm,n,S,g];linarith only[ζ,P,l,V,A,J,E,M,B,A0,ut,lm,U,Q,y7,C,s,S,g];linarith only[B,P,d,A2,S,j];linarith only[ζ,lev,J,E,M,A5,P,A0,V,ut,ie,lm,A,U,Q,y7,C,n,s];linarith only[ζ,lev,J,E,M,A5,P,A0,V,ut,ie,lm,A,U,Q,y7,C,n,s]
    ·rcases h.ubv high with ⟨C,n⟩|⟨C,n,A2,s⟩|⟨C,n,A2,s⟩|⟨C,n,A2,s,B7⟩|⟨C,n,A2,s,B7⟩;rcases h.cash67 with S|⟨S,j⟩;linarith only[C,S];linarith only[ζ,lev,J,E,M,P,A0,V,f,uv,av,ie,lm,A,d,U,W,ge8,j];linarith only[ζ,lev,J,E,M,P,A0,V,ut,av,lm,A,d,U,W,ge8,C,A2,s];linarith only[ζ,lev,J,E,M,B,P,A0,V,ut,uv,A,d,high.w5,U,W,ge8,C,s];linarith only[ζ,lev,J,E,M,A5,P,A0,V,ut,ie,lm,A,U,W,ge8,C,n,s];linarith only[ζ,lev,J,E,M,A5,P,A0,V,ut,ie,lm,A,U,W,ge8,C,n,s]
  ·have y:=rest (by clear * - U lev;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 U with C|⟨C,n⟩|C;linarith only[ζ,lev,E,M,P,D,m,o,V,R,F,ut,av,la,A,U,A3,y,C];linarith only[ζ,lev,M,P,D,m,o,V,R,F,ut,av,la,A,U,A3,y,C,n];linarith only[ζ,lev,E,M,B,A1,A0,V,f,ut,uv,av,lm,A,d,U,A3,y,C]
  ·have y:=rest (by clear * - U lev;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 U with C|⟨C,n,A2⟩|C;linarith only[ζ,lev,E,M,P,D,m,o,V,R,F,ut,av,la,A,U,A3,y,C];linarith only[ζ,lev,P,m,o,V,R,F,av,lm,la,A,d,U,A3,y,C,n,A2];linarith only[ζ,lev,E,M,B,A1,A0,V,f,ut,uv,av,lm,A,d,U,A3,y,C]
  ·have y:=rest (by clear * - U lev;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,lev,E,M,B,P,m,o,V,R,ut,av,cm,lm,la,A,d,A3,y]
theorem uBWs:MixRules62 .aux 2048 ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.q.hc
  have C:=h.q.hL
  have D:=h.q.hv.1
  have F:=h.q.hi
  have J:=h.q.hX
  have P:=h.b0
  have Q:=h.pay.pole.1
  have U:=h.limit
  have V:=h.cz
  have W:=h.q.he.2
  have d:=h.q.hr
  have m:=h.q.he.1
  have o:=h.pay.pos
  have A1:=h.pay.floor
  have A4:=h.q.ha
  have A7:=h.so
  have A8:=hz.hw
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,M,B1,B2⟩|⟨B,M⟩|⟨B,M⟩|⟨B,M⟩|⟨B,M⟩
  ·rcases uqn (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega) with ⟨l,n,t,A9⟩|⟨l,n,t,A9,B4⟩
   ·linarith only[ζ,A,F,h.q.hs,P,V,o,Q,un,ue,ezr,erz,B,M,B1,B2,A9]
   ·linarith only[ζ,lev,A,F,h.q.hs,P,o,Q,un,ue,ezr,erz,B,M,B1,B2,A9,B4]
  ·rcases h.noGPay with l|⟨l,n⟩|l
   ·linarith only[lev,m,D,h.q.hv.2,P,A7,az,A8,B,l]
   ·rcases h.cash67 with G|⟨G,f⟩
    ·linarith only[l,G]
    ·rcases uhz (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega) with ⟨R,E⟩|⟨R,E,y⟩
     ·linarith only[ζ,lev,A,C,J,D,P,V,A1,re,av,ur,ue,erz,A8,B,M,f,E]
     ·linarith only[ζ,lev,A,C,J,D,P,A1,re,av,ur,ue,erz,A8,B,M,f,E,y]
   ·rcases h.ucJ with ⟨G,f⟩|⟨G,f⟩|⟨G,f,s,g⟩|⟨G,f,s,g⟩|⟨G,f,s,g⟩|⟨G,f,s,g⟩|⟨G,f,s,g⟩
    ·rcases h.cash67 with R|⟨R,E⟩
     ·linarith only[G,R]
     ·rcases uhz (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega) with ⟨S,A0⟩|⟨S,A0,B5⟩
      ·linarith only[ζ,lev,A,C,J,m,D,d,A4,P,V,av,ur,erz,B,M,l,E,A0]
      ·linarith only[ζ,lev,A,C,J,m,D,d,A4,P,av,ur,erz,B,M,l,E,A0,B5]
    ·rcases uhz (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega) with ⟨R,E⟩|⟨R,E,y⟩
     ·linarith only[ζ,lev,A,C,J,W,F,P,V,U,Q,un,ez,ezr,B,M,l,f,E]
     ·linarith only[ζ,lev,A,C,J,W,F,P,U,Q,un,ez,ezr,B,M,l,f,E,y]
    ·rcases uhz (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega) with ⟨R,E⟩|⟨R,E,y⟩
     ·linarith only[ζ,lev,A,C,J,m,F,D,d,P,V,U,ut,erz,B,M,G,g,E]
     ·linarith only[ζ,lev,A,C,J,m,F,D,d,P,U,ut,erz,B,M,G,g,E,y]
    ·rcases uhz (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega) with ⟨R,E⟩|⟨R,E,y⟩
     ·rcases h.zero66 with S|S|S|S;linarith only[G,S];linarith only[f,S];rcases h.zero67 with j|j|j|⟨j,x⟩|j|j|j;linarith only[G,j];linarith only[f,j];linarith only[ζ,lev,A,C,J,m,F,d,P,V,U,ut,erz,A8,B,M,G,E,j];linarith only[ζ,lev,A,C,J,F,D,d,P,V,U,ut,erz,B,M,G,E,S,x];linarith only[ζ,lev,A,C,J,F,D,d,P,V,ut,erz,B,M,G,g,E,S,j];linarith only[ζ,lev,A,C,J,F,D,d,P,V,U,ut,erz,B,M,G,E,S,j];linarith only[ζ,lev,A,C,J,F,D,d,P,V,U,ut,erz,B,M,G,E,S,j];rcases h.zero67 with j|j|j|⟨j,x⟩|j|j|j;linarith only[G,j];linarith only[f,j];linarith only[ζ,lev,A,C,J,m,F,D,d,P,V,ut,erz,B,M,G,E,S,j];linarith only[ζ,lev,A,C,J,F,D,d,P,V,ut,ue,erz,B,M,G,E,S,x];linarith only[ζ,lev,A,C,J,F,D,d,A4,P,V,ut,erz,B,M,G,g,E,j];linarith only[ζ,lev,A,C,J,F,D,d,P,V,ut,ue,erz,B,M,G,E,S,j];linarith only[ζ,lev,A,C,J,F,D,d,P,V,ut,ue,erz,B,M,G,E,S,j]
     ·linarith only[ζ,lev,A,C,J,W,F,D,P,U,Q,un,ezr,erz,B,M,g,E,y]
    ·rcases uhz (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega) with ⟨R,E⟩|⟨R,E,y⟩
     ·linarith only[ζ,lev,A,C,J,D,A4,P,V,re,ut,ue,erz,B,M,G,s,g,E]
     ·linarith only[ζ,lev,A,C,J,D,A4,P,re,ut,ue,erz,B,M,G,s,g,E,y]
    ·rcases uhz (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega) with ⟨R,E⟩|⟨R,E,y⟩
     ·rcases h.zero67 with S|S|S|⟨S,A0⟩|S|S|S;linarith only[G,S];linarith only[f,S];linarith only[ζ,lev,A,C,J,m,F,D,d,P,V,U,ut,erz,B,M,G,E,S];linarith only[ζ,lev,A,C,J,F,D,d,P,V,U,ut,ue,erz,B,M,G,E,A0];linarith only[ζ,lev,A,C,J,m,F,D,d,P,V,ut,erz,B,M,G,g,E,S];linarith only[ζ,lev,A,C,J,F,D,d,P,V,U,ut,ue,erz,B,M,G,E,S];linarith only[ζ,lev,A,C,J,F,D,d,P,V,U,ut,ue,erz,B,M,G,E,S]
     ·linarith only[ζ,lev,A,C,J,W,F,P,U,Q,un,ez,ezr,B,M,l,g,E,y]
    ·rcases uhz (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega) with ⟨R,E⟩|⟨R,E,y⟩
     ·rcases h.zero67 with S|S|S|⟨S,A0⟩|S|S|S;linarith only[G,S];linarith only[f,S];linarith only[ζ,lev,A,C,J,m,F,D,P,V,U,ut,ezr,erz,B,M,G,E,S];linarith only[ζ,lev,A,C,J,F,D,d,P,V,U,ut,ue,erz,B,M,G,E,A0];linarith only[ζ,lev,A,C,J,m,F,D,d,P,V,ut,erz,B,M,G,g,E,S];linarith only[ζ,lev,A,C,J,F,D,d,P,V,U,ut,ue,erz,B,M,G,E,S];linarith only[ζ,lev,A,C,J,F,D,d,P,V,U,ut,ue,erz,B,M,G,E,S]
     ·linarith only[ζ,lev,A,C,J,W,F,P,U,Q,un,ez,ezr,erz,B,M,g,E,y]
  ·rcases h.noGPay with l|⟨l,n⟩|l
   ·linarith only[lev,m,D,h.q.hv.2,P,A7,az,A8,B,l]
   ·rcases h.cash67 with G|⟨G,f⟩
    ·linarith only[l,G]
    ·obtain ⟨R,E⟩:=ugc (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,D,P,V,A1,re,ue,ezr,erz,az,A8,B,M,f,E]
   ·rcases h.ucJ with ⟨G,f⟩|⟨G,f⟩|⟨G,f,s,g⟩|⟨G,f,s,g⟩|⟨G,f,s,g⟩|⟨G,f,s,g⟩|⟨G,f,s,g⟩
    ·rcases h.cash67 with R|⟨R,E⟩
     ·linarith only[G,R]
     ·obtain ⟨S,A0⟩:=ugc (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
      linarith only[ζ,lev,A,C,J,m,D,d,A4,P,V,av,ur,erz,B,M,l,E,A0]
    ·obtain ⟨R,E⟩:=ugc (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,W,F,P,V,U,Q,un,ez,ezr,B,M,l,f,E]
    ·obtain ⟨R,E⟩:=ugc (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,m,F,D,d,P,V,U,ut,erz,B,M,G,g,E]
    ·obtain ⟨R,E⟩:=ugc (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,W,F,D,P,V,U,Q,un,ezr,erz,B,M,g,E]
    ·obtain ⟨R,E⟩:=ugc (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,D,A4,P,V,re,ut,ue,erz,B,M,G,s,g,E]
    ·obtain ⟨R,E⟩:=ugc (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,W,F,P,V,U,Q,un,ez,ezr,B,M,l,g,E]
    ·obtain ⟨R,E⟩:=ugc (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,W,F,P,V,U,Q,un,ez,ezr,erz,B,M,g,E]
  ·rcases h.noGPay with l|⟨l,n⟩|l
   ·linarith only[lev,m,D,h.q.hv.2,P,A7,az,A8,B,l]
   ·rcases h.cash67 with G|⟨G,f⟩
    ·linarith only[l,G]
    ·obtain ⟨R,E⟩:=ugT (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,D,P,V,A1,re,ue,ezr,erz,az,A8,B,M,f,E]
   ·rcases h.ucJ with ⟨G,f⟩|⟨G,f⟩|⟨G,f,s,g⟩|⟨G,f,s,g⟩|⟨G,f,s,g⟩|⟨G,f,s,g⟩|⟨G,f,s,g⟩
    ·rcases h.cash67 with R|⟨R,E⟩
     ·linarith only[G,R]
     ·obtain ⟨S,A0⟩:=ugT (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
      linarith only[ζ,lev,A,C,J,m,D,d,A4,P,V,av,ur,erz,B,M,l,E,A0]
    ·obtain ⟨R,E⟩:=ugT (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,W,F,P,V,U,Q,un,ez,ezr,B,M,l,f,E]
    ·obtain ⟨R,E⟩:=ugT (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,m,F,D,d,P,V,U,ut,erz,B,M,G,g,E]
    ·obtain ⟨R,E⟩:=ugT (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,W,F,D,P,V,U,Q,un,ezr,erz,B,M,g,E]
    ·obtain ⟨R,E⟩:=ugT (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,D,A4,P,V,re,ut,ue,erz,B,M,G,s,g,E]
    ·obtain ⟨R,E⟩:=ugT (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,W,F,P,V,U,Q,un,ez,ezr,B,M,l,g,E]
    ·obtain ⟨R,E⟩:=ugT (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega)
     linarith only[ζ,lev,A,C,J,W,F,P,V,U,Q,un,ez,ezr,erz,B,M,g,E]
  ·rcases uqo (mix) B (by clear A C D F J P Q U V W d m o A1 A4 A7 A8 ζ;omega) with ⟨l,n,t⟩|⟨l,n,t⟩|⟨l,n⟩
   ·rcases h.vCases with G|⟨G,f,s,g,B6,B3⟩
    ·rcases h.fix with R|⟨R,E,y⟩
     ·have gap67:H≤4*(r-e):=by
       have even:=h.q.hp
       have div:=h.hd
       have non:=h.q.hv.1
       clear * - even div non ez kwz B
       omega
      obtain S|S:=h.byR74 255
      ·linarith only[lev,D,ez,kwz,B,S]
      ·rcases h.ucJ with ⟨j,x⟩|⟨j,x⟩|⟨j,x,A2,A5⟩|⟨j,x,A2,A5⟩|⟨j,x,A2,A5⟩|⟨j,x,A2,A5⟩|⟨j,x,A2,A5⟩
       ·linarith only[R,j]
       ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with A3|A3
        ·linarith only[ζ,gap67,A,V,C,F,P,A7,o,ut,ay,M,l,n,t,G,R,S,x,A3]
        ·obtain A6|A6:=step53 w 0;linarith only[ζ,gap67,A,C,F,A7,o,P,V,ut,M,l,n,t,G,R,S,A6];linarith only[ζ,lev,A,C,W,D,P,A7,V,o,ut,ez,B,M,n,t,R,A6]
       ·linarith only[ζ,lev,A,C,W,F,P,A7,V,A1,ut,B,M,n,t,G,R,x,A2]
       ·linarith only[ζ,lev,A,C,W,F,P,A7,V,ut,B,M,n,t,G,R,x,A2,A5]
       ·linarith only[ζ,lev,A,C,W,F,P,A7,V,A1,ut,B,M,n,t,G,R,x,A2]
       ·linarith only[ζ,lev,A,C,W,F,P,A7,V,ut,B,M,n,t,G,R,x,A2,A5]
       ·linarith only[ζ,lev,A,C,W,F,P,A7,V,ut,B,M,n,t,G,R,x,A2,A5]
     ·rcases h.cash67 with S|⟨S,A0⟩
      ·linarith only[R,S]
      ·rcases h.uCases with j|⟨j,x,A2,A5,B7⟩
       ·have gap67:H≤4*(r-e):=by
         have even:=h.q.hp
         have div:=h.hd
         have non:=h.q.hv.1
         clear * - even div non ez kwz B
         omega
        obtain A3|A3:=h.byR74 255;linarith only[lev,D,ez,kwz,B,A3];linarith only[ζ,gap67,A,C,W,P,V,o,F,A7,M,l,n,t,G,R,j,A3]
       ·have gap67:H≤4*(r-e):=by
         have even:=h.q.hp
         have div:=h.hd
         have non:=h.q.hv.1
         clear * - even div non ez kwz B
         omega
        obtain A3|A3:=h.byR74 255;linarith only[lev,D,ez,kwz,B,A3];obtain A6|A6:=step53 T 10;linarith only[ζ,gap67,A,C,W,P,F,V,uk,B,M,n,t,G,A0,j,A2,A3,A6];obtain B0|B0:=h.byT74 2;linarith only[um,A6,B0];linarith only[ζ,gap67,A,C,W,P,o,F,V,um,uk,M,l,n,t,G,A3,B0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv G
     rcases h.neg hz with R|⟨R,E⟩;linarith only[ζ,lev,A,C,F,P,V,o,Q,B,M,n,t,G,g,B3,ve,R];linarith only[ζ,lev,A,C,F,P,V,o,Q,kz,B,M,n,t,G,B3,ve,E]
   ·linarith only[ζ,lev,A,C,J,F,P,o,ut,uv,uk,ez,kz,kwz,B,M,n,t]
   ·linarith only[ζ,lev,A,C,J,F,P,V,o,ut,uv,uk,ez,kz,kwz,M,l,n]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  have up67:0≤0*(k+i)+500000*G:=by exact Int.not_lt.mp fun ζ=>f4 k3 0 ζ hg lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.pay.pos
  have J:=h.q.hi
  have M:=h.q.hL
  have Q:=h.q.hX
  have S:=h.q.hv.2
  have d:=h.b0
  have f:=h.cz
  have g:=h.q.hv.1
  have l:=h.so
  have m:=h.pay.floor
  have x:=h.q.ha
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,P⟩|⟨B,P⟩|⟨B,P,t⟩|⟨B,P,t⟩|⟨B,P⟩
  ·rcases hf with E|E
   ·rcases ulh (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega) with ⟨F,W⟩|⟨F,W,j⟩
    ·linarith only[ζ,lev,M,Q,C,J,S,h.q.hK,d,f,D,A,m,uv,av,cm,hg,P,E,W]
    ·linarith only[ζ,lev,M,Q,C,J,S,d,l,f,D,A,uv,cm,hg,P,E,F,j]
   ·rcases ulh (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega) with ⟨F,W⟩|⟨F,W,j⟩
    ·linarith only[ζ,lev,M,Q,C,J,g,x,d,l,f,D,A,av,cm,hg,B,P,E,W]
    ·linarith only[ζ,lev,M,Q,C,J,g,x,d,l,f,D,A,av,cm,hg,B,P,E,j]
  ·rcases hf with E|E
   ·rcases h.far1 hg more B with F|F
    ·obtain ⟨R,U,y⟩:=uet (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega)
     linarith only[ζ,lev,M,C,J,S,d,l,f,D,A,uv,cm,hg,B,P,E,F,y]
    ·rcases h.bucket hg with R|⟨R,U⟩|⟨R,U⟩|⟨R,U⟩
     ·linarith only[lev,F,R]
     ·obtain ⟨n,o,V⟩:=uet (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega)
      linarith only[ζ,lev,M,Q,C,J,S,d,l,f,D,A,uv,B,P,E,F,U,V]
     ·obtain ⟨n,o,V⟩:=uet (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega)
      linarith only[ζ,lev,M,Q,C,J,S,d,l,f,D,A,uv,B,P,E,R,U,V]
     ·obtain ⟨n,o,V⟩:=uet (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega)
      linarith only[ζ,lev,M,Q,C,J,S,d,l,f,D,A,uv,B,P,E,R,U,V]
   ·rcases h.far1 hg more B with F|F
    ·obtain ⟨R,U,y⟩:=uet (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega)
     linarith only[ζ,lev,M,C,J,g,x,d,l,f,D,A,av,cm,hg,B,P,E,F,y]
    ·rcases h.bucket hg with R|⟨R,U⟩|⟨R,U⟩|⟨R,U⟩
     ·linarith only[lev,F,R]
     ·obtain ⟨n,o,V⟩:=uet (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega)
      linarith only[ζ,lev,M,Q,C,J,g,x,d,l,f,D,A,av,B,P,E,F,U,V]
     ·obtain ⟨n,o,V⟩:=uet (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega)
      linarith only[ζ,lev,M,Q,C,J,g,x,d,l,f,D,A,av,B,P,E,R,U,V]
     ·obtain ⟨n,o,V⟩:=uet (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega)
      linarith only[ζ,lev,M,Q,C,J,g,x,d,l,f,D,A,av,B,P,E,R,U,V]
  ·rcases id hp with E|⟨E,s⟩|E
   ·linarith only[lev,B,E]
   ·rcases umh (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega) with ⟨F,W,j⟩|⟨F,W⟩
    ·linarith only[ζ,lev,Q,J,d,l,f,D,ut,uv,cm,ie,ef,gr,her,B,t,s,j]
    ·linarith only[lev,E,F]
   ·rcases umh (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega) with ⟨F,W,j⟩|⟨F,W⟩
    ·linarith only[lev,E,F]
    ·linarith only[ζ,lev,M,Q,C,J,S,d,f,A,m,uv,av,cm,gr,her,hw,t,E,W]
  ·obtain ⟨E,s⟩:=uqh (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega)
   linarith only[ζ,lev,M,Q,C,J,S,d,f,A,m,uv,av,cm,gr,her,hw,B,t,s]
  ·obtain ⟨E,s⟩:=uqi (ucN mix hp) B (by clear A C D J M Q S d f g l m x ζ;omega)
   linarith only[ζ,lev,M,Q,C,J,S,d,f,A,m,uv,av,cm,gr,her,hw,B,P,s]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  have up67:0≤0*(k+i)+500000*G:=by exact Int.not_lt.mp fun ζ=>f4 k3 0 ζ hg lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hi
  have E:=h.q.he.2
  have S:=h.q.hc
  have U:=h.b0
  have V:=h.so
  have W:=h.cz
  have n:=h.q.ha
  have o:=h.q.hv.1
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain j|j:=h.step hg
  ·specialize eqn2 j
   simp only[ubq,auxSpec] at eqn2
   specialize eqn j
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases u1e eqn eqn2 um67 ur67 (by clear A B D E S U V W n o ζ;omega) with ⟨⟨A1,d⟩,eqn2⟩|⟨⟨A1,d,f,x⟩,eqn2⟩|⟨⟨A1,d,f,x⟩,eqn2⟩|⟨⟨A1,d,f⟩,eqn2⟩
   ·obtain P|P:=nu2
    ·rcases nu with F|F
     ·obtain ⟨C,m⟩:=eqn2
      linarith only[ζ,lev,S,E,D,o,n,U,V,W,B,A,av,hg,hk,hL,hX,d,P,C,m]
     ·obtain ⟨C,m⟩:=eqn2
      linarith only[ζ,lev,S,E,D,U,V,W,B,A,un,uv,hg,hk,hL,hX,A1,d,F,m]
    ·rcases uca nuq2 with F|⟨F,l⟩
     ·rcases nu with C|C
      ·obtain ⟨J,Q⟩:=eqn2
       linarith only[ζ,lev,S,E,D,U,V,W,B,A,un,uv,hg,hk,hL,hX,d,P,J,Q]
      ·obtain ⟨J,Q⟩:=eqn2
       linarith only[ζ,lev,S,E,D,h.q.hv.2,U,V,W,B,A,uv,hg,hk,hL,hX,d,P,J,Q]
     ·rcases nu with C|C
      ·obtain ⟨J,Q⟩:=eqn2
       linarith only[lev,hg,l,J]
      ·obtain ⟨J,Q⟩:=eqn2
       linarith only[lev,hg,l,J]
   ·obtain P|P:=nu2
    ·rcases nu with F|F
     ·obtain ⟨C,m,s,A2⟩:=eqn2
      linarith only[ζ,lev,S,E,D,o,n,U,V,W,B,A,av,hg,hk,d,f,x,P,C,A2]
     ·obtain ⟨C,m,s,A2⟩:=eqn2
      linarith only[ζ,lev,S,E,D,U,V,W,B,A,un,uv,hg,hk,A1,d,f,x,F,A2]
    ·rcases uca nuq2 with F|⟨F,l⟩
     ·rcases nu with C|C
      ·obtain ⟨J,Q,A0,g⟩:=eqn2
       linarith only[ζ,lev,S,E,D,U,V,W,B,A,un,uv,hg,hk,d,f,x,P,J,g]
      ·obtain ⟨J,Q,A0,g⟩:=eqn2
       linarith only[ζ,lev,S,E,D,h.q.hv.2,U,V,W,B,A,uv,hg,hk,d,f,x,P,J,g]
     ·rcases nu with C|C
      ·obtain ⟨J,Q,A0,g⟩:=eqn2
       linarith only[lev,hg,l,J]
      ·obtain ⟨J,Q,A0,g⟩:=eqn2
       linarith only[lev,hg,l,J]
   ·obtain P|P:=nu2
    ·rcases nu with F|F
     ·obtain ⟨C,m,s,A2⟩:=eqn2
      linarith only[ζ,lev,S,E,D,o,n,U,V,W,B,A,av,hg,hk,d,f,x,P,C,A2]
     ·rcases uca nuq2 with C|⟨C,m⟩
      ·obtain ⟨J,Q,A0,g⟩:=eqn2
       linarith only[ζ,lev,S,E,D,o,n,U,V,W,B,A,av,hk,j,d,f,x,P,C,g]
      ·obtain ⟨J,Q,A0,g⟩:=eqn2
       linarith only[lev,hg,m,J]
    ·rcases uca nuq2 with F|⟨F,l⟩
     ·rcases nu with C|C
      ·obtain ⟨J,Q,A0,g⟩:=eqn2
       linarith only[ζ,lev,S,E,D,o,n,U,V,W,B,A,av,hg,hk,A1,d,f,x,C,g]
      ·obtain ⟨J,Q,A0,g⟩:=eqn2
       linarith only[ζ,lev,S,E,D,h.q.hv.2,U,V,W,B,A,uv,hk,j,d,f,x,P,F,g]
     ·rcases nu with C|C
      ·obtain ⟨J,Q,A0,g⟩:=eqn2
       linarith only[lev,hg,l,J]
      ·obtain ⟨J,Q,A0,g⟩:=eqn2
       linarith only[lev,hg,l,J]
   ·obtain P|P:=nu2
    ·rcases nu with F|F
     ·obtain ⟨C,m,s⟩:=eqn2
      linarith only[ζ,lev,S,D,n,U,V,W,B,A,un,av,ue,hg,hk,rv,lmu2,xmu2,f,P,s]
     ·obtain ⟨C,m,s⟩:=eqn2
      linarith only[ζ,lev,S,D,n,U,V,W,B,A,un,av,ue,hg,hk,rv,lmu2,xmu2,f,P,s]
    ·rcases nu with F|F
     ·obtain ⟨C,m,s⟩:=eqn2
      linarith only[ζ,lev,S,D,n,U,V,W,B,A,un,av,ue,hg,hk,rv,lmu,xmu,f,F,s]
     ·obtain ⟨C,m,s⟩:=eqn2
      linarith only[ζ,lev,S,D,U,V,W,B,A,un,ue,ie,hk,rv,j,A1,d,f,s]
  ·have y2:=rest2 (by clear * - j lev;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear * - j lev;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain P|P:=nu2;rcases nu with F|F;linarith only[ζ,lev,E,D,o,n,U,V,W,B,A,av,cm,hs,hL,lmu2,xmu2,j,y2,y,P,F];linarith only[ζ,lev,E,D,o,n,U,V,W,B,A,av,cm,hk,lmu2,xmu2,xmu,j,y2,y,P,F];rcases uca nuq2 with F|⟨F,l⟩;rcases nu with C|C;linarith only[ζ,lev,E,D,n,U,V,W,B,A,un,av,cm,hk,lmu,xmu,j,y2,y,P,F,C];linarith only[ζ,lev,E,D,U,V,W,B,A,un,uv,cm,hk,lmu2,xmu2,j,y2,y,P,F,C];rcases nu with C|C;linarith only[ζ,lev,E,D,o,U,V,W,B,A,un,av,ue,cm,hk,lmu,xmu,j,y2,y,l,C];rcases h.bucket hg with J|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩;linarith only[lev,j,J];linarith only[ζ,lev,D,U,V,W,B,A,ut,ue,ie,hk,rv,xmu2,j,y2,y,F,l,C,Q];linarith only[ζ,lev,D,U,V,W,B,A,ut,ue,ie,hk,rv,xmu2,y2,y,F,l,C,J,Q];linarith only[ζ,lev,D,U,V,W,B,A,ut,ue,cm,ie,hk,rv,xmu2,y2,y,F,l,C,Q]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  have up67:0≤0*(k+i)+500000*G:=by exact Int.not_lt.mp fun ζ=>f4 k3 0 ζ high.hi lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=high.eq
  have C:=h.q.hc
  have D:=h.q.hX
  have P:=h.q.hi
  have Q:=h.pay.pole.1
  have R:=h.q.hv.1
  have S:=h.b0
  have V:=high.w2
  have d:=h.cz
  have g:=h.q.hL
  have m:=h.pay.pos
  have n:=h.q.he.1
  have t:=h.q.he.2
  have x:=h.pay.floor
  have A3:=h.q.ha
  have A6:=h.so
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,A5⟩|⟨F,A5⟩|⟨F,A5⟩
  ·have extra:=mainY F
   simp only[Main,ubq,auxSpec] at extra
   specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,J,l,B0⟩|⟨B,J,l⟩|⟨B,J,l⟩|⟨B,J⟩|⟨B,J,l,B0⟩|⟨B,J,l⟩|⟨B,J,l,_⟩|⟨B,J⟩
   ·linarith only[lev,R,h.q.hv.2,A3,S,A6,hg,hw,A,B]
   ·linarith only[lev,R,h.q.hv.2,A3,S,A6,hg,hw,A,B]
   ·obtain ⟨E,W,j⟩:=uqj (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
    linarith only[ζ,lev,C,D,R,S,A6,d,m,Q,av,hg,ie,la,hw,A,B,J,l,j]
   ·obtain ⟨E,W⟩:=uqk (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
    linarith only[ζ,lev,C,g,D,n,P,R,S,A6,d,m,Q,av,hg,la,A,B,J,W]
   ·obtain ⟨E,W,j,U⟩:=uql (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
    linarith only[ζ,lev,C,n,P,R,S,A6,d,m,Q,av,hg,la,A,B,J,l,B0,U]
   ·obtain ⟨E,W,j⟩:=uqm (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
    obtain f|f:=step53 r 1433;linarith only[ζ,lev,C,g,R,S,d,m,Q,un,av,hg,ie,la,A,B,J,l,j,f];rcases h.uCases with s|⟨s,A0,A1,B1,B2⟩;rcases h.vCases with o|⟨o,B3,B7,B8,B4,B9⟩;linarith only[ζ,C,A3,A6,high.hi,g,P,S,d,m,Q,la,A,B,J,l,j,f,s,o];linarith only[ζ,P,A6,d,m,Q,high.hi,V,C,g,t,S,A,B,J,l,j,s,o,B3];linarith only[ζ,C,g,t,m,high.hw,A,P,S,A6,d,um,uv,hg,B,J,l,j,A0,A1]
   ·rcases h.ubv high with ⟨E,W⟩|⟨E,W,j,U⟩|⟨E,W,j,U⟩|⟨E,W,j,U,A7⟩|⟨E,W,j,U,A7⟩
    ·rcases h.cash67 with f|⟨f,M⟩
     ·linarith only[E,f]
     ·obtain ⟨s,A0,A1,_⟩:=uiO (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
      rcases h.vCases with o|⟨o,B3,B7,B8,B4,B9⟩;obtain A8|A8:=h.byR74 682;obtain A4|A4:=h.byT74 686;linarith only[ζ,lev,C,D,t,R,A3,S,d,av,hg,lm,V,B,J,l,M,A1,A8,A4];linarith only[ζ,n,P,d,x,A,V,D,S,av,lm,F,l,A1,o,A4,cm,M,s,A0];rcases h.uCases with A4|⟨A4,C0,B5,C1,C2⟩;linarith only[ζ,C,D,n,A3,V,P,S,d,x,lm,A,F,B,J,l,M,A1,A8,A4];obtain A9|A9:=h.byR74 683;linarith only[ζ,lev,C,D,S,d,x,um,ie,lm,A,F,B,J,l,M,A1,o,B5,A9];linarith only[ζ,S,d,x,D,n,P,A,F,B,J,l,M,A1,o,A9,av,cm,lm,B5];linarith only[E,B4]
    ·obtain ⟨f,M,A2,_⟩:=uiO (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
     rcases h.vCases with s|⟨s,A0,A1,B1,B2,B6⟩;obtain o|o:=h.byR74 682;linarith only[ζ,lev,C,D,R,A3,S,d,ut,A,V,F,B,J,l,E,j,U,A2,o];linarith only[ζ,C,D,R,A3,V,high.w5,P,S,d,ut,A,F,B,J,l,E,U,A2,o];linarith only[ζ,lev,C,D,t,P,S,d,Q,A,V,F,B,J,l,U,A2,s,A0,B6]
    ·obtain ⟨f,M,A2,_⟩:=uiO (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
     rcases h.vCases with s|⟨s,A0,A1,B1,B2,B6⟩;obtain o|o:=step53 r 1365;linarith only[lev,t,A3,hg,lm,W,s,o];linarith only[ζ,C,D,t,A3,P,S,d,ut,lm,A,F,B,J,l,E,U,A2,s,o];linarith only[t,P,V,j,s,A0]
    ·obtain ⟨f,M,A2,_⟩:=uiO (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
     linarith only[ζ,lev,C,D,n,R,S,d,ut,ie,lm,A,F,B,J,l,E,W,U,A2]
    ·obtain ⟨f,M,A2,_⟩:=uiO (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
     linarith only[ζ,lev,C,D,n,R,S,d,ut,ie,lm,A,F,B,J,l,E,W,U,A2]
   ·rcases se F B with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨E,W⟩|⟨E,W,j,U⟩|⟨E,W,j,U⟩|⟨E,W,j,U,A7⟩|⟨E,W,j,U,A7⟩
     ·rcases h.cash67 with f|⟨f,M⟩
      ·linarith only[E,f]
      ·obtain ⟨s,A0⟩:=ued (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
       linarith only[ζ,lev,C,g,D,P,S,d,x,uv,av,ie,lm,A,V,F,B,y7,M,A0]
     ·obtain ⟨f,M⟩:=ued (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
      linarith only[ζ,lev,C,g,D,P,S,d,ut,av,lm,A,V,F,B,y7,E,j,U,M]
     ·obtain ⟨f,M⟩:=ued (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
      linarith only[ζ,lev,C,g,D,t,P,S,d,ut,lm,A,V,high.w5,F,B,y7,E,U,M]
     ·obtain ⟨f,M⟩:=ued (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
      linarith only[ζ,lev,C,g,D,n,R,S,d,ut,ie,lm,A,F,B,y7,E,W,U,M]
     ·obtain ⟨f,M⟩:=ued (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
      linarith only[ζ,lev,C,g,D,n,R,S,d,ut,ie,lm,A,F,B,y7,E,W,U,M]
    ·rcases h.ubv high with ⟨E,W⟩|⟨E,W,j,U⟩|⟨E,W,j,U⟩|⟨E,W,j,U,A7⟩|⟨E,W,j,U,A7⟩
     ·rcases h.cash67 with f|⟨f,M⟩
      ·linarith only[E,f]
      ·obtain ⟨s,A0⟩:=ued (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
       linarith only[ζ,lev,C,g,D,P,S,d,x,uv,av,ie,lm,A,V,F,J,ge8,M,A0]
     ·obtain ⟨f,M⟩:=ued (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
      linarith only[ζ,lev,C,g,D,P,S,d,ut,av,lm,A,V,F,J,ge8,E,j,U,M]
     ·obtain ⟨f,M⟩:=ued (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
      linarith only[ζ,lev,C,g,D,t,P,S,d,ut,lm,A,V,high.w5,F,J,ge8,E,U,M]
     ·obtain ⟨f,M⟩:=ued (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
      linarith only[ζ,lev,C,g,D,n,R,S,d,ut,ie,lm,A,F,J,ge8,E,W,U,M]
     ·obtain ⟨f,M⟩:=ued (extra) B (by clear A C D P Q R S V d g m n t x A3 A6 ζ;omega)
      linarith only[ζ,lev,C,g,D,n,R,S,d,ut,ie,lm,A,F,J,ge8,E,W,U,M]
  ·have y:=rest (by clear * - F lev;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F lev;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,lev,g,D,P,S,A6,d,m,Q,av,ie,lm,la,A,V,F,A5,y,y2]
  ·have y:=rest (by clear * - F lev;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F lev;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,lev,g,D,P,S,A6,d,m,Q,av,ie,lm,la,A,V,F,A5,y,y2]
  ·have y:=rest (by clear * - F lev;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F lev;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,lev,g,D,P,S,A6,d,m,Q,av,ie,lm,la,A,V,F,A5,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
