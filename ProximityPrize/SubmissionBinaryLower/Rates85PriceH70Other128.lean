import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem uCBM:MixRules62 .skip 128 ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j3:=h.q.hc
  have j4:=h.cz
  have j5:=h.bi
  have j6:=h.q.hv.1
  have j7:=h.q.hv.2
  have j8:=h.q.hL
  have j9:=h.q.hX
  have k0:=h.q.hr
  have k1:=h.q.he.1
  have k2:=h.pay.pos
  have k3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨I,U,b2,b8⟩|⟨I,U⟩|⟨I,U⟩|⟨I,U⟩|⟨I,U⟩
  ·rcases h.ucJ with ⟨D,V⟩|⟨D,V⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩;obtain F|F:=h.byT74 0;linarith only[j3,j6,j7,j5,j4,k2,uk,ez,ezr,I,U,b2,b8,D,F];linarith only[j3,j6,j7,j5,h.so,j4,k2,un,ez,ezr,I,U,b2,b8,F];obtain F|F:=step53 k (-1);linarith only[j3,j6,j7,k0,h.so,j4,k2,ut,ez,I,U,b2,b8,D,F];obtain J|J:=step53 r 0;linarith only[j3,h.q.hi,j5,j4,k2,k3,re,un,ezr,I,U,b2,b8,F,J];linarith only[j3,h.q.he.2,j6,j5,j4,k2,ut,ez,erz,I,U,b2,b8,D,J];linarith only[j3,h.q.he.2,j6,j5,j4,k2,ut,ez,erz,I,U,b2,b8,D,V,o];linarith only[j3,h.q.he.2,j6,j5,j4,k2,ut,ez,erz,I,U,b2,b8,D,V,o];linarith only[j3,h.q.he.2,j6,j5,j4,k2,ut,ez,erz,I,U,b2,b8,D,V,o];linarith only[j3,j6,j5,j4,k2,ut,ez,erz,I,U,b2,b8,D,V,o,a1];linarith only[j3,j6,j5,h.so,j4,k2,ut,ez,I,U,b2,b8,D,V,o,a1]
  ·rcases h.fix with D|⟨D,V,o⟩;rcases h.noGPay with F|⟨F,N⟩|F;linarith only[k1,j6,j7,h.b0,h.so,az,hz.hw,I,F];linarith only[D,F];rcases h.ucJ with ⟨J,O⟩|⟨J,O⟩|⟨J,O,a0,a7⟩|⟨J,O,a0,a7⟩|⟨J,O,a0,a7⟩|⟨J,O,a0,a7⟩|⟨J,O,a0,a7⟩;linarith only[D,J];linarith only[j3,j8,j9,j6,j7,k0,j5,j4,h.limit,ut,ez,I,U,D,F,O];rcases h.ucM with K|K|K|K|⟨K,s⟩|K|K|K;linarith only[D,K];linarith only[O,K];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,ut,erz,I,U,D,a7,K];linarith only[j3,j8,j9,k1,j6,j7,j5,j4,h.limit,h.pay.floor,ut,erz,I,U,D,K];linarith only[j3,j8,j9,j6,j7,k0,j5,j4,h.limit,re,ut,erz,I,U,D,K];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,ut,erz,I,U,D,a0,K];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,h.limit,ut,erz,I,U,D,K];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,h.limit,ut,erz,I,U,D,K];rcases h.ucM with K|K|K|K|⟨K,s⟩|K|K|K;linarith only[D,K];linarith only[O,K];linarith only[j3,j8,j9,j6,j7,k0,j5,j4,k3,un,ezr,erz,I,U,a7,K];linarith only[j3,j8,j9,k1,j6,j5,j4,h.limit,ut,ez,erz,I,U,D,a7,K];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,h.limit,ut,erz,I,U,D,s];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,ut,erz,I,U,D,a7,K];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,h.limit,ut,erz,I,U,D,K];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,h.limit,ut,erz,I,U,D,K];linarith only[j3,j8,j9,j6,j7,j5,j4,ut,ez,ezr,hz.hw,I,U,D,a0,a7];rcases h.ufO J O with ⟨K,alignedPay⟩|⟨⟨K,s⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with W|W;linarith only[j3,j8,j9,j6,j7,k0,j5,j4,k3,un,ezr,I,U,a7,K,W];linarith only[j3,j8,j9,k1,j6,j5,j4,h.limit,ut,ez,erz,I,U,D,a7,W];rcases alignedPay with W|⟨W,b3⟩;linarith only[j3,j8,j9,j7,k0,j5,j4,k3,ut,ez,ezr,I,U,a7,K,W];linarith only[j3,j8,j9,j6,j7,k0,j5,j4,h.limit,ut,ez,erz,I,U,D,W];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,ut,erz,I,U,D,a7,K];rcases alignedPay with W|W;linarith only[j3,j8,j9,j7,k0,j5,j4,k3,ut,ez,ezr,I,U,a7,K,W];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,h.limit,ut,erz,I,U,D,W];rcases alignedPay with W|W;linarith only[j3,j8,j9,j7,k0,j5,j4,k3,ut,ez,ezr,I,U,a7,K,W];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,h.limit,ut,erz,I,U,D,W];rcases h.ufO J O with ⟨K,alignedPay⟩|⟨⟨K,s⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with W|W;linarith only[j3,j8,j9,k1,k0,j5,j4,k3,un,ez,ezr,I,U,a7,K,W];linarith only[j3,j8,j9,k1,j6,j5,j4,h.limit,ut,ez,erz,I,U,D,a7,W];rcases alignedPay with W|⟨W,b3⟩;linarith only[j3,j8,j9,j7,k0,j5,j4,k3,ut,ez,ezr,I,U,a7,s,W];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,h.limit,ut,erz,I,U,D,b3];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,ut,erz,I,U,D,a7,K];rcases alignedPay with W|W;linarith only[j3,j8,j9,j7,k0,j5,j4,k3,ut,ez,ezr,I,U,a7,K,W];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,h.limit,ut,erz,I,U,D,W];rcases alignedPay with W|W;linarith only[j3,j8,j9,j7,k0,j5,j4,k3,ut,ez,ezr,I,U,a7,K,W];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,h.limit,ut,erz,I,U,D,W];rcases h.cash67 with F|⟨F,N⟩;linarith only[D,F];linarith only[j3,j8,j9,k1,j6,j7,k0,j5,j4,h.pay.floor,av,ezr,erz,I,U,N]
  ·rcases h.noGPay with D|⟨D,V⟩|D;linarith only[k1,j6,j7,h.b0,h.so,az,hz.hw,I,D];rcases h.cash67 with F|⟨F,N⟩;linarith only[D,F];linarith only[j3,j8,j9,j6,j7,k0,j5,j4,h.pay.floor,av,ez,ezr,hz.hw,I,U,N];rcases h.ucJ with ⟨F,N⟩|⟨F,N⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩;linarith only[j3,j8,j9,j6,j7,j5,j4,un,ez,ezr,az,hz.hw,I,U,D,N];linarith only[j3,j8,j9,j6,j7,k0,j5,j4,h.limit,ut,ez,I,U,D,F,N];linarith only[j3,j8,j9,k1,j6,j7,j5,j4,h.limit,ut,erz,I,U,D,F,j];linarith only[j3,j8,j9,j6,j7,k0,j5,j4,h.limit,ut,ez,erz,I,U,F,j];linarith only[j3,j8,j9,j6,j7,j5,j4,ut,ez,ezr,hz.hw,I,U,F,l,j];linarith only[j3,j8,j9,j6,j7,k0,j5,j4,h.limit,ut,ez,I,U,D,F,j];linarith only[j3,j8,j9,j6,j7,k0,j5,j4,h.limit,ut,ez,I,U,D,F,j]
  ·rcases h.noGPay with D|⟨D,V⟩|D;linarith only[k1,j6,j7,h.b0,h.so,az,hz.hw,I,D];linarith only[j3,j8,j9,j6,j7,j5,j4,h.pay.floor,un,ez,ezr,az,hz.hw,I,U,V];linarith only[j3,j8,j9,j6,j7,j5,j4,k3,ut,ez,ezr,az,hz.hw,I,U,D]
  ·linarith only[j3,j8,j9,j7,j5,j4,k2,ut,uv,uk,ez,kz,kwz,I,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j3:=h.q.hL
  have j4:=h.q.hX
  have j5:=h.q.he.2
  have j8:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨I,U⟩|⟨I,U⟩|⟨I,U,b2⟩|⟨I,U,b2⟩|⟨I,U⟩;rcases hf with D|D;linarith only[j3,j4,j5,h.q.hv.1,h.bi,h.cz,j8,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,ie,U,D];linarith only[j3,j4,j5,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,j8,h.pay.pole.1,av,cm,hg,ie,I,U,D];rcases hf with D|D;linarith only[j3,j4,j5,h.q.hv.1,h.bi,h.so,h.cz,j8,um,ut,cm,hg,ie,I,U,D];linarith only[j3,j4,j5,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,j8,h.pay.pole.1,av,cm,hg,ie,I,U,D];linarith only[j3,j4,j5,h.q.hv.2,h.bi,h.so,h.cz,j8,ut,uv,cm,ef,gr,her,I,b2];linarith only[j3,j4,j5,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,I,b2];linarith only[j3,j4,j5,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,I,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j3:=h.bi
  have j4:=h.cz
  have j5:=h.pay.pos
  have j6:=h.q.hc
  have j7:=h.q.he.2
  have j8:=h.so
  have j9:=h.q.hv.1
  have k0:=h.q.hv.2
  have k1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain S|S:=h.step hg
  ·specialize eqn S
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Q,B⟩|⟨Q,B,a2,b1⟩|⟨Q,B,a2,b1⟩|⟨Q,B,a2⟩
   ·rcases nu with D|D;linarith only[j6,j7,j9,h.q.ha,j3,j8,j4,j5,k1,av,hg,ie,hk,hL,hX,Q,B,D];linarith only[j6,j7,j9,j3,j8,j4,j5,um,ut,hg,ie,hk,hL,hX,Q,B,D]
   ·rcases nu with D|D;linarith only[j6,j7,j9,h.q.ha,j3,j8,j4,j5,k1,av,hg,ie,hk,Q,B,a2,b1,D];linarith only[j6,j7,j9,j3,j8,j4,j5,um,ut,hg,ie,hk,Q,B,a2,b1,D]
   ·rcases nu with D|D;linarith only[j6,j7,j9,h.q.ha,j3,j8,j4,j5,k1,av,hg,ie,hk,Q,B,a2,b1,D];linarith only[j6,j7,j9,j3,j8,j4,j5,um,ut,hg,ie,hk,Q,B,a2,b1,D]
   ·rcases h.vCases with D|⟨D,V,o,a1,b6,h1⟩
    ·rcases h.cash67 with F|⟨F,N⟩;obtain J|J:=step53 w 1;obtain K|K:=step53 k (-1);linarith only[j9,h.q.hs,re,ie,hk,J,K];linarith only[j6,j3,j8,j4,j5,re,ut,hk,S,Q,B,a2,D,F,J,K];linarith only[j6,j7,j9,k0,j3,j8,j4,j5,ut,hk,S,Q,B,a2,F,J];rcases h.uCases with J|⟨J,O,a0,a7,c6⟩;linarith only[j6,k0,j3,j8,j4,j5,re,ie,hk,S,Q,B,a2,D,F,J];obtain K|K:=step53 T 7;obtain W|W:=h.byT74 1;linarith only[j6,j7,k0,j3,j4,j5,uk,hk,S,Q,B,a2,D,N,J,a0,W];linarith only[J,K,W];obtain W|W:=h.byT74 1;linarith only[um,K,W];linarith only[j6,j7,k0,j3,j4,j5,uk,ue,hk,S,Q,B,a2,D,J,W]
    ·have vr:=hv D
     linarith only[j6,j7,k0,j3,j8,j4,j5,k1,hs,S,Q,B,a2,D,h1,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[j7,j9,k0,h.q.ha,j3,j8,j4,j5,k1,av,cm,hk,hL,lmu,xmu,S,y,D];linarith only[j7,k0,j3,j8,j4,j5,re,ut,uv,uk,cm,hk,lmu,xmu,S,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j3:=h.cz
  have j4:=h.bi
  have j5:=h.q.hv.1
  have j6:=h.q.he.2
  have j7:=h.q.hL
  have j8:=h.q.hv.2
  have j9:=h.q.hX
  have k0:=h.q.hc
  have k1:=h.pay.pos
  have k2:=h.so
  have k3:=h.pay.pole.1
  have k4:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with S|⟨S,a6⟩|⟨S,a6⟩|⟨S,a6⟩
  ·have extra:=mainY S
   simp only[Main,ubq,skipSpec] at extra
   specialize one S
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨Q,B,a2,b1⟩|⟨Q,B,a2⟩|⟨Q,B,a2⟩|⟨Q,B⟩|⟨Q,B,a2,b1⟩|⟨Q,B,a2⟩|⟨Q,B,a2,_⟩|⟨Q,B⟩
   ·linarith only[j5,j8,k4,h.b0,k2,hg,hw,high.eq,Q]
   ·linarith only[j5,j8,k4,h.b0,k2,hg,hw,high.eq,Q]
   ·linarith only[k0,j9,j6,j5,k2,j3,k1,ut,av,hg,ie,la,hw,high.eq,Q,B,a2]
   ·linarith only[k0,j7,j9,j6,j5,j4,j3,k1,k3,ut,av,hg,ie,la,high.eq,Q,B]
   ·linarith only[k0,j6,j5,j4,j3,k1,k3,ut,av,hg,ie,la,high.eq,Q,B,a2,b1]
   ·obtain D|D:=step53 r 89;linarith only[k0,j7,j6,j5,j3,k1,k3,un,av,hg,ie,la,high.eq,Q,B,a2,D];rcases h.uCases with F|⟨F,N,l,j,c4⟩;rcases h.vCases with J|⟨J,O,a0,a7,c6,d8⟩;rcases h.ueM high with ⟨K,s⟩|K|⟨K,s,a5,a8⟩|⟨K,s,a5,a8⟩;obtain W|W:=h.byR74 44;linarith only[j6,D,W];linarith only[k0,j7,j8,j4,k2,j3,k1,ie,S,Q,B,a2,F,J,K,W];obtain W|W:=h.byR74 44;linarith only[j6,D,W];linarith only[k0,j7,j4,k2,j3,k1,k3,ie,high.eq,S,Q,B,a2,F,J,K,W];obtain W|W:=ubS (ubj a) (by decide) 0;linarith only[ay,s,W];obtain a3|a3:=step53 r 90;linarith only[j5,j8,h.b0,k2,hg,high.eq,Q,s,a3];linarith only[k0,j7,j6,j8,j4,k2,j3,k1,k3,S,Q,B,a2,F,J,a3];linarith only[k0,j7,j6,j5,h.b0,k2,j3,k1,k3,h.pay.floor,hg,high.eq,Q,B,a2,F,a5];linarith only[k0,j7,j6,j8,j4,k2,j3,k1,k3,hg,high.eq,Q,B,a2,F,J,O];rcases h.cash67 with J|⟨J,O⟩;linarith only[N,J];obtain K|K:=step53 T 2;linarith only[k0,j7,j6,j5,j8,j4,k2,j3,um,hg,high.eq,Q,B,a2,l,O,K];linarith only[k0,j7,j6,j5,j8,j4,k2,j3,k1,um,hg,high.eq,Q,B,a2,l,K]
   ·clear * - Q extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se S Q with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,V⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1,b6⟩|⟨D,V,o,a1,b6⟩;rcases h.cash67 with F|⟨F,N⟩;linarith only[D,F];linarith only[k0,j7,j9,j6,j5,j4,j3,h.pay.floor,av,ie,lm,high.eq,high.w2,S,Q,y7,N];obtain F|F:=step53 p 1013;linarith only[k0,j7,j9,j5,j8,j4,j3,ut,high.eq,S,Q,y7,D,V,o,a1,F];linarith only[k0,j7,j9,j6,j5,j8,k4,j4,j3,ut,lm,high.w2,S,Q,y7,D,F];rcases h.vCases with F|⟨F,N,l,j,c4,e1⟩;linarith only[k0,j7,j9,j6,j4,j3,ut,lm,high.eq,high.w5,S,Q,y7,D,V,a1,F];linarith only[j6,h.q.hi,high.w2,o,F,N];linarith only[k0,j7,j9,j5,j8,j4,j3,ut,ie,lm,high.eq,S,Q,y7,D,V,a1];linarith only[k0,j7,j9,j5,j8,j4,j3,ut,ie,lm,high.eq,S,Q,y7,D,V,a1]
    ·rcases h.ubv high with ⟨D,V⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1,b6⟩|⟨D,V,o,a1,b6⟩;rcases h.cash67 with F|⟨F,N⟩;linarith only[D,F];linarith only[k0,j7,j9,j6,j5,j4,j3,h.pay.floor,av,ie,lm,high.eq,high.w2,S,B,ge8,N];linarith only[k0,j7,j9,j5,j8,k4,j4,j3,ut,high.eq,S,B,ge8,D,V,o,a1];linarith only[k0,j7,j9,j6,j4,j3,ut,ie,lm,high.eq,high.w2,high.w5,S,B,ge8,D,a1];linarith only[k0,j7,j9,j5,j8,j4,j3,ut,ie,lm,high.eq,S,B,ge8,D,V,a1];linarith only[k0,j7,j9,j5,j8,j4,j3,ut,ie,lm,high.eq,S,B,ge8,D,V,a1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 S with D|⟨D,V⟩|D;linarith only[j7,j9,j6,j5,j4,j3,k1,k3,ut,av,ie,la,high.eq,S,a6,y,D];linarith only[j9,j6,j5,j4,j3,k1,k3,ut,av,ie,la,high.eq,S,a6,y,D,V];rcases h.ubv high with ⟨F,N⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j,c4⟩|⟨F,N,l,j,c4⟩;linarith only[j7,j9,j6,j5,j4,j3,h.pay.floor,av,ie,lm,high.eq,high.w2,S,a6,y,D,N];linarith only[j7,j9,j5,j8,k4,j4,j3,ut,high.eq,S,a6,y,D,F,N,l,j];linarith only[j7,j9,j6,j4,j3,ut,ie,lm,high.eq,high.w2,high.w5,S,a6,y,D,F,j];linarith only[j7,j9,j5,j8,j4,j3,ut,ie,lm,high.eq,S,a6,y,D,F,N,j];linarith only[j7,j9,j5,j8,j4,j3,ut,ie,lm,high.eq,S,a6,y,D,F,N,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 S with D|⟨D,V,o⟩|D;linarith only[j7,j9,j6,j5,j4,j3,k1,k3,ut,av,ie,la,high.eq,S,a6,y,D];obtain F|F:=h.byR74 127;linarith only[j6,j5,j8,k4,lm,S,F];rcases h.uCases with J|⟨J,O,a0,a7,c6⟩;rcases h.vCases with K|⟨K,s,a5,a8,e7,d5⟩;rcases h.ubv high with ⟨W,b3⟩|⟨W,b3,c0,c3⟩|⟨W,b3,c0,c3⟩|⟨W,b3,c0,c3,e2⟩|⟨W,b3,c0,c3,e2⟩;linarith only[j8,j4,k2,j3,k1,ie,S,a6,y,D,V,o,F,J,K,W];linarith only[j8,j4,j3,k1,k3,high.eq,S,a6,y,D,V,o,F,J,K,b3,c0];linarith only[j6,j4,k2,j3,k1,k3,S,a6,y,D,V,o,F,J,K,b3];linarith only[j5,j8,k2,j3,k1,k3,ie,high.eq,S,a6,y,D,V,o,F,J,b3];linarith only[j5,j8,k2,j3,k1,k3,ie,high.eq,S,a6,y,D,V,o,F,J,b3];linarith only[j6,j8,j4,j3,k1,k3,high.eq,high.w2,S,a6,y,D,V,o,J,K,s];rcases h.cash67 with K|⟨K,s⟩;linarith only[O,K];obtain W|W:=step53 T 2;obtain a3|a3:=step53 r 257;linarith only[j5,j8,ie,lm,S,a0,a3];linarith only[j6,j5,j4,k2,j3,k1,um,high.eq,S,a6,y,D,V,o,s,W,a3];obtain a3|a3:=step53 r 257;linarith only[j5,j8,ie,lm,S,a0,a3];linarith only[j6,j5,j8,j4,k2,j3,k1,um,high.eq,S,a6,y,D,V,o,s,a3];linarith only[j7,j9,j6,j5,j4,j3,k3,h.pay.floor,av,ie,lm,high.eq,high.w2,S,a6,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j7,j9,j6,k4,j4,j3,k1,k3,av,cm,ie,lm,la,high.eq,high.w2,a6,y]

theorem uCBN:MixRules62 .aux 128 ⟨1597285302,994486403,-1592110262,514538408,784145191,-1298667599,-75606255,0,152005347,5000,29056903,65047813,-691298932,95941143,55231517,57940522,6300521⟩ 15990174:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j3:=h.q.hc
  have j4:=h.q.hL
  have j5:=h.bi
  have j6:=h.cz
  have j7:=h.q.hX
  have j8:=h.q.hv.1
  have j9:=h.q.hr
  have k0:=h.q.hv.2
  have k1:=h.pay.pole.1
  have k2:=h.q.he.1
  have k3:=h.so
  have k4:=h.pay.pos
  have k5:=h.q.hi
  have k6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨I,U,b2,b8⟩|⟨I,U⟩|⟨I,U⟩|⟨I,U⟩|⟨I,U⟩
  ·rcases uqn (mix) I (by decide) with ⟨D,V,o,a1⟩|⟨D,V,o,a1,b6⟩;linarith only[j3,j8,j5,k3,j6,k4,k1,un,ue,ezr,erz,I,U,b2,b8,a1];linarith only[j3,j8,j5,k3,k4,k1,un,ue,ezr,erz,I,U,b2,b8,a1,b6]
  ·rcases h.fix with D|⟨D,V,o⟩;rcases uhz (mix) I (by decide) with ⟨F,N⟩|⟨F,N,l⟩;rcases h.ucJ with ⟨J,O⟩|⟨J,O⟩|⟨J,O,a0,a7⟩|⟨J,O,a0,a7⟩|⟨J,O,a0,a7⟩|⟨J,O,a0,a7⟩|⟨J,O,a0,a7⟩;linarith only[D,J];linarith only[j3,j4,j7,j8,k0,j9,j5,j6,h.limit,ut,rb,ez,I,U,D,N,O];rcases h.ucM with K|K|K|K|⟨K,s⟩|K|K|K;linarith only[D,K];linarith only[O,K];linarith only[j3,j4,j7,j8,j5,j6,k1,un,ezr,erz,hz.hw,I,U,N,a0,a7,K];linarith only[j3,j4,j7,k2,j8,j9,j5,j6,h.limit,ut,ez,erz,I,U,D,N,K];linarith only[j3,j4,j7,j8,k0,j5,j6,h.limit,k1,un,ezr,erz,hz.hw,I,U,N,s];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,ut,erz,I,U,D,N,a0,K];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,D,N,K];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,D,N,K];rcases h.ucM with K|K|K|K|⟨K,s⟩|K|K|K;linarith only[D,K];linarith only[O,K];linarith only[j3,j4,j7,k5,j8,j9,j5,j6,k1,un,ezr,erz,I,U,N,a7,K];linarith only[j3,j4,j7,k2,j8,j9,j5,j6,h.limit,ut,ez,erz,I,U,D,N,K];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,D,N,s];linarith only[j3,j4,j7,j8,k0,j9,j5,j6,ut,ez,erz,I,U,D,N,a7,K];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,D,N,K];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,D,N,K];linarith only[j3,j4,j7,j8,k0,j9,j5,j6,ut,ez,erz,I,U,D,N,a0,a7];rcases h.noGPay with K|⟨K,s⟩|K;linarith only[k2,j8,k0,h.b0,k3,az,hz.hw,I,K];linarith only[D,K];rcases h.ufO J O with ⟨W,alignedPay⟩|⟨⟨W,b3⟩,alignedPay⟩|⟨W,alignedPay⟩|⟨W,alignedPay⟩|⟨W,alignedPay⟩;rcases alignedPay with a3|a3;linarith only[j3,j4,j7,k2,j9,j5,j6,ut,ezr,erz,I,U,D,N,a7,W,a3];linarith only[j3,j4,j7,k2,j8,j9,j5,j6,h.limit,ut,ez,erz,I,U,D,N,a3];rcases alignedPay with a3|⟨a3,c1⟩;linarith only[j3,j4,j7,j9,j5,j6,k1,re,un,ezr,erz,I,U,N,a7,b3,a3];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,D,N,c1];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,ut,erz,I,U,D,N,a7,W];rcases alignedPay with a3|a3;linarith only[j3,j4,j7,j9,j5,j6,k1,re,un,ezr,erz,I,U,N,a7,W,a3];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,D,N,a3];rcases alignedPay with a3|a3;linarith only[j3,j4,j7,j9,j5,j6,k1,re,un,ezr,erz,I,U,N,a7,W,a3];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,D,N,a3];rcases h.ufO J O with ⟨K,alignedPay⟩|⟨⟨K,s⟩,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩|⟨K,alignedPay⟩;rcases alignedPay with W|W;linarith only[j3,j4,j7,j9,j5,j6,re,ut,ezr,erz,I,U,D,N,a7,K,W];linarith only[j3,j4,j7,k2,j8,j9,j5,j6,h.limit,ut,ez,erz,I,U,D,N,W];rcases alignedPay with W|⟨W,b3⟩;linarith only[j3,j4,j7,j9,j5,j6,k1,re,un,ezr,erz,I,U,N,a7,s,W];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,D,N,b3];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,ut,erz,I,U,D,N,a7,K];rcases alignedPay with W|W;linarith only[j3,j4,j7,j9,j5,j6,k1,re,un,ezr,erz,I,U,N,a7,K,W];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,D,N,W];rcases alignedPay with W|W;linarith only[j3,j4,j7,j9,j5,j6,k1,re,un,ezr,erz,I,U,N,a7,K,W];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,D,N,W];linarith only[j3,j4,j7,j8,k0,j9,j5,ut,rb,ez,erz,I,U,D,N,l];rcases h.cash67 with F|⟨F,N⟩;linarith only[D,F];rcases uhz (mix) I (by decide) with ⟨J,O⟩|⟨J,O,a0⟩;linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.pay.floor,av,ezr,erz,I,U,N,O];linarith only[j3,j4,j7,k2,j8,k0,j9,j5,h.pay.floor,av,ezr,erz,I,U,N,O,a0]
  ·rcases h.noGPay with D|⟨D,V⟩|D
   ·linarith only[k2,j8,k0,h.b0,k3,az,hz.hw,I,D]
   ·rcases h.cash67 with F|⟨F,N⟩
    ·linarith only[D,F]
    ·obtain ⟨J,O⟩:=ugc (mix) I (by decide)
     linarith only[j3,j4,j7,k2,j8,j9,h.q.ha,j5,j6,h.pay.floor,ez,ezr,erz,I,U,N,O]
   ·rcases h.ucJ with ⟨F,N⟩|⟨F,N⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩
    ·rcases h.cash67 with J|⟨J,O⟩
     ·linarith only[F,J]
     ·obtain ⟨K,s⟩:=ugc (mix) I (by decide)
      linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,av,ezr,erz,I,U,D,O,s]
    ·obtain ⟨J,O⟩:=ugc (mix) I (by decide)
     linarith only[j3,j4,j7,j8,k0,j5,j6,h.limit,k1,un,ez,ezr,I,U,D,N,O]
    ·obtain ⟨J,O⟩:=ugc (mix) I (by decide)
     linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,F,j,O]
    ·obtain ⟨J,O⟩:=ugc (mix) I (by decide)
     linarith only[j3,j4,j7,j8,k0,j5,j6,h.limit,k1,un,ez,ezr,erz,I,U,j,O]
    ·obtain ⟨J,O⟩:=ugc (mix) I (by decide)
     linarith only[j3,j4,j7,j8,k0,j9,j5,j6,ut,ez,erz,I,U,F,l,j,O]
    ·obtain ⟨J,O⟩:=ugc (mix) I (by decide)
     linarith only[j3,j4,j7,k6,k5,j5,j6,h.limit,k1,un,ez,ezr,I,U,D,j,O]
    ·obtain ⟨J,O⟩:=ugc (mix) I (by decide)
     linarith only[j3,j4,j7,k6,k5,j5,j6,h.limit,k1,un,ez,ezr,erz,I,U,j,O]
  ·rcases h.noGPay with D|⟨D,V⟩|D
   ·linarith only[k2,j8,k0,h.b0,k3,az,hz.hw,I,D]
   ·rcases h.cash67 with F|⟨F,N⟩
    ·linarith only[D,F]
    ·obtain ⟨J,O⟩:=ugT (mix) I (by decide)
     linarith only[j3,j4,j7,k2,j8,j9,h.q.ha,j5,j6,h.pay.floor,ez,ezr,erz,I,U,N,O]
   ·rcases h.ucJ with ⟨F,N⟩|⟨F,N⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩
    ·rcases h.cash67 with J|⟨J,O⟩
     ·linarith only[F,J]
     ·obtain ⟨K,s⟩:=ugT (mix) I (by decide)
      linarith only[j3,j4,j7,k2,j8,j9,j5,j6,av,ez,ezr,erz,I,U,D,O,s]
    ·obtain ⟨J,O⟩:=ugT (mix) I (by decide)
     linarith only[j3,j4,j7,j8,k0,j5,j6,h.limit,k1,un,ez,ezr,I,U,D,N,O]
    ·obtain ⟨J,O⟩:=ugT (mix) I (by decide)
     linarith only[j3,j4,j7,k2,j8,k0,j9,j5,j6,h.limit,ut,erz,I,U,F,j,O]
    ·obtain ⟨J,O⟩:=ugT (mix) I (by decide)
     linarith only[j3,j4,j7,j8,k0,j5,j6,h.limit,k1,un,ez,ezr,erz,I,U,j,O]
    ·obtain ⟨J,O⟩:=ugT (mix) I (by decide)
     linarith only[j3,j4,j7,j8,k0,j9,j5,j6,ut,ez,erz,I,U,F,l,j,O]
    ·obtain ⟨J,O⟩:=ugT (mix) I (by decide)
     linarith only[j3,j4,j7,k6,k5,j5,j6,h.limit,k1,un,ez,ezr,I,U,D,j,O]
    ·obtain ⟨J,O⟩:=ugT (mix) I (by decide)
     linarith only[j3,j4,j7,k6,k5,j5,j6,h.limit,k1,un,ez,ezr,erz,I,U,j,O]
  ·rcases uqo (mix) I (by decide) with ⟨D,V,o⟩|⟨D,V,o⟩|⟨D,V⟩
   ·rcases h.vCases with F|⟨F,N,l,j,c4,e1⟩
    ·obtain J|J:=h.byR74 15;linarith only[j8,ez,kwz,I,J];rcases h.uCases with K|⟨K,s,a5,a8,e7⟩;rcases h.ucJ with ⟨W,b3⟩|⟨W,b3⟩|⟨W,b3,c0,c3⟩|⟨W,b3,c0,c3⟩|⟨W,b3,c0,c3⟩|⟨W,b3,c0,c3⟩|⟨W,b3,c0,c3⟩;obtain a3|a3:=h.byT74 0;linarith only[K,W,a3];obtain a4|a4:=step53 w 0;linarith only[j3,j4,k5,h.q.hK,j5,j6,k4,U,D,V,o,F,J,K,a3,a4];linarith only[j3,j4,k6,j8,h.b0,k3,j6,k4,ez,I,U,V,o,K,a3,a4];obtain a3|a3:=ubS (ubj a) (by decide) 0;obtain a4|a4:=step53 w 0;linarith only[j3,j4,k5,h.q.hK,j5,j6,k4,k1,U,D,V,o,F,J,K,a4];linarith only[j3,j4,j8,h.b0,k3,j6,k4,k1,ay,ez,U,V,o,J,K,b3,a3,a4];obtain a4|a4:=step53 w 0;linarith only[j3,j4,k5,h.q.hK,j5,j6,k4,k1,U,D,V,o,F,J,K,a4];linarith only[j3,j4,k6,j8,h.b0,k3,j6,k4,k1,ez,I,U,V,o,K,a4];linarith only[j3,j4,k6,j8,j5,k3,j6,k1,h.pay.floor,ez,I,U,V,o,K,b3,c0];linarith only[j3,j4,k6,j5,k3,j6,k1,ez,I,U,V,o,F,K,b3,c0,c3];linarith only[j3,j4,k6,j8,j5,k3,j6,k1,h.pay.floor,ez,I,U,V,o,K,b3,c0];linarith only[j3,j4,k6,j5,k3,j6,k1,ez,I,U,V,o,F,K,b3,c0,c3];linarith only[j3,j4,k6,j8,j5,k3,j6,k1,ez,I,U,V,o,K,b3,c0,c3];rcases h.fix with W|⟨W,b3,c0⟩;linarith only[s,W];rcases h.cash67 with a3|⟨a3,c1⟩;linarith only[s,a3];obtain a4|a4:=step53 T 10;linarith only[j3,j4,k6,k5,j5,j6,uk,I,U,V,o,F,J,K,a5,c1,a4];linarith only[j3,j4,k6,k5,j5,j6,k4,um,uk,I,U,V,o,F,J,a4]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
     rcases h.neg hz with J|⟨J,O⟩;linarith only[j3,j4,k5,j5,j6,k4,k1,I,U,V,o,F,j,e1,ve,J];linarith only[j3,j4,k5,j5,j6,k4,k1,kz,I,U,V,o,F,e1,ve,O]
   ·rcases h.vCases with F|⟨F,N,l,j,c4,e1⟩
    ·obtain J|J:=h.byR74 15;linarith only[j8,ez,kwz,I,J];linarith only[j3,j4,j7,k6,k5,j5,k3,k4,ut,uk,U,D,V,o,F,J]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
     linarith only[j3,j4,j7,k0,j5,k4,k1,kz,kwz,I,U,V,o,F,e1,ve]
   ·linarith only[j3,j4,j7,k5,j5,j6,k4,ut,uv,uk,ez,kz,kwz,U,D,V]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j3:=h.q.he.2
  have j4:=h.bi
  have j5:=h.cz
  have j6:=h.q.hX
  have j7:=h.q.hL
  have j8:=h.pay.pos
  have j9:=h.so
  have k0:=h.q.hi
  have k1:=h.q.hv.2
  have k2:=h.pay.pole.1
  have k3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨I,U⟩|⟨I,U⟩|⟨I,U,b2⟩|⟨I,U,b2⟩|⟨I,U⟩
  ·rcases hf with D|D;rcases ulh (ucN mix hp) I (by decide) with ⟨F,N⟩|⟨F,N,l⟩;linarith only[j7,j6,j3,k0,k1,j4,j9,j5,j8,k2,uv,uk,cm,hg,U,D,N];linarith only[j7,j6,j3,k1,j4,j9,j5,j8,um,ut,uv,cm,hg,U,D,F,l];rcases ulh (ucN mix hp) I (by decide) with ⟨F,N⟩|⟨F,N,l⟩;linarith only[j7,j6,j3,k0,k3,j4,j9,j5,j8,k2,un,av,cm,hg,I,U,D,N];linarith only[j7,j6,j3,k0,k3,j4,j9,j5,j8,k2,un,av,cm,hg,I,U,D,l]
  ·rcases hf with D|D
   ·rcases h.far1 hg more I with F|F
    ·obtain ⟨J,O,a0⟩:=uet (ucN mix hp) I (by decide)
     linarith only[j7,j3,k1,j4,j9,j5,j8,um,ut,uv,cm,hg,I,U,D,F,a0]
    ·rcases h.bucket hg with J|⟨J,O⟩|⟨J,O⟩|⟨J,O⟩
     ·linarith only[F,J]
     ·obtain ⟨K,s,a5⟩:=uet (ucN mix hp) I (by decide)
      linarith only[j7,j6,j3,k1,j4,j9,j5,j8,um,ut,uv,I,U,D,F,O,a5]
     ·obtain ⟨K,s,a5⟩:=uet (ucN mix hp) I (by decide)
      linarith only[j7,j6,j3,k1,j4,j9,j5,j8,um,ut,uv,I,U,D,J,O,a5]
     ·obtain ⟨K,s,a5⟩:=uet (ucN mix hp) I (by decide)
      linarith only[j7,j6,j3,k1,j4,j9,j5,j8,um,ut,uv,I,U,D,J,O,a5]
   ·rcases h.far1 hg more I with F|F
    ·obtain ⟨J,O,a0⟩:=uet (ucN mix hp) I (by decide)
     linarith only[j7,j3,k0,k3,h.q.ha,j4,j9,j5,j8,k2,av,cm,hg,I,U,D,F,a0]
    ·rcases h.bucket hg with J|⟨J,O⟩|⟨J,O⟩|⟨J,O⟩
     ·linarith only[F,J]
     ·obtain ⟨K,s,a5⟩:=uet (ucN mix hp) I (by decide)
      linarith only[j7,j6,j3,k0,k3,h.q.ha,j4,j9,j5,j8,k2,av,I,U,D,F,O,a5]
     ·obtain ⟨K,s,a5⟩:=uet (ucN mix hp) I (by decide)
      linarith only[j7,j6,j3,k0,k3,h.q.ha,j4,j9,j5,j8,k2,av,I,U,D,J,O,a5]
     ·obtain ⟨K,s,a5⟩:=uet (ucN mix hp) I (by decide)
      linarith only[j7,j6,j3,k0,k3,h.q.ha,j4,j9,j5,j8,k2,av,I,U,D,J,O,a5]
  ·rcases id hp with D|⟨D,V⟩|D;linarith only[I,D];rcases umh (ucN mix hp) I (by decide) with ⟨F,N,l⟩|⟨F,N⟩;rcases hf with J|J;linarith only[j6,j3,k3,k1,j4,j9,j5,j8,ut,uv,cm,hg,I,b2,V,l,J];rcases h.vCases with K|⟨K,s,a5,a8,e7,d5⟩;linarith only[j6,j3,k0,j4,j5,j8,un,ut,av,cm,ef,her,I,b2,V,l,J,K];obtain W|W:=step53 r 129;linarith only[hg,D,J,s,a8,W];linarith only[j6,j3,k0,j4,j9,j5,j8,k2,cm,I,b2,V,l,J,K,s,d5,W];linarith only[D,F];rcases umh (ucN mix hp) I (by decide) with ⟨F,N,l⟩|⟨F,N⟩;linarith only[D,F];linarith only[j7,j6,j3,k0,k1,j4,j5,h.pay.floor,ut,uv,av,cm,gr,her,hw,b2,D,N]
  ·obtain ⟨D,V⟩:=uqh (ucN mix hp) I (by decide)
   linarith only[j7,j6,j3,k0,k1,j4,j5,h.pay.floor,ut,uv,av,cm,gr,her,hw,I,b2,V]
  ·obtain ⟨D,V⟩:=uqi (ucN mix hp) I (by decide)
   linarith only[j7,j6,j3,k0,k1,j4,j5,h.pay.floor,ut,uv,av,cm,gr,her,hw,I,U,V]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j3:=h.q.he.2
  have j4:=h.cz
  have j5:=h.pay.pos
  have j6:=h.so
  have j7:=h.bi
  have j8:=h.pay.pole.1
  have j9:=h.q.hc
  have k0:=h.q.hi
  have k1:=h.q.ha
  have k2:=h.q.hv.1
  have k3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain S|S:=h.step hg
  ·specialize eqn2 S
   simp only[ubq,auxSpec] at eqn2
   specialize eqn S
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨Q,B⟩,eqn2⟩|⟨⟨Q,B,a2,b1⟩,eqn2⟩|⟨⟨Q,B,a2,b1⟩,eqn2⟩|⟨⟨Q,B,a2⟩,eqn2⟩
   ·obtain D|D:=nu2
    ·rcases nu with F|F
     ·obtain ⟨J,O⟩:=eqn2
      linarith only[j9,j3,k0,k2,k1,j7,j6,j4,j5,j8,av,hg,hk,hL,hX,B,D,J,O]
     ·obtain ⟨J,O⟩:=eqn2
      linarith only[j9,j3,j7,j6,j4,j5,um,ut,uv,hg,ie,hk,hL,hX,Q,B,F,O]
    ·rcases uca nuq2 with F|⟨F,N⟩
     ·rcases nu with J|J
      ·obtain ⟨K,s⟩:=eqn2
       linarith only[j9,j3,j7,j6,j4,j5,um,ut,uv,hg,ie,hk,hL,hX,B,D,K,s]
      ·obtain ⟨K,s⟩:=eqn2
       linarith only[j9,j3,j7,j6,j4,j5,um,ut,uv,hg,ie,hk,hL,hX,B,D,K,s]
     ·rcases nu with J|J
      ·obtain ⟨K,s⟩:=eqn2
       linarith only[hg,N,K]
      ·obtain ⟨K,s⟩:=eqn2
       linarith only[hg,N,K]
   ·obtain D|D:=nu2
    ·rcases nu with F|F
     ·obtain ⟨J,O,a0,a7⟩:=eqn2
      linarith only[j9,j3,k0,k2,k1,j7,j6,j4,j5,j8,av,hg,hk,B,a2,b1,D,J,a7]
     ·obtain ⟨J,O,a0,a7⟩:=eqn2
      linarith only[j9,j3,j7,j6,j4,j5,um,ut,uv,hg,ie,hk,Q,B,a2,b1,F,a7]
    ·rcases uca nuq2 with F|⟨F,N⟩
     ·rcases nu with J|J
      ·obtain ⟨K,s,a5,a8⟩:=eqn2
       linarith only[j9,j3,j7,j6,j4,j5,um,ut,uv,hg,ie,hk,B,a2,b1,D,K,a8]
      ·obtain ⟨K,s,a5,a8⟩:=eqn2
       linarith only[j9,j3,j7,j6,j4,j5,um,ut,uv,hg,ie,hk,B,a2,b1,D,K,a8]
     ·rcases nu with J|J
      ·obtain ⟨K,s,a5,a8⟩:=eqn2
       linarith only[hg,N,K]
      ·obtain ⟨K,s,a5,a8⟩:=eqn2
       linarith only[hg,N,K]
   ·obtain D|D:=nu2
    ·rcases nu with F|F
     ·obtain ⟨J,O,a0,a7⟩:=eqn2
      linarith only[j9,j3,k0,k2,k1,j7,j6,j4,j5,j8,av,hg,hk,B,a2,b1,D,J,a7]
     ·rcases uca nuq2 with J|⟨J,O⟩
      ·obtain ⟨K,s,a5,a8⟩:=eqn2
       linarith only[j9,j3,k0,k2,k1,j7,j6,j4,j5,j8,av,hk,S,B,a2,b1,D,J,a8]
      ·obtain ⟨K,s,a5,a8⟩:=eqn2
       linarith only[hg,O,K]
    ·rcases uca nuq2 with F|⟨F,N⟩
     ·rcases nu with J|J
      ·obtain ⟨K,s,a5,a8⟩:=eqn2
       linarith only[j9,j3,k0,k2,k1,j7,j6,j4,j5,j8,av,hg,hk,Q,B,a2,b1,J,a8]
      ·obtain ⟨K,s,a5,a8⟩:=eqn2
       linarith only[j9,j3,j7,j6,j4,j5,um,ut,uv,ie,hk,S,B,a2,b1,D,F,a8]
     ·rcases nu with J|J
      ·obtain ⟨K,s,a5,a8⟩:=eqn2
       linarith only[hg,N,K]
      ·obtain ⟨K,s,a5,a8⟩:=eqn2
       linarith only[hg,N,K]
   ·obtain D|D:=nu2
    ·rcases nu with F|F
     ·obtain ⟨J,O,a0⟩:=eqn2
      linarith only[j9,j3,k0,k1,j7,j6,j4,j5,j8,un,av,ue,hg,hk,lmu2,xmu2,a2,D,a0]
     ·obtain ⟨J,O,a0⟩:=eqn2
      linarith only[j9,j3,k0,k1,j7,j6,j4,j5,j8,un,av,ue,hg,hk,lmu2,xmu2,a2,D,a0]
    ·rcases nu with F|F
     ·obtain ⟨J,O,a0⟩:=eqn2
      linarith only[j9,j3,k0,k1,j7,j6,j4,j5,j8,un,av,ue,hg,hk,lmu,xmu,a2,F,a0]
     ·obtain ⟨J,O,a0⟩:=eqn2
      rcases h.vCases with K|⟨K,s,a5,a8,e7,d5⟩
      ·rcases uca nuq2 with W|⟨W,b3⟩;linarith only[j9,j3,k3,j7,j6,j4,j5,um,ut,hk,S,Q,B,a2,D,a0,K,W];rcases uca nuq with a3|⟨a3,c1⟩;linarith only[j9,j3,k3,j7,j6,j4,j5,um,ut,hk,S,Q,B,a2,F,a0,K,a3];obtain a4|a4:=step53 w 0;linarith only[j9,k0,j7,j6,j4,j5,j8,re,ue,hk,S,Q,B,a2,a0,K,a4];rcases h.uCases with a9|⟨a9,d6,e3,g9,e8⟩;obtain b4|b4:=step53 b 0;obtain b5|b5:=step53 i 0;linarith only[j9,j3,k2,j6,j4,j5,j8,hs,S,Q,B,a2,a0,a4,a9,b4,b5];linarith only[j9,j3,j6,j4,j5,j8,re,hk,S,Q,B,a2,a0,K,a9,b4,b5];linarith only[j9,j3,j7,j6,j4,j5,j8,re,hk,S,Q,B,a2,a0,K,a9,b4];rcases h.cash67 with b4|⟨b4,h0⟩;linarith only[d6,b4];linarith only[j9,j3,k3,j7,j4,j5,uk,ur,hk,S,Q,B,a2,a0,K,a9,e3,h0]
      ·have vr:=hv K
       rcases uca nuq2 with W|⟨W,b3⟩;linarith only[j9,j3,k3,j7,j6,j4,j5,j8,hk,S,Q,B,a2,D,a0,K,d5,W];rcases uca nuq with a3|⟨a3,c1⟩;linarith only[j9,j3,k3,j7,j6,j4,j5,j8,hk,S,Q,B,a2,F,a0,K,d5,a3];obtain a4|a4:=h.byR74 0;linarith only[j3,vr,a4];linarith only[j9,j3,k0,j7,j6,j4,j5,j8,hk,S,Q,B,a2,a0,K,d5,a4]
  ·have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain D|D:=nu2
   ·rcases nu with F|F;linarith only[j3,k0,k2,k1,j7,j6,j4,j5,j8,av,cm,hs,hX,lmu2,xmu2,S,y2,y,D,F];linarith only[j3,k0,k2,k1,j7,j6,j4,j5,j8,av,cm,hk,lmu2,xmu2,lmu,S,y2,y,D,F]
   ·rcases uca nuq2 with F|⟨F,N⟩
    ·rcases nu with J|J;linarith only[j3,k0,k2,k1,j7,j6,j4,j5,j8,av,cm,hs,xmu2,lmu,xmu,S,y2,y,D,J];linarith only[j3,k3,j7,j6,j4,j5,um,ut,uv,cm,hk,lmu2,xmu2,S,y2,y,D,F,J]
    ·rcases nu with J|J
     ·linarith only[j3,k0,k2,k1,j7,j6,j4,j5,j8,av,ue,cm,hk,lmu,xmu,S,y2,y,N,J]
     ·rcases h.bucket hg with K|⟨K,s⟩|⟨K,s⟩|⟨K,s⟩
      ·linarith only[S,K]
      ·linarith only[j3,k0,j7,j6,j4,j5,ut,uv,ue,hk,rv,xmu2,S,y2,y,F,N,J,s]
      ·rcases h.vCases with W|⟨W,b3,c0,c3,e2,g7⟩
       ·rcases h.uCases with a3|⟨a3,c1,h9,i4,i5⟩;rcases uca nuq with a4|⟨a4,c9⟩;linarith only[j3,k3,j7,j6,j4,j5,j8,hk,xmu2,y2,y,F,N,J,K,s,W,a3,a4];obtain a9|a9:=step53 w 0;linarith only[k0,j7,j6,j4,j5,j8,re,hk,xmu,y2,y,N,K,s,W,a3,a4,c9,a9];obtain b4|b4:=step53 b 0;obtain b5|b5:=step53 i 0;linarith only[j3,k2,j6,j4,j5,j8,hs,xmu,y2,y,N,K,s,a3,a4,c9,a9,b4,b5];linarith only[j3,j6,j4,j5,j8,re,hk,xmu,y2,y,N,K,s,W,a3,a4,c9,b4,b5];linarith only[j3,j7,j6,j4,j5,j8,re,hk,xmu,y2,y,N,K,s,W,a3,a4,c9,b4];rcases uca nuq with a4|⟨a4,c9⟩;linarith only[j3,k3,j7,j6,j4,j5,um,hk,xmu2,y2,y,F,N,J,K,s,W,c1,a4];rcases h.cash67 with a9|⟨a9,d6⟩;linarith only[c1,a9];linarith only[j3,k3,j7,j4,j5,uk,ue,hk,xmu,y2,y,N,K,s,W,a3,h9,a4,c9,d6]
       ·have vr:=hv W
        rcases uca nuq with a3|⟨a3,c1⟩;linarith only[j3,k3,j7,j6,j4,j5,j8,hk,xmu2,y2,y,F,N,J,K,s,W,g7,a3];obtain a4|a4:=h.byR74 0;linarith only[j3,vr,a4];linarith only[j3,k0,j7,j6,j4,j5,j8,hk,xmu,y2,y,N,K,s,W,g7,a3,c1,a4]
      ·linarith only[j3,k0,j7,j6,j4,j5,ut,uv,ue,cm,hk,rv,xmu2,y2,y,F,N,J,s]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j3:=h.q.he.2
  have j4:=h.cz
  have j5:=h.q.hc
  have j6:=h.bi
  have j7:=h.q.hX
  have j8:=h.q.hL
  have j9:=h.q.hv.1
  have k0:=h.so
  have k1:=h.q.hv.2
  have k2:=h.pay.pos
  have k3:=h.q.hi
  have k4:=h.q.ha
  have k6:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with S|⟨S,a6⟩|⟨S,a6⟩|⟨S,a6⟩
  ·have extra:=mainY S
   simp only[Main,ubq,auxSpec] at extra
   specialize one S
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨Q,B,a2,b1⟩|⟨Q,B,a2⟩|⟨Q,B,a2⟩|⟨Q,B⟩|⟨Q,B,a2,b1⟩|⟨Q,B,a2⟩|⟨Q,B,a2,_⟩|⟨Q,B⟩
   ·linarith only[j9,k1,k4,h.b0,k0,hg,hw,high.eq,Q]
   ·linarith only[j9,k1,k4,h.b0,k0,hg,hw,high.eq,Q]
   ·obtain ⟨D,V,o⟩:=uqj (extra) Q (by decide)
    rcases h.uCases with F|⟨F,N,l,j,c4⟩;obtain J|J:=step53 r 127;linarith only[j9,k1,k4,h.b0,k0,hg,high.eq,Q,J];linarith only[j5,j7,j3,j9,k1,k0,j4,k2,k6,hw,S,Q,B,a2,o,F,J];linarith only[j9,k1,h.b0,k0,hg,hw,high.eq,Q,l]
   ·obtain ⟨D,V⟩:=uqk (extra) Q (by decide)
    rcases h.uCases with F|⟨F,N,l,j,c4⟩;obtain J|J:=step53 r 115;obtain K|K:=step53 i 0;linarith only[j9,k4,h.b0,k0,hg,high.eq,Q,J,K];obtain W|W:=step53 r 114;linarith only[j9,k1,k4,h.b0,k0,hg,high.eq,Q,W];linarith only[j5,j8,j7,j3,k1,j6,j4,k2,k6,la,high.eq,S,Q,B,V,F,K,W];rcases h.vCases with K|⟨K,s,a5,a8,e7,d5⟩;linarith only[j5,j8,j7,j3,k3,j6,k0,j4,k2,k6,S,Q,B,V,F,J,K];obtain W|W:=step53 r 116;linarith only[hg,high.eq,Q,s,a8,W];linarith only[j5,j8,j7,j3,k3,j6,j4,k2,k6,high.eq,S,Q,B,V,F,K,s,W];linarith only[j5,j8,j7,j3,k3,j6,k0,j4,k2,um,uv,hg,high.eq,Q,B,V,N,l]
   ·obtain ⟨D,V,o,a1⟩:=uql (extra) Q (by decide)
    linarith only[j5,j3,k3,j9,h.b0,k0,j4,k2,ut,av,hg,la,high.eq,Q,B,a2,b1,a1]
   ·obtain ⟨D,V,o⟩:=uqm (extra) Q (by decide)
    rcases h.uCases with F|⟨F,N,l,j,c4⟩;obtain J|J:=h.byR74 44;linarith only[j5,j8,j3,j9,k4,h.b0,j4,k2,k6,hg,la,high.eq,Q,B,a2,o,F,J];linarith only[j5,j8,j3,k3,j6,k0,j4,k2,k6,un,av,high.eq,S,Q,B,a2,o,J];linarith only[j5,j8,j3,k3,j6,k0,j4,k2,um,uv,hg,high.eq,Q,B,a2,o,N,l]
   ·rcases h.ubv high with ⟨D,V⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1,b6⟩|⟨D,V,o,a1,b6⟩
    ·rcases h.cash67 with F|⟨F,N⟩
     ·linarith only[D,F]
     ·obtain ⟨J,O,a0,_⟩:=uiO (extra) Q (by decide)
      linarith only[j5,j7,j3,k1,j6,j4,h.pay.floor,uv,av,lm,high.eq,high.w2,S,Q,B,a2,N,a0]
    ·obtain ⟨F,N,l,_⟩:=uiO (extra) Q (by decide)
     obtain J|J:=step53 p 373;linarith only[j5,j7,j9,k1,j6,j4,ut,high.eq,S,Q,B,a2,D,V,o,a1,l,J];linarith only[j5,j7,j3,k4,j6,j4,ut,av,high.eq,high.w2,S,Q,B,a2,D,o,l,J]
    ·obtain ⟨F,N,l,_⟩:=uiO (extra) Q (by decide)
     rcases h.vCases with J|⟨J,O,a0,a7,c6,d8⟩;linarith only[j5,j7,j3,k4,j6,j4,ut,lm,high.eq,S,Q,B,a2,D,V,a1,l,J];linarith only[j3,k3,high.w2,o,J,O]
    ·obtain ⟨F,N,l,_⟩:=uiO (extra) Q (by decide)
     linarith only[j5,j7,j3,j9,j6,j4,ut,ie,lm,high.eq,S,Q,B,a2,D,V,a1,l]
    ·obtain ⟨F,N,l,_⟩:=uiO (extra) Q (by decide)
     linarith only[j5,j7,j3,j9,j6,j4,ut,ie,lm,high.eq,S,Q,B,a2,D,V,a1,l]
   ·rcases se S Q with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,V⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1,b6⟩|⟨D,V,o,a1,b6⟩
     ·rcases h.cash67 with F|⟨F,N⟩
      ·linarith only[D,F]
      ·obtain ⟨J,O⟩:=ued (extra) Q (by decide)
       linarith only[j5,j8,j7,j3,k1,j6,j4,h.pay.floor,uv,av,lm,high.eq,high.w2,S,Q,y7,N,O]
     ·obtain ⟨F,N⟩:=ued (extra) Q (by decide)
      linarith only[j5,j8,j7,j3,j9,k1,j6,j4,ut,high.eq,high.w2,S,Q,y7,D,o,a1,N]
     ·obtain ⟨F,N⟩:=ued (extra) Q (by decide)
      linarith only[j5,j8,j7,j3,j6,j4,ut,ie,lm,high.eq,high.w2,high.w5,S,Q,y7,D,a1,N]
     ·obtain ⟨F,N⟩:=ued (extra) Q (by decide)
      linarith only[j5,j8,j7,j3,j9,j6,j4,ut,ie,lm,high.eq,S,Q,y7,D,V,a1,N]
     ·obtain ⟨F,N⟩:=ued (extra) Q (by decide)
      linarith only[j5,j8,j7,j3,j9,j6,j4,ut,ie,lm,high.eq,S,Q,y7,D,V,a1,N]
    ·rcases h.ubv high with ⟨D,V⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1,b6⟩|⟨D,V,o,a1,b6⟩
     ·rcases h.cash67 with F|⟨F,N⟩
      ·linarith only[D,F]
      ·obtain ⟨J,O⟩:=ued (extra) Q (by decide)
       linarith only[j5,j8,j7,j3,k1,j6,j4,h.pay.floor,uv,av,lm,high.eq,high.w2,S,B,ge8,N,O]
     ·obtain ⟨F,N⟩:=ued (extra) Q (by decide)
      linarith only[j5,j8,j7,j3,j9,k1,j6,j4,ut,high.eq,high.w2,S,B,ge8,D,o,a1,N]
     ·obtain ⟨F,N⟩:=ued (extra) Q (by decide)
      linarith only[j5,j8,j7,j3,j6,j4,ut,ie,lm,high.eq,high.w2,high.w5,S,B,ge8,D,a1,N]
     ·obtain ⟨F,N⟩:=ued (extra) Q (by decide)
      linarith only[j5,j8,j7,j3,j9,j6,j4,ut,ie,lm,high.eq,S,B,ge8,D,V,a1,N]
     ·obtain ⟨F,N⟩:=ued (extra) Q (by decide)
      linarith only[j5,j8,j7,j3,j9,j6,j4,ut,ie,lm,high.eq,S,B,ge8,D,V,a1,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[j8,j7,j3,k3,j6,k0,j4,k2,ut,av,lm,la,high.eq,high.w2,S,a6,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[j8,j7,j3,k3,j6,k0,j4,k2,ut,av,lm,la,high.eq,high.w2,S,a6,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[j8,j7,j3,k3,j6,k0,j4,k2,ut,av,lm,la,high.eq,high.w2,S,a6,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
end
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem uBTo {P:ℤ} (hp0:512≤P):MixRules62 .skip P ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  have hmin:512≤H:=by unfold ubJ at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j3:=h.q.hc
  have j4:=h.cz
  have j5:=h.bi
  have j6:=h.q.hv.1
  have j7:=h.q.hv.2
  have j8:=h.q.hL
  have j9:=h.q.hX
  have k0:=h.pay.pos
  have k1:=h.q.he.1
  have k4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨I,U,b2,b8⟩|⟨I,U⟩|⟨I,U⟩|⟨I,U⟩|⟨I,U⟩
  ·rcases h.ucJ with ⟨D,V⟩|⟨D,V⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩;obtain F|F:=h.byT74 0;linarith only[j3,j6,j7,j5,j4,k0,uk,ez,ezr,I,U,b2,b8,D,F];linarith only[j3,j6,j7,j5,h.so,j4,k0,un,ez,ezr,I,U,b2,b8,F];obtain F|F:=step53 k (-1);linarith only[j3,j6,j7,h.q.hr,h.so,j4,k0,ut,ez,I,U,b2,b8,D,F];obtain J|J:=step53 e 0;linarith only[j3,h.q.hr,j5,j4,k0,k4,un,ezr,erz,I,U,b2,b8,F,J];linarith only[j3,h.q.hi,j5,j4,k0,re,ut,ez,erz,I,U,b2,b8,D,J];linarith only[j3,h.q.he.2,h.q.hi,j5,j4,k0,ut,ez,erz,I,U,b2,b8,D,V,o];linarith only[j3,h.q.hi,j6,j5,j4,k0,ut,ez,erz,I,U,b2,b8,D,V,o];linarith only[j3,h.q.he.2,h.q.hi,j5,j4,k0,ut,ez,erz,I,U,b2,b8,D,V,o];linarith only[j3,j6,j5,j4,k0,ut,ez,erz,I,U,b2,b8,D,V,o,a1];linarith only[j3,j6,j5,h.so,j4,k0,ut,ez,I,U,b2,b8,D,V,o,a1]
  ·rcases h.noGPay with D|⟨D,V⟩|D;linarith only[k1,j6,j7,h.b0,h.so,hmin,az,hz.hw,I,D];rcases h.cash67 with F|⟨F,N⟩;linarith only[D,F];linarith only[j3,j8,j9,j6,j7,j5,j4,h.pay.floor,un,av,hmin,ez,ezr,hz.hw,I,U,N];rcases h.ucJ with ⟨F,N⟩|⟨F,N⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩;rcases h.cash67 with J|⟨J,O⟩;linarith only[F,J];linarith only[j3,j8,j9,j6,j7,j5,j4,un,hmin,ezr,erz,az,hz.hw,I,U,D,O];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,I,U,D,F,N];linarith only[j3,j8,j9,k1,j6,j7,j5,j4,h.limit,ut,hmin,erz,I,U,D,F,j];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,I,U,D,F,j];linarith only[j3,j8,j9,j6,j7,h.q.hr,j5,j4,ut,hmin,ez,hz.hw,I,U,F,l,j];rcases h.zero67 with J|J|J|⟨J,O⟩|J|J|J;linarith only[F,J];linarith only[N,J];linarith only[j3,j8,j9,k1,j6,j5,j4,h.limit,ut,hmin,ez,hz.hw,I,U,F,j,J];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,k4,ut,hmin,ez,ezr,hz.hw,I,U,O];linarith only[j3,j8,j9,k1,j6,j7,j5,j4,re,ut,hmin,hz.hw,I,U,F,j,J];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,hz.hw,I,U,F,J];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,hz.hw,I,U,F,J];rcases h.zero67 with J|J|J|⟨J,O⟩|J|J|J;linarith only[F,J];linarith only[N,J];linarith only[j3,j8,j9,k1,j6,j7,j5,j4,h.limit,ut,hmin,erz,I,U,F,j,J];linarith only[j3,j8,j9,j6,j7,h.q.hr,j5,j4,h.limit,k4,un,hmin,ezr,I,U,J,O];linarith only[j3,j8,j9,j6,j7,j5,j4,re,ut,hmin,ez,hz.hw,I,U,F,j,J];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,hz.hw,I,U,F,J];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,hz.hw,I,U,F,J]
  ·rcases h.noGPay with D|⟨D,V⟩|D;linarith only[k1,j6,j7,h.b0,h.so,hmin,az,hz.hw,I,D];rcases h.cash67 with F|⟨F,N⟩;linarith only[D,F];linarith only[j3,j8,j9,j6,j7,j5,j4,h.pay.floor,un,av,hmin,ez,ezr,hz.hw,I,U,N];rcases h.ucJ with ⟨F,N⟩|⟨F,N⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩;linarith only[j3,j8,j9,j6,j7,j5,j4,av,hmin,ez,ezr,az,hz.hw,I,U,D,N];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,I,U,D,F,N];linarith only[j3,j8,j9,k1,j6,j7,j5,j4,h.limit,ut,hmin,erz,I,U,D,F,j];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,I,U,D,F,j];linarith only[j3,j8,j9,j6,j7,h.q.hr,j5,j4,ut,hmin,ez,hz.hw,I,U,F,l,j];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,I,U,D,F,j];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,I,U,D,F,j]
  ·rcases h.noGPay with D|⟨D,V⟩|D;linarith only[k1,j6,j7,h.b0,h.so,hmin,az,hz.hw,I,D];rcases h.cash67 with F|⟨F,N⟩;linarith only[D,F];linarith only[j3,j8,j9,j6,j7,j5,j4,h.pay.floor,un,av,hmin,ez,ezr,hz.hw,I,U,N];rcases h.ucJ with ⟨F,N⟩|⟨F,N⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩|⟨F,N,l,j⟩;linarith only[j3,j8,j9,j6,j7,j5,j4,av,hmin,ez,ezr,az,hz.hw,I,U,D,N];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,k4,ut,hmin,ez,ezr,I,U,D,N];linarith only[j3,j8,j9,k1,j6,j7,j5,j4,h.limit,ut,hmin,erz,I,U,D,F,j];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,I,U,D,F,j];linarith only[j3,j8,j9,j6,j7,j5,j4,re,ut,hmin,ez,hz.hw,I,U,F,l,j];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,I,U,D,F,j];linarith only[j3,j8,j9,j6,j7,j5,j4,h.limit,re,ut,hmin,ez,I,U,D,F,j]
  ·linarith only[j3,j8,j9,j7,j5,j4,k0,um,ut,uv,uk,hmin,ez,kwz,I,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  have hmin:512≤H:=by unfold ubJ at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j3:=h.q.hL
  have j4:=h.q.hX
  have j5:=h.q.he.2
  have j6:=h.q.hv.2
  have j9:=h.q.hv.1
  have k0:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨I,U⟩|⟨I,U⟩|⟨I,U,b2⟩|⟨I,U,b2⟩|⟨I,U⟩;rcases hf with D|D;linarith only[h.q.hc,j3,j4,j5,j9,j6,h.bi,h.cz,k0,h.pay.pole.1,h.pay.floor,ut,av,uk,hmin,hg,U,D];linarith only[h.q.hc,j3,j4,j5,j9,j6,h.q.ha,h.bi,h.so,h.cz,k0,h.pay.pole.1,av,hmin,hg,I,U,D];rcases hf with D|D;linarith only[h.q.hc,j3,j4,j5,j9,j6,h.bi,h.so,h.cz,k0,um,ut,hmin,hg,I,U,D];linarith only[h.q.hc,j3,j4,j5,j9,j6,h.q.ha,h.bi,h.so,h.cz,k0,h.pay.pole.1,av,hmin,hg,I,U,D];linarith only[j3,j4,j5,j6,h.bi,h.cz,k0,ut,uv,cm,hmin,ef,gr,her,hw,I,b2];linarith only[j3,j4,j5,j9,j6,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,gr,her,hw,I,b2];linarith only[j3,j4,j5,j9,j6,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,gr,her,hw,I,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  have hmin:512≤H:=by unfold ubJ at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j3:=h.bi
  have j4:=h.cz
  have j5:=h.q.he.2
  have j6:=h.pay.pos
  have j7:=h.q.hc
  have j8:=h.so
  have j9:=h.q.hv.2
  have k0:=h.q.hv.1
  have k1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain S|S:=h.step hg
  ·specialize eqn S
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨Q,B⟩|⟨Q,B,a2,b1⟩|⟨Q,B,a2,b1⟩|⟨Q,B,a2⟩
   ·rcases nu with D|D;linarith only[j7,j5,k0,j9,h.q.ha,j3,j8,j4,j6,k1,av,hmin,hg,hk,hX,lmu,Q,B,D];linarith only[j7,j5,k0,j3,j8,j4,j6,um,ut,hmin,hg,ie,hk,hL,xmu,Q,B,D]
   ·rcases nu with D|D;linarith only[j7,j5,k0,j9,h.q.ha,j3,j8,j4,j6,k1,av,hmin,hg,hk,xmu,Q,B,b1,D];linarith only[j7,j5,k0,j9,j3,j8,j4,j6,um,ut,hmin,hg,hk,Q,B,a2,b1,D]
   ·rcases nu with D|D;linarith only[j7,j5,k0,j9,h.q.ha,j3,j8,j4,j6,k1,av,hmin,hg,hk,lmu,xmu,Q,b1,D];linarith only[j7,j5,k0,j3,j8,j4,j6,um,ut,hmin,hg,ie,hk,lmu,xmu,Q,b1,D]
   ·rcases h.vCases with D|⟨D,V,o,a1,b6,h1⟩
    ·rcases h.cash67 with F|⟨F,N⟩;obtain J|J:=step53 w 1;linarith only[j7,j3,j8,j4,j6,re,ut,hmin,ie,hk,S,Q,B,a2,D,F,J];linarith only[j7,j5,k0,j9,j3,j8,j4,j6,ut,hmin,hk,S,Q,B,a2,F,J];rcases h.uCases with J|⟨J,O,a0,a7,c6⟩;linarith only[j7,j5,j9,j3,j8,j4,j6,re,hmin,hk,S,Q,B,a2,D,F,J];obtain K|K:=h.byT74 1;obtain W|W:=step53 r 1;linarith only[j7,j5,j9,j3,j4,um,hmin,hk,S,Q,B,a2,D,N,a0,c6,K,W];linarith only[j7,j5,k0,j9,j3,j8,j4,j6,um,hmin,hk,S,Q,B,a2,N,a0,W];linarith only[j7,j5,j9,j3,j4,j6,uk,ue,hmin,hk,S,Q,B,a2,D,J,K]
    ·have vr:=hv D
     linarith only[j7,j5,j9,j3,j8,j4,j6,k1,hmin,hs,S,Q,B,a2,D,h1,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D;linarith only[j5,k0,j9,h.q.ha,j3,j8,j4,j6,k1,av,cm,hmin,hk,hX,lmu,xmu,S,y,D];linarith only[j5,j3,j8,j4,j6,re,ut,uk,ue,cm,hmin,ie,hk,lmu,xmu,S,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  have hmin:512≤H:=by unfold ubJ at lev;split at lev<;>omega
  have pos70:0<H:=lt_of_lt_of_le (by decide) hmin
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j3:=h.q.hv.2
  have j4:=h.q.he.2
  have j5:=h.q.hv.1
  have j6:=h.cz
  have j7:=h.bi
  have j8:=h.pay.pos
  have j9:=h.q.hL
  have k0:=h.so
  have k1:=h.q.hc
  have k2:=h.q.ha
  have k3:=h.q.hX
  have k4:=h.pay.pole.1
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
  rcases h.bucket hg with S|⟨S,a6⟩|⟨S,a6⟩|⟨S,a6⟩
  ·have extra:=mainY S
   simp only[Main,ubq,skipSpec] at extra
   specialize one S
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨Q,B,a2,b1⟩|⟨Q,B,a2⟩|⟨Q,B,a2⟩|⟨Q,B⟩|⟨Q,B,a2,b1⟩|⟨Q,B,a2⟩|⟨Q,B,a2,_⟩|⟨Q,B⟩
   ·linarith only[j5,j3,k2,h.b0,k0,hmin,hg,hw,high.eq,Q]
   ·linarith only[j5,j3,k2,h.b0,k0,hmin,hg,hw,high.eq,Q]
   ·linarith only[k1,k3,j4,j5,j3,k0,j6,j8,ut,av,hmin,hg,la,hw,high.eq,Q,B,a2]
   ·obtain D|D:=ubV htri (by decide) 178;linarith only[k1,j9,k3,j4,j5,j3,j6,j8,k4,un,av,hmin,hg,la,high.eq,Q,B,D];obtain F|F:=h.byR74 230;linarith only[k1,j9,k3,j4,j5,j3,j7,k0,j6,j8,ut,av,hg,high.eq,Q,B,D,F];obtain J|J:=ubV h4 (by decide) 96;linarith only[k1,j9,k3,j4,j3,j7,k0,j6,j8,um,ut,uv,S,Q,B,F,J];obtain K|K:=ubV hgap (by decide) 26;linarith only[k1,j9,k3,j4,j5,j3,j7,k0,j6,j8,ut,av,hg,high.eq,Q,B,J,K];linarith only[k1,j9,k3,j4,j5,j3,j7,j6,j8,k4,ut,av,hg,la,high.eq,Q,B,K]
   ·linarith only[k1,j4,j5,j3,j7,j6,j8,k4,ut,av,hmin,hg,la,high.eq,Q,B,a2,b1]
   ·obtain D|D:=ubV hgap (by decide) 77;linarith only[k1,j9,j4,j5,j3,j7,k0,j6,j8,ut,av,hmin,hg,high.eq,Q,B,a2,D];obtain F|F:=ubV hwke (by decide) 502;linarith only[k1,j9,j4,j5,j3,j6,j8,k4,un,av,hg,la,high.eq,Q,B,a2,D,F];obtain J|J:=ubV hkpe (by decide) 84;linarith only[j5,k2,h.b0,k0,hg,ie,high.eq,Q,D,F,J];obtain K|K:=ubV hgap (by decide) 78;linarith only[k1,j9,j4,j5,j3,j7,k0,j6,j8,ut,av,hg,high.eq,Q,B,a2,J,K];obtain W|W:=ubV hgre (by decide) (-25);obtain a3|a3:=ubV hkpe (by decide) 87;rcases h.uCases with a4|⟨a4,c9,h3,i0,h5⟩;rcases h.vCases with a9|⟨a9,d6,e3,g9,e8,h6⟩;obtain b4|b4:=ubV hgap (by decide) 80;linarith only[k1,j9,j4,j3,j7,j6,j8,k4,hg,la,high.eq,Q,B,a2,W,a4,a9,b4];linarith only[j5,k2,h.b0,k0,ie,W,a3,b4];linarith only[k1,j9,j4,j3,j7,k0,j6,j8,k4,hg,high.eq,Q,B,a2,K,a4,a9,d6];linarith only[k1,j9,j4,j5,j3,j7,k0,j6,j8,um,hg,high.eq,Q,B,a2,K,c9,h3];obtain a4|a4:=ubV hgap (by decide) 81;rcases h.uCases with a9|⟨a9,d6,e3,g9,e8⟩;linarith only[k1,j9,j4,j3,j7,j6,j8,k4,av,hg,la,high.eq,Q,B,a2,a3,a4,a9];linarith only[k1,j9,j4,j5,j3,j7,k0,j6,j8,um,hg,high.eq,Q,B,a2,a3,d6,e3];obtain a9|a9:=ubV hkpe (by decide) 88;linarith only[j5,k2,h.b0,k0,ie,W,a4,a9];obtain b4|b4:=ubV hgre (by decide) (-26);obtain b5|b5:=ubV hwke (by decide) 541;rcases h.uCases with b7|⟨b7,i1,i2,i7,i8⟩;rcases h.vCases with b9|⟨b9,i3,i9,j0,j1,j2⟩;obtain c2|c2:=ubV hkpe (by decide) 90;linarith only[k1,j9,j4,j3,j7,j6,j8,k4,hg,la,high.eq,Q,B,a2,b4,b7,b9,c2];linarith only[k1,j9,j4,j3,j7,k0,j6,j8,k4,hg,high.eq,Q,B,a2,b5,b7,b9,c2];linarith only[k1,j9,j4,j3,j7,k0,j6,j8,k4,hg,high.eq,Q,B,a2,a4,b7,b9,i3];linarith only[k1,j9,j4,j5,j3,j7,k0,j6,j8,um,hg,high.eq,Q,B,a2,a4,i1,i2];obtain b7|b7:=step53 G 556;linarith only[k1,j9,j4,j5,j3,j7,k0,j6,j8,ut,av,hg,high.eq,Q,B,a2,b5,b7];obtain b9|b9:=ubV hwke (by decide) 542;linarith only[high.eq,S,Q,b4,b7,b9];obtain c2|c2:=h.byR74 194;linarith only[hg,high.eq,Q,b4,b9,c2];obtain c7|c7:=ubV hrp (by decide) (-85);obtain c5|c5:=ubV htri (by decide) 27;linarith only[k1,j9,j4,j5,j3,j6,j8,k4,un,av,hg,la,high.eq,Q,B,a2,c7,c5];linarith only[k1,j9,j4,j5,j3,j7,j6,j8,k4,ut,av,hg,la,high.eq,Q,B,a2,c5];linarith only[k1,j9,j4,j5,j3,j7,k0,j6,j8,ut,av,hg,high.eq,Q,B,a2,c2,c7];linarith only[k1,j9,j4,j5,j3,j6,j8,k4,un,av,hg,la,high.eq,Q,B,a2,a9,b4];linarith only[k1,j9,j4,j5,j3,j6,j8,k4,un,av,hg,la,high.eq,Q,B,a2,K,W]
   ·clear * - Q extra hmin
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se S Q with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨D,V⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1,b6⟩|⟨D,V,o,a1,b6⟩;rcases h.cash67 with F|⟨F,N⟩;linarith only[D,F];linarith only[k1,j9,k3,j4,j5,j3,j7,j6,h.pay.floor,av,hmin,lm,high.eq,high.w2,S,Q,y7,N];linarith only[k1,j9,k3,j4,j5,j3,j7,j6,ut,hmin,high.eq,high.w2,S,Q,y7,D,o,a1];linarith only[k1,j9,k3,j4,j7,j6,ut,hmin,ie,lm,high.eq,high.w5,S,Q,y7,D,V,a1];linarith only[k1,j9,k3,j5,j3,j7,j6,ut,hmin,ie,lm,high.eq,S,Q,y7,D,V,a1];linarith only[k1,j9,k3,j4,j5,j7,j6,ut,hmin,ie,lm,high.eq,S,Q,y7,D,V,a1]
    ·rcases h.ubv high with ⟨D,V⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1⟩|⟨D,V,o,a1,b6⟩|⟨D,V,o,a1,b6⟩;rcases h.cash67 with F|⟨F,N⟩;linarith only[D,F];linarith only[k1,j9,k3,j4,j5,j3,j7,j6,h.pay.floor,av,hmin,lm,high.eq,high.w2,S,B,ge8,N];linarith only[k1,j9,k3,j4,j5,j3,j7,j6,ut,hmin,high.eq,high.w2,S,B,ge8,D,V,a1];linarith only[k1,j9,k3,j4,j7,j6,ut,hmin,ie,lm,high.eq,high.w5,S,B,ge8,D,V,a1];linarith only[k1,j9,k3,j5,j3,j7,j6,ut,hmin,ie,lm,high.eq,S,B,ge8,D,V,a1];linarith only[k1,j9,k3,j4,j5,j7,j6,ut,hmin,ie,lm,high.eq,S,B,ge8,D,V,a1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 S with D|⟨D,V⟩|D;linarith only[j9,k3,j4,j5,j3,j7,j6,j8,k4,ut,av,hmin,la,high.eq,S,a6,y,D];linarith only[k3,j4,j5,j3,j7,j6,j8,k4,ut,av,hmin,la,high.eq,S,a6,y,D,V];linarith only[j9,k3,j4,j5,j3,j7,j6,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,S,a6,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 S with D|⟨D,V,o⟩|D
   ·linarith only[j9,k3,j4,j5,j3,j7,j6,j8,k4,ut,av,cm,hmin,la,high.eq,S,y,D]
   ·obtain F|F:=ubV hgap (by decide) 256;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,hmin,high.eq,S,y,D,V,o,F];obtain J|J:=h.byH74 32;linarith only[j4,j5,j3,k2,lm,high.eq,S,F,J];obtain K|K:=ubV hgap (by decide) 264;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,J,K];obtain W|W:=h.byH74 33;linarith only[j4,j5,j3,k2,lm,high.eq,S,K,W];obtain a3|a3:=ubV hgap (by decide) 272;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,W,a3];obtain a4|a4:=h.byH74 34;linarith only[j4,j5,j3,k2,lm,high.eq,S,a3,a4];obtain a9|a9:=ubV hgap (by decide) 280;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,a4,a9];obtain b4|b4:=h.byH74 35;linarith only[j4,j5,j3,k2,lm,high.eq,S,a9,b4];obtain b5|b5:=ubV hgap (by decide) 288;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,b4,b5];obtain b7|b7:=h.byH74 36;linarith only[j4,j5,j3,k2,lm,high.eq,S,b5,b7];obtain b9|b9:=ubV hgap (by decide) 296;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,b7,b9];obtain c2|c2:=h.byH74 37;linarith only[j4,j5,j3,k2,lm,high.eq,S,b9,c2];obtain c7|c7:=ubV hgap (by decide) 304;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,c2,c7];obtain c5|c5:=h.byH74 38;linarith only[j4,j5,j3,k2,lm,high.eq,S,c7,c5];obtain d0|d0:=ubV hgap (by decide) 312;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,c5,d0];obtain d1|d1:=h.byH74 39;linarith only[j4,j5,j3,k2,lm,high.eq,S,d0,d1];obtain c8|c8:=ubV hgap (by decide) 320;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,d1,c8];obtain d9|d9:=h.byH74 40;linarith only[j4,j5,j3,k2,lm,high.eq,S,c8,d9];obtain d2|d2:=ubV hgap (by decide) 328;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,d9,d2];obtain d7|d7:=h.byH74 41;linarith only[j4,j5,j3,k2,lm,high.eq,S,d2,d7];obtain d3|d3:=ubV hgap (by decide) 336;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,d7,d3];obtain e9|e9:=h.byH74 42;linarith only[j4,j5,j3,k2,lm,high.eq,S,d3,e9];obtain f0|f0:=ubV hgap (by decide) 344;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,e9,f0];obtain e4|e4:=h.byH74 43;linarith only[j4,j5,j3,k2,lm,high.eq,S,f0,e4];obtain g0|g0:=ubV hgap (by decide) 352;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,e4,g0];obtain g1|g1:=h.byH74 44;linarith only[j4,j5,j3,k2,lm,high.eq,S,g0,g1];obtain e5|e5:=ubV hgap (by decide) 360;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,g1,e5];obtain e6|e6:=h.byH74 45;linarith only[j4,j5,j3,k2,lm,high.eq,S,e5,e6];obtain g8|g8:=ubV hgap (by decide) 368;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,e6,g8];obtain g2|g2:=h.byH74 46;linarith only[j4,j5,j3,k2,lm,high.eq,S,g8,g2];obtain d4|d4:=ubV hgap (by decide) 376;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,g2,d4];obtain e0|e0:=h.byH74 47;linarith only[j4,j5,j3,k2,lm,high.eq,S,d4,e0];obtain g3|g3:=ubV hgap (by decide) 384;linarith only[j4,j5,j3,j7,k0,j6,j8,ut,av,cm,high.eq,S,y,D,V,o,e0,g3];obtain g5|g5:=h.byH74 48;linarith only[j4,j5,j3,k2,lm,high.eq,S,g3,g5];linarith only[j4,j5,j3,j7,j6,j8,k4,ut,av,cm,la,high.eq,S,y,D,V,o,g5]
   ·linarith only[j9,k3,j4,j5,j3,j7,j6,h.pay.floor,ut,av,cm,hmin,lm,high.eq,high.w2,S,y,D]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[j9,k3,j4,j5,j3,k2,j7,j6,j8,k4,av,cm,hmin,lm,la,high.w2,a6,y]

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
